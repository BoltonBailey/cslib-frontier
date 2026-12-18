/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.PatchPorts
import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.RoutedPorts
import CslibFrontier.Foundations.Data.List.Append
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import CslibFrontier.Foundations.Data.List.NodupFlatMap

/-!
# Tile arcs in the Plesník grid layout

The compiler appends the internal vertices of each patch in template order.
An arc between two internal vertices of a placed tile appears in the output with the
same offset used by the grid vertex coordinates. Each tile's exit connects to the slot's
destination immediately before installation, even if later tiles replace the same slot.
A port points to the entry of the last tile installed there. The exit of each tile
points to the previous tile's entry on that slot, or to the original destination
for the first tile. Unpatched base slots keep their original arcs.

`directedGraph_source_label_cases` locates the source in the base numbering or an
installed patch block. `mem_directedGraph_base_source_cases` identifies the
outgoing slot of a base arc, and `mem_directedGraph_tile_source_cases` distinguishes
an internal template arc from an exit to the port's prior destination.
-/

public section

namespace Cslib.Complexity.Plesnik.Layout

open SlotGraph

variable {n : ℕ}

private theorem listed_program_append {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (num : Numbering W) (before after : List (Patch V)) :
    let first := patchProgram g loc before
    let firstNum := Numbering.program g loc num before
    haveI := first.decEq
    let later := patchProgram first.graph (first.original ∘ loc) after
    let laterNum := Numbering.program first.graph (first.original ∘ loc) firstNum after
    let whole := patchProgram g loc (before ++ after)
    let wholeNum := Numbering.program g loc num (before ++ after)
    listed (wholeNum.renumber whole.graph) = listed (laterNum.renumber later.graph) := by
  match before with
  | [] => rfl
  | op :: rest =>
    let step := install g (op.map loc)
    let _ := step.decEq
    exact listed_program_append step.graph (step.original ∘ loc)
      (Numbering.installNumbering g num (op.map loc)) rest after

private theorem patch_layout_map {V W : Type} (op : Patch V) (loc : V → W) :
    patchTerminalCount (op.map loc) = patchTerminalCount op ∧
      Numbering.added (op.map loc) = Numbering.added op ∧
      patchTemplateGraph (op.map loc) = patchTemplateGraph op := by
  cases op <;> exact ⟨rfl, rfl, rfl⟩

private theorem mem_listed_program_internal_tile_arc {V W : Type} [DecidableEq W]
    (g : SlotGraph W) (num : Numbering W) (loc : V → W) (op : Patch V) (after : List (Patch V))
    (unique : Function.Injective (op.map loc).port)
    (live : ∀ i, g.enabled ((op.map loc).port i).1 ((op.map loc).port i).2 = true)
    (u v : Fin (Numbering.added op)) :
    let terminals := patchTerminalCount op
    let out := patchProgram g loc (op :: after)
    let outNum := Numbering.program g loc num (op :: after)
    (num.size + u.val, num.size + v.val) ∈ (listed (outNum.renumber out.graph)).edges ↔
      (terminals + u.val, terminals + v.val) ∈ (patchTemplateGraph op).edges := by
  let p := op.map loc
  obtain ⟨width, added, templateGraph⟩ :
      patchTerminalCount p = patchTerminalCount op ∧ Numbering.added p = Numbering.added op ∧
        patchTemplateGraph p = patchTemplateGraph op := patch_layout_map op loc
  let localIndex (i : Fin (Numbering.added op)) : Fin p.templateNumbering.size :=
    ⟨patchTerminalCount op + i.val, by
      have h := i.isLt
      have hn := p.templateNumbering_size
      omega⟩
  let x := p.templateNumbering.decode (localIndex u)
  let y := p.templateNumbering.decode (localIndex v)
  let M := installPortMap g p unique
  let a := Numbering.installNumbering g num p
  let final := Numbering.program g loc num (op :: after)
  let incl := patchProgramInclusion g loc [op] after
  have fresh (i : Fin (Numbering.added op)) :
      patchTerminalCount p ≤
        (p.templateNumbering.encode (p.templateNumbering.decode (localIndex i))).val := by
    rw [p.templateNumbering.right, width]
    exact Nat.le_add_right _ _
  have installedLabel (i : Fin (Numbering.added op)) :
      (a.encode (M.point (p.templateNumbering.decode (localIndex i)))).val = num.size + i.val := by
    have hi := (installPortMap_fresh g num p unique _ false (fresh i)).2.2
    simpa only [p.templateNumbering.right, localIndex, width, Nat.add_sub_cancel_left] using hi
  have finalLabel (i : Fin (Numbering.added op)) :
      (final.encode (incl (M.point (p.templateNumbering.decode (localIndex i))))).val =
        num.size + i.val :=
    (Numbering.program_prefix_val g loc num [op] after _).trans (installedLabel i)
  dsimp only
  rw [← templateGraph, patchTemplateGraph_eq_listed, ← finalLabel u, ← finalLabel v]
  change ((final.encode (incl (M.point x))).val, (final.encode (incl (M.point y))).val) ∈
      (listed (final.renumber (patchProgram g loc ([op] ++ after)).graph)).edges ↔
    ((localIndex u).val, (localIndex v).val) ∈
      (listed (p.templateNumbering.renumber p.template.graph)).edges
  simp only [mem_listed_arc, SlotGraph.adj, ← mem_arcs]
  apply exists_congr
  intro b
  have persists := mem_arcs_program_inclusion_iff g loc num [op] after (M.point x) (M.point y) b
    (Or.inl (by
      change num.size ≤ (a.encode (M.point x)).val
      exact (installedLabel u).symm ▸ Nat.le_add_right _ _))
  refine persists.trans ?_
  change ((a.encode (M.point x), b), a.encode (M.point y)) ∈
    arcs (a.renumber (install g p).graph) ↔ _
  rw [mem_arcs, mem_arcs]
  simp only [Numbering.renumber, a.left]
  have ha : Function.Injective a.encode :=
    (show Function.LeftInverse _ _ from a.left).injective
  have hp : Function.Injective p.templateNumbering.encode :=
    (show Function.LeftInverse _ _ from p.templateNumbering.left).injective
  have rightLabel : p.templateNumbering.encode y = localIndex v := p.templateNumbering.right _
  rw [← rightLabel, ha.eq_iff, hp.eq_iff]
  obtain ⟨validX, bit, _⟩ := installPortMap_fresh g num p unique x b (fresh u)
  have ⟨hd, en⟩ := installPortMap_agrees g p unique live
  have h := hd (x, b) validX
  have ev := en (x, b) validX
  simp only [PortMap.tag, bit] at h ev
  rw [ev, h]
  exact and_congr_right fun _ =>
    ⟨installPortMap_point_eq_internal g num p unique (fresh v), congrArg M.point⟩

/-- The edges between internal vertices of a placed tile appear exactly at that tile's
offset in the compiler output. The same offset is used in `gridVertexPositions_patch`. -/
theorem mem_directedGraph_internal_tile_arc_iff (F : Formula n) {i : ℕ}
    (hi : i < (placedPatches F).length)
    (u v : Fin (Numbering.added (placedPatches F)[i].instruction)) :
    let op := (placedPatches F)[i].instruction
    let terminals := patchTerminalCount op
    let offset := (Numbering.baseNumbering F.length (relayNames F).length n).size +
      (((routedProgram F).take i).map Numbering.added).sum
    (offset + u.val, offset + v.val) ∈ (directedGraph F).edges ↔
      (terminals + u.val, terminals + v.val) ∈ (patchTemplateGraph op).edges := by
  dsimp only
  let ops := routedProgram F
  let p := (placedPatches F)[i].instruction
  have ho : i < ops.length := by
    change i < (routedProgram F).length
    rw [← placedPatches_instructions, List.length_map]
    exact hi
  have hp : ops[i] = p := by
    simp only [ops, ← placedPatches_instructions, List.getElem_map, p]
  have plan : ops = ops.take i ++ p :: ops.drop (i + 1) := by
    rw [← List.singleton_append, ← List.append_assoc, ← hp,
      ← List.take_succ_eq_append_getElem ho, List.take_append_drop]
  have mem : p ∈ ops := hp ▸ List.getElem_mem ho
  let g := Base.base F.length (relayNames F).length n
  let num := Numbering.baseNumbering F.length (relayNames F).length n
  let before := ops.take i
  let first := patchProgram g Base.vertex before
  let firstNum := Numbering.program g Base.vertex num before
  let _ := first.decEq
  have ⟨unique, live⟩ := routedProgram_relocated_ports F before mem
  have hArc := mem_listed_program_internal_tile_arc first.graph firstNum
    (first.original ∘ Base.vertex) p (ops.drop (i + 1)) unique live u v
  have hOffset : firstNum.size = num.size + ((before.map Numbering.added).sum) :=
    Numbering.program_size g Base.vertex num before
  change _ ∈ (listed ((Numbering.program g Base.vertex num ops).renumber
    (patchProgram g Base.vertex ops).graph)).edges ↔ _
  rw [plan, listed_program_append]
  simpa only [hOffset] using hArc

/-- A patch exit in the complete numbered program points to the port's prior destination.
Later patches can replace that port again, while the arc out of this exit persists. -/
theorem mem_listed_program_head_port_exit {V W : Type} [DecidableEq W]
    (g : SlotGraph W) (num : Numbering W) (loc : V → W) (op : Patch V) (after : List (Patch V))
    (unique : Function.Injective (op.map loc).port)
    (live : ∀ i, g.enabled ((op.map loc).port i).1 ((op.map loc).port i).2 = true)
    (i : Fin (op.map loc).portCount) :
    let p := op.map loc
    let t := p.port i
    let out := patchProgram g loc (op :: after)
    let outNum := Numbering.program g loc num (op :: after)
    (num.size + (p.exitOffset i).val, (num.encode (g.dest t.1 t.2)).val) ∈
      (listed (outNum.renumber out.graph)).edges := by
  let p := op.map loc
  let t := p.port i
  let step := patchProgram g loc [op]
  let a := Numbering.program g loc num [op]
  let exit : Fin a.size := ⟨num.size + (p.exitOffset i).val, by
    change num.size + (p.exitOffset i).val < (Numbering.installNumbering g num p).size
    rw [Numbering.install_size]
    exact Nat.add_lt_add_left (p.exitOffset i).isLt _⟩
  let x := a.decode exit
  let y := step.original (g.dest t.1 t.2)
  let incl := patchProgramInclusion g loc [op] after
  let final := Numbering.program g loc num ([op] ++ after)
  obtain ⟨_, enabled, dest⟩ := install_numbered_port_arcs g num p unique live i
  have xLabel : (a.encode x).val = num.size + (p.exitOffset i).val :=
    congrArg Fin.val (a.right exit)
  have yLabel : (a.encode y).val = (num.encode (g.dest t.1 t.2)).val :=
    Numbering.program_old_val g loc num [op] _
  have arc : ((a.encode x, true), a.encode y) ∈ arcs (a.renumber step.graph) := by
    rw [mem_arcs, show a.encode x = exit from a.right exit]
    exact ⟨enabled, Fin.ext (dest.trans yLabel.symm)⟩
  have fresh : num.size ≤ (a.encode x).val := xLabel ▸ Nat.le_add_right _ _
  have persists := (mem_arcs_program_inclusion_iff g loc num [op] after x y true
    (Or.inl fresh)).mpr arc
  have xFinal : (final.encode (incl x)).val = num.size + (p.exitOffset i).val :=
    (Numbering.program_prefix_val g loc num [op] after x).trans xLabel
  have yFinal : (final.encode (incl y)).val = (num.encode (g.dest t.1 t.2)).val :=
    (Numbering.program_prefix_val g loc num [op] after y).trans yLabel
  dsimp only
  rw [← xFinal, ← yFinal, mem_listed_arc]
  exact ⟨true, (mem_arcs _ _ _ _).mp persists⟩

/-- A head patch's entry remains the destination of its original port when the suffix
leaves that slot untouched. -/
private theorem program_head_port_destination {V W : Type} [DecidableEq W]
    (g : SlotGraph W) (num : Numbering W) (loc : V → W) (op : Patch V) (after : List (Patch V))
    (unique : Function.Injective (op.map loc).port)
    (live : ∀ i, g.enabled ((op.map loc).port i).1 ((op.map loc).port i).2 = true)
    (i : Fin (op.map loc).portCount)
    (last : ∀ q ∈ after, (op.map loc).port i ∉ (q.map loc).ports) :
    let p := op.map loc
    let t := p.port i
    let out := patchProgram g loc (op :: after)
    let outNum := Numbering.program g loc num (op :: after)
    (outNum.encode (out.graph.dest (out.original t.1) t.2)).val =
      num.size + (p.entryOffset i).val := by
  let p := op.map loc
  let t := p.port i
  let step := patchProgram g loc [op]
  let x := step.original t.1
  have untouched (q : Patch V) (hq : q ∈ after) :
      (x, t.2) ∉ (q.map (step.original ∘ loc)).ports := by
    change (step.original t.1, t.2) ∉ _
    rw [← Patch.map_map, Patch.mem_ports_map_iff (fun _ _ => step.injective)]
    exact last q hq
  have dest := patchProgramInclusion_dest_of_not_replaced g loc [op] after (x, t.2) untouched
  change ((Numbering.program g loc num ([op] ++ after)).encode
    ((patchProgram g loc ([op] ++ after)).graph.dest
      ((patchProgram g loc ([op] ++ after)).original t.1) t.2)).val = _
  rw [← patchProgramInclusion_original g loc [op] after, dest, Numbering.program_prefix_val]
  have entry := (install_numbered_port_arcs g num p unique live i).1
  let a := Numbering.program g loc num [op]
  change ((a.renumber step.graph).dest (a.encode x) t.2).val = _ at entry
  simpa only [Numbering.renumber, a.left] using entry

private theorem mem_listed_program_old_slot {V W : Type} [DecidableEq W]
    (g : SlotGraph W) (num : Numbering W) (loc : V → W) (ops : List (Patch V))
    (t : Tag W) (enabled : g.enabled t.1 t.2 = true) :
    let out := patchProgram g loc ops
    let a := Numbering.program g loc num ops
    ((num.encode t.1).val, (a.encode (out.graph.dest (out.original t.1) t.2)).val) ∈
      (listed (a.renumber out.graph)).edges := by
  let out := patchProgram g loc ops
  let a := Numbering.program g loc num ops
  change ((num.encode t.1).val, _) ∈ (listed (a.renumber out.graph)).edges
  rw [← Numbering.program_old_val g loc num ops t.1, mem_listed_arc]
  refine ⟨t.2, ?_, ?_⟩
  · change out.graph.enabled (a.decode (a.encode (out.original t.1))) t.2 = true
    rw [a.left]
    exact (patchProgram_enabled g loc ops t.1 t.2).trans enabled
  · change a.encode (out.graph.dest (a.decode (a.encode (out.original t.1))) t.2) = _
    rw [a.left]

/-- An original port points to the head patch's entry in the complete numbered program
if no later patch replaces that same slot. -/
theorem mem_listed_program_head_port_entry {V W : Type} [DecidableEq W]
    (g : SlotGraph W) (num : Numbering W) (loc : V → W) (op : Patch V) (after : List (Patch V))
    (unique : Function.Injective (op.map loc).port)
    (live : ∀ i, g.enabled ((op.map loc).port i).1 ((op.map loc).port i).2 = true)
    (i : Fin (op.map loc).portCount)
    (last : ∀ q ∈ after, (op.map loc).port i ∉ (q.map loc).ports) :
    let p := op.map loc
    let t := p.port i
    let out := patchProgram g loc (op :: after)
    let outNum := Numbering.program g loc num (op :: after)
    ((num.encode t.1).val, num.size + (p.entryOffset i).val) ∈
      (listed (outNum.renumber out.graph)).edges := by
  have edge := mem_listed_program_old_slot g num loc (op :: after) ((op.map loc).port i) (live i)
  dsimp only at edge
  rw [program_head_port_destination g num loc op after unique live i last] at edge
  exact edge

private theorem program_append_old_destination {V W : Type} [DecidableEq W] (g : SlotGraph W)
    (loc : V → W) (num : Numbering W) (before after : List (Patch V)) (t : Tag W) :
    let first := patchProgram g loc before
    let firstNum := Numbering.program g loc num before
    haveI := first.decEq
    let later := patchProgram first.graph (first.original ∘ loc) after
    let laterNum := Numbering.program first.graph (first.original ∘ loc) firstNum after
    let whole := patchProgram g loc (before ++ after)
    let wholeNum := Numbering.program g loc num (before ++ after)
    (wholeNum.encode (whole.graph.dest (whole.original t.1) t.2)).val =
      (laterNum.encode (later.graph.dest (later.original (first.original t.1)) t.2)).val := by
  match before with
  | [] => rfl
  | op :: rest =>
    let step := install g (op.map loc)
    let _ := step.decEq
    exact program_append_old_destination step.graph (step.original ∘ loc)
      (Numbering.installNumbering g num (op.map loc)) rest after (step.original t.1, t.2)

private def mappedPortIndex {V W : Type} (op : Patch V) (f : V → W) (i : Fin op.portCount) :
    Fin (op.map f).portCount :=
  ⟨i.val, by simpa only [Patch.portCount, Patch.ports_map, List.length_map] using i.isLt⟩

private theorem patch_port_map {V W : Type} (op : Patch V) (f : V → W) (i : Fin op.portCount) :
    let j := mappedPortIndex op f i
    (op.map f).port j = (f (op.port i).1, (op.port i).2) ∧
      ((op.map f).entryOffset j).val = (op.entryOffset i).val ∧
      ((op.map f).exitOffset j).val = (op.exitOffset i).val := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [mappedPortIndex, Patch.port, Patch.ports_map, List.getElem_map]
    rfl
  all_goals cases op <;> rfl

-- Both boundary facts use the same relocated port and numbering of the prefix.
private theorem routedProgram_port_arcs (F : Formula n)
    (before after : List (Patch (Name F))) (op : Patch (Name F))
    (hop : op ∈ routedProgram F) (i : Fin op.portCount) :
    let g := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let first := patchProgram g Base.vertex before
    let firstNum := Numbering.program g Base.vertex a before
    let t := op.port i
    let ops := before ++ op :: after
    let out := patchProgram g Base.vertex ops
    let num := Numbering.program g Base.vertex a ops
    let offset := a.size + (before.map Numbering.added).sum
    ((∀ q ∈ after, t ∉ q.ports) →
      (num.encode (out.graph.dest (out.original (Base.vertex t.1)) t.2)).val =
        offset + (op.entryOffset i).val) ∧
    (offset + (op.exitOffset i).val,
      (firstNum.encode (first.graph.dest (first.original (Base.vertex t.1)) t.2)).val) ∈
        (listed (num.renumber out.graph)).edges := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let first := patchProgram g Base.vertex before
  let num := Numbering.program g Base.vertex a before
  let _ := first.decEq
  let loc := first.original ∘ Base.vertex
  let j := mappedPortIndex op loc i
  obtain ⟨tag, entry, exit⟩ := patch_port_map op loc i
  change (op.map loc).port j = (loc (op.port i).1, (op.port i).2) at tag
  change ((op.map loc).entryOffset j).val = (op.entryOffset i).val at entry
  change ((op.map loc).exitOffset j).val = (op.exitOffset i).val at exit
  have ⟨unique, live⟩ := routedProgram_relocated_ports F before hop
  have size : num.size = a.size + (before.map Numbering.added).sum :=
    Numbering.program_size g Base.vertex a before
  let later := patchProgram first.graph loc (op :: after)
  let laterNum := Numbering.program first.graph loc num (op :: after)
  dsimp only
  constructor
  · intro last
    have loc_inj : Function.Injective loc := fun _ _ e => Base.vertex_inj (first.injective e)
    have keep (q : Patch (Name F)) (hq : q ∈ after) :
        (op.map loc).port j ∉ (q.map loc).ports := by
      rw [tag, Patch.mem_ports_map_iff loc_inj]
      exact last q hq
    have dst := program_head_port_destination first.graph num loc op after unique live j keep
    refine (program_append_old_destination g Base.vertex a before (op :: after)
      (Base.vertex (op.port i).1, (op.port i).2)).trans ?_
    change (laterNum.encode (later.graph.dest (later.original (loc (op.port i).1))
      (op.port i).2)).val = a.size + (before.map Numbering.added).sum + (op.entryOffset i).val
    simpa only [tag, entry, size] using dst
  · have edge := mem_listed_program_head_port_exit first.graph num loc op after unique live j
    rw [listed_program_append]
    change (a.size + (before.map Numbering.added).sum + (op.exitOffset i).val,
      (num.encode (first.graph.dest (loc (op.port i).1) (op.port i).2)).val) ∈
        (listed (laterNum.renumber later.graph)).edges
    simpa only [tag, exit, size] using edge

private theorem exists_program_head_fresh_source {V W : Type} [DecidableEq W]
    (g : SlotGraph W) (num : Numbering W) (loc : V → W) (op : Patch V)
    (x : Fin (Numbering.added (op.map loc))) :
    ∃ u : (patchProgram g loc [op]).Vertex,
      ((Numbering.program g loc num [op]).encode u).val = num.size + x.val := by
  let a := Numbering.program g loc num [op]
  let label : Fin a.size := ⟨num.size + x.val, by
    change num.size + x.val < (Numbering.installNumbering g num (op.map loc)).size
    rw [Numbering.install_size]
    exact Nat.add_lt_add_left x.isLt _⟩
  exact ⟨a.decode label, congrArg Fin.val (a.right label)⟩

private theorem mem_listed_program_fresh_source_cases {V W : Type} [DecidableEq W]
    (g : SlotGraph W) (num : Numbering W) (loc : V → W) (op : Patch V) (after : List (Patch V))
    (unique : Function.Injective (op.map loc).port)
    (x : Fin (Numbering.added (op.map loc))) {y : ℕ}
    (edge : (num.size + x.val, y) ∈
      (listed ((Numbering.program g loc num (op :: after)).renumber
        (patchProgram g loc (op :: after)).graph)).edges) :
    (∃ k : Fin (Numbering.added (op.map loc)), y = num.size + k.val ∧
      (patchTerminalCount (op.map loc) + x.val, patchTerminalCount (op.map loc) + k.val) ∈
        (patchTemplateGraph (op.map loc)).edges) ∨
    (∃ i : Fin (op.map loc).portCount, x = (op.map loc).exitOffset i ∧
      y = (num.encode (g.dest ((op.map loc).port i).1 ((op.map loc).port i).2)).val) := by
  let p := op.map loc
  let stage := patchProgram g loc [op]
  let a := Numbering.program g loc num [op]
  let final := Numbering.program g loc num ([op] ++ after)
  let incl := patchProgramInclusion g loc [op] after
  obtain ⟨u, source⟩ := exists_program_head_fresh_source g num loc op x
  have fresh : num.size ≤ (a.encode u).val := source ▸ Nat.le_add_right _ _
  have reflabel : (final.encode (incl u)).val = num.size + x.val :=
    (Numbering.program_prefix_val g loc num [op] after u).trans source
  change _ ∈ (listed (final.renumber (patchProgram g loc ([op] ++ after)).graph)).edges at edge
  rw [← reflabel] at edge
  obtain ⟨b, enabled, dest⟩ := mem_listed_arc_from.mp edge
  simp only [Numbering.renumber, final.left] at enabled dest
  rw [patchProgramInclusion_enabled] at enabled
  rw [Numbering.program_prefix_fresh_dest g loc num [op] after (u, b) fresh] at dest
  let v := stage.graph.dest u b
  have target : (a.encode v).val = y :=
    (Numbering.program_prefix_val g loc num [op] after v).symm.trans dest
  obtain ⟨j, k, hj, hk, arc⟩ | ⟨i, hi, hk⟩ :=
    install_numbered_fresh_arc_cases g num p unique fresh enabled
      (rfl : stage.graph.dest u b = v)
  · have same : j = x := Fin.ext (Nat.add_left_cancel (hj.symm.trans source))
    subst j
    exact Or.inl ⟨k, target.symm.trans hk, arc⟩
  · exact Or.inr ⟨i, Fin.ext (Nat.add_left_cancel (source.symm.trans hi)), target.symm.trans hk⟩

/-- Every numbered arc sourced at a tile vertex is an internal arc of that tile or a port exit.
An exit reaches the port's destination in the program prefix preceding that tile. -/
theorem mem_directedGraph_tile_source_cases (F : Formula n)
    (before after : List (Patch (Name F))) (op : Patch (Name F))
    (plan : routedProgram F = before ++ op :: after)
    (x : Fin (Numbering.added op)) {y : ℕ}
    (edge :
      let a := Numbering.baseNumbering F.length (relayNames F).length n
      (a.size + (before.map Numbering.added).sum + x.val, y) ∈ (directedGraph F).edges) :
    let g := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let first := patchProgram g Base.vertex before
    let num := Numbering.program g Base.vertex a before
    let offset := a.size + (before.map Numbering.added).sum
    (∃ k : Fin (Numbering.added op), y = offset + k.val ∧
      (patchTerminalCount op + x.val, patchTerminalCount op + k.val) ∈
        (patchTemplateGraph op).edges) ∨
    (∃ i : Fin op.portCount, x = op.exitOffset i ∧
      y = (num.encode (first.graph.dest (first.original (Base.vertex (op.port i).1))
        (op.port i).2)).val) := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let first := patchProgram g Base.vertex before
  let num := Numbering.program g Base.vertex a before
  let _ := first.decEq
  let loc := first.original ∘ Base.vertex
  let p := op.map loc
  have hop : op ∈ routedProgram F := by simp [plan]
  have unique := (routedProgram_relocated_ports F before hop).1
  have count : p.portCount = op.portCount := by simp [p, Patch.portCount, Patch.ports_map]
  obtain ⟨width, added, shape⟩ :
      patchTerminalCount p = patchTerminalCount op ∧ Numbering.added p = Numbering.added op ∧
        patchTemplateGraph p = patchTemplateGraph op := patch_layout_map op loc
  have size : num.size = a.size + (before.map Numbering.added).sum :=
    Numbering.program_size g Base.vertex a before
  let x' : Fin (Numbering.added p) := x.cast added.symm
  change _ ∈ (listed ((Numbering.program g Base.vertex a (routedProgram F)).renumber
    (patchProgram g Base.vertex (routedProgram F)).graph)).edges at edge
  rw [plan, listed_program_append, ← size] at edge
  obtain ⟨k, hk, arc⟩ | ⟨j, hj, hk⟩ :=
    mem_listed_program_fresh_source_cases first.graph num loc op after unique x' edge
  · change (patchTerminalCount p + x'.val, patchTerminalCount p + k.val) ∈
      (patchTemplateGraph p).edges at arc
    exact Or.inl ⟨k.cast added, by simpa only [size, Fin.val_cast] using hk,
      by simpa only [width, shape, Fin.val_cast, x'] using arc⟩
  · let i := j.cast count
    have same : mappedPortIndex op loc i = j := Fin.ext rfl
    obtain ⟨tag, _, exit⟩ := patch_port_map op loc i
    rw [same] at tag exit
    refine Or.inr ⟨i, Fin.ext ((congrArg Fin.val hj).trans exit), ?_⟩
    simpa only [tag, loc, Function.comp_apply] using hk

/-- The last patch on a slot within a program prefix determines its numbered destination. -/
theorem numbered_prefix_last_port_dest (F : Formula n)
    (before after : List (Patch (Name F))) (op : Patch (Name F))
    (installed : op ∈ routedProgram F) (i : Fin op.portCount)
    (last : ∀ q ∈ after, op.port i ∉ q.ports) :
    let g := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let ops := before ++ op :: after
    let out := patchProgram g Base.vertex ops
    let num := Numbering.program g Base.vertex a ops
    let t := op.port i
    (num.encode (out.graph.dest (out.original (Base.vertex t.1)) t.2)).val =
      a.size + (before.map Numbering.added).sum + (op.entryOffset i).val :=
  (routedProgram_port_arcs F before after op installed i).1 last

/-- Two consecutive patches on a slot are joined by the arc from the newer tile's
exit to the older tile's entry. Instructions between them can replace other slots. -/
theorem mem_directedGraph_tile_exit_to_entry (F : Formula n)
    (before between after : List (Patch (Name F))) (older newer : Patch (Name F))
    (plan : routedProgram F = (before ++ older :: between) ++ newer :: after)
    (i : Fin older.portCount) (j : Fin newer.portCount) (same : newer.port j = older.port i)
    (adjacent : ∀ q ∈ between, older.port i ∉ q.ports) :
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    (a.size + ((before ++ older :: between).map Numbering.added).sum + (newer.exitOffset j).val,
      a.size + (before.map Numbering.added).sum + (older.entryOffset i).val) ∈
        (directedGraph F).edges := by
  have ho : older ∈ routedProgram F := by simp [plan]
  have hn : newer ∈ routedProgram F := by simp [plan]
  have edge := (routedProgram_port_arcs F (before ++ older :: between) after newer hn j).2
  have dest := numbered_prefix_last_port_dest F before between older ho i adjacent
  rw [same, dest] at edge
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  change _ ∈ (listed ((Numbering.program g Base.vertex a (routedProgram F)).renumber
    (patchProgram g Base.vertex (routedProgram F)).graph)).edges
  rw [plan]
  exact edge

/-- A prefix that does not use a port retains the original numbered destination of that slot. -/
theorem numbered_prefix_port_dest (F : Formula n) (before : List (Patch (Name F)))
    (t : Tag (Name F)) (first : ∀ q ∈ before, t ∉ q.ports) :
    let g := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let out := patchProgram g Base.vertex before
    let num := Numbering.program g Base.vertex a before
    (num.encode (out.graph.dest (out.original (Base.vertex t.1)) t.2)).val =
      (a.encode (g.dest (Base.vertex t.1) t.2)).val := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let v : Tag (Base.Vertex F.length (relayNames F).length n) := (Base.vertex t.1, t.2)
  have keep (q : Patch (Name F)) (hq : q ∈ before) : v ∉ (q.map Base.vertex).ports :=
    fun h => first q hq ((q.mem_ports_map_iff (fun _ _ e => Base.vertex_inj e) t).mp h)
  exact Numbering.program_old_dest_of_not_replaced g Base.vertex a before v keep

/-- If no earlier patch uses the port, the first tile's exit reaches the destination
of the original skeleton slot. -/
theorem mem_directedGraph_tile_exit_to_base (F : Formula n)
    (before after : List (Patch (Name F))) (op : Patch (Name F))
    (plan : routedProgram F = before ++ op :: after)
    (i : Fin op.portCount) (first : ∀ q ∈ before, op.port i ∉ q.ports) :
    let g := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let t := op.port i
    (a.size + (before.map Numbering.added).sum + (op.exitOffset i).val,
      (a.encode (g.dest (Base.vertex t.1) t.2)).val) ∈ (directedGraph F).edges := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  have hop : op ∈ routedProgram F := by simp [plan]
  have edge := (routedProgram_port_arcs F before after op hop i).2
  rw [numbered_prefix_port_dest F before (op.port i) first] at edge
  change _ ∈ (listed ((Numbering.program g Base.vertex a (routedProgram F)).renumber
    (patchProgram g Base.vertex (routedProgram F)).graph)).edges
  rw [plan]
  exact edge

/-- The last patch on an original slot determines its destination in the numbered output. -/
theorem numbered_base_port_dest (F : Formula n)
    (before after : List (Patch (Name F))) (op : Patch (Name F))
    (plan : routedProgram F = before ++ op :: after)
    (i : Fin op.portCount) (last : ∀ q ∈ after, op.port i ∉ q.ports) :
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let out := routedGraph F
    let num := numbering F
    let t := op.port i
    (num.encode (out.graph.dest (out.original (Base.vertex t.1)) t.2)).val =
      a.size + (before.map Numbering.added).sum + (op.entryOffset i).val := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let ops := routedProgram F
  let t := op.port i
  have hop : op ∈ routedProgram F := by simp [plan]
  have dst := numbered_prefix_last_port_dest F before after op hop i last
  change ((Numbering.program g Base.vertex a ops).encode
    ((patchProgram g Base.vertex ops).graph.dest ((patchProgram g Base.vertex ops).original
      (Base.vertex t.1)) t.2)).val = _
  rwa [show ops = before ++ op :: after from plan]

/-- The original skeleton slot leads to the last tile that replaces it. -/
theorem mem_directedGraph_base_to_tile_entry (F : Formula n)
    (before after : List (Patch (Name F))) (op : Patch (Name F))
    (plan : routedProgram F = before ++ op :: after)
    (i : Fin op.portCount) (last : ∀ q ∈ after, op.port i ∉ q.ports) :
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    ((a.encode (Base.vertex (op.port i).1)).val,
      a.size + (before.map Numbering.added).sum + (op.entryOffset i).val) ∈
        (directedGraph F).edges := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let ops := routedProgram F
  let out := patchProgram g Base.vertex ops
  let num := Numbering.program g Base.vertex a ops
  let t := op.port i
  have edge := mem_listed_program_old_slot g a Base.vertex ops
    (Base.vertex t.1, t.2) (Base.branch_enabled t.1 t.2)
  have dst := numbered_base_port_dest F before after op plan i last
  change (num.encode (out.graph.dest (out.original (Base.vertex t.1)) t.2)).val = _ at dst
  change ((a.encode (Base.vertex t.1)).val,
    (num.encode (out.graph.dest (out.original (Base.vertex t.1)) t.2)).val) ∈ _ at edge
  rw [dst] at edge
  exact edge

/-- The numbered destination of an unpatched base slot is its original destination. -/
theorem numbered_base_unpatched_dest (F : Formula n)
    (t : Tag (Base.Vertex F.length (relayNames F).length n))
    (unchanged : ∀ op ∈ routedProgram F, t ∉ (op.map Base.vertex).ports) :
    let g := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let out := routedGraph F
    ((numbering F).encode (out.graph.dest (out.original t.1) t.2)).val =
      (a.encode (g.dest t.1 t.2)).val := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  exact Numbering.program_old_dest_of_not_replaced g Base.vertex a (routedProgram F) t unchanged

/-- A base arc at a slot unused by the routed patches retains both original endpoint labels. -/
theorem mem_directedGraph_unpatched_slot (F : Formula n)
    (t : Tag (Base.Vertex F.length (relayNames F).length n))
    (enabled : (Base.base F.length (relayNames F).length n).enabled t.1 t.2 = true)
    (unchanged : ∀ op ∈ routedProgram F, t ∉ (op.map Base.vertex).ports) :
    let g := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    ((a.encode t.1).val, (a.encode (g.dest t.1 t.2)).val) ∈ (directedGraph F).edges := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let out := patchProgram g Base.vertex (routedProgram F)
  let num := Numbering.program g Base.vertex a (routedProgram F)
  have edge := mem_listed_program_old_slot g a Base.vertex (routedProgram F) t enabled
  change ((a.encode t.1).val, (num.encode (out.graph.dest (out.original t.1) t.2)).val) ∈ _
    at edge
  have dest : (num.encode (out.graph.dest (out.original t.1) t.2)).val =
      (a.encode (g.dest t.1 t.2)).val := numbered_base_unpatched_dest F t unchanged
  rwa [dest] at edge

private theorem numbered_base_slot_cases (F : Formula n)
    (t : Tag (Base.Vertex F.length (relayNames F).length n)) :
    let g := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let out := routedGraph F
    let num := numbering F
    let v := (num.encode (out.graph.dest (out.original t.1) t.2)).val
    ((∀ op ∈ routedProgram F, t ∉ (op.map Base.vertex).ports) ∧
      v = (a.encode (g.dest t.1 t.2)).val) ∨
      (∃ (before : List (Patch (Name F))) (op : Patch (Name F))
          (after : List (Patch (Name F))) (i : Fin op.portCount),
        routedProgram F = before ++ op :: after ∧
        (Base.vertex (op.port i).1, (op.port i).2) = t ∧
        (∀ q ∈ after, op.port i ∉ q.ports) ∧
        v = a.size + (before.map Numbering.added).sum + (op.entryOffset i).val) := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let ops := routedProgram F
  classical
  by_cases used : ∃ op ∈ routedProgram F, t ∈ (op.map Base.vertex).ports
  · have reverseUse : ∃ op ∈ (routedProgram F).reverse, t ∈ (op.map Base.vertex).ports := by
      simpa only [List.mem_reverse] using used
    obtain ⟨post, op, pre, rev, hit, avoid⟩ :=
      List.exists_eq_append_cons_of_exists_mem reverseUse
    have plan : routedProgram F = pre.reverse ++ op :: post.reverse := by
      simpa only [List.reverse_reverse, List.reverse_append, List.reverse_cons,
        List.append_assoc, List.singleton_append] using congrArg List.reverse rev
    rw [Patch.ports_map] at hit
    obtain ⟨tag, portMem, tagEq⟩ := List.mem_map.mp hit
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp portMem
    let i : Fin op.portCount := ⟨j, hj⟩
    change op.port i = tag at eq
    have last (q : Patch (Name F)) (hq : q ∈ post.reverse) : op.port i ∉ q.ports := by
      intro mem
      exact avoid q (List.mem_reverse.mp hq) (by
        rw [Patch.ports_map]
        exact List.mem_map.mpr ⟨op.port i, mem, eq ▸ tagEq⟩)
    have same : (Base.vertex (op.port i).1, (op.port i).2) = t := eq ▸ tagEq
    refine Or.inr ⟨pre.reverse, op, post.reverse, i, plan, same, last, ?_⟩
    rw [← same]
    exact numbered_base_port_dest F pre.reverse post.reverse op plan i last
  · have untouched (op : Patch (Name F)) (hop : op ∈ routedProgram F) :
        t ∉ (op.map Base.vertex).ports := fun mem => used ⟨op, hop, mem⟩
    exact Or.inl ⟨untouched, numbered_base_unpatched_dest F t untouched⟩

/-- Every numbered arc leaving a base vertex gives its enabled slot and installed destination.
An untouched slot keeps its original destination, and a patched slot points to the last tile's
entry. -/
theorem mem_directedGraph_base_source_cases (F : Formula n)
    (u : Base.Vertex F.length (relayNames F).length n) {y : ℕ}
    (edge :
      let a := Numbering.baseNumbering F.length (relayNames F).length n
      ((a.encode u).val, y) ∈ (directedGraph F).edges) :
    let g := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let out := routedGraph F
    let num := numbering F
    ∃ b, g.enabled u b = true ∧
      (num.encode (out.graph.dest (out.original u) b)).val = y ∧
      (((∀ op ∈ routedProgram F, (u, b) ∉ (op.map Base.vertex).ports) ∧
        y = (a.encode (g.dest u b)).val) ∨
        (∃ (before : List (Patch (Name F))) (op : Patch (Name F))
            (after : List (Patch (Name F))) (i : Fin op.portCount),
          routedProgram F = before ++ op :: after ∧
          (Base.vertex (op.port i).1, (op.port i).2) = (u, b) ∧
          (∀ q ∈ after, op.port i ∉ q.ports) ∧
          y = a.size + (before.map Numbering.added).sum + (op.entryOffset i).val)) := by
  let g := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let out := routedGraph F
  let num := numbering F
  have source : (num.encode (out.original u)).val = (a.encode u).val :=
    Numbering.program_old_val g Base.vertex a (routedProgram F) u
  change _ ∈ (listed (num.renumber out.graph)).edges at edge
  rw [← source] at edge
  obtain ⟨b, enabled, dest⟩ := mem_listed_arc_from.mp edge
  simp only [Numbering.renumber, num.left] at enabled dest
  have live := (patchProgram_enabled g Base.vertex (routedProgram F) u b).symm.trans enabled
  exact ⟨b, live, dest, dest ▸ numbered_base_slot_cases F (u, b)⟩

/-- The source label of an output arc belongs to the base or to one patch's added vertices. -/
theorem directedGraph_source_label_cases (F : Formula n) {x y : ℕ}
    (edge : (x, y) ∈ (directedGraph F).edges) :
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    (∃ u, x = (a.encode u).val) ∨
      (∃ (before : List (Patch (Name F))) (op : Patch (Name F))
          (after : List (Patch (Name F))) (i : Fin (Numbering.added op)),
        routedProgram F = before ++ op :: after ∧
        x = a.size + (before.map Numbering.added).sum + i.val) := by
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  by_cases base : x < a.size
  · exact Or.inl ⟨a.decode ⟨x, base⟩, (congrArg Fin.val (a.right ⟨x, base⟩)).symm⟩
  · rw [directedGraph_edges] at edge
    obtain ⟨⟨⟨u, _⟩, _⟩, _, eq⟩ := List.mem_map.mp edge
    have hx : u.val = x := congrArg Prod.fst eq
    have bound : x < (numbering F).size := hx ▸ u.isLt
    have size : (numbering F).size = a.size + ((routedProgram F).map Numbering.added).sum :=
      Numbering.program_size _ _ _ _
    obtain ⟨before, op, after, i, plan, label⟩ :=
      List.exists_eq_append_cons_of_lt_sum_map (routedProgram F) Numbering.added
        (i := x - a.size) (by omega)
    refine Or.inr ⟨before, op, after, i, plan, ?_⟩
    change x = a.size + (before.map Numbering.added).sum + i.val
    omega

private theorem baseClause_internal_dest_label {m r : ℕ} (c : Fin m)
    (u : Fin 24) (b : Bool) (internal : u ≠ ThreeOr.clauseStation.exit) :
    let loc := Station.atCell (V := Fin 24) (W := Base.Middle r n) m c
    let num := Numbering.baseNumbering m r n
    (num.encode ((Base.base m r n).dest (loc u) b)).val =
      24 * c.val + (ThreeOr.clauseStation.dest u b).val := by
  let loc := Station.atCell (V := Fin 24) (W := Base.Middle r n) m c
  have localDest : (Base.base m r n).dest (loc u) b = loc (ThreeOr.clauseStation.dest u b) :=
    Station.close_dest_atCell _ _ _ _ _ _ internal
  dsimp only
  rw [localDest, Numbering.encode_baseClauseVertex]

/-- An arc internal to the opened clause cap appears at the corresponding clause labels. -/
theorem mem_directedGraph_clause_cap_arc (F : Formula n) (c : Fin F.length) {u v : Fin 24}
    (arc : v ∈ ThreeOr.capNext u) :
    (24 * c.val + u.val, 24 * c.val + v.val) ∈ (directedGraph F).edges := by
  obtain ⟨internal, b, enabled, dest, slot⟩ := (ThreeOr.mem_capNext_iff u v).mp arc
  let r := (relayNames F).length
  let loc := Station.atCell (V := Fin 24) (W := Base.Middle r n) F.length c
  let g := Base.base F.length r n
  have live : g.enabled (loc u) b = true := by
    simpa only [g, loc, Base.base, Station.close, Station.enabled_atCell] using enabled
  have unchanged (op : Patch (Name F)) (hop : op ∈ routedProgram F) :
      (loc u, b) ∉ (op.map Base.vertex).ports := by
    rw [Patch.ports_map]
    intro mem
    obtain ⟨tag, htag, eq⟩ := List.mem_map.mp mem
    obtain ⟨i, name, site⟩ := Base.vertex_eq_clause (congrArg Prod.fst eq)
    rcases slot with rfl | avoid
    · apply routedProgram_literal_alternate_unused F c i
      refine List.mem_flatMap.mpr ⟨op, hop, ?_⟩
      have bit : tag.2 = true := congrArg Prod.snd eq
      have tag_eq : tag = (.literal c i, true) := Prod.ext name bit
      exact tag_eq ▸ htag
    · exact avoid i site
  have edge := mem_directedGraph_unpatched_slot F (loc u, b) live unchanged
  change (((Numbering.baseNumbering F.length r n).encode (loc u)).val,
    ((Numbering.baseNumbering F.length r n).encode (g.dest (loc u) b)).val) ∈ _ at edge
  rwa [Numbering.encode_baseClauseVertex, baseClause_internal_dest_label c u b internal, dest]
    at edge

private theorem count_listed_arc_eq_one {k : ℕ} (g : SlotGraph (Fin k)) (u v : Fin k)
    (mem : (u.val, v.val) ∈ (listed g).edges)
    (unique : ∀ b b', g.enabled u b = true → g.enabled u b' = true →
      g.dest u b = v → g.dest u b' = v → b = b') :
    (listed g).edges.countP (· == (u.val, v.val)) = 1 := by
  change (u.val, v.val) ∈ (arcs g).map (fun ((a, _), z) => (a.val, z.val)) at mem
  obtain ⟨⟨⟨a, b⟩, z⟩, h, endpoints⟩ := List.mem_map.mp mem
  have src : a = u := Fin.ext (congrArg Prod.fst endpoints)
  have dst : z = v := Fin.ext (congrArg Prod.snd endpoints)
  subst a z
  have live := (mem_arcs g u v b).mp h
  have distinct : (arcs g).Nodup :=
    List.nodup_flatMap_map (List.nodup_finRange _) (fun _ =>
      (show [false, true].Nodup by decide).filter _) (fun _ _ _ _ eq =>
      Prod.mk.inj (congrArg Prod.fst eq))
  rw [listed, List.countP_map]
  refine List.countP_eq_one_of_unique distinct h (beq_iff_eq.mpr rfl) ?_
  rintro ⟨⟨a, bit⟩, z⟩ ha hit
  have eq : (a.val, z.val) = (u.val, v.val) := beq_iff_eq.mp hit
  have src : a = u := Fin.ext (congrArg Prod.fst eq)
  have dst : z = v := Fin.ext (congrArg Prod.snd eq)
  subst a z
  obtain ⟨enabled, dest⟩ := (mem_arcs g u v bit).mp ha
  rw [unique bit b enabled live.1 dest live.2]

private theorem count_listed_program_fresh_arc {V W : Type} [DecidableEq W]
    (g : SlotGraph W) (num : Numbering W) (loc : V → W) (op : Patch V) (after : List (Patch V))
    (unique : Function.Injective (op.map loc).port)
    (x : Fin (Numbering.added (op.map loc))) {y : ℕ}
    (mem : (num.size + x.val, y) ∈
      (listed ((Numbering.program g loc num (op :: after)).renumber
        (patchProgram g loc (op :: after)).graph)).edges) :
    let whole := patchProgram g loc (op :: after)
    let final := Numbering.program g loc num (op :: after)
    (listed (final.renumber whole.graph)).edges.countP (· == (num.size + x.val, y)) = 1 := by
  let p := op.map loc
  let stage := patchProgram g loc [op]
  let a := Numbering.program g loc num [op]
  let whole := patchProgram g loc (op :: after)
  let final := Numbering.program g loc num (op :: after)
  let incl := patchProgramInclusion g loc [op] after
  let grid := final.renumber whole.graph
  obtain ⟨v, vLabel⟩ := exists_program_head_fresh_source g num loc op x
  let src := final.encode (incl v)
  have fresh : num.size ≤ (a.encode v).val := vLabel ▸ Nat.le_add_right _ _
  have srcLabel : src.val = num.size + x.val :=
    (Numbering.program_prefix_val g loc num [op] after v).trans vLabel
  have live (b : Bool) : grid.enabled src b = stage.graph.enabled v b := by
    change whole.graph.enabled (final.decode src) b = _
    dsimp only [src]
    rw [final.left]
    exact patchProgramInclusion_enabled g loc [op] after v b
  have dest (b : Bool) : grid.dest src b = final.encode (incl (stage.graph.dest v b)) := by
    change final.encode (whole.graph.dest (final.decode src) b) = _
    dsimp only [src]
    rw [final.left]
    exact congrArg final.encode (Numbering.program_prefix_fresh_dest g loc num [op]
      after (v, b) fresh)
  have separate (h0 : grid.enabled src false = true) (h1 : grid.enabled src true = true) :
      grid.dest src false ≠ grid.dest src true := by
    rw [live] at h0 h1
    rw [dest, dest]
    intro same
    have mapped := congrArg final.decode same
    simp only [final.left] at mapped
    exact install_fresh_slots_ne g num p unique v fresh h0 h1
      (patchProgramInclusion_injective g loc [op] after mapped)
  change (num.size + x.val, y) ∈ (listed grid).edges at mem
  rw [← srcLabel] at mem
  obtain ⟨b, _, target⟩ := mem_listed_arc_from.mp mem
  change (listed grid).edges.countP (· == (num.size + x.val, y)) = 1
  rw [← srcLabel, ← target]
  refine count_listed_arc_eq_one grid src (grid.dest src b) (target.symm ▸ mem) ?_
  intro c d hc hd dc dd
  cases c <;> cases d
  · rfl
  · exact (separate hc hd (dc.trans dd.symm)).elim
  · exact (separate hd hc (dd.trans dc.symm)).elim
  · rfl

/-- An arc sourced at any added tile vertex occurs exactly once in the listed output. -/
theorem directedGraph_count_added_arc (F : Formula n) {x y : ℕ}
    (added : (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ x)
    (mem : (x, y) ∈ (directedGraph F).edges) :
    (directedGraph F).edges.countP (· == (x, y)) = 1 := by
  rcases directedGraph_source_label_cases F mem with ⟨u, eq⟩ | ⟨before, op, after, i, plan, eq⟩
  · rw [eq] at added
    exact (((Numbering.baseNumbering F.length (relayNames F).length n).encode u).isLt.not_ge
      added).elim
  · let base := Base.base F.length (relayNames F).length n
    let a := Numbering.baseNumbering F.length (relayNames F).length n
    let first := patchProgram base Base.vertex before
    let num := Numbering.program base Base.vertex a before
    let _ := first.decEq
    let loc := first.original ∘ Base.vertex
    have hop : op ∈ routedProgram F := by simp [plan]
    obtain ⟨unique, _⟩ := routedProgram_relocated_ports F before hop
    have ⟨_, size, _⟩ := patch_layout_map op loc
    let i' := i.cast size.symm
    have label : x = num.size + i'.val := by
      rw [eq, Numbering.program_size]
      rfl
    change (x, y) ∈ (listed ((Numbering.program base Base.vertex a (routedProgram F)).renumber
      (patchProgram base Base.vertex (routedProgram F)).graph)).edges at mem
    change (listed ((Numbering.program base Base.vertex a (routedProgram F)).renumber
      (patchProgram base Base.vertex (routedProgram F)).graph)).edges.countP (· == (x, y)) = 1
    rw [plan, listed_program_append, label] at mem ⊢
    exact count_listed_program_fresh_arc first.graph num loc op after unique i' mem

private theorem entryOffset_injective {V : Type} (op : Patch V) :
    Function.Injective op.entryOffset := by
  let lane : Coupling Unit := (((), false), ((), true))
  cases op with
  | single t => exact (show Function.Injective (Patch.single lane).entryOffset by decide +kernel)
  | crossing s t =>
    exact (show Function.Injective (Patch.crossing lane lane).entryOffset by decide +kernel)

private theorem entry_port_eq_of_label {V : Type}
    {before before' after after' : List (Patch V)} {op op' : Patch V}
    {i : Fin op.portCount} {j : Fin op'.portCount}
    (plan : before ++ op :: after = before' ++ op' :: after')
    (label : (before.map Numbering.added).sum + (op.entryOffset i).val =
      (before'.map Numbering.added).sum + (op'.entryOffset j).val) :
    op.port i = op'.port j := by
  have empty_of_overlap {p q : Patch V} {l r d : List (Patch V)} {x y : ℕ}
      (tail : p :: l = d ++ q :: r) (lt : x < Numbering.added p)
      (atIndex : x = (d.map Numbering.added).sum + y) : d = [] := by
    cases d with
    | nil => rfl
    | cons a d =>
      obtain ⟨rfl, _⟩ := List.cons.inj tail
      simp only [List.map_cons, List.sum_cons] at atIndex
      omega
  have same : before = before' := by
    rcases List.append_eq_append_iff.mp plan with
      ⟨d, eq, tail⟩ | ⟨d, eq, tail⟩
    · rw [eq, List.map_append, List.sum_append] at label
      rw [empty_of_overlap tail (op.entryOffset i).isLt
        (y := (op'.entryOffset j).val) (by omega), List.append_nil] at eq
      exact eq.symm
    · rw [eq, List.map_append, List.sum_append] at label
      rw [empty_of_overlap tail (op'.entryOffset j).isLt
        (y := (op.entryOffset i).val) (by omega), List.append_nil] at eq
      exact eq
  subst before'
  obtain ⟨rfl, _⟩ := List.cons.inj (List.append_cancel_left plan)
  exact congrArg op.port (entryOffset_injective op (Fin.ext (by omega)))

/-- An arc ending at any added tile vertex occurs exactly once in the listed output. -/
theorem directedGraph_count_arc_to_added (F : Formula n) {x y : ℕ}
    (added : (Numbering.baseNumbering F.length (relayNames F).length n).size ≤ y)
    (mem : (x, y) ∈ (directedGraph F).edges) :
    (directedGraph F).edges.countP (· == (x, y)) = 1 := by
  let base := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  let out := routedGraph F
  let num := numbering F
  let g := numberedGraph F
  by_cases old : x < a.size
  · let u := a.decode ⟨x, old⟩
    let source := num.encode (out.original u)
    have label : source.val = x :=
      (Numbering.program_old_val base Base.vertex a (routedProgram F) u).trans
        (congrArg Fin.val (a.right ⟨x, old⟩))
    rw [← label] at mem ⊢
    obtain ⟨b, _, dest⟩ := mem_listed_arc_from.mp mem
    let target := g.dest source b
    change target.val = y at dest
    rw [← dest] at mem ⊢
    refine count_listed_arc_eq_one g source target mem fun bit bit' _ _ toTarget toTarget' => ?_
    have recover {t : Bool} (ht : g.dest source t = target) :
        ∃ (before : List (Patch (Name F))) (op : Patch (Name F))
            (after : List (Patch (Name F))) (i : Fin op.portCount),
          routedProgram F = before ++ op :: after ∧
          (Base.vertex (op.port i).1, (op.port i).2) = (u, t) ∧
          target.val = a.size + (before.map Numbering.added).sum + (op.entryOffset i).val := by
      change num.encode (out.graph.dest (num.decode source) t) = target at ht
      dsimp only [source] at ht
      rw [num.left] at ht
      have value := congrArg Fin.val ht
      rcases numbered_base_slot_cases F (u, t) with
        ⟨_, unchanged⟩ | ⟨before, op, after, i, plan, port, _, install⟩
      · have h := added.trans_eq (dest.symm.trans (value.symm.trans unchanged))
        exact ((a.encode (base.dest u t)).isLt.not_ge h).elim
      · exact ⟨before, op, after, i, plan, port, value.symm.trans install⟩
    obtain ⟨before, op, after, i, plan, port, ix⟩ := recover toTarget
    obtain ⟨before', op', after', j, plan', port', jx⟩ := recover toTarget'
    have same := entry_port_eq_of_label (plan.symm.trans plan') (by omega :
      (before.map Numbering.added).sum + (op.entryOffset i).val =
        (before'.map Numbering.added).sum + (op'.entryOffset j).val)
    exact (congrArg Prod.snd port).symm.trans
      ((congrArg Prod.snd same).trans (congrArg Prod.snd port'))
  · exact directedGraph_count_added_arc F (Nat.le_of_not_gt old) mem

/-- An outgoing arc from a base vertex occurs once when the other slot is patched. -/
theorem directedGraph_count_base_arc_of_other_port (F : Formula n)
    (u : Base.Vertex F.length (relayNames F).length n) (bit : Bool)
    (patched : ∃ op ∈ routedProgram F, (u, !bit) ∈ (op.map Base.vertex).ports)
    {y : ℕ}
    (mem : ((Numbering.baseNumbering F.length (relayNames F).length n).encode u |>.val, y) ∈
      (directedGraph F).edges) :
    (directedGraph F).edges.countP
      (· == ((Numbering.baseNumbering F.length (relayNames F).length n).encode u |>.val, y)) =
      1 := by
  let base := Base.base F.length (relayNames F).length n
  let a := Numbering.baseNumbering F.length (relayNames F).length n
  by_cases added : a.size ≤ y
  · exact directedGraph_count_arc_to_added F added mem
  have old : y < a.size := Nat.lt_of_not_ge added
  let out := routedGraph F
  let num := numbering F
  let g := numberedGraph F
  let src := num.encode (out.original u)
  have label : src.val = (a.encode u).val :=
    Numbering.program_old_val base Base.vertex a (routedProgram F) u
  change ((a.encode u).val, y) ∈ (listed g).edges at mem
  change (listed g).edges.countP (· == ((a.encode u).val, y)) = 1
  rw [← label] at mem ⊢
  obtain ⟨b, _, atDest⟩ := mem_listed_arc_from.mp mem
  let target := g.dest src b
  change target.val = y at atDest
  rw [← atDest] at mem ⊢
  refine count_listed_arc_eq_one g src target mem fun t t' _ _ toV toV' => ?_
  have slot {s : Bool} (dest : g.dest src s = target) : s = bit := by
    by_contra he
    have other : s = !bit := by cases bit <;> cases s <;> simp_all
    subst s
    change num.encode (out.graph.dest (num.decode src) (!bit)) = target at dest
    dsimp only [src] at dest
    rw [num.left] at dest
    rcases numbered_base_slot_cases F (u, !bit) with untouched | installed
    · obtain ⟨op, inProgram, atPort⟩ := patched
      exact untouched.1 op inProgram atPort
    · obtain ⟨pre, op, _, i, _, _, _, position⟩ := installed
      have value := congrArg Fin.val dest
      change (num.encode (out.graph.dest (out.original u) (!bit))).val = target.val at value
      change (num.encode (out.graph.dest (out.original u) (!bit))).val =
        a.size + (pre.map Numbering.added).sum + (op.entryOffset i).val at position
      change y < a.size at old
      omega
  exact (slot toV).trans (slot toV').symm

/-- Each clause-cap arc occurs once in the emitted edge list. -/
theorem directedGraph_count_clause_cap_arc (F : Formula n) (c : Fin F.length)
    {u v : Fin 24} (arc : v ∈ ThreeOr.capNext u) :
    (directedGraph F).edges.countP (· == (24 * c.val + u.val, 24 * c.val + v.val)) = 1 := by
  let r := (relayNames F).length
  let loc := Station.atCell (V := Fin 24) (W := Base.Middle r n) F.length c
  let base := Base.base F.length r n
  let original := Numbering.baseNumbering F.length r n
  let out := routedGraph F
  let num := numbering F
  let g := numberedGraph F
  let source := num.encode (out.original (loc u))
  let target := num.encode (out.original (loc v))
  have label (w : Fin 24) : (num.encode (out.original (loc w))).val = 24 * c.val + w.val :=
    (Numbering.program_old_val base Base.vertex original (routedProgram F) (loc w)).trans
      (Numbering.encode_baseClauseVertex c w)
  have mem : (source.val, target.val) ∈ (listed g).edges := by
    rw [label u, label v]
    exact mem_directedGraph_clause_cap_arc F c arc
  rw [← label u, ← label v]
  refine count_listed_arc_eq_one g source target mem fun b b' hb hb' toB toB' => ?_
  have internal := ((ThreeOr.mem_capNext_iff u v).mp arc).1
  have recover {bit : Bool} (en : g.enabled source bit = true)
      (toV : g.dest source bit = target) :
      ThreeOr.clauseStation.enabled u bit = true ∧ ThreeOr.clauseStation.dest u bit = v := by
    change out.graph.enabled (num.decode source) bit = true at en
    change num.encode (out.graph.dest (num.decode source) bit) = target at toV
    dsimp only [source] at en toV
    rw [num.left] at en toV
    have live := (patchProgram_enabled base Base.vertex (routedProgram F) (loc u) bit).symm.trans en
    have enabled : ThreeOr.clauseStation.enabled u bit = true := by
      simpa only [base, loc, Base.base, Station.close, Station.enabled_atCell] using live
    refine ⟨enabled, ?_⟩
    have bound : target.val < original.size := by
      rw [label v, Numbering.base_size]
      have := c.isLt
      have := v.isLt
      omega
    rcases numbered_base_slot_cases F (loc u, bit) with
      ⟨_, old⟩ | ⟨before, op, after, i, _, _, _, added⟩
    · have same := (congrArg Fin.val toV).symm.trans
        (old.trans (baseClause_internal_dest_label (r := r) (n := n) c u bit internal))
      rw [label v] at same
      exact Fin.ext (by omega)
    · have same := (congrArg Fin.val toV).symm.trans added
      change target.val = original.size + (before.map Numbering.added).sum +
        (op.entryOffset i).val at same
      omega
  obtain ⟨enabled, toV⟩ := recover hb toB
  obtain ⟨enabled', toV'⟩ := recover hb' toB'
  have separate : ∀ (station : Fin 24) (zero one : Bool),
      ThreeOr.clauseStation.enabled station zero = true →
      ThreeOr.clauseStation.enabled station one = true →
      ThreeOr.clauseStation.dest station zero = ThreeOr.clauseStation.dest station one →
      zero = one := by decide +kernel
  exact separate u b b' enabled enabled' (toV.trans toV'.symm)

/-- An arc leaving a clause vertex stays in its cap, follows the host bridge at the clause exit,
or follows a literal's bypass into the first-column tile installed on its slot. -/
theorem mem_directedGraph_clause_source_cases (F : Formula n) (c : Fin F.length) (u : Fin 24)
    {y : ℕ} (edge : (24 * c.val + u.val, y) ∈ (directedGraph F).edges) :
    (∃ v ∈ ThreeOr.capNext u, y = 24 * c.val + v.val) ∨
    (u = ThreeOr.clauseStation.exit ∧ y = 24 * (c.val + 1)) ∨
    (∃ literal : Fin 3, u = ThreeOr.site literal ∧
      let out := routedGraph F
      ((numbering F).encode
        (out.graph.dest (out.original (Base.vertex (.literal c literal))) false)).val = y) := by
  let r := (relayNames F).length
  let loc := Station.atCell (V := Fin 24) (W := Base.Middle r n) F.length c
  let num := Numbering.baseNumbering F.length r n
  let g := Base.base F.length r n
  have source : (num.encode (loc u)).val = 24 * c.val + u.val :=
    Numbering.encode_baseClauseVertex c u
  have h := mem_directedGraph_base_source_cases F (loc u) (y := y) (by
    change ((num.encode (loc u)).val, y) ∈ (directedGraph F).edges
    rwa [source])
  obtain ⟨b, live, installed, ⟨avoid, dest⟩ | ⟨before, op, after, i, plan, tag, _, _⟩⟩ := h
  · have enabled : ThreeOr.clauseStation.enabled u b = true := by
      simpa only [loc, Base.base, Station.close, Station.enabled_atCell] using live
    by_cases exit : u = ThreeOr.clauseStation.exit
    · subst u
      have bit : b = false := by cases b <;> first | rfl | contradiction
      subst b
      have law : (num.encode (g.dest (loc ThreeOr.clauseStation.exit) false)).val =
          24 * (c.val + 1) := Numbering.encode_baseClauseExit_dest c
      exact Or.inr (Or.inl ⟨rfl, dest.trans law⟩)
    · have allowed : b = true ∨ ∀ i : Fin 3, u ≠ ThreeOr.site i := by
        cases b
        · refine Or.inr fun i eq => ?_
          obtain ⟨op, hop, mem⟩ := List.mem_flatMap.mp (routedProgram_literal_bypass_used F c i)
          apply avoid op hop
          rw [Patch.ports_map]
          exact List.mem_map.mpr ⟨(.literal c i, false), mem, by rw [eq]; rfl⟩
        · exact Or.inl rfl
      let v := ThreeOr.clauseStation.dest u b
      have destLabel := dest.trans (baseClause_internal_dest_label (r := r) (n := n) c u b exit)
      exact Or.inl ⟨v, (ThreeOr.mem_capNext_iff u v).mpr ⟨exit, b, enabled, rfl, allowed⟩,
        destLabel⟩
  · obtain ⟨literal, name, site⟩ := Base.vertex_eq_clause (congrArg Prod.fst tag)
    have bit : (op.port i).2 = b := congrArg Prod.snd tag
    have slot : op.port i = (.literal c literal, b) := Prod.ext name bit
    have basic : b = false := by
      cases b
      · rfl
      · exfalso
        refine routedProgram_literal_alternate_unused F c literal (List.mem_flatMap.mpr ?_)
        exact ⟨op, by simp [plan], slot ▸ List.getElem_mem i.isLt⟩
    refine Or.inr (Or.inr ⟨literal, site, ?_⟩)
    simpa only [loc, site, basic, Base.vertex] using installed

-- In the empty formula's spare pair, only the untouched alternate arc from zero
-- can end at a base vertex. The patched basic arc instead enters a tile.
private example (y : ℕ) (hy : y < 4) (edge : (0, y) ∈ (directedGraph ([] : Formula 0)).edges) :
    y = 1 := by
  let F : Formula 0 := []
  let a := Numbering.baseNumbering F.length (relayNames F).length 0
  let v : Name F := Base.signedVariable 0 true
  have source : (a.encode (Base.vertex v)).val = 0 := by
    change ((Numbering.baseNumbering F.length (relayNames F).length 0).encode
      (Base.vertex v)).val = 0
    rw [Numbering.encode_baseVertex]
    simp [v, Numbering.branchNumber_signedVariable, relay_count, F]
  have h := mem_directedGraph_base_source_cases F (Base.vertex v) (y := y) (by
    change ((a.encode (Base.vertex v)).val, y) ∈ (directedGraph F).edges
    rwa [source])
  dsimp only at h
  obtain ⟨b, _, _, ⟨_, target⟩ | ⟨before, op, after, i, _, _, _, target⟩⟩ := h
  · rw [show (Base.vertex v) = Base.vertex (Base.signedVariable 0 true) from rfl,
      Numbering.encode_baseSignedVariable_dest] at target
    simpa [Numbering.branchNumber_signedVariable, relay_count, F] using target
  · have size : a.size = 4 := by simp [a, Numbering.base_size, relay_count, F]
    change y = a.size + (before.map Numbering.added).sum + (op.entryOffset i).val at target
    omega

-- Reusing both slots of a relay in a second patch preserves the orientation of the first tile.
private example :
    let g := doubleStation.close
    let op : Patch (Fin 2) := .single ((0, false), (0, true))
    let base := Numbering.fin 2
    let out := patchProgram g id [op, op]
    let num := Numbering.program g id base [op, op]
    (2, 6) ∈ (listed (num.renumber out.graph)).edges ∧
      (6, 2) ∉ (listed (num.renumber out.graph)).edges := by
  let g := doubleStation.close
  let op : Patch (Fin 2) := .single ((0, false), (0, true))
  have unique : Function.Injective (op.map id).port := by decide
  have live : ∀ i, g.enabled ((op.map id).port i).1 ((op.map id).port i).2 = true := by decide
  have tile := mem_listed_program_internal_tile_arc g (Numbering.fin 2) id op [op] unique live
  refine ⟨(tile ⟨0, by decide⟩ ⟨4, by decide⟩).mpr ?_, ?_⟩
  · change (4, 8) ∈ ExclusiveOr.slabGraph.edges
    rw [ExclusiveOr.slabGraph_eq_listed]
    exact (@mem_listed_arc 12 _ 4 8).mpr ⟨false, rfl, rfl⟩
  · intro h
    have bad := (tile ⟨4, by decide⟩ ⟨0, by decide⟩).mp h
    change (8, 4) ∈ ExclusiveOr.slabGraph.edges at bad
    rw [ExclusiveOr.slabGraph_eq_listed] at bad
    rcases (@mem_listed_arc 12 _ 8 4).mp bad with ⟨b, _, eq⟩
    cases b <;> contradiction

-- The later tile's exit targets the earlier tile's entry when both replace that slot.
private example :
    let g := doubleStation.close
    let op : Patch (Fin 2) := .single ((0, false), (0, true))
    let first := patchProgram g id [op]
    let firstNum := Numbering.program g id (Numbering.fin 2) [op]
    let out := patchProgram g id [op, op]
    let num := Numbering.program g id (Numbering.fin 2) [op, op]
    (0, 10) ∈ (listed (num.renumber out.graph)).edges ∧
      (13, 2) ∈ (listed (num.renumber out.graph)).edges ∧
      (5, 1) ∈ (listed (num.renumber out.graph)).edges ∧
      (∃ i : Fin op.portCount, (op.exitOffset i).val = 3 ∧
        (firstNum.encode
          (first.graph.dest (first.original (op.port i).1) (op.port i).2)).val = 2) := by
  let g := doubleStation.close
  let op : Patch (Fin 2) := .single ((0, false), (0, true))
  let base := Numbering.fin 2
  let first := patchProgram g id [op]
  let firstNum := Numbering.program g id base [op]
  let _ := first.decEq
  let loc := first.original ∘ id
  have unique : Function.Injective (op.map id).port := by decide
  have live : ∀ i, g.enabled ((op.map id).port i).1 ((op.map id).port i).2 = true := by decide
  have unique' : Function.Injective (op.map loc).port := by decide
  have live' : ∀ i, first.graph.enabled ((op.map loc).port i).1 ((op.map loc).port i).2 = true :=
    by decide
  have link := mem_listed_program_head_port_exit first.graph firstNum loc op [] unique' live'
    ⟨0, by decide⟩
  refine ⟨mem_listed_program_head_port_entry first.graph firstNum loc op [] unique' live'
      ⟨0, by decide⟩ (by simp),
    link, mem_listed_program_head_port_exit g base id op [op] unique live ⟨0, by decide⟩, ?_⟩
  obtain ⟨k, hk, _⟩ | ⟨i, hi, hk⟩ :=
    mem_listed_program_fresh_source_cases first.graph firstNum loc op [] unique'
      ⟨3, by decide⟩ (y := 2) link
  · change 2 = 10 + k.val at hk
    omega
  · let j : Fin op.portCount := i
    obtain ⟨tag, _, exit⟩ := patch_port_map op loc j
    change (op.map loc).port i = (loc (op.port j).1, (op.port j).2) at tag
    rw [tag] at hk
    exact ⟨j, exit.symm.trans (congrArg Fin.val hi).symm, hk.symm⟩

-- In a clause with three copies of one literal, the middle fan tile exits to the
-- tile for the last occurrence, as both replace the positive variable's alternate slot.
private example :
    let F : Formula 1 := [fun _ => (0, true)]
    let before := (List.finRange (columns F)).flatMap fun k =>
      slabOps (k.val % 2 == 0) (spanLink F k)
        ((scheduleLayers F)[k.val]?.getD []) (orderAt F k.val)
    let a := Numbering.baseNumbering F.length (relayNames F).length 1
    let fanOffset := a.size + (before.map Numbering.added).sum
    (fanOffset + 12, fanOffset + 7) ∈ (directedGraph F).edges := by
  intro F before a fanOffset
  let older : Patch (Name F) := .single (fanLink F (⟨0, by decide⟩, 2))
  let newer : Patch (Name F) := .single (fanLink F (⟨0, by decide⟩, 1))
  let after : List (Patch (Name F)) :=
    [.single (fanLink F (⟨0, by decide⟩, 0)), .single (Base.variableLink 0), .single Base.spareLink]
  have plan : routedProgram F = (before ++ [older]) ++ newer :: after := by
    change ((before ++ (grouped F).reverse.map (fun o => .single (fanLink F o))) ++ _) ++ _ =
      (before ++ [older]) ++ newer :: after
    simp only [List.append_assoc]
    rfl
  have edge := mem_directedGraph_tile_exit_to_entry F before [] after older newer plan
    ⟨1, by decide⟩ ⟨1, by decide⟩ rfl (by simp)
  change (a.size + ((before ++ [older]).map Numbering.added).sum + 4,
    a.size + (before.map Numbering.added).sum + 7) ∈ _ at edge
  simpa only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, older, Numbering.added, Nat.add_zero, Nat.add_assoc, fanOffset] using edge

end Cslib.Complexity.Plesnik.Layout
