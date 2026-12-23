/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.PRAM.Unification.BinaryFinish
import CslibFrontier.Algorithms.PRAM.Unification.ExclusivePublication
import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ColeProposals
import CslibFrontier.Foundations.TermRewriting.TermGraph
meta import CslibFrontier.Algorithms.PRAM.Unification.BinaryFinish
meta import CslibFrontier.Algorithms.PRAM.Unification.ExclusivePublication
meta import CslibFrontier.Algorithms.PRAM.ComponentLabeling.ColeProposals

/-! Executable checks of Huet saturation and the finite binary quotient. -/

-- The fixtures are local to these checks.
set_option linter.privateModule false
set_option linter.hashCommand false

open Cslib.PRAM

namespace CslibFrontierTests.PRAM.ChildRequests

open Cslib.PRAM.ChildRequests

private def exampleLayout : Layout 3 4 46 := ⟨9, by decide⟩

private def exampleMemory : Memory 46 6 :=
  let words := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 1, 1, 2, 1, 1, 0, 0, 2, 4,
    0, 0, 1, 1, 0, 1, 0, 1, 2, 1, 0, 2,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9]
  fun a => ⟨(words[a.val]?.getD 0) % 64, Nat.mod_lt _ (by decide)⟩

private def exampleOutput (result : Result 46 6) : (List ℕ × List ℕ × List ℕ) × ℕ × Usage :=
  ((List.ofFn fun j => (result.memory (exampleLayout.components.left.cell j)).val,
    List.ofFn fun j => (result.memory (exampleLayout.components.right.cell j)).val,
    List.ofFn fun j => (result.memory (exampleLayout.components.flags.cell j)).val),
    (result.memory 45).val, result.usage)

-- Vertex 1 shares vertex 0's anchor. Its two slots request (0, 2) and (2, 1),
-- in different current classes. The variable's class uses the unused sentinel,
-- and two processors are idle. The last cell is outside the kernel's prefix.
#guard ((emit (P := 6) exampleLayout).run .crew exampleMemory).map exampleOutput =
    some (([2, 1, 0, 2], [2, 1, 2, 1], [0, 0, 1, 1]), 9, ⟨46, 175, 62⟩)

-- The last slot is padding owned by a variable. Its unusable anchor would
-- overflow a six-bit address if the disabled branch followed it.
private def paddedMemory : Memory 46 6 := fun a =>
  if a = 28 then ⟨4, by decide⟩ else if a = 24 then ⟨2, by decide⟩
  else if a = 11 then ⟨63, by decide⟩ else exampleMemory a

#guard ((emit (P := 6) exampleLayout).run .minCrcw paddedMemory).map exampleOutput =
    some (([2, 1, 0, 2], [2, 1, 2, 2], [0, 0, 1, 0]), 9, ⟨46, 160, 62⟩)

-- The last request has endpoints 1 and 0. Its flag reaches the highest
-- address of a five-bit machine, even though the size 32 is not a word.
private example (rule : WriteRule) :
    let layout : Layout 2 3 32 := ⟨6, by decide⟩
    let memory : Memory 32 5 := fun a =>
      if a = 9 ∨ a = 22 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    (emit (P := 3) layout).FramedSpec rule memory layout.outputs
      ⟨46, 132, 44⟩ (fun m => (m 31).val = 1) := by
  intro layout memory
  let input : Inputs 2 3 :=
    ⟨id, fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0, fun j => if j = 2 then 1 else 0⟩
  have bounds : Bounds input := ⟨by decide, by decide⟩
  have reads : layout.Reads input memory := by
    constructor <;> decide
  exact (emit_spec le_rfl layout input bounds memory (by decide) reads rule).map
    fun {_} done => done.flag 2

end CslibFrontierTests.PRAM.ChildRequests

namespace CslibFrontierTests.PRAM.ClashFlags

open Cslib.PRAM.ClashFlags

private def exampleLayout : ChildRequests.Layout 3 0 25 := ⟨9, by decide⟩

private def exampleMemory : Memory 25 5 :=
  let words := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 1, 1, 2, 4, 5, 0, 3, 0, 0,
    7, 7, 7, 9]
  fun a => ⟨(words[a.val]?.getD 0) % 32, Nat.mod_lt _ (by decide)⟩

private def flags : Block 3 25 := ⟨21, by decide⟩

-- Vertices zero and one have unequal constructor tags in the same class.
-- The variable's class has sentinel anchor 3. Treating it as a vertex would
-- incorrectly read cell 18, which holds a nonzero word.
#guard ((stage 5 exampleLayout flags).run .crew exampleMemory).map (fun result =>
      (List.ofFn (fun i : Fin 3 => (result.memory (flags.cell i)).val),
        (result.memory 24).val, result.usage)) =
      some ([0, 1, 0], 9, ⟨19, 43, 35⟩)

end CslibFrontierTests.PRAM.ClashFlags

namespace CslibFrontierTests.PRAM.Saturation

open Cslib.TermRewriting RankedTermGraph RankedTermGraph.Parallel

private def layout : RoundLayout 4 2 64 where
  graph := ⟨0, by decide⟩
  exponent := 2
  flags := ⟨28, by decide⟩
  flagsAfter := by decide
  flagsFit := by decide
  running := 32
  clash := 33
  runningAfter := by decide
  clashAfter := by decide

private def kernels : layout.Kernels .minCrcw 10 6 :=
  layout.crcwKernels 40 (by decide) (by decide) (by decide)

private def exampleMemory (tag₁ tag₂ tag₃ : ℕ) : Memory 64 6 :=
  let words := #[0, 0, 0, 0, 0, 0, 2, 3, 1, tag₁, tag₂, tag₃, 0, 1, 2, 2,
    0, 1, 0, 0, 2, 3]
  fun a => ⟨(if a = 32 then 1 else if a = 39 then 7 else words[a.val]?.getD 0) % 64,
    Nat.mod_lt _ (by decide)⟩

private def execute (fuel tag₁ tag₂ tag₃ : ℕ) :
    Option (List ℕ × List ℕ × ℕ × ℕ × ℕ × Usage) :=
  ((layout.saturate kernels fuel).run .minCrcw (exampleMemory tag₁ tag₂ tag₃)).map fun out =>
    (List.ofFn fun i => (out.memory (layout.graph.components.labels.cell i)).val,
     List.ofFn fun i => (out.memory (layout.graph.anchors.cell i)).val,
     (out.memory layout.running).val, (out.memory layout.clash).val, (out.memory 39).val,
     out.usage)

-- The initial equation is f(x) = f(y). The input labels already identify
-- both roots. One update identifies x and y. A second round observes stability.
-- The variable class retains the sentinel 4, and cell 39 is outside the workspace.
#guard execute 5 1 0 0 = some ([0, 0, 2, 2], [0, 4, 4, 4], 0, 0, 7, ⟨453, 1163, 94⟩)
#guard execute 1 1 0 0 = none

-- Different root tags reject immediately. Different constants in place of
-- the two variables reject only after the equation on children takes effect.
#guard execute 5 2 0 0 = some ([0, 0, 2, 3], [0, 4, 4, 4], 0, 1, 7, ⟨71, 144, 76⟩)
#guard execute 5 1 2 3 = some ([0, 0, 2, 2], [0, 4, 2, 4], 0, 1, 7, ⟨387, 1109, 94⟩)

-- Apply the public theorem to the first example, including the concrete
-- representation proof and the frame for cell 39.
private def graph : RankedTermGraph (TermGraph.language Unit) (Fin 4) where
  node i := if h : i.val < 2 then .app (arity := 1) () (fun _ => ⟨2 + i.val, by omega⟩)
    else .var

private def input : ChildRequests.Inputs 4 2 where
  label i := if i.val < 2 then 0 else i
  anchor _ := 0
  start i := min i.val 2
  owner j := j.castAdd 2
  ordinal _ := 0
  child j := Fin.natAdd 2 j

private def tags (i : Fin 4) : ℕ := if i.val < 2 then 1 else 0

private theorem packed : Packed graph input where
  slot := by
    intro a arity f xs ha i
    dsimp only [graph] at ha
    split at ha
    · rename_i h
      cases ha
      rw [Fin.fin_one_eq_zero i]
      exact ⟨⟨a.val, h⟩, (min_eq_left h.le).symm, rfl, rfl, rfl⟩
    · cases ha
  argument j _ := by
    refine ⟨1, (), fun _ => Fin.natAdd 2 j, 0, ?_, ?_, rfl, rfl⟩
    · dsimp only [graph, input]
      rw [dite_eq_left (show (j.castAdd 2).val < 2 from j.isLt)]
      rfl
    · exact (min_eq_left j.isLt.le).symm

private theorem encoding : TagEncoding graph tags where
  zero i := by simp [tags, graph]
  same := by
    intro i j a b f g xs ys hi hj
    dsimp only [graph] at hi hj
    split at hi <;> cases hi
    split at hj <;> cases hj
    simp_all [tags]

private theorem initial : Setoid.ker input.label = graph.rounds [(0, 1)] 0 := by
  apply le_antisymm
  · intro i j eq
    change input.label i = input.label j at eq
    have edge := graph.rounds_request [(0, 1)] 0 (a := 0) (b := 1) (by simp)
    have one : 0 = i ∧ 1 = j ∨ 1 = i ∧ 0 = j ∨ i = j := by
      simp only [input] at eq
      split at eq <;> split at eq <;> omega
    rcases one with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
    · exact edge
    · exact (graph.rounds [(0, 1)] 0).symm edge
    · exact (graph.rounds [(0, 1)] 0).refl _
  · apply Setoid.eqvGen_le
    intro i j h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    rfl

private example :
    ∃ out, (layout.saturate kernels 5).run .minCrcw (exampleMemory 1 0 0) = some out ∧
      out.memory (layout.graph.components.labels.cell 2) =
        out.memory (layout.graph.components.labels.cell 3) ∧
      (out.memory 39).val = 7 := by
  have static : layout.StaticReads input tags (exampleMemory 1 0 0) := by
    unfold RoundLayout.StaticReads
    decide
  have labels : layout.graph.components.ReadsFlatLabels (exampleMemory 1 0 0) input.label := by
    unfold ComponentLabeling.Layout.ReadsFlatLabels
    decide
  obtain ⟨out, run, frame, _, next, reads, done, _⟩ := layout.saturate_minCrcw 40
    (by decide) (by decide) (P := 10) (by decide) (by decide) graph [(0, 1)] _
    (by decide) input packed encoding static labels initial rfl rfl
  have free := graph.clashFree_of_single_symbol (arity := 1) () (by
    intro i
    dsimp [graph]
    split
    · exact .inr ⟨_, rfl⟩
    · exact .inl rfl) (graph.closure [(0, 1)])
  have eq : Setoid.ker next = graph.closure [(0, 1)] := by
    generalize hc : (out.memory layout.clash).val = k at done
    cases done with
    | closed h => exact h
    | clash h => exact (h free).elim
  have merged : Setoid.ker next 2 3 := by
    rw [eq]
    exact graph.closure_childClosed [(0, 1)] (left := 0) (right := 1) (f := ())
      (xs := fun _ : Fin 1 => 2) (ys := fun _ => 3) rfl rfl (closure_request (by simp)) 0
  refine ⟨out, run, Subtype.ext ?_, ?_⟩
  · rw [reads.1, reads.1, show next 2 = next 3 from merged]
  · have outside : (39 : Fin 64) ∉ kernels.writes := by
      simp only [kernels, RoundLayout.Kernels.writes, RoundLayout.crcwKernels,
        ChildRequests.Layout.outputs, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
        Block.mem_range_cell, ComponentLabeling.LiuTarjan.Workspace.scratch, Set.mem_ofPred_eq]
      decide
    rw [frame outside]
    rfl

end CslibFrontierTests.PRAM.Saturation

namespace CslibFrontierTests.PRAM.Peeling

private def snapshotLayout : BinaryPeelingLayout 2 9 :=
  ⟨⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩⟩

private def snapshotMemory : Memory 9 4 :=
  fun a => if a.val = 1 then ⟨1, by decide⟩ else
    if a.val = 8 then ⟨9, by decide⟩ else ⟨0, by decide⟩

-- The arrow points to the leaf twice. It sees the old zero mark on the leaf.
#guard ((peelingStage snapshotLayout : Stage 3).run .crew snapshotMemory).map
      (fun out => (List.ofFn fun i => (out.memory i).val, out.usage)) =
        some ([0, 1, 0, 0, 0, 0, 1, 0, 9], ⟨17, 23, 15⟩)

end CslibFrontierTests.PRAM.Peeling

namespace CslibFrontierTests.PRAM.Finite

open Cslib.TermRewriting RankedTermGraph RankedTermGraph.Parallel

private def layout : FinishLayout 3 2 64 where
  round := ⟨⟨0, by decide⟩, 2, ⟨24, by decide⟩, by decide, by decide,
    28, 29, by decide, by decide⟩
  base := 52
  capacity := by decide
  fresh := by decide

-- Vertex 0 is f(1, 2). If 0 and 1 start in the same class the quotient
-- has a self-loop even though the input is a tree. Scratch starts dirty.
private def snapshot (label : ℕ) : Memory 64 6 :=
  let words := #[0, 0, 0, 0, label, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2]
  fun a => ⟨(if a = 28 then 1 else if a = 29 then 0 else words[a.val]?.getD 63) % 64,
    Nat.mod_lt _ (by decide)⟩

private def execute (label : ℕ) : Option (ℕ × List ℕ × List ℕ × List ℕ) :=
  let kernels := layout.round.crcwKernels (P := 8) (w := 6) 45 (by decide) (by decide) (by decide)
  ((layout.solve kernels 4).run .minCrcw (snapshot label)).map fun out =>
    let column (b : Block 3 64) := List.ofFn fun i => (out.memory (b.cell i)).val
    ((out.memory layout.peel.flagRoot).val, column layout.round.graph.components.labels,
      column layout.peel.binary.tag,
      [ (out.memory (layout.peel.binary.left.cell 0)).val,
        (out.memory (layout.peel.binary.right.cell 0)).val ] ++ column layout.peel.binary.done)

-- The last mark occupies address 63. On the cyclic input both leaves
-- finish, including the unused address, and the next wave stalls.
#guard execute 1 = some (0, [0, 1, 2], [1, 0, 0], [1, 2, 1, 1, 1])
#guard execute 0 = some (1, [0, 0, 2], [1, 0, 0], [0, 2, 0, 1, 1])

-- This one-vertex graph has two copies of its self-loop. Use the public
-- theorem to derive the rejection bit with no equations or clash.
private example :
    let l : FinishLayout 1 2 32 :=
      ⟨⟨⟨0, by decide⟩, 1, ⟨16, by decide⟩, by decide, by decide, 18, 19,
        by decide, by decide⟩, 23, by decide, by decide⟩
    let kernels := l.round.crcwKernels (P := 4) (w := 5) 23 (by decide) (by decide) (by decide)
    let memory : Memory 32 5 := fun i =>
      if i = 2 ∨ i = 7 ∨ i = 18 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    ∃ out, (l.solve kernels 2).run .minCrcw memory = some out ∧
      (out.memory l.peel.flagRoot).val = 1 := by
  intro l kernels memory
  let graph : RankedTermGraph (TermGraph.language Unit) (Fin 1) :=
    ⟨fun _ => .app (arity := 2) () (fun _ => 0)⟩
  let input : ChildRequests.Inputs 1 2 :=
    ⟨id, fun _ => 0, fun _ => 0, fun _ => 0, Fin.val, fun _ => 0⟩
  have packed : Packed graph input := by
    constructor
    · intro a arity f xs ha i
      cases ha
      exact ⟨i, (Nat.zero_add i.val).symm, Subsingleton.elim _ _, rfl, rfl⟩
    · intro j _
      exact ⟨2, (), fun _ => 0, j, rfl, (Nat.zero_add j.val).symm, rfl, rfl⟩
  have encoding : TagEncoding graph (fun _ => 1) := by
    constructor
    · intro i
      simp [graph]
    · intro i j a b f g xs ys hi hj
      cases hi
      cases hj
      simp
  have static : l.round.StaticReads input (fun _ => 1) memory := by
    unfold RoundLayout.StaticReads
    decide
  have labels : l.round.graph.components.ReadsFlatLabels memory input.label := by
    unfold ComponentLabeling.Layout.ReadsFlatLabels
    decide
  have initial : Setoid.ker input.label = graph.rounds [] 0 := by
    apply Setoid.ext
    intro i j
    rw [Subsingleton.elim j i]
    exact iff_of_true rfl ((graph.rounds [] 0).refl _)
  obtain ⟨_, out, run, _, _, result⟩ := l.solve_minCrcw (P := 4)
    (by decide) (by decide) (by decide) graph () (fun _ => .inr ⟨_, rfl⟩) [] memory
    (by decide) input packed encoding static labels initial rfl rfl
  refine ⟨out, run, ?_⟩
  have reject : (out.memory l.peel.flagRoot).val ≠ 0 := by
    rw [ne_eq, result.accepts_iff_model]
    rintro ⟨_, model⟩
    exact model.acyclic_child.irrefl 0 (.single ⟨2, (), fun _ => 0, rfl, 0, rfl⟩)
  have := result.bit
  omega

-- The empty table starts at the exclusive end of memory and needs no wave.
#guard
  let l : PeelControllerLayout 0 0 2 :=
    ⟨⟨0, by decide⟩, ⟨1, by decide⟩, 2, by decide, by decide, by decide, by decide⟩
  ((peelLoop l : Program 1).run .crew (fun _ => (⟨1, by decide⟩ : Word 1))).map
    (fun out => ((out.memory l.flagRoot).val, out.usage)) = some (0, ⟨11, 11, 4⟩)

end CslibFrontierTests.PRAM.Finite

namespace CslibFrontierTests.PRAM.Exclusive

open Cslib.PRAM.ComponentLabeling.MinimumScatter
open Cslib.TermRewriting.RankedTermGraph.Parallel

private def graph : ChildRequests.Layout 3 0 128 := ⟨108, by decide⟩
private def columns : Columns 3 128 := ⟨⟨96, by decide⟩, ⟨99, by decide⟩⟩
private def pool : Block (Cole.permutationWords 3) 128 := ⟨0, by decide⟩

private def sorter : Sorter columns (Set.range pool.cell) 3 56 7 :=
  coleProposalSorter columns pool (Block.cells_disjoint_of_before (by decide))
    (Disjoint.union_left (Block.cells_disjoint_of_before (by decide)).symm
      (Block.cells_disjoint_of_before (by decide)).symm) (by decide) (by decide)

private def memory : Memory 128 7 := fun i =>
  let words := #[1, 3, 1, 2, 127, 0, 0, 0, 0, 0, 0, 0, 9, 8, 7, 2, 1, 2, 4, 0, 5]
  ⟨(if i.val < 96 then 113 else words[i.val - 96]?.getD 113) % 128, Nat.mod_lt _ (by decide)⟩

private def observe (p : Program 56) (rule : WriteRule) : Option (List ℕ) :=
  (p.run rule memory).map fun out => List.ofFn fun i => (out.memory (graph.anchors.cell i)).val

-- The live proposals collide at cell 109. Only the minimum-write rule accepts
-- them directly. The disabled row carries 127 and comes first after sorting.
#guard observe (crcw columns graph.anchors) .minCrcw = some [9, 0, 7]
#guard observe (crcw columns graph.anchors) .crew = none
#guard observe (sorter.scatter graph.anchors) .crew = some [9, 0, 7]

-- The same sorter publishes constructors 0 and 2 at label 2. An unused label and
-- a class containing only a variable both receive the sentinel. Scratch precedes the graph.
#guard
  let publish : Publisher graph Set.univ .crew 56 7 :=
    Publisher.crew (by decide) sorter (Block.cells_disjoint_of_before (by decide))
      (Set.subset_univ _) (Disjoint.union_left
        (Disjoint.union_left (Block.cells_disjoint_of_before (by decide))
          (Block.cells_disjoint_of_before (by decide)))
        (Block.cells_disjoint_of_before (by decide)))
  (publish.code.run .crew memory).map (fun out =>
    (List.ofFn fun i => (out.memory (graph.anchors.cell i)).val,
     (out.memory (graph.tag 2)).val, (out.memory 127).val)) = some ([3, 3, 0], 5, 113)

end CslibFrontierTests.PRAM.Exclusive
