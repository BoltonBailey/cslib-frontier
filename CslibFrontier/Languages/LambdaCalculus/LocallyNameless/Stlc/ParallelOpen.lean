/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.OpenResources
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelMinCRCW
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelCREW
import CslibFrontier.Algorithms.PRAM.Unification.ExclusivePublication

/-!
# Open STLC inference with minimum or exclusive writes

Both solvers reuse the closed machines' processor pools, shared space,
word widths and bounds on peak live words. The extra pass over atoms
needs at most `58 * clog₂(n + 2)` additional steps with minimum writes
and `26142 * clog₂(n + 2)` with exclusive writes. The latter pass reuses
the Cole sort workspace after the table of descriptors.

## Main results

* `OpenSolver.compact` supplies a common layout for both machines, proves
  the resource bounds on all inputs, and ties successful runs at depth
  *D* to the complete joint assignment and `D + 1` peeling waves.
* `OpenSolver.both` applies the same bounds to any supplied layout.
* `OpenSolver.compact_named` starts with an ordinary locally closed term.
* `openMinCrcwSolver` and `openCrewSolver` provide `OpenSolver.spec` and
  `OpenSolver.of_openPrincipalDepth` for validated, scope-resolved inputs.
  There are *n* rows in all, counting occurrences and the shared type graph.
  The program also takes the number of atoms as a dimension.
  The final reduction can overwrite the input. To recover all types, retain
  the source slot-to-port map (or the corresponding layout), the context
  roots and the atom dictionary. The stated costs exclude this caller data,
  constructing or validating the input, generating and storing the program,
  and expanding inferred types into trees.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph

open PRAM TermRewriting.RankedTermGraph.Parallel

open PRAM.ComponentLabeling.LiuTarjan PRAM.ComponentLabeling.MinimumScatter

variable {n M w : ℕ}

/-- Minimum publication writes only the anchor block. -/
@[expose] def openMinCrcwSolver (fit : crcwWorkspaceWords n ≤ M) (width : M ≤ 2 ^ w) :
    OpenSolver .minCrcw n M (16 * (n + 1)) w where
  binary := minCrcwSolver fit width
  publish := .minCrcw (by omega)
  publishFactor := 14
  bounds := by
    rw [Publisher.minCrcw_limit]
    have pos : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (b := 2) (by decide) (by omega)
    simp only [minCrcwSolver]
    omega

/-- At the end of binary solving, `12 * n` of the labeler's `19 * n`
temporary words hold the descriptor table. Two new columns of `3 * n`
words each fit below the original sorting workspace. -/
def crewAtomPublisher (fit : crewWorkspaceWords n ≤ M)
    (width : crewWordBound n M ≤ 2 ^ w) :
    Publisher (workspace n M (crewWorkspace_fixedFits fit)).finish.round.graph
      (atomScratch n M) .crew (crewWorkers n) w :=
  let graph := (workspace n M (crewWorkspace_fixedFits fit)).finish.round.graph
  have len : 3 * n ≤ 8 * n := by omega
  have pad : Cole.padded (3 * n) ≤ Cole.padded (8 * n) :=
    Nat.pow_le_pow_right (by decide) (Nat.clog_mono_right 2 len)
  have space : Cole.permutationWords (3 * n) ≤ Cole.permutationWords (8 * n) := by
    rw [Cole.permutationWords_eq, Cole.permutationWords_eq]
    exact Nat.mul_le_mul_left _ pad
  have room : workspaceWords n + 2 * (3 * n) ≤ crcwWorkspaceWords n := by
    unfold workspaceWords crcwWorkspaceWords workspaceSize
    omega
  have before : workspaceWords n + 2 * (3 * n) ≤ M :=
    room.trans ((Nat.le_add_right _ _).trans fit)
  let columns : Columns (3 * n) M := ⟨⟨workspaceWords n, by omega⟩,
    ⟨workspaceWords n + 3 * n, by omega⟩⟩
  let sort : Block (Cole.permutationWords (3 * n)) M :=
    ⟨crcwWorkspaceWords n, (Nat.add_le_add_left space _).trans fit⟩
  have distinct : Disjoint (Set.range columns.target.cell) (Set.range columns.candidate.cell) :=
    Block.cells_disjoint_of_before le_rfl
  have apart : Disjoint columns.cells (Set.range sort.cell) := by
    apply Disjoint.union_left <;> apply Block.cells_disjoint_of_before <;>
      dsimp only [columns, sort] <;> omega
  have inside : columns.cells ∪ Set.range sort.cell ⊆ atomScratch n M := by
    rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) <;>
      simp only [columns, sort, Block.cell, atomScratch, Set.mem_ofPred_eq] <;> omega
  have safe : Disjoint (atomScratch n M) (Set.range graph.anchors.cell) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨i, rfl⟩
    simp only [graph, workspace, ChildRequests.Layout.anchors, Block.cell, atomScratch,
      Set.mem_ofPred_eq, workspaceWords, tableBase] at h
    have := Nat.two_pow_pos (scratchExponent n)
    omega
  have workers : 7 * Cole.bankSize (Nat.clog 2 (3 * n)) ≤ crewWorkers n := by
    rw [Cole.bankSize, Nat.pow_succ, crewWorkers]
    change 7 * (Cole.padded (3 * n) * 2) ≤ _
    omega
  have keys := (Nat.mul_le_mul_left _ pad).trans ((le_max_right _ _).trans width)
  let sorter := coleProposalSorter columns sort distinct apart workers keys
  Publisher.crew (by unfold crewWorkers; omega) sorter distinct inside (safe.mono_left inside)

/-- Exclusive publication reuses the record sorter with `3 * n` proposals. -/
@[expose] def openCrewSolver (fit : crewWorkspaceWords n ≤ M)
    (width : crewWordBound n M ≤ 2 ^ w) : OpenSolver .crew n M (crewWorkers n) w where
  binary := crewSolver fit width
  publish := crewAtomPublisher fit width
  publishFactor := 26098
  bounds := by
    let sort := Cole.recordLimit (3 * n) 2 M 11 3
    have limit : (crewAtomPublisher fit width).limit =
        ⟨30 + sort.time, 4 + 26 * (3 * n) + sort.work, max (M + 2 * (3 * n)) sort.liveWords⟩ := by
      refine (Publisher.crew_limit _ _ _ _ _).trans ?_
      exact congrArg (fun u : Usage =>
        (⟨30 + u.time, 4 + 26 * (3 * n) + u.work, max (M + 2 * (3 * n)) u.liveWords⟩ : Usage))
        (coleProposalSorter_limit _ _ _ _ _ _)
    rw [limit]
    have small := input_log_bound (n := n) (slots := 3 * n) (by omega)
    have pos : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (b := 2) (by decide) (by omega)
    have space := crewRecordLimit_space (M := M) (n := n) (slots := 3 * n) (by omega)
    dsimp only [sort, crewSolver]
    rw [Cole.recordLimit_time]
    omega

open Untyped

namespace OpenSolver

variable {Var Base F : Type*} [DecidableEq Var] {Δ : List (Ty (Base ⊕ F))} {t : Term Var}
  {k P S : ℕ} {rows : Fin n → ScopedRow n} {names : Fin k ↪ Base}
  {scope : List (Fin n)} {r : Fin n} {rule : WriteRule} {src : ResolvedLayout rows scope r t}

/-- Span with `d + 1` iterations and one final publication, measured at size `S`. -/
@[expose] def span (a b d S : ℕ) : ℕ :=
  let L := Nat.clog 2 (S + 2)
  (d + 1) * (a * L ^ 2) + b * L

private theorem span_le (a b d : ℕ) (h : n ≤ S) : span a b d n ≤ span a b d S := by
  have le := Nat.clog_mono_right 2 (Nat.add_le_add_right h 2)
  exact Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)))
    (Nat.mul_le_mul_left _ le)

/-- Concrete resource and readback guarantees. Every encoding has a single
execution witnessing the decision, costs and, on success, joint principality. -/
structure Infers (ctx : ContextLayout src names Δ) (solver : OpenSolver rule n M P w)
    (S a b lanes shared live width : ℕ) : Prop where
  /-- Processor count. -/
  workers : P ≤ lanes * (S + 1)
  /-- Shared memory in words. -/
  memory : M ≤ shared * (S + 1)
  /-- Word width in bits. -/
  bits : w ≤ width
  /-- At least one encoding exists. -/
  encoded : ∃ input : Memory M w, solver.binary.layout.compiler.Encodes input rows
  /-- All encodings terminate. Rejections have the general bound, and
  acceptance gives the tighter depth bound and principal readback. -/
  run : ∀ input : Memory M w, solver.binary.layout.compiler.Encodes input rows →
    ∃ out, (solver.program ctx.fit).run rule input = some out ∧
      out.usage.time ≤ span a b (3 * n) S ∧ out.usage.work ≤ P * out.usage.time ∧
      out.usage.liveWords ≤ live * (S + 1) ∧
      (PinCheck.Accepts solver.buffer out.memory ↔ openPrincipalDepth Δ t < ⊤) ∧
      ∀ D : ℕ, openPrincipalDepth Δ t = D →
        out.usage.time ≤ span a b D S ∧
        AtomCheck.Result solver.binary.layout ctx.fit solver.buffer Base rows out.memory (D + 1) ∧
        ∃ (labels : Fin (3 * n) → Fin (3 * n))
          (dag : WellFounded (AtomCheck.returned solver.binary.layout Base out.memory).Child),
          let ty := AtomCheck.readType names dag labels
          solver.binary.layout.finish.round.graph.components.ReadsFlatLabels out.memory labels ∧
          IsPrincipalAssignment Δ t (scope.map (ty ∘ ScopedRow.binderPort)) (ty ∘ src.ports)

private theorem measured (ctx : ContextLayout src names Δ)
    (solver : OpenSolver rule n M P w) {lanes shared live width : ℕ}
    (size : n ≤ S) (p : P ≤ lanes * (n + 1)) (m : M ≤ shared * (n + 1))
    (space : M + max solver.binary.spaceFactor 48 * (n + 1) ≤ live * (n + 1))
    (bits : w ≤ width) :
    Infers ctx solver S solver.binary.spanFactor (solver.publishFactor + 44)
      lanes shared live width := by
  have larger (c : ℕ) := Nat.mul_le_mul_left c (Nat.succ_le_succ size)
  refine ⟨p.trans (larger _), m.trans (larger _), bits, ?_, ?_⟩
  · exact ⟨_, solver.binary.layout.compiler.encodes_input rows ⟨0, Nat.two_pow_pos w⟩
      solver.binary.width⟩
  intro input valid
  obtain ⟨out, ran, _, cost, decision, _⟩ := solver.spec ctx input valid
  have work := (Program.work_bounds ran).2
  have := solver.binary.capacity
  rw [max_eq_right (show 1 ≤ P by omega)] at work
  refine ⟨out, ran, cost.1.trans (span_le _ _ _ size), work,
    cost.2.2.trans (space.trans (larger _)), decision, fun D depth => ?_⟩
  obtain ⟨other, ran', _, fast, ok, result⟩ := solver.of_openPrincipalDepth ctx input valid depth
  obtain rfl : other = out := Option.some.inj (ran'.symm.trans ran)
  exact ⟨fast.1.trans (span_le _ _ _ size), result, result.joint_readback ctx ok⟩

/-- The two machines take the same input rows. Their span, processor,
shared memory, live word and word width bounds are explicit. -/
structure Both (ctx : ContextLayout src names Δ) (S : ℕ) : Prop where
  /-- Concurrent writes take the minimum. -/
  minCrcw : Infers ctx (openMinCrcwSolver (crcwWorkspaceWords_le n) (crcwWidth n))
    S (a := 1656) (b := 58) (lanes := 16) (shared := 85) (live := 145)
    (width := 7 + Nat.clog 2 (S + 1))
  /-- All writes are exclusive. -/
  crew : Infers ctx (openCrewSolver (crewWorkspaceWords_le n) (crewWidth n))
    S (a := 262344) (b := 26142) (lanes := 224) (shared := 341) (live := 2133)
    (width := 9 + 3 * Nat.clog 2 (S + 1))

/-- Apply both solvers to any supplied layout. `S` can be the physical row
count or any upper bound on it. -/
theorem both (ctx : ContextLayout src names Δ) (size : n ≤ S) : Both ctx S := by
  have bits := Nat.clog_mono_right 2 (Nat.add_le_add_right size 1)
  constructor
  · apply measured _ _ size le_rfl le_rfl
    · change 85 * (n + 1) + 60 * (n + 1) ≤ _
      omega
    · exact Nat.add_le_add_left bits _
  · apply measured _ _ size (crewWorkers_le n) le_rfl
    · change 341 * (n + 1) + 1792 * (n + 1) ≤ _
      omega
    · exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 bits) _

/-- Both solvers on a single representation of at most `S` rows. -/
@[expose] def Compact (Δ : List (Ty (Base ⊕ F))) (t : Term Var) (S : ℕ) : Prop :=
  ∃ (n k : ℕ) (rows : Fin n → ScopedRow n) (scope : List (Fin n))
    (r : Fin n) (names : Fin k ↪ Base) (src : ResolvedLayout rows scope r t)
    (ctx : ContextLayout src names Δ), n ≤ S ∧ Both ctx S

/-- Every well-scoped fragment has a representation on which both solvers
decide typability. At finite depth they infer joint principal assignments in
`O((D + 1) log²(S + 2))` steps, with `S` counting the unshared input. -/
theorem compact (free : t.fv = ∅) (closedAt : t.LcAt Δ.length) :
    Compact Δ t (openInputSize Δ t) := by
  obtain ⟨_, _, _, _, _, _, _, ⟨ctx⟩, size⟩ := ContextLayout.exists_layout Δ free closedAt
  exact ⟨_, _, _, _, _, _, _, ctx, size, both ctx size⟩

/-- The same bounds apply to a named term after resolving its free variables
to context roots. Opening the resolved syntax recovers the original term. -/
theorem compact_named [HasFresh Var] {Γ : Context Var (Ty (Base ⊕ F))}
    (lc : t.LC) (declared : t.fv ⊆ Γ.dom) :
    let s := closeStack 0 Γ.keys t
    openStack 0 Γ.keys s = t ∧ Compact (stackOf Γ) s (openInputSize (stackOf Γ) t) := by
  obtain ⟨back, _, _, _, _, _, _, _, ⟨ctx⟩, size⟩ :=
    ContextLayout.exists_named_layout (Γ := Γ) lc declared
  exact ⟨back, _, _, _, _, _, _, _, ctx, size, both ctx size⟩

end OpenSolver

end Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph
