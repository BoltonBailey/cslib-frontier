/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.OpenInference
public import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelResources
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.Strengthening

/-!
# Open STLC inference on a supplied parallel machine

The program for `n` input rows and `k` atoms runs the binary solver
and then checks the pins. It never receives the source depth or an
assignment. Its inputs are validated, scope-resolved rows with references
directly to shared enclosing type nodes. Scope resolution and constructing
this representation are outside the execution bound. Each unknown
is shared throughout the enclosing stack. An accepted table contains the
resulting type for each enclosing binder at its supplied root address.

## Main results

* `OpenSolver.spec` decides typability on every such encoding, including
  cyclic inputs, atom conflicts and uses of an atom as a function.
* `OpenSolver.of_openPrincipalDepth` guarantees acceptance at finite depth
  *D* in `O((D + 1) log²(n + 2))` span. The returned graph determines one
  principal assignment to the enclosing stack and every source slot by
  `AtomCheck.Result.joint_readback`. Both bounds count the final publication
  and reduction and exclude expansion of the shared graph.
* `OpenSolver.decides_instances` and `OpenSolver.principal_instances` express
  the decision and principal result using CSLib typing in a named context.
* `OpenSolver.decides_typing` specializes to a fixed ground context.
-/

public section

namespace Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph

open PRAM TermRewriting.RankedTermGraph.Parallel

open Untyped

section

variable {n k M P w : ℕ} {rule : WriteRule}

/-- Reuse the addresses above the peeling table for the final publisher. -/
@[expose] def atomScratch (n M : ℕ) : Set (Fin M) :=
  {a | workspaceWords n ≤ a.val}

/-- A binary solver and a final publication that leaves all descriptors
intact. The cost of this publication is logarithmic or better. -/
structure OpenSolver (rule : WriteRule) (n M P w : ℕ) where
  /-- The same table solver used for closed inputs. -/
  binary : ClosedSolver rule n M P w
  /-- One additional use of minimum publication. -/
  publish : Publisher binary.layout.finish.round.graph (atomScratch n M) rule P w
  /-- Coefficient in the logarithmic bound for this publication. -/
  publishFactor : ℕ
  /-- Time and live space of the extra publisher. -/
  bounds : publish.limit.time ≤ publishFactor * Nat.clog 2 (n + 2) ∧
    publish.limit.liveWords ≤ M + binary.spaceFactor * (n + 1)

namespace OpenSolver

variable (solver : OpenSolver rule n M P w)

/-- Reuse the old input and compiler prefix for a separate status reduction. -/
@[expose] def buffer : Block (2 ^ scratchExponent n) M :=
  ⟨0, by
    have enough := solver.binary.fit
    unfold workspaceWords tableBase at enough
    omega⟩

/-- The program depends only on the dimensions and machine configuration. -/
def program (fit : k ≤ n) : Program P :=
  solver.binary.program.seq
    (PinCheck.program solver.binary.layout.finish (AtomCheck.pins fit) solver.buffer solver.publish)

/-- The original binary cost plus a single logarithmic term. Peak live
space includes shared words and registers, and active work is bounded
by the number of processors times the span. -/
@[expose] def limit (iterations : ℕ) : Usage :=
  let L := Nat.clog 2 (n + 2)
  let extra := (solver.publishFactor + 44) * L
  let span := (solver.binary.limit iterations).time + extra
  ⟨span, P * span, M + max solver.binary.spaceFactor 48 * (n + 1)⟩

private theorem check_cost :
    let cost := PinCheck.limit (3 * n) M (scratchExponent n) solver.publish.limit
    cost.time ≤ (solver.publishFactor + 44) * Nat.clog 2 (n + 2) ∧
      cost.liveWords ≤ M + max solver.binary.spaceFactor 48 * (n + 1) := by
  obtain ⟨time, space⟩ := solver.bounds
  have exponent := scratchExponent_le n
  have len := (workspace_linear n).2
  have positive : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (b := 2) (by decide) (by omega)
  have binary := Nat.mul_le_mul_right (n + 1) (le_max_left solver.binary.spaceFactor 48)
  have scratch := Nat.mul_le_mul_right (n + 1) (le_max_right solver.binary.spaceFactor 48)
  simp only [PinCheck.limit, PinCheck.reportLimit, PinCheck.markLimit, reduceFlagsLimit,
    Usage.thenDo, Nat.add_mul, max_le_iff, show max 2 1 + 1 = (3 : ℕ) from rfl]
  omega

variable {Var Base F : Type*} [DecidableEq Var] {rows : Fin n → ScopedRow n}
  {root : Fin n} {scope : List (Fin n)} {names : Fin k ↪ Base}
  {t : Term Var} {Δ : List (Ty (Base ⊕ F))}
  {source : ResolvedLayout rows scope root t}
  (ctx : ContextLayout source names Δ) (memory : Memory M w)
  (encoded : solver.binary.layout.compiler.Encodes memory rows)

include encoded

private theorem run_bounded {d : ℕ} (bound : 3 * n ≤ d ∨ openPrincipalDepth Δ t ≤ d) :
    (solver.program ctx.fit).FramedSpec rule memory Set.univ (solver.limit (d + 1))
      (fun m => (PinCheck.Accepts solver.buffer m ↔ openPrincipalDepth Δ t < ⊤) ∧
        ∃ waves, AtomCheck.Result solver.binary.layout ctx.fit solver.buffer Base rows m waves)
    := by
  have lanes := solver.binary.capacity
  have flags := (workspace_linear n).2.trans lanes
  obtain ⟨mid, run, _, cost, waves, binary⟩ :=
    solver.binary.layout.binary_spec solver.binary.kernels lanes flags memory encoded
      solver.binary.width Base (bound.imp_right ctx.height_bound)
  have pos : 0 < n := Nat.zero_lt_of_lt root.isLt
  have room : solver.buffer.base + 2 ^ scratchExponent n ≤
      solver.binary.layout.finish.round.graph.base := by
    change 0 + 2 ^ scratchExponent n ≤ 3 * (3 * n)
    have cap : 2 ^ scratchExponent n ≤ 2 * (3 * n + 1) :=
      Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _)
    omega
  have size : k < 2 ^ scratchExponent n := by
    have full : 3 * n + 1 ≤ 2 ^ scratchExponent n := Nat.le_pow_clog Nat.one_lt_two _
    have := ctx.fit
    omega
  have afterTable (a : Fin M) (h : a ∈ atomScratch n M) :
      solver.binary.layout.finish.base + 4 * (3 * n) ≤ a.val := by
    simp only [atomScratch, Set.mem_ofPred_eq, workspaceWords, tableBase] at h
    simp only [ClosedSolver.layout, workspace]
    omega
  obtain ⟨out, check, _, added, result⟩ := PinCheck.program_spec solver.binary.layout.finish
    (AtomCheck.pins ctx.fit) solver.buffer solver.publish afterTable room size
    (max_le (by omega) flags) solver.binary.width binary
  have answer : AtomCheck.Result solver.binary.layout ctx.fit solver.buffer Base rows
      out.memory waves := result
  have executed := Program.run_seq run check
  have work := (Program.work_bounds executed).2
  rw [max_eq_right (show 1 ≤ P by omega)] at work
  have spans := Nat.add_le_add (cost.1.trans (solver.binary.bounds d).1)
    (added.1.trans solver.check_cost.1)
  have space := Nat.mul_le_mul_right (n + 1) (le_max_left solver.binary.spaceFactor 48)
  have live := max_le ((cost.2.2.trans (solver.binary.bounds d).2).trans
    (Nat.add_le_add_left space M)) (added.2.2.trans solver.check_cost.2)
  exact ⟨_, executed, fun x h => (h (Set.mem_univ x)).elim,
    ⟨spans, work.trans (Nat.mul_le_mul_left _ spans), live⟩,
    answer.accepts_iff_depth ctx, waves, answer⟩

/-- Any well-formed encoding terminates, whether typable or not. The same
binary table, atom columns and decision bit are returned in both cases. -/
theorem spec :
    (solver.program ctx.fit).FramedSpec rule memory Set.univ (solver.limit (3 * n + 1))
      (fun m => (PinCheck.Accepts solver.buffer m ↔ openPrincipalDepth Δ t < ⊤) ∧
        ∃ waves, AtomCheck.Result solver.binary.layout ctx.fit solver.buffer Base rows m waves)
    :=
  solver.run_bounded ctx memory encoded (.inl le_rfl)

/-- Exact first completion at wave `D + 1` under the joint depth parameter,
with the time, work and live space of that same run. -/
theorem of_openPrincipalDepth {D : ℕ} (depth : openPrincipalDepth Δ t = D) :
    (solver.program ctx.fit).FramedSpec rule memory Set.univ (solver.limit (D + 1))
      (fun m => PinCheck.Accepts solver.buffer m ∧
        AtomCheck.Result solver.binary.layout ctx.fit solver.buffer Base rows m (D + 1)) := by
  refine (solver.run_bounded ctx memory encoded (.inr depth.le)).map ?_
  rintro m ⟨accepts, waves, result⟩
  have ok := accepts.mpr (depth.trans_lt (ENat.natCast_lt_top _))
  have count := result.waves_eq_openPrincipalDepth ctx ok
  rw [depth] at count
  have eq : waves = D + 1 := by exact_mod_cast count
  exact ⟨ok, eq ▸ result⟩

end OpenSolver

end

namespace OpenSolver

variable {Var Base F : Type*} [DecidableEq Var] [HasFresh Var]
  {n k M P w : ℕ} {rows : Fin n → ScopedRow n} {rule : WriteRule}
  {scope : List (Fin n)} {root : Fin n} {t : Term Var} {names : Fin k ↪ Base}
  {source : ResolvedLayout rows scope root t}
  (solver : OpenSolver rule n M P w)

section

variable {Γ : Context Var (Ty (Base ⊕ F))} (ctx : ContextLayout source names (stackOf Γ))
  (wf : HasWellFormed.wf Γ) (memory : Memory M w)
  (encoded : solver.binary.layout.compiler.Encodes memory rows)

include wf encoded

omit [DecidableEq Var] in
/-- The decision bit recognizes some instance of a named context. One
unknown suffices for the existence of a typing. -/
theorem decides_instances :
    (solver.program ctx.fit).FramedSpec rule memory Set.univ (solver.limit (3 * n + 1))
      (fun mem => PinCheck.Accepts solver.buffer mem ↔
        ∃ (f : F → Ty (Base ⊕ Unit)) (A : Ty (Base ⊕ Unit)),
          Typing (substContext Γ f) (openStack 0 Γ.keys t) A) := by
  classical
  exact (solver.spec ctx memory encoded).map fun {_} result =>
    result.1.trans (openPrincipalDepth_lt_top_iff_instances wf source.no_free)

/-- For every input substitution the same readback describes exactly the
typings of that instance. A single output substitution must account for
both the instantiated context and the result. -/
theorem principal_instances (Y : Type*) {D : ℕ} (depth : openPrincipalDepth (stackOf Γ) t = D) :
    (solver.program ctx.fit).FramedSpec rule memory Set.univ (solver.limit (D + 1))
      (fun mem => PinCheck.Accepts solver.buffer mem ∧
        ∃ (labels : Fin (3 * n) → Fin (3 * n))
          (dag : WellFounded (AtomCheck.returned solver.binary.layout Base mem).Child),
          let ty := AtomCheck.readType names dag labels
          solver.binary.layout.finish.round.graph.components.ReadsFlatLabels mem labels ∧
          ∀ (f : F → Ty (Base ⊕ Y)) A, Typing (substContext Γ f) (openStack 0 Γ.keys t) A ↔
            ∃ σ : Fin (3 * n) → Ty (Base ⊕ Y),
              (scope.map (ty ∘ ScopedRow.binderPort)).map (Ty.subst σ) =
                (stackOf Γ).map (Ty.subst f) ∧
              (ty (ScopedRow.resultPort root)).subst σ = A) := by
  refine (solver.of_openPrincipalDepth ctx memory encoded depth).map ?_
  rintro mem ⟨accepted, result⟩
  obtain ⟨labels, dag, flat, p⟩ := result.joint_readback ctx accepted
  refine ⟨accepted, labels, dag, flat, fun f A => ?_⟩
  simpa only [Function.comp_apply, source.ports_result] using p.typing_iff wf f (A := A)

end

variable {Γ : Context Var (Ty Base)}
  (ctx : ContextLayout source names (schematicStack (stackOf Γ) Empty))
  (wf : HasWellFormed.wf Γ) (memory : Memory M w)
  (encoded : solver.binary.layout.compiler.Encodes memory rows)

include encoded

include wf in
omit [DecidableEq Var] in
/-- The decision bit tests ordinary typability without receiving a derivation.
A nonempty ground signature can instantiate any remaining type variables. -/
theorem decides_typing [Nonempty Base] :
    (solver.program ctx.fit).FramedSpec rule memory Set.univ (solver.limit (3 * n + 1))
      (fun m => PinCheck.Accepts solver.buffer m ↔ ∃ A, Typing Γ (openStack 0 Γ.keys t) A) := by
  classical
  exact (solver.spec ctx memory encoded).map fun {_} result =>
    result.1.trans (openPrincipalDepth_lt_top_iff wf source.no_free)

/-- A ground typing entails a successful run at the finite principal depth.
The output also gives the joint assignment at all the fixed stack entries. -/
theorem of_typing {A : Ty Base} (typed : Typing Γ (openStack 0 Γ.keys t) A) :
    ∃ D : ℕ, openPrincipalDepth (schematicStack (stackOf Γ) Empty) t = D ∧
      (solver.program ctx.fit).FramedSpec rule memory Set.univ (solver.limit (D + 1))
        (fun m => PinCheck.Accepts solver.buffer m ∧
          AtomCheck.Result solver.binary.layout ctx.fit solver.buffer Base rows m (D + 1)) := by
  obtain ⟨_, ok, _⟩ := (ctx.typing_iff_solution typed.wf).mp
    (typed.liftTypes (fun b => .base (.inl b : Base ⊕ Empty)))
  have finite := ctx.depth_lt_top_iff.mpr ok.criterion
  obtain ⟨D, h⟩ := ENat.ne_top_iff_exists.mp finite.ne
  exact ⟨D, h.symm, solver.of_openPrincipalDepth ctx memory encoded h.symm⟩

end OpenSolver

end Cslib.LambdaCalculus.LocallyNameless.Stlc.IndexedTypeGraph
