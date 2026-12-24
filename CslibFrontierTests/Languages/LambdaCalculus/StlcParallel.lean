/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ContextRows
import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelCREW
import CslibFrontier.Languages.LambdaCalculus.LocallyNameless.Stlc.ParallelMinCRCW
import Mathlib.Tactic.FinCases

/-!
# STLC inference with shuffled rows and shared assumptions

The same two inputs exercise the public specifications of both machines. They include
a nonzero root, a variable before its binder, and nonzero initial scratch.
Open applications exercise rigid atoms and shared unknowns in the row equations.
-/

-- No fixtures from this module are part of the library API.
set_option linter.privateModule false

namespace CslibFrontierTests.StlcParallel

open Cslib Cslib.PRAM Cslib.LambdaCalculus.LocallyNameless
open Stlc Stlc.IndexedTypeGraph Untyped TermRewriting.RankedTermGraph.Parallel

variable {rule : WriteRule} {M P w : ℕ}

private def input (data : Array ℕ) : Memory M w :=
  fun i => ⟨(data[i.val]?.getD 37) % _, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

-- λx. (λy. y) x, with preorder [4, 3, 2, 0, 1].
private def rows (i : Fin 5) : ScopedRow 5 :=
  match i.val with
  | 0 => .bound 2
  | 1 => .bound 4
  | 2 => .abs 0
  | 3 => .app 2 1
  | _ => .abs 3

private def term : Term ℕ := .abs (.app (.abs (.bvar 0)) (.bvar 0))

private def source : ResolvedLayout rows [] 4 term :=
  .abs (bodyRow := 3) rfl
    (.app (fnRow := 2) (argRow := 1) rfl
      (.abs (bodyRow := 0) rfl (.bound (owner := 2) rfl rfl))
      (.bound (owner := 4) rfl rfl))

private theorem covers : source.preorder.Perm (List.finRange 5) := by decide

private def mem : Memory M w := input #[0, 2, 0, 0, 4, 0, 1, 0, 0, 2, 2, 1, 1, 3, 0]

private theorem encodes (solver : ClosedSolver rule 5 M P w) (hw : 4 < 2 ^ w) :
    solver.layout.compiler.Encodes (mem (w := w)) rows := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    refine Nat.mod_eq_of_lt (lt_of_le_of_lt ?_ hw)
  all_goals exact of_decide_eq_true rfl

private def val (p : Fin 10) : Ty (Unit ⊕ Unit) :=
  let atom := Ty.base (Sum.inr () : Unit ⊕ Unit)
  if p.val = 4 ∨ p.val = 8 then .arrow atom atom else atom

private theorem numeric : ∀ i, ((rows i).constraint i).Holds val := by
  intro i
  fin_cases i <;> rfl

private theorem depth : principalDepth term = 1 := by
  refine le_antisymm ?_ (one_le_principalDepth term)
  apply principalDepth_le (d := 1)
    ((source.satisfies_ofSlots_iff_constraints covers.symm.subset val).mpr numeric)
  intro slot
  dsimp only [Function.comp_apply, val]
  split <;> decide

-- The root's original port 8 holds an identity arrow over the binder type at 9.
-- The result of the application at 6 and the bound occurrence at 0 agree with 9.
private def Success (solver : ClosedSolver rule 5 M P w) : Prop :=
    let layout := solver.layout
    solver.program.FramedSpec rule (mem (w := w)) Set.univ (solver.limit 2) (fun m =>
      layout.Accepts m ∧ InferenceResult layout Unit rows m 2 ∧
      ∃ labels : Fin 15 → Fin 15,
        layout.finish.round.graph.components.ReadsFlatLabels m labels ∧
        let table := decodeBinaryGraph layout.finish.peel.binary m
          (TypeSymbol.arrow (Base := Unit))
        ∃ dag : WellFounded table.Child,
          let read (p : Fin 10) := typeTermEquiv.symm
            (table.readback dag (labels (port (n := 5) p)))
          read 8 = .arrow (read 9) (read 9) ∧ read 8 = read 4 ∧
            read 6 = read 9 ∧ read 0 = read 9)

private theorem shuffled_success (solver : ClosedSolver rule 5 M P w) (hw : 4 < 2 ^ w) :
    Success solver := by
  unfold Success
  refine (solver.of_principalDepth source covers mem (encodes solver hw) Unit (D := 1) depth).map ?_
  rintro m ⟨accepted, result⟩
  obtain ⟨labels, dag, reads, principal⟩ := result.joint_readback source covers accepted
  refine ⟨accepted, result, labels, reads, dag, ?_⟩
  let table := decodeBinaryGraph (L := typeLanguage Unit) solver.layout.finish.peel.binary m
    TypeSymbol.arrow
  let p (i : Fin 10) := typeTermEquiv.symm (table.readback dag (labels (port (n := 5) i)))
  have solves := (source.satisfies_ofSlots_iff_constraints covers.symm.subset p).mp principal.valid
  have v0 : p 0 = p 5 := solves 0
  have v1 : p 2 = p 9 := solves 1
  have a2 : p 4 = .arrow (p 5) (p 0) := solves 2
  have a3 : p 4 = .arrow (p 2) (p 6) := solves 3
  have a4 : p 8 = .arrow (p 9) (p 6) := solves 4
  obtain ⟨s, t⟩ := Ty.arrow.inj (a2.symm.trans a3)
  have e : p 6 = p 9 := t.symm.trans (v0.trans (s.trans v1))
  change p 8 = .arrow (p 9) (p 9) ∧ p 8 = p 4 ∧ p 6 = p 9 ∧ p 0 = p 9
  simp only [a4, a3, e, v1, v0, s, and_self]

-- λx. x x, with preorder [2, 3, 1, 0].
private def badRows (i : Fin 4) : ScopedRow 4 :=
  match i.val with
  | 0 | 1 => .bound 2
  | 2 => .abs 3
  | _ => .app 1 0

private def bad : Term ℕ := .abs (.app (.bvar 0) (.bvar 0))

private def badSource : ResolvedLayout badRows [] 2 bad :=
  .abs (bodyRow := 3) rfl
    (.app (fnRow := 1) (argRow := 0) rfl
      (.bound (owner := 2) rfl rfl) (.bound (owner := 2) rfl rfl))

private def badMem : Memory M w := input #[0, 2, 0, 0, 2, 0, 1, 3, 0, 2, 1, 0]

private def Rejection (solver : ClosedSolver rule 4 M P w) : Prop :=
    solver.program.FramedSpec rule (badMem (w := w)) Set.univ (solver.limit 13)
      (fun m => ¬solver.layout.Accepts m ∧ principalDepth bad = ⊤)

private theorem shuffled_rejection (solver : ClosedSolver rule 4 M P w) (hw : 3 < 2 ^ w) :
    Rejection solver := by
  unfold Rejection
  have encoded : solver.layout.compiler.Encodes (badMem (w := w)) badRows := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      refine Nat.mod_eq_of_lt (lt_of_le_of_lt ?_ hw)
    all_goals exact of_decide_eq_true rfl
  refine (solver.spec badSource (by decide) badMem encoded Unit).map ?_
  rintro m ⟨accept, _⟩
  have untypable : ¬ ∃ A : Ty (Unit ⊕ Unit), Typing [] bad A := by
    rintro ⟨A, typed⟩
    obtain ⟨p, _, solves⟩ := (badSource.typing_iff_numericSolution (by decide) A).mp typed
    have v0 : p 0 = p 5 := solves 0
    have v1 : p 2 = p 5 := solves 1
    have a3 : p 2 = .arrow (p 0) (p 6) := solves 3
    have e := congrArg Ty.arrowDepth a3
    rw [v0, v1, Ty.arrowDepth] at e
    omega
  have fails := mt principalDepth_lt_top_iff.mp untypable
  exact ⟨mt accept.mp fails, not_lt_top_iff.mp fails⟩

example : Success (minCrcwSolver (crcwWorkspaceWords_le 5) (crcwWidth 5)) :=
  shuffled_success _ (by decide)

example : Rejection (minCrcwSolver (M := 512) (w := 9)
    ((crcwWorkspaceWords_le 4).trans (by decide)) (by decide)) :=
  shuffled_rejection _ (by decide)

example : Success (crewSolver (crewWorkspaceWords_le 5) (crewWidth 5)) :=
  shuffled_success _ (by decide)

-- The four-row rejection example uses exactly the workspace and the least
-- width allowed by the bound on the 32 packed proposal keys.
example : Rejection (crewSolver (n := 4) (M := 738) (w := 13) (by decide) (by decide)) :=
  shuffled_rejection _ (by decide)

namespace OpenApplication

variable {F : Type*}

-- Resolve #0 #1 with the function and argument supplied by the stack.
private def applyVars : Term ℕ := .app (.bvar 0) (.bvar 1)

private def Solvable (f x : Ty (Bool ⊕ F)) (X : Type*) : Prop :=
  ∃ (n k : ℕ) (rows : Fin n → ScopedRow n) (scope : List (Fin n)) (r : Fin n)
    (names : Fin k ↪ Bool) (src : ResolvedLayout rows scope r applyVars)
    (ctx : ContextLayout src names [f, x]) (τ : Fin (2 * n) → Ty (Bool ⊕ X)),
    ContextSolution rows names ctx.fit τ

private theorem solvable_iff (f x : Ty (Bool ⊕ F)) (X : Type*) :
    Solvable f x X ↔ ∃ (σ : F → Ty (Bool ⊕ X)) (B : Ty (Bool ⊕ X)),
      f.subst σ = .arrow (x.subst σ) B := by
  constructor
  · rintro ⟨_, _, _, _, _, _, _, ctx, τ, ok⟩
    obtain ⟨σ, eq⟩ := ctx.instance_of_solution ok
    have sat := ctx.satisfies ok
    rw [← eq] at sat
    have app : HasAssignment [] _ applyVars _ := ⟨_, rfl, sat⟩
    exact ⟨σ, _, by simpa [applyVars] using app⟩
  · rintro ⟨σ, B, eq⟩
    obtain ⟨_, _, _, _, _, _, _, ⟨ctx⟩, _⟩ :=
      ContextLayout.exists_layout (t := applyVars) [f, x] rfl rfl
    let a : TypeAssignment (Bool ⊕ X) applyVars := .app B (.bvar (f.subst σ)) (.bvar (x.subst σ))
    obtain ⟨τ, ok, _⟩ := ctx.extend (a := a) ⟨σ, rfl⟩ ⟨eq, rfl, rfl⟩
    exact ⟨_, _, _, _, _, _, _, ctx, τ, ok⟩

private def atom (b : Bool) : Ty (Bool ⊕ Empty) := .base (.inl b)

-- Even with output unknowns, different atoms cannot merge, nor can an atom become an arrow.
example (b : Bool) (X : Type*) :
    Solvable (.arrow (atom false) (atom false)) (atom b) X ↔ b = false := by
  simp [solvable_iff, atom, Ty.subst, Ty.liftTypes, eq_comm]

example (b : Bool) (X : Type*) : ¬ Solvable (atom false) (atom b) X := by
  simp [solvable_iff, atom, Ty.subst, Ty.liftTypes]

-- Two unknowns can be instantiated independently. Sharing one would require A = A → B.
example (x y : Bool) (X : Type*) : Solvable (.base (.inr x)) (.base (.inr y)) X ↔ x ≠ y := by
  rw [solvable_iff]
  constructor
  · rintro ⟨σ, B, eq⟩ rfl
    have depth := congrArg Ty.arrowDepth (show σ x = .arrow (σ x) B from eq)
    rw [Ty.arrowDepth] at depth
    omega
  · intro h
    let A : Ty (Bool ⊕ X) := .base (.inl false)
    refine ⟨fun i => if i = x then .arrow A A else A, A, ?_⟩
    simp [Ty.subst, Ty.liftTypes, Ne.symm h]

end OpenApplication

end CslibFrontierTests.StlcParallel
