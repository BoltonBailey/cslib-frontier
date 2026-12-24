/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.Program.RowCall
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram

/-!
# The arguments of the child tasks of a row call

A line reads rows of child tasks of its task (`RowTaskData.direct`, `negative`, `preparation`,
`left`, `right`, `copy`). A procedure that reads them passes their arguments through the row-call
interface (`RowArgIdx.call`). This file computes the arguments of a child task from those of its
task by expressions of a counter program, and shows that the factors of a product keep the
suffix stacks of their task.

## Main definitions

* `RowTaskArgs.directExpr`, …, `RowTaskArgs.copyExpr`: the arguments of the child tasks.
* `RowTaskArgs.leftKindExpr`: the kind of the left factor of a product.

## Main results

* `RowTaskArgs.eval_directExpr`, …, `RowTaskArgs.eval_copyExpr`: the expressions compute the
  arguments of the child tasks.
* `RowTaskArgs.eval_leftKindExpr`: the expression computes the kind of the left factor.
* `RowCallIdx.Stores.left`, `RowCallIdx.Stores.right`: global registers that store a task store
  its factors, once the environment registers hold the moved environment.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram

attribute [-simp] List.getD_eq_getElem?_getD

/-- The third role, as a number. -/
private theorem val_third : ∀ s t : Fin 3, (Fin.third s t).val = (6 - (s.val + t.val)) % 3 := by
  decide

namespace RowTaskArgs

variable {m : ℕ}

/-! ### The arguments of the child tasks -/

/-- The larger of two values. -/
@[expose] def maxExpr (a b : Expr) : Expr := .add a (.sub b a)

/-- The source role. -/
@[expose] def sourceExpr (x : RowTaskArgs Expr) : Expr := .mod x.roles (.const 3)

/-- The terminal role. -/
@[expose] def terminalExpr (x : RowTaskArgs Expr) : Expr :=
  .mod (.div x.roles (.const 3)) (.const 3)

/-- The third role. -/
@[expose] def thirdExpr (x : RowTaskArgs Expr) : Expr :=
  .mod (.sub (.const 6) (.add (sourceExpr x) (terminalExpr x))) (.const 3)

/-- The bin at the exponent `k` (`RowTaskData.direct`). -/
@[expose] def directExpr (x : RowTaskArgs Expr) (k : Expr) : RowTaskArgs Expr :=
  ⟨.mod x.roles (.const 9), x.u, k, maxExpr x.a k, x.stage, .const 0, x.sourceLength,
    x.terminalLength⟩

/-- The negative correction (`RowTaskData.negative`). -/
@[expose] def negativeExpr (x : RowTaskArgs Expr) (rounds : ℕ) : RowTaskArgs Expr :=
  ⟨.mod x.roles (.const 9), x.u, x.stage, maxExpr x.a x.stage, x.stage,
    .const (3 + 5 * (rounds - 1)), x.sourceLength, x.terminalLength⟩

/-- The preparation (`RowTaskData.preparation`). -/
@[expose] def preparationExpr (x : RowTaskArgs Expr) : RowTaskArgs Expr :=
  ⟨.add (.mod x.roles (.const 9)) (.const 9), x.u, x.a, x.t, x.stage, x.kind, x.sourceLength,
    x.terminalLength⟩

/-- The left factor of a product with the kind of code `κ` (`RowTaskData.left`). -/
@[expose] def leftExpr (x : RowTaskArgs Expr) (κ : Expr) : RowTaskArgs Expr :=
  ⟨.add (sourceExpr x) (.mul (.const 3) (thirdExpr x)), x.u, x.stage, x.stage, x.stage, κ,
    x.sourceLength, .const 0⟩

/-- The right factor of a product at the exponent `k` (`RowTaskData.right`). -/
@[expose] def rightExpr (x : RowTaskArgs Expr) (k : Expr) : RowTaskArgs Expr :=
  ⟨.add (thirdExpr x) (.mul (.const 3) (terminalExpr x)), x.stage, k, maxExpr x.a k, x.stage,
    .const 0, .const 0, x.terminalLength⟩

/-- The bin of the copies at the exponent `k` with the second symbol `j` (`RowTaskData.copy`).
The symbols themselves are pushed onto the suffix stacks. -/
@[expose] def copyExpr (x : RowTaskArgs Expr) (k j : Expr) : RowTaskArgs Expr :=
  ⟨.mod x.roles (.const 9), x.u, k, maxExpr x.a k, .sub x.stage (.const 1),
    .add (.const 1) (.mul (.const 5) j), .add x.sourceLength (.const 1),
    .add x.terminalLength (.const 1)⟩

/-- The code of the kind of the left factors of a kind of code `c` that has one: the code
of `RowKind.leftFactor`, by indicators of the residue of `c` modulo `5`. -/
@[expose] def leftKindExpr (rounds : ℕ) (c : Expr) : Expr :=
  let q : Expr := .mod c (.const 5)
  let ge (n : ℕ) : Expr := .sub (.const 1) (.sub (.const n) q)
  let is1 : Expr := .sub (ge 1) (ge 2)
  let is4 : Expr := ge 4
  .add (.mul is1 (.const (3 + 5 * (rounds - 1))))
    (.add (.mul is4 (.sub c (.const 7)))
      (.mul (.sub (.sub (.const 1) is1) is4) (.sub c (.const 5))))

theorem eval_leftKindExpr (rounds : ℕ) (c : Expr) (r : List ℕ) {κ κ' : RowKind (Fin (m + 1))}
    (hc : c.eval r = RowCall.kindCode κ) (h : κ.leftFactor rounds = some κ') :
    (leftKindExpr rounds c).eval r = RowCall.kindCode κ' := by
  simp only [leftKindExpr, Expr.eval_add, Expr.eval_mul, Expr.eval_sub, Expr.eval_mod,
    Expr.eval_const, hc]
  rcases κ with _ | j | (_ | i) | (_ | i) | (_ | i) <;>
    simp only [RowKind.leftFactor, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [RowCall.kindCode, Nat.add_mul_mod_self_left] <;> norm_num <;> omega

/-- Read the fields of the task of the stored arguments. -/
private theorem fields_of_eq {x : RowTaskArgs Expr} {r : List ℕ} {τ : RowTaskData m}
    (hx : x.map (·.eval r) = .ofTask τ) :
    x.roles.eval r = τ.frame.source + 3 * τ.frame.terminal + 9 * τ.prep.toNat ∧
      x.u.eval r = τ.frame.u ∧ x.a.eval r = τ.frame.a ∧ x.t.eval r = τ.frame.t ∧
      x.stage.eval r = τ.stage ∧ x.kind.eval r = RowCall.kindCode τ.kind ∧
      x.sourceLength.eval r = τ.frame.ss.length ∧ x.terminalLength.eval r = τ.frame.st.length := by
  simp only [map, ofTask, RowTaskArgs.mk.injEq] at hx
  exact hx

/-- The roles of the stored arguments. -/
private theorem roles_eval (s t : Fin 3) (p : Bool) :
    (s + 3 * t + 9 * p.toNat : ℕ) % 9 = s + 3 * t ∧ (s + 3 * t + 9 * p.toNat : ℕ) % 3 = s ∧
      (s + 3 * t + 9 * p.toNat : ℕ) / 3 % 3 = t := by
  have := s.isLt
  have := t.isLt
  have := Bool.toNat_le p
  omega

variable {x : RowTaskArgs Expr} {r : List ℕ} {τ : RowTaskData m}

theorem eval_directExpr (hx : x.map (·.eval r) = .ofTask τ) (k : Expr) :
    (x.directExpr k).map (·.eval r) = .ofTask (τ.direct (k.eval r)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fields_of_eq hx
  have := roles_eval τ.frame.source τ.frame.terminal τ.prep
  simp only [map, directExpr, maxExpr, ofTask, RowTaskData.direct, RowFrameData.childFrame,
    Expr.eval_mod, Expr.eval_add, Expr.eval_sub, Expr.eval_const, h1, h2, h3, h5, h7, h8,
    Bool.toNat_false, RowTaskArgs.mk.injEq]
  refine ⟨by omega, trivial, trivial, by omega, trivial, rfl, trivial, trivial⟩

theorem eval_negativeExpr (hx : x.map (·.eval r) = .ofTask τ) (rounds : ℕ) :
    (x.negativeExpr rounds).map (·.eval r) = .ofTask (τ.negative rounds) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fields_of_eq hx
  have := roles_eval τ.frame.source τ.frame.terminal τ.prep
  simp only [map, negativeExpr, maxExpr, ofTask, RowTaskData.negative, RowFrameData.childFrame,
    Expr.eval_mod, Expr.eval_add, Expr.eval_sub, Expr.eval_const, h1, h2, h3, h5, h7, h8,
    Bool.toNat_false, RowTaskArgs.mk.injEq]
  refine ⟨by omega, trivial, trivial, by omega, trivial, rfl, trivial, trivial⟩

theorem eval_preparationExpr (hx : x.map (·.eval r) = .ofTask τ) :
    x.preparationExpr.map (·.eval r) = .ofTask τ.preparation := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fields_of_eq hx
  have := roles_eval τ.frame.source τ.frame.terminal τ.prep
  simp only [map, preparationExpr, ofTask, RowTaskData.preparation, Expr.eval_mod,
    Expr.eval_add, Expr.eval_const, h1, h2, h3, h4, h5, h6, h7, h8, Bool.toNat_true,
    RowTaskArgs.mk.injEq]
  refine ⟨by omega, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem eval_leftExpr (hx : x.map (·.eval r) = .ofTask τ) {κ : Expr}
    {κ' : RowKind (Fin (m + 1))} (hκ : κ.eval r = RowCall.kindCode κ') :
    (x.leftExpr κ).map (·.eval r) = .ofTask (τ.left κ') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fields_of_eq hx
  have := roles_eval τ.frame.source τ.frame.terminal τ.prep
  simp only [map, leftExpr, thirdExpr, sourceExpr, terminalExpr, ofTask, RowTaskData.left,
    Expr.eval_mod, Expr.eval_add, Expr.eval_mul, Expr.eval_sub, Expr.eval_div, Expr.eval_const,
    h1, h2, h5, h7, hκ, Bool.toNat_false, List.length_nil, val_third, RowTaskArgs.mk.injEq]
  refine ⟨by omega, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem eval_rightExpr (hx : x.map (·.eval r) = .ofTask τ) (k : Expr) :
    (x.rightExpr k).map (·.eval r) = .ofTask (τ.right (k.eval r)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fields_of_eq hx
  have := roles_eval τ.frame.source τ.frame.terminal τ.prep
  simp only [map, rightExpr, maxExpr, thirdExpr, sourceExpr, terminalExpr, ofTask,
    RowTaskData.right, RowFrameData.childFrame, Expr.eval_mod, Expr.eval_add, Expr.eval_mul,
    Expr.eval_sub, Expr.eval_div, Expr.eval_const, h1, h3, h5, h8, Bool.toNat_false,
    List.length_nil, val_third, RowTaskArgs.mk.injEq]
  refine ⟨by omega, trivial, trivial, by omega, trivial, rfl, trivial, trivial⟩

theorem eval_copyExpr (hx : x.map (·.eval r) = .ofTask τ) (P : ℕ) (k j : Expr)
    (i j' : Fin (m + 1)) (hj : j.eval r = j') :
    (x.copyExpr k j).map (·.eval r) = .ofTask (τ.copy P (k.eval r) i j') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := fields_of_eq hx
  have := roles_eval τ.frame.source τ.frame.terminal τ.prep
  simp only [map, copyExpr, maxExpr, ofTask, RowTaskData.copy, RowFrameData.childFrame,
    Expr.eval_mod, Expr.eval_add, Expr.eval_mul, Expr.eval_sub, Expr.eval_const, h1, h2, h3, h5,
    h7, h8, hj, Bool.toNat_false, List.length_cons, RowCall.kindCode, RowTaskArgs.mk.injEq]
  refine ⟨by omega, trivial, trivial, by omega, trivial, trivial, trivial, trivial⟩

/-! ### Writing arguments -/

end RowTaskArgs

/-! ### The stored suffixes of the factors -/

namespace RowCallIdx

variable {m : ℕ} {Y : RowCallIdx} {τ : RowTaskData m} {σ σ' : EnvData 3} {g g' : List ℕ}

/-- The left factor of a product keeps the suffix stacks of its task. -/
theorem Stores.left (h : Y.Stores τ σ g) (κ : RowKind (Fin (m + 1)))
    (henv : ∀ j, g'.getD (Y.env j) 0 = RowCall.channelCode (σ' j))
    (hsfx : ∀ r ∈ Y.stackRegs, g'.getD r 0 = g.getD r 0) : Y.Stores (τ.left κ) σ' g' := by
  obtain ⟨-, ss, st, hss, hst, hs, ht⟩ := h
  refine ⟨henv, ss, τ.frame.st ++ st, hss, by simpa [RowTaskData.left] using hst, ?_, ?_⟩
  · rw [hsfx _ (by simp [stackRegs]), hs]
    rfl
  · rw [hsfx _ (by simp [stackRegs]), ht]
    rfl

/-- The right factor of a product keeps the suffix stacks of its task. -/
theorem Stores.right (h : Y.Stores τ σ g) (k : ℕ)
    (henv : ∀ j, g'.getD (Y.env j) 0 = RowCall.channelCode (σ' j))
    (hsfx : ∀ r ∈ Y.stackRegs, g'.getD r 0 = g.getD r 0) : Y.Stores (τ.right k) σ' g' := by
  obtain ⟨-, ss, st, hss, hst, hs, ht⟩ := h
  refine ⟨henv, τ.frame.ss ++ ss, st, by simpa [RowTaskData.right] using hss, hst, ?_, ?_⟩
  · rw [hsfx _ (by simp [stackRegs]), hs]
    rfl
  · rw [hsfx _ (by simp [stackRegs]), ht]
    rfl

end RowCallIdx

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
