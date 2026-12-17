/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.LayoutExpressionRow

/-!
# Represent public register banks by fixed native expressions

A bank has one expression for each static register index. The compiled row is the same for
every scalar input. Fixed vector assembly of banks is in
`CslibFrontier.Computability.WordRAM.LayoutColumns`.
-/

public section

namespace Cslib.WordRAM.LayoutExpression

variable {α ι : Type*} {n : ℕ} {env : α → Fin n → ℕ}

/-- A single expression represents this scalar for all inputs. -/
@[expose] def Scalar (env : α → Fin n → ℕ) (f : α → ℕ) : Prop :=
  ∃ e : Expr n, ∀ x, e.eval (env x) = f x

/-- Each register has its own expression over the same input environment. -/
@[expose] def Bank (env : α → Fin n → ℕ) (f : α → ι → ℕ) : Prop := ∀ i, Scalar env (fun x => f x i)

namespace Scalar

theorem literal (v : ℕ) : Scalar env (fun _ => v) := ⟨.lit v, fun _ => rfl⟩

theorem input (i : Fin n) : Scalar env (fun x => env x i) := ⟨.arg i, fun _ => rfl⟩

theorem add {f g : α → ℕ} (hf : Scalar env f) (hg : Scalar env g) :
    Scalar env (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨.app .add a b, fun x => congrArg₂ (· + ·) (ha x) (hb x)⟩

theorem mul {f g : α → ℕ} (hf : Scalar env f) (hg : Scalar env g) :
    Scalar env (fun x => f x * g x) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨.app .mul a b, fun x => congrArg₂ (· * ·) (ha x) (hb x)⟩

theorem pow2 {f : α → ℕ} (hf : Scalar env f) : Scalar env (fun x => 2 ^ f x) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨.app .shift (.lit 1) a, fun x => ?_⟩
  change 1 <<< a.eval (env x) = _
  simp [ha, Nat.shiftLeft_eq]

/-- Substitute representable quantities for the arguments of a fixed native expression. -/
theorem comp {β : Type*} {m : ℕ} {outer : β → Fin m → ℕ} {f : β → ℕ} {project : α → β}
    (h : Scalar outer f) (input : Bank env (fun x => outer (project x))) :
    Scalar env (fun x => f (project x)) := by
  obtain ⟨e, value⟩ := h
  have substitute (expr : Expr m) : Scalar env (fun x => expr.eval (outer (project x))) := by
    induction expr with
    | lit v => exact literal v
    | arg i => exact input i
    | app g a b left right =>
      obtain ⟨a', ha⟩ := left
      obtain ⟨b', hb⟩ := right
      exact ⟨.app g a' b', fun x => congrArg₂ g.op.eval (ha x) (hb x)⟩
  obtain ⟨compiled, reads⟩ := substitute e
  exact ⟨compiled, fun x => (reads x).trans (value (project x))⟩

end Scalar

namespace Bank

/-- A fixed bank stays representable after substitution of its compact input words. -/
theorem comp {β : Type*} {m : ℕ} {outer : β → Fin m → ℕ} {f : β → ι → ℕ}
    {project : α → β} (h : Bank outer f) (input : Bank env (fun x => outer (project x))) :
    Bank env (fun x => f (project x)) := fun i => (h i).comp input

/-- A single fixed native program writes the bank when its output words and interval fit. -/
theorem writer_for_outputs {r : ℕ} {f : α → Fin r → ℕ} (h : Bank env f) :
    ∃ (scratch ticks : ℕ) (p : Code .exact ((n + scratch) + 2)),
      ∀ x dst (mem : ℕ → ℕ) w, (∀ i, Fits w (f x i)) → Fits w (dst + r) →
        ∃ y, ExecWithin w p (Row.initial (env x) scratch dst mem) y ticks ∧
          y.mem = ScratchInput.installPrefix mem ((List.ofFn (f x)).getD · 0) dst r := by
  classical
  choose e correct using h
  let row := List.ofFn e
  obtain ⟨scratch, ticks, p, run⟩ := Row.exists_output_writer row
  refine ⟨scratch, ticks, p, ?_⟩
  intro x dst mem w fit cap
  have len : row.length = r := List.length_ofFn
  have enough (a) (ha : a ∈ row) : Fits w (a.eval (env x)) := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    rw [correct]
    exact fit i
  obtain ⟨y, go, data⟩ := run (env x) dst mem w enough (len.symm ▸ cap)
  have vals : row.map (Expr.eval (env x)) = List.ofFn (f x) := by
    simp only [row, List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => correct i x)
  exact ⟨y, go, by simpa only [len, vals] using data⟩

end Bank

end Cslib.WordRAM.LayoutExpression
