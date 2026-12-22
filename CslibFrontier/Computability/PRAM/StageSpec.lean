/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Specification

/-!
# Bounds for expression evaluation and parallel writes

## Main results

`Stage.prefix_framedSpec` gives a common rule for either write policy. If each
of the first `n` lanes uses at most `t` steps and `r` registers, the stage takes
at most `1 + t` steps, `1 + n * t` work and `M + n * r` live words. Extra lanes are idle.
-/

public section

namespace Cslib.PRAM

section ExpressionBounds

open WordRAM (Fits BinOp)

variable {M : ℕ}

/-- Value, time and local storage of a successful PRAM expression evaluation. -/
@[expose] def Evaluates {w : ℕ} (memory : Memory M w) (code : Expr)
    (value steps registers : ℕ) : Prop :=
  ∃ result, code.eval memory = some result ∧ result.value.val = value ∧
    result.steps ≤ steps ∧ result.registers ≤ registers

namespace Evaluates

variable {w t₁ t₂ r₁ r₂ a b : ℕ} {memory : Memory M w} {first second : Expr}

/-- A fitting literal takes one step and a single register. -/
theorem literal (memory : Memory M w) {value : ℕ} (fits : Fits w value) :
    Evaluates memory (.literal value) value 1 1 :=
  ⟨_, Expr.eval_literal memory fits, rfl, le_rfl, le_rfl⟩

/-- Reading a fitting address takes two steps, including the address literal. -/
theorem readAt (memory : Memory M w) (address : Fin M) (fits : Fits w address.val) :
    Evaluates memory (.readAt address) (memory address).val 2 1 :=
  ⟨_, Expr.eval_readAt memory address fits, rfl, le_rfl, le_rfl⟩

/-- A successful evaluation meets any larger time and register bounds. -/
theorem mono (evaluated : Evaluates memory first a t₁ r₁)
    (time : t₁ ≤ t₂) (live : r₁ ≤ r₂) :
    Evaluates memory first a t₂ r₂ := by
  obtain ⟨out, run, rfl, ht, hr⟩ := evaluated
  exact ⟨out, run, rfl, ht.trans time, hr.trans live⟩

/-- A left-to-right binary instruction adds one step and keeps the first result live
during evaluation of the second operand. -/
private theorem binary {op : Expr → Expr → Expr} {f : ℕ → ℕ → ℕ}
    (left : Evaluates memory first a t₁ r₁) (right : Evaluates memory second b t₂ r₂)
    (fits : Fits w (f a b))
    (eval : ∀ {x y}, first.eval memory = some x → second.eval memory = some y →
      ∀ h : Fits w (f x.value.val y.value.val), (op first second).eval memory =
        some ⟨⟨f x.value.val y.value.val, h⟩, x.steps + y.steps + 1,
          max x.registers (y.registers + 1)⟩) :
    Evaluates memory (op first second) (f a b) (t₁ + t₂ + 1) (max r₁ (r₂ + 1)) := by
  obtain ⟨left, leval, rfl, ht, hr⟩ := left
  obtain ⟨right, reval, rfl, jt, jr⟩ := right
  exact ⟨_, eval leval reval fits, rfl, Nat.succ_le_succ (Nat.add_le_add ht jt),
    max_le_max hr (Nat.succ_le_succ jr)⟩

/-- The two operands are evaluated from left to right. The left word stays live
while the right operand is evaluated. -/
theorem bin {op : BinOp}
    (left : Evaluates memory first a t₁ r₁) (right : Evaluates memory second b t₂ r₂)
    (fits : Fits w (op.eval a b)) :
    Evaluates memory (.bin op first second) (op.eval a b) (t₁ + t₂ + 1) (max r₁ (r₂ + 1)) :=
  binary left right fits Expr.eval_bin_of_eval

/-- Equality returns one exactly when the two words agree. -/
theorem equal (left : Evaluates memory first a t₁ r₁)
    (right : Evaluates memory second b t₂ r₂) (one : Fits w 1) :
    Evaluates memory (.equal first second) (if a = b then 1 else 0)
      (t₁ + t₂ + 1) (max r₁ (r₂ + 1)) :=
  binary (f := fun x y => if x = y then 1 else 0) left right (one.of_le (by split <;> decide))
    Expr.eval_equal_of_eval

/-- If a strict comparison is true, the larger operand already witnesses space for one. -/
theorem less (left : Evaluates memory first a t₁ r₁)
    (right : Evaluates memory second b t₂ r₂) :
    Evaluates memory (.less first second) (if a < b then 1 else 0)
      (t₁ + t₂ + 1) (max r₁ (r₂ + 1)) := by
  refine binary (f := fun x y => if x < y then 1 else 0) left right ?_ Expr.eval_less_of_eval
  obtain ⟨result, _, rfl, _, _⟩ := right
  exact result.value.property.of_le (by split <;> omega)

/-- Only the selected arm contributes to the cost beyond the conditional test. -/
theorem select {condition yes no : Expr}
    (test : Evaluates memory condition a t₁ r₁)
    (chosen : Evaluates memory (if a = 0 then no else yes) b t₂ r₂) :
    Evaluates memory (.select condition yes no) b (t₁ + 1 + t₂) (max r₁ r₂) := by
  obtain ⟨test, evalTest, rfl, ht, hr⟩ := test
  obtain ⟨data, evalData, rfl, jt, jr⟩ := chosen
  exact ⟨_, Expr.eval_select_of_eval evalTest evalData, rfl,
    Nat.add_le_add (Nat.succ_le_succ ht) jt, max_le_max hr jr⟩

/-- A branching lane charges the test, the branch instruction and only the selected lane. -/
theorem branch {condition : Expr} {yes no : Lane} {value : Option (Write M w)}
    (test : Evaluates memory condition a t₁ r₁)
    (chosen : ∃ result, (if a = 0 then no else yes).eval memory = some result ∧
      result.value = value ∧ result.steps ≤ t₂ ∧ result.registers ≤ r₂) :
    ∃ result, (Lane.branch condition yes no).eval memory = some result ∧
      result.value = value ∧ result.steps ≤ t₁ + 1 + t₂ ∧ result.registers ≤ max r₁ r₂ := by
  obtain ⟨test, evalTest, rfl, ht, hr⟩ := test
  obtain ⟨data, evalData, rfl, jt, jr⟩ := chosen
  exact ⟨_, Lane.eval_branch_of_eval evalTest evalData, rfl,
    Nat.add_le_add (Nat.succ_le_succ ht) jt, max_le_max hr jr⟩

/-- The address remains live in a register while the value is evaluated. -/
theorem store (address : Evaluates memory first a t₁ r₁)
    (value : Evaluates memory second b t₂ r₂) (inside : a < M) :
    ∃ result, (Lane.store first second).eval memory = some result ∧
      (∃ wr : Write M w, result.value = some wr ∧ wr.address.val = a ∧ wr.word.val = b) ∧
      result.steps ≤ t₁ + t₂ + 1 ∧ result.registers ≤ max r₁ (r₂ + 1) := by
  obtain ⟨loc, la, rfl, ta, ra⟩ := address
  obtain ⟨input, ld, rfl, td, rd⟩ := value
  exact ⟨_, Lane.eval_store_of_eval la ld inside, ⟨_, rfl, rfl, rfl⟩,
    Nat.succ_le_succ (Nat.add_le_add ta td), max_le_max ra (Nat.succ_le_succ rd)⟩

end Evaluates

end ExpressionBounds

variable {M w P n : ℕ}

/-- A common bound for all lanes bounds time by the longest lane plus one
barrier. Work and register space scale with the number of lanes. -/
private theorem Stage.usageOf_uniform {α : Type} (outputs : Fin P → LocalResult α)
    {steps registers : ℕ} (hsteps : ∀ p, (outputs p).steps ≤ steps)
    (hregisters : ∀ p, (outputs p).registers ≤ registers) :
    (Stage.usageOf M outputs) ≤
      ⟨1 + steps, 1 + P * steps, M + P * registers⟩ := by
  simpa [Usage.le_iff] using Stage.usageOf_le (M := M) outputs (fun _ => true)
    steps registers hsteps hregisters

/-- If every lane submits within the allowed write set, a stage modifies only
that set. -/
private theorem Stage.CommitSpec.modifies {outputs : Fin P → LocalResult (Option (Write M w))}
    {before after : Memory M w} {written : Set (Fin M)}
    (spec : Stage.CommitSpec outputs before after)
    (within : ∀ ⦃p wr⦄, (outputs p).value = some wr → wr.address ∈ written) :
    Modifies written before after := by
  intro a outside
  apply spec.untouched a
  intro p wr submitted address
  exact outside (address ▸ within submitted)

/-- Only the active lanes contribute to the stage cost. If they submit inside
`written`, the final snapshot agrees with the initial one outside that set. -/
theorem Stage.prefix_framedSpec {rule : WriteRule} {before : Memory M w} {lanes : Fin n → Lane}
    {steps registers : ℕ} {written : Set (Fin M)} {post : Memory M w → Prop}
    (fits : n ≤ P) (outputs : Fin n → LocalResult (Option (Write M w)))
    (evaluated : ∀ i, (lanes i).eval before = some (outputs i))
    (exclusive : rule = .crew → Stage.Exclusive outputs)
    (within : ∀ ⦃i wr⦄, (outputs i).value = some wr → wr.address ∈ written)
    (time : ∀ i, (outputs i).steps ≤ steps) (live : ∀ i, (outputs i).registers ≤ registers)
    (proved : ∀ after, Stage.CommitSpec outputs before after → post after) :
    (Program.stage (Stage.prefix P lanes)).FramedSpec rule before written
      ⟨1 + steps, 1 + n * steps, M + n * registers⟩ post := by
  obtain ⟨out, run, spec, cost⟩ := Stage.run_spec (stage := ⟨lanes⟩) (memory := before)
    outputs evaluated exclusive
  refine ⟨out, ?_, spec.modifies within, ?_, proved _ spec⟩
  · rwa [Program.run_stage, Stage.run_prefix fits]
  · rw [cost]
    exact Stage.usageOf_uniform outputs time live

end Cslib.PRAM
