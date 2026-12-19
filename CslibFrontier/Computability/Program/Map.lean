/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Program.Structured

/-!
# Mapping structured programs

`Code.map` translates the primitive instructions and tests and retains the control flow.
`Exec.map` lifts an execution with its exact instruction count when the translations preserve
successful primitive executions and agree on the truth of tests.
-/

public section

namespace Cslib.Program

/-- Translate each primitive instruction and each test in a structured program. -/
@[expose] def Code.map {Op Test Op' Test' : Type*} (op : Op → Op') (test : Test → Test') :
    Code Op Test → Code Op' Test'
  | .skip => .skip
  | .op o => .op (op o)
  | .seq c d => .seq (c.map op test) (d.map op test)
  | .branch t c d => .branch (test t) (c.map op test) (d.map op test)
  | .loop t c => .loop (test t) (c.map op test)
  | .loopUntil t c => .loopUntil (test t) (c.map op test)

/-- Changing the operation and test labels preserves the assembled instruction count. -/
@[simp] theorem Code.size_map {Op Test Op' Test' : Type*} (op : Op → Op') (test : Test → Test')
    (c : Code Op Test) : (c.map op test).size = c.size := by
  induction c <;> simp_all [Code.map, Code.size]

/-- Mapping operations and tests preserves an execution under a map of states. -/
theorem Exec.map {I J : InstructionSet} {op : I.Op → J.Op} {test : I.Test → J.Test}
    {state : I.Data → J.Data}
    (hop : ∀ o x y, I.eval o x = some y → J.eval (op o) (state x) = some (state y))
    (htest : ∀ t x, J.Holds (test t) (state x) ↔ I.Holds t x)
    {c : Code I.Op I.Test} {x y : I.Data} {n : ℕ} (h : Exec I c x y n)
    (hrejects : (∀ t x, J.Holds (test t) (state x) ↔ I.Holds t x) →
        ∀ t x, I.Rejects t x → J.Rejects (test t) (state x) := by
      intro ht t x h hf
      exact h ((ht t x).1 hf)) :
    Exec J (c.map op test) (state x) (state y) n := by
  induction h with
  | skip => exact .skip
  | op h => exact .op (hop _ _ _ h)
  | seq _ _ ih₁ ih₂ => exact .seq ih₁ ih₂
  | branch_pos h _ ih => exact .branch_pos ((htest _ _).2 h) ih
  | branch_neg h _ ih => exact .branch_neg (hrejects htest _ _ h) ih
  | loop_exit h => exact .loop_exit (hrejects htest _ _ h)
  | loop_iter h _ _ ih₁ ih₂ => exact .loop_iter ((htest _ _).2 h) ih₁ ih₂
  | loopUntil_exit h => exact .loopUntil_exit ((htest _ _).2 h)
  | loopUntil_iter h _ _ ih₁ ih₂ => exact .loopUntil_iter (hrejects htest _ _ h) ih₁ ih₂

/-- The identity maps on operations and tests leave a program unchanged. -/
@[simp] theorem Code.map_id {Op Test : Type*} (c : Code Op Test) : c.map id id = c := by
  induction c <;> simp_all [Code.map]

private theorem evalLoop_map {I J : InstructionSet} (state : I.Data → J.Data)
    (test : I.Data → Bool) (test' : J.Data → Bool) (ht : ∀ x, test x = test' (state x))
    (f : I.Data → Option (I.Data × ℕ)) (g : J.Data → Option (J.Data × ℕ))
    (hfg : ∀ x, (f x).map (Prod.map state id) = g (state x)) (exit fuel : ℕ) (x : I.Data) :
    (Code.evalLoop I test exit f fuel x).map (Prod.map state id) =
      Code.evalLoop J test' exit g fuel (state x) := by
  induction fuel generalizing x with
  | zero =>
    simp only [Code.evalLoop, ht]
    split <;> rfl
  | succ fuel ih =>
    simp only [Code.evalLoop, ht]
    split
    · rw [← hfg x]
      cases f x with
      | none => rfl
      | some ym => simp [← ih ym.1, Option.map_map, Function.comp_def]
    · rfl

/-- Translating operations and tests commutes with the fuel-bounded interpreter when states
agree on both faults and successful steps. -/
theorem Code.eval_map {I J : InstructionSet} [∀ t x, Decidable (I.Holds t x)]
    [∀ t x, Decidable (J.Holds t x)] {op : I.Op → J.Op} {test : I.Test → J.Test}
    {state : I.Data → J.Data} (hop : ∀ o x, (I.eval o x).map state = J.eval (op o) (state x))
    (htest : ∀ t x, I.Holds t x ↔ J.Holds (test t) (state x))
    (c : Code I.Op I.Test) (fuel : ℕ) (x : I.Data) :
    (c.eval I fuel x).map (Prod.map state id) = (c.map op test).eval J fuel (state x) := by
  induction c generalizing x with
  | skip => rfl
  | op o =>
    simp only [Code.eval, Code.map, ← hop, Option.map_map]
    rfl
  | seq a b ha hb =>
    simp only [Code.eval, Code.map, ← ha]
    cases a.eval I fuel x with
    | none => rfl
    | some ym => simp [← hb, Option.map_map, Function.comp_def]
  | branch t a b ha hb =>
    simp only [Code.eval, Code.map, htest]
    split <;> simp only [← ha, ← hb, Option.map_map] <;> rfl
  | loop t a h =>
    exact evalLoop_map state _ _ (fun x => by simp only [htest]) _ _ h 2 fuel x
  | loopUntil t a h =>
    exact evalLoop_map state _ _ (fun x => by simp only [htest]) _ _ h 1 fuel x

end Cslib.Program
