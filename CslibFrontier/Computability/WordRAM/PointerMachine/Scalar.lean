/-
Copyright (c) 2026 Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.PointerMachine.Defs

/-! # Scalar instruction lowering

Every register-only standard word-RAM operation lowers to one pointer-machine scalar
instruction. The proof preserves source register values and every dictionary scratch register,
heap record and pointer register. Successful source evaluation supplies the overflow premise;
the target has no scalar word-width restriction.
-/

public section
namespace Cslib.WordRAM.PointerMachine
variable {w r : ℕ}

/-- Lower a register-only source operation; memory operations are handled by the dictionary. -/
@[expose] def scalar : Op .standard r → Option (Cslib.PointerMachine.Instr (model w) (layout r))
  | .const d n => some (.op (.constant n) (register d) 0 0)
  | .copy d s => some (.moveData (register d) (register s))
  | .alu (.bin f) d args => some (.op (.bin f) (register d)
      (register (args (0 : Fin 2))) (register (args (1 : Fin 2))))
  | .alu .width d _ => some (.op .width (register d) 0 0)
  | .load .. | .store .. => none

/-- Every lowered scalar operation writes some value into one source register and leaves
memory unchanged. -/
theorem scalar_effect_eq_setData {o : Op .standard r}
    {i : Cslib.PointerMachine.Instr (model w) (layout r)} {x y : Data r}
    {s : Cslib.PointerMachine.State (model w) (layout r)}
    (same : ∀ j, s.data (register j) = x.regs j)
    (lowered : scalar o = some i) (evaluated : o.eval w x = some y) :
    ∃ d v, i.effect s = s.setData (register d) v ∧ y = x.set d v := by
  cases o with
  | const d n =>
    cases Option.some.inj lowered
    obtain ⟨_, rfl⟩ := Data.put_eq_some.mp evaluated
    exact ⟨d, n, rfl, rfl⟩
  | copy d src =>
    cases Option.some.inj lowered
    cases Option.some.inj evaluated
    exact ⟨d, x.regs src, by simp [Cslib.PointerMachine.Instr.effect, same], rfl⟩
  | alu f d args =>
    cases f with
    | bin f =>
      change Fin 2 → Fin r at args
      cases Option.some.inj lowered
      obtain ⟨_, rfl⟩ := Data.put_eq_some.mp (evaluated : x.put w d _ = some y)
      exact ⟨d, _, by simp [Cslib.PointerMachine.Instr.effect, model, same], rfl⟩
    | width =>
      cases Option.some.inj lowered
      obtain ⟨_, rfl⟩ := Data.put_eq_some.mp (evaluated : x.put w d w = some y)
      exact ⟨d, w, rfl, rfl⟩
  | load _ _ | store _ _ => cases lowered

/-- Successful scalar source evaluation has the same register effect after lowering.
All four dictionary scratch scalars and the entire pointer heap are preserved. -/
theorem scalar_correct (o : Op .standard r) (i : Cslib.PointerMachine.Instr (model w) (layout r))
    (x y : Data r) (s : Cslib.PointerMachine.State (model w) (layout r))
    (same : ∀ j, s.data (register j) = x.regs j)
    (lowered : scalar o = some i) (evaluated : o.eval w x = some y) :
    (∀ j, (i.effect s).data (register j) = y.regs j) ∧
    (∀ j, j.val < 4 → (i.effect s).data j = s.data j) ∧
    (i.effect s).heap = s.heap ∧ (i.effect s).ptr = s.ptr := by
  obtain ⟨d, v, hi, rfl⟩ := scalar_effect_eq_setData same lowered evaluated
  rw [hi]
  refine ⟨fun j => ?_, fun j hj => by grind, rfl, rfl⟩
  simp only [Data.set_regs, Function.update_apply]
  grind

end Cslib.WordRAM.PointerMachine
