/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Computability.WordRAM.Call
public import CslibFrontier.Computability.WordRAM.SymbolicExec.WP

/-!
# Routine-contract continuation lemmas for `wram_call`

Provides the weakest-precondition continuation lemmas (`WP.of_spec`, `WP.of_spec'`, `WP.mono'`,
`WP.of_execWithin_eq`, `WP.of_execWithin_and`, `WP.of_execWithin_wit`, their `WP.Exact`
counterparts, and `ExecWithin.rename_post_of_exec` / `Exec.rename_post_of_exec`) consumed by
`CslibFrontier.Computability.WordRAM.SymbolicExec.Call`.

## Main results

* `Cslib.WordRAM.WP.of_spec`, `Cslib.WordRAM.WP.of_spec'`, `Cslib.WordRAM.WP.mono'`: bounded-time
  continuation rules.
* `Cslib.WordRAM.WP.Exact.of_spec`, `Cslib.WordRAM.WP.Exact.of_spec'`,
  `Cslib.WordRAM.WP.Exact.mono'`: exact-count continuation rules.
-/

public section

namespace Cslib.WordRAM

section Continuation

variable {B : Basis} {r w T : ℕ} {c : Code B r} {x y : Data r}

section Post

variable {P : Data r → Prop} {Q Q' : Data r → ℕ → Prop}

/-- Continue from a routine's complete postcondition at its given instruction allowance. -/
theorem WP.of_spec (h : ∃ y, ExecWithin w c x y T ∧ P y) (hQ : ∀ y, P y → Q y T) : WP w c x Q :=
  let ⟨y, hy, hP⟩ := h
  WP.of_execWithin hy (hQ y hP)

/-- Continue from a routine's complete postcondition while retaining its `ExecWithin` witness
in context so `regs_frame` and `mem_frame` can use `hy.regs_eq` and `hy.mem_eq`. -/
theorem WP.of_spec' (h : ∃ y, ExecWithin w c x y T ∧ P y)
    (hQ : ∀ y, ExecWithin w c x y T → P y → Q y T) : WP w c x Q :=
  let ⟨y, hy, hP⟩ := h
  WP.of_execWithin hy (hQ y hy hP)

/-- Weaken a `WP` postcondition while retaining its `ExecWithin` witness in context. -/
theorem WP.mono' (h : WP w c x Q) (hQ : ∀ y T, ExecWithin w c x y T → Q y T → Q' y T) :
    WP w c x Q' :=
  let ⟨y, T, he, hq⟩ := h
  WP.of_execWithin he (hQ y T he hq)

/-- Continue from a direct `ExecWithin` contract while retaining `y' = y` and the witness. -/
theorem WP.of_execWithin_eq (h : ExecWithin w c x y T)
    (hQ : ∀ y', ExecWithin w c x y' T → y' = y → Q y' T) : WP w c x Q :=
  WP.of_execWithin h (hQ y h rfl)

/-- Continue from a routine's complete postcondition at its exact instruction count. -/
theorem WP.Exact.of_spec (h : ∃ y, Exec w c x y T ∧ P y) (hQ : ∀ y, P y → Q y T) :
    WP.Exact w c x Q :=
  let ⟨y, hy, hP⟩ := h
  WP.Exact.of_exec hy (hQ y hP)

/-- Continue from a routine's complete postcondition at its exact instruction count, retaining
its `Exec` witness so `regs_frame` and `mem_frame` can use `hy.regs_eq` and `hy.mem_eq`. -/
theorem WP.Exact.of_spec' (h : ∃ y, Exec w c x y T ∧ P y)
    (hQ : ∀ y, Exec w c x y T → P y → Q y T) : WP.Exact w c x Q :=
  let ⟨y, hy, hP⟩ := h
  WP.Exact.of_exec hy (hQ y hy hP)

/-- Weaken a `WP.Exact` postcondition while retaining its `Exec` witness in context. -/
theorem WP.Exact.mono' (h : WP.Exact w c x Q) (hQ : ∀ y T, Exec w c x y T → Q y T → Q' y T) :
    WP.Exact w c x Q' :=
  let ⟨y, T, he, hq⟩ := h
  WP.Exact.of_exec he (hQ y T he hq)

/-- Continue from a direct `Exec` contract while retaining `y' = y` and the witness. -/
theorem WP.Exact.of_exec_eq (h : Exec w c x y T)
    (hQ : ∀ y', Exec w c x y' T → y' = y → Q y' T) : WP.Exact w c x Q :=
  WP.Exact.of_exec h (hQ y h rfl)

/-- `WP.of_execWithin` keeping `h` in context as an `ExecWithin` witness. -/
theorem WP.of_execWithin_wit (h : ExecWithin w c x y T)
    (hQ : ExecWithin w c x y T → Q y T) : WP w c x Q :=
  WP.of_execWithin h (hQ h)

/-- `WP.Exact.of_exec` keeping `h` in context as an `Exec` witness. -/
theorem WP.Exact.of_exec_wit (h : Exec w c x y T)
    (hQ : Exec w c x y T → Q y T) : WP.Exact w c x Q :=
  WP.Exact.of_exec h (hQ h)

end Post

section PropAnd

variable {P : Prop} {Q : Data r → ℕ → Prop}

/-- Continue from a direct `ExecWithin w c x y T ∧ P` pair while retaining the witness. -/
theorem WP.of_execWithin_and (h : ExecWithin w c x y T ∧ P)
    (hQ : ExecWithin w c x y T → P → Q y T) : WP w c x Q :=
  WP.of_execWithin h.1 (hQ h.1 h.2)

/-- Continue from a direct `Exec w c x y T ∧ P` pair while retaining the witness. -/
theorem WP.Exact.of_exec_and (h : Exec w c x y T ∧ P)
    (hQ : Exec w c x y T → P → Q y T) : WP.Exact w c x Q :=
  WP.Exact.of_exec h.1 (hQ h.1 h.2)

end PropAnd

end Continuation

/-- Renamed existential view of a direct `ExecWithin` execution. -/
theorem ExecWithin.rename_post_of_exec {B : Basis} {r s w t : ℕ} {f : Fin r → Fin s}
    (hf : f.Injective) {c : Code B r} {x : Data s} {y : Data r}
    (h : ExecWithin w c (x.comap f) y t) :
    ∃ z, ExecWithin w (c.rename f) x z t ∧ z.comap f = y ∧
      ∀ i, (∀ j, f j ≠ i) → z.regs i = x.regs i :=
  ExecWithin.rename_post (Q := (· = y)) hf ⟨y, h, rfl⟩

/-- Renamed existential view of a direct `Exec` execution. -/
theorem Exec.rename_post_of_exec {B : Basis} {r s w t : ℕ} {f : Fin r → Fin s}
    (hf : f.Injective) {c : Code B r} {x : Data s} {y : Data r}
    (h : Exec w c (x.comap f) y t) :
    ∃ z, Exec w (c.rename f) x z t ∧ z.comap f = y ∧
      ∀ i, (∀ j, f j ≠ i) → z.regs i = x.regs i :=
  Exec.rename_post (Q := (· = y)) hf ⟨y, h, rfl⟩

end Cslib.WordRAM

end
