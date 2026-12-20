/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp

/-!
# Shared Word-RAM `SubroutineCode` Allocator and Increment Helpers

This module factors out the exact-basis `SubroutineCode` plumbing repeated across Word-RAM data
structures built on `Cslib.WordRAM.SubroutineCode` and
`Cslib.DataStructure.WordRAM.StateTransitionImpl`:

* **Cursor increment (`incCurAdd_eval`):** evaluates the single-instruction `zeroFillCode` cursor
  increment `cur ← cur + one` (`Op.exactBin .add cur cur one`) whenever `one = 1` and
  `x.regs cur + 1` fits in `w` bits.
* **Bump-pointer allocation (`allocSpanBump`, `allocSpanConst`):** standard 2-instruction
  register-length (`base ← frontier; frontier ← frontier + len`) and 3-instruction constant-length
  (`base ← frontier; tmp ← #space; frontier ← frontier + tmp`) exact-basis span allocators,
  together with `execWithin_allocSpanBump` and `execWithin_allocSpanConst`.
* **Block-footprint membership (`mem_block_footprint_add`):** direct offset-in-block membership
  for `(Block.mk base len).footprint`.

## Main definitions

* `Cslib.DataStructure.WordRAM.allocSpanBump`: 2-instruction register-length bump allocator.
* `Cslib.DataStructure.WordRAM.allocSpanConst`: 3-instruction constant-length bump allocator.

## Main results

* `Cslib.DataStructure.WordRAM.incCurAdd_eval`: exact-basis cursor-increment evaluation rule for
  `SubroutineBase.incCur_eval`.
* `Cslib.DataStructure.WordRAM.execWithin_allocSpanBump`,
  `Cslib.DataStructure.WordRAM.execWithin_allocSpanConst`: execution and `initParams`-framing
  rules for `SubroutineBase.span_exec`.
* `Cslib.DataStructure.WordRAM.mem_block_footprint_add`: offset membership in `Block.footprint`.
-/

@[expose] public section

namespace Cslib.DataStructure.WordRAM

open Cslib.WordRAM

/-- Exact-basis single-instruction cursor increment `cur ← cur + one` evaluates to
`x.set cur (x.regs cur + 1)` whenever `one` holds `1` and `x.regs cur + 1` fits in `w` bits. -/
theorem incCurAdd_eval {r w : ℕ} {cur one : Fin r} {x : Data r}
    (h1 : x.regs one = 1) (hfit : Fits w (x.regs cur + 1)) :
    (Op.exactBin .add cur cur one).eval w x = some (x.set cur (x.regs cur + 1)) := by
  rw [Op.eval_exactBin, h1, BinOp.evalExact, Option.bind_some]
  exact Data.put_of_fits hfit

/-- Two-instruction exact-basis bump allocator
`baseReg ← frontierReg; frontierReg ← frontierReg + lenReg`. -/
def allocSpanBump {r : ℕ} (baseReg frontierReg lenReg : Fin r) : Code .exact r :=
  .seq (.op (.copy baseReg frontierReg))
    (.op (.exactBin .add frontierReg frontierReg lenReg))

/-- Exact 2-instruction execution of `allocSpanBump`: records `baseReg = base`, advances
`frontierReg = base + space`, preserves memory, and preserves every `initParams` register
disjoint from `baseReg` and `frontierReg`. -/
theorem execWithin_allocSpanBump {r k w base space : ℕ}
    {baseReg frontierReg lenReg : Fin r}
    {initParams : Fin k → Fin r} {params : Fin k → ℕ}
    (hfit : Fits w (base + space)) {x : Data r}
    (hfr : x.regs frontierReg = base) (hlen : x.regs lenReg = space)
    (hpar_eq : ∀ j, x.regs (initParams j) = params j)
    (hbf : baseReg ≠ frontierReg := by decide)
    (hbl : baseReg ≠ lenReg := by decide)
    (hpar : ∀ j, initParams j ≠ baseReg ∧ initParams j ≠ frontierReg := by decide) :
    ∃ x₁, ExecWithin w (allocSpanBump baseReg frontierReg lenReg) x x₁ 2 ∧
      x₁.mem = x.mem ∧
      x₁.regs baseReg = base ∧
      x₁.regs frontierReg = base + space ∧
      ∀ j, x₁.regs (initParams j) = params j := by
  let x₀ := x.set baseReg base
  have h1 : Exec (B := .exact) w (.op (.copy baseReg frontierReg)) x x₀ 1 :=
    .op (by simp only [Op.eval, hfr, x₀])
  have hfr₀ : x₀.regs frontierReg = base := by update_simp [x₀, Data.set_regs] using hfr
  have hlen₀ : x₀.regs lenReg = space := by update_simp [x₀, Data.set_regs] using hlen
  have h2 : Exec w (.op (.exactBin .add frontierReg frontierReg lenReg)) x₀
      (x₀.set frontierReg (base + space)) 1 :=
    .op (by
      simp only [Op.eval_exactBin, BinOp.evalExact, Option.bind_some, hfr₀, hlen₀,
        Data.put_of_fits hfit])
  refine ⟨x₀.set frontierReg (base + space), (h1.seq h2).within, rfl,
    by update_simp [x₀, Data.set_regs], by update_simp [Data.set_regs], fun j => ?_⟩
  obtain ⟨hbj, hfj⟩ := hpar j
  update_simp [x₀, Data.set_regs] using hpar_eq j

/-- Three-instruction exact-basis constant-size bump allocator
`baseReg ← frontierReg; tmpReg ← #space; frontierReg ← frontierReg + tmpReg`. -/
def allocSpanConst {r : ℕ} (baseReg frontierReg tmpReg : Fin r) (space : ℕ) : Code .exact r :=
  .seq (.op (.copy baseReg frontierReg))
    (.seq (.op (.const tmpReg space))
      (.op (.exactBin .add frontierReg frontierReg tmpReg)))

/-- Exact 3-instruction execution of `allocSpanConst`: records `baseReg = base`, advances
`frontierReg = base + space`, preserves memory, and preserves every `initParams` register
disjoint from `baseReg`, `frontierReg`, and `tmpReg`. -/
theorem execWithin_allocSpanConst {r k w base space : ℕ}
    {baseReg frontierReg tmpReg : Fin r}
    {initParams : Fin k → Fin r} {params : Fin k → ℕ}
    (hfit : Fits w (base + space)) {x : Data r}
    (hfr : x.regs frontierReg = base)
    (hpar_eq : ∀ j, x.regs (initParams j) = params j)
    (hbf : baseReg ≠ frontierReg := by decide)
    (hbt : baseReg ≠ tmpReg := by decide)
    (hft : frontierReg ≠ tmpReg := by decide)
    (hpar : ∀ j, initParams j ≠ baseReg ∧ initParams j ≠ frontierReg ∧
      initParams j ≠ tmpReg := by decide) :
    ∃ x₁, ExecWithin w (allocSpanConst baseReg frontierReg tmpReg space) x x₁ 3 ∧
      x₁.mem = x.mem ∧
      x₁.regs baseReg = base ∧
      x₁.regs frontierReg = base + space ∧
      ∀ j, x₁.regs (initParams j) = params j := by
  let x₀ := x.set baseReg base
  let x₁ := x₀.set tmpReg space
  have h1 : Exec (B := .exact) w (.op (.copy baseReg frontierReg)) x x₀ 1 :=
    .op (by simp only [Op.eval, hfr, x₀])
  have h2 : Exec (B := .exact) w (.op (.const tmpReg space)) x₀ x₁ 1 :=
    .op (by simp only [Op.eval, Data.put_of_fits (by fits : Fits w space), x₁])
  have hfr₁ : x₁.regs frontierReg = base := by update_simp [x₁, x₀, Data.set_regs] using hfr
  have htmp₁ : x₁.regs tmpReg = space := by update_simp [x₁, Data.set_regs]
  have h3 : Exec w (.op (.exactBin .add frontierReg frontierReg tmpReg)) x₁
      (x₁.set frontierReg (base + space)) 1 :=
    .op (by
      simp only [Op.eval_exactBin, BinOp.evalExact, Option.bind_some, hfr₁, htmp₁,
        Data.put_of_fits hfit])
  refine ⟨x₁.set frontierReg (base + space), (h1.seq (h2.seq h3)).within, rfl,
    by update_simp [x₁, x₀, Data.set_regs], by update_simp [Data.set_regs], fun j => ?_⟩
  obtain ⟨hbj, hfj, htj⟩ := hpar j
  update_simp [x₁, x₀, Data.set_regs] using hpar_eq j

/-- Every offset `off < len` lies in `(Block.mk base len).footprint`. -/
theorem mem_block_footprint_add {base len off : ℕ} (hoff : off < len) :
    base + off ∈ (Block.mk base len).footprint :=
  Block.mem_footprint.mpr ⟨Nat.le_add_right base off, Nat.add_lt_add_left hoff base⟩

end Cslib.DataStructure.WordRAM
