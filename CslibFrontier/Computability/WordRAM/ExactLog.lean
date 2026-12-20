/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Structured
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.Fits

/-!
# Exact-basis Word-RAM binary logarithms and arithmetic helpers

This file provides structured subprograms over `Cslib.WordRAM.Basis.exact` for floor and ceiling
base-`2` logarithms (`log2Loop` and `clog2Loop`), an equal-cost register-maximum gadget (`maxCode`),
and an `.exactBin` execution helper (`exec_exactBin`).

Whereas `Cslib.WordRAM.NatLog` and `Cslib.WordRAM.NatClog` are
`Code .standard 4` programs with `ExecWithin` upper bounds, the subprograms here operate in the
`.exact` basis using right-shift division by `2` (`>>> 1`) and carry exact closed-form `Exec` step
counts (`4 * Nat.log 2 rem + 2` and `5 * Nat.clog 2 rem + 2`) together with explicit final-state
formulas (`log2LoopData` and `clog2LoopData`) for embedding via `Code.rename`.

## Main definitions

* `Cslib.WordRAM.ExactLog.maxCode`: 3-instruction equal-cost branch computing the
  maximum of two registers.
* `Cslib.WordRAM.ExactLog.log2Body`,
  `Cslib.WordRAM.ExactLog.log2Loop`,
  `Cslib.WordRAM.ExactLog.log2LoopData`: floor-`log₂` loop over `Basis.exact`.
* `Cslib.WordRAM.ExactLog.clog2Body`,
  `Cslib.WordRAM.ExactLog.clog2Loop`,
  `Cslib.WordRAM.ExactLog.clog2LoopData`: ceiling-`log₂` loop over `Basis.exact`.

## Main results

* `Cslib.WordRAM.ExactLog.exec_exactBin`: single-instruction execution of `.exactBin`.
* `Cslib.WordRAM.ExactLog.maxCode_exec`: 3-instruction execution of `maxCode`.
* `Cslib.WordRAM.ExactLog.log2Loop_exec`: exact `4 * Nat.log 2 rem + 2`-instruction
  execution of `log2Loop`.
* `Cslib.WordRAM.ExactLog.clog2Loop_exec`: exact `5 * Nat.clog 2 rem + 2`-instruction
  execution of `clog2Loop`.
-/

public section

namespace Cslib.WordRAM.ExactLog

open Cslib.WordRAM

/-- Execute a single `.exactBin` operation when `evalExact` returns `some v` and `Fits w v`. -/
theorem exec_exactBin {w r : ℕ} {f : BinOp} {dst i j : Fin r} {d : Data r} {v : ℕ}
    (hev : f.evalExact (d.regs i) (d.regs j) = some v) (hfit : Fits w v) :
    Exec w (.op (.exactBin f dst i j) : Code .exact r) d (d.set dst v) 1 := by
  apply Exec.op
  rw [Op.eval_exactBin, hev]
  exact Data.put_of_fits hfit

/-- 3-instruction equal-cost branch setting register `dst` to `max (x.regs a) (x.regs b)`. -/
@[expose] def maxCode {n : ℕ} (dst a b : Fin n) : Code .exact n :=
  .branch (.lt a b) (.seq (.op (.copy dst b)) (.op (.copy dst dst))) (.op (.copy dst a))

/-- `maxCode dst a b` executes deterministically in 3 instructions and sets `dst` to
`max (x.regs a) (x.regs b)`. -/
theorem maxCode_exec {w n : ℕ} (dst a b : Fin n) (x : Data n) :
    Exec w (maxCode dst a b) x (x.set dst (max (x.regs a) (x.regs b))) 3 := by
  refine WP.Exact.exec ?_
  wram_exec [maxCode]
  · rw [Data.set_set, max_eq_right hc.le]
  · rw [max_eq_left (not_lt.mp hc)]

/-- Shared exact-step induction for 3-register halving loops (`reg 0 = rem`, `reg 1 = acc`,
`reg 2 = 1`) with guard `1 < rem`: if each iteration runs `body` in `t` instructions, updating
`rem ↦ step rem` and `acc ↦ acc + 1` while preserving `inv`, and `f` counts iterations (`f r = 0`
for `r ≤ 1` and `f (step r) + 1 = f r` for `1 < r`), then `.loop (.lt 2 0) body` executes in
`(t + 2) * f rem + 2` instructions and accumulates `acc + f rem` into register `1`. -/
private theorem halvingLoop_exec {w t : ℕ} {body : Code .exact 3}
    {step f : ℕ → ℕ} {inv : ℕ → Prop}
    (hf0 : ∀ r ≤ 1, f r = 0)
    (hf_step : ∀ r, 1 < r → f (step r) + 1 = f r)
    (hstep_pos : ∀ r, 1 < r → 0 < step r)
    (hinv_step : ∀ r, 1 < r → inv r → inv (step r))
    (hbody : ∀ {r a : ℕ} {y : Data 3}, 1 < r →
      y.regs 0 = r → y.regs 1 = a → y.regs 2 = 1 → inv r → Fits w (a + 1) →
      Exec w body y ((y.set 0 (step r)).set 1 (a + 1)) t)
    (rem : ℕ) {acc : ℕ} {x : Data 3}
    (hrem : x.regs 0 = rem) (hacc : x.regs 1 = acc) (hone : x.regs 2 = 1)
    (hinv : inv rem) (hfit_acc : Fits w (acc + f rem)) :
    Exec w (.loop (.lt 2 0) body) x
      ((x.set 0 (if rem = 0 then 0 else 1)).set 1 (acc + f rem))
      ((t + 2) * f rem + 2) := by
  generalize hk : f rem = k at hfit_acc ⊢
  induction k generalizing rem acc x with
  | zero =>
    have hle : rem ≤ 1 := not_lt.mp fun h => Nat.succ_ne_zero _ ((hf_step rem h).trans hk)
    rw [Nat.mul_zero, zero_add, show (if rem = 0 then 0 else 1) = rem by split_ifs <;> omega,
      add_zero, ← hrem, Data.set_eq_self, ← hacc, Data.set_eq_self]
    exact Exec.loop_exit (by simp only [Cond.Holds, hrem, hone]; omega)
  | succ k ih =>
    have hlt : 1 < rem := lt_of_not_ge fun h => Nat.succ_ne_zero k (hk.symm.trans (hf0 rem h))
    have hrest := ih (step rem) (acc := acc + 1) (x := (x.set 0 (step rem)).set 1 (acc + 1))
      (by wram_simp) (by wram_simp) (by wram_simp [hone]) (hinv_step rem hlt hinv)
      (Nat.succ.inj ((hf_step rem hlt).trans hk))
      (by rwa [show acc + 1 + k = acc + (k + 1) by omega])
    convert Exec.loop_iter (by simp only [Cond.Holds, hrem, hone]; omega)
      (hbody hlt hrem hacc hone hinv (by fits)) hrest using 1
    · refine Data.ext (Eq.symm ?_) rfl
      simp only [Data.set_regs, show rem ≠ 0 by omega, (hstep_pos rem hlt).ne', ↓reduceIte,
        show acc + 1 + k = acc + (k + 1) by omega]
      rw [Function.update_comm (by decide : (0 : Fin 3) ≠ 1), Function.update_idem,
        Function.update_comm (by decide : (1 : Fin 3) ≠ 0), Function.update_idem]
    · rw [Nat.mul_succ]
      omega

/-- One iteration of the floor-`log₂` loop on `Data 3` (`reg 0 = rem`, `reg 1 = acc`,
`reg 2 = 1`): shifts `rem` right by `1` (`rem / 2`) and increments `acc`. -/
@[expose] def log2Body : Code .exact 3 :=
  .seq (.op (.exactBin .shiftRight 0 0 2))
       (.op (.exactBin .add 1 1 2))

private theorem log2Body_exec {w r a : ℕ} {y : Data 3}
    (hr : y.regs 0 = r) (ha : y.regs 1 = a) (h1 : y.regs 2 = 1)
    (hfit_r : Fits w r) (hfit_a : Fits w (a + 1)) :
    Exec w log2Body y ((y.set 0 (r / 2)).set 1 (a + 1)) 2 :=
  Exec.seq
    (exec_exactBin (by simp only [BinOp.evalExact, hr, h1, Nat.shiftRight_eq_div_pow, pow_one])
      (hfit_r.of_le (Nat.div_le_self _ _)))
    (exec_exactBin (by wram_simp [BinOp.evalExact, ha, h1]) hfit_a)

/-- Floor-`log₂` loop `while 1 < rem do [ rem ← rem >>> 1; acc ← acc + 1 ]`. -/
@[expose] def log2Loop : Code .exact 3 :=
  .loop (.lt 2 0) log2Body

/-- Closed-form final state of `log2Loop` starting from `rem` in register `0` and `acc` in
register `1`. -/
@[expose] def log2LoopData (rem acc : ℕ) (x : Data 3) : Data 3 :=
  (x.set 0 (if rem = 0 then 0 else 1)).set 1 (acc + Nat.log 2 rem)

/-- `log2Loop` executes deterministically in `4 * Nat.log 2 rem + 2` instructions, accumulating
`acc + Nat.log 2 rem` into register `1` and preserving all memory. -/
theorem log2Loop_exec {w : ℕ} (rem : ℕ) {acc : ℕ} {x : Data 3}
    (hrem : x.regs 0 = rem) (hacc : x.regs 1 = acc) (hone : x.regs 2 = 1)
    (hfit_rem : Fits w rem) (hfit_acc : Fits w (acc + Nat.log 2 rem)) :
    Exec w log2Loop x (log2LoopData rem acc x) (4 * Nat.log 2 rem + 2) :=
  halvingLoop_exec (t := 2) (step := (· / 2)) (f := Nat.log 2) (inv := Fits w)
    (fun _ hr => Nat.log_of_lt (by omega))
    (fun _ hr => (Nat.log_of_one_lt_of_le (by decide) (by omega)).symm)
    (fun _ _ => by omega) (fun _ _ h => h.of_le (Nat.div_le_self _ _))
    (fun _ => log2Body_exec) rem hrem hacc hone hfit_rem hfit_acc

/-- Body of `clog2Loop` on `Data 3` (`reg 0 = rem`, `reg 1 = acc`, `reg 2 = 1`): updates
`rem ← (rem + 1) >>> 1` (`= (rem + 1) / 2`) and `acc ← acc + 1`. -/
@[expose] def clog2Body : Code .exact 3 :=
  .seq (.op (.exactBin .add 0 0 2))
  (.seq (.op (.exactBin .shiftRight 0 0 2))
        (.op (.exactBin .add 1 1 2)))

/-- Ceiling-`log₂` loop `while 1 < rem do [ rem ← (rem + 1) >>> 1; acc ← acc + 1 ]`. -/
@[expose] def clog2Loop : Code .exact 3 :=
  .loop (.lt 2 0) clog2Body

/-- Closed-form final state of `clog2Loop`. -/
@[expose] def clog2LoopData (rem acc : ℕ) (x : Data 3) : Data 3 :=
  (x.set 0 (if rem = 0 then 0 else 1)).set 1 (acc + Nat.clog 2 rem)

/-- `clog2Loop` executes deterministically in `5 * Nat.clog 2 rem + 2` instructions, accumulating
`acc + Nat.clog 2 rem` into register `1` and preserving all memory. -/
theorem clog2Loop_exec {w : ℕ} (rem : ℕ) {acc : ℕ} {x : Data 3}
    (hrem : x.regs 0 = rem) (hacc : x.regs 1 = acc) (hone : x.regs 2 = 1)
    (hfit_rem1 : Fits w (rem + 1)) (hfit_acc : Fits w (acc + Nat.clog 2 rem)) :
    Exec w clog2Loop x (clog2LoopData rem acc x) (5 * Nat.clog 2 rem + 2) :=
  halvingLoop_exec (t := 3) (step := fun r => (r + 1) / 2) (f := Nat.clog 2)
    (inv := fun r => Fits w (r + 1))
    (fun _ hr => Nat.clog_of_right_le_one hr 2)
    (fun _ hr => (Nat.clog_of_one_lt (by decide) hr).symm)
    (fun _ _ => by omega) (fun _ _ _ => by fits)
    (fun {r _ y} _ hr ha h1 hfit_r hfit_a => by
      rw [← Data.set_set (i := 0) (u := r + 1)]
      exact Exec.seq
        (exec_exactBin (d := y) (f := .add) (dst := 0) (i := 0) (j := 2)
          (by simp only [BinOp.evalExact, hr, h1]) hfit_r)
        (log2Body_exec (by wram_simp) (by wram_simp [ha]) (by wram_simp [h1]) hfit_r hfit_a))
    rem hrem hacc hone hfit_rem1 hfit_acc

end Cslib.WordRAM.ExactLog
