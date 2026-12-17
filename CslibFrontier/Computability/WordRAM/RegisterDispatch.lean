/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured

/-!
# Select a program by register tests

A fixed tree of native comparisons identifies the zero inputs. Its execution uses at most two
ticks per public register before the selected program starts on the same machine state.

A chain of comparisons with constants selects a program by the value of one register. Its
execution uses three ticks per constant before the selected program starts.

## Main definitions

* `dispatch` selects a program by which source registers hold zero.
* `switch` selects one of `n` programs by the value of a register below `n`.

## Main results

* `dispatch_exec` and `switch_exec` bound the time of the selection and say which program runs.
-/

@[expose] public section

namespace Cslib.WordRAM

variable {B : Basis} {n R : ℕ}

/-- Select a continuation by comparing each source register with the zero register. -/
def dispatch (zero : Fin R) : {n : ℕ} → (Fin n → Fin R) →
    ((Fin n → Bool) → Code B R) → Code B R
  | 0, _, p => p Fin.elim0
  | k + 1, src, p =>
    .branch (.eq (src 0) zero)
      (dispatch zero (n := k) (src ∘ Fin.succ) (fun m => p (Fin.cons true m)))
      (dispatch zero (n := k) (src ∘ Fin.succ) (fun m => p (Fin.cons false m)))

theorem dispatch_exec (zero : Fin R) (src : Fin n → Fin R)
    (p : (Fin n → Bool) → Code B R) (mask : Fin n → Bool)
    {w t : ℕ} {x y : Data R} (z : x.regs zero = 0)
    (matchesInput : ∀ i, mask i = true ↔ x.regs (src i) = 0)
    (go : ExecWithin w (p mask) x y t) :
    ExecWithin w (dispatch zero src p) x y (t + 2 * n) := by
  induction n with
  | zero =>
    have eq : Fin.elim0 = mask := funext (fun i => i.elim0)
    simpa only [dispatch, eq, Nat.mul_zero, Nat.add_zero] using go
  | succ k ih =>
    let tail := mask ∘ Fin.succ
    have cons : Fin.cons (mask 0) tail = mask := funext (Fin.cases rfl (fun _ => rfl))
    have rest (i) : tail i = true ↔ x.regs ((src ∘ Fin.succ) i) = 0 := matchesInput i.succ
    cases head : mask 0 with
    | true =>
      rw [head] at cons
      have test : (Cond.eq (src 0) zero).Holds x := ((matchesInput 0).mp head).trans z.symm
      have selected : ExecWithin w (p (Fin.cons true tail)) x y t := cons.symm ▸ go
      exact (ExecWithin.branch_pos test
        (ih (src ∘ Fin.succ) (fun m => p (Fin.cons true m)) tail rest selected)).mono (by omega)
    | false =>
      rw [head] at cons
      have test : ¬(Cond.eq (src 0) zero).Holds x := fun h => by
        have eq := (matchesInput 0).mpr (h.trans z)
        simp [head] at eq
      have selected : ExecWithin w (p (Fin.cons false tail)) x y t := cons.symm ▸ go
      exact (ExecWithin.branch_neg test
        (ih (src ∘ Fin.succ) (fun m => p (Fin.cons false m)) tail rest selected)).mono (by omega)

/-- Select one of `n` continuations by the value of register `reg`: load the constants
`n - 1, …, 0` in turn into the scratch register `tmp`, and run `next i` on the first constant `i`
equal to `reg`, or `dflt` if none is. -/
def switch (reg tmp : Fin R) (dflt : Code B R) : (n : ℕ) → (Fin n → Code B R) → Code B R
  | 0, _ => dflt
  | n + 1, next => .seq (.op (.const tmp n))
      (.branch (.eq reg tmp) (next (Fin.last n)) (switch reg tmp dflt n (next ∘ Fin.castSucc)))

/-- If register `reg` holds `i < n`, then `switch` runs `next i` from the state with `i` in the
scratch register, after at most three instructions per constant. -/
theorem switch_exec {reg tmp : Fin R} {dflt : Code B R} (distinct : reg ≠ tmp)
    (next : Fin n → Code B R) (i : Fin n) {w T : ℕ} {x y : Data R} (hx : x.regs reg = i)
    (hn : n ≤ 2 ^ w) (go : ExecWithin w (next i) (x.set tmp i) y T) :
    ExecWithin w (switch reg tmp dflt n next) x y (T + 3 * n) := by
  induction n generalizing x with
  | zero => exact i.elim0
  | succ n ih =>
    have put : ExecWithin (B := B) w (.op (.const tmp n)) x (x.set tmp n) 1 :=
      ExecWithin.const (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hn)
    have keep : (x.set tmp n).regs reg = i := (Function.update_of_ne distinct ..).trans hx
    have atTmp : (x.set tmp n).regs tmp = n := Function.update_self ..
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have reset : (x.set tmp n).set tmp j = x.set tmp j := by
        simp only [Data.set, Function.update_idem]
      have miss : ¬(Cond.eq reg tmp).Holds (x.set tmp n) := by
        change (x.set tmp n).regs reg ≠ (x.set tmp n).regs tmp
        rw [keep, atTmp]
        exact Nat.ne_of_lt j.isLt
      have rest := ih (next ∘ Fin.castSucc) j keep (Nat.le_of_succ_le hn) (reset ▸ go)
      exact (put.seq (ExecWithin.branch_neg miss rest)).mono (by omega)
    · have hit : (Cond.eq reg tmp).Holds (x.set tmp n) := keep.trans atTmp.symm
      exact (put.seq (ExecWithin.branch_pos hit go)).mono (by omega)

end Cslib.WordRAM
