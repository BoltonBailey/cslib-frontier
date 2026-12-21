/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshTableAdmission
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Tactic.FinIndex
import Mathlib.Tactic.FinCases

/-!
# Visit every region with one fixed refresh validator

Each iteration reloads the same checker, advances the old-width, private-payload and copy-count
cursors, and retains a single acceptance bit. The number of regions is a public register.

## Main results

* `exec` lifts a uniform bound on read-only row checks to a bound on the whole loop,
  preserving memory and computing the conjunction of their verdicts.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeAdmissionLoop

open WordRAM RotationMap

/-- Starting addresses, row widths and fixed parameters of the region checks. -/
structure Layout where
  /-- Starting address of the old widths. -/
  oldBase : ℕ
  /-- Starting address of the raw payload words. -/
  rawBase : ℕ
  /-- Starting address of the per-region copy counts. -/
  copyBase : ℕ
  /-- Number of old widths in each region. -/
  oldCount : ℕ
  /-- Number of raw payload words in each region. -/
  rawCount : ℕ
  /-- Upper bound on the old widths. -/
  widthLimit : ℕ
  /-- Mass coefficient in the integer energy comparison. -/
  mass : ℕ
  /-- Scaled negative part of the rate numerator. -/
  negative : ℕ
  /-- Scaled positive part of the rate numerator. -/
  positive : ℕ
  /-- Additive allowance in the energy comparison. -/
  allowance : ℕ
  /-- Multiplier applied to the copy count to form the scan head. -/
  power : ℕ

/-- Input state of the table checker for region `i`. -/
@[expose] def Layout.row (a : Layout) (i : ℕ) (mem : ℕ → ℕ) :=
  NativeTableAdmission.initial (a.oldBase + i * a.oldCount) a.oldCount a.widthLimit
    (a.rawBase + i * a.rawCount) a.rawCount a.mass a.negative a.positive a.allowance
    (a.copyBase + i) a.power mem

private abbrev saved (i : Fin 32) : Fin 68 := ⟨i.val, by omega⟩
private abbrev bank (i : Fin 32) : Fin 68 := ⟨32 + i.val, by omega⟩
private abbrev idx : Fin 68 := 64
private abbrev stop : Fin 68 := 65
private abbrev one : Fin 68 := 66
/-- Register holding the conjunction of completed checks. -/
abbrev verdict : Fin 68 := 67

private def reload : Code .exact 68 := copyBank saved bank idx
private abbrev copyPtr : Fin 68 := saved 30
private abbrev rawCount : Fin 68 := saved 17
private abbrev rawPtr : Fin 68 := saved 16
private abbrev oldPtr : Fin 68 := saved 6
private abbrev oldCount : Fin 68 := saved 7
private abbrev lookupPtr : Fin 68 := saved 0
private abbrev rowVerdict : Fin 68 := bank NativeTableAdmission.result
private def advance : Code .exact 68 := ram_exact[
  verdict ← verdict * rowVerdict;
  lookupPtr ← lookupPtr + oldCount; oldPtr ← oldPtr + oldCount;
  rawPtr ← rawPtr + rawCount; copyPtr ← copyPtr + one; idx ← idx + one]

private def visit (body : Code .exact 32) : Code .exact 68 :=
  .seq reload (.seq (body.rename bank) advance)

/-- Loop over all regions, reusing the same table checker. -/
def code (n B : ℕ) (table : (RefreshTie (Fin n) → Fin (B + 1)) → ℕ) : Code .exact 68 :=
  .loop (.lt idx stop) (visit (NativeTableAdmission.code n B table))

/-- Start at region zero with an empty conjunction and the given memory. -/
@[expose] def initial (a : Layout) (count : ℕ) (mem : ℕ → ℕ) : Data 68 :=
  ⟨Fin.append (a.row 0 mem).regs
    (Fin.append (fun _ : Fin 32 => 0) (![0, count, 1, 1] : Fin 4 → ℕ)), mem⟩

private theorem moved (a : Layout) (i : ℕ) (mem : ℕ → ℕ) (j : Fin 32)
    (hj : j ≠ 0 ∧ j ≠ 6 ∧ j ≠ 16 ∧ j ≠ 30) :
    (a.row i mem).regs j = (a.row (i + 1) mem).regs j := by
  fin_cases j <;> first | rfl | simp at hj

open Classical in
/-- Aggregate the exact verdicts of the row machine without guessing a single row parameter. -/
theorem exec (a : Layout) (n B count : ℕ) (table : (RefreshTie (Fin n) → Fin (B + 1)) → ℕ)
    (mem : ℕ → ℕ) (legal : ℕ → Prop) {w ticks : ℕ}
    (oldRoom : 0 < count → Fits w (a.oldBase + count * a.oldCount))
    (rawRoom : 0 < count → Fits w (a.rawBase + count * a.rawCount))
    (copyRoom : 0 < count → Fits w (a.copyBase + count))
    (check : ∀ i < count, ∃ y, ExecWithin w (NativeTableAdmission.code n B table) (a.row i mem) y
      ticks ∧ y.mem = mem ∧ y.regs NativeTableAdmission.result = (decide (legal i)).toNat) :
    ∃ y, ExecWithin w (code n B table) (initial a count mem) y ((ticks + 41) * count + 2) ∧
      y.mem = mem ∧ y.regs verdict = (decide (∀ i < count, legal i)).toNat := by
  let P (i : ℕ) (x : Data 68) := x.regs stop = count ∧ x.regs one = 1 ∧ x.mem = mem ∧
    (∀ j, x.regs (saved j) = (a.row i mem).regs j) ∧
    x.regs verdict = (decide (∀ j < i, legal j)).toNat
  have inject : Function.Injective bank := by
    intro i j h
    fin_index
  have loop := @ExecWithin.loop_count .exact 68 w count (ticks + 39) idx stop
    (visit (NativeTableAdmission.code n B table)) P (fun _ v => v.1)
  have stepExec (x : Data 68) (ready : P (x.regs idx) x) (more : x.regs idx < count) :
      ∃ z, ExecWithin w (visit (NativeTableAdmission.code n B table)) x z (ticks + 39) ∧
        P (x.regs idx + 1) z ∧ z.regs idx = x.regs idx + 1 := by
    obtain ⟨hs, ho, hm, row, flag⟩ := ready
    let i := x.regs idx
    have start : x.regs idx = i := rfl
    obtain ⟨u, copy, um, regs, keep⟩ := copyBank_exec (B := .exact) saved bank idx inject
      (by fin_index [saved, bank]) w x
    have loaded : u.comap bank = a.row i mem :=
      Data.ext (funext fun j => (regs j).trans (row j)) (um.trans hm)
    have test := check i more
    rw [← loaded] at test
    obtain ⟨v, body, ⟨vm, bit⟩, held⟩ := ExecWithin.rename_post inject test
    have stable (j : Fin 68) (outside : j.val < 32 ∨ 64 ≤ j.val := by decide) :
        v.regs j = x.regs j := by
      have ne (k : Fin 32) : bank k ≠ j := by fin_index [bank]
      exact (held j ne).trans (keep j ne)
    have bankAt (j : Fin 32) : v.regs (saved j) = (a.row i mem).regs j :=
      (stable (saved j) (.inl j.isLt)).trans (row j)
    have old (j : Fin 32) (h : j = 0 ∨ j = 6) :
        v.regs (saved j) = a.oldBase + i * a.oldCount := by
      rcases h with rfl | rfl <;> exact bankAt _
    have oldN : v.regs (saved 7) = a.oldCount := bankAt _
    have raw : v.regs (saved 16) = a.rawBase + i * a.rawCount := bankAt _
    have rawN : v.regs (saved 17) = a.rawCount := bankAt _
    have cp : v.regs (saved 30) = a.copyBase + i := bankAt _
    have pos := Nat.zero_lt_of_lt more
    have ofit := (oldRoom pos).of_le
      (Nat.add_le_add_left (Nat.mul_le_mul_right a.oldCount more) _)
    have rfit := (rawRoom pos).of_le
      (Nat.add_le_add_left (Nat.mul_le_mul_right a.rawCount more) _)
    have cfit := (copyRoom pos).of_le (Nat.add_le_add_left more _)
    have oldNext : a.oldBase + i * a.oldCount + a.oldCount = a.oldBase + (i + 1) * a.oldCount := by
      simp only [Nat.succ_mul, Nat.add_assoc]
    have rawNext : a.rawBase + i * a.rawCount + a.rawCount = a.rawBase + (i + 1) * a.rawCount := by
      simp only [Nat.succ_mul, Nat.add_assoc]
    have bitStep : v.regs verdict * v.regs (bank NativeTableAdmission.result) =
        (decide (∀ j < i + 1, legal j)).toNat := by
      change v.regs (bank NativeTableAdmission.result) = (decide (legal i)).toNat at bit
      rw [(stable verdict).trans flag, bit]
      change (decide (∀ j < i, legal j)).toNat * (decide (legal i)).toNat = _
      simp only [Nat.forall_lt_succ_right, Bool.decide_and]
      cases decide (∀ j < i, legal j) <;> cases decide (legal i) <;> rfl
    have countFit : Fits w count := (copyRoom pos).of_le (Nat.le_add_left ..)
    have unit : Fits w 1 := countFit.of_le (by omega)
    have bfit : Fits w (decide (∀ j < i + 1, legal j)).toNat :=
      unit.of_le (Bool.toNat_le _)
    have cpNext : a.copyBase + i + 1 = a.copyBase + (i + 1) := Nat.add_assoc ..
    have iFit := countFit.of_le more
    have oneAt := (stable one).trans ho
    have pos := (stable idx).trans start
    obtain ⟨z, step, zm, zv, left, left', right, copyAt, doneAt⟩ : ∃ z,
        ExecWithin w advance v z 6 ∧ z.mem = mem ∧
        z.regs verdict = (decide (∀ j < i + 1, legal j)).toNat ∧
        z.regs (saved 0) = a.oldBase + (i + 1) * a.oldCount ∧
        z.regs (saved 6) = a.oldBase + (i + 1) * a.oldCount ∧
        z.regs (saved 16) = a.rawBase + (i + 1) * a.rawCount ∧
        z.regs (saved 30) = a.copyBase + (i + 1) ∧ z.regs idx = i + 1 := by
      apply WP.exists_execWithin
      wram_exec [advance, bitStep, bfit, old 0 (.inl rfl), old 6 (.inr rfl), oldN, raw, rawN,
        cp, cpNext, oldNext, rawNext, ofit, rfit, cfit, pos, oneAt, iFit]
      exact ⟨vm, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have rows (j : Fin 32) : z.regs (saved j) = (a.row (i + 1) mem).regs j := by
      by_cases h₀ : j = 0
      · subst j; exact left
      by_cases h₆ : j = 6
      · subst j; exact left'
      by_cases h₁ : j = 16
      · subst j; exact right
      by_cases h₃ : j = 30
      · subst j; exact copyAt
      have keepReg := step.regs_eq (Code.preserves_of_preservesAllPred
        (P := fun l => l.val < 32 ∧ l.val ≠ 0 ∧ l.val ≠ 6 ∧ l.val ≠ 16 ∧ l.val ≠ 30)
        (by decide) (saved j) ⟨j.isLt, fun e => h₀ (Fin.ext e), fun e => h₆ (Fin.ext e),
          fun e => h₁ (Fin.ext e), fun e => h₃ (Fin.ext e)⟩)
      exact (keepReg.trans (bankAt j)).trans (moved a i mem j ⟨h₀, h₆, h₁, h₃⟩)
    refine ⟨z, (copy.seq (body.seq step)).mono (by omega), ⟨?_, ?_, zm, rows, zv⟩, doneAt⟩
    · exact (step.regs_eq (by decide)).trans ((stable stop).trans hs)
    · exact (step.regs_eq (by decide)).trans oneAt
  have init : P 0 (initial a count mem) := by
    refine ⟨rfl, rfl, rfl, fun j => Fin.append_left .., ?_⟩
    rw [show (initial a count mem).regs verdict = 1 by rfl]
    simp
  obtain ⟨y, run, final, _⟩ := loop stepExec (x := initial a count mem) (Nat.zero_le _) init
  obtain ⟨_, _, memEq, _, result⟩ := final
  refine ⟨y, run.mono ?_, memEq, result⟩
  change (count - 0) * (ticks + 39 + 2) + 2 ≤ _
  rw [Nat.sub_zero, Nat.mul_comm count]

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeAdmissionLoop
