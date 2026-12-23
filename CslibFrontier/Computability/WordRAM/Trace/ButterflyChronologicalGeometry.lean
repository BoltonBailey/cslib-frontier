/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalPrepare
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.CopyBankArgs
import CslibFrontier.Computability.WordRAM.BankUpdates
import Mathlib.Tactic.FinCases

/-!
# Select an active offset and initialize its chronological readers

## Main definitions

* `select` chooses the predecessor and sets the nine addresses for the row readers.

## Main results

* `select_exec` gives the active flag and the exact input bank for the physical datapath.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Geometry

private abbrev cursor : Fin 13 → Fin 18 := Fin.castAdd 5
private abbrev prev : Fin 18 := cursor Chronological.previous
private abbrev cur : Fin 18 := cursor Chronological.current
private abbrev width : Fin 18 := 13
private abbrev span : Fin 18 := 14
private abbrev first : Fin 18 := 15
private abbrev second : Fin 18 := 16
private abbrev slot : Fin 18 := 17

private def addresses : Code .exact 18 :=
  ram_exact[first ← prev + width; second ← first + width; slot ← cur + span]

private def source : Fin 9 → Fin 18 :=
  ![first, second, second, prev, second, prev, second, prev, slot]

-- The status and PC scans, three PC/register pairs, then the current choice slot.
private def destination : Fin 9 → Fin 175 := ![0, 8, 16, 31, 49, 64, 82, 97, 115]

private def install : Code .exact 193 :=
  .seq (addresses.rename (Fin.castAdd 175))
    (copyBank (Fin.castAdd 175 ∘ source) (Fin.natAdd 18 ∘ destination)
      (Fin.natAdd 18 (0 : Fin 175)))

private theorem frame (tape : Fetch.ProgramTape.Layout) (r k w p s : ℕ) (mem : ℕ → ℕ)
    (i : Fin 175) (away : ∀ j, destination j ≠ i) :
    (Prepare.initial tape r k w p s mem).regs i =
      (Prepare.initial tape r k w 0 0 mem).regs i := by
  unfold Prepare.initial
  revert away
  refine Fin.addCases (m := 124) (n := 51) (fun i => ?_) (fun i _ => ?_) i
  · refine Fin.addCases (m := 16) (n := 108) (fun i => ?_)
      (Fin.addCases (m := 33) (n := 75) (fun i => ?_)
        (Fin.addCases (m := 33) (n := 42) (fun i => ?_)
          (Fin.addCases (m := 33) (n := 9) (fun i => ?_) (fun i => ?_)))) i
    all_goals
      intro away
      simp only [Data.banks, Fin.addCases_left, Fin.addCases_right]
      fin_cases i <;> first
        | rfl
        | exact (away 0 rfl).elim | exact (away 1 rfl).elim
        | exact (away 2 rfl).elim | exact (away 3 rfl).elim | exact (away 4 rfl).elim
        | exact (away 5 rfl).elim | exact (away 6 rfl).elim | exact (away 7 rfl).elim
        | exact (away 8 rfl).elim
  · simp only [Data.banks, Fin.addCases_right]

private theorem install_exec {m r k w p c : ℕ} (tape : Fetch.ProgramTape.Layout) (x : Data 18)
    (hp : x.regs prev = p) (hc : x.regs cur = c)
    (hk : x.regs width = k) (hs : x.regs span = (r + 2) * k + (w + 1))
    (hPrev : Fits m (p + k + k)) (hSlot : Fits m (c + (r + 2) * k + (w + 1))) :
    ∃ y : Data 18, ExecWithin m install (x.banks (Prepare.initial tape r k w 0 0 x.mem).regs)
        (y.banks (Prepare.initial tape r k w p (c + (r + 2) * k) x.mem).regs) 13 ∧
      y.mem = x.mem ∧ y.regs (cursor Chronological.active) = x.regs (cursor Chronological.active) ∧
      y.regs prev = p ∧ y.regs cur = c ∧ y.regs (cursor 8) = x.regs (cursor 8) := by
  let y := ((x.set first (p + k)).set second (p + k + k)).set slot (c + (r + 2) * k + (w + 1))
  have run : ExecWithin m addresses x y 3 := by
    have endFit : Fits m (c + ((r + 2) * k + (w + 1))) := by rwa [← Nat.add_assoc]
    wram_exec [addresses, hp, hc, hk, hs, hPrev, endFit, y]
    simp only [y, Nat.add_assoc]
  refine ⟨y, (run.banks_left _).seq (copyBank_exec_banks (src := source) (dst := destination)
    0 y _ _ ?_ (frame tape r k w _ _ x.mem)), rfl, run.regs_eq (by decide),
    (run.regs_eq (by decide)).trans hp, (run.regs_eq (by decide)).trans hc, run.regs_eq (by decide)⟩
  intro i
  fin_cases i <;> wram_simp [source, y] <;> first | exact hp.symm | rfl

/-- A true flag means the initialized reader bank can be run. -/
abbrev active : Fin 193 := Fin.castAdd 175 (Fin.castAdd 5 Chronological.active)

/-- The selected predecessor address for later column checks. -/
abbrev previousAddress : Fin 193 := Fin.castAdd 175 (Fin.castAdd 5 Chronological.previous)

/-- The current row address for later event checks. -/
abbrev currentAddress : Fin 193 := Fin.castAdd 175 (Fin.castAdd 5 Chronological.current)

/-- The zero register retained for branching on the active flag. -/
abbrev zero : Fin 193 := 8

/-- Skip inactive rows and install the reader pointers on active rows. -/
def select : Code .exact 193 :=
  .seq ((Chronological.code.rename cursor).rename (Fin.castAdd 175))
    (.branch (.lt zero active) install (.op (.copy active active)))

/-- Selector arguments followed by three endpoint registers. -/
@[expose] def args (r k w : ℕ) : Fin 5 → ℕ := ![k, (r + 2) * k + (w + 1), 0, 0, 0]

/-- Seed the selector next to a reader bank with placeholder addresses. -/
@[expose] def initial (tape : Fetch.ProgramTape.Layout) (L : Layout) (o r k w : ℕ)
    (mem : ℕ → ℕ) : Data 193 :=
  ((Chronological.initial L o mem).banks (args r k w)).banks
    (Prepare.initial tape r k w 0 0 mem).regs

/-- Reset the physical offset without changing either reader bank. -/
theorem initial_set_offset (tape : Fetch.ProgramTape.Layout) (L : Layout) (o r k w : ℕ)
    (mem : ℕ → ℕ) :
    (initial tape L 0 r k w mem).set 0 o = initial tape L o r k w mem := by
  have low : (Chronological.initial L 0 mem).set 0 o = Chronological.initial L o mem :=
    Data.ext (funext fun i => by fin_cases i <;> rfl) rfl
  change (initial tape L 0 r k w mem).set (Fin.castAdd 175 (Fin.castAdd 5 0)) o = _
  simp only [initial, Data.banks_set_left, low]

/-- Only active offsets need readable rows. The zero register is retained for the next
branch. On active offsets the high bank is exactly the
input expected by the physical datapath, and the low bank retains both addresses. -/
theorem select_exec {m o r k w : ℕ} (tape : Fetch.ProgramTape.Layout) (L : Layout)
    (mem : ℕ → ℕ) (hAbs : Fits m (L.origin + o))
    (room : L.first ≤ L.origin + o → L.origin + o < L.stop →
      Fits m (L.previous o + k + k) ∧ Fits m (L.current o + (r + 2) * k + (w + 1))) :
    ∃ y, ExecWithin m select (initial tape L o r k w mem) y 28 ∧
      y.mem = mem ∧ y.regs zero = 0 ∧ y.regs active ≤ 1 ∧
      (y.regs active = 1 ↔ L.first ≤ L.origin + o ∧ L.origin + o < L.stop) ∧
      (y.regs active = 1 → y.comap (Fin.natAdd 18) =
        Prepare.initial tape r k w (L.previous o) (L.current o + (r + 2) * k) mem ∧
        y.regs previousAddress = L.previous o ∧ y.regs currentAddress = L.current o) := by
  obtain ⟨a, ha, hm, hb, hv, hvv⟩ := Chronological.exec_from (Chronological.initial L o mem)
    (fun _ _ => rfl) hAbs (fun lo hi =>
      ⟨(room lo hi).2.of_le (by omega), (room lo hi).2.of_le (by omega)⟩)
  let x := a.banks (args r k w)
  let mid := x.banks (Prepare.initial tape r k w 0 0 mem).regs
  have run := (ha.banks_left (args r k w)).banks_left (Prepare.initial tape r k w 0 0 mem).regs
  have hz : mid.regs zero = 0 :=
    (ha.regs_eq (Chronological.preserves_inputs 8 (by decide))).trans rfl
  have act : mid.regs active = a.regs Chronological.active := rfl
  by_cases h : a.regs Chronological.active = 1
  · obtain ⟨hc, hp⟩ := hvv h
    obtain ⟨lp, lc⟩ := hv.mp h
    obtain ⟨y, hy, hym, hya, hyp, hyc, hyz⟩ := install_exec (r := r) (k := k) (w := w)
      tape x hp hc rfl rfl (room lp lc).1 (room lp lc).2
    have xm : x.mem = mem := hm
    rw [xm] at hy
    have test : (Cond.lt zero active).Holds mid := by simp [Cond.Holds, hz, act, h]
    refine ⟨_, run.seq (ExecWithin.branch_pos test hy), hym.trans hm, hyz.trans hz, hya.le.trans hb,
      (iff_of_eq (congrArg (· = 1) hya)).trans hv, fun _ =>
        ⟨Data.ext (funext fun i => ?_) (hym.trans hm), hyp, hyc⟩⟩
    simp only [Data.comap_regs, Data.banks, Fin.addCases_right]
  · have hh : mid.regs active = 0 := by omega
    refine ⟨mid, (run.seq (ExecWithin.branch_neg ?_ ExecWithin.copy_self)).mono (by decide),
      hm, hz, hb, hv, fun he => (h he).elim⟩
    exact show ¬mid.regs zero < mid.regs active by omega

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.Geometry
