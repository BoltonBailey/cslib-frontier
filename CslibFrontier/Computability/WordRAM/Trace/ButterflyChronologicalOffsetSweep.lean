/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.RegisterBanks
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.RegisterCopy
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native chronological offset sweep

The same scratch bank is reset from a fixed template before each physical
offset. A native loop supplies the offset and computes the conjunction of
the resulting checks, with a frame for the original memory.

## Main results

* `exec` combines a bounded read-only step at each offset into a single
  conjunction, including the empty interval.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.OffsetSweep

private abbrev control {r : ℕ} : Fin 4 → Fin (4 + r + r) := Fin.castAdd r ∘ Fin.castAdd r
private abbrev saved {r : ℕ} : Fin r → Fin (4 + r + r) := Fin.castAdd r ∘ Fin.natAdd 4
private abbrev work {r : ℕ} : Fin r → Fin (4 + r + r) := Fin.natAdd (4 + r)
private abbrev index {r : ℕ} : Fin (4 + r + r) := control 0
private abbrev limit {r : ℕ} : Fin (4 + r + r) := control 1
private abbrev one {r : ℕ} : Fin (4 + r + r) := control 2

/-- Conjunction over the offsets checked by the loop so far. -/
abbrev verdict (r : ℕ) : Fin (4 + r + r) := Fin.castAdd r (Fin.castAdd r (3 : Fin 4))

private def reset (r : ℕ) : Code .exact (4 + r + r) := copyBank saved work (verdict r)

private def move {r : ℕ} (offset : Fin r) : Code .exact (4 + r + r) :=
  .op (.copy (work offset) index)

private def tally {r : ℕ} (result : Fin r) : Code .exact (4 + r + r) :=
  .op (.exactBin .mul (verdict r) (verdict r) (work result))

private def bump (r : ℕ) : Code .exact (4 + r + r) :=
  .op (.exactBin .add index index one)

private def body {r : ℕ} (step : Code .exact r) (offset result : Fin r) :
    Code .exact (4 + r + r) :=
  .seq (reset r) <| .seq (move offset) <| .seq (step.rename work) <|
    .seq (tally result) (bump r)

/-- One fixed counting loop, with fresh scratch at every physical offset. -/
def code {r : ℕ} (step : Code .exact r) (offset result : Fin r) :
    Code .exact (4 + r + r) :=
  .loop (.lt index limit) (body step offset result)

/-- The clean template is stored once. Each iteration can begin with arbitrary scratch. -/
@[expose] def initial {r : ℕ} (count : ℕ) (template scratch : Data r) : Data (4 + r + r) :=
  ((⟨![0, count, 1, 1], template.mem⟩ : Data 4).banks template.regs).banks scratch.regs

private theorem saved_sep {r : ℕ} (i j : Fin r) : saved i ≠ work j :=
  Fin.castAdd_ne_natAdd (Fin.natAdd 4 i) j

private theorem control_sep {r : ℕ} (i : Fin 4) (j : Fin r) : control i ≠ work j :=
  Fin.castAdd_ne_natAdd (Fin.castAdd r i) j

private structure Prefix {r : ℕ} (accept : ℕ → Prop) (N : ℕ) (template : Data r)
    (i : ℕ) (x : Data (4 + r + r)) : Prop where
  mem : x.mem = template.mem
  savedEq : ∀ j, x.regs (saved j) = template.regs j
  stop : x.regs limit = N
  unit : x.regs one = 1
  bit : x.regs (verdict r) ≤ 1
  correct : x.regs (verdict r) = 1 ↔ ∀ j < i, accept j

private theorem prefix_body {m r N T : ℕ} (step : Code .exact r)
    (offset result : Fin r) (accept : ℕ → Prop) (template : Data r)
    (hN : Fits m N)
    (hStep : ∀ i < N, ∃ b, ExecWithin m step (template.set offset i) b T ∧
      b.mem = template.mem ∧ b.regs result ≤ 1 ∧ (b.regs result = 1 ↔ accept i))
    (x : Data (4 + r + r)) (ready : Prefix accept N template (x.regs index) x)
    (hi : x.regs index < N) :
    ∃ y, ExecWithin m (body step offset result) x y (T + r + 4) ∧
      Prefix accept N template (x.regs index + 1) y ∧ y.regs index = x.regs index + 1 := by
  let i := x.regs index
  have inj : (work : Fin r → Fin (4 + r + r)).Injective := Fin.natAdd_injective _ _
  obtain ⟨a, ha, ham, haWork, haFrame⟩ :=
    copyBank_exec (B := .exact) saved work (verdict r) inj saved_sep m x
  have haControl (j : Fin 4) : a.regs (control j) = x.regs (control j) :=
    haFrame _ fun k => (control_sep j k).symm
  let b := a.set (work offset) (a.regs index)
  have haView : a.comap work = template :=
    Data.ext (funext fun j => (haWork j).trans (ready.savedEq j)) (ham.trans ready.mem)
  have hbView : b.comap work = template.set offset i := by
    dsimp only [b]
    rw [Data.comap_set inj, haView, haControl 0]
  obtain ⟨d, hd, hdm, hBit, hAccept⟩ := hStep i hi
  let c := d.extend work b
  have runD : ExecWithin m (step.rename work) b c T := (hbView.symm ▸ hd).rename inj
  have cFrame (j : Fin (4 + r + r)) (hj : ∀ k, work k ≠ j) : c.regs j = x.regs j := by
    rw [Data.extend_regs_of_forall_ne d b _ hj]
    simp only [b, Data.set_regs, Function.update_of_ne (hj offset).symm, haFrame _ hj]
  have cControl (j : Fin 4) : c.regs (control j) = x.regs (control j) :=
    cFrame _ fun k => (control_sep j k).symm
  have h03 : (index : Fin (4 + r + r)) ≠ verdict r := Fin.ne_of_val_ne (by decide : 0 ≠ 3)
  have h23 : (one : Fin (4 + r + r)) ≠ verdict r := Fin.ne_of_val_ne (by decide : 2 ≠ 3)
  let product := x.regs (verdict r) * d.regs result
  have hProduct : product ≤ 1 := Nat.mul_le_mul ready.bit hBit
  let e := c.set (verdict r) product
  let y := e.set index (i + 1)
  have eRun : ExecWithin m (tally result) c e 1 := by
    have hV : c.regs (verdict r) = x.regs (verdict r) := cControl 3
    have hR : c.regs (work result) = d.regs result := Data.extend_regs_of_eq inj d b _ _ rfl
    wram_exec [tally, hV, hR, hN.of_le (hProduct.trans (by omega))]
  have yRun : ExecWithin m (bump r) e y 1 := by
    have hIdx : e.regs index = i := by
      simp only [e, Data.set_regs, Function.update_of_ne h03, i, cControl 0]
    have hUnit : e.regs one = 1 := by
      simp only [e, Data.set_regs, Function.update_of_ne h23, cControl 2, ready.unit]
    wram_exec [bump, hIdx, hUnit, hN.of_le (Nat.succ_le_of_lt hi)]
  have hY (j : Fin (4 + r + r)) (hv : j ≠ verdict r) (hc : j ≠ index)
      (hj : ∀ k, work k ≠ j) : y.regs j = x.regs j := by
    simp only [y, e, Data.set_regs, Function.update_of_ne hc, Function.update_of_ne hv, cFrame j hj]
  have hyVerdict : y.regs (verdict r) = product := by
    simp only [y, e, Data.set_regs, Function.update_of_ne h03.symm, Function.update_self]
  refine ⟨y, (ha.seq (ExecWithin.copy.seq (runD.seq (eRun.seq yRun)))).mono (by omega),
    ⟨hdm, fun j => by
      have diff (k : Fin 4) : saved j ≠ control k :=
        (Fin.castAdd_injective (4 + r) r).ne (Fin.castAdd_ne_natAdd k j).symm
      rw [hY _ (diff 3) (diff 0) fun k => (saved_sep j k).symm, ready.savedEq],
      (hY _ (Fin.ne_of_val_ne (by decide : 1 ≠ 3)) (Fin.ne_of_val_ne (by decide : 1 ≠ 0))
        fun k => (control_sep 1 k).symm).trans ready.stop,
      (hY _ h23 (Fin.ne_of_val_ne (by decide : 2 ≠ 0))
        fun k => (control_sep 2 k).symm).trans ready.unit,
      hyVerdict ▸ hProduct, ?_⟩, Data.set_regs_self _ _ _⟩
  rw [hyVerdict, show product = 1 ↔ x.regs (verdict r) = 1 ∧ d.regs result = 1 from mul_eq_one,
    ready.correct, hAccept, Nat.forall_lt_succ_right]

/-- The counting loop returns a single exact conjunction over the physical offsets. -/
theorem exec {m r N T : ℕ} (step : Code .exact r) (offset result : Fin r)
    (accept : ℕ → Prop) (template scratch : Data r) (hN : Fits m N)
    (hStep : ∀ i < N, ∃ b, ExecWithin m step (template.set offset i) b T ∧
      b.mem = template.mem ∧ b.regs result ≤ 1 ∧ (b.regs result = 1 ↔ accept i)) :
    ∃ y, ExecWithin m (code step offset result) (initial N template scratch) y
        (N * (T + r + 6) + 2) ∧ y.mem = template.mem ∧ y.regs (verdict r) ≤ 1 ∧
      (y.regs (verdict r) = 1 ↔ ∀ i < N, accept i) := by
  let x := initial N template scratch
  have hControl (j : Fin 4) : x.regs (control j) = ![0, N, 1, 1] j := by
    simp only [x, initial, Data.banks, Function.comp_apply, Fin.addCases_left]
  have hIndex : x.regs index = 0 := hControl 0
  have hStart : Prefix accept N template (x.regs index) x :=
    ⟨rfl, fun j => by
      simp only [x, initial, Data.banks, Function.comp_apply, Fin.addCases_left,
        Fin.addCases_right],
      hControl 1, hControl 2, (hControl 3).le,
      ⟨fun _ j hj => (Nat.not_lt_zero j (hIndex ▸ hj)).elim, fun _ => hControl 3⟩⟩
  obtain ⟨y, hy, hP, _⟩ := ExecWithin.loop_count (T := T + r + 4)
    (Prefix accept N template) (fun _ h => h.stop) (prefix_body step offset result accept
      template hN hStep) (by rw [hIndex]; omega) hStart
  exact ⟨y, by simpa only [code, x, hIndex, Nat.sub_zero, Nat.add_assoc] using hy,
    hP.mem, hP.bit, hP.correct⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Chronological.OffsetSweep
