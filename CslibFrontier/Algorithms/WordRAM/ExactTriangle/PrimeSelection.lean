/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.Width
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PrimeSelection.Exec
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.SourceBounds
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CountPrime.TimeBound
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.Admission
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.Nat.ClogPow
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complete native minimum-count prime selection

One fixed 160-register standard program reads raw `(n,D)` and three canonical signed
matrices, enumerates the square prime window with charged trial division, and calls the
actual cyclic-Strassen counter. It returns an attained minimum modular count, hence the
existing `ExactTriangle.IsSelectedPrime` and its finite false-positive bound apply.

## Main definitions

* `header`: fifteen-instruction header reading `(n, D)` and delivering matrix/workspace pointers.
* `entryProgram`: fixed initialized 160-register prime-selection program embedding
  `CountPrime.program`.
* `admissionWidth`: original-input physical width threshold for `entryProgram`.

## Main results

* `program_fixed`: `entryProgram` uses at most 32824 flat slots and does not inspect word width.
* `exec_input`: initialized concrete execution at every admitted physical width.
* `runs_input`: actual original-input prefix and charged halt in the same final state.
* `timeBound_le_subcubic`: all native charges bounded by
  `3704*(sqrt(D)+1)^3*(n+1)^2.81 + 42*(D+1)`. The window dependence is explicit.
* `admissionWidth_le_log`: for `D ≤ n`, `κ ≥ 1` and weights bounded by `(n+2)^κ`,
  physical width `(κ+30)*clog₂(n+2)` suffices at every wider width.
* `bounded_reachable_polynomial`: all such wider prefixes have words and support bounded
  by `(n+2)^(2κ+60)`, independently of physical width.

`D ≥ 16` ensures a nonempty window; general execution permits `D > n` and empty matrices.
No prime list, counter run, time, answer or layout certificate is an input. Global ET
parameter/small-input handling is `ParameterSelecting.program`, which calls this selector; its
host interface is `ParameterSelecting.callee` and the full 3SUM endpoint is
`ThreeSum.Decision.exists_one9992_runs`.

## References

Selectively adapts the minimum-update policy of Anthropic's
Programs/Sec3/Theorem17/Hashing/ChoosePrime.lean at revision
16a5ce41304fcdaea4e0be7c132e1c361dc26da5. Square enumeration and trial division replace its
prime-list producer. All native execution, word bounds, frames and instruction constants are
proved against the existing WordRAM semantics, without importing Light execution or costs.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.PrimeSelection

open Cslib.WordRAM
open Cslib.ForMathlib.Nat (two_pow_mul_clog_le_pow)

/-- Reuse the actual native matrix header and move its six arguments into selector metadata. -/
@[expose] def header : Code .standard 160 :=
  .seq (CountPrime.input.rename counterRegisters)
    (ram[ Reg.side ← Reg.countSide; Reg.window ← Reg.countPrime;
      Reg.inputAB ← Reg.countAB; Reg.inputBC ← Reg.countBC;
      Reg.inputAC ← Reg.countAC; Reg.scratch ← Reg.countScratch ])

/-- One fixed initialized native program, including the actual modular counter. -/
@[expose] def entryProgram : Code .standard 160 := .seq header (program CountPrime.program)

/-- The initialized selector adds 56 slots to the complete initialized counter's flat code. -/
theorem program_fixed : (entryProgram.program Reg.best).length ≤ 32824 ∧
    ¬(entryProgram.program Reg.best).ReadsWidth := by
  have hs : entryProgram.size = CountPrime.entryProgram.size + 56 := by
    simp only [entryProgram, header, Program.Code.size, Code.size_rename, program_size,
      CountPrime.entryProgram, CountPrime.input]
    simp only [Code.size]
    omega
  constructor
  · have hbound := CountPrime.program_fixed.1
    simp only [Code.program, List.length_append, Code.length_assemble,
      List.length_cons, List.length_nil] at hbound ⊢
    rw [hs]
    omega
  · apply Code.not_readsWidth_program
    have hh : ¬header.ReadsWidth := by decide +kernel
    have hc : ¬CountPrime.program.ReadsWidth := by decide +kernel
    simpa only [entryProgram, Code.ReadsWidth, not_or] using
      And.intro hh (not_readsWidth hc)

/-- Read both original scalar words, compute all source/workspace pointers and deliver the
real selector metadata in fifteen charged instructions, preserving every memory cell. -/
theorem exec_header {W n D : ℕ} (x : Data 160) (hn : x.mem 1 = n) (hD : x.mem 2 = D)
    (hw : Fits W (3 + 3 * (n * n) + 8)) :
    ∃ y, ExecWithin W header x y 15 ∧ y.mem = x.mem ∧
      y.regs Reg.side = n ∧ y.regs Reg.window = D ∧
      y.regs Reg.inputAB = 3 ∧ y.regs Reg.inputBC = 3 + n * n ∧
      y.regs Reg.inputAC = 3 + 2 * (n * n) ∧ y.regs Reg.scratch = 3 + 3 * (n * n) := by
  have hinj : Function.Injective counterRegisters :=
    fun _ _ h => Fin.ext (congrArg (fun i : Fin 160 => i.val) h)
  refine WP.exists_execWithin ?_
  unfold header
  wram_call (CountPrime.exec_header (x.comap counterRegisters) hn hD hw)
    renamed hinj with q ⟨⟨hm, hs, hd, ha, hb, hc, hf⟩, -⟩
  have qs : q.regs Reg.countSide = n := hs
  have qd : q.regs Reg.countPrime = D := hd
  have qa : q.regs Reg.countAB = 3 := ha
  have qb : q.regs Reg.countBC = 3 + n * n := hb
  have qc : q.regs Reg.countAC = 3 + 2 * (n * n) := hc
  have qf : q.regs Reg.countScratch = 3 + 3 * (n * n) := hf
  wram_exec [qs, qd, qa, qb, qc, qf]
  exact ⟨hm, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

section InputExec

open Cslib.WordRAM.Signed

/-- Complete original-input execution at explicit numerical admission. The final state
contains an attained minimum modular count and preserves all original input cells. The
fifteen-instruction header is charged; the final halt is excluded. -/
theorem exec_input_at {w W n D A : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D)
    (hv : ∀ z ∈ values, z.natAbs ≤ A)
    (hmag : GenericRAM.Signed.Fits w
      (CountPrime.magnitudeBudget (Nat.sqrt D) (Nat.clog 2 n) A : ℤ))
    (hw : Fits (w + 2) (CountPrime.addressBudget n (Nat.sqrt D) (Nat.clog 2 n)
      (3 + 3 * (n * n)) 3 (3 + n * n) (3 + 2 * (n * n))))
    (hwidth : w + 2 ≤ W)
    (hctrl : Fits W (4 * (D + 2) * (D + 2) + 4)) :
    InputFits W (CountPrime.inputWords n D values) ∧
    ∃ y, ExecWithin W entryProgram (.init (CountPrime.inputWords n D values)) y
        (timeBound n D + 15) ∧
      y.regs Reg.found = 1 ∧
      Cslib.Algorithms.ExactTriangle.IsSelectedPrime
        (fun α β : Fin n => values.getD (α.val * n + β.val) 0)
        (fun α β : Fin n => values.getD (n * n + α.val * n + β.val) 0)
        (fun α β : Fin n => values.getD (2 * (n * n) + α.val * n + β.val) 0)
        D (y.regs Reg.best) ∧
      y.regs Reg.bestCount = Cslib.Algorithms.ExactTriangle.countZeroMod
        (fun α β : Fin n => values.getD (α.val * n + β.val) 0)
        (fun α β : Fin n => values.getD (n * n + α.val * n + β.val) 0)
        (fun α β : Fin n => values.getD (2 * (n * n) + α.val * n + β.val) 0)
        (y.regs Reg.best) ∧ y.Bounded W ∧
      ∀ d, d < 3 + 3 * (n * n) ∨
          CountPrime.memoryEnd n (Nat.sqrt D) (Nat.clog 2 n) (3 + 3 * (n * n)) ≤ d →
        y.mem d = (Data.init (CountPrime.inputWords n D values) : Data 160).mem d := by
  let k := Nat.clog 2 n
  have h4 : 0 < 4 ^ Nat.clog 2 n := by positivity
  have h2 : 0 < 2 ^ Nat.clog 2 n := by positivity
  have hA : A ≤ CountPrime.magnitudeBudget (Nat.sqrt D) k A := by
    unfold CountPrime.magnitudeBudget; omega
  have original (q : ℕ) (hq : q < 3 * (n * n)) : (values.getD q 0).natAbs ≤ A :=
    hv (values.getD q 0) (List.getD_mem 0 (by omega))
  have hwW := hw.mono hwidth
  have hi : InputFits W (CountPrime.inputWords n D values) := by
    refine ⟨?_, ?_⟩
    · simpa only [CountPrime.inputWords, List.length_append, List.length_cons, List.length_nil,
        List.length_map, hlen, Nat.reduceAdd] using
        hwW.of_le (by unfold CountPrime.addressBudget; omega : 2 + 3 * (n * n) ≤ _)
    · intro v hm
      rcases List.mem_append.mp hm with hm | hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl
        exacts [hwW.of_le (by unfold CountPrime.addressBudget; omega), hctrl.of_le (by nlinarith)]
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
        exact (encode_fits (hmag.of_natAbs_le ((hv z hz).trans hA))).mono (by omega)
  obtain ⟨x, hx, memory, hn, hd, ha, hb, hc, hs⟩ := exec_header (n := n) (D := D)
    (.init (CountPrime.inputWords n D values)) (by rfl) (by rfl)
    (hwW.of_le (by unfold CountPrime.addressBudget; omega))
  obtain ⟨y, he, hf, hp, hvCount, frame, _⟩ := exec x
    (fun i => values.getD i 0) (fun i => values.getD (n * n + i) 0)
    (fun i => values.getD (2 * (n * n) + i) 0)
    hD hn hd ha hb hc hs (by omega) (by omega) (by omega)
    (fun i hi => original i (by omega)) (fun i hi => original (n * n + i) (by omega))
    (fun i hi => original (2 * (n * n) + i) (by omega))
    (fun i _ => (congrFun memory _).trans (CountPrime.input_word n D values i))
    (fun i _ => (congrFun memory _).trans (CountPrime.input_word_add n D values (n * n) i))
    (fun i _ => (congrFun memory _).trans (CountPrime.input_word_add n D values (2 * (n * n)) i))
    hmag hw hwidth hctrl
  have full : ExecWithin W entryProgram (.init (CountPrime.inputWords n D values)) y
      (timeBound n D + 15) := (hx.seq he).mono (by omega)
  exact ⟨hi, y, full, hf, by simpa only [Nat.add_assoc] using hp,
    by simpa only [Nat.add_assoc] using hvCount, full.bounded (.init hi),
    fun d hd => (frame d hd).trans (congrFun memory d)⟩

end InputExec

/-- Counter admission plus sufficient width for all selector square tests. -/
@[expose] def admissionWidth (n D A : ℕ) : ℕ :=
  CountPrime.admissionWidth n (Nat.sqrt D) A + Nat.clog 2 (4 * (D + 2) * (D + 2) + 5)

/-- The threshold is positive, including for empty input matrices. -/
theorem admissionWidth_pos (n D A : ℕ) : 0 < admissionWidth n D A :=
  (CountPrime.admissionWidth_pos n (Nat.sqrt D) A).trans_le (Nat.le_add_right _ _)

/-- Every sufficiently wide physical machine executes the initialized concrete selector and
returns an attained minimum, with the actual original-input and outside-workspace frame. -/
theorem exec_input {W n D A : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D)
    (hv : ∀ z ∈ values, z.natAbs ≤ A) (hW : admissionWidth n D A ≤ W) :
    InputFits W (CountPrime.inputWords n D values) ∧
    ∃ y, ExecWithin W entryProgram (.init (CountPrime.inputWords n D values)) y
        (timeBound n D + 15) ∧
      y.regs Reg.found = 1 ∧
      Cslib.Algorithms.ExactTriangle.IsSelectedPrime
        (fun α β : Fin n => values.getD (α.val * n + β.val) 0)
        (fun α β : Fin n => values.getD (n * n + α.val * n + β.val) 0)
        (fun α β : Fin n => values.getD (2 * (n * n) + α.val * n + β.val) 0)
        D (y.regs Reg.best) ∧
      y.regs Reg.bestCount = Cslib.Algorithms.ExactTriangle.countZeroMod
        (fun α β : Fin n => values.getD (α.val * n + β.val) 0)
        (fun α β : Fin n => values.getD (n * n + α.val * n + β.val) 0)
        (fun α β : Fin n => values.getD (2 * (n * n) + α.val * n + β.val) 0)
        (y.regs Reg.best) ∧ y.Bounded W ∧
      ∀ d, d < 3 + 3 * (n * n) ∨
          CountPrime.memoryEnd n (Nat.sqrt D) (Nat.clog 2 n) (3 + 3 * (n * n)) ≤ d →
        y.mem d = (Data.init (CountPrime.inputWords n D values) : Data 160).mem d := by
  obtain ⟨hmag, haddr⟩ := CountPrime.admission_fits n (Nat.sqrt D) A
  exact exec_input_at values hlen hD hv hmag
    (by simpa only [CountPrime.admissionWidth, Nat.add_assoc] using haddr)
    (by simpa only [CountPrime.admissionWidth, Nat.add_assoc] using (Nat.le_add_right _ _).trans hW)
    ((fits_of_lt_clog_le (Nat.lt_succ_self _) le_rfl).mono ((Nat.le_add_left _ _).trans hW))

/-- Actual original-input prefix and charged halt, with a selected minimum-count prime and
the exact associated modular count in the same final state. -/
theorem runs_input {W n D A : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D)
    (hv : ∀ z ∈ values, z.natAbs ≤ A) (hW : admissionWidth n D A ≤ W) :
    InputFits W (CountPrime.inputWords n D values) ∧
    ∃ y t, t + 1 ≤ timeBound n D + 16 ∧
      Runs W (entryProgram.program Reg.best) (State.init (CountPrime.inputWords n D values))
        ⟨entryProgram.size, y⟩ t ∧
      Executes W (entryProgram.program Reg.best) (State.init (CountPrime.inputWords n D values))
        (y.regs Reg.best) (t + 1) ∧
      y.regs Reg.found = 1 ∧
      Cslib.Algorithms.ExactTriangle.IsSelectedPrime
        (fun α β : Fin n => values.getD (α.val * n + β.val) 0)
        (fun α β : Fin n => values.getD (n * n + α.val * n + β.val) 0)
        (fun α β : Fin n => values.getD (2 * (n * n) + α.val * n + β.val) 0)
        D (y.regs Reg.best) ∧
      y.regs Reg.bestCount = Cslib.Algorithms.ExactTriangle.countZeroMod
        (fun α β : Fin n => values.getD (α.val * n + β.val) 0)
        (fun α β : Fin n => values.getD (n * n + α.val * n + β.val) 0)
        (fun α β : Fin n => values.getD (2 * (n * n) + α.val * n + β.val) 0)
        (y.regs Reg.best) ∧ y.Bounded W ∧
      ∀ d, d < 3 + 3 * (n * n) ∨
          CountPrime.memoryEnd n (Nat.sqrt D) (Nat.clog 2 n) (3 + 3 * (n * n)) ≤ d →
        y.mem d = (Data.init (CountPrime.inputWords n D values) : Data 160).mem d := by
  obtain ⟨hi, y, ⟨t, ht, he⟩, hf, hp, hc, hb, hm⟩ := exec_input values hlen hD hv hW
  refine ⟨hi, y, t, by omega, ?_, ?_, hf, hp, hc, hb, hm⟩
  · simpa only [State.init, Nat.zero_add] using he.runs (pc := 0)
      (p := entryProgram.program Reg.best) (Program.Contains.self _).append_left
  · simpa only [State.init] using he.executes Reg.best

/-- All words and support of any successful wider prefix are bounded by the original-input
minimum width, not by the chosen physical width. -/
theorem bounded_reachable {W n D A : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D)
    (hv : ∀ z ∈ values, z.natAbs ≤ A) (hW : admissionWidth n D A ≤ W)
    (s : State 160) (steps : ℕ)
    (hr : Runs W (entryProgram.program Reg.best)
      (State.init (CountPrime.inputWords n D values)) s steps) :
    (∀ i, s.data.regs i < 2 ^ admissionWidth n D A) ∧
      (∀ a, s.data.mem a < 2 ^ admissionWidth n D A) ∧
      ∀ a, 2 ^ admissionWidth n D A ≤ a → s.data.mem a = 0 := by
  obtain ⟨hi, _, _, _, _, halt, _⟩ := runs_input values hlen hD hv le_rfl
  exact hr.prefix_bounds_init program_fixed.2 hW hi halt le_rfl

private theorem controller_clog_le {n D : ℕ} (hDn : D ≤ n) :
    Nat.clog 2 (4 * (D + 2) * (D + 2) + 5) ≤ 5 * Nat.clog 2 (n + 2) := by
  have : 1 ≤ Nat.clog 2 (n + 2) := by nat_log
  have : D + 2 ≤ 2 ^ Nat.clog 2 (n + 2) :=
    (by omega : D + 2 ≤ n + 2).trans (Nat.le_pow_clog Nat.one_lt_two _)
  nat_log

/-- Polynomial original weights and `D ≤ n` give a positive logarithmic threshold for the
actual prime scan and every concrete counter call. No candidate prime is an input. -/
theorem admissionWidth_le_log {n D A κ : ℕ} (hDn : D ≤ n) (hκ : 1 ≤ κ)
    (hA : A ≤ (n + 2) ^ κ) :
    admissionWidth n D A ≤ (κ + 30) * Nat.clog 2 (n + 2) := by
  have hcap : Nat.sqrt D ≤ (n + 2) ^ κ :=
    ((Nat.sqrt_le_self D).trans hDn).trans
      ((by omega : n ≤ n + 2).trans (Nat.le_self_pow (by omega) (n + 2)))
  have hc := CountPrime.admissionWidth_le_log hcap hA
  have hs := controller_clog_le hDn
  unfold admissionWidth
  nlinarith only [hc, hs]

private theorem threshold_pow_le {n D A κ : ℕ} (hDn : D ≤ n) (hκ : 1 ≤ κ)
    (hA : A ≤ (n + 2) ^ κ) :
    2 ^ admissionWidth n D A ≤ (n + 2) ^ (2 * κ + 60) :=
  (Nat.pow_le_pow_right (by decide) (admissionWidth_le_log hDn hκ hA)).trans
    (two_pow_mul_clog_le_pow (by omega) (by omega))

/-- Every actual prefix at every admitted source-regime physical width has polynomial
words and support independently of that physical width. -/
theorem bounded_reachable_polynomial {W n D A κ : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D) (hDn : D ≤ n) (hκ : 1 ≤ κ)
    (hv : ∀ z ∈ values, z.natAbs ≤ A) (hA : A ≤ (n + 2) ^ κ)
    (hW : (κ + 30) * Nat.clog 2 (n + 2) ≤ W)
    (s : State 160) (steps : ℕ)
    (hr : Runs W (entryProgram.program Reg.best)
      (State.init (CountPrime.inputWords n D values)) s steps) :
    (∀ i, s.data.regs i < (n + 2) ^ (2 * κ + 60)) ∧
      (∀ a, s.data.mem a < (n + 2) ^ (2 * κ + 60)) ∧
      ∀ a, (n + 2) ^ (2 * κ + 60) ≤ a → s.data.mem a = 0 := by
  obtain ⟨regs, memory, support⟩ := bounded_reachable values hlen hD hv
    ((admissionWidth_le_log hDn hκ hA).trans hW) s steps hr
  have hb := threshold_pow_le hDn hκ hA
  exact ⟨fun i => (regs i).trans_le hb, fun a => (memory a).trans_le hb,
    fun a ha => support a (hb.trans ha)⟩

/-- Separate the real counter calls from the charged enumeration, original header and halt. -/
theorem timeBound_le_calls (n D : ℕ) :
    timeBound n D + 16 ≤ (Nat.sqrt D + 1) * (CountPrime.cost n (Nat.sqrt D) + 10) +
      42 * (D + 1) := by
  have hs := Nat.sqrt_le D
  have hl := Nat.sqrt_le_self D
  unfold timeBound countTimeBound
  nlinarith only [hs, hl]

/-- Full initialized instruction charge, including halt. The dependence on the actual window
parameter remains explicit; the n exponent alone is strictly subcubic. -/
theorem timeBound_le_subcubic (n D : ℕ) :
    ((timeBound n D + 16 : ℕ) : ℝ) ≤
      3704 * (Nat.sqrt D + 1 : ℝ) ^ 3 * (n + 1 : ℝ) ^ (281 / 100 : ℝ) +
        42 * (D + 1 : ℝ) := by
  have hbase : ((timeBound n D + 16 : ℕ) : ℝ) ≤
      (Nat.sqrt D + 1 : ℝ) * ((CountPrime.cost n (Nat.sqrt D) + 10 : ℕ) : ℝ) +
        42 * (D + 1 : ℝ) := by exact_mod_cast timeBound_le_calls n D
  have hscale := mul_le_mul_of_nonneg_left (CountPrime.cost_le_subcubic n (Nat.sqrt D))
    (show 0 ≤ (Nat.sqrt D + 1 : ℝ) from by positivity)
  calc
    _ ≤ (Nat.sqrt D + 1 : ℝ) * ((CountPrime.cost n (Nat.sqrt D) + 10 : ℕ) : ℝ) +
        42 * (D + 1 : ℝ) := hbase
    _ ≤ (Nat.sqrt D + 1 : ℝ) *
        (3704 * (Nat.sqrt D + 1 : ℝ) ^ 2 * (n + 1 : ℝ) ^ (281 / 100 : ℝ)) +
          42 * (D + 1 : ℝ) :=
      add_le_add hscale le_rfl
    _ = _ := by ring

end Cslib.Algorithms.WordRAM.ExactTriangle.PrimeSelection
