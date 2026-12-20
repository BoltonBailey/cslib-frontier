/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime.Program
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.FixedPrime.Accounting
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.StreamingFixedPrime.Source
import CslibFrontier.Computability.WordRAM.Admission
import CslibFrontier.Computability.WordRAM.CodeSize
import CslibFrontier.Computability.WordRAM.MemoryWindow.Dynamic
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec.CanonicalCall
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.FinIndex

/-!
# Callable fixed-prime execution, admission, and initialized entry

Composes original-array adaptation, computed-modulus setup, translated streaming-solver execution,
and raw verdict/witness return into the complete caller-safe execution theorems (`exec_at`, `exec`)
and the initialized entry program (`entryHeader`, `entryProgram`) matching `PreparationInput.input`.

## Main definitions

* `CallableFixedPrime.matrixWordSum`: raw-word sum accumulated across the three copied squares.
* `CallableFixedPrime.admissionWidth`, `CallableFixedPrime.wordBound`: original-parameter physical
  admission threshold and width-independent numerical word bound.
* `CallableFixedPrime.timeBound`: complete pre-halt instruction budget for the callable solver.
* `CallableFixedPrime.workspaceBase`, `CallableFixedPrime.inputWordBound`,
  `CallableFixedPrime.inputWidth`, `CallableFixedPrime.entryHeader`,
  `CallableFixedPrime.entryProgram`: initialized entry parameters and program.

## Main results

* `CallableFixedPrime.exec_adapt`, `CallableFixedPrime.exec_setup`,
  `CallableFixedPrime.exec_compiled`, `CallableFixedPrime.exec_receive`: stage execution rules.
* `CallableFixedPrime.exec_at`, `CallableFixedPrime.exec`: complete caller-safe execution preserving
  the low 160 selector bank, original arguments, and memory outside the virtual window.
* `CallableFixedPrime.entryProgram_fixed`, `CallableFixedPrime.entryProgram_preserves_selector`,
  `CallableFixedPrime.exec_entryHeader`: code bounds, selector framing, and header delivery for the
  initialized entry program.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime

open Cslib.WordRAM

/-- Original raw-word sum computed while copying the three source squares. -/
@[expose] def matrixWordSum (mem : ℕ → ℕ) (n ab bc ac : ℕ) : ℕ :=
  ArrayCopySum.wordSum mem ab (n * n) + ArrayCopySum.wordSum mem bc (n * n) +
    ArrayCopySum.wordSum mem ac (n * n)

/-- Original canonical source words identify the actual native sum with the original list
sum used by source-width admission. No additional matrix traversal is performed. -/
theorem matrixWordSum_eq_rawTotal {n ab bc ac : ℕ} (mem : ℕ → ℕ) (values : List ℤ)
    (vab : ∀ q < n * n, mem (ab + q) = Signed.encode (values.getD q 0))
    (vbc : ∀ q < n * n, mem (bc + q) = Signed.encode (values.getD (n * n + q) 0))
    (vac : ∀ q < n * n, mem (ac + q) = Signed.encode (values.getD (2 * (n * n) + q) 0)) :
    matrixWordSum mem n ab bc ac = rawTotal n values := by
  dsimp only [matrixWordSum, ArrayCopySum.wordSum]
  rw [Finset.sum_congr rfl fun q hq => vab q (Finset.mem_range.mp hq),
    Finset.sum_congr rfl fun q hq => vbc q (Finset.mem_range.mp hq),
    Finset.sum_congr rfl fun q hq => vac q (Finset.mem_range.mp hq), rawTotal_split]

/-- Actual stores/copies and their complete linear charge. The three sources may alias each
other, but precede workspace. Only original source/end/sum quantities occur in the fits. -/
theorem exec_adapt {W : ℕ} (x : Data 640)
    (hab : x.regs Reg.ab + x.regs Reg.n * x.regs Reg.n ≤ x.regs Reg.base)
    (hbc : x.regs Reg.bc + x.regs Reg.n * x.regs Reg.n ≤ x.regs Reg.base)
    (hac : x.regs Reg.ac + x.regs Reg.n * x.regs Reg.n ≤ x.regs Reg.base)
    (hfit : Fits W (x.regs Reg.base + 4 * (x.regs Reg.n * x.regs Reg.n) +
      matrixWordSum x.mem (x.regs Reg.n) (x.regs Reg.ab) (x.regs Reg.bc) (x.regs Reg.ac) +
      1024)) :
    ∃ y, ExecWithin W adapt x y (24 * (x.regs Reg.n * x.regs Reg.n) + 38) ∧
      y.mem = copyMemory x.mem (x.regs Reg.base) (x.regs Reg.n) (x.regs Reg.dimension)
        (x.regs Reg.groups) (x.regs Reg.prime) (x.regs Reg.ab) (x.regs Reg.bc) (x.regs Reg.ac) ∧
      y.regs Reg.total = matrixWordSum x.mem (x.regs Reg.n)
        (x.regs Reg.ab) (x.regs Reg.bc) (x.regs Reg.ac) ∧
      ∀ j : Fin 640, j.val < 608 → y.regs j = x.regs j := by
  set n := x.regs Reg.n
  set b := x.regs Reg.base
  set ab := x.regs Reg.ab
  set bc := x.regs Reg.bc
  set ac := x.regs Reg.ac
  let N := n * n
  let Sa := ArrayCopySum.wordSum x.mem ab N
  let Sb := ArrayCopySum.wordSum x.mem bc N
  let Sc := ArrayCopySum.wordSum x.mem ac N
  dsimp only [matrixWordSum] at hfit ⊢
  have hsum {m : ℕ → ℕ} (hm : ∀ q < b, m q = x.mem q) {s : ℕ} (hs : s + N ≤ b) :
      ArrayCopySum.wordSum m s N = ArrayCopySum.wordSum x.mem s N :=
    Finset.sum_congr rfl fun q hq => hm _ (by have := Finset.mem_range.mp hq; omega)
  refine WP.exists_execWithin ?_
  unfold adapt
  wram_call (exec_header x ..) with h ⟨harea, hconst, hmem, hregs⟩
  have hbelow0 (q : ℕ) (hq : q < b) : h.mem q = x.mem q :=
    hmem ▸ headerMemory_below _ _ _ _ _ _ _ hq
  have hsumA : ArrayCopySum.wordSum h.mem (x.regs Reg.ab) (x.regs Reg.n * x.regs Reg.n) = Sa :=
    hsum hbelow0 hab
  wram_exec * [firstCopy, hregs Reg.ab (by decide), hregs Reg.base (by decide)]
  wram_call (ArrayCopySum.exec _ (by fits) ..) canonical [hsumA, hab, Sa]
    with c₁ ⟨cm₁, -, c₁_dst, c₁_len, c₁_total⟩
  wram_simp [id, hsumA] at cm₁ c₁_dst c₁_len c₁_total
  have hbelow1 (q : ℕ) (hq : q < b) : c₁.mem q = x.mem q := by
    rw [cm₁, ArrayCopy.copyPrefix_outside (by omega)]; exact hbelow0 q hq
  have hsumB : ArrayCopySum.wordSum c₁.mem (x.regs Reg.bc) (x.regs Reg.n * x.regs Reg.n) = Sb :=
    hsum hbelow1 hbc
  wram_exec * [nextCopy, hregs Reg.bc (by decide)]
  wram_call (ArrayCopySum.exec _ (by fits) ..) canonical [hsumB, hbc, c₁_total, c₁_len, Sa, Sb]
    with c₂ ⟨cm₂, -, c₂_dst, c₂_len, c₂_total⟩
  wram_simp [id, hsumB, c₁_total, c₁_len] at cm₂ c₂_dst c₂_len c₂_total
  have hbelow2 (q : ℕ) (hq : q < b) : c₂.mem q = x.mem q := by
    rw [cm₂, ArrayCopy.copyPrefix_outside (by omega)]; exact hbelow1 q hq
  have hsumC : ArrayCopySum.wordSum c₂.mem (x.regs Reg.ac) (x.regs Reg.n * x.regs Reg.n) = Sc :=
    hsum hbelow2 hac
  wram_exec * [nextCopy, hregs Reg.ac (by decide)]
  wram_call (ArrayCopySum.exec _ (by fits) ..) canonical [hsumC, hac, c₂_total, c₂_len, Sa, Sb, Sc]
    with c₃ ⟨cm₃, -, -, -, c₃_total⟩
  wram_simp [id, hsumC, c₂_total, c₂_len] at cm₃ c₃_total
  wram_exec *
  refine ⟨by wram_simp [c₁_len, c₂_len]; dsimp only [n]; omega,
    by wram_simp [cm₃, cm₂, cm₁, hmem, copyMemory]; rfl,
    by wram_simp [Sa, Sb, Sc]; rfl, fun j hj => ?_⟩
  · have hnot : ∀ i : Fin 8, copyBank i ≠ j := fun i h => by
      have := congrArg Fin.val h; change 620 + i.val = j.val at this; omega
    have hne : j ≠ Reg.total := Fin.ne_of_val_ne (by change j.val ≠ 608; omega)
    wram_simp [hne, hnot, hregs j (by omega)]

/-- Charge all actual return copies, including coordinates in unsuccessful calls. -/
theorem exec_receive {W : ℕ} (x : Data 640) :
    ∃ y, ExecWithin W receive x y 5 ∧ y.mem = x.mem ∧
      y.regs Reg.found = x.regs (sourceReg FixedPrime.Reg.found) ∧
      y.regs Reg.witnessA = x.regs (sourceReg (FixedPrime.recordBank RecordWitness.Reg.witnessA)) ∧
      y.regs Reg.witnessB = x.regs (sourceReg (FixedPrime.recordBank RecordWitness.Reg.witnessB)) ∧
      y.regs Reg.witnessC = x.regs (sourceReg (FixedPrime.recordBank RecordWitness.Reg.witnessC)) ∧
      y.regs Reg.scans = x.regs (sourceReg FixedPrime.Reg.scans) := by
  wram_exec [receive]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩

/-- The explicit physical margin covers the source width, scalar-size sum and power setup. -/
theorem setup_fits {W b n D g p total : ℕ}
    (hfit : Fits W (b + 4 * windowSize n D g p total + 1024)) :
    sourceWidth n D g p total ≤ W ∧
      n + D + g + p + total + 4 ≤ windowSize n D g p total ∧
      sourceWidth n D g p total < windowSize n D g p total ∧
      6166 ≤ windowSize n D g p total := by
  obtain ⟨-, hw, -, hsize, hwidth, hc⟩ :=
    MemoryWindow.dynamicWidth_fits (W := W) (b := b) (widthCoeff := 6166)
      (S := n + D + g + p + total + 4) (by decide) (by omega)
      (show Fits W (b + 4 * windowSize n D g p total) by fits)
  exact ⟨hw, hsize, hwidth, hc.le⟩

/-- Actual computed setup at every admitted physical width. Register normalization is charged
and source fits are postconditions of that code, not final caller assumptions. -/
theorem exec_setup {W : ℕ} (x : Data 640)
    (hfit : Fits W (x.regs Reg.base +
      4 * windowSize (x.regs Reg.n) (x.regs Reg.dimension) (x.regs Reg.groups)
        (x.regs Reg.prime) (x.regs Reg.total) + 1024)) :
    let n := x.regs Reg.n
    let D := x.regs Reg.dimension
    let g := x.regs Reg.groups
    let p := x.regs Reg.prime
    let total := x.regs Reg.total
    ∃ y, ExecWithin W setup x y
        (24669 * Nat.clog 2 (n + D + g + p + total + 4) + 439) ∧
      y.mem = x.mem ∧
      y.regs (sourceBank MemoryWindow.Reg.base) = x.regs Reg.base ∧
      y.regs (sourceBank MemoryWindow.Reg.modulus) = windowSize n D g p total ∧
      (∀ i : Fin 416, Fits (sourceWidth n D g p total) (y.regs (sourceReg i))) ∧
      ∀ j : Fin 640, j.val < 160 ∨ (600 ≤ j.val ∧ j.val < 608) → y.regs j = x.regs j := by
  let S := x.regs Reg.n + x.regs Reg.dimension + x.regs Reg.groups + x.regs Reg.prime +
    x.regs Reg.total + 4
  have hpow_inj : Function.Injective powerBank := fun i j h =>
    Fin.ext (by simpa only [powerBank] using Nat.add_left_cancel (congrArg Fin.val h))
  have hbase_ne (k : Fin 5) : powerBank k ≠ Reg.base := by fin_index [powerBank, Reg.base]
  obtain ⟨-, hS, -, -⟩ := setup_fits hfit
  obtain ⟨s, hs, sval, smem, sbase⟩ :
      ∃ s, ExecWithin W sizeArgument x s 7 ∧ s.regs (powerBank 0) = S ∧
        s.mem = x.mem ∧ s.regs Reg.base = x.regs Reg.base := by
    wram_exec * [sizeArgument]
    exact ⟨by wram_simp [S], rfl, by wram_simp⟩
  obtain ⟨y, hy, ymem, ymatch, ybound, -⟩ :=
    MemoryWindow.exec_dynamicSetupBank (W := W) (r := 416) sourceBank_injective hpow_inj hbase_ne
      (by decide) (by decide : 1 ≤ 6166) (by omega) s sbase sval
      (show Fits W (x.regs Reg.base + 4 * windowSize _ _ _ _ _) by fits)
  have he : ExecWithin W setup x y (24669 * Nat.clog 2 S + 439) := (hs.seq hy).mono (by omega)
  refine ⟨y, he, ymem.trans smem, ymatch.base_eq, ymatch.modulus_eq, fun i => ybound.1 i,
    fun j hj => he.regs_eq (program_preserves j hj).2.1⟩

section

open Cslib.Matrix Cslib.Algorithms.ExactTriangle
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Canonical original inputs fit the width computed from a bounding raw-word sum. -/
theorem input_fits_source {m n g p total : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ total) :
    InputFits (sourceWidth n (D m) g p total)
      (PreparationInput.input n (D m) g p values) := by
  have hr := FixedPrime.record_admitted (source_admission n (D m) g p total)
  have hprep : PreparationInput.width n (D m) g p total ≤ sourceWidth n (D m) g p total := by
    unfold RecordWitness.admissionWidth RecordProduct.admissionWidth at hr
    omega
  exact (PreparationInput.input_fits values hlen hv).mono hprep

/-- Translate the actual complete source computation into its dirty physical window. Source
register fits here are an internal setup postcondition, not a final caller admission premise.
The one global scan allowance and both positive/negative decisions are preserved exactly. -/
theorem exec_compiled {W b m n g p total : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D m)
    (hg : 1 ≤ g) (hp : p ∈ Cslib.ForMathlib.Nat.sqrtPrimeWindow (D m)) (hN : D m ^ 18 ≤ n)
    (hv : ∀ z ∈ values, z.natAbs ≤ total)
    (x : Data 419) (hb : x.regs MemoryWindow.Reg.base = b)
    (hm : x.regs MemoryWindow.Reg.modulus = windowSize n (D m) g p total)
    (hregs : ∀ i : Fin 416, Fits (sourceWidth n (D m) g p total) (x.regs (i.castAdd 3)))
    (hinput : ∀ q < 5 + 3 * (n * n), x.mem (b + q) =
      (Data.init (PreparationInput.input n (D m) g p values) : Data 64).mem q)
    (hw : sourceWidth n (D m) g p total ≤ W)
    (hfit : Fits W (b + windowSize n (D m) g p total)) :
    let V := fun q => values.getD q 0
    let wAB := fun u v : Fin n => V (pairIndex (u, v))
    let wBC := fun b c : Fin n => V (n * n + pairIndex (b, c))
    let wAC := fun u c : Fin n => V (2 * (n * n) + pairIndex (u, c))
    let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
      ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
    ∃ a : Data 64,
      Instances.Output n (D m) g p V
        (.init (PreparationInput.input n (D m) g p values)) a ∧
      ∃ y, ExecWithin W (MemoryWindow.compile StreamingFixedPrime.program) x y
          (3 * FixedPrime.timeBound (m := m) hn g p values a.mem) ∧
        (y.regs (FixedPrime.Reg.found.castAdd 3) = 0 ∨
          y.regs (FixedPrime.Reg.found.castAdd 3) = 1) ∧
        y.regs (FixedPrime.Reg.scans.castAdd 3) ≤ falsePositiveCount wAB wBC wAC p +
          y.regs (FixedPrime.Reg.found.castAdd 3) ∧
        (y.regs (FixedPrime.Reg.found.castAdd 3) = 1 ↔ HasZeroTriangle wAB wBC wAC) ∧
        (y.regs (FixedPrime.Reg.found.castAdd 3) = 1 →
          y.regs ((FixedPrime.recordBank RecordWitness.Reg.witnessA).castAdd 3) < n ∧
          y.regs ((FixedPrime.recordBank RecordWitness.Reg.witnessB).castAdd 3) < n ∧
          y.regs ((FixedPrime.recordBank RecordWitness.Reg.witnessC).castAdd 3) < n ∧
          V (y.regs ((FixedPrime.recordBank RecordWitness.Reg.witnessA).castAdd 3) * n +
              y.regs ((FixedPrime.recordBank RecordWitness.Reg.witnessB).castAdd 3)) +
            V (n * n + (y.regs ((FixedPrime.recordBank RecordWitness.Reg.witnessB).castAdd 3) * n +
              y.regs ((FixedPrime.recordBank RecordWitness.Reg.witnessC).castAdd 3))) +
            V (2 * (n * n) +
              (y.regs ((FixedPrime.recordBank RecordWitness.Reg.witnessA).castAdd 3) * n +
              y.regs ((FixedPrime.recordBank RecordWitness.Reg.witnessC).castAdd 3))) = 0) ∧
        ∀ q, q < b ∨ b + windowSize n (D m) g p total ≤ q → y.mem q = x.mem q := by
  let v := MemoryWindow.view (sourceWidth n (D m) g p total) b x
  have vb := MemoryWindow.view_bounded (sourceWidth n (D m) g p total) b x hregs
  have vi := MemoryWindow.view_mem_init_of_inputFits
    (input_fits_source (m := m) (g := g) (p := p) values hlen hv) x hinput
  have htwo : sourceWidth n (D m) g p total - 2 + 2 = sourceWidth n (D m) g p total :=
    Nat.sub_add_cancel (by have := sourceWidth_two_lt n (D m) g p total; omega)
  have hs := StreamingFixedPrime.exec_source (w := sourceWidth n (D m) g p total - 2) values hlen
    hD hg hp hN hv (by simpa only [htwo] using source_admission n (D m) g p total) v vi
  rw [htwo] at hs
  obtain ⟨a, hout, z, hz, zf, zs, ziff, zw, -⟩ := hs
  obtain ⟨y, hy, hm', hf⟩ := MemoryWindow.execWithin (hz.mono (Nat.sub_le _ _))
    StreamingFixedPrime.program_not_readsWidth
    vb ⟨rfl, hb, hm⟩ hw hfit
  refine ⟨a, hout, y, hy, ?_, ?_, ?_, ?_, hf⟩
  · simpa only [hm'.regs] using zf
  · simpa only [hm'.regs] using zs
  · simpa only [hm'.regs] using ziff
  · simpa only [hm'.regs] using zw

/-- Positive physical width for original caller words, source addresses and every setup fit. -/
@[expose] def admissionWidth (n D g p total b P : ℕ) : ℕ :=
  Nat.clog 2 (b + 4 * windowSize n D g p total + P + 1024) + 1

/-- A physical-width-independent bound for prefix words and new address support. -/
@[expose] def wordBound (n D g p total b P : ℕ) : ℕ :=
  4 * (b + 4 * windowSize n D g p total + P + 1024)

/-- Caller admission is positive even without geometric assumptions. -/
theorem admissionWidth_pos (n D g p total b P : ℕ) : 0 < admissionWidth n D g p total b P := by
  unfold admissionWidth
  omega

/-- Every wider width contains the caller's raw dirty words and the actual source reservation. -/
theorem admission_fits {W n D g p total b P : ℕ}
    (hW : admissionWidth n D g p total b P ≤ W) :
    Fits W (b + 4 * windowSize n D g p total + P + 1024) := by
  exact fits_of_clog_lt (by unfold admissionWidth at hW; omega)

/-- The real copied input span fits the computed source window before the solver begins. -/
theorem inputEnd_le_window {m n g p : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) :
    5 + 3 * (n * n) ≤ windowSize n (D m) g p (rawTotal n values) := by
  have hi := input_fits_source (m := m) (g := g) (p := p) values hlen
    (natAbs_le_rawTotal values hlen)
  have h := hi.1
  simp only [PreparationInput.input, List.length_append, List.length_cons, List.length_nil,
    List.length_map, hlen, Nat.reduceAdd] at h
  change _ < windowSize n (D m) g p (rawTotal n values) at h
  omega

/-- The width's power of two is bounded by a fixed original-input numerical envelope. -/
theorem pow_admissionWidth_le (n D g p total b P : ℕ) :
    2 ^ admissionWidth n D g p total b P ≤ wordBound n D g p total b P := by
  let E := b + 4 * windowSize n D g p total + P + 1024
  have he : E ≠ 0 := by dsimp only [E]; omega
  have hp := Nat.pow_clog_le_mul (by decide : 1 < (2 : ℕ)) he
  change 2 ^ (Nat.clog 2 E + 1) ≤ 4 * E
  rw [pow_succ]
  omega

/-- All adaptation, computed modulus, translated source and five return copies, before halt.
The reference memory only indexes existing finite charges; it is not an algorithm input. -/
@[expose] noncomputable def timeBound {m n : ℕ} (hn : 0 < n) (g p : ℕ)
    (values : List ℤ) (mem : ℕ → ℕ) : ℕ :=
  24 * (n * n) + 24669 * Nat.clog 2 (n + D m + g + p + rawTotal n values + 4) + 482 +
    3 * FixedPrime.timeBound (m := m) hn g p values mem

/-- Complete actual native caller execution in the existing unrestricted-data semantics.
No initial whole-data bound is needed to establish execution and semantic/frame guarantees.
Original-word fits are still necessary for physical-word/prefix bounds: use `exec` or the
original-admission prefix rules for those claims. No source run or solver contract is assumed. -/
theorem exec_at {W m n g p b : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D m)
    (hg : 1 ≤ g) (hp : p ∈ Cslib.ForMathlib.Nat.sqrtPrimeWindow (D m)) (hN : D m ^ 18 ≤ n)
    (x : Data 640) (xn : x.regs Reg.n = n) (xD : x.regs Reg.dimension = D m)
    (xg : x.regs Reg.groups = g) (xp : x.regs Reg.prime = p) (xb : x.regs Reg.base = b)
    (hab : x.regs Reg.ab + n * n ≤ b) (hbc : x.regs Reg.bc + n * n ≤ b)
    (hac : x.regs Reg.ac + n * n ≤ b)
    (vab : ∀ q < n * n, x.mem (x.regs Reg.ab + q) = Signed.encode (values.getD q 0))
    (vbc : ∀ q < n * n, x.mem (x.regs Reg.bc + q) = Signed.encode (values.getD (n * n + q) 0))
    (vac : ∀ q < n * n, x.mem (x.regs Reg.ac + q) =
      Signed.encode (values.getD (2 * (n * n) + q) 0))
    (hfit : Fits W (b + 4 * windowSize n (D m) g p (rawTotal n values) + 1024)) :
    let V := fun q => values.getD q 0
    let wAB := fun u v : Fin n => V (pairIndex (u, v))
    let wBC := fun u v : Fin n => V (n * n + pairIndex (u, v))
    let wAC := fun u v : Fin n => V (2 * (n * n) + pairIndex (u, v))
    let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
      ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
    ∃ a : Data 64,
      Instances.Output n (D m) g p V
        (.init (PreparationInput.input n (D m) g p values)) a ∧
      ∃ y, ExecWithin W program x y (timeBound (m := m) hn g p values a.mem) ∧
        (y.regs Reg.found = 0 ∨ y.regs Reg.found = 1) ∧
        y.regs Reg.scans ≤ falsePositiveCount wAB wBC wAC p + y.regs Reg.found ∧
        (y.regs Reg.found = 1 ↔ HasZeroTriangle wAB wBC wAC) ∧
        (y.regs Reg.found = 1 →
          y.regs Reg.witnessA < n ∧ y.regs Reg.witnessB < n ∧ y.regs Reg.witnessC < n ∧
          V (y.regs Reg.witnessA * n + y.regs Reg.witnessB) +
            V (n * n + (y.regs Reg.witnessB * n + y.regs Reg.witnessC)) +
            V (2 * (n * n) + (y.regs Reg.witnessA * n + y.regs Reg.witnessC)) = 0) ∧
        (∀ q, q < b ∨ b + windowSize n (D m) g p (rawTotal n values) ≤ q →
          y.mem q = x.mem q) ∧
        ∀ j : Fin 640, j.val < 160 ∨ (600 ≤ j.val ∧ j.val < 608) → y.regs j = x.regs j := by
  let T := rawTotal n values
  have fit : Fits W (b + 4 * windowSize n (D m) g p T + 1024) := hfit
  have window_fit : Fits W (b + windowSize n (D m) g p T) := fit.of_le (by omega)
  obtain ⟨hw, hS, -, -⟩ := setup_fits fit
  have hT : T ≤ windowSize n (D m) g p T := by omega
  have hI : 5 + 3 * (n * n) ≤ windowSize n (D m) g p T :=
    inputEnd_le_window (m := m) (g := g) (p := p) values hlen
  have hsum : matrixWordSum x.mem n (x.regs Reg.ab) (x.regs Reg.bc) (x.regs Reg.ac) = T :=
    matrixWordSum_eq_rawTotal x.mem values vab vbc vac
  obtain ⟨a, ha, amem, atotal, ameta⟩ := exec_adapt x
    (by simpa only [xn, xb] using hab) (by simpa only [xn, xb] using hbc)
    (by simpa only [xn, xb] using hac)
    (by
      rw [xn, xb, hsum]
      exact fit.of_le (by omega))
  have ha' : ExecWithin W adapt x a (24 * (n * n) + 38) := by simpa only [xn] using ha
  obtain ⟨an, aD, ag, ap, ab⟩ : a.regs Reg.n = n ∧ a.regs Reg.dimension = D m ∧
      a.regs Reg.groups = g ∧ a.regs Reg.prime = p ∧ a.regs Reg.base = b := by regs_frame
  have asum : a.regs Reg.total = T := by simpa only [xn, hsum] using atotal
  have ai (q : ℕ) (hq : q < 5 + 3 * (n * n)) : a.mem (b + q) =
      (Data.init (PreparationInput.input n (D m) g p values) : Data 64).mem q := by
    rw [amem, xn, xD, xg, xp, xb]
    exact copyMemory_input x.mem values hlen hab hbc hac vab vbc vac q hq
  have af (q : ℕ) (hq : q < b ∨ b + windowSize n (D m) g p T ≤ q) : a.mem q = x.mem q := by
    rw [amem, xn, xD, xg, xp, xb]
    exact copyMemory_outside _ _ _ _ _ _ _ _ _ _ (by omega)
  obtain ⟨s, hs, smem, sb, sM, sr, -⟩ := exec_setup a
    (by simpa only [an, aD, ag, ap, asum, ab] using hfit)
  have hs' : ExecWithin W setup a s
      (24669 * Nat.clog 2 (n + D m + g + p + T + 4) + 439) := by
    simpa only [an, aD, ag, ap, asum] using hs
  have sb' : s.regs (sourceBank MemoryWindow.Reg.base) = b := sb.trans ab
  have sM' : s.regs (sourceBank MemoryWindow.Reg.modulus) = windowSize n (D m) g p T := by
    simpa only [an, aD, ag, ap, asum] using sM
  have sr' (i : Fin 416) : Fits (sourceWidth n (D m) g p T) (s.regs (sourceReg i)) := by
    simpa only [an, aD, ag, ap, asum] using sr i
  obtain ⟨reference, hout, z, hz, zf, zs, ziff, zw, zframe⟩ := exec_compiled values hlen
    hD hg hp hN (natAbs_le_rawTotal values hlen) (s.comap sourceBank) sb' sM' sr'
    (fun q hq => (congrFun smem (b + q)).trans (ai q hq)) hw window_fit
  let z' := z.extend sourceBank s
  have hn : 0 < n := lt_of_lt_of_le (by omega) ((Nat.le_self_pow (by decide) (D m)).trans hN)
  have hsolve : ExecWithin W solve s z'
      (3 * FixedPrime.timeBound (m := m) hn g p values reference.mem) :=
    hz.rename sourceBank_injective
  obtain ⟨y, hy, ymem, yf, ya, yb, yc, ys⟩ := exec_receive (W := W) z'
  have zreg (i : Fin 416) : z'.regs (sourceReg i) = z.regs (i.castAdd 3) :=
    sourceBank_injective.extend_apply _ _ _
  have yF : y.regs Reg.found = z.regs (FixedPrime.Reg.found.castAdd 3) := yf.trans (zreg _)
  have he : ExecWithin W program x y (timeBound (m := m) hn g p values reference.mem) :=
    (ha'.seq (hs'.seq (hsolve.seq hy))).mono (le_of_eq (by dsimp only [timeBound, T]; ring))
  exact ⟨reference, hout, y, he, by simpa only [yF] using zf,
    by simpa only [ys.trans (zreg _), yF] using zs,
    by simpa only [yF] using ziff,
    by simpa only [yF, ya.trans (zreg _), yb.trans (zreg _), yc.trans (zreg _)] using zw,
    fun q hq => (congrFun ymem q).trans ((zframe q hq).trans ((congrFun smem q).trans (af q hq))),
    fun j hj => he.regs_eq (program_preserves j hj)⟩

/-- Complete actual native caller execution, with the selector bank and original call arguments
protected. The original source spans may alias each other and all remaining memory may be dirty.
No source execution, catalogue, order, solver, witness or time bound is supplied as a premise. -/
theorem exec {W m n g p b : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D m)
    (hg : 1 ≤ g) (hp : p ∈ Cslib.ForMathlib.Nat.sqrtPrimeWindow (D m)) (hN : D m ^ 18 ≤ n)
    (x : Data 640) (xn : x.regs Reg.n = n) (xD : x.regs Reg.dimension = D m)
    (xg : x.regs Reg.groups = g) (xp : x.regs Reg.prime = p) (xb : x.regs Reg.base = b)
    (hab : x.regs Reg.ab + n * n ≤ b) (hbc : x.regs Reg.bc + n * n ≤ b)
    (hac : x.regs Reg.ac + n * n ≤ b)
    (vab : ∀ q < n * n, x.mem (x.regs Reg.ab + q) = Signed.encode (values.getD q 0))
    (vbc : ∀ q < n * n, x.mem (x.regs Reg.bc + q) = Signed.encode (values.getD (n * n + q) 0))
    (vac : ∀ q < n * n, x.mem (x.regs Reg.ac + q) =
      Signed.encode (values.getD (2 * (n * n) + q) 0))
    (hx : x.Bounded W)
    (hfit : Fits W (b + 4 * windowSize n (D m) g p (rawTotal n values) + 1024)) :
    let V := fun q => values.getD q 0
    let wAB := fun u v : Fin n => V (pairIndex (u, v))
    let wBC := fun u v : Fin n => V (n * n + pairIndex (u, v))
    let wAC := fun u v : Fin n => V (2 * (n * n) + pairIndex (u, v))
    let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
      ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
    ∃ a : Data 64,
      Instances.Output n (D m) g p V
        (.init (PreparationInput.input n (D m) g p values)) a ∧
      ∃ y, ExecWithin W program x y (timeBound (m := m) hn g p values a.mem) ∧
        y.Bounded W ∧ (y.regs Reg.found = 0 ∨ y.regs Reg.found = 1) ∧
        y.regs Reg.scans ≤ falsePositiveCount wAB wBC wAC p + y.regs Reg.found ∧
        (y.regs Reg.found = 1 ↔ HasZeroTriangle wAB wBC wAC) ∧
        (y.regs Reg.found = 1 →
          y.regs Reg.witnessA < n ∧ y.regs Reg.witnessB < n ∧ y.regs Reg.witnessC < n ∧
          V (y.regs Reg.witnessA * n + y.regs Reg.witnessB) +
            V (n * n + (y.regs Reg.witnessB * n + y.regs Reg.witnessC)) +
            V (2 * (n * n) + (y.regs Reg.witnessA * n + y.regs Reg.witnessC)) = 0) ∧
        (∀ q, q < b ∨ b + windowSize n (D m) g p (rawTotal n values) ≤ q →
          y.mem q = x.mem q) ∧
        ∀ j : Fin 640, j.val < 160 ∨ (600 ≤ j.val ∧ j.val < 608) → y.regs j = x.regs j  := by
  obtain ⟨a, hout, y, he, yf, ys, yiff, yw, frame, regs⟩ :=
    exec_at values hlen hD hg hp hN x xn xD xg xp xb hab hbc hac vab vbc vac hfit
  exact ⟨a, hout, y, he, he.bounded hx, yf, ys, yiff, yw, frame, regs⟩

end

/-- Workspace after the original input's length word, four headers and three squares. -/
@[expose] def workspaceBase (n : ℕ) : ℕ := 5 + 3 * (n * n)

/-- An original-input bound for the initialized caller's words. No scan or clearing of this
reservation is performed; the actual copy loop computes the source modulus later. -/
@[expose] def inputWordBound (n D g p : ℕ) (values : List ℤ) : ℕ :=
  4 * windowSize n D g p (rawTotal n values)

/-- Positive initialized physical threshold, independent of a larger chosen width. -/
@[expose] def inputWidth (n D g p : ℕ) (values : List ℤ) : ℕ :=
  admissionWidth n D g p (rawTotal n values) (workspaceBase n) (inputWordBound n D g p values)

open Reg in
/-- Read the original raw headers and compute all actual caller pointers. -/
@[expose] def entryHeader : Code .standard 640 := ram[
  one ← #1; address ← #1; dimension ← *address;
  address ← address + one; groups ← *address;
  address ← address + one; n ← *address;
  address ← address + one; prime ← *address;
  area ← n * n; ab ← #5; bc ← ab + area; ac ← bc + area; base ← ac + area ]

/-- The same complete solver, with original-input argument delivery. -/
@[expose] def entryProgram : Code .standard 640 := .seq entryHeader program

/-- Fixed original-input setup, with every load, addition and multiplication charged. -/
theorem entryHeader_fixed : entryHeader.size = 14 ∧ ¬entryHeader.ReadsWidth :=
  ⟨rfl, by simp [entryHeader, Code.ReadsWidth, Op.ReadsWidth, Op.bin]⟩

/-- The initialized program also has fixed code and no reads of physical width. -/
theorem entryProgram_fixed : (entryProgram.program Reg.found).length ≤ 400014 ∧
    ¬(entryProgram.program Reg.found).ReadsWidth := by
  have hno : ¬entryProgram.ReadsWidth :=
    not_or.mpr ⟨entryHeader_fixed.2, program_not_readsWidth⟩
  refine ⟨?_, Code.not_readsWidth_program hno _⟩
  have h := program_fixed.1
  rw [Code.program, List.length_append, Code.length_assemble, List.length_singleton] at h ⊢
  rw [entryProgram, Code.size_seq, entryHeader_fixed.1, Nat.add_assoc]
  exact Nat.add_le_add_left h 14

/-- Original-input header delivery also retains the selector/parameter bank. -/
theorem entryProgram_preserves_selector (j : Fin 640) (hj : j.val < 160) :
    entryProgram.Preserves j :=
  ⟨Code.preserves_of_writeStart (by decide : 160 ≤ entryHeader.writeStart) hj,
    program_preserves j (Or.inl hj)⟩

/-- The real initialized setup provides actual runtime pointers and preserves every original
memory cell. Its only numerical premise concerns the original scalar/address arithmetic. -/
theorem exec_entryHeader {W n D g p : ℕ} (values : List ℤ)
    (hfit : Fits W (n + D + g + p + 5 + 3 * (n * n) + 1024)) :
    ∃ x : Data 640, ExecWithin W entryHeader
        (.init (PreparationInput.input n D g p values)) x 14 ∧
      x.mem = (Data.init (PreparationInput.input n D g p values) : Data 640).mem ∧
      x.regs Reg.n = n ∧ x.regs Reg.dimension = D ∧
      x.regs Reg.groups = g ∧ x.regs Reg.prime = p ∧ x.regs Reg.ab = 5 ∧
      x.regs Reg.bc = 5 + n * n ∧ x.regs Reg.ac = 5 + n * n + n * n ∧
      x.regs Reg.base = workspaceBase n := by
  generalize hstart : (Data.init (PreparationInput.input n D g p values) : Data 640) = initial
  have hDread : initial.mem 1 = D := by rw [← hstart]; simp [Data.init, PreparationInput.input]
  have hgread : initial.mem 2 = g := by rw [← hstart]; simp [Data.init, PreparationInput.input]
  have hnread : initial.mem 3 = n := by rw [← hstart]; simp [Data.init, PreparationInput.input]
  have hpread : initial.mem 4 = p := by rw [← hstart]; simp [Data.init, PreparationInput.input]
  wram_exec [entryHeader, hDread, hgread, hnread, hpread]
  exact ⟨rfl, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
    by wram_simp, by wram_simp, by wram_simp, by wram_simp [workspaceBase]; omega⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime
