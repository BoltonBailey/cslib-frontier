/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime.Input
public import CslibFrontier.Computability.WordRAM.FlatEndpoint
import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime.Width
import CslibFrontier.Computability.WordRAM.MemoryWindow.Dynamic
import CslibFrontier.Tactic.NatLog

/-!
# Complete caller-safe box-backed fixed-prime Exact Triangle

`CallableFixedPrime.exec_at` runs the actual box controller from raw original signed arrays and a
dirty caller window, preserving the low 160 selector bank and original arguments 600–607. This
module provides the initialized halting endpoint (`entry_endpoint`, `runs_input`),
physical-width-independent prefix bounds (`bounded_reachable_caller`, `bounded_reachable_input`),
the aggregate charge bound (`timeBound_le`), and initialized logarithmic admission and polynomial
prefix bounds (`inputWidth_le_log`, `prefixBound_le_pow`).

Parameters and the prime are explicit inputs of this component; `ParameterSelecting.callee`
computes them and invokes this solver.

## Main definitions

* `CallableFixedPrime.prefixBound`: numerical envelope for initialized prefix words and newly
  written addresses.

## Main results

* `CallableFixedPrime.entry_endpoint`, `CallableFixedPrime.runs_input`: minimum-width `FlatEndpoint`
  certificate and fully initialized same-state prefix and halt execution.
* `CallableFixedPrime.bounded_reachable_caller`, `CallableFixedPrime.bounded_reachable_input`:
  width-independent word and address support envelopes across all admitted prefixes.
* `CallableFixedPrime.timeBound_le`: halt-inclusive aggregate charge bound for `m = 9k`.
* `CallableFixedPrime.inputWidth_le_log`, `CallableFixedPrime.prefixBound_le_pow`: logarithmic
  initialized admission and polynomial prefix envelope from original weight exponents.
-/

public section

open Cslib.ForMathlib.Nat (sqrtPrimeWindow)

namespace Cslib.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime

open Cslib.WordRAM Cslib.Matrix Cslib.Algorithms.ExactTriangle
open Cslib.Algorithms.MatrixMultiplication.Schonhage

/-- Numerical envelope for initialized prefix words and newly written addresses. -/
@[expose] def prefixBound (n d g p : ℕ) (values : List ℤ) : ℕ :=
  wordBound n d g p (rawTotal n values) (workspaceBase n) (inputWordBound n d g p values)

/-- Minimum-width `FlatEndpoint` certificate for the initialized callable fixed-prime solver. -/
theorem entry_endpoint {m n g p : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D m)
    (hg : 1 ≤ g) (hp : p ∈ sqrtPrimeWindow (D m)) (hN : D m ^ 18 ≤ n) :
    let V := fun q => values.getD q 0
    let wAB := fun u v : Fin n => V (pairIndex (u, v))
    let wBC := fun u v : Fin n => V (n * n + pairIndex (u, v))
    let wAC := fun u v : Fin n => V (2 * (n * n) + pairIndex (u, v))
    let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
      ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
    ∃ a : Data 64,
      Instances.Output n (D m) g p V
        (.init (PreparationInput.input n (D m) g p values)) a ∧
      FlatEndpoint entryProgram
        (fun _ : Unit => inputWidth n (D m) g p values)
        (fun _ => prefixBound n (D m) g p values)
        (fun _ => PreparationInput.input n (D m) g p values)
        (fun _ => 14 + timeBound (m := m) hn g p values a.mem)
        (fun _ y =>
          (y.regs Reg.found = 0 ∨ y.regs Reg.found = 1) ∧
          y.regs Reg.scans ≤ falsePositiveCount wAB wBC wAC p + y.regs Reg.found ∧
          (y.regs Reg.found = 1 ↔ HasZeroTriangle wAB wBC wAC) ∧
          (y.regs Reg.found = 1 → ∃ u v c : Fin n,
            y.regs Reg.witnessA = u.val ∧ y.regs Reg.witnessB = v.val ∧
            y.regs Reg.witnessC = c.val ∧ weightSum wAB wBC wAC u v c = 0) ∧
          (∀ q, q < workspaceBase n ∨
            workspaceBase n + windowSize n (D m) g p (rawTotal n values) ≤ q →
            y.mem q = (Data.init (PreparationInput.input n (D m) g p values) : Data 640).mem q) ∧
          ∀ j : Fin 640, j.val < 160 → y.regs j = 0) := by
  let T := rawTotal n values
  let M := windowSize n (D m) g p T
  let b := workspaceBase n
  let wMin := inputWidth n (D m) g p values
  have fit : Fits wMin (b + 4 * M + 4 * M + 1024) := admission_fits le_rfl
  have fit_win : Fits wMin (b + 4 * M + 1024) := fit.of_le (by omega)
  obtain ⟨-, hw_src, -, hS, -, hc⟩ :=
    MemoryWindow.dynamicWidth_fits (b := b) (widthCoeff := 6166) (S := n + D m + g + p + T + 4)
      (by decide) (by omega) (fit_win.of_le (Nat.le_add_right _ 1024))
  have hiMin : InputFits wMin (PreparationInput.input n (D m) g p values) :=
    (input_fits_source (m := m) (g := g) (p := p) values hlen
      (natAbs_le_rawTotal values hlen)).mono hw_src
  have hS_M : n + D m + g + p + T + 4 ≤ M := hS
  have hinitfit : Fits wMin (n + D m + g + p + 5 + 3 * (n * n) + 1024) :=
    fit.of_le (by dsimp only [b, workspaceBase] at *; omega)
  obtain ⟨x, hinit, xmem, xn, xD, xg, xp, xab, xbc, xac, xb⟩ := exec_entryHeader values hinitfit
  have hx : x.Bounded wMin := hinit.bounded (Data.Bounded.init hiMin)
  have word (q : ℕ) : x.mem (5 + q) = Signed.encode (values.getD q 0) :=
    (congrFun xmem _).trans (PreparationInput.input_word n (D m) g p values q)
  obtain ⟨a, hout, y, hy, -, yf, ys, yiff, yw, yframe, -⟩ := exec values hlen hD hg hp hN
    x xn xD xg xp xb (by rw [xab]; dsimp only [workspaceBase]; omega)
    (by rw [xbc]; dsimp only [workspaceBase]; omega)
    (by rw [xac]; dsimp only [workspaceBase]; omega)
    (fun q _ => by rw [xab]; exact word q)
    (fun q _ => by rw [xbc]; simpa only [Nat.add_assoc] using word (n * n + q))
    (fun q _ => by rw [xac]; simpa only [two_mul, Nat.add_assoc] using word (2 * (n * n) + q))
    hx (fit.of_le (by dsimp only [b, M, T] at *; omega))
  have he := hinit.seq hy
  refine ⟨a, hout,
    { not_readsWidth := not_or.mpr ⟨entryHeader_fixed.2, program_not_readsWidth⟩
      inputFits_min := fun _ => hiMin
      two_pow_wMin_le := fun _ =>
        pow_admissionWidth_le n (D m) g p T b (inputWordBound n (D m) g p values)
      exec_min := fun _ => ⟨y, he, yf, ys, yiff, fun hf => ?_,
        fun q hq => (yframe q hq).trans (congrFun xmem q),
        fun j hj => he.regs_eq (entryProgram_preserves_selector j hj)⟩ }⟩
  obtain ⟨ha, hb, hc, hz⟩ := yw hf
  exact ⟨⟨_, ha⟩, ⟨_, hb⟩, ⟨_, hc⟩, rfl, rfl, rfl, hz⟩

/-- Fully initialized same-state prefix and halt. The width guarantee also establishes original
input fit; no producer state, prepared catalogue, layout, solver or run law is an input. -/
theorem runs_input {W m n g p : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D m)
    (hg : 1 ≤ g) (hp : p ∈ sqrtPrimeWindow (D m)) (hN : D m ^ 18 ≤ n)
    (hW : inputWidth n (D m) g p values ≤ W) :
    let V := fun q => values.getD q 0
    let wAB := fun u v : Fin n => V (pairIndex (u, v))
    let wBC := fun u v : Fin n => V (n * n + pairIndex (u, v))
    let wAC := fun u v : Fin n => V (2 * (n * n) + pairIndex (u, v))
    let hn : 0 < n := lt_of_lt_of_le (by omega : 0 < D m)
      ((Nat.le_self_pow (by decide : 18 ≠ 0) (D m)).trans hN)
    InputFits W (PreparationInput.input n (D m) g p values) ∧
      ∃ a : Data 64,
        Instances.Output n (D m) g p V
          (.init (PreparationInput.input n (D m) g p values)) a ∧
        ∃ y t, t + 1 ≤ timeBound (m := m) hn g p values a.mem + 15 ∧
          Runs W (entryProgram.program Reg.found)
            (State.init (PreparationInput.input n (D m) g p values)) ⟨entryProgram.size, y⟩ t ∧
          Executes W (entryProgram.program Reg.found)
            (State.init (PreparationInput.input n (D m) g p values)) (y.regs Reg.found) (t + 1) ∧
          y.Bounded W ∧ (y.regs Reg.found = 0 ∨ y.regs Reg.found = 1) ∧
          y.regs Reg.scans ≤ falsePositiveCount wAB wBC wAC p + y.regs Reg.found ∧
          (y.regs Reg.found = 1 ↔ HasZeroTriangle wAB wBC wAC) ∧
          (y.regs Reg.found = 1 → ∃ u v c : Fin n,
            y.regs Reg.witnessA = u.val ∧ y.regs Reg.witnessB = v.val ∧
            y.regs Reg.witnessC = c.val ∧ weightSum wAB wBC wAC u v c = 0) ∧
          (∀ q, q < workspaceBase n ∨
            workspaceBase n + windowSize n (D m) g p (rawTotal n values) ≤ q →
            y.mem q = (Data.init (PreparationInput.input n (D m) g p values) : Data 640).mem q) ∧
          ∀ j : Fin 640, j.val < 160 → y.regs j = 0 := by
  obtain ⟨a, hout, E⟩ := entry_endpoint values hlen hD hg hp hN
  obtain ⟨y, t, ht, hruns, hexec, ybound, yf, ys, yiff, yw, yframe, ysel⟩ := E.runs Reg.found () hW
  exact ⟨E.inputFits () hW, a, hout, y, t, by omega, hruns, hexec, ybound,
    yf, ys, yiff, yw, yframe, ysel⟩

/-- Original raw words fit at every admitted width, including dirty loads before reduction. -/
theorem original_bounded {W n d g p T b P : ℕ} (x : Data 640)
    (hregs : ∀ i, x.regs i ≤ P) (hmem : ∀ q, x.mem q ≤ P)
    (hW : admissionWidth n d g p T b P ≤ W) : x.Bounded W := by
  have fit : Fits W P := (admission_fits hW).of_le (by omega)
  exact ⟨fun i => fit.of_le (hregs i), fun q => fit.of_le (hmem q)⟩

/-- Every actual caller prefix has an original-input envelope. The complete concrete solver
supplies the comparison run; no run, layout, witness or resource certificate is a premise. -/
theorem bounded_reachable_caller {W m n g p b P k : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D m)
    (hg : 1 ≤ g) (hp : p ∈ sqrtPrimeWindow (D m)) (hN : D m ^ 18 ≤ n)
    (x : Data 640) (xn : x.regs Reg.n = n) (xD : x.regs Reg.dimension = D m)
    (xg : x.regs Reg.groups = g) (xp : x.regs Reg.prime = p) (xb : x.regs Reg.base = b)
    (hab : x.regs Reg.ab + n * n ≤ b) (hbc : x.regs Reg.bc + n * n ≤ b)
    (hac : x.regs Reg.ac + n * n ≤ b)
    (vab : ∀ q < n * n, x.mem (x.regs Reg.ab + q) = Signed.encode (values.getD q 0))
    (vbc : ∀ q < n * n, x.mem (x.regs Reg.bc + q) = Signed.encode (values.getD (n * n + q) 0))
    (vac : ∀ q < n * n, x.mem (x.regs Reg.ac + q) =
      Signed.encode (values.getD (2 * (n * n) + q) 0))
    (hregs : ∀ i, x.regs i ≤ P) (hmem : ∀ q, x.mem q ≤ P)
    (hW : admissionWidth n (D m) g p (rawTotal n values) b P ≤ W)
    {s : State 640} (hr : Runs W (program.program Reg.found) ⟨0, x⟩ s k) :
    (∀ i, s.data.regs i < wordBound n (D m) g p (rawTotal n values) b P) ∧
      (∀ q, s.data.mem q < wordBound n (D m) g p (rawTotal n values) b P) ∧
      ∀ q, wordBound n (D m) g p (rawTotal n values) b P ≤ q → s.data.mem q = x.mem q := by
  let w := admissionWidth n (D m) g p (rawTotal n values) b P
  have hx : x.Bounded w := original_bounded x hregs hmem le_rfl
  have fit : Fits w (b + 4 * windowSize n (D m) g p (rawTotal n values) + 1024) :=
    (admission_fits (le_refl w)).of_le (by omega)
  obtain ⟨_, _, _, he, -⟩ := exec values hlen hD hg hp hN
    x xn xD xg xp xb hab hbc hac vab vbc vac hx fit
  exact he.prefix_bounds_program program_not_readsWidth hW hx
    (pow_admissionWidth_le n (D m) g p (rawTotal n values) b P) hr

/-- Initialized execution, including every reused dirty workspace prefix, has finite support
independent of physical width. The concrete minimum-width run supplies the comparison. -/
theorem bounded_reachable_input {W m n g p k : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hD : 16 ≤ D m)
    (hg : 1 ≤ g) (hp : p ∈ sqrtPrimeWindow (D m)) (hN : D m ^ 18 ≤ n)
    (hW : inputWidth n (D m) g p values ≤ W)
    {s : State 640} (hr : Runs W (entryProgram.program Reg.found)
      (State.init (PreparationInput.input n (D m) g p values)) s k) :
    (∀ i, s.data.regs i < prefixBound n (D m) g p values) ∧
      (∀ q, s.data.mem q < prefixBound n (D m) g p values) ∧
      ∀ q, prefixBound n (D m) g p values ≤ q → s.data.mem q = 0 := by
  obtain ⟨_, _, E⟩ := entry_endpoint values hlen hD hg hp hN
  exact E.prefix_bounds Reg.found () hW hr

/-- Halt-inclusive complete caller bound. It includes all copies, setup, source instructions,
recursion, index/dispatch, normalization, return copies and exactly one final halt. The box
source's own halt-inclusive bound is retained conservatively inside the factor-three term. -/
theorem timeBound_le {k n g p : ℕ} (hn : 0 < n) (values : List ℤ) (mem : ℕ → ℕ)
    (hD : 16 ≤ D (9 * k)) (hg : 1 ≤ g) (hp : p ∈ sqrtPrimeWindow (D (9 * k)))
    (hN : D (9 * k) ^ 18 ≤ n) :
    let V := fun q => values.getD q 0
    let F := falsePositiveCount (fun u v : Fin n => V (pairIndex (u, v)))
      (fun u v => V (n * n + pairIndex (u, v)))
      (fun u v => V (2 * (n * n) + pairIndex (u, v))) p
    ((timeBound (m := 9 * k) hn g p values mem + 1 : ℕ) : ℝ) ≤
      24 * (n : ℝ) ^ 2 +
        24669 * (Nat.clog 2 (n + D (9 * k) + g + p + rawTotal n values + 4) : ℕ) + 483 +
        3 * (690 * (n : ℝ) ^ 2 * D (9 * k) * g +
          125829120 * ((189 * k + 1 : ℕ) : ℝ) ^ 2 * ((9 * k + 1 : ℕ) : ℝ) *
            (D (9 * k) : ℝ) ^ (-(8 / 125 : ℝ)) * (n : ℝ) ^ 3 * g +
          (4 * (n : ℝ) * g) *
            ((5 * Nat.sqrt (D (9 * k)) + 8 * queryCap n (D (9 * k)) + 61 : ℕ) : ℝ) +
          (((42 * pieceSize (D (9 * k)) g + 28) * (F + 1) + 7 : ℕ) : ℝ)) := by
  have h := mul_le_mul_of_nonneg_left
    (FixedPrime.timeBound_le hn values mem hD hg hp hN) (by norm_num : (0 : ℝ) ≤ 3)
  calc
    _ = 24 * (n : ℝ) ^ 2 +
        24669 * (Nat.clog 2 (n + D (9 * k) + g + p + rawTotal n values + 4) : ℕ) + 483 +
        3 * (FixedPrime.timeBound (m := 9 * k) hn g p values mem : ℝ) := by
      simp only [timeBound, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, pow_two]
      ring
    _ ≤ _ := add_le_add (le_refl _) h

private theorem input_placement {n d g p A κ : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ A)
    (hd : d ≤ n) (hg : g ≤ n) (hp : p ≤ n) (hA : A ≤ (n + 2) ^ κ) :
    workspaceBase n ≤ (n + 2) ^ (12332 * (κ + 9) + 5) ∧
      inputWordBound n d g p values ≤ (n + 2) ^ (12332 * (κ + 9) + 5) := by
  let B := n + 2
  have hb : 2 ^ 1 ≤ B := by dsimp only [B]; omega
  have hn2 : n * n ≤ B ^ 2 := by
    have : n ≤ B ^ 1 := (pow_one B).symm ▸ Nat.le_add_right n 2
    nat_log
  have h8 : 8 ≤ B ^ 3 := by nat_log
  have hbase : workspaceBase n ≤ B ^ 5 := by
    have : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ (by omega)
    have : workspaceBase n ≤ 8 * B ^ 2 := by dsimp only [workspaceBase]; omega
    nat_log
  have hM := windowSize_le_pow values hlen hv hd hg hp hA
  have h4 : 4 ≤ B ^ 2 := by nat_log
  exact ⟨by nat_log, (Nat.mul_le_mul h4 hM).trans (by nat_log)⟩

/-- All physical widths beyond a positive constant times log(n+2) admit the actual initialized
program. No weight exponent or width certificate is passed to the program. -/
theorem inputWidth_le_log {n d g p A κ : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ A)
    (hd : d ≤ n) (hg : g ≤ n) (hp : p ≤ n) (hA : A ≤ (n + 2) ^ κ) :
    inputWidth n d g p values ≤
      (24664 * (κ + 9) + 19) * Nat.clog 2 (n + 2) := by
  obtain ⟨hb, hP⟩ := input_placement values hlen hv hd hg hp hA
  have h := admissionWidth_le_log values hlen hv hd hg hp hA hb hP
  simpa only [inputWidth, show 12332 * (κ + 9) + (12332 * (κ + 9) + 5) + 14 =
    24664 * (κ + 9) + 19 by omega] using h

/-- Polynomial bound on the width-independent envelope that controls every initialized prefix. -/
theorem prefixBound_le_pow {n d g p A κ : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ A)
    (hd : d ≤ n) (hg : g ≤ n) (hp : p ≤ n) (hA : A ≤ (n + 2) ^ κ) :
    prefixBound n d g p values ≤ (n + 2) ^ (24664 * (κ + 9) + 20) := by
  obtain ⟨hb, hP⟩ := input_placement values hlen hv hd hg hp hA
  have h := wordBound_le_pow values hlen hv hd hg hp hA hb hP
  simpa only [prefixBound, show 12332 * (κ + 9) + (12332 * (κ + 9) + 5) + 15 =
    24664 * (κ + 9) + 20 by omega] using h

end Cslib.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime
