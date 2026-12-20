/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.ParameterSelecting.Program
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.PrimeSelection.Exec
public import CslibFrontier.Algorithms.WordRAM.ExactTriangle.CallableFixedPrime.Input
import CslibFrontier.Computability.WordRAM.Admission
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Foundations.Data.List.GetD

/-!
# Complete parameter-selecting native caller execution

Composes prime selection (`exec_selectPrime`), the selected-prime fast branch (`exec_fast`),
original-input numerical admission (`envelope`, `executionWidth`), and the two-branch component
charge ledger (`stageBudget`, `timeBound`) into the complete caller execution theorem (`exec_at`).

Only original `n, F`, pointers/workspace, and canonical signed matrix words are premises; the
program computes parameters, selects its prime, executes the fast or exhaustive branch, and
restores registers 0–5.

## Main definitions

* `ParameterSelecting.envelope`, `ParameterSelecting.executionWidth`: common original-input
  numerical envelope and positive execution width threshold for both branches.
* `ParameterSelecting.stageBudget`, `ParameterSelecting.timeBound`,
  `ParameterSelecting.workspaceEnd`: branch-dispatched instruction budgets and workspace frame.

## Main results

* `ParameterSelecting.exec_selectPrime`, `ParameterSelecting.exec_fast`: prime-selection and
  fast-branch execution rules.
* `ParameterSelecting.envelope_fits`, `ParameterSelecting.counter_magnitude_fits`,
  `ParameterSelecting.counter_address_fits`: admission lemmas derived from `executionWidth`.
* `ParameterSelecting.timeBound_fast`, `ParameterSelecting.timeBound_slow`: fast- and slow-branch
  instruction charge formulas.
* `ParameterSelecting.exec_at`: complete parameter-selecting caller execution on original arrays.
-/

public section

namespace Cslib.Algorithms.WordRAM.ExactTriangle.ParameterSelecting

open Cslib.WordRAM Cslib.Matrix Cslib.Algorithms.ExactTriangle

/-- Execute actual counting-based selection and retain all saved original/parameter registers. -/
theorem exec_selectPrime {w W n D b ap bp cp F : ℕ} (x : Data 640) (u v z : ℕ → ℤ)
    (hD : 16 ≤ D) (hn : x.regs (selectorBank PrimeSelection.Reg.side) = n)
    (hd : x.regs (selectorBank PrimeSelection.Reg.window) = D)
    (ha : x.regs (selectorBank PrimeSelection.Reg.inputAB) = ap)
    (hb : x.regs (selectorBank PrimeSelection.Reg.inputBC) = bp)
    (hc : x.regs (selectorBank PrimeSelection.Reg.inputAC) = cp)
    (hs : x.regs (selectorBank PrimeSelection.Reg.scratch) = b)
    (haEnd : ap + n * n ≤ b) (hbEnd : bp + n * n ≤ b) (hcEnd : cp + n * n ≤ b)
    (hu : ∀ i < n * n, (u i).natAbs ≤ F)
    (hv : ∀ i < n * n, (v i).natAbs ≤ F)
    (hz : ∀ i < n * n, (z i).natAbs ≤ F)
    (hinU : ∀ i < n * n, x.mem (ap + i) = Signed.encode (u i))
    (hinV : ∀ i < n * n, x.mem (bp + i) = Signed.encode (v i))
    (hinZ : ∀ i < n * n, x.mem (cp + i) = Signed.encode (z i))
    (hmag : GenericRAM.Signed.Fits w
      (CountPrime.magnitudeBudget (Nat.sqrt D) (Nat.clog 2 n) F : ℤ))
    (hw : Fits (w + 2) (CountPrime.addressBudget n (Nat.sqrt D) (Nat.clog 2 n) b ap bp cp))
    (hwidth : w + 2 ≤ W) (hctrl : Fits W (4 * (D + 2) * (D + 2) + 4)) :
    ∃ y, ExecWithin W selectPrime x y (PrimeSelection.timeBound n D) ∧
      IsSelectedPrime (fun i j : Fin n => u (i.val * n + j.val))
        (fun i j => v (i.val * n + j.val)) (fun i j => z (i.val * n + j.val)) D
        (y.regs (selectorBank PrimeSelection.Reg.best)) ∧
      y.regs (selectorBank PrimeSelection.Reg.bestCount) = countZeroMod
        (fun i j : Fin n => u (i.val * n + j.val))
        (fun i j => v (i.val * n + j.val)) (fun i j => z (i.val * n + j.val))
        (y.regs (selectorBank PrimeSelection.Reg.best)) ∧
      (∀ q, q < b ∨ CountPrime.memoryEnd n (Nat.sqrt D) (Nat.clog 2 n) b ≤ q →
        y.mem q = x.mem q) ∧
      ∀ j : Fin 640, 143 ≤ j.val → y.regs j = x.regs j := by
  obtain ⟨y, hy, ⟨_, hp, hcount, frame, regs⟩, outside⟩ :=
    ExecWithin.rename_post selectorBank_injective (PrimeSelection.exec (x.comap selectorBank)
      u v z hD hn hd ha hb hc hs haEnd hbEnd hcEnd hu hv hz hinU hinV hinZ hmag hw hwidth hctrl)
  refine ⟨y, hy, hp, hcount, frame, fun j hj => ?_⟩
  by_cases hlt : j.val < 160
  · exact (Fin.ext rfl : selectorBank ⟨j.val, hlt⟩ = j) ▸ regs ⟨j.val, hlt⟩ (Or.inr hj)
  · exact outside j fun i hi => hlt (congrArg Fin.val hi ▸ i.isLt)

section

open Cslib.Algorithms.MatrixMultiplication.Schonhage

private theorem window_le {n d g p q T : ℕ} (h : p ≤ q) :
    CallableFixedPrime.windowSize n d g p T ≤ CallableFixedPrime.windowSize n d g q T := by
  unfold CallableFixedPrime.windowSize CallableFixedPrime.sourceWidth
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
    (Nat.clog_mono_right 2 (by omega)))

private theorem original_bound {n F : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ F)
    (q : ℕ) (hq : q < 3 * (n * n)) : (values.getD q 0).natAbs ≤ F :=
  hv (values.getD q 0) (List.getD_mem 0 (by omega))

/-- Concrete selection followed by the complete concrete solver, with both verdict directions.
Parameter postconditions here are established by the real preceding parameter execution; none
is a runtime certificate or a hypothesis about an unspecified algorithm. -/
theorem exec_fast {w W n F b : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ F)
    (hblocks : 0 < ParameterChoice.blocks n)
    (x : Data 640) (xn : x.regs CallableFixedPrime.Reg.n = n)
    (xd : x.regs (parameterBank DyadicParameters.Reg.window) = D (ParameterChoice.level n))
    (xg : x.regs (parameterBank DyadicParameters.Reg.groups) = ParameterChoice.groups n)
    (xb : x.regs CallableFixedPrime.Reg.base = b)
    (hab : x.regs CallableFixedPrime.Reg.ab + n * n ≤ b)
    (hbc : x.regs CallableFixedPrime.Reg.bc + n * n ≤ b)
    (hac : x.regs CallableFixedPrime.Reg.ac + n * n ≤ b)
    (vab : ∀ q < n * n, x.mem (x.regs CallableFixedPrime.Reg.ab + q) =
      Signed.encode (values.getD q 0))
    (vbc : ∀ q < n * n, x.mem (x.regs CallableFixedPrime.Reg.bc + q) =
      Signed.encode (values.getD (n * n + q) 0))
    (vac : ∀ q < n * n, x.mem (x.regs CallableFixedPrime.Reg.ac + q) =
      Signed.encode (values.getD (2 * (n * n) + q) 0))
    (hmag : GenericRAM.Signed.Fits w (CountPrime.magnitudeBudget
      (Nat.sqrt (D (ParameterChoice.level n))) (Nat.clog 2 n) F : ℤ))
    (haddr : Fits (w + 2) (CountPrime.addressBudget n
      (Nat.sqrt (D (ParameterChoice.level n))) (Nat.clog 2 n) b
      (x.regs CallableFixedPrime.Reg.ab) (x.regs CallableFixedPrime.Reg.bc)
      (x.regs CallableFixedPrime.Reg.ac)))
    (hwidth : w + 2 ≤ W)
    (hctrl : Fits W (4 * (D (ParameterChoice.level n) + 2) *
      (D (ParameterChoice.level n) + 2) + 4))
    (hfit : Fits W (b + 4 * CallableFixedPrime.windowSize n (D (ParameterChoice.level n))
      (ParameterChoice.groups n) (Nat.sqrt (D (ParameterChoice.level n)))
      (CallableFixedPrime.rawTotal n values) + 1024)) :
    let V := fun q => values.getD q 0
    let A := fun i j : Fin n => V (pairIndex (i, j))
    let B := fun i j : Fin n => V (n * n + pairIndex (i, j))
    let C := fun i j : Fin n => V (2 * (n * n) + pairIndex (i, j))
    let hn : 0 < n := hblocks.trans_le
      ((ParameterChoice.blocks_le_log n).trans (Nat.log_le_self 2 n))
    ∃ (p : ℕ) (a : Data 64), IsSelectedPrime A B C (D (ParameterChoice.level n)) p ∧
      Instances.Output n (D (ParameterChoice.level n)) (ParameterChoice.groups n) p V
        (.init (PreparationInput.input n (D (ParameterChoice.level n))
          (ParameterChoice.groups n) p values)) a ∧
      ∃ y, ExecWithin W fast x y
          (8 + PrimeSelection.timeBound n (D (ParameterChoice.level n)) + 1 +
            CallableFixedPrime.timeBound (m := ParameterChoice.level n) hn
              (ParameterChoice.groups n) p values a.mem) ∧
        (y.regs CallableFixedPrime.Reg.found = 0 ∨ y.regs CallableFixedPrime.Reg.found = 1) ∧
        (y.regs CallableFixedPrime.Reg.found = 1 ↔ HasZeroTriangle A B C) ∧
        y.regs CallableFixedPrime.Reg.scans ≤ falsePositiveCount A B C p +
          y.regs CallableFixedPrime.Reg.found ∧
        (∀ q, q < b ∨ max
          (CountPrime.memoryEnd n (Nat.sqrt (D (ParameterChoice.level n))) (Nat.clog 2 n) b)
          (b + CallableFixedPrime.windowSize n (D (ParameterChoice.level n))
            (ParameterChoice.groups n) (Nat.sqrt (D (ParameterChoice.level n)))
            (CallableFixedPrime.rawTotal n values)) ≤ q → y.mem q = x.mem q) ∧
        ∀ j : Fin 640, (143 ≤ j.val ∧ j.val < 160) ∨ j = CallableFixedPrime.Reg.n ∨
          (604 ≤ j.val ∧ j.val ≤ 607) → y.regs j = x.regs j := by
  have hn : 0 < n := hblocks.trans_le
    ((ParameterChoice.blocks_le_log n).trans (Nat.log_le_self 2 n))
  have hD : 16 ≤ D (ParameterChoice.level n) := ParameterChoice.window_ge_sixteen hblocks
  have hN : D (ParameterChoice.level n) ^ 18 ≤ n := ParameterChoice.geometry hn
  have hg : 1 ≤ ParameterChoice.groups n := ParameterChoice.groups_pos n
  obtain ⟨s, hs, sm, sd, sg, sn, sw, sa, sb, sc, sf, sr⟩ := exec_selectArguments (W := W) x
  obtain ⟨r, hr, hprime, hcount, rframe, rr⟩ := exec_selectPrime s
    (fun q => values.getD q 0) (fun q => values.getD (n * n + q) 0)
    (fun q => values.getD (2 * (n * n) + q) 0)
    hD (sn.trans xn) (sw.trans xd) sa sb sc (sf.trans xb) hab hbc hac
    (fun q hq => original_bound values hlen hv q (by omega))
    (fun q hq => original_bound values hlen hv (n * n + q) (by omega))
    (fun q hq => original_bound values hlen hv (2 * (n * n) + q) (by omega))
    (fun q hq => (congrFun sm _).trans (vab q hq))
    (fun q hq => (congrFun sm _).trans (vbc q hq))
    (fun q hq => (congrFun sm _).trans (vac q hq)) hmag haddr hwidth hctrl
  let p := r.regs (selectorBank PrimeSelection.Reg.best)
  have hp : p ∈ Cslib.ForMathlib.Nat.sqrtPrimeWindow (D (ParameterChoice.level n)) := hprime.1
  have hcap : p ≤ Nat.sqrt (D (ParameterChoice.level n)) := Nat.le_sqrt.mpr
    (by simpa only [pow_two] using (Cslib.ForMathlib.Nat.mem_sqrtPrimeWindow_iff_sq.mp hp).2.2.le)
  let q := r.set CallableFixedPrime.Reg.prime p
  have qkeep (j : Fin 640) (hj : 143 ≤ j.val := by decide)
      (hdj : j ≠ CallableFixedPrime.Reg.dimension := by decide)
      (hgj : j ≠ CallableFixedPrime.Reg.groups := by decide)
      (hpj : j ≠ CallableFixedPrime.Reg.prime := by decide) : q.regs j = x.regs j :=
    (Function.update_of_ne hpj _ _).trans ((rr j hj).trans (sr j hj hdj hgj))
  have qn : q.regs CallableFixedPrime.Reg.n = n := by regs_frame
  have qd : q.regs CallableFixedPrime.Reg.dimension = D (ParameterChoice.level n) := by regs_frame
  have qg : q.regs CallableFixedPrime.Reg.groups = ParameterChoice.groups n := by regs_frame
  have qb : q.regs CallableFixedPrime.Reg.base = b := by regs_frame
  have qa : q.regs CallableFixedPrime.Reg.ab = x.regs CallableFixedPrime.Reg.ab := qkeep _
  have qB : q.regs CallableFixedPrime.Reg.bc = x.regs CallableFixedPrime.Reg.bc := qkeep _
  have qc : q.regs CallableFixedPrime.Reg.ac = x.regs CallableFixedPrime.Reg.ac := qkeep _
  have same (u : ℕ) (hu : u < b) : q.mem u = x.mem u := (rframe u (Or.inl hu)).trans (congrFun sm u)
  have hm := window_le (n := n) (d := D (ParameterChoice.level n))
    (g := ParameterChoice.groups n) (T := CallableFixedPrime.rawTotal n values) hcap
  obtain ⟨a, hout, y, hy, yf, ys, yiff, yw, yframe, yr⟩ :=
    CallableFixedPrime.exec_at (m := ParameterChoice.level n) values hlen hD hg hp hN
      q qn qd qg rfl qb (by simpa only [qa] using hab)
      (by simpa only [qB] using hbc) (by simpa only [qc] using hac)
      (fun u hu => by rw [qa]; exact (same _ (by omega)).trans (vab u hu))
      (fun u hu => by rw [qB]; exact (same _ (by omega)).trans (vbc u hu))
      (fun u hu => by rw [qc]; exact (same _ (by omega)).trans (vac u hu))
      (hfit.of_le (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hm) b) 1024))
  refine ⟨p, a, hprime, hout, y, ?_, yf, yiff, ys, ?_, ?_⟩
  · exact (hs.seq (hr.seq (ExecWithin.copy.seq hy))).mono (le_of_eq (by ring))
  · intro u hu
    refine (yframe u ?_).trans ((rframe u ?_).trans (congrFun sm u))
    · exact hu.imp_right fun h => (Nat.add_le_add_left hm b).trans ((le_max_right _ _).trans h)
    · exact hu.imp_right (le_max_left _ _).trans
  · intro j hj
    have hj' : (143 ≤ j.val ∧ j.val < 160) ∨ j.val = 600 ∨ (604 ≤ j.val ∧ j.val ≤ 607) :=
      hj.imp_right (Or.imp_left (congrArg Fin.val))
    have hne (i : Fin 640) (hi : 601 ≤ i.val ∧ i.val ≤ 603) : j ≠ i :=
      Fin.ne_of_val_ne (by omega)
    exact (yr j (by omega)).trans (qkeep j (by omega) (hne _ (by decide))
      (hne _ (by decide)) (hne _ (by decide)))

end

/-- Common original-input numerical envelope for both actual execution branches. -/
@[expose] def envelope (n F b ap bp cp : ℕ) (values : List ℤ) : ℕ :=
  let d := ParameterChoice.window n
  let g := ParameterChoice.groups n
  let cap := Nat.sqrt d
  b + 4 * CallableFixedPrime.windowSize n d g cap (CallableFixedPrime.rawTotal n values) + 1024 +
    CountPrime.addressBudget n cap (Nat.clog 2 n) b ap bp cp +
    CountPrime.magnitudeBudget cap (Nat.clog 2 n) F +
    (4 * (d + 2) * (d + 2) + 4) + DyadicParameters.wordBudget n +
    (b + n * (n * n) + 6 * F + 10) + 1

/-- Positive original-input execution threshold, independent of old unused words. -/
@[expose] def executionWidth (n F b ap bp cp : ℕ) (values : List ℤ) : ℕ :=
  Nat.clog 2 (envelope n F b ap bp cp values) + 3

/-- The composed execution threshold is positive even for empty original matrices. -/
theorem executionWidth_pos (n F b ap bp cp : ℕ) (values : List ℤ) :
    0 < executionWidth n F b ap bp cp values := by unfold executionWidth; omega

/-- Every larger physical width contains the entire original-input numerical envelope. -/
theorem envelope_fits {W n F b ap bp cp : ℕ} (values : List ℤ)
    (hW : executionWidth n F b ap bp cp values ≤ W) : Fits W (envelope n F b ap bp cp values) := by
  exact fits_of_clog_lt (by unfold executionWidth at hW; omega)

/-- Existing signed counter arithmetic fits from the original-input envelope alone. -/
theorem counter_magnitude_fits {n F b ap bp cp : ℕ} (values : List ℤ) :
    GenericRAM.Signed.Fits (Nat.clog 2 (envelope n F b ap bp cp values) + 1)
      (CountPrime.magnitudeBudget (Nat.sqrt (ParameterChoice.window n))
        (Nat.clog 2 n) F : ℤ) := by
  have hle : CountPrime.magnitudeBudget (Nat.sqrt (ParameterChoice.window n)) (Nat.clog 2 n) F <
      envelope n F b ap bp cp values := by dsimp only [envelope]; omega
  have hp : _ < 2 ^ Nat.clog 2 (envelope n F b ap bp cp values) :=
    fits_of_lt_clog_le hle (le_refl _)
  refine ⟨by omega, ?_, ?_⟩
  · simp only [Nat.add_sub_cancel]
    exact (neg_nonpos.mpr (by positivity)).trans (Int.natCast_nonneg _)
  · simp only [Nat.add_sub_cancel]
    exact_mod_cast hp

/-- Actual counter addresses fit at the two-bit extension used by native signed kernels. -/
theorem counter_address_fits {n F b ap bp cp : ℕ} (values : List ℤ) :
    Fits (Nat.clog 2 (envelope n F b ap bp cp values) + 1 + 2)
      (CountPrime.addressBudget n (Nat.sqrt (ParameterChoice.window n)) (Nat.clog 2 n)
        b ap bp cp) := by
  exact (envelope_fits (n := n) (F := F) (b := b) (ap := ap) (bp := bp) (cp := cp)
    values (by unfold executionWidth; omega)).of_le (by dsimp only [envelope]; omega)

/-- Every native parameter logarithm, power, counter and fixed constant fits. -/
theorem parameter_fits {W n F b ap bp cp : ℕ} (values : List ℤ)
    (hW : executionWidth n F b ap bp cp values ≤ W) : Fits W (DyadicParameters.wordBudget n) :=
  (envelope_fits values hW).of_le (by dsimp only [envelope]; omega)

/-- Selector square tests fit without a supplied prime or intermediate counter bound. -/
theorem controller_fits {W n F b ap bp cp : ℕ} (values : List ℤ)
    (hW : executionWidth n F b ap bp cp values ≤ W) :
    Fits W (4 * (ParameterChoice.window n + 2) * (ParameterChoice.window n + 2) + 4) :=
  (envelope_fits values hW).of_le (by dsimp only [envelope]; omega)

/-- The maximum candidate window admits the real fixed-prime adaptation and computed modulus. -/
theorem callable_fits {W n F b ap bp cp : ℕ} (values : List ℤ)
    (hW : executionWidth n F b ap bp cp values ≤ W) :
    Fits W (b + 4 * CallableFixedPrime.windowSize n (ParameterChoice.window n)
      (ParameterChoice.groups n) (Nat.sqrt (ParameterChoice.window n))
      (CallableFixedPrime.rawTotal n values) + 1024) :=
  (envelope_fits values hW).of_le (by dsimp only [envelope]; omega)

/-- The real exhaustive branch is admitted from original dimension, magnitude and source end. -/
theorem slow_fits {W n F b ap bp cp : ℕ} (values : List ℤ)
    (hW : executionWidth n F b ap bp cp values ≤ W) :
    Fits W (b + n * (n * n) + 6 * F + 10) :=
  (envelope_fits values hW).of_le (by dsimp only [envelope]; omega)

/-- Stage charge for the computed regime, including real argument/return delivery. -/
@[expose] noncomputable def stageBudget (n p : ℕ) (values : List ℤ) (mem : ℕ → ℕ) : ℕ :=
  if h : 0 < ParameterChoice.blocks n then
    8 + PrimeSelection.timeBound n (ParameterChoice.window n) + 1 +
      CallableFixedPrime.timeBound (m := ParameterChoice.level n)
        (h.trans_le ((ParameterChoice.blocks_le_log n).trans (Nat.log_le_self 2 n)))
        (ParameterChoice.groups n) p values mem
  else 39 * (n * (n * n)) + 16

/-- Complete structured caller charge before halt: save8, actual parameters, stage,
conservative two-instruction dispatch and restore/return7. -/
@[expose] noncomputable def timeBound (n p : ℕ) (values : List ℤ) (mem : ℕ → ℕ) : ℕ :=
  8 + (DyadicParameters.timeBound n + ((stageBudget n p values mem + 2) + 7))

/-- The actual fast caller overhead beyond the unchanged three component charges is26. -/
theorem timeBound_fast {n p : ℕ} (values : List ℤ) (mem : ℕ → ℕ)
    (hf : 0 < ParameterChoice.blocks n) :
    timeBound n p values mem =
      DyadicParameters.timeBound n + PrimeSelection.timeBound n (ParameterChoice.window n) +
        CallableFixedPrime.timeBound (m := ParameterChoice.level n)
          (hf.trans_le ((ParameterChoice.blocks_le_log n).trans (Nat.log_le_self 2 n)))
          (ParameterChoice.groups n) p values mem + 26 := by
  simp only [timeBound, stageBudget, dite_eq_left hf]
  omega

/-- The real exhaustive branch includes all saving, delivery, return and dispatch work. -/
theorem timeBound_slow {n p : ℕ} (values : List ℤ) (mem : ℕ → ℕ)
    (hf : ¬0 < ParameterChoice.blocks n) :
    timeBound n p values mem = DyadicParameters.timeBound n + 39 * (n * (n * n)) + 33 := by
  simp only [timeBound, stageBudget, dite_eq_right hf]
  omega

/-- A common workspace frame containing both real selection and selected-prime solver writes. -/
@[expose] def workspaceEnd (n b : ℕ) (values : List ℤ) : ℕ :=
  max (CountPrime.memoryEnd n (Nat.sqrt (ParameterChoice.window n)) (Nat.clog 2 n) b)
    (b + CallableFixedPrime.windowSize n (ParameterChoice.window n) (ParameterChoice.groups n)
      (Nat.sqrt (ParameterChoice.window n)) (CallableFixedPrime.rawTotal n values))

/-- Actual complete ET caller on original arrays. The selected prime and source-reference
memory are derived witnesses of real calls, never algorithm inputs or assumed contracts. -/
theorem exec_at {W n F ap bp cp b : ℕ} (values : List ℤ)
    (hlen : values.length = 3 * (n * n)) (hv : ∀ z ∈ values, z.natAbs ≤ F)
    (x : Data 640) (xn : x.regs Reg.side = n) (xF : x.regs Reg.bound = F)
    (xap : x.regs Reg.ab = ap) (xbp : x.regs Reg.bc = bp)
    (xcp : x.regs Reg.ac = cp) (xb : x.regs Reg.free = b)
    (hab : ap + n * n ≤ b) (hbc : bp + n * n ≤ b) (hac : cp + n * n ≤ b)
    (vab : ∀ q < n * n, x.mem (ap + q) = Signed.encode (values.getD q 0))
    (vbc : ∀ q < n * n, x.mem (bp + q) = Signed.encode (values.getD (n * n + q) 0))
    (vac : ∀ q < n * n, x.mem (cp + q) = Signed.encode (values.getD (2 * (n * n) + q) 0))
    (hW : executionWidth n F b ap bp cp values ≤ W) :
    let V := fun q => values.getD q 0
    let A := fun i j : Fin n => V (pairIndex (i, j))
    let B := fun i j : Fin n => V (n * n + pairIndex (i, j))
    let C := fun i j : Fin n => V (2 * (n * n) + pairIndex (i, j))
    ∃ (p : ℕ) (mem : ℕ → ℕ) (y : Data 640),
      ExecWithin W program x y (timeBound n p values mem) ∧
      (y.regs Reg.result = 0 ∨ y.regs Reg.result = 1) ∧
      (y.regs Reg.result = 1 ↔ HasZeroTriangle A B C) ∧
      (0 < ParameterChoice.blocks n → IsSelectedPrime A B C (ParameterChoice.window n) p) ∧
      (¬0 < ParameterChoice.blocks n → p = 0) ∧
      (∀ q, q < b ∨ workspaceEnd n b values ≤ q → y.mem q = x.mem q) ∧
      y.regs Reg.side = n ∧ y.regs Reg.bound = F ∧ y.regs Reg.ab = ap ∧
      y.regs Reg.bc = bp ∧ y.regs Reg.ac = cp ∧ y.regs Reg.free = b := by
  let V := fun q => values.getD q 0
  let A := fun i j : Fin n => V (pairIndex (i, j))
  let B := fun i j : Fin n => V (n * n + pairIndex (i, j))
  let C := fun i j : Fin n => V (2 * (n * n) + pairIndex (i, j))
  obtain ⟨s, hs, sm, sF, sn, sa, sb, sc, sf, spn, sp, _⟩ := exec_save x
    ((envelope_fits values hW).of_le (Nat.zero_le _))
  obtain ⟨a, ha, an, ablocks, al, ad, ag, aL, aflag, am, ar⟩ := exec_parameters s
    (spn.trans xn) (parameter_fits values hW)
  obtain ⟨aF, aN, aAB, aBC, aAC, aBase, aPrime⟩ :
      a.regs Reg.savedBound = F ∧ a.regs CallableFixedPrime.Reg.n = n ∧
      a.regs CallableFixedPrime.Reg.ab = ap ∧ a.regs CallableFixedPrime.Reg.bc = bp ∧
      a.regs CallableFixedPrime.Reg.ac = cp ∧ a.regs CallableFixedPrime.Reg.base = b ∧
      a.regs CallableFixedPrime.Reg.prime = 0 := by clear hs ha; regs_frame
  have aMem : a.mem = x.mem := am.trans sm
  let cond := Cond.lt CallableFixedPrime.Reg.prime (parameterBank DyadicParameters.Reg.fast)
  obtain ⟨p, mem, r, he, hbool, hiff, hprime, hzero, hframe, hregs⟩ :
      ∃ (p : ℕ) (mem : ℕ → ℕ) (r : Data 640),
        ExecWithin W (.branch cond fast slow) a r (stageBudget n p values mem + 2) ∧
        (r.regs CallableFixedPrime.Reg.found = 0 ∨ r.regs CallableFixedPrime.Reg.found = 1) ∧
        (r.regs CallableFixedPrime.Reg.found = 1 ↔ HasZeroTriangle A B C) ∧
        (0 < ParameterChoice.blocks n → IsSelectedPrime A B C (ParameterChoice.window n) p) ∧
        (¬0 < ParameterChoice.blocks n → p = 0) ∧
        (∀ q, q < b ∨ workspaceEnd n b values ≤ q → r.mem q = a.mem q) ∧
        ∀ j : Fin 640, (143 ≤ j.val ∧ j.val < 160) ∨
          j = CallableFixedPrime.Reg.n ∨ (604 ≤ j.val ∧ j.val ≤ 607) → r.regs j = a.regs j := by
    by_cases hfast : 0 < ParameterChoice.blocks n
    · obtain ⟨p, reference, hp, hout, r, hr, rf, riff, rs, frame, regs⟩ := exec_fast values hlen hv
        hfast a aN ad ag aBase (aAB ▸ hab) (aBC ▸ hbc) (aAC ▸ hac)
        (fun q hq => by rw [aAB, aMem]; exact vab q hq)
        (fun q hq => by rw [aBC, aMem]; exact vbc q hq)
        (fun q hq => by rw [aAC, aMem]; exact vac q hq)
        (counter_magnitude_fits (n := n) (F := F) (b := b) (ap := ap) (bp := bp) (cp := cp) values)
        (by simpa only [aAB, aBC, aAC, ParameterChoice.window,
          Cslib.Algorithms.MatrixMultiplication.Schonhage.D] using
          counter_address_fits (n := n) (F := F) (b := b) (ap := ap) (bp := bp) (cp := cp) values)
        (by simpa only [executionWidth, Nat.add_assoc] using hW)
        (controller_fits values hW) (callable_fits values hW)
      have hstage : ExecWithin W fast a r (stageBudget n p values reference.mem) := by
        simpa only [stageBudget, dite_eq_left hfast, ParameterChoice.window,
          Cslib.Algorithms.MatrixMultiplication.Schonhage.D] using hr
      refine ⟨p, reference.mem, r, (ExecWithin.branch_pos ?_ hstage).mono (by omega), rf, riff,
        fun _ => hp, fun h => False.elim (h hfast), frame, regs⟩
      simpa only [cond, Cond.holds_lt, aPrime, aflag, ite_eq_left hfast] using (by decide : 0 < 1)
    · have abs_bound (q : ℕ) (hq : q < 3 * (n * n)) : |V q| ≤ (F : ℤ) := by
        simpa only [Int.natCast_natAbs] using
          (Int.ofNat_le.mpr (hv (values.getD q 0) (List.getD_mem 0 (by omega))))
      obtain ⟨r, hr, rf, riff, rm, regs⟩ := exec_slow a A B C aN (aAB ▸ hab) (aBC ▸ hbc)
        (aAC ▸ hac) (slow_fits values hW)
        (fun i j => by
          rw [aAB, aMem]
          simpa only [A, V, pairIndex, Nat.add_assoc] using vab _ (pairIndex_lt (i, j)))
        (fun i j => by
          rw [aBC, aMem]
          simpa only [B, V, pairIndex, Nat.add_assoc] using vbc _ (pairIndex_lt (i, j)))
        (fun i j => by
          rw [aAC, aMem]
          simpa only [C, V, pairIndex, Nat.add_assoc] using vac _ (pairIndex_lt (i, j)))
        (fun i j => abs_bound _ (by have := pairIndex_lt (i, j); omega))
        (fun i j => abs_bound _ (by have := pairIndex_lt (i, j); omega))
        (fun i j => abs_bound _ (by have := pairIndex_lt (i, j); omega))
      have hc : ¬cond.Holds a := by
        simp only [cond, Cond.holds_lt, aPrime, aflag, ite_eq_right hfast, lt_self_iff_false,
          not_false_eq_true]
      have hstage : ExecWithin W slow a r (stageBudget n 0 values (fun _ => 0)) := by
        simpa only [stageBudget, dite_eq_right hfast] using hr
      refine ⟨0, fun _ => 0, r, ExecWithin.branch_neg hc hstage, by omega, riff,
        fun h => False.elim (hfast h), fun _ => rfl, fun q _ => congrFun rm q,
        fun j hj => regs j ?_ ?_⟩
      · rcases hj with h | rfl | h <;> first | omega | decide
      · rintro rfl; exact absurd hj (by decide)
  obtain ⟨y, hy, ym, yn, yF, ya, yb, yc, yf, yo, _⟩ := exec_restore (W := W) r
  exact ⟨p, mem, y, hs.seq (ha.seq (he.seq hy)), yo ▸ hbool, yo ▸ hiff, hprime, hzero,
    fun q hq => (congrFun ym q).trans ((hframe q hq).trans (congrFun aMem q)),
    by clear hs ha he hy; regs_frame⟩

end Cslib.Algorithms.WordRAM.ExactTriangle.ParameterSelecting
