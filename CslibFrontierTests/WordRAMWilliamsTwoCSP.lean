/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Algorithms.WordRAM.CSP.WilliamsTwoCSP
import Mathlib.Tactic.NormNum

/-!
# Boundary Witnesses and Public-API Client for WordRAM Williams 2-CSP

Kernel-checked examples (`decide`, never `native_decide`) exercising the public API of
`Cslib.Algorithms.WordRAM.CSP` with ordinary module imports (no `import all`):

1. Asymmetric `permitted` tables in row-major `(fst, snd)` order, a self-loop (`fst = snd`), and
   intra-block plus cross-block constraints (`n = 4, d = 2`).
2. Satisfiable and unsatisfiable `n = 3, d = 2` instances spanning all three variable blocks.
3. Edge cases `n = 0`, `d = 0`, and `d = 1` (both satisfiable and unsatisfiable).
4. Client instantiations of `countZeroMod_eq_solCount`, `exec_williamsCountProgram`,
   `uniformComputableInTime_solCount`, `exec_williamsProgram`,
   `uniformDecidableInTime_binaryCSPSAT`, `williamsTime_le`, `williamsTime_le_rpow`, and
   `williamsWidth_le`.
-/

public section

namespace CslibFrontierTests.WordRAMWilliamsTwoCSP

open Cslib.WordRAM
open Cslib.Algorithms.ExactTriangle
open Cslib.Algorithms.WordRAM.CSP

/-! ### 1. Asymmetric row-major table, self-loop, intra-block and cross-block (`n = 4, d = 2`) -/

/-- `n = 4, d = 2` (`blockN1 = 2, blockN2 = 2, blockN3 = 0`):
- `c0`: asymmetric intra-block `(0, 1) ∈ {(0, 1)}` (indicator table `[0, 1, 0, 0]`, not transposed);
- `c1`: self-loop `(2, 2) ∈ {(1, 1)}`;
- `c2`: asymmetric cross-block `(1, 3) ∈ {(1, 0)}`.
Unique solution: `σ = (0, 1, 1, 0)`. -/
def instAsym : BinaryCSP where
  n := 4
  d := 2
  m := 3
  constraints
    | ⟨0, _⟩ => ⟨0, 1, {(0, 1)}⟩
    | ⟨1, _⟩ => ⟨2, 2, {(1, 1)}⟩
    | ⟨2, _⟩ => ⟨1, 3, {(1, 0)}⟩

/-- Swapping the asymmetric pair in `c0` from `(0, 1)` to `(1, 0)` conflicts with `c2`. -/
def instAsymFlipped : BinaryCSP where
  n := 4
  d := 2
  m := 3
  constraints
    | ⟨0, _⟩ => ⟨0, 1, {(1, 0)}⟩
    | ⟨1, _⟩ => ⟨2, 2, {(1, 1)}⟩
    | ⟨2, _⟩ => ⟨1, 3, {(1, 0)}⟩

example : instAsym.encode =
    [4, 2, 3, 0, 1, 0, 1, 0, 0, 2, 2, 0, 0, 0, 1, 1, 3, 0, 0, 1, 0] := by decide

example : instAsymFlipped.encode =
    [4, 2, 3, 0, 1, 0, 0, 1, 0, 2, 2, 0, 0, 0, 1, 1, 3, 0, 0, 1, 0] := by decide

example : instAsym.solCount = 1 := by decide
example : instAsymFlipped.solCount = 0 := by decide

example : instAsym.IsSatisfiable :=
  (instAsym.isSatisfiable_iff_solCount_pos).mpr (by decide)

example : ¬instAsymFlipped.IsSatisfiable := fun h => by
  have hpos : 0 < instAsymFlipped.solCount := (instAsymFlipped.isSatisfiable_iff_solCount_pos).mp h
  revert hpos
  decide

example :
    countZeroMod
      (fun α β : Fin (blockM instAsym.n instAsym.d) => williamsWeight instAsym 0 1 α.val β.val)
      (fun α β : Fin (blockM instAsym.n instAsym.d) => williamsWeight instAsym 1 2 α.val β.val)
      (fun α β : Fin (blockM instAsym.n instAsym.d) => williamsWeight instAsym 0 2 α.val β.val)
      4 = 1 := by
  rw [countZeroMod_eq_solCount instAsym (by decide)]
  decide

/-! ### 2. All three blocks nonempty: satisfiable and unsatisfiable (`n = 3, d = 2`) -/

/-- `n = 3, d = 2` (`blockN1 = blockN2 = blockN3 = 1`): unique solution `(0, 1, 0)`. -/
def inst3Sat : BinaryCSP where
  n := 3
  d := 2
  m := 3
  constraints
    | ⟨0, _⟩ => ⟨0, 1, {(0, 1)}⟩
    | ⟨1, _⟩ => ⟨1, 2, {(1, 0)}⟩
    | ⟨2, _⟩ => ⟨0, 2, {(0, 0)}⟩

/-- Same three cross-block edges, but `(0, 2)` demands `(0, 1)`, making the instance UNSAT. -/
def inst3Unsat : BinaryCSP where
  n := 3
  d := 2
  m := 3
  constraints
    | ⟨0, _⟩ => ⟨0, 1, {(0, 1)}⟩
    | ⟨1, _⟩ => ⟨1, 2, {(1, 0)}⟩
    | ⟨2, _⟩ => ⟨0, 2, {(0, 1)}⟩

example : inst3Sat.solCount = 1 ∧ inst3Unsat.solCount = 0 := by decide

example :
    countZeroMod
      (fun α β : Fin (blockM inst3Sat.n inst3Sat.d) => williamsWeight inst3Sat 0 1 α.val β.val)
      (fun α β : Fin (blockM inst3Sat.n inst3Sat.d) => williamsWeight inst3Sat 1 2 α.val β.val)
      (fun α β : Fin (blockM inst3Sat.n inst3Sat.d) => williamsWeight inst3Sat 0 2 α.val β.val)
      4 = 1 := by decide

example :
    countZeroMod
      (fun α β : Fin (blockM inst3Unsat.n inst3Unsat.d) =>
        williamsWeight inst3Unsat 0 1 α.val β.val)
      (fun α β : Fin (blockM inst3Unsat.n inst3Unsat.d) =>
        williamsWeight inst3Unsat 1 2 α.val β.val)
      (fun α β : Fin (blockM inst3Unsat.n inst3Unsat.d) =>
        williamsWeight inst3Unsat 0 2 α.val β.val)
      4 = 0 := by decide

/-! ### 3. Edge cases: `n = 0`, `d = 0`, and `d = 1` -/

def instN0 : BinaryCSP where
  n := 0
  d := 0
  m := 0
  constraints i := Fin.elim0 i

def instD0 : BinaryCSP where
  n := 1
  d := 0
  m := 0
  constraints i := Fin.elim0 i

def instD1Sat : BinaryCSP where
  n := 3
  d := 1
  m := 1
  constraints _ := ⟨0, 2, {(0, 0)}⟩

def instD1Unsat : BinaryCSP where
  n := 3
  d := 1
  m := 1
  constraints _ := ⟨0, 2, ∅⟩

example : instN0.encode = [0, 0, 0] ∧ instN0.solCount = 1 := by decide
example : instD0.encode = [1, 0, 0] ∧ instD0.solCount = 0 := by decide
example : instD1Sat.solCount = 1 ∧ instD1Unsat.solCount = 0 := by decide

/-! ### 4. Public API client checks for WordRAM programs and bounds -/

/-- `williamsWidth_le` yields an explicit numerical width budget (`≤ 38` bits) on `instAsym`, at
which the raw input fits and `williamsCountProgram` halts with `1` in time bounded by
`williamsTime_le_rpow`. -/
example : williamsWidth instAsym ≤ 38 :=
  (williamsWidth_le instAsym).trans (by decide)

example : InputFits 38 instAsym.encode :=
  (inputFits_williamsWidth instAsym).mono ((williamsWidth_le instAsym).trans (by decide))

example : ∃ t,
    Executes 38 williamsCountProgram (.init instAsym.encode) 1 t ∧
      (t : ℝ) ≤ 840000 * 8 * 4 * (2 : ℝ) ^ ((281 / 300 : ℝ) * 4) := by
  have hW : williamsWidth instAsym ≤ 38 := (williamsWidth_le instAsym).trans (by decide)
  obtain ⟨t, ht, hrun⟩ := exec_williamsCountProgram instAsym hW
  have hcnt : instAsym.solCount = 1 := by decide
  refine ⟨t, hcnt ▸ hrun, ?_⟩
  have h1 : (t : ℝ) ≤ (williamsTime instAsym : ℝ) := by exact_mod_cast ht
  have h2 := williamsTime_le_rpow instAsym (by decide)
  have h3 : 840000 * ((instAsym.n : ℝ) + (instAsym.m : ℝ) + 1) * (instAsym.d : ℝ) ^ 2 *
      (instAsym.d : ℝ) ^ ((281 / 300 : ℝ) * (instAsym.n : ℝ)) =
      840000 * 8 * 4 * (2 : ℝ) ^ ((281 / 300 : ℝ) * 4) := by
    norm_num [instAsym]
  exact h1.trans (h2.trans_eq h3)

/-- On `d = 1, m = 0`, `williamsWidth_le` gives `O(log n)` width and `williamsTime_le` stays linear
in `n`. -/
example (n : ℕ) :
    let I : BinaryCSP := ⟨n, 1, 0, fun i => Fin.elim0 i⟩
    williamsWidth I ≤ 3 * Nat.clog 2 (n + 3) + 18 ∧
      (williamsTime I : ℝ) ≤ 93000 * ((n : ℝ) + 1 + (2 : ℝ) ^ (281 / 100 : ℝ)) := by
  intro I
  refine ⟨?_, ?_⟩
  · simpa [I, Nat.clog_one_right] using williamsWidth_le I
  · have h := williamsTime_le I
    norm_num [I, blockM] at h
    exact h

/-- Edge-case executions of `williamsCountProgram` (`n = 0` returning `1` and `d = 0` returning
`0`). -/
example : ∃ t ≤ williamsTime instN0,
    Executes (williamsWidth instN0) williamsCountProgram (.init instN0.encode) 1 t := by
  simpa [show instN0.solCount = 1 from by decide] using
    exec_williamsCountProgram instN0 le_rfl

example : ∃ t ≤ williamsTime instD0,
    Executes (williamsWidth instD0) williamsCountProgram (.init instD0.encode) 0 t := by
  simpa [show instD0.solCount = 0 from by decide] using
    exec_williamsCountProgram instD0 le_rfl

/-- Decision executions on satisfiable and unsatisfiable 3-block instances, plus
uniform-to-nonuniform composition of the top-level certificates. -/
example : williamsProgram.Answers (williamsWidth inst3Sat) inst3Sat.encode
    inst3Sat.IsSatisfiable (williamsTime inst3Sat) :=
  exec_williamsProgram inst3Sat le_rfl

example : williamsProgram.Answers (williamsWidth inst3Unsat) inst3Unsat.encode
    inst3Unsat.IsSatisfiable (williamsTime inst3Unsat) :=
  exec_williamsProgram inst3Unsat le_rfl

example :
    ComputableInTime .standard BinaryCSP.solCount
      (fun _ => BinaryCSP.encode) (fun I _ => williamsTime I)
      (fun I w => williamsWidth I ≤ w) :=
  uniformComputableInTime_solCount.computableInTime

example :
    DecidableInTime .standard BinaryCSPSAT
      (fun _ => BinaryCSP.encode) (fun I _ => williamsTime I)
      (fun I w => williamsWidth I ≤ w) :=
  uniformDecidableInTime_binaryCSPSAT.decidableInTime

end CslibFrontierTests.WordRAMWilliamsTwoCSP
