/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

import CslibFrontier.Computability.Complexity.Classes.RangeAvoidance.HardTruthTable

/-! Concrete clients for `ComputedByCircuitOfSize`, `HardTruthTable`, and `HardTruthTableSearch`. -/

namespace CslibFrontierTests.HardTruthTable

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM

/-! ### Small-length semantics and MCSP bridge -/

/-- A `0`-gate circuit on `2` inputs outputting wire `0` computes `[false, true, false, true]`. -/
example : ComputedByCircuitOfSize [false, true, false, true] 0 := by
  refine ⟨⟨Program.empty, ![Wire.input ⟨0, by decide⟩]⟩, le_rfl, fun i => ?_⟩
  fin_cases i <;> decide

/-- No `0`-gate circuit on `2` inputs can compute the constant-false truth table
`[false, false, false, false]`, because every input wire evaluates to `true` on some index. -/
example : ¬ComputedByCircuitOfSize [false, false, false, false] 0 := by
  rintro ⟨c, hsize, heval⟩
  have h0 : c.size = 0 := Nat.le_zero.mp hsize
  rcases c with ⟨p, out⟩
  dsimp only [Circuit.size] at h0
  subst h0
  cases p
  rcases h : out 0 with ⟨k, hk⟩ | g
  · have hk2 : k = 0 ∨ k = 1 := by
      have : Nat.clog 2 [false, false, false, false].length = 2 := by decide
      omega
    rcases hk2 with rfl | rfl
    · have h1 := heval ⟨1, by decide⟩
      simp only [Circuit.eval, Function.comp_apply, h, Program.trace, Wire.elim,
        BitString.indexBits, BitString.equivFin_symm_apply] at h1
      exact absurd h1 (by decide)
    · have h2 := heval ⟨2, by decide⟩
      simp only [Circuit.eval, Function.comp_apply, h, Program.trace, Wire.elim,
        BitString.indexBits, BitString.equivFin_symm_apply] at h2
      exact absurd h2 (by decide)
  · exact Fin.elim0 g

/-- At `N = 2`, the Korten threshold is `2 / (2 * 1) = 1`, and every `2`-bit string is computed by
a `1`-gate De Morgan circuit, illustrating why `HardTruthTableSearch` admits `256 ≤ N`. -/
example : ¬∃ x, HardTruthTable 2 x := by
  rintro ⟨x, hlen, hnot⟩
  rcases List.length_eq_two.mp hlen with ⟨a, b, rfl⟩
  apply hnot
  have hthr : hardTruthTableThreshold 2 = 1 := by decide
  rw [hthr]
  cases a <;> cases b
  · refine ⟨⟨Program.empty.gate ⟨Op.const false, Fin.elim0⟩, ![Wire.gate 0]⟩, le_rfl, fun i => ?_⟩
    fin_cases i <;> decide
  · refine ⟨⟨Program.empty, ![Wire.input ⟨0, by decide⟩]⟩, by decide, fun i => ?_⟩
    fin_cases i <;> decide
  · refine ⟨⟨Program.empty.gate ⟨Op.not, ![Wire.input ⟨0, by decide⟩]⟩, ![Wire.gate 0]⟩, le_rfl,
      fun i => ?_⟩
    fin_cases i <;> decide
  · refine ⟨⟨Program.empty.gate ⟨Op.const true, Fin.elim0⟩, ![Wire.gate 0]⟩, le_rfl, fun i => ?_⟩
    fin_cases i <;> decide

/-- On powers of `2`, `ComputedByCircuitOfSize` specializes identically to `Cslib.MCSP`. -/
example (f : BooleanFunction 3) (s : ℕ) :
    ComputedByCircuitOfSize (List.ofFn (MCSP.truthTable 3 f)) s ↔
      ⟨3, MCSP.truthTable 3 f, s⟩ ∈ MCSP :=
  computedByCircuitOfSize_truthTable_iff f

/-- At `N = 272`, the rounded integer threshold is `17` (strictly exceeding `⌊272 / (2 log₂ 272)⌋ =
16`), and every `HardTruthTableSearch` witness satisfies Korten's exact real-logarithm cutoff over
the constant-free `{∧, ∨, ¬}` basis. -/
example : hardTruthTableThreshold 272 = 17 := by decide

example (N : HardTruthTableInstance) (x : List Bool) (hx : HardTruthTableSearch N x) :
    ¬∃ c : Circuit DeMorgan.signature (Nat.clog 2 x.length) 1,
      (c.size : ℝ) ≤ (N.val : ℝ) / (2 * Real.logb 2 (N.val : ℝ)) ∧
      ∀ i : Fin x.length,
        c.eval DeMorgan.interpretation (BitString.indexBits i) 0 = x[i.val] :=
  HardTruthTable.not_exists_deMorganCircuit_of_le_real_logb (by have := N.property; omega) hx

/-! ### Library-level totality, `TFΣ₂^P`, and `APEPP` checks -/

example : IsTotalSearch HardTruthTableSearch :=
  isTotalSearch_HardTruthTableSearch

example : HardTruthTableSearch ∈ TFSigma2P encHardTruthTable :=
  HardTruthTableSearch_mem_TFSigma2P

example :
    SearchReducible encHardTruthTable encRangeAvoidance HardTruthTableSearch RangeAvoidance :=
  HardTruthTableSearch_searchReducible_RangeAvoidance

example : HardTruthTableSearch ∈ APEPP encHardTruthTable :=
  HardTruthTableSearch_mem_APEPP

end CslibFrontierTests.HardTruthTable
