/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.DiagonalWindowCost
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowRangeSums

/-!
# The cost of the window records of all lanes

The directory gather of the diagonal verifier charges `diagonalWindowCost` for the window record
`freeWindowForLane` of each of the `2 ^ h` lanes. `diagonal_window_cost_le` bounds the charge of
one record by `(wc + 1) * (2968 * (wc + 1) + 562 * G + 149 * Q)`, for `G` advice rows and `Q`
query words. This file sums that bound over the lanes.

For advice of length `L` and `qSpan` query literals, `WindowConfig.sum_ranges_lenL_le`,
`WindowConfig.sum_ranges_lenG_le` and `WindowConfig.sum_ranges_qLen_le` bound the link rows of
`WindowConfig.ranges` by `L + 4 * 2 ^ h`, its gate rows by `n * L + 2 * 2 ^ h` (when the gate
offset of the header is at least `2 ^ low`) and its query words by `qSpan`. When `2 ≤ L + t`,
`ranges_eq_freeWindowForLane` matches each record with these ranges. Otherwise `L ≤ 1`, and each
record reads at most one link row and one gate row. Either way `diagonal_all_windows_le` charges
all window records at most
`(wc + 1) * ((2968 * (wc + 1) + 3372) * 2 ^ h + 562 * (n + 1) * L + 149 * qSpan)`.

## Main results

* `Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob.diagonal_all_windows_le`: the charge of the
  window records of all lanes.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.Probe.NativeTraceCheck Cslib.WordRAM.RegisterTrace.Compiler.Butterfly
open Cslib.Circuits.Arithmetic.ParseTable.RecordWords

variable (emit : EventOutput.Family) (addr : PublicWiring.AddressFamily)
  (sel : PublicWiring.SelectFamily) (cmp : RowAdjacency.Family)
  (family : PublicControl.Family) (alu : ExactArithmetic.Family)
  {rV : ℕ} (w n t : ℕ) (p : List (Instruction .exact rV)) (pc : ℕ) (dst : Fin 23)

/-- **The charge of all window records.** If the window records of the `2 ^ h` lanes have the bit
bounds `DiagonalWindowSizes rV wc`, the gate offset of `freeWindowConfig` is at least `2 ^ low`,
`rV ≤ wc`, there are at most `wc + 1` sorter rows `d`, and the prefix length `pref` is at most
that of the records, then the gather charges at most
`(wc + 1) * ((2968 * (wc + 1) + 3372) * 2 ^ h + 562 * (n + 1) * L + 149 * qSpan)` for the window
records of all `2 ^ h` lanes, for advice of length `L` and `qSpan = counterSpan (n * 2) sz n` query
literals. -/
theorem diagonal_all_windows_le (origStartRow : List ℕ)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1)))) (headLen R wc sz h low clock
      mLit : ℕ) (ν : Param (n * 2) sz n →₀ ℕ) {d pref : ℕ}
    (hg : 2 ^ low ≤ (freeWindowConfig emit addr sel cmp family alu w n t p pc dst headLen
      adviceV.length R sz h low clock mLit 0 0 0 0 0).gOff)
    (hr : rV ≤ wc) (hd : d ≤ wc + 1)
    (hf : pref ≤ (freeWindowConstPrefix w n t pc origStartRow adviceV.length R sz wc).length)
    (hwin : ∀ ℓ : Fin (2 ^ h), DiagonalWindowSizes rV wc
      (freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV headLen
        R wc sz h low clock mLit ν ℓ)) :
    ∑ ℓ : Fin (2 ^ h), diagonalWindowCost d pref (some (freeWindowForLane emit addr sel cmp
        family alu w n t p pc dst origStartRow adviceV headLen R wc sz h low clock mLit ν ℓ)) ≤
      (wc + 1) * ((2968 * (wc + 1) + 3372) * 2 ^ h + 562 * (n + 1) * adviceV.length +
        149 * counterSpan (n * 2) sz n) := by
  let win := freeWindowForLane emit addr sel cmp family alu w n t p pc dst origStartRow adviceV
    headLen R wc sz h low clock mLit ν
  let cfg := freeWindowConfig emit addr sel cmp family alu w n t p pc dst headLen adviceV.length
    R sz h low clock mLit 0 0 0 0 0
  let argTbl := windowArgTable emit addr sel cmp family alu w n t p pc dst adviceV.length
  let gateTbl := windowGateTable emit addr sel cmp family alu w n t p pc dst adviceV.length
  let res (ℓ : ℕ) := cfg.ranges argTbl gateTbl ℓ
  -- The charge of lane `ℓ` when its two advice slices have at most `A` rows.
  have hcost (ℓ : Fin (2 ^ h)) {A : ℕ}
      (hA : (win ℓ).addrsL.length + (win ℓ).addrsG.length ≤ A) :
      diagonalWindowCost d pref (some (win ℓ)) ≤
        (wc + 1) * (2968 * (wc + 1) + 562 * A + 149 * (res ℓ).qLen) := by
    have hv : (win ℓ).valsL.length ≤ (win ℓ).addrsL.length ∧
        (win ℓ).valsG.length ≤ (win ℓ).addrsG.length := by
      simp only [win, freeWindowForLane, List.length_take, List.length_drop, List.length_map,
        le_refl, and_self]
    have hq : (win ℓ).querySlice.length = (res ℓ).qLen :=
      freeWindowForLane_querySlice_length emit addr sel cmp family alu w n t p pc dst
        origStartRow adviceV headLen R wc sz h low clock mLit ν ℓ 0 0 0 0 0
    refine (diagonal_window_cost_le (hwin ℓ) hr hd hf hv.1 hv.2).trans
      (Nat.mul_le_mul_left _ ?_)
    dsimp only [win] at hA hq
    omega
  have hQ := cfg.sum_ranges_qLen_le argTbl gateTbl (2 ^ h)
  change _ ≤ counterSpan (n * 2) sz n at hQ
  by_cases ht : 2 ≤ adviceV.length + t
  · have lane (ℓ : ℕ) :
        (win ℓ).addrsL.length + (win ℓ).addrsG.length ≤ (res ℓ).lenL + (res ℓ).lenG := by
      obtain ⟨-, -, -, hL, -, hG, -⟩ := ranges_eq_freeWindowForLane emit addr sel cmp family
        alu w n t p pc dst origStartRow adviceV headLen R wc sz h low clock mLit ν ℓ 0 0 0 0 0 ht
      exact (congrArg₂ _ hL hG).le
    have hL := cfg.sum_ranges_lenL_le argTbl gateTbl (2 ^ h)
    have hG := cfg.sum_ranges_lenG_le argTbl gateTbl (2 ^ h) hg
    change _ ≤ adviceV.length + 4 * 2 ^ h at hL
    change _ ≤ n * adviceV.length + 2 * 2 ^ h at hG
    refine (Finset.sum_le_sum fun ℓ _ => hcost ℓ (lane ℓ)).trans ?_
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    dsimp only [res]
    nlinarith only [hL, hG, hQ]
  · -- With `L ≤ 1`, each slice of the advice has at most one row.
    have lane (ℓ : ℕ) : (win ℓ).addrsL.length + (win ℓ).addrsG.length ≤ 2 := by
      simp only [win, freeWindowForLane, List.length_take, List.length_drop, List.length_map]
      omega
    refine (Finset.sum_le_sum fun ℓ _ => hcost ℓ (lane ℓ)).trans ?_
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    dsimp only [res]
    nlinarith only [hQ, Nat.zero_le ((n + 1) * adviceV.length), Nat.zero_le (2 ^ h)]

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
