/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import
  CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Space.BlockPebblingTimeSpaceUB
import CslibFrontier.Computability.Complexity.Classes.Space.HopcroftPaulValiant.Parameters
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.WordTransducers

/-!
# Tests and concrete non-vacuity witnesses for `BlockPebblingTimeSpaceUB`

Verifies:
1. Concrete evaluation of `blockPebblingGuessSpace` and `blockPebblingSpace` at `hpvParameters`,
   including a checked finite threshold (`H = 256`, `N = 8`) where `blockPebblingSpace` strictly
   beats the linear horizon `H`.
2. Concrete sublinear-time (`t = 1`) transducer `fun w : List Bool => w.headD false`, exercising
   both `ComputableInTimeAndSpace.exists_space_div_log` and `ComputableInO.exists_space_div_log`
   where `|w| ≤ t w` fails for `|w| ≥ 2`.
3. Concrete short-output `ComputableInSpaceWithOutput` witness (`List.getLast?`).
-/

namespace Turing.MultiTapeTM.BlockPebblingTimeSpaceUBTests

open Cslib.Complexity

/-! ### 1. Concrete `b`-block pebbling space envelope witnesses -/

example : blockPebblingGuessSpace hpvParameters 0 0 = 7 := by
  simp [blockPebblingGuessSpace, hpvParameters_blockWidth, hpvParameters_horizon,
    hpvBlockWidth_eq, hpvHorizon_eq]

/-- At `N = 8`, `H = 256`, the actual `b`-block pebbling space envelope is strictly smaller than
the linear horizon `256`. -/
example : blockPebblingSpace hpvParameters 8 256 < 256 := by
  have hlog8 : Nat.log2 8 = 3 := by decide
  have hlog256 : Nat.log2 256 = 8 := by decide
  have hsup : (Finset.range 257).sup (blockPebblingGuessSpace hpvParameters 8) ≤ 229 := by
    refine Finset.sup_le fun g hg => ?_
    have hg_le : g ≤ 256 := by have := Finset.mem_range.mp hg; omega
    simp only [blockPebblingGuessSpace, hpvParameters_blockWidth, hpvParameters_horizon,
      hpvBlockWidth_eq, hpvHorizon_eq, hlog8]
    rcases eq_or_lt_of_le hg_le with rfl | hlt
    · have hs : (256 : ℕ).size = 9 := by decide
      rw [hs]
      decide
    · have hs_le : g.size ≤ 8 := Nat.size_le.mpr (by omega : g < 2 ^ 8)
      set s := g.size
      set b := 2 ^ (2 * s / 3)
      have hb_pos : 0 < b := Nat.pow_pos (by decide)
      have hg_lt_pow : g < 2 ^ s := Nat.lt_size_self g
      have hhor_le : g ⌈/⌉ b ≤ 2 ^ (s - 2 * s / 3) := by
        rw [Nat.ceilDiv_eq_add_pred_div]
        have hpow : 2 ^ s = b * 2 ^ (s - 2 * s / 3) := by
          dsimp only [b]
          rw [← pow_add, show 2 * s / 3 + (s - 2 * s / 3) = s by omega]
        have hnum : g + b - 1 < b * (2 ^ (s - 2 * s / 3) + 1) := by
          rw [Nat.mul_add, Nat.mul_one, ← hpow]; omega
        exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hnum)
      have hq_le : g ⌈/⌉ b ≤ 8 := by
        refine hhor_le.trans ?_
        have : s - 2 * s / 3 ≤ 3 := by omega
        exact (Nat.pow_le_pow_right (by decide) this).trans (by decide)
      have hb_le : b ≤ 32 := by
        dsimp only [b]
        have : 2 * s / 3 ≤ 5 := by omega
        exact (Nat.pow_le_pow_right (by decide) this).trans (by decide)
      set q := g ⌈/⌉ b
      have hdiv_le : (q + 1) / (Nat.log2 (q + 1) + 1) ≤ 2 := by
        have hq9 : q + 1 ≤ 9 := by omega
        interval_cases q + 1 <;> decide
      have hlogq_le : Nat.log2 (q + 1) ≤ 3 := by
        have hq9 : q + 1 ≤ 9 := by omega
        interval_cases q + 1 <;> decide
      nlinarith
  unfold blockPebblingSpace
  linarith only [hsup, hlog256]

/-! ### 2. Sublinear transducer and short-output witnesses -/

/-- Sublinear (`t = 1`) transducer witness where `|encIn w| ≤ t w` fails for all `|w| ≥ 2`,
exercising both `ComputableInTimeAndSpace.exists_space_div_log` and
`ComputableInO.exists_space_div_log`. -/
example :
    (∃ c : ℕ, ∃ t' : List Bool → ℕ,
      ComputableInTimeAndSpace (fun w : List Bool => w.headD false) encBits encBool t'
        fun w => c * (max w.length 1 / (Nat.log2 (max w.length 1) + 1) + 1)) ∧
    (∃ T' : List Bool → ℕ,
      ComputableInO (fun w : List Bool => w.headD false) encBits encBool T'
        fun w => max w.length 1 / (Nat.log2 (max w.length 1) + 1)) ∧
    max 16 1 / (Nat.log2 (max 16 1) + 1) = 3 := by
  have hhead : ComputableInTimeAndSpace (fun w : List Bool => w.headD false) encBits encBool
      (fun _ => 1) (fun _ => 0) := by
    let tm : MultiTapeTM 0 Bool Unit :=
      ofTr () fun _ inp _ =>
        { state := none
          output := some (inp.getD false)
          inputTape := 0
          workTapes := Fin.elim0 }
    refine ⟨0, Unit, inferInstance, tm, fun w => ?_⟩
    have hstep : tm.runFrom (tm.initCfg w) 1 =
        { state := none
          inputPos := ⟨1, by omega⟩
          workTapes := Fin.elim0
          workTapePos := Fin.elim0
          output := [w.headD false] } := by
      rw [MultiTapeTM.runFrom_one, MultiTapeNTM.initCfg, Cfg.init,
        MultiTapeTM.step_of_state rfl]
      simp only [tm, tr_ofTr]
      exact Cfg.ext_zero_tapes rfl (Fin.ext (by simp))
        (by cases w with | nil => rfl | cons _ _ => simp [Cfg.inputSymbol])
    have hhalt : (tm.runFrom (tm.initCfg w) 1).Halted := by rw [hstep]
    have hhalt' : (tm.runFrom (tm.initCfg (encBits w)) 1).Halted := by
      simpa only [encBits_apply] using hhalt
    exact ⟨⟨1, hhalt', by simp only [encBits_apply, encBool_apply, hstep]⟩,
      runsInTime_of_halted hhalt',
      runsInSpace_of_halted hhalt' (by simp [MultiTapeNTM.RunPath.space])⟩
  exact ⟨hhead.exists_space_div_log,
    (ComputableInO.of_bounds hhead (.refl _) (.refl _)).exists_space_div_log, by decide⟩

/-! ### 3. Short-output `ComputableInSpaceWithOutput` witnesses (`List.getLast?` and `eqWords`) -/

example :
    ComputableInSpaceWithOutput (List.getLast? (α := Bool)) encBits (encOption encBool)
      fun w => max w.length (4 * w.length + 8) /
        (Nat.log2 (max w.length (4 * w.length + 8)) + 1) := by
  refine ComputableInTimeAndSpace.computableInSpace_div_log_of_length_le
    ComputableInTimeAndSpace.getLast?_bits ⟨2, fun w => ?_⟩
  have hlen : (encOption encBool w.getLast?).length ≤ 2 := by
    rcases w.getLast? with _ | (_ | _) <;> decide
  exact hlen.trans (Nat.le_mul_of_pos_right 2 (Nat.succ_pos _))

end Turing.MultiTapeTM.BlockPebblingTimeSpaceUBTests
