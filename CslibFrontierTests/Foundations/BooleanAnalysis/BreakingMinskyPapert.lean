/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Communication.BreakingMinskyPapert

/-!
# Tests for breaking the Minsky–Papert barrier for constant-depth circuits

Concrete finite non-vacuity witnesses and explicit depth-3 `AC⁰` parameter checks for
`CslibFrontier.Computability.Communication.BreakingMinskyPapert`.
-/

namespace CslibFrontierTests.Foundations.BooleanAnalysis.BreakingMinskyPapert

open Cslib Cslib.BitString Cslib.Circuits.Boolean Cslib.Communication Finset

/-! ### Concrete finite non-vacuity witnesses -/

/-- Concrete one-sided `1 / 3`-approximator of degree `1` for `OR_2` (`x 0 || x 1`), and via
strong LP duality, nonexistence of any one-sided `1 / 3`-dual at degree `1`. -/
example :
    HasOneSidedApprox 1 (1 / 3) (fun x : BitString 2 => x 0 || x 1) ∧
    ¬ ∃ ψ : BitString 2 → ℝ, IsOneSidedDual 1 (1 / 3) (fun x : BitString 2 => x 0 || x 1) ψ := by
  have happrox : HasOneSidedApprox 1 (1 / 3) (fun x : BitString 2 => x 0 || x 1) := by
    let p : BitString 2 → ℝ := fun x =>
      1 - ((1 / 2 : ℝ) * chi ℝ {0} x + (1 / 2 : ℝ) * chi ℝ {1} x)
    refine ⟨p, ?_, ?_, ?_⟩
    · have h0 : (fun _ : BitString 2 => (1 : ℝ)) ∈ lowDegree ℝ (Fin 2) 1 :=
        const_mem_lowDegree 1 (1 : ℝ)
      have hc0 : chi ℝ ({0} : Finset (Fin 2)) ∈ lowDegree ℝ (Fin 2) 1 := by
        simpa using chi_mem_lowDegree (F := ℝ) ({0} : Finset (Fin 2))
      have hc1 : chi ℝ ({1} : Finset (Fin 2)) ∈ lowDegree ℝ (Fin 2) 1 := by
        simpa using chi_mem_lowDegree (F := ℝ) ({1} : Finset (Fin 2))
      exact Submodule.sub_mem _ h0 (Submodule.add_mem _ (Submodule.smul_mem _ (1 / 2 : ℝ) hc0)
        (Submodule.smul_mem _ (1 / 2 : ℝ) hc1))
    · intro x hx
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [p, chi, h0, h1] at hx ⊢
    · intro x hx
      cases h0 : x 0 <;> cases h1 : x 1 <;> simp [p, chi, h0, h1] at hx ⊢
      norm_num
  exact ⟨happrox, fun hdual =>
    (not_hasOneSidedApprox_iff_exists_isOneSidedDual (by norm_num)).2 hdual happrox⟩

/-- Concrete `¬ HasOneSidedApprox 0 (1 / 3)` witness and explicit `IsOneSidedDual` / `HasSignDual`
amplification for `AND_2` (also exercising `ε = 0` strong LP duality). -/
example :
    ¬ HasOneSidedApprox 0 (1 / 3) (fun x : BitString 2 => x 0 && x 1) ∧
    (∃ ψ : BitString 2 → ℝ, IsOneSidedDual 0 (1 / 3) (fun x : BitString 2 => x 0 && x 1) ψ) ∧
    (∃ ψ : BitString 2 → ℝ, IsOneSidedDual 0 0 (fun x : BitString 2 => x 0 && x 1) ψ) ∧
    (∃ Φ : BitString (2 * 2) → ℝ,
      Cslib.BooleanAnalysis.HasSignDual 0 (norComp 2 (fun x : BitString 2 => x 0 && x 1)) Φ) ∧
    ¬ IsPTF 0 (orComp 2 (fun x : BitString 2 => x 0 && x 1)) := by
  have hnot_eps (ε : ℝ) (hε : ε < 1) :
      ¬ HasOneSidedApprox 0 ε (fun x : BitString 2 => x 0 && x 1) := by
    rintro ⟨p, hp_deg, hp_t, hp_f⟩
    have hconst : ∀ x : BitString 2, p x = fourierCoeff p ∅ := fun x => by
      rw [← sum_fourierCoeff_mul_chi p x, Finset.sum_eq_single ∅]
      · simp
      · intro S _ hSne
        have hpos : 0 < #S := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hSne)
        rw [(mem_lowDegree_iff_fourierCoeff_eq_zero.1 hp_deg) S hpos, zero_mul]
      · intro h; exact (h (mem_univ ∅)).elim
    have ht := hp_t (fun _ => true) (by decide)
    have hf := hp_f (fun _ => false) (by decide)
    rw [hconst (fun _ => true)] at ht
    rw [hconst (fun _ => false), abs_le] at hf
    linarith
  have hnot := hnot_eps (1 / 3) (by norm_num)
  refine ⟨hnot, (not_hasOneSidedApprox_iff_exists_isOneSidedDual (by norm_num)).1 hnot,
    (not_hasOneSidedApprox_iff_exists_isOneSidedDual le_rfl).1 (hnot_eps 0 (by norm_num)), ?_, ?_⟩
  · simpa using exists_hasSignDual_norComp_of_not_hasOneSidedApprox (m := 2) (by decide) hnot
  · simpa using not_isPTF_orComp_of_not_hasOneSidedApprox (m := 2) (by decide) hnot

/-- Concrete `orComp` and `norComp` evaluations. -/
example :
    norComp 2 (fun x : BitString 2 => x 0 && x 1) (fun _ => false) = true ∧
    orComp 2 (fun x : BitString 2 => x 0 && x 1) (fun _ => true) = true := by
  decide

/-! ### Concrete `elementDistinctness`, `bmpFunc`, `bmpLang`, and communication checks -/

/-- Exact concrete parameters of `bmpFunc 1`. -/
example :
    bmpBlocks 1 = 320 ∧
    bmpBitWidth 1 = 14 ∧
    bmpOuterFanIn 1 = 2 ∧
    bmpInputLen 1 = 8960 := by
  have hw : bmpBitWidth 1 = 14 := by
    dsimp [bmpBitWidth]
    exact le_antisymm
      ((Nat.clog_le_iff_le_pow (by decide)).2 (by decide))
      ((Nat.lt_clog_iff_pow_lt (by decide)).2 (by decide))
  refine ⟨by decide, hw, by decide, ?_⟩
  simp [bmpInputLen, bmpOuterFanIn, bmpBlocks, hw]

/-- Concrete one-sided approximate degree lower bounds for `elementDistinctness` at `t = 1`
(boundary case) and `t = 40` (`ε = 2 / 5 ≤ 7 / 17`). -/
example :
    ¬ HasOneSidedApprox 0 (1 / 3) (elementDistinctness 8 3) ∧
    ¬ HasOneSidedApprox 1 (2 / 5) (elementDistinctness 320 14) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hle := le_mul_cube_of_hasOneSidedApprox_elementDistinctness (t := 1) (b := 3) (d := 0)
      (by decide) (by norm_num) h
    omega
  · have hle := le_mul_cube_of_hasOneSidedApprox_elementDistinctness (t := 40) (b := 14) (d := 1)
      (by decide) (by norm_num) h
    omega

/-- Concrete threshold-degree lower bounds for `bmpFunc 1` and `bmpFunc 2`, and the `r = 0`
boundary circuit witness. -/
example :
    ¬ IsPTF 1 (bmpFunc 1) ∧
    ¬ IsPTF 4 (bmpFunc 2) ∧
    (∃ C : Cslib.Circuits.Circuit Unbounded.signature (bmpInputLen 0) 1,
      C.Computes Unbounded.interpretation (Cslib.Circuits.single (bmpFunc 0)) ∧
      C.depthWith Unbounded.andOrCost ≤ 3 ∧ C.depth ≤ 4 ∧ C.size ≤ 1) :=
  ⟨not_isPTF_bmpFunc le_rfl,
   not_isPTF_bmpFunc (by decide),
   by simpa [bmpInputLen, bmpBlocks] using exists_depth_three_circuit_bmpFunc 0⟩

/-- Concrete shattering of `O(n ^ (1 / 3))` and `O(n ^ (3 / 8))` PTF degrees by `bmpLang`. -/
example :
    (¬ ∀ n : ℕ, IsPTF ⌊(100 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3)⌋₊ (bmpLang.slice n)) ∧
    (¬ ∀ n : ℕ, IsPTF ⌊(10 : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 8)⌋₊ (bmpLang.slice n)) := by
  refine ⟨not_forall_isPTF_bmpLang_one_third (C := 100) ⟨0, fun n _ =>
      Nat.floor_le (by positivity)⟩,
    not_forall_isPTF_bmpLang_of_lt_two_fifths (α := 3 / 8) (C := 10) (by norm_num)
      ⟨0, fun n _ => Nat.floor_le (by positivity)⟩⟩

/-- Concrete pattern-matrix discrepancy and randomized communication lower bounds for `bmpFunc`
(including the `r = 0` boundary). -/
example :
    (∃ ν, discrepancy ν (patternFun (bmpInputLen 1) 4 (bmpFunc 1)) ≤ 1 / 4) ∧
    ((9 : ℕ) : ℕ∞) ≤
      PublicCoin.ecomplexityFun (1 / 3) (patternFun (bmpInputLen 3) 4 (bmpFunc 3)) ∧
    ((9 : ℕ) : ℕ∞) ≤
      PrivateCoin.ecomplexityFun (1 / 3) (patternFun (bmpInputLen 3) 4 (bmpFunc 3)) ∧
    ((0 ^ 2 : ℕ) : ℕ∞) ≤
      PublicCoin.ecomplexityFun (1 / 3) (patternFun (bmpInputLen 0) 4 (bmpFunc 0)) ∧
    ((0 ^ 2 : ℕ) : ℕ∞) ≤
      PrivateCoin.ecomplexityFun (1 / 3) (patternFun (bmpInputLen 0) 4 (bmpFunc 0)) :=
  ⟨by
      obtain ⟨ν, hν⟩ := exists_discrepancy_le_bmpPattern (r := 1) le_rfl
      refine ⟨ν, hν.trans_eq (by norm_num)⟩,
   by simpa using publicCoin_ecomplexity_bmpPattern_ge 3,
   by simpa using privateCoin_ecomplexity_bmpPattern_ge 3,
   publicCoin_ecomplexity_bmpPattern_ge 0,
   privateCoin_ecomplexity_bmpPattern_ge 0⟩

end CslibFrontierTests.Foundations.BooleanAnalysis.BreakingMinskyPapert
