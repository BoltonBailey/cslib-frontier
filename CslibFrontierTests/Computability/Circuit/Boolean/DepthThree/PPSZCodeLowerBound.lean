/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Circuit.Boolean.AltFormula.SigmaThree
import CslibFrontier.Computability.Circuit.Boolean.DepthThree.PPSZCodeLowerBound
import CslibFrontier.Computability.Complexity.FineGrained.PPSZ.Quantitative
import CslibFrontier.Logics.Propositional.DepthThree.SatisfiabilityCoding
import CslibFrontier.Logics.Propositional.SigmaThree
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tests for Explicit `P`-Uniform `Σ₃^k` / `Π₃^k` BCH Lower Bounds

Concrete non-vacuity and ordinary-`import` client checks verifying `ppszBchParam`,
`PPSZ.qbar_two`, `bchEvalSlice 8 1` (codeword, non-codeword, minimum distance `> 3`, size
`≥ 16`, and concrete `Σ₃^2` lower bound `≥ 4`), `muxBchEvalSlice 9` polarity flipping, and a
concrete growing-width witness `k n := Nat.clog 2 n` for
`eventually_ppsz_growing_width_pi_sq_div_six`, `k = 0` / `k = 1` boundary witnesses for
`sigmaThreeSize` and `piThreeSize` in `ℕ∞` (non-constant `⊤` vs constant `0`/`1`), and
`AltFormula n 3` bridge, composability, and plain-`ℝ` PPSZ checks.
-/

namespace CslibFrontierTests.Computability.Circuit.Boolean.DepthThree.PPSZCodeLowerBound

open Finset Filter Asymptotics
open Cslib Cslib.BitString Cslib.Logic.PL Cslib.Complexity
open Cslib.Circuits.Boolean.DepthThree
open scoped ENNReal

/-! ### Finite Parameter, Codeword, and Distance Witnesses -/

example : ppszBchParam 8 = 1 ∧ ppszBchParam 100 = 3 := by
  have h8 : Nat.clog 2 8 = 3 := by decide
  have h100 : Nat.clog 2 100 = 7 := by decide
  simp only [ppszBchParam, h8, h100]
  exact ⟨(Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm,
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm⟩

example : PPSZ.qbar 2 5 = 5 / 6 := by
  rw [PPSZ.qbar_two]
  norm_num

/-- Concrete codeword (`all-false`), non-codeword (weight-1), codeword count (`≥ 16`), and minimum
Hamming distance (`> 3`) on `bchEvalSlice 8 1`. -/
example :
    bchEvalSlice 8 1 (fun _ => false) = true ∧
      bchEvalSlice 8 1 (Function.update (fun _ : Fin 8 => false) 0 true) = false ∧
      2 ^ 4 ≤ #(univ.filter fun x : BitString 8 => bchEvalSlice 8 1 x = true) ∧
      ∀ x y : BitString 8, bchEvalSlice 8 1 x = true → bchEvalSlice 8 1 y = true →
        x ≠ y → 3 < hammingDist x y := by
  refine ⟨bchEvalSlice_all_false (by decide), bchEvalSlice_single_true (by decide) 0, ?_,
    fun x y hx hy hne =>
      two_mul_add_one_lt_hammingDist_bchEvalSlice (n := 8) (t := 1) (by decide) hx hy hne⟩
  have hcard := two_pow_le_card_bchEvalSlice_mul (n := 8) (t := 1) (by decide)
  have hclog : Nat.clog 2 8 = 3 := by decide
  rw [hclog] at hcard
  omega

/-- Polarity bit `0` flips `muxBchEvalSlice 9 (fun _ => 1)` on the all-`false` tail. -/
example :
    muxBchEvalSlice 9 (fun _ => 1) (fun _ => false) = true ∧
      muxBchEvalSlice 9 (fun _ => 1) (Function.update (fun _ : Fin 9 => false) 0 true) = false := by
  have hall : bchEvalSlice 8 1 (fun _ => false) = true := bchEvalSlice_all_false (by decide)
  constructor
  · simp only [muxBchEvalSlice, show (3 : ℕ) ≤ 9 by decide, ↓reduceDIte]
    change xor false (bchEvalSlice 8 1 (fun _ => false)) = true
    rw [hall]
    rfl
  · simp only [muxBchEvalSlice, show (3 : ℕ) ≤ 9 by decide, ↓reduceDIte]
    have h0 : Function.update (fun _ : Fin 9 => false) 0 true ⟨0, by decide⟩ = true := by decide
    have htail : (fun i : Fin 8 =>
        Function.update (fun _ : Fin 9 => false) 0 true ⟨i.val + 1, by omega⟩) =
        fun _ => false :=
      funext fun i => Function.update_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero i.val)) _ _
    rw [h0, htail, hall]
    rfl

/-! ### Concrete `Σ₃^2` Lower Bound and Growing-Width Non-Vacuity Witness -/

/-- Instantiating `card_true_le_sigmaThreeSize_mul_two_rpow` and `PPSZ.qbar_two` at
`(n, k, d) = (8, 2, 3)` on `bchEvalSlice 8 1` gives `sigmaThreeSize 2 (bchEvalSlice 8 1) ≥ 4`. -/
example : (4 : ℕ∞) ≤ sigmaThreeSize 2 (bchEvalSlice 8 1) := by
  have hcode := card_true_le_sigmaThreeSize_mul_two_rpow (n := 8) (k := 2) (d := 3)
    (bchEvalSlice 8 1)
    (fun x y hx hy hne =>
      two_mul_add_one_lt_hammingDist_bchEvalSlice (n := 8) (t := 1) (by decide) hx hy hne)
  have hcard :
      (16 : ℝ≥0∞) ≤ (#(univ.filter fun x : BitString 8 => bchEvalSlice 8 1 x = true) : ℝ≥0∞) := by
    have hc := two_pow_le_card_bchEvalSlice_mul (n := 8) (t := 1) (by decide)
    have hclog : Nat.clog 2 8 = 3 := by decide
    rw [hclog] at hc
    exact_mod_cast (show 16 ≤ #{x : BitString 8 | bchEvalSlice 8 1 x = true} by omega)
  rw [PPSZ.qbar_two] at hcode
  have hrpow : ENNReal.ofReal ((2 : ℝ) ^ ((1 - ((3 : ℕ) : ℝ) / ((3 : ℕ) + 1)) * (8 : ℕ))) = 4 := by
    norm_num
  rw [hrpow] at hcode
  cases hsz : sigmaThreeSize 2 (bchEvalSlice 8 1) using ENat.recTopCoe with
  | top => exact le_top
  | coe m =>
    rw [hsz, ENat.toENNReal_coe] at hcode
    have h16 : (16 : ℝ≥0∞) ≤ ((m * 4 : ℕ) : ℝ≥0∞) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcard.trans hcode
    have hm : 16 ≤ m * 4 := Nat.cast_le.mp h16
    exact_mod_cast (show 4 ≤ m by omega)

/-- Non-vacuity witness instantiating `muxBchEvalLang_mem_P`, `eventually_ppsz_two_near_full_exp`,
`eventually_ppsz_fixed_width`, `eventually_ppsz_growing_width_pi_sq_div_six`, and
`exists_mem_P_sigmaThree_piThree_ppsz` at concrete growing bottom fan-in `k n := Nat.clog 2 n`
and `ε = 1 / 10`. -/
example :
    (muxBchEvalLang ppszBchParam : Set (List Bool)) ∈ P Turing.MultiTapeTM.encBits ∧
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 4 * Real.sqrt ((n : ℝ) * (Nat.clog 2 n + 1 : ℝ)))) ≤
          (min (sigmaThreeSize 2 ((muxBchEvalLang ppszBchParam).slice n))
               (piThreeSize 2 ((muxBchEvalLang ppszBchParam).slice n)) : ℝ≥0∞)) ∧
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((2 : ℝ) ^ ((PPSZ.mu 3 / ((3 : ℝ) - 1) - 1 / 100) * (n : ℝ))) ≤
          (min (sigmaThreeSize 3 ((muxBchEvalLang ppszBchParam).slice n))
               (piThreeSize 3 ((muxBchEvalLang ppszBchParam).slice n)) : ℝ≥0∞)) ∧
      (∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal
            ((2 : ℝ) ^ ((Real.pi ^ 2 / 6 - 1 / 10) * ((n : ℝ) / ((Nat.clog 2 n : ℝ) - 1)))) ≤
          (min (sigmaThreeSize (Nat.clog 2 n) ((muxBchEvalLang ppszBchParam).slice n))
               (piThreeSize (Nat.clog 2 n) ((muxBchEvalLang ppszBchParam).slice n)) : ℝ≥0∞)) ∧
      (∃ L : Language Bool, (L : Set (List Bool)) ∈ P Turing.MultiTapeTM.encBits ∧
        ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal
              ((2 : ℝ) ^ ((Real.pi ^ 2 / 6 - 1 / 10) * ((n : ℝ) / ((Nat.clog 2 n : ℝ) - 1)))) ≤
            (min (sigmaThreeSize (Nat.clog 2 n) (L.slice n))
                 (piThreeSize (Nat.clog 2 n) (L.slice n)) : ℝ≥0∞)) := by
  have htend : Tendsto (Nat.clog 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨2 ^ b, fun n hn =>
      (Nat.clog_pow 2 b one_lt_two).symm.le.trans (Nat.clog_mono_right 2 hn)⟩
  have ho : (fun n : ℕ => (Nat.clog 2 n : ℝ) * Real.sqrt (Nat.clog 2 n + 1 : ℝ)) =o[atTop]
      fun n => Real.sqrt (n : ℝ) := by
    have hlog : (fun n : ℕ => Real.log (n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 3) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp_tendsto
        tendsto_natCast_atTop_atTop
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have h2 : ∀ᶠ n : ℕ in atTop,
        Real.log (n : ℝ) ≤ (c / 8) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
      filter_upwards [hlog.bound (by positivity : (0 : ℝ) < (c / 8) ^ ((2 : ℝ) / 3)),
        eventually_ge_atTop 2] with n hn hn2
      rwa [Real.norm_of_nonneg (Real.log_nonneg (by cast_linarith [hn2])),
        Real.norm_of_nonneg (by positivity)] at hn
    filter_upwards [h2, eventually_ge_atTop 4] with n h2n hn4
    have hclog_le : Nat.clog 2 n ≤ Nat.log 2 n + 1 :=
      (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_pow_succ_log_self one_lt_two n).le
    have hlog_le : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (by positivity)
        (show (2 : ℝ) ^ (Nat.log 2 n) ≤ n by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
      rwa [Real.log_pow] at this
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogn_ge : (1 : ℝ) ≤ Real.log (n : ℝ) := by
      have := Real.log_le_log (by positivity) (show (2 : ℝ) ^ 2 ≤ n by cast_linarith [hn4])
      rw [Real.log_pow] at this
      push_cast at this
      linarith
    have h1 : (Nat.clog 2 n : ℝ) + 1 ≤ 4 * Real.log (n : ℝ) := by cast_nlinarith [hclog_le]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hle1 : (Nat.clog 2 n : ℝ) * Real.sqrt ((Nat.clog 2 n : ℝ) + 1) ≤
        ((Nat.clog 2 n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      calc (Nat.clog 2 n : ℝ) * ((Nat.clog 2 n : ℝ) + 1) ^ ((1 : ℝ) / 2)
          ≤ ((Nat.clog 2 n : ℝ) + 1) ^ (1 : ℝ) * ((Nat.clog 2 n : ℝ) + 1) ^ ((1 : ℝ) / 2) := by
            rw [Real.rpow_one]
            gcongr
            linarith
        _ = ((Nat.clog 2 n : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_add (by positivity)]
            norm_num
    have hle2 : ((Nat.clog 2 n : ℝ) + 1) ^ ((3 : ℝ) / 2) ≤
        (4 * ((c / 8) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3))) ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow (by positivity) (h1.trans (mul_le_mul_of_nonneg_left h2n (by norm_num)))
        (by norm_num)
    refine hle1.trans (hle2.trans_eq ?_)
    rw [Real.mul_rpow (by norm_num) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    norm_num
    rw [Real.sqrt_eq_rpow]
    ring
  obtain ⟨L, hLP, -, -, hgrow⟩ := exists_mem_P_sigmaThree_piThree_ppsz
  exact ⟨muxBchEvalLang_mem_P computableInPolyTime_ppszBchParam,
    eventually_ppsz_two_near_full_exp,
    eventually_ppsz_fixed_width 3 (by decide) (by norm_num),
    eventually_ppsz_growing_width_pi_sq_div_six htend ho (by norm_num),
    ⟨L, hLP, hgrow htend ho (by norm_num)⟩⟩

/-! ### `sigmaThreeSize` and `piThreeSize` `ℕ∞` Boundary Witnesses -/

/-- At `k = 0`, a non-constant function (the 1-bit dictator) has `sigmaThreeSize 0 = ⊤` and
`piThreeSize 0 = ⊤`. -/
example :
    sigmaThreeSize 0 (fun x : BitString 1 => x 0) = ⊤ ∧
      piThreeSize 0 (fun x : BitString 1 => x 0) = ⊤ := by
  have heval_const (F : CNF (Fin 1)) (hF : ∀ c ∈ F, c.length ≤ 0) (x y : BitString 1) :
      F.eval x = F.eval y := by
    have hnil : ∀ c ∈ F, c = [] := fun c hc =>
      List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hF c hc))
    rw [Bool.eq_iff_iff]
    simp only [CNF.eval, List.all_eq_true]
    exact ⟨fun h c hc => by simpa [hnil c hc] using h c hc,
      fun h c hc => by simpa [hnil c hc] using h c hc⟩
  have hnot (f : BitString 1 → Bool) (hdiff : f (fun _ => false) ≠ f (fun _ => true)) :
      sigmaThreeSize 0 f = ⊤ := by
    refine top_le_iff.mp (le_sigmaThreeSize_iff.mpr fun Fs hFs => ?_)
    exfalso
    apply hdiff
    rw [hFs.2 (fun _ => false), hFs.2 (fun _ => true), Bool.eq_iff_iff]
    simp only [List.any_eq_true]
    exact ⟨fun ⟨F, hF, hev⟩ =>
        ⟨F, hF, (heval_const F (hFs.1 F hF) _ _).symm.trans hev⟩,
      fun ⟨F, hF, hev⟩ =>
        ⟨F, hF, (heval_const F (hFs.1 F hF) _ _).trans hev⟩⟩
  refine ⟨hnot (fun x : BitString 1 => x 0) (by decide), ?_⟩
  rw [piThreeSize_eq_sigmaThreeSize_not]
  exact hnot (fun x : BitString 1 => !(x 0)) (by decide)

/-- At `k = 0`, constant `false` has `Σ₃^0` size `0` and `Π₃^0` size `1`, while constant `true` has
`Σ₃^0` size `1` and `Π₃^0` size `0` (separating cost `0` from infeasibility `⊤`). -/
example :
    sigmaThreeSize 0 (fun _ : BitString 1 => false) = 0 ∧
      piThreeSize 0 (fun _ : BitString 1 => true) = 0 ∧
      sigmaThreeSize 0 (fun _ : BitString 1 => true) = 1 ∧
      piThreeSize 0 (fun _ : BitString 1 => false) = 1 := by
  have hfalse : sigmaThreeSize 0 (fun _ : BitString 1 => false) = 0 :=
    le_antisymm
      (sigmaThreeSize_le_length (Fs := []) ⟨(fun _ h => nomatch h), fun _ => rfl⟩) zero_le
  have htrue : sigmaThreeSize 0 (fun _ : BitString 1 => true) = 1 := by
    refine le_antisymm ?_ ?_
    · refine sigmaThreeSize_le_length (Fs := [[]]) ⟨fun F hF c hc => ?_, fun _ => rfl⟩
      simp only [List.mem_singleton] at hF
      subst hF
      cases hc
    · refine le_sigmaThreeSize_iff.mpr fun Fs hFs => ?_
      cases Fs with
      | nil =>
        have := hFs.2 (fun _ => false)
        simp at this
      | cons F Fs' =>
        simp
  refine ⟨hfalse, ?_, htrue, ?_⟩
  · rw [piThreeSize_eq_sigmaThreeSize_not]
    exact hfalse
  · rw [piThreeSize_eq_sigmaThreeSize_not]
    exact htrue

/-- At `k = 1`, the 1-bit dictator has exact finite `Σ₃^1` and `Π₃^1` size `1`. -/
example :
    sigmaThreeSize 1 (fun x : BitString 1 => x 0) = 1 ∧
      piThreeSize 1 (fun x : BitString 1 => x 0) = 1 := by
  have hmem (b : Bool) : sigmaThreeSize 1 (fun x : BitString 1 => x 0 == b) = 1 := by
    refine le_antisymm ?_ ?_
    · refine sigmaThreeSize_le_length (Fs := [CNF.minterm (fun _ => b)]) ⟨?_, fun x => ?_⟩
      · intro F hF c hc
        simp only [List.mem_singleton] at hF
        subst hF
        obtain ⟨i, -, rfl⟩ := List.mem_map.mp hc
        simp
      · rw [Bool.eq_iff_iff]
        simp only [List.any_cons, List.any_nil, Bool.or_false,
          CNF.eval_minterm_eq_true_iff, beq_iff_eq, funext_iff, Fin.forall_fin_one]
    · refine le_sigmaThreeSize_iff.mpr fun Fs hFs => ?_
      cases Fs with
      | nil =>
        have := hFs.2 (fun _ => b)
        simp at this
      | cons F Fs' =>
        simp
  refine ⟨?_, ?_⟩
  · simpa using hmem true
  · rw [piThreeSize_eq_sigmaThreeSize_not]
    simpa using hmem false

/-! ### `AltFormula n 3` Bridge, Composability, and Plain-`ℝ` PPSZ Checks -/

/-- Concrete `AltFormula.bottomFanIn` checks across depths 0–3, empty formulas, and `neg`,
verified by both `simp` and `scoped grind`. -/
example :
    let F : Circuits.Boolean.AltFormula 2 3 := [[[(0, true), (1, false)], [(0, false)]]]
    Circuits.Boolean.AltFormula.bottomFanIn (n := 2) (d := 0) (0, true) = 0 ∧
      Circuits.Boolean.AltFormula.bottomFanIn (n := 2) (d := 1) [(0, true), (1, false)] = 2 ∧
      Circuits.Boolean.AltFormula.bottomFanIn (n := 2) (d := 3) [] = 0 ∧
      Circuits.Boolean.AltFormula.bottomFanIn (n := 2) (d := 3) [[[]]] = 0 ∧
      F.bottomFanIn = 2 ∧
      F.neg.bottomFanIn = 2 := by
  open scoped Cslib.Circuits.Boolean.AltFormula in
  intro F
  have hF : F.bottomFanIn = 2 := by simp [F]
  refine ⟨by simp, by grind, by simp, by grind, hF, by grind⟩

/-- Concrete positive and negative width-boundary checks for `AltFormula.isSigmaThree_iff` and
`AltFormula.isPiThree_iff`. -/
example :
    let Fs : Circuits.Boolean.AltFormula 2 3 := [[[(0, true), (1, false)]]]
    IsSigmaThree 2 (fun x : BitString 2 => x 0 || !x 1) Fs ∧
      ¬ IsSigmaThree 1 (fun x : BitString 2 => x 0 || !x 1) Fs ∧
      IsPiThree 2 (fun x : BitString 2 => x 0 && !x 1) Fs ∧
      ¬ IsPiThree 1 (fun x : BitString 2 => x 0 && !x 1) Fs := by
  intro Fs
  have hbf : Fs.bottomFanIn = 2 := by simp [Fs]
  refine ⟨Circuits.Boolean.AltFormula.isSigmaThree_iff.mpr ⟨by omega, fun x => ?_⟩,
    ?_,
    Circuits.Boolean.AltFormula.isPiThree_iff.mpr ⟨by omega, fun x => ?_⟩,
    ?_⟩
  · cases h0 : x 0 <;> cases h1 : x 1 <;>
      simp [Fs, Circuits.Boolean.AltFormula.eval, Literal.eval, h0, h1]
  · intro h
    have hle := (Circuits.Boolean.AltFormula.isSigmaThree_iff.mp h).1
    omega
  · cases h0 : x 0 <;> cases h1 : x 1 <;>
      simp [Fs, Circuits.Boolean.AltFormula.eval, Literal.eval, h0, h1]
  · intro h
    have hle := (Circuits.Boolean.AltFormula.isPiThree_iff.mp h).1
    omega

/-- One-line composition of a `sigmaThreeSize` lower bound into `AltFormula.size` (and
`AltFormula.toFormula`) via `AltFormula.sigmaThreeSize_le_size`. -/
example (hlb : (4 : ℕ∞) ≤ sigmaThreeSize 2 (bchEvalSlice 8 1))
    (Fs : Circuits.Boolean.AltFormula 8 3) (hb : Fs.bottomFanIn ≤ 2)
    (he : ∀ x, bchEvalSlice 8 1 x = Circuits.Boolean.AltFormula.eval .or Fs x) :
    (4 : ℕ∞) ≤ Fs.size ∧ 4 ≤ (Circuits.Boolean.AltFormula.toFormula .or Fs).size := by
  have hsz : (4 : ℕ∞) ≤ Fs.size :=
    hlb.trans (Circuits.Boolean.AltFormula.sigmaThreeSize_le_size Fs hb he)
  refine ⟨hsz, ?_⟩
  rw [Circuits.Boolean.AltFormula.size_toFormula]
  exact Nat.cast_le.mp hsz

/-- One-line composition of a `piThreeSize` lower bound into `AltFormula.size` via
`AltFormula.piThreeSize_le_size`. -/
example (hlb : (1 : ℕ∞) ≤ piThreeSize 1 (fun x : BitString 1 => x 0))
    (Gs : Circuits.Boolean.AltFormula 1 3) (hb : Gs.bottomFanIn ≤ 1)
    (he : ∀ x, x 0 = Circuits.Boolean.AltFormula.eval .and Gs x) :
    (1 : ℕ∞) ≤ Gs.size :=
  hlb.trans (Circuits.Boolean.AltFormula.piThreeSize_le_size Gs hb he)

/-- Concrete plain-`ℝ` PPSZ instantiation on the 2-bit repetition code (`00`, `11`), exercising
both `IsSigmaThree.two_rpow_le_length_of_code` and `two_rpow_le_altFormula_size_of_code` without
`ENNReal`/`ℕ∞` indirection. -/
example (Fs : Circuits.Boolean.AltFormula 2 3) (hb : Fs.bottomFanIn ≤ 3)
    (he : ∀ x : BitString 2, (x 0 == x 1) = Circuits.Boolean.AltFormula.eval .or Fs x) :
    (2 : ℝ) ^ (PPSZ.mu 3 / ((3 : ℝ) - 1) * (2 : ℕ) - 4 * (2 : ℕ) / Real.logb 2 (2 : ℕ)) ≤
        Fs.length ∧
      (2 : ℝ) ^ (PPSZ.mu 3 / ((3 : ℝ) - 1) * (2 : ℕ) - 4 * (2 : ℕ) / Real.logb 2 (2 : ℕ)) ≤
        Fs.size := by
  let f : BitString 2 → Bool := fun x => x 0 == x 1
  have hlog : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by simp
  have hdist : ∀ x y : BitString 2, f x = true → f y = true → x ≠ y →
      Real.logb 2 (2 : ℕ) < hammingDist x y := by
    intro x y hx hy hne
    rw [hlog]
    have h2 : hammingDist x y = 2 := by
      have hne0 : x 0 ≠ y 0 := by
        intro h0
        apply hne
        funext i
        fin_cases i
        · exact h0
        · simp only [f, beq_iff_eq] at hx hy
          exact hx.symm.trans (h0.trans hy)
      have hne1 : x 1 ≠ y 1 := by
        simp only [f, beq_iff_eq] at hx hy
        rw [← hx, ← hy]
        exact hne0
      rw [hammingDist]
      have huniv : (univ.filter fun i : Fin 2 => x i ≠ y i) = univ := by
        ext i
        fin_cases i <;> simp [hne0, hne1]
      rw [huniv, card_univ, Fintype.card_fin]
    rw [h2]
    norm_num
  have hcard : (2 : ℝ) ^ (((2 : ℕ) : ℝ) - (2 : ℕ) / Real.logb 2 (2 : ℕ)) ≤
      #{x : BitString 2 | f x = true} := by
    rw [hlog]
    norm_num
    exact ⟨fun _ => false, by simp [f]⟩
  exact ⟨(Circuits.Boolean.AltFormula.isSigmaThree_iff.mpr ⟨hb, he⟩).two_rpow_le_length_of_code
      (by decide) (by decide) hdist hcard,
    two_rpow_le_altFormula_size_of_code (by decide) (by decide) hdist hcard Fs hb he⟩

end CslibFrontierTests.Computability.Circuit.Boolean.DepthThree.PPSZCodeLowerBound
