/-
Copyright (c) 2026 Johannes Bausch, Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Alternation.DeterministicSpace
import CslibFrontier.Computability.Complexity.Classes.Alternation.Game
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.AltTradingMacroBarrier
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.ArithmeticNepomnjascii.CRT
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.BoundedGuessSeparation
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSegregator
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Tactic.PolyTime

/-!
# Time-Space Macro Barrier, Arithmetic CRT, and PPST Segregator Witnesses

Consolidated concrete witnesses for alternating trading barriers, CRT arithmetic checks,
`FairPrTIME_RAM` / `SigmaKTIME` model boundaries, non-crossing segregator graphs, and
`SigmaKTIMEGUESS` / `BPTIMERAND` non-vacuity.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.AltTradingMacroBarrier

open Cslib.Complexity

/-- Concrete derivation steps inside `AltTradingMacroDerives`: starting from Kannan's `τ = 1 / 2`
at `c = 9 / 5`, one golden-ratio step derives `speedup 2 (9 / 19)` and one block-split derives
`speedup 3 (9 / 28)`. -/
example :
    AltTradingMacroDerives ((9 : ℝ) / 5) (.speedup 2 (9 / 19)) ∧
      AltTradingMacroDerives ((9 : ℝ) / 5) (.speedup 3 (9 / 28)) := by
  have h1 : AltTradingMacroDerives ((9 : ℝ) / 5)
      (.speedup 2 (((9 : ℝ) / 5 * (1 / 2)) / (1 + (9 : ℝ) / 5 * (1 / 2)))) :=
    .golden_ratio_step (by norm_num) .kannan
  have h1' : AltTradingMacroDerives ((9 : ℝ) / 5) (.speedup 2 (9 / 19)) := by
    convert h1 using 2
    norm_num
  have h2 : AltTradingMacroDerives ((9 : ℝ) / 5)
      (.speedup 3 ((9 / 19 : ℝ) / (1 + 9 / 19))) :=
    .block_split_pure le_rfl (by norm_num) h1'
  have h2' : AltTradingMacroDerives ((9 : ℝ) / 5) (.speedup 3 (9 / 28)) := by
    convert h2 using 2
    norm_num
  exact ⟨h1', h2'⟩

/-- Phase transition witness across `2 cos(π / 7)`: `c = 1` and `c = 9 / 5` lie below the threshold
and derive `.contradiction`, whereas `c = 19 / 10` lies above the threshold (cubic `> 0`) and
cannot derive `.contradiction`. -/
example :
    AltTradingMacroDerives (1 : ℝ) .contradiction ∧
      AltTradingMacroDerives ((9 : ℝ) / 5) .contradiction ∧
      ¬ AltTradingMacroDerives ((19 : ℝ) / 10) .contradiction := by
  refine ⟨altTradingMacro_refutes_of_lt_two_cos_pi_div_seven
        (lt_trans (by norm_num) three_halves_lt_two_cos_pi_div_seven),
      altTradingMacro_refutes_of_lt_two_cos_pi_div_seven nine_fifths_lt_two_cos_pi_div_seven, ?_⟩
  have hge : 2 * Real.cos (Real.pi / 7) ≤ (19 : ℝ) / 10 := by
    by_contra hlt
    push Not at hlt
    have hneg := (cubic_neg_iff_lt_two_cos_pi_div_seven (by norm_num : (1 : ℝ) ≤ 19 / 10)).mpr hlt
    norm_num at hneg
  exact not_altTradingMacro_refutes_of_two_cos_pi_div_seven_le hge

end CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.AltTradingMacroBarrier

namespace CslibFrontierTests.ArithmeticNepomnjascii.CRT

open Cslib.WordRAM Cslib.Complexity Turing.MultiTapeTM

example :
    RandFairCoins 4 ([.halt ⟨0, by decide⟩] : Program .additive 1) 2
      (.halted 1 (Data.init [])) :=
  RandFairCoins.halted 4 2 _ 1 _

example : RandFairCoins 4 ([.halt ⟨0, by decide⟩] : Program .additive 1) 2 .faulted :=
  RandFairCoins.faulted 4 2 _

example : palindromeLang ∈ FairPrTISP_RAM .additive encBits id (fun _ => 1) :=
  RAMTISP_subset_FairPrTISP_RAM palindrome_mem_RAMTISP_additive_linear_const

/-- Positive witness (`FairPrTIME_RAM`): the non-trivial input-reading language `palindromeLang`
belongs to `FairPrTIME_RAM .additive encBits id`. -/
example : palindromeLang ∈ FairPrTIME_RAM .additive encBits id :=
  FairPrTISP_RAM_subset_FairPrTIME_RAM
    (RAMTISP_subset_FairPrTISP_RAM palindrome_mem_RAMTISP_additive_linear_const)

/-- One-store fair-coin program: flips a fair coin into register `0`, writes `1` to the
coin-dependent address `0` or `1`, and halts with `1` in 4 steps. -/
private def coinStoreProg : Program .additive 2 :=
  [.op (.const 1 1), .rand 0 1, .op (.store 0 1), .halt 1]

/-- Boundary witness separating `FairPrRAMDecidesInTime` from `RandRunsInWriteSet`:
`coinStoreProg` executes only 1 store per branch and passes `FairPrRAMDecidesInTime` in 4 steps at
every word width `w ≥ 1`, yet fails `RandRunsInWriteSet` at `W.card ≤ 1` (and hence fails
`FairPrRAMDecidesInTimeAndSpace` at `space = 1`) because its two fair coin branches write to
distinct addresses `{0}` and `{1}`. -/
example :
    FairPrRAMDecidesInTime coinStoreProg (fun _ a => (encBits a).map Bool.toNat) Set.univ
      (fun _ _ => 4) (fun _ w => 1 ≤ w) ∧
    (¬∃ W : Finset ℕ,
      RandRunsInWriteSet 2 coinStoreProg W 4 (.running (.init [])) ∧ W.card ≤ 1) ∧
    ¬FairPrRAMDecidesInTimeAndSpace coinStoreProg (fun _ a => (encBits a).map Bool.toNat) Set.univ
      (fun _ _ => 4) (fun _ _ => 1) (fun _ w => 1 ≤ w) := by
  have hstep0 (w : ℕ) (hw : 1 ≤ w) (input : List ℕ) :
      stepRand w coinStoreProg (.running (.init input)) =
        pure (.running ⟨1, (Data.init input).set 1 1⟩) :=
    stepRand_op (show coinStoreProg[0]? = some (.op (.const 1 1)) from rfl)
      (Data.put_of_fits (fits_one (by omega)))
  have hstep2 (w : ℕ) (d : Data 2) :
      stepRand w coinStoreProg (.running ⟨2, d⟩) =
        pure (.running ⟨3, d.write (d.regs 0) (d.regs 1)⟩) :=
    stepRand_op (show coinStoreProg[2]? = some (.op (.store 0 1)) from rfl) rfl
  have hstep3 (w : ℕ) (d : Data 2) :
      stepRand w coinStoreProg (.running ⟨3, d⟩) = pure (.halted (d.regs 1) d) :=
    stepRand_halt (show coinStoreProg[3]? = some (.halt 1) from rfl)
  have hdecTime : FairPrRAMDecidesInTime coinStoreProg (fun _ a => (encBits a).map Bool.toNat)
      Set.univ (fun _ _ => 4) (fun _ w => 1 ≤ w) := by
    intro a w hw _
    set input := (encBits a).map Bool.toNat
    set d1 : Data 2 := (Data.init input).set 1 1
    have hd1_reg1 : d1.regs 1 = 1 := by simp [d1, Data.set]
    have hstep1 := stepRand_rand_of_fits (w := w) (p := coinStoreProg) (s := ⟨1, d1⟩)
      (show coinStoreProg[1]? = some (.rand 0 1) from rfl) (hd1_reg1.symm ▸ fits_one (by omega))
    rw [hd1_reg1] at hstep1
    have hrun4 : runRand w coinStoreProg 4 (.running (.init input)) =
        (Cslib.ProbComp.unifFin 1 >>= fun k =>
          pure (.halted 1 ((d1.set 0 k.val).write
            ((d1.set 0 k.val).regs 0) ((d1.set 0 k.val).regs 1)))) := by
      rw [runRand_succ, hstep0 w hw input, pure_bind, runRand_succ, hstep1, bind_assoc]
      refine congrArg (Cslib.ProbComp.unifFin 1 >>= ·) (funext fun k => ?_)
      have hreg1 : ((d1.set 0 k.val).write
          ((d1.set 0 k.val).regs 0) ((d1.set 0 k.val).regs 1)).regs 1 = 1 := by
        simp [Data.write, Data.set, d1]
      rw [pure_bind, runRand_succ, hstep2 w _, pure_bind, runRand_succ, hstep3 w _,
        pure_bind, runRand_zero, hreg1]
    have hhalt : RandHaltsWithin w coinStoreProg (.init input) 4 := by
      intro cfg hcfg
      rw [hrun4, Cslib.OracleComp.mem_supportWith_bind_iff] at hcfg
      obtain ⟨k, -, hcfg⟩ := hcfg
      exact ⟨1, _, Cslib.OracleComp.eq_of_mem_supportWith_pure hcfg⟩
    have hfair : RandFairCoins w coinStoreProg 4 (.running (.init input)) := by
      refine ⟨trivial, fun cfg1 hcfg1 => ?_⟩
      cases Cslib.OracleComp.eq_of_mem_supportWith_pure (hstep0 w hw input ▸ hcfg1)
      refine ⟨hd1_reg1, fun cfg2 hcfg2 => ?_⟩
      rw [hstep1, Cslib.OracleComp.mem_supportWith_bind_iff] at hcfg2
      obtain ⟨k, -, hcfg2⟩ := hcfg2
      cases Cslib.OracleComp.eq_of_mem_supportWith_pure hcfg2
      refine ⟨trivial, fun cfg3 hcfg3 => ?_⟩
      cases Cslib.OracleComp.eq_of_mem_supportWith_pure (hstep2 w _ ▸ hcfg3)
      refine ⟨trivial, fun cfg4 hcfg4 => ?_⟩
      cases Cslib.OracleComp.eq_of_mem_supportWith_pure (hstep3 w _ ▸ hcfg4)
      trivial
    refine ⟨hhalt, hfair, iff_of_true trivial ?_⟩
    have hprob : randAcceptProb w coinStoreProg 4 input = 1 := by
      simp only [randAcceptProb, evalRand, hrun4, Cslib.ProbComp.eval_bind,
        Cslib.ProbComp.eval_pure, PMF.map_bind, PMF.pure_map, RandCfg.isAccept,
        PMF.bind_const, PMF.pure_apply_self, ENNReal.toReal_one]
    rw [hprob]
    norm_num
  have hnoW : ¬∃ W : Finset ℕ,
      RandRunsInWriteSet 2 coinStoreProg W 4 (.running (.init [])) ∧ W.card ≤ 1 := by
    rintro ⟨W, hW, hcard⟩
    set d1 : Data 2 := (Data.init []).set 1 1
    have hd1_reg1 : d1.regs 1 = 1 := by simp [d1, Data.set]
    have hW1 : RandRunsInWriteSet 2 coinStoreProg W 3 (.running ⟨1, d1⟩) :=
      hW.2 (.running ⟨1, d1⟩) (by rw [hstep0 2 (by decide) []]; rfl)
    have hmem (b : Bool) :
        .running ⟨2, d1.set 0 b.toNat⟩ ∈ (stepRand 2 coinStoreProg (.running ⟨1, d1⟩)).support := by
      have hfb := fairBranch_mem_support (w := 2) (p := coinStoreProg) (u := .running ⟨1, d1⟩)
        hd1_reg1 b
      simpa [fairBranch, coinStoreProg, Fits] using hfb
    have h0W : 0 ∈ W := by
      have hsub := (hW1.2 _ (hmem false)).1
      exact hsub (by simp [probes, coinStoreProg, Op.probes, Probe.writes, Data.set])
    have h1W : 1 ∈ W := by
      have hsub := (hW1.2 _ (hmem true)).1
      exact hsub (by simp [probes, coinStoreProg, Op.probes, Probe.writes, Data.set])
    have h2le : 2 ≤ W.card :=
      (Finset.card_le_card (Finset.insert_subset h0W
        (Finset.singleton_subset_iff.mpr h1W))).trans_eq' (by decide)
    omega
  refine ⟨hdecTime, hnoW, fun hsp => ?_⟩
  obtain ⟨W, -, hW, -, hcard, -⟩ := hsp [] 2 (by decide) (by decide)
  exact hnoW ⟨W, hW, hcard⟩

example : palindromeLang ∈ PrTISP_RAM .additive encBits id (fun _ => 1) :=
  FairPrTISP_RAM_subset_PrTISP_RAM
    (RAMTISP_subset_FairPrTISP_RAM palindrome_mem_RAMTISP_additive_linear_const)

example : palindromeLang ∈ FairPrTISP_RAM .additive encBits (fun n => n + 1) (fun n => n + 1) :=
  FairPrTISP_RAM_mono (t₁ := id) (s₁ := fun _ => 1) (fun _ => Nat.le_succ _)
    (fun n => Nat.le_add_left 1 n)
    (RAMTISP_subset_FairPrTISP_RAM palindrome_mem_RAMTISP_additive_linear_const)

example : oddPrimesUpTo 7 = {3, 5, 7} := by decide
example : oddPrimorial 7 = 105 := by decide
example : 0 < oddPrimorial 0 := oddPrimorial_pos 0
example : 8 * 2 ^ 0 < oddPrimorial 8194 := eight_mul_two_pow_lt_oddPrimorial 0

example : crtCofactor {3, 5, 7} 3 = 35 := by decide
example : crtInv {3, 5, 7} 3 = 2 := by
  rw [crtInv_eq_pow_sub_two (by decide) (by decide)]
  decide
example : isPrimRoot 7 3 := by decide
example :
    ∃ K : ℤ,
      ∑ p ∈ ({3, 5} : Finset ℕ), (crtResidue {3, 5} 1 p : ℚ) / (p : ℚ) =
        (1 : ℚ) / ((∏ p ∈ ({3, 5} : Finset ℕ), p : ℕ) : ℚ) + (K : ℚ) :=
  crt_circle_identity (by decide) 1

example : crtPrecBits 1 = 6 := by decide
example : inPosBand 6 6 := by decide
example : inMidBand 6 6 := by decide
example : ¬inPosBand 6 4 := by decide
example : inPosBand 4 2 := by decide
example : inMidBand 4 2 := by decide
example : ¬inPosBand 4 5 := by decide
example : ¬inMidBand 4 15 := by decide
example : ¬inMidBand 4 20 := by decide
example : ¬inMidBand 0 1 := by decide

example :
    ∃ k ≤ 2 * 5,
      (∀ j < k,
        ¬inMidBand (crtPrecBits 5) (crtDoublingSum 5 (crtPrecBits 5) 1 j % 2 ^ crtPrecBits 5)) ∧
      inPosBand (crtPrecBits 5) (crtDoublingSum 5 (crtPrecBits 5) 1 k % 2 ^ crtPrecBits 5) :=
  (crt_doubling_sign_recovery_iff (by decide : 1 ≤ 5) (X := 1) (by decide)).mp (by decide)

example :
    ¬∃ k ≤ 2 * 5,
      (∀ j < k,
        ¬inMidBand (crtPrecBits 5)
          (crtDoublingSum 5 (crtPrecBits 5) (-1) j % 2 ^ crtPrecBits 5)) ∧
      inPosBand (crtPrecBits 5)
        (crtDoublingSum 5 (crtPrecBits 5) (-1) k % 2 ^ crtPrecBits 5) := by
  intro h
  have : (0 : ℤ) < -1 :=
    (crt_doubling_sign_recovery_iff (by decide : 1 ≤ 5) (X := -1) (by decide)).mpr h
  omega

/-- Non-vacuous uniqueness witness at `Y = 5, B = crtPrecBits 5, X = 1`: combining
`crt_doubling_sign_recovery_iff` and `crt_doubling_first_unique` gives a unique doubling step `k`
whose dyadic CRT sum first enters `inMidBand` and lies in `inPosBand`. -/
example :
    ∃! k : ℕ,
      (∀ j < k,
        ¬inMidBand (crtPrecBits 5) (crtDoublingSum 5 (crtPrecBits 5) 1 j % 2 ^ crtPrecBits 5)) ∧
      inPosBand (crtPrecBits 5) (crtDoublingSum 5 (crtPrecBits 5) 1 k % 2 ^ crtPrecBits 5) := by
  obtain ⟨k, _, hk⟩ :=
    (crt_doubling_sign_recovery_iff (by decide : 1 ≤ 5) (X := 1) (by decide)).mp (by decide)
  exact ⟨k, hk, fun _ hk' => crt_doubling_first_unique hk' hk⟩

end CslibFrontierTests.ArithmeticNepomnjascii.CRT

namespace CslibFrontierTests.PPSTSegregator

open Finset Cslib.Complexity.PPST Cslib.Complexity.HPV Turing.MultiTapePTM

/-- Positive witness: maximal 5-edge outerplanar DAG on `Fin 4` is non-crossing, obeys the
`2 * m` edge bound, and condenses to a non-crossing relation on `Fin 2`. -/
example :
    let R : Fin 4 → Fin 4 → Prop := fun u v =>
      u.val + 1 = v.val ∨ (u.val = 0 ∧ v.val = 2) ∨ (u.val = 0 ∧ v.val = 3)
    haveI : DecidableRel R := fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))
    IsNonCrossing R ∧
      #(univ.filter fun p : Fin 4 × Fin 4 => R p.1 p.2) ≤ 2 * 4 ∧
      IsNonCrossing (fun p q : Fin 2 =>
        p < q ∧ ∃ u v : Fin 4, u.val / 2 = p.val ∧ v.val / 2 = q.val ∧ R u v) := by
  intro R
  have hnc : IsNonCrossing R := by
    refine ⟨fun u v h => ?_, fun u₁ v₁ u₂ v₂ h₁ h₂ hc => ?_⟩
    · fin_cases u <;> fin_cases v <;> simp_all [R]
    · fin_cases u₁ <;> fin_cases v₁ <;> fin_cases u₂ <;> fin_cases v₂ <;> simp_all [R]
  exact ⟨hnc, card_edges_nonCrossing_le R hnc, isNonCrossing_condense hnc⟩

/-- Model boundary: a crossing pair `(0, 2)` and `(1, 3)` is rejected by `IsNonCrossing`. -/
example : ¬ IsNonCrossing (fun u v : Fin 4 => (u.val = 0 ∧ v.val = 2) ∨ (u.val = 1 ∧ v.val = 3)) :=
  fun h => h.2 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩
    (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) (by decide)

/-- Model boundary: a self-loop `(0, 0)` is rejected by `IsNonCrossing`. -/
example : ¬ IsNonCrossing (fun u v : Fin 2 => u = 0 ∧ v = 0) :=
  fun h => lt_irrefl (0 : Fin 2) (h.1 0 0 ⟨rfl, rfl⟩)

/-- Spine edge `(0, 1)`, right-excursion edge `(0, 4)`, and ancestor-cone order property on a
concrete 5-epoch work-tape excursion schedule. -/
example :
    let σ : Schedule 1 5 := fun e _ =>
      match e.val with
      | 0 | 1 => SignType.pos
      | 2 | 3 => SignType.neg
      | _ => SignType.zero
    let G := scheduleMultiPushdownGraph σ
    G.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
      G.Adj ⟨0, by decide⟩ ⟨4, by decide⟩ ∧
      ∀ u ∈ ancestorsAvoiding G ({⟨1, by decide⟩} : Finset (Fin 5)) ⟨4, by decide⟩,
        u ≤ ⟨4, by decide⟩ := by
  intro σ G
  have hprev :
      prevSlot σ ⟨4, by decide⟩ 0 ⟨0, by decide⟩ = some (⟨0, by decide⟩, ⟨0, by decide⟩) := by
    rw [prevSlot_eq_some_iff]
    refine ⟨by decide, ?_, fun j h0j hj4 => ?_⟩
    · simp [portBlock, scheduleBlock, σ]
    · fin_cases j <;> simp [InWindow, portBlock, scheduleBlock, σ] at h0j hj4 ⊢
  exact ⟨scheduleMultiPushdownGraph_adj_of_succ σ rfl,
    scheduleMultiPushdownGraph_adj_of_prevSlot σ hprev,
    fun _ hu => le_of_mem_ancestorsAvoiding G _ hu⟩

/-- External `module` callers can eliminate `ancestorsAvoiding` via `mem_ancestorsAvoiding_iff`:
every proper ancestor `u ≠ v` in `ancestorsAvoiding G J v` avoids `J`. -/
example {r N : ℕ} (G : MultiPushdownGraph r N) (J : Finset (Fin N)) {u v : Fin N}
    (hu : u ∈ ancestorsAvoiding G J v) (hne : u ≠ v) : u ∉ J := by
  induction vn : v.val using Nat.strong_induction_on generalizing v with
  | ind n ih =>
    rcases (mem_ancestorsAvoiding_iff G J u v).mp hu with rfl | ⟨w, hadj, hwJ, huw⟩
    · exact absurd rfl hne
    · by_cases huw_eq : u = w
      · exact huw_eq ▸ hwJ
      · exact ih w.val (vn ▸ G.lt_of_adj hadj) huw huw_eq rfl

/-- External `module` callers can refute non-edges of `scheduleMultiPushdownGraph` via
`scheduleMultiPushdownGraph_adj_iff` and `scheduleMultiPushdownGraph_edge_iff`: for a rightward
3-epoch schedule (`k = 1, q = 3`), there is no edge `(0, 2)`, and spine edge `(0, 1)` does not
appear in non-zero layer `1`. -/
example :
    let σ : Schedule 1 3 := fun _ _ => SignType.pos
    ¬ (scheduleMultiPushdownGraph σ).Adj ⟨0, by decide⟩ ⟨2, by decide⟩ ∧
      ¬ (scheduleMultiPushdownGraph σ).edge ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ := by
  intro σ
  refine ⟨?_, ?_⟩
  · rw [scheduleMultiPushdownGraph_adj_iff]
    rintro (h | ⟨ℓ, η, η', hprev⟩)
    · simp at h
    · obtain ⟨-, hpb, hbetween⟩ := prevSlot_eq_some_iff.mp hprev
      have hmid := hbetween ⟨1, by decide⟩ (by decide) (by decide)
      fin_cases ℓ
      fin_cases η <;> fin_cases η' <;>
        simp [InWindow, portBlock, scheduleBlock, σ] at hpb hmid
  · rw [scheduleMultiPushdownGraph_edge_iff]
    simp

example : ∃ N₀ : ℕ, ∃ _ : 1 ≤ N₀, ∀ (N : ℕ) (_ : N₀ ≤ N) (G : MultiPushdownGraph 1 N),
    ∃ J : Finset (Fin N),
      ⟨N - 1, by omega⟩ ∈ J ∧
      #J ≤ 8 * (1 + 1) * N / (Nat.logStar N + 1) + 2 ∧
      ∀ v : Fin N, #(ancestorsAvoiding G J v) ≤ 1 + 16 * 1 * N / (Nat.logStar N + 1) :=
  exists_segregator_multiPushdown_logStar (r := 1)

/-- Boundary case `r = 0`: edgeless graphs admit the trivial singleton segregator `{N - 1}`. -/
example : ∃ N₀ : ℕ, ∃ _ : 1 ≤ N₀, ∀ (N : ℕ) (_ : N₀ ≤ N) (G : MultiPushdownGraph 0 N),
    ∃ J : Finset (Fin N),
      ⟨N - 1, by omega⟩ ∈ J ∧
      #J ≤ 8 * (0 + 1) * N / (Nat.logStar N + 1) + 2 ∧
      ∀ v : Fin N, #(ancestorsAvoiding G J v) ≤ 1 + 16 * 0 * N / (Nat.logStar N + 1) :=
  exists_segregator_multiPushdown_logStar (r := 0)

end CslibFrontierTests.PPSTSegregator

namespace CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.BoundedGuessSeparation

open Cslib.Complexity Turing.MultiTapeTM

/-- Non-constant language of odd-parity bitstrings (`[true]` is in, `[]` and `[false]` are out;
every input bit affects membership). -/
private def parityLang : Set (List Bool) :=
  {x | x.foldl xor false = true}

/-- Linear-time verifier on `(x, w)` reading all bits of `x` to compute its parity and folding the
first `k` bits of `w` with `stepOdd` / `stepEven`. -/
private def parityPrefixVerifier (k : ℕ) (stepOdd stepEven : Bool → Bool → Bool)
    (initOdd initEven : Bool) (p : List Bool × List Bool) : Bool :=
  if p.1.foldl xor false then
    (p.2.take k).foldl stepOdd initOdd
  else
    (p.2.take k).foldl stepEven initEven

/-- Input- and witness-reading verifier on `(x, w)`: accepts iff `x` has odd parity and the first
bit of `w` is `true`. -/
private abbrev parityOneBitVerifier : List Bool × List Bool → Bool :=
  parityPrefixVerifier 1 (· || ·) (fun _ _ => false) false false

/-- Input- and witness/coin-reading verifier on `(x, w)`: on odd-parity `x` it outputs the OR of
the first two bits of `w`; on even-parity `x` it outputs their AND. -/
private abbrev parityTwoBitVerifier : List Bool × List Bool → Bool :=
  parityPrefixVerifier 2 (· || ·) (· && ·) false true

private theorem parityPrefixVerifier_decidable (k : ℕ) (stepOdd stepEven : Bool → Bool → Bool)
    (initOdd initEven : Bool) :
    ∃ c₁ c₂ : ℕ, 0 < c₁ ∧ ∃ s : ℕ → ℕ,
      DecidableInTimeAndSpace
        {p : List Bool × List Bool |
          parityPrefixVerifier k stepOdd stepEven initOdd initEven p = true}
        (encProd encBits encBits)
        (fun p => c₁ * id (encBits p.1).length + c₂)
        (fun p => s (encProd encBits encBits p).length) := by
  have hpar :=
    (ComputableInOWithOutput.foldl_bits_finite encBool xor false).comp
      (ComputableInOWithOutput.fstAfterFrame encBits encBits)
  have htake :=
    ComputableInOWithOutput.takeAfterFrame
      (ComputableInOWithOutput.constZero (encIn := encBits) (encMid := encUnary) k)
  have hodd := (ComputableInOWithOutput.foldl_bits_finite encBool stepOdd initOdd).comp htake
  have heven := (ComputableInOWithOutput.foldl_bits_finite encBool stepEven initEven).comp htake
  have hV :
      ComputableInOWithOutput (parityPrefixVerifier k stepOdd stepEven initOdd initEven)
        (encProd encBits encBits) encBool (fun p => p.1.length) (fun p => p.1.length) := by
    refine (hpar.ite hodd heven).mono (k + 4) (fun p => ?_) (fun p => ?_)
    · have hlen : (p.2.take k).length ≤ k := List.length_take_le k p.2
      simp only [encBits_apply, Nat.add_mul, Nat.mul_add, Nat.mul_one]
      split_ifs <;> omega
    · simp only [encBits_apply, Nat.add_mul, Nat.mul_add, Nat.mul_one]
      split_ifs <;> omega
  obtain ⟨c, hc, _⟩ := hV
  refine ⟨c + 1, c + 1, Nat.succ_pos c, fun n => (c + 1) * n + (c + 1), ?_⟩
  refine decidableInTimeAndSpace_iff.mpr
    ⟨parityPrefixVerifier k stepOdd stepEven initOdd initEven,
      hc.mono (fun p => ?_) (fun p => ?_), fun _ => Iff.rfl⟩
  · simp only [id_eq, encBits_apply, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    omega
  · have hlen : p.1.length ≤ (encProd encBits encBits p).length := by
      simp only [encProd_apply, encBits_apply, List.length_append, length_delimit]
      omega
    calc c * (p.1.length + 1)
        ≤ (c + 1) * (p.1.length + 1) := Nat.mul_le_mul_right _ (Nat.le_succ c)
      _ ≤ (c + 1) * ((encProd encBits encBits p).length + 1) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right hlen 1)
      _ = (c + 1) * (encProd encBits encBits p).length + (c + 1) := Nat.mul_succ _ _

/-- Non-vacuity of `SigmaKTIMEGUESS 1`: odd-parity bitstrings lie in
`SigmaKTIMEGUESS 1 encBits id (fun _ => 1)` via `parityOneBitVerifier` (`c₁ > 0`, linear space),
reading all bits of `x` and the 1-bit witness `w`. -/
example :
    [true] ∈ parityLang ∧ [false] ∉ parityLang ∧
      parityOneBitVerifier ([true], [true]) = true ∧
      parityOneBitVerifier ([true], [false]) = false ∧
      parityLang ∈ SigmaKTIMEGUESS 1 encBits id (fun _ => 1) := by
  obtain ⟨c₁, c₂, -, s, hdec⟩ :=
    parityPrefixVerifier_decidable 1 (· || ·) (fun _ _ => false) false false
  refine ⟨by simp [parityLang], by simp [parityLang], rfl, rfl,
    mem_SigmaKTIMEGUESS_one_iff.mpr ⟨parityOneBitVerifier, ⟨c₁, c₂, s, hdec⟩, fun x => ?_⟩⟩
  cases hx : x.foldl xor false
  · refine iff_of_false (by simp [parityLang, hx]) fun ⟨w, hw, hVw⟩ => ?_
    rcases List.length_eq_one_iff.mp hw with ⟨b, rfl⟩
    simp [parityOneBitVerifier, parityPrefixVerifier, hx] at hVw
  · refine iff_of_true (by simp [parityLang, hx]) ⟨[true], rfl, ?_⟩
    simp [parityOneBitVerifier, parityPrefixVerifier, hx]

/-- Non-vacuity of `SigmaKTIMEGUESS 2`: odd-parity bitstrings lie in
`SigmaKTIMEGUESS 2 encBits id (fun _ => 1)` via `parityTwoBitVerifier`, reading all bits of `x`
and both alternating witness blocks (`[false]` still has an accepting witness `[true, true]`, so
the universal block genuinely separates). -/
example :
    [true] ∈ parityLang ∧ [false] ∉ parityLang ∧
      parityTwoBitVerifier ([false], [true, true]) = true ∧
      parityLang ∈ SigmaKTIMEGUESS 2 encBits id (fun _ => 1) := by
  obtain ⟨c₁, c₂, -, s, hdec⟩ := parityPrefixVerifier_decidable 2 (· || ·) (· && ·) false true
  refine ⟨by simp [parityLang], by simp [parityLang], rfl,
    mem_SigmaKTIMEGUESS_iff.mpr ⟨parityTwoBitVerifier, ⟨c₁, c₂, s, hdec⟩, fun x => ?_⟩⟩
  simp only [List.replicate_succ, List.replicate_zero, alternation_true_cons,
    alternation_false_cons, alternation_nil, List.append_nil]
  cases hx : x.foldl xor false
  · refine iff_of_false (by simp [parityLang, hx]) fun ⟨w₁, hw₁, hall⟩ => ?_
    rcases List.length_eq_one_iff.mp hw₁ with ⟨b₁, rfl⟩
    have hfalse := hall [false] rfl
    simp [parityTwoBitVerifier, parityPrefixVerifier, hx] at hfalse
  · refine iff_of_true (by simp [parityLang, hx]) ⟨[true], rfl, fun w₂ hw₂ => ?_⟩
    rcases List.length_eq_one_iff.mp hw₂ with ⟨b₂, rfl⟩
    simp [parityTwoBitVerifier, parityPrefixVerifier, hx]

/-- Non-vacuity of `BPTIMERAND`: odd-parity bitstrings lie in `BPTIMERAND encBits id (fun _ => 2)`
via `parityTwoBitVerifier` with genuine two-sided error (`3/4` acceptance on odd-parity inputs and
`1/4` acceptance on even-parity inputs). -/
example :
    acceptCount parityTwoBitVerifier [true] 2 = 3 ∧
      acceptCount parityTwoBitVerifier [false] 2 = 1 ∧
      parityLang ∈ BPTIMERAND encBits id (fun _ => 2) := by
  have hacc_odd (x : List Bool) (hx : x.foldl xor false = true) :
      acceptCount parityTwoBitVerifier x 2 = 3 := by
    have hcongr : acceptCount parityTwoBitVerifier x 2 =
        (Finset.univ.filter fun w : Fin 2 → Bool => (w 0 || w 1) = true).card := by
      simp [acceptCount, parityTwoBitVerifier, parityPrefixVerifier, hx, List.ofFn_succ]
    rw [hcongr]
    decide
  have hacc_even (x : List Bool) (hx : x.foldl xor false = false) :
      acceptCount parityTwoBitVerifier x 2 = 1 := by
    have hcongr : acceptCount parityTwoBitVerifier x 2 =
        (Finset.univ.filter fun w : Fin 2 → Bool => (w 0 && w 1) = true).card := by
      simp [acceptCount, parityTwoBitVerifier, parityPrefixVerifier, hx, List.ofFn_succ]
    rw [hcongr]
    decide
  obtain ⟨c₁, c₂, -, s, hdec⟩ := parityPrefixVerifier_decidable 2 (· || ·) (· && ·) false true
  refine ⟨hacc_odd [true] rfl, hacc_even [false] rfl,
    mem_BPTIMERAND_iff.mpr ⟨parityTwoBitVerifier, ⟨c₁, c₂, s, hdec⟩, fun x => ?_⟩⟩
  cases hx : x.foldl xor false
  · refine ⟨fun h => by simp [parityLang, hx] at h, fun _ => ?_⟩
    rw [hacc_even x hx]
    omega
  · refine ⟨fun _ => ?_, fun h => (h (by simp [parityLang, hx])).elim⟩
    rw [hacc_odd x hx]
    omega

end CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.BoundedGuessSeparation

namespace CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.SigmaKTIMEBoundary

open Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Positive witness: composing `PPST.DTIME_mul_logStar_subset_SigmaFourTIME_id` with
`SigmaKTIME_id_subset_ATIME` embeds `DTIME(n · (Nat.logStar n + 1))` into native `ATIME(n)`. -/
example : DTIME encBits (fun n => n * (Nat.logStar n + 1)) ⊆ ATIME encBits id :=
  PPST.DTIME_mul_logStar_subset_SigmaFourTIME_id.trans SigmaKTIME_id_subset_ATIME

/-- Two-state transducer emitting the leading run of `true` bits of a word (unary prefix count). -/
private def leadingTrueT : Transducer Bool Bool where
  q₀ := true
  step
    | true, true => (true, [true])
    | true, false => (false, [])
    | false, _ => (false, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private lemma leadingTrueT_run_false (w : List Bool) : leadingTrueT.run false w = [] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Transducer.run_cons]
    exact ih

private lemma leadingTrueT_run_true (w : List Bool) :
    leadingTrueT.run true w = encUnary (w.takeWhile id).length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · rw [Transducer.run_cons]
      simpa [leadingTrueT, List.takeWhile, encUnary_apply] using leadingTrueT_run_false w
    · rw [Transducer.run_cons]
      simpa [leadingTrueT, List.takeWhile, encUnary_apply, List.replicate_succ] using
        congrArg (true :: ·) ih

/-- Boundary witness for non-time-constructible bounds in `SigmaKTIME`: for every `k ≥ 1`
(including `k = 4` as in `PPST.DTIME_subset_SigmaFourTIME_div_logStar`), there exists a bound
`t : ℕ → ℕ` with `∀ n, n ≤ t n` such that the undecidable `selfHaltingProblem` lies in
`SigmaKTIME k encBits t` (via the free unary clock supplied by `L ≥ c * t n + c`) while lying
outside native `ATIME encBits t`. -/
example (k : ℕ) (hk : 0 < k) :
    ∃ t : ℕ → ℕ, (∀ n, n ≤ t n) ∧
      selfHaltingProblem ∈ SigmaKTIME k encBits t ∧
      selfHaltingProblem ∉ ATIME encBits t := by
  classical
  let P : List Bool × ℕ → Bool :=
    fun q => (universal (decodeDesc q.1, q.1.map eBit, q.2)).2
  have hP_poly : ComputableInPolyTime P (encProd encBits encUnary) encBool := by polytime [P]
  obtain ⟨d, e, hP_deg⟩ := hP_poly.exists_degree
  have hP_inO : ComputableInOWithOutput P (encProd encBits encUnary) encBool
      (fun q => ((encProd encBits encUnary q).length + 1) ^ d)
      (fun q => ((encProd encBits encUnary q).length + 1) ^ d) := hP_deg.inO
  have hpref : ComputableInOWithOutput (fun w : List Bool => (w.takeWhile id).length)
      encBits encUnary (fun w => w.length) (fun w => w.length) :=
    (ComputableInDegree.of_transducer leadingTrueT fun w =>
      (leadingTrueT_run_true w).symm).inO_one
  let g : List Bool × List Bool → List Bool × ℕ := fun p => (p.1, (p.2.takeWhile id).length)
  have hg : ComputableInOWithOutput g (encProd encBits encBits) (encProd encBits encUnary)
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) :=
    ((ComputableInOWithOutput.fst encBits encBits).prod
      (hpref.comp_linear (ComputableInOWithOutput.snd encBits encBits))).mono 8
      (fun _ => by omega) (fun _ => by omega)
  have hV := hP_inO.comp hg
  let uOf (x : List Bool) : ℕ :=
    if hx : x ∈ selfHaltingProblem then Classical.choose hx else 0
  let need (x : List Bool) : ℕ :=
    ((encProd encBits encUnary (x, uOf x)).length + 1) ^ d + uOf x + 1
  let t : ℕ → ℕ := fun n =>
    max n ((Finset.univ : Finset (Fin n → Bool)).sup fun f => need (List.ofFn f))
  refine ⟨t, fun n => le_max_left _ _, ?_, fun hATIME => ?_⟩
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    refine mem_SigmaKTIME_of_honest_time_le hk (c := 1) (K := 2) hV
      (fun x hx L hL => ?_) (fun x L _ hAlt => ?_)
    · have hfx : List.ofFn (fun i : Fin x.length => x[i]) = x := List.ofFn_getElem
      have hneed_le : need x ≤ t x.length := by
        refine le_trans ?_ (le_max_right _ _)
        simpa only [hfx] using Finset.le_sup (f := fun f : Fin x.length → Bool =>
          need (List.ofFn f)) (Finset.mem_univ (fun i : Fin x.length => x[i]))
      have hu_lt : uOf x + 1 ≤ L := by
        simp only [encBits_apply, one_mul] at hL
        have : uOf x + 1 ≤ need x := by dsimp only [need]; omega
        omega
      let w1 : List Bool :=
        List.replicate (uOf x) true ++ false :: List.replicate (L - uOf x - 1) false
      have hw1_len : w1.length = L := by
        simp only [w1, List.length_append, List.length_replicate, List.length_cons]
        omega
      have htake (r : List Bool) : ((w1 ++ r).takeWhile id).length = uOf x := by
        have htw : (w1 ++ r).takeWhile id = List.replicate (uOf x) true := by
          simp only [w1, List.append_assoc, List.cons_append]
          rw [List.takeWhile_append_of_pos (by simp),
            List.takeWhile_cons_of_neg (by decide), List.append_nil]
        rw [htw, List.length_replicate]
      rw [List.replicate_succ, alternation_true_cons]
      refine ⟨w1, hw1_len, (alternation_const.mpr trivial).mono fun r _ => ?_⟩
      refine ⟨?_, ?_⟩
      · have hspec : (simulate (decodeDesc x) (x.map eBit) (uOf x)).2 = true := by
          simpa only [uOf, hx, ↓reduceDIte] using Classical.choose_spec hx
        simpa only [Function.comp_apply, g, P, htake r, universal] using hspec
      · have hL_le : L ≤ (encProd encBits encBits (x, w1 ++ r)).length := by
          simp only [encProd_apply, encBits_apply, List.length_append, length_delimit, hw1_len]
          omega
        have hpow_le : ((encProd encBits encUnary (x, uOf x)).length + 1) ^ d ≤ L := by
          simp only [encBits_apply, one_mul] at hL
          have : ((encProd encBits encUnary (x, uOf x)).length + 1) ^ d ≤ need x := by
            dsimp only [need]
            omega
          omega
        simp only [g, htake r]
        omega
    · exact alternation_const.mp (hAlt.mono fun w hw =>
        ⟨(w.takeWhile id).length, by simpa only [Function.comp_apply, g, P, universal] using hw⟩)
  · obtain ⟨_, _, _, hdec⟩ := ATIME_subset_DSPACE hATIME
    exact not_isDecidable_selfHaltingProblem ⟨_, _, hdec⟩

end CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.SigmaKTIMEBoundary
