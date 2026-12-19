/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.FinalStage
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.Params
public import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.StageDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.Internal
import CslibFrontier.Computability.Circuit.Boolean.Formula.TalSubcubicSharpSAT.BatchEval.ShrinkRound
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-round shrinkage trajectory and exact `#SAT` correctness for Tal `#FormulaSAT`

Tracks per-round invariants and geometric decay across `Nat.log 2 (n + 4)` iterations of
`shrinkRound` (`shrinkRound_trajectory`), yielding `talSharpSAT_eq_satCount` and
`talSharpSAT_le_two_pow`.
-/

public section

namespace Cslib.Circuits.Boolean.TalSubcubicSharpSAT

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Formula.Hastad
open Turing.MultiTapeTM Finset Function BatchEval.Internal
open scoped BigOperators BatchEval.Internal

private theorem talParams_hm1 {q C_nat n : ℕ} (hp : TalParamsOK q C_nat n) : 1 ≤ talM q n :=
  Nat.one_le_pow _ _ hp.hm1

private theorem talParams_hstop200 {q C_nat n : ℕ} (hp : TalParamsOK q C_nat n) :
    200 ≤ talStop q n :=
  (Nat.le_mul_of_pos_right 200 (talParams_hm1 hp)).trans
    (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (one_le_talK n)))

private theorem talParams_hn16 {q C_nat n : ℕ} (hp : TalParamsOK q C_nat n) : 16 ≤ n := by
  have h2a : 2 ≤ 2 ^ talA n := Nat.le_self_pow (Nat.ne_of_gt (one_le_talA n)) 2
  nlinarith [talParams_hstop200 hp, hp.hstop_lt_n]

local grind_pattern talParams_hstop200 => TalParamsOK q C_nat n, talStop q n
local grind_pattern talParams_hn16 => TalParamsOK q C_nat n

private theorem exp_neg_le_inv_two_pow (r : ℕ) :
    Real.exp (-(r : ℝ)) ≤ ((2 ^ r : ℕ) : ℝ)⁻¹ := by
  rw [Real.exp_neg, Nat.cast_pow, Nat.cast_ofNat, ← mul_one (r : ℝ), Real.exp_natCast_mul]
  exact inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) r)

private theorem roundBX_two_mul_le (q C_nat n nCur lCur : ℕ) (table : List MinNnfEntry) :
    ((2 * roundBX q C_nat ⟨⟨n, table⟩, nCur, lCur⟩ : ℕ) : ℝ) ≤
      (6 * (C_nat : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ) * (lCur : ℝ) + 32 := by
  set eShrink := 2 * talA n - (talA n / (2 * q) + 1)
  have hdiv : (((3 * C_nat * lCur) / 2 ^ eShrink : ℕ) : ℝ) ≤
      (3 * (C_nat : ℝ) * (lCur : ℝ)) / (2 ^ eShrink : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      (Nat.cast_div_le : (((3 * C_nat * lCur) / 2 ^ eShrink : ℕ) : ℝ) ≤ _)
  dsimp only [roundBX]
  cast_linarith [hdiv, show 2 * ((3 * (C_nat : ℝ) * (lCur : ℝ)) / (2 ^ eShrink : ℝ)) =
    (6 * (C_nat : ℝ)) / (2 ^ eShrink : ℝ) * (lCur : ℝ) by ring]

private theorem tal_binom_tail_le_quarter {q n n' : ℕ} (hm1 : 1 ≤ talM q n)
    (hn'_ge : 7 * 2 ^ talA n * talStop q n ≤ n') :
    Real.exp (-((n' : ℝ) / (2 * ((2 ^ talA n : ℕ) : ℝ) ^ 2))) ≤ 1 / 4 := by
  have hnat : 4 * (2 ^ talA n) ^ 2 ≤ n' := by
    have h2a := two_pow_talA_le n
    have h3 : 8 * talK n ≤ 7 * talStop q n := by
      unfold talStop
      have := Nat.mul_le_mul (Nat.mul_le_mul_left 200 hm1)
        (Nat.le_self_pow (by decide : 5 ≠ 0) (talK n))
      omega
    have := Nat.mul_le_mul_right (2 ^ talA n) (show 4 * 2 ^ talA n ≤ 7 * talStop q n by omega)
    nlinarith
  have h2_le : (2 : ℝ) ≤ (n' : ℝ) / (2 * ((2 ^ talA n : ℕ) : ℝ) ^ 2) :=
    (le_div_iff₀ (by positivity)).2 (by cast_linarith [hnat])
  exact (Real.exp_le_exp.2 (by linarith)).trans <| (exp_neg_le_inv_two_pow 2).trans_eq (by norm_num)

private theorem tal_mcdiarmid_tail_le_inv_two_pow {q C_nat n nCur lCur : ℕ}
    (hC1 : 1 ≤ C_nat) (hp : TalParamsOK q C_nat n)
    (hnCur_ge : 8 * 2 ^ talA n * talStop q n ≤ nCur) :
    let k := talK n
    let dMax := 10 * lCur / nCur
    let bX := roundBX q C_nat ⟨⟨n, buildMinNnfTable (2 * k) (n + 64)⟩, nCur, lCur⟩
    (if dMax * lCur = 0 then (0 : ℝ)
      else Real.exp (-(2 * (bX : ℝ) ^ 2 /
        ((2 * (k : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)))))) ≤
      ((2 ^ (2 * talM q n) : ℕ) : ℝ)⁻¹ := by
  intro k dMax bX
  set a := talA n
  set m := talM q n
  set eShrink := 2 * a - (a / (2 * q) + 1)
  have hk1 : 1 ≤ k := one_le_talK n
  have hnCur_pos : 0 < nCur :=
    (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.two_pow_pos a)) (by grind)).trans_le hnCur_ge
  have hnat : 160 * m * k ^ 2 * (2 ^ a) ^ 4 ≤ nCur :=
    (Nat.mul_le_mul_left _ hp.h2a4).trans <| (Nat.le_mul_of_pos_right _ hk1).trans <|
      (show 160 * m * k ^ 2 * k ^ 2 * k ≤ 8 * 2 * talStop q n by
        change 160 * m * k ^ 2 * k ^ 2 * k ≤ 8 * 2 * (200 * m * k ^ 5)
        rw [show 160 * m * k ^ 2 * k ^ 2 * k = 160 * (m * k ^ 5) by ring,
          show 8 * 2 * (200 * m * k ^ 5) = 3200 * (m * k ^ 5) by ring]
        omega).trans <|
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8
          (Nat.le_self_pow (Nat.ne_of_gt (one_le_talA n)) 2))).trans hnCur_ge
  have hmain_r : 160 * (m : ℝ) * (k : ℝ) ^ 2 * ((2 ^ a : ℕ) : ℝ) ^ 4 ≤ (nCur : ℝ) := by
    exact_mod_cast hnat
  split_ifs with h0
  · positivity
  · have hd_pos : 0 < dMax := Nat.pos_of_ne_zero fun hd0 => h0 (by simp [hd0])
    have hl_pos : 0 < lCur := Nat.pos_of_ne_zero fun hl0 => h0 (by simp [hl0])
    have hbX_ge : (lCur : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2 ≤ (bX : ℝ) := by
      have h2e_le : 2 ^ eShrink ≤ (2 ^ a) ^ 2 := by
        rw [← pow_mul, Nat.mul_comm a 2]
        exact Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      have hnat' : lCur ≤ (2 ^ a) ^ 2 * bX :=
        (Nat.le_mul_of_pos_left lCur (by omega : 0 < 3 * C_nat)).trans <|
          (Nat.lt_mul_div_succ (3 * C_nat * lCur) (Nat.two_pow_pos eShrink)).le.trans <|
            Nat.mul_le_mul h2e_le (show (3 * C_nat * lCur) / 2 ^ eShrink + 1 ≤ bX by
              dsimp only [bX, roundBX, eShrink, a]
              omega)
      rw [div_le_iff₀ (by positivity), mul_comm]
      exact_mod_cast hnat'
    have hdMax_le_r : (dMax : ℝ) ≤ 10 * (lCur : ℝ) / (nCur : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        (Nat.cast_div_le : (((10 * lCur) / nCur : ℕ) : ℝ) ≤ _)
    have hexp_ge : ((2 * m : ℕ) : ℝ) ≤ 2 * (bX : ℝ) ^ 2 /
        ((2 * (k : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ))) := by
      rw [le_div_iff₀ (by positivity)]
      calc ((2 * m : ℕ) : ℝ) * ((2 * (k : ℝ)) ^ 2 * (4 * (dMax : ℝ) * (lCur : ℝ)))
          ≤ ((2 * m : ℕ) : ℝ) *
              ((2 * (k : ℝ)) ^ 2 * (4 * (10 * (lCur : ℝ) / (nCur : ℝ)) * (lCur : ℝ))) := by gcongr
        _ = (2 * (lCur : ℝ) ^ 2 / ((nCur : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ 4)) *
              (160 * (m : ℝ) * (k : ℝ) ^ 2 * ((2 ^ a : ℕ) : ℝ) ^ 4) := by
            push_cast
            field_simp
            ring
        _ ≤ (2 * (lCur : ℝ) ^ 2 / ((nCur : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ 4)) * (nCur : ℝ) := by gcongr
        _ = 2 * ((lCur : ℝ) / ((2 ^ a : ℕ) : ℝ) ^ 2) ^ 2 := by
            rw [div_pow, ← pow_mul]
            field_simp
        _ ≤ 2 * (bX : ℝ) ^ 2 := by gcongr
    exact (Real.exp_le_exp.2 (by linarith)).trans (exp_neg_le_inv_two_pow (2 * m))

private theorem shrinkRound_active_step {q C_nat n l0 : ℕ} (hq : 1 ≤ q)
    (hC : HastadBound q C_nat n) (hp : TalParamsOK q C_nat n)
    (nCur lCur badCount : ℕ) (goodNodes : List FormulaNode)
    (hnCur_le : nCur ≤ n) (hlCur_le : lCur ≤ l0 + 64)
    (hgd : ∀ nd ∈ goodNodes, GoodNodeInv n nCur lCur nd)
    (hglen : goodNodes.length ≤ 2 ^ (n - nCur))
    (hfl : roundStopFlag q (roundHdr
      ⟨⟨n, buildMinNnfTable (2 * talK n) (n + 64)⟩, nCur, lCur, goodNodes, badCount⟩) =
      false) :
    let table := buildMinNnfTable (2 * talK n) (n + 64)
    let st' := shrinkRound q C_nat ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩
    st'.env = ⟨n, table⟩ ∧
    st'.nCur = (nCur - nCur / 10) / (2 * 2 ^ talA n) ∧
    st'.lCur = 2 * roundBX q C_nat ⟨⟨n, table⟩, nCur, lCur⟩ ∧
    talStop q n ≤ st'.nCur ∧ st'.nCur ≤ nCur / 2 ∧
    st'.lCur ≤ l0 + 64 ∧
    st'.bad + (st'.good.map fun p => satCountOnVars p.vars p.toks).sum =
      badCount + (goodNodes.map fun p => satCountOnVars p.vars p.toks).sum ∧
    (∀ nd ∈ st'.good, GoodNodeInv n st'.nCur st'.lCur nd) ∧
    st'.good.length ≤ 2 ^ (n - st'.nCur) ∧
    roundWork q C_nat ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩ ≤
      2 * 2 ^ (n - talM q n) := by
  intro table st'
  have hC1 : 1 ≤ C_nat := one_le_of_hastad_bound (by grind) hC
  set m := talM q n
  obtain ⟨hnCur_ge, hnCur_20⟩ := roundStopFlag_eq_false_iff.1 hfl
  dsimp only [roundHdr] at hnCur_ge hnCur_20
  set n' := nCur - nCur / 10
  set mLo := n' / (2 * 2 ^ talA n)
  set lNext := 2 * roundBX q C_nat ⟨⟨n, table⟩, nCur, lCur⟩
  have hn'_ge : 7 * 2 ^ talA n * talStop q n ≤ n' := by
    have h9 : 9 ≤ 2 ^ talA n * talStop q n := by
      nlinarith [talParams_hstop200 hp, Nat.one_le_two_pow (n := talA n)]
    dsimp only [n'] at *
    rw [Nat.mul_assoc] at hnCur_ge ⊢
    omega
  have hmLo_ge : talStop q n ≤ mLo :=
    (Nat.le_div_iff_mul_le (by positivity)).2 (by nlinarith)
  have hmLo_le_half : mLo ≤ nCur / 2 :=
    (Nat.div_le_div_left (Nat.le_mul_of_pos_right 2 Nat.one_le_two_pow) (by decide)).trans
      (Nat.div_le_div_right (Nat.sub_le _ _))
  obtain ⟨h1, h2a, h2b, h3, h4, h5, h6⟩ :=
    shrinkRound_spec hq hp.hcap hC hp.h9k (not_or.2 ⟨not_lt.2 hnCur_ge, not_lt.2 hnCur_20⟩)
      (tal_binom_tail_le_quarter (talParams_hm1 hp) hn'_ge) goodNodes badCount hgd
  have hlNext_le : lNext ≤ l0 + 64 := by
    have hstep : (lNext : ℝ) ≤
        (6 * (C_nat : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ) * (lCur : ℝ) + 32 :=
      roundBX_two_mul_le q C_nat n nCur lCur table
    have hmul := mul_le_mul_of_nonneg_right hp.halpha (Nat.cast_nonneg lCur)
    exact_mod_cast (show (lNext : ℝ) ≤ ((l0 + 64 : ℕ) : ℝ) by cast_linarith [hlCur_le])
  have hmLo_le_nCur : mLo ≤ nCur := hmLo_le_half.trans (Nat.div_le_self _ _)
  have hgood_pow : goodNodes.length * 2 ^ (nCur - mLo) ≤ 2 ^ (n - mLo) :=
    (Nat.mul_le_mul_right _ hglen).trans_eq <| by
      rw [← pow_add, show n - nCur + (nCur - mLo) = n - mLo by omega]
  have hbad_work : (roundBadNext q C_nat
      ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩).length * 2 ^ mLo ≤ 2 ^ (n - m) := by
    set badN := roundBadNext q C_nat ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩
    have hbad_r := h6.trans (mul_le_mul_of_nonneg_left
      (tal_mcdiarmid_tail_le_inv_two_pow hC1 hp hnCur_ge) (by positivity))
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hbad_r
    have hnat : 2 ^ (2 * m) * badN.length ≤ 2 ^ (n - mLo) :=
      (show 2 ^ (2 * m) * badN.length ≤ goodNodes.length * 2 ^ (nCur - mLo) by
        exact_mod_cast (show ((2 ^ (2 * m) * badN.length : ℕ) : ℝ) ≤
          ((goodNodes.length * 2 ^ (nCur - mLo) : ℕ) : ℝ) by cast_linarith)).trans hgood_pow
    have hmul : 2 ^ (2 * m) * (badN.length * 2 ^ mLo) ≤ 2 ^ (2 * m) * 2 ^ (n - 2 * m) :=
      (Nat.mul_assoc ..).symm.trans_le <| (Nat.mul_le_mul_right _ hnat).trans_eq <| by
        rw [← pow_add, ← pow_add, Nat.sub_add_cancel (hmLo_le_nCur.trans hnCur_le),
          Nat.add_sub_of_le (talParams_hm_le_half hp)]
    exact (Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hwork : roundWork q C_nat ⟨⟨n, table⟩, nCur, lCur, goodNodes, badCount⟩ ≤
      2 * 2 ^ (n - m) := by
    simp only [roundWork, table, hfl, Bool.false_eq_true, ↓reduceIte]
    have h1' : goodNodes.length * 2 ^ (nCur - mLo) ≤ 2 ^ (n - m) :=
      hgood_pow.trans (Nat.pow_le_pow_right (by decide) (by grind))
    dsimp only [mLo, n', table] at h1' hbad_work
    omega
  exact ⟨h1, h2a, h2b, h2a ▸ hmLo_ge, h2a ▸ hmLo_le_half, h2b ▸ hlNext_le, h3,
    h2a ▸ h2b ▸ h4, h2a ▸ (h5.trans hgood_pow), hwork⟩

private theorem shrinkRound_iterate_inv {q C_nat : ℕ} (hq : 1 ≤ q)
    (x : Σ n, Formula signature n) (hC : HastadBound q C_nat x.1)
    (hp : TalParamsOK q C_nat x.1) (t : ℕ) :
    ((shrinkRound q C_nat)^[t] (talInitState x)).env =
      ⟨x.1, buildMinNnfTable (2 * talK x.1) (x.1 + 64)⟩ ∧
    talStop q x.1 ≤ ((shrinkRound q C_nat)^[t] (talInitState x)).nCur ∧
    ((shrinkRound q C_nat)^[t] (talInitState x)).nCur ≤ x.1 ∧
    ((shrinkRound q C_nat)^[t] (talInitState x)).lCur ≤
      leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) + 64 ∧
    ((shrinkRound q C_nat)^[t] (talInitState x)).bad +
      (((shrinkRound q C_nat)^[t] (talInitState x)).good.map
        fun p => satCountOnVars p.vars p.toks).sum =
      satCountOnVars (List.range x.1) (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) ∧
    (∀ nd ∈ ((shrinkRound q C_nat)^[t] (talInitState x)).good,
      GoodNodeInv x.1 ((shrinkRound q C_nat)^[t] (talInitState x)).nCur
        ((shrinkRound q C_nat)^[t] (talInitState x)).lCur nd) ∧
    ((shrinkRound q C_nat)^[t] (talInitState x)).good.length ≤
      2 ^ (x.1 - ((shrinkRound q C_nat)^[t] (talInitState x)).nCur) ∧
    roundWork q C_nat ((shrinkRound q C_nat)^[t] (talInitState x)) ≤
      2 * 2 ^ (x.1 - talM q x.1) := by
  have hcore : ∀ k,
      let stk := (shrinkRound q C_nat)^[k] (talInitState x)
      stk.env = ⟨x.1, buildMinNnfTable (2 * talK x.1) (x.1 + 64)⟩ ∧
      talStop q x.1 ≤ stk.nCur ∧ stk.nCur ≤ x.1 ∧
      stk.lCur ≤ leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) + 64 ∧
      stk.bad + (stk.good.map fun p => satCountOnVars p.vars p.toks).sum =
        satCountOnVars (List.range x.1) (simplifyNnfToks (formulaTokensToNnf x.2.tokens)) ∧
      (∀ nd ∈ stk.good, GoodNodeInv x.1 stk.nCur stk.lCur nd) ∧
      stk.good.length ≤ 2 ^ (x.1 - stk.nCur) := fun k => by
    induction k with
    | zero =>
      have htok : simplifyNnfToks (formulaTokensToNnf x.2.tokens) =
          nnfToTokens (nnfSimplify (nnfOfDeMorgan x.2)) := by
        simp only [formulaTokensToNnf_eq, simplifyNnfToks_eq]
      refine ⟨rfl, (Nat.le_mul_of_pos_left _ (by positivity)).trans hp.hstop_lt_n.le, le_rfl,
        Nat.le_add_right _ _, by simp [talInitState], fun nd hnd => ?_, by simp [talInitState]⟩
      simp only [Function.iterate_zero, id_eq, talInitState, List.mem_singleton] at hnd
      subst hnd
      exact ⟨nnfSimplify (nnfOfDeMorgan x.2), htok, nnfSimplify_isConstOrNoConst _,
        by simp [talInitState, htok, leafCountToks_nnfToTokens], List.length_range,
        List.nodup_range, fun u hu => List.mem_range.1 hu, fun i _ => List.mem_range.2 i.isLt⟩
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih
      dsimp only
      rw [Function.iterate_succ_apply']
      cases hfl : roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[k] (talInitState x)))
      · rcases hst_eq : (shrinkRound q C_nat)^[k] (talInitState x) with ⟨env, nCur, lCur, gds, bc⟩
        rw [hst_eq] at h1 h2 h3 h4 h5 h6 h7 hfl
        subst h1
        obtain ⟨a1, _, _, a4, a5, a6, a7, a8, a9, _⟩ :=
          shrinkRound_active_step hq hC hp nCur lCur bc gds h3 h4 h6 h7 hfl
        exact ⟨a1, a4, a5.trans ((Nat.div_le_self _ _).trans h3), a6, a7.trans h5, a8, a9⟩
      · rw [shrinkRound, ite_eq_left hfl]
        exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcore t
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  cases hfl : roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[t] (talInitState x)))
  · rcases hst_eq : (shrinkRound q C_nat)^[t] (talInitState x) with ⟨env, nCur, lCur, gds, bc⟩
    rw [hst_eq] at h1 h3 h4 h6 h7 hfl
    subst h1
    exact (shrinkRound_active_step hq hC hp nCur lCur bc gds h3 h4 h6 h7 hfl).2.2.2.2.2.2.2.2.2
  · simp [roundWork, hfl]

private theorem shrinkRound_active_decay {q C_nat : ℕ} (hq : 1 ≤ q)
    (x : Σ n, Formula signature n) (hC : HastadBound q C_nat x.1)
    (hp : TalParamsOK q C_nat x.1) (t : ℕ)
    (hall : ∀ s < t,
      roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[s] (talInitState x))) = false) :
    let n := x.1
    let l0 := leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens))
    let α : ℝ := (6 * (C_nat : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ)
    let st := (shrinkRound q C_nat)^[t] (talInitState x)
    (2 * 2 ^ talA n) ^ t * st.nCur ≤ n ∧
    (2 : ℝ) ^ t * (n : ℝ) ≤ (5 * (2 ^ talA n : ℝ)) ^ t * (st.nCur : ℝ) ∧
    (st.lCur : ℝ) ≤ α ^ t * (l0 : ℝ) + 64 := by
  intro n l0 α
  change TalParamsOK q C_nat n at hp
  induction t with
  | zero =>
    simp only [Function.iterate_zero, id_eq, talInitState, pow_zero, one_mul]
    exact ⟨le_rfl, le_rfl, by linarith⟩
  | succ t ih =>
    obtain ⟨b1, b2, b3⟩ := ih fun s hs => hall s (by omega)
    have hfl := hall t (Nat.lt_succ_self t)
    obtain ⟨h1, _, h3, h4, _, h6, h7, _⟩ := shrinkRound_iterate_inv hq x hC hp t
    dsimp only
    rw [Function.iterate_succ_apply']
    rcases hst_eq : (shrinkRound q C_nat)^[t] (talInitState x) with ⟨env, nCur, lCur, gds, bc⟩
    rw [hst_eq] at h1 h3 h4 h6 h7 hfl b1 b2 b3
    subst h1
    obtain ⟨_, hn_eq, hl_eq, _, _, _, _, _, _, _⟩ :=
      shrinkRound_active_step hq hC hp nCur lCur bc gds h3 h4 h6 h7 hfl
    have hnCur_ge := (roundStopFlag_eq_false_iff.1 hfl).1
    dsimp only [roundHdr] at hnCur_ge
    rw [hn_eq, hl_eq]
    refine ⟨?_, ?_, ?_⟩
    · have hstep : (2 * 2 ^ talA n) * ((nCur - nCur / 10) / (2 * 2 ^ talA n)) ≤ nCur :=
        (Nat.mul_comm _ _ ▸ Nat.div_mul_le_self (nCur - nCur / 10) _).trans (Nat.sub_le _ _)
      have := Nat.mul_le_mul_left ((2 * 2 ^ talA n) ^ t) hstep
      rw [pow_succ]
      nlinarith
    · have hstep_nat : 2 * nCur ≤ 5 * 2 ^ talA n * ((nCur - nCur / 10) / (2 * 2 ^ talA n)) := by
        have hlt := Nat.lt_mul_div_succ (nCur - nCur / 10) (by positivity : 0 < 2 * 2 ^ talA n)
        rw [Nat.mul_add, Nat.mul_one] at hlt
        have hbig : 20 * 2 ^ talA n + 20 ≤ nCur := by
          nlinarith [talParams_hstop200 hp, hnCur_ge, Nat.one_le_two_pow (n := talA n)]
        have h52 : 2 * (5 * 2 ^ talA n * ((nCur - nCur / 10) / (2 * 2 ^ talA n))) =
            5 * (2 * 2 ^ talA n * ((nCur - nCur / 10) / (2 * 2 ^ talA n))) := by ring
        omega
      have hmul := mul_le_mul_of_nonneg_left
        (by exact_mod_cast hstep_nat : (2 : ℝ) * (nCur : ℝ) ≤
          (5 * (2 ^ talA n : ℝ)) * (((nCur - nCur / 10) / (2 * 2 ^ talA n) : ℕ) : ℝ))
        (by positivity : 0 ≤ (5 * (2 ^ talA n : ℝ)) ^ t)
      rw [pow_succ, pow_succ]
      nlinarith
    · have hstep_l := roundBX_two_mul_le q C_nat n nCur lCur
        (buildMinNnfTable (2 * talK n) (n + 64))
      have hmul := mul_le_mul_of_nonneg_left b3 (by positivity : 0 ≤ α)
      rw [pow_succ]
      nlinarith [hp.halpha]

private theorem tal_alpha_le_mul_rpow {q C_nat a : ℕ} (hq : 1 ≤ q) (ha : 1 ≤ a) :
    (6 * (C_nat : ℝ)) / (2 ^ (2 * a - (a / (2 * q) + 1)) : ℝ) ≤
      (84 * (C_nat : ℝ)) * ((2 : ℝ) / (5 * (2 ^ a : ℝ))) ^ ((2 : ℝ) - 1 / (2 * (q : ℝ))) := by
  have h25 : (4 / 25 : ℝ) ≤ (2 / 5 : ℝ) ^ ((2 : ℝ) - 1 / (2 * (q : ℝ))) :=
    (by norm_num : (4 / 25 : ℝ) = (2 / 5 : ℝ) ^ (2 : ℝ)) ▸
    Real.rpow_le_rpow_of_exponent_ge (by positivity) (by norm_num) (sub_le_self _ (by positivity))
  rw [← div_div, Real.div_rpow (by positivity) (by positivity), mul_div_assoc',
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left (two_pow_eShrink_bounds hq ha).1
      (by positivity : (0 : ℝ) ≤ 12 * C_nat),
    mul_le_mul_of_nonneg_left h25 (by positivity : (0 : ℝ) ≤ 84 * C_nat),
    show (0 : ℝ) ≤ (2 ^ (2 * a - (a / (2 * q) + 1)) : ℝ) by positivity]

private theorem shrinkRound_halting_leaf_bound {q C_nat : ℕ} (hq : 17 ≤ q)
    (x : Σ n, Formula signature n) (hC : HastadBound q C_nat x.1)
    (hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16))
    (hp : TalParamsOK q C_nat x.1) (T : ℕ)
    (hT_stop : roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[T] (talInitState x))) = true)
    (hT_min : ∀ s < T,
      roundStopFlag q (roundHdr ((shrinkRound q C_nat)^[s] (talInitState x))) = false) :
    ((shrinkRound q C_nat)^[T] (talInitState x)).lCur ≤ Nat.nthRoot q (x.1 ^ (q - 10)) := by
  set n := x.1
  set l0 := leafCountToks (simplifyNnfToks (formulaTokensToNnf x.2.tokens))
  set α : ℝ := (6 * (C_nat : ℝ)) / (2 ^ (2 * talA n - (talA n / (2 * q) + 1)) : ℝ)
  set stT := (shrinkRound q C_nat)^[T] (talInitState x)
  have hinv := shrinkRound_iterate_inv (by omega) x hC hp T
  have hB := shrinkRound_active_decay (by omega) x hC hp T hT_min
  have hn_pos : (0 : ℝ) < (n : ℝ) := by cast_linarith [talParams_hn16 hp]
  have hnT_lt : stT.nCur < 8 * 2 ^ talA n * talStop q n := by_contra fun hge =>
    Bool.false_ne_true <| ((roundStopFlag_eq_false_iff (q := q) (h := roundHdr stT)).2
      (show 8 * 2 ^ talA stT.env.n * talStop q stT.env.n ≤ stT.nCur ∧ 20 ≤ stT.nCur by
        rw [show stT.env.n = n from congrArg RoundEnv.n hinv.1]
        exact ⟨by omega, by
          nlinarith [talParams_hstop200 hp, Nat.one_le_two_pow (n := talA n)]⟩)).symm.trans hT_stop
  have h84T : ((84 * C_nat : ℝ)) ^ T ≤ (n : ℝ) ^ ((1 : ℝ) / (4 * (q : ℝ))) := by
    rw [one_div, Real.le_rpow_inv_iff_of_pos (by positivity) hn_pos.le (by positivity),
      show (4 : ℝ) * (q : ℝ) = ((4 * q : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
    exact_mod_cast (pow_right_comm (84 * C_nat) (4 * q) T ▸ (Nat.pow_le_pow_left
      (((Nat.pow_le_pow_left hp.h84C _).trans_eq (pow_mul 2 _ _).symm).trans <|
        (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)).trans
          (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) T).trans
        (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide : 0 < 200)
          ((talParams_hstop200 hp).trans hinv.2.1)))).trans hB.1
  have hl0_rpow : (l0 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) - 16 / (q : ℝ)) := by
    rw [show (3 : ℝ) - 16 / (q : ℝ) = ((3 * q - 16 : ℕ) : ℝ) * (q : ℝ)⁻¹ by
        simp only [Nat.cast_sub (by omega : 16 ≤ 3 * q), Nat.cast_mul, Nat.cast_ofNat]
        field_simp,
      Real.rpow_mul hn_pos.le,
      Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by positivity),
      Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast (Nat.pow_le_pow_left (by
      simpa only [l0, formulaTokensToNnf_eq, simplifyNnfToks_eq, leafCountToks_nnfToTokens] using
        (leafSize_nnfSimplify_le _).trans (leafSize_nnfOfDeMorgan x.2).le) q).trans hguard
  set γ : ℝ := (2 : ℝ) - 1 / (2 * (q : ℝ))
  have hγ_nn : 0 ≤ γ :=
    sub_nonneg.2 (((div_le_one (by positivity)).2 (by cast_linarith)).trans (by norm_num))
  have hαT : α ^ T ≤ (84 * (C_nat : ℝ)) ^ T * ((stT.nCur : ℝ) / (n : ℝ)) ^ γ :=
    (pow_le_pow_left₀ (by positivity)
      (tal_alpha_le_mul_rpow (by omega) (one_le_talA n)) T).trans <|
      (show _ = (84 * (C_nat : ℝ)) ^ T * (((2 : ℝ) / (5 * (2 ^ talA n : ℝ))) ^ T) ^ γ by
        rw [mul_pow, ← Real.rpow_natCast (_ ^ γ), ← Real.rpow_mul (by positivity),
          mul_comm γ (T : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]).trans_le <| by
        gcongr
        rw [div_pow, div_le_div_iff₀ (by positivity) hn_pos]
        exact hB.2.1.trans_eq (mul_comm _ _)
  have hquot : (stT.nCur : ℝ) / (n : ℝ) ≤ (n : ℝ) ^ ((9 : ℝ) / (4 * q) - 1) :=
    (div_le_iff₀ hn_pos).2 <|
      ((by exact_mod_cast hnT_lt.le : (stT.nCur : ℝ) ≤ _).trans hp.hstop_rpow).trans_eq <| by
        rw [← Real.rpow_add_one hn_pos.ne', show (9 : ℝ) / (4 * q) - 1 + 1 = 9 / (4 * q) by ring]
  have hprod_rpow : α ^ T * (l0 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) - 10 / (q : ℝ) - 3 / (4 * (q : ℝ))) :=
    (mul_le_mul_of_nonneg_right hαT (Nat.cast_nonneg _)).trans <|
      (by gcongr : _ ≤ ((n : ℝ) ^ ((1 : ℝ) / (4 * q)) * ((n : ℝ) ^ ((9 : ℝ) / (4 * q) - 1)) ^ γ) *
          (n : ℝ) ^ ((3 : ℝ) - 16 / q)).trans <|
        (by rw [← Real.rpow_mul hn_pos.le, ← Real.rpow_add hn_pos,
            ← Real.rpow_add hn_pos] : _ = _).trans_le <|
          Real.rpow_le_rpow_of_exponent_le (by cast_linarith [talParams_hn16 hp]) <| by
            dsimp only [γ]
            field_simp
            nlinarith [show (0 : ℝ) < (q : ℝ) by positivity]
  exact_mod_cast (by linarith [hB.2.2, hprod_rpow, hp.hmargin] :
    (stT.lCur : ℝ) ≤ (Nat.nthRoot q (n ^ (q - 10)) : ℝ))

/-- Full multi-round trajectory theorem for `shrinkRound q C_nat` on any subcubic formula
`x : Σ n, Formula signature n` with `TalParamsOK q C_nat x.1`. -/
theorem shrinkRound_trajectory {q C_nat : ℕ} (hq : 17 ≤ q)
    (x : Σ n, Formula signature n)
    (hC : ∀ G : DMFormula x.1,
      ∑ ρ : PartialAssignment (Fin x.1),
          rpWeight (1 / (2 ^ talA x.1 : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA x.1 : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16))
    (hp : TalParamsOK q C_nat x.1) :
    let n := x.1
    let initToks := simplifyNnfToks (formulaTokensToNnf x.2.tokens)
    let l0 := leafCountToks initToks
    let table := buildMinNnfTable (2 * talK n) (n + 64)
    let st : ℕ → RoundState := fun t => (shrinkRound q C_nat)^[t] (talInitState x)
    let T_max := Nat.log 2 (n + 4)
    let m := talM q n
    let bKey := (2 * (l0 + 64) + 1) * (2 * (n.size + 11) + 1) + 2
    (∀ t,
      (st t).env = ⟨n, table⟩ ∧
      talStop q n ≤ (st t).nCur ∧ (st t).nCur ≤ n ∧
      (st t).lCur ≤ l0 + 64 ∧
      (st t).bad + ((st t).good.map fun p => satCountOnVars p.vars p.toks).sum =
        satCountOnVars (List.range n) initToks ∧
      (∀ nd ∈ (st t).good, GoodNodeInv n (st t).nCur (st t).lCur nd) ∧
      (st t).good.length ≤ 2 ^ (n - (st t).nCur) ∧
      roundWork q C_nat (st t) ≤ 2 * 2 ^ (n - m)) ∧
    ((st T_max).lCur ≤ Nat.nthRoot q (n ^ (q - 10)) ∧
      (talFinalUniq m bKey (st T_max)).length * 2 ^ m ≤ 2 ^ (n - m)) := by
  intro n initToks l0 table st T_max m bKey
  have hpartA := fun t => shrinkRound_iterate_inv (by omega) x hC hp t
  have hex_stop : ∃ T ≤ T_max, roundStopFlag q (roundHdr (st T)) = true := by
    by_contra hno
    push Not at hno
    have h1 := (shrinkRound_active_decay (by omega) x hC hp T_max fun s hs =>
      Bool.eq_false_iff.2 (hno s hs.le)).1
    have h4 : 4 ≤ 2 * 2 ^ talA n := by
      have := Nat.le_self_pow (Nat.ne_of_gt (one_le_talA n)) 2
      omega
    have h1n : 1 ≤ (st T_max).nCur := by
      have := (hpartA T_max).2.1
      grind
    have hpow : 4 ^ T_max ≤ n :=
      ((Nat.mul_one _).symm.trans_le (Nat.mul_le_mul (Nat.pow_le_pow_left h4 _) h1n)).trans h1
    have hlt : n + 4 < 2 ^ (T_max + 1) := Nat.lt_pow_succ_log_self one_lt_two (n + 4)
    have h2T : 4 ≤ 2 ^ T_max := show 2 ^ 2 ≤ 2 ^ T_max from
      Nat.pow_le_pow_right (by decide) (Nat.le_log_of_pow_le one_lt_two (Nat.le_add_left 4 n))
    rw [pow_succ] at hlt
    nlinarith only [hpow, hlt, h2T, show 4 ^ T_max = 2 ^ T_max * 2 ^ T_max by rw [← Nat.mul_pow]]
  classical
  let T := Nat.find hex_stop
  obtain ⟨hT_le, hT_stop⟩ := Nat.find_spec hex_stop
  have hT_min : ∀ s < T, roundStopFlag q (roundHdr (st s)) = false := fun s hs =>
    Bool.eq_false_iff.2 fun ht => Nat.find_min hex_stop hs ⟨hs.le.trans hT_le, ht⟩
  have hst_frozen : ∀ k, st (T + k) = st T := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, show st (T + k + 1) = shrinkRound q C_nat (st (T + k)) from
        Function.iterate_succ_apply' .., ih, shrinkRound, ite_eq_left hT_stop]
  have hst_Tmax : st T_max = st T := by rw [← Nat.add_sub_of_le hT_le, hst_frozen]
  have hlT_le : (st T_max).lCur ≤ Nat.nthRoot q (n ^ (q - 10)) :=
    hst_Tmax ▸ shrinkRound_halting_leaf_bound hq x hC hguard hp T hT_stop hT_min
  refine ⟨hpartA, hlT_le, ?_⟩
  obtain ⟨_, hstopT, _, hlT_64, _, hgoodT, _, _⟩ := hpartA T_max
  have hbKey_gt : (2 * (st T_max).lCur + 1) * (2 * (m.size + 11) + 1) < bKey := by
    have hm_sz : m.size ≤ n.size :=
      Nat.size_le_size ((Nat.le_mul_of_pos_left m (by decide)).trans (talParams_hm_le_half hp))
    have h1 := Nat.mul_le_mul (show 2 * (st T_max).lCur + 1 ≤ 2 * (l0 + 64) + 1 by
      dsimp only [st, l0, initToks] at hlT_64 ⊢
      omega) (show 2 * (m.size + 11) + 1 ≤ 2 * (n.size + 11) + 1 by omega)
    dsimp only [bKey]
    omega
  calc (talFinalUniq m bKey (st T_max)).length * 2 ^ m
      ≤ (2 * m + 5) ^ (2 * (st T_max).lCur + 1) * 2 ^ m :=
        Nat.mul_le_mul_right _
          (talFinalUniq_length_le ((talParams_hm_le_stop q n).trans hstopT) hgoodT hbKey_gt)
    _ ≤ (2 * m + 5) ^ (2 * Nat.nthRoot q (n ^ (q - 10)) + 1) * 2 ^ m := by gcongr
    _ ≤ 2 ^ (n - m) := hp.hdedup

/-- Exact correctness of `talSharpSAT` on all formulas satisfying
`x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16)`. -/
theorem talSharpSAT_eq_satCount {q C_nat N₀ : ℕ} (hq : 17 ≤ q)
    (x : Σ n, Formula signature n)
    (hC : ∀ G : DMFormula x.1,
      ∑ ρ : PartialAssignment (Fin x.1),
          rpWeight (1 / (2 ^ talA x.1 : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA x.1 : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hN₀ : N₀ ≤ x.1 → TalParamsOK q C_nat x.1)
    (hguard : x.2.leafSize ^ q ≤ x.1 ^ (3 * q - 16)) :
    talSharpSAT q C_nat N₀ x = #{a : BitString x.1 | x.2.eval interpretation a = true} := by
  unfold talSharpSAT
  rw [(talGuardBool_eq_leafSize q x).2 ⟨hq, hguard⟩]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split_ifs with hlt
  · rw [bruteForceWeighted_eq x.1 _ fun q hq' => by
      simp only [List.mem_singleton] at hq'
      subst hq'
      simp]
    simpa using satCountOnVars_init_eq x
  · have hp := hN₀ (by omega)
    obtain ⟨_, hstopT, _, _, hsumT, hgoodT, _, _⟩ :=
      (shrinkRound_trajectory hq x hC hguard hp).1 (Nat.log 2 (x.1 + 4))
    rw [talFinalStage_eq ((talParams_hm_le_stop q x.1).trans hstopT) hgoodT, hsumT,
      satCountOnVars_init_eq]

/-- Upper bound `talSharpSAT q C_nat N₀ x ≤ 2 ^ x.1` on every instance `x` (including unguarded
inputs where `talSharpSAT` returns `0`). -/
theorem talSharpSAT_le_two_pow {q C_nat N₀ : ℕ}
    (x : Σ n, Formula signature n)
    (hC : ∀ G : DMFormula x.1,
      ∑ ρ : PartialAssignment (Fin x.1),
          rpWeight (1 / (2 ^ talA x.1 : ℝ)) ρ * (Boolean.formulaSize (G.eval ∘ ρ.fill) : ℝ) ≤
        ((C_nat : ℝ) / 2 - 1 / 2) * (1 / (2 ^ talA x.1 : ℝ)) ^ ((2 : ℝ) - 1 / (2 * q : ℝ)) *
          (G.leafSize : ℝ) + 3)
    (hN₀ : N₀ ≤ x.1 → TalParamsOK q C_nat x.1) :
    talSharpSAT q C_nat N₀ x ≤ 2 ^ x.1 := by
  by_cases hg : talGuardBool q x = true
  · obtain ⟨hq, hguard⟩ := (talGuardBool_eq_leafSize q x).1 hg
    rw [talSharpSAT_eq_satCount hq x hC hN₀ hguard]
    exact (Finset.card_le_univ _).trans_eq (by simp [BitString])
  · unfold talSharpSAT
    rw [Bool.eq_false_iff.2 hg]
    simp

end Cslib.Circuits.Boolean.TalSubcubicSharpSAT
