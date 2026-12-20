/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Basic
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArrayProg
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize

/-!
# Table Initialization for Precomputed Four-Russians Word-RAM Lookup Tables

This module implements and verifies `initFRTablesGenProg`, the deterministic Word-RAM subroutine
that populates `popcountTab`, `select1Tab`, and `findKickTab` in `p.allRegion` in
`O(p.powB * p.b + p.powBHalf * p.b ^ 3)` memory operations.

## Main definitions

* `initFRTablesGenProg`: three-pass Word-RAM initialization program populating `select1Tab`
  (sentinel fill followed by bit-by-bit rank scan), `popcountTab`, and `findKickTab`.
* `FRTablesInitPost`: framed postcondition bundling frontier preservation, word well-formedness,
  and `FRTablesRep p t.mem`.

## Main results

* `realizesBounded_initFRTablesGen`: frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`)
  certificate for `initFRTablesGenProg`.
* `framedTriple_initFRTablesGen`: `Memory.FramedTriple` specification proving `FRTablesInitPost`
  within `14 * (p.powB * p.b) + 11 * (p.powBHalf * p.b * p.b * p.b)` memory operations on
  `p.allRegion`.

## Implementation notes

* Initialization proceeds in three sequential bounded `iterate` loops:
  1. `fillSelectIterGenProg` fills all `p.powB * p.b` entries of `select1Tab` with the sentinel
     `p.b`.
  2. `initPopSelIterGenProg` sweeps `(x, bit)` in `p.powB * p.b` steps, recording each set bit
     into `select1Tab` at its running `rank1` and writing the completed `popcountEntry` at the end
     of each `p.b`-step block.
  3. `initFindKickIterGenProg` sweeps `(word, bS, thr, r)` in `p.powBHalf * p.b ^ 3` steps,
     querying the freshly built `select1Tab` via `probeFindKickStepProg` and recording the least
     matching `r` into `findKickTab`.
* Each pass carries a `Prop`-valued loop invariant (`FillSelectInv`, `PopSelInv`, `FindKickInv`)
  and postcondition structure (`FillSelectPost`, `PopSelPost`, `FindKickPost`) so phase handoffs
  use named fields rather than positional conjunction projections.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Shared Loop Arithmetic and Encoding Helpers -/

section Helpers

private theorem FRTablesParams.Valid.base_lt_frontier {p : FRTablesParams} {frontier : ℕ}
    (hv : p.Valid frontier) : p.base < frontier := by
  have := hv.pop_in_bounds
  have : 2 ≤ packedWords p.powB p.b p.w := Nat.le_add_left _ _
  omega

private theorem FRTablesParams.Valid.powBHalf_le_powB {p : FRTablesParams} {frontier : ℕ}
    (hv : p.Valid frontier) : p.powBHalf ≤ p.powB :=
  hv.powBHalf_eq ▸ hv.powB_eq ▸ Nat.pow_le_pow_right two_pos (Nat.div_le_self _ _)

private theorem FRTablesParams.Valid.disjoint_pop_kick {p : FRTablesParams} {frontier : ℕ}
    (hv : p.Valid frontier) : Disjoint p.popRegion p.kickRegion :=
  Set.Ico_disjoint_Ico.mpr (by rcases hv.disj_pop_kick with h | h <;> omega)

private theorem FRTablesParams.Valid.disjoint_sel_kick {p : FRTablesParams} {frontier : ℕ}
    (hv : p.Valid frontier) : Disjoint p.selRegion p.kickRegion :=
  Set.Ico_disjoint_Ico.mpr (by rcases hv.disj_sel_kick with h | h <;> omega)

end Helpers

/-! ## Section 2: Pass 1 — Sentinel Fill of `select1Tab` -/

section FillSelect

private def fillSelectStepGenProg : FRTablesParams × ℕ → Memory.Prog ℕ
  | (p, stepIdx) => do
    let _ ← Memory.read p.base
    let limit ← pure (p.powB * p.b)
    if stepIdx < limit then
      writePackedGenProg ((((p.base, p.offSel), (p.b, p.w)), stepIdx), p.b)
      pure (stepIdx + 1)
    else
      pure stepIdx

private theorem one_le_memoryCost_fillSelectStep (d : FRTablesParams × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (fillSelectStepGenProg d) s := by
  rcases d with ⟨p, stepIdx⟩
  exact one_le_memoryCost_liftBind _ _ s

private theorem realizesBounded_fillSelectStep :
    RealizesBounded .exact fillSelectStepGenProg
      (appendWords frTablesParamsWords wordWords) (WordEncoding.encode (α := ℕ))
      (fun w (p, _) s => p.w = w ∧ p.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen] cases ⟨p, step⟩
  all_goals
    obtain ⟨rfl, hv⟩ := h
    have := hv.base_lt_frontier
    have := hv.powB_mul_b_lt
    have := hv.four_b_lt_w
    first
    | fits
    | exact ⟨p.powB * p.b, rfl, hv.w_pos, hv.b_le_w, by assumption, by fits [hv.sel_in_bounds]⟩

private def fillSelectIterGenProg : (FRTablesParams × ℕ) × ℕ → Memory.Prog ℕ
  | ((p, st), fuel) => iterate fillSelectStepGenProg p fuel st

private theorem realizesBounded_fillSelectIter :
    RealizesBounded .exact fillSelectIterGenProg
      (appendWords (appendWords frTablesParamsWords wordWords) wordWords)
      (WordEncoding.encode (α := ℕ))
      (fun w ((p, st), fuel) s => iterationSafe fillSelectStepGenProg
        (fun w' (p', _) s' => p'.w = w' ∧ p'.Valid s'.frontier) w p fuel st s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ frTablesParamsWords (WordEncoding.encode (α := ℕ))
    realizesBounded_fillSelectStep one_le_memoryCost_fillSelectStep

private structure FillSelectInv (p : FRTablesParams) (s₀ : Memory.State) (k step : ℕ)
    (t : Memory.State) : Prop where
  step_eq : step = k
  frontier_eq : t.frontier = s₀.frontier
  wellFormed : Memory.WellFormed p.w t
  sel_done : ∀ i < k, readPacked (p.base + p.offSel) p.b p.w t.mem i = p.b

private structure FillSelectPost (p : FRTablesParams) (s₀ t : Memory.State) : Prop where
  frontier_eq : t.frontier = s₀.frontier
  wellFormed : Memory.WellFormed p.w t
  sel_eq_b : ∀ i < p.powB * p.b, readPacked (p.base + p.offSel) p.b p.w t.mem i = p.b

private theorem fillSelect_framedTriple (p : FRTablesParams) (s₀ : Memory.State)
    (hwf : Memory.WellFormed p.w s₀) (hv : p.Valid s₀.frontier) :
    iterationSafe fillSelectStepGenProg
        (fun w' (p', _) s' => p'.w = w' ∧ p'.Valid s'.frontier) p.w p (p.powB * p.b) 0 s₀ ∧
      Memory.FramedTriple p.w s₀ (fillSelectIterGenProg ((p, 0), p.powB * p.b))
        (5 * (p.powB * p.b)) p.selRegion (fun _ t => FillSelectPost p s₀ t) := by
  refine Memory.FramedTriple.iterate (FillSelectInv p s₀)
    ⟨rfl, rfl, hwf, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    (fun k hk step t hinv _ => ?_)
    fun _ _ hinv _ => ⟨hinv.frontier_eq, hinv.wellFormed, hinv.sel_done⟩
  rcases hinv with ⟨hst, htfr, htwf, hdone⟩
  subst step
  have hwr := framedTriple_writePackedGen (S := p.selRegion) (idx := k) (val := p.b) hv.w_pos
    hv.b_le_w hk htwf (htfr ▸ hv.sel_in_bounds) Set.Subset.rfl
  have hbase_lt := hv.base_lt_frontier
  have h2bw := hv.two_pow_b_lt_two_pow_w
  refine ⟨⟨rfl, htfr ▸ hv⟩, ?_⟩
  unfold fillSelectStepGenProg
  framed_triple [htfr, h2bw]
  refine ⟨rfl, htfr, wellFormed_writePacked hv.b_le_w htwf, fun i hi => ?_⟩
  rcases eq_or_ne i k with rfl | hne
  · exact readPacked_writePacked_self _ _ _ _ _ Nat.lt_two_pow_self
  · rw [readPacked_writePacked_of_ne hv.w_pos t.mem hne p.b]
    exact hdone i (by omega)

end FillSelect

/-! ## Section 3: Pass 2 — Joint `popcountTab` and `select1Tab` Construction -/

section InitPopSel

private def initPopSelStepGenProg : FRTablesParams × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (p, (stepIdx, cntAcc)) => do
    let _ ← Memory.read p.base
    let limit ← pure (p.powB * p.b)
    if stepIdx < limit then
      let x ← pure (stepIdx / p.b)
      let bit ← pure (stepIdx % p.b)
      let cnt₀ ← pure (if bit = 0 then 0 else cntAcc)
      let isSet ← pure ((x >>> bit) &&& 1)
      let cnt₁ ←
        if isSet = 1 then
          if cnt₀ < p.b then do
            let idx ← pure (x * p.b + cnt₀)
            writePackedGenProg ((((p.base, p.offSel), (p.b, p.w)), idx), bit)
            pure (cnt₀ + 1)
          else pure cnt₀
        else pure cnt₀
      if bit + 1 = p.b then
        writePackedGenProg ((((p.base, p.offPop), (p.b, p.w)), x), cnt₁)
        pure (stepIdx + 1, cnt₁)
      else
        pure (stepIdx + 1, cnt₁)
    else
      pure (stepIdx, cntAcc)

private theorem one_le_memoryCost_initPopSelStep (d : FRTablesParams × (ℕ × ℕ))
    (s : Memory.State) :
    1 ≤ memoryCost (initPopSelStepGenProg d) s := by
  rcases d with ⟨p, stepIdx, cntAcc⟩
  exact one_le_memoryCost_liftBind _ _ s

private theorem realizesBounded_initPopSelStep :
    RealizesBounded .exact initPopSelStepGenProg
      (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (p, _) s => p.w = w ∧ p.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_writePackedGen] cases ⟨p, step, cntAcc⟩
  all_goals
    obtain ⟨rfl, hv⟩ := h
    have hcnt_w : Fits p.w cntAcc := by
      have h1 := hwords (Fin.natAdd 8 ⟨1, Nat.lt_succ_self 1⟩)
      simp only [appendWords, Function.Embedding.trans_apply, Fin.appendEquiv_apply,
        Function.Embedding.coeFn_mk, Fin.append_right] at h1
      exact h1
    have hdiv_le := Nat.div_mul_le_self step p.b
    have := hv.b_pos
    have := hv.base_lt_frontier
    have := hv.powB_mul_b_lt
    have := hv.four_b_lt_w
    first
    | fits
    | omega
    | exact (p.selIdx_lt (Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ ‹step < p.powB * p.b›))
        (by assumption)).trans hv.powB_mul_b_lt
    | exact ⟨p.powB * p.b, rfl, hv.w_pos, hv.b_le_w,
        p.selIdx_lt (Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ ‹step < p.powB * p.b›))
          (by assumption), by fits [hv.sel_in_bounds]⟩
    | exact ⟨p.powB, rfl, hv.w_pos, hv.b_le_w,
        Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ ‹step < p.powB * p.b›),
        by fits [hv.pop_in_bounds]⟩

private def initPopSelIterGenProg : (FRTablesParams × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((p, st), fuel) => iterate initPopSelStepGenProg p fuel st

private theorem realizesBounded_initPopSelIter :
    RealizesBounded .exact initPopSelIterGenProg
      (appendWords (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
        wordWords)
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((p, st), fuel) s => iterationSafe initPopSelStepGenProg
        (fun w' (p', _) s' => p'.w = w' ∧ p'.Valid s'.frontier) w p fuel st s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ))
    realizesBounded_initPopSelStep one_le_memoryCost_initPopSelStep

private def seenBits (b x k : ℕ) : ℕ :=
  if x * b < k then min (k - x * b) b else 0

private theorem seenBits_le (b x k : ℕ) : seenBits b x k ≤ b := by
  unfold seenBits
  split_ifs <;> omega

private def seenBitsFin (b x k : ℕ) : Fin (b + 1) :=
  ⟨seenBits b x k, Nat.lt_succ_of_le (seenBits_le b x k)⟩

private theorem seenBits_full {b x k : ℕ} (hk : x * b + b ≤ k) : seenBits b x k = b := by
  unfold seenBits
  split_ifs <;> omega

private theorem seenBits_succ_self {b k : ℕ} (hb : 0 < b) :
    seenBits b (k / b) k = k % b ∧ seenBits b (k / b) (k + 1) = k % b + 1 := by
  have hdm : k / b * b + k % b = k := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hlt := Nat.mod_lt k hb
  unfold seenBits
  refine ⟨?_, ?_⟩ <;> split_ifs <;> omega

private theorem seenBits_succ_ne {b k x : ℕ} (hb : 0 < b) (hne : x ≠ k / b) :
    seenBits b x (k + 1) = seenBits b x k := by
  have hdm : k / b * b + k % b = k := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hlt := Nat.mod_lt k hb
  rcases lt_or_gt_of_ne hne with h | h
  · have := Nat.succ_mul x b ▸ Nat.mul_le_mul_right b h
    rw [seenBits_full (by omega), seenBits_full (by omega)]
  · have := Nat.succ_mul (k / b) b ▸ Nat.mul_le_mul_right b h
    unfold seenBits
    split_ifs <;> omega

/-- Pure `rank1` count accumulated for `k / b` before inspecting bit `k % b`. -/
private def popSelCnt0 (b k : ℕ) (hb : 0 < b) : ℕ :=
  FourRussians.rank1 b ⟨(k / b) % 2 ^ b, Nat.mod_lt _ (Nat.two_pow_pos b)⟩
    ⟨k % b, (Nat.mod_lt _ hb).trans (Nat.lt_succ_self b)⟩

/-- Pure `rank1` count accumulated for `k / b` after inspecting bit `k % b`. -/
private def popSelCnt1 (b k : ℕ) (hb : 0 < b) : ℕ :=
  popSelCnt0 b k hb + if (k / b).testBit (k % b) then 1 else 0

private theorem popSelCnt0_eq_rank1 {b k : ℕ} (hb : 0 < b) (hx0 : k / b < 2 ^ b) :
    popSelCnt0 b k hb =
      FourRussians.rank1 b ⟨k / b, hx0⟩
        ⟨k % b, (Nat.mod_lt k hb).trans (Nat.lt_succ_self b)⟩ :=
  congrArg (FourRussians.rank1 b · _) (Fin.ext (Nat.mod_eq_of_lt hx0))

private theorem popSelCnt0_lt {b k : ℕ} (hb : 0 < b) (hx0 : k / b < 2 ^ b) :
    popSelCnt0 b k hb < b :=
  (popSelCnt0_eq_rank1 hb hx0 ▸ FourRussians.rank1_le b ⟨k / b, hx0⟩ _).trans_lt (Nat.mod_lt k hb)

private theorem popSelCnt1_eq_rank1 {b k : ℕ} (hb : 0 < b) (hx0 : k / b < 2 ^ b) :
    popSelCnt1 b k hb =
      FourRussians.rank1 b ⟨k / b, hx0⟩ ⟨k % b + 1, Nat.succ_lt_succ (Nat.mod_lt k hb)⟩ := by
  rw [popSelCnt1, popSelCnt0_eq_rank1 hb hx0,
    ← FourRussians.rank1_succ_of_testBit b ⟨k / b, hx0⟩ (Nat.mod_lt k hb)]

/-- Intermediate memory after the conditional `select1Tab` write at step `k`. -/
private def popSelMem1 (p : FRTablesParams) (hb : 0 < p.b) (k : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  if (k / p.b).testBit (k % p.b) then
    writePacked (p.base + p.offSel) p.b p.w mem ((k / p.b) * p.b + popSelCnt0 p.b k hb) (k % p.b)
  else mem

/-- Memory after the conditional `popcountTab` write at the end of step `k`. -/
private def popSelMem2 (p : FRTablesParams) (hb : 0 < p.b) (k : ℕ) (mem1 : ℕ → ℕ) : ℕ → ℕ :=
  if k % p.b + 1 = p.b then
    writePacked (p.base + p.offPop) p.b p.w mem1 (k / p.b) (popSelCnt1 p.b k hb)
  else mem1

private def selTableOk {s₀ : Memory.State} (p : FRTablesParams) (hv : p.Valid s₀.frontier)
    (k : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ x (hx : x < p.powB), ∀ rk < p.b,
    readPacked (p.base + p.offSel) p.b p.w mem (x * p.b + rk) =
      if rk < FourRussians.rank1 p.b ⟨x, hv.powB_eq ▸ hx⟩ (seenBitsFin p.b x k)
      then select1Entry p.b x rk else p.b

private structure PopSelInv (p : FRTablesParams) (s₀ : Memory.State) (hv : p.Valid s₀.frontier)
    (k : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop where
  step_eq : st.1 = k
  frontier_eq : t.frontier = s₀.frontier
  wellFormed : Memory.WellFormed p.w t
  cntAcc_eq : k % p.b ≠ 0 → st.2 = popSelCnt0 p.b k hv.b_pos
  pop_done : ∀ x < k / p.b, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x
  sel_ok : selTableOk p hv k t.mem

private structure PopSelPost (p : FRTablesParams) (s₀ t : Memory.State) : Prop where
  frontier_eq : t.frontier = s₀.frontier
  wellFormed : Memory.WellFormed p.w t
  pop_eq : ∀ x < p.powB, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x
  sel_eq : ∀ x < p.powB, ∀ k < p.b,
    readPacked (p.base + p.offSel) p.b p.w t.mem (x * p.b + k) = select1Entry p.b x k

variable {p : FRTablesParams} {s₀ t : Memory.State}

private theorem initPopSel_step_post {k : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powB * p.b)
    (htfr : t.frontier = s₀.frontier) (htwf : Memory.WellFormed p.w t)
    (hpop : ∀ x < k / p.b, readPacked (p.base + p.offPop) p.b p.w t.mem x = popcountEntry p.b x)
    (hsel : selTableOk p hv k t.mem) :
    PopSelInv p s₀ hv (k + 1) (k + 1, popSelCnt1 p.b k hv.b_pos)
      ⟨popSelMem2 p hv.b_pos k (popSelMem1 p hv.b_pos k t.mem), t.frontier⟩ := by
  set x0 := k / p.b with hx0_def
  set bit := k % p.b with hbit_def
  have hb := hv.b_pos
  have hx0 : x0 < p.powB := Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hk)
  have hbit : bit < p.b := Nat.mod_lt k hb
  have hx0_pow : x0 < 2 ^ p.b := hv.powB_eq ▸ hx0
  have hcnt0_eq := popSelCnt0_eq_rank1 hb hx0_pow
  simp only [← hx0_def, ← hbit_def] at hcnt0_eq
  have hcnt0_lt := popSelCnt0_lt hb hx0_pow
  have hwf2 : Memory.WellFormed p.w ⟨popSelMem2 p hb k (popSelMem1 p hb k t.mem), t.frontier⟩ := by
    unfold popSelMem2 popSelMem1
    split_ifs <;> first
      | exact wellFormed_writePacked hv.b_le_w (wellFormed_writePacked hv.b_le_w htwf)
      | exact wellFormed_writePacked hv.b_le_w htwf
      | exact htwf
  have hpop1 (x : ℕ) (hx : x < x0) :
      readPacked (p.base + p.offPop) p.b p.w (popSelMem1 p hb k t.mem) x = popcountEntry p.b x := by
    unfold popSelMem1
    split_ifs
    · exact (readPacked_writePacked_disjoint hv.w_pos (hx.trans hx0) (p.selIdx_lt hx0 hcnt0_lt)
        hv.disj_pop_sel).trans (hpop x hx)
    · exact hpop x hx
  have hmod_ne (hm : bit + 1 ≠ p.b) : (k + 1) % p.b = bit + 1 ∧ (k + 1) / p.b = x0 := by
    have h1 : (k + 1) % p.b = bit + 1 := by
      rw [← Nat.mod_add_mod, ← hbit_def, Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne hbit hm)]
    exact ⟨h1, by simp [Nat.succ_div, Nat.dvd_iff_mod_eq_zero, h1, x0]⟩
  refine ⟨rfl, htfr, hwf2, fun hm => ?_, fun x hx => ?_, fun x hx rk hrk => ?_⟩
  · by_cases hmod : bit + 1 = p.b
    · exact absurd (by rw [← Nat.mod_add_mod, ← hbit_def, hmod, Nat.mod_self]) hm
    · obtain ⟨hmod_eq, hdiv_eq⟩ := hmod_ne hmod
      rw [popSelCnt1_eq_rank1 hb hx0_pow, popSelCnt0_eq_rank1 hb (hdiv_eq ▸ hx0_pow)]
      exact congrArg₂ (FourRussians.rank1 p.b) (Fin.ext hdiv_eq.symm) (Fin.ext hmod_eq.symm)
  · unfold popSelMem2
    split_ifs with hm
    · have hdiv_eq : (k + 1) / p.b = x0 + 1 := by
        simp [Nat.succ_div, Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, hm, x0]
      rw [hdiv_eq] at hx
      rcases eq_or_ne x x0 with rfl | hne
      · have hcnt1 : popSelCnt1 p.b k hb = popcountEntry p.b x0 := by
          rw [popSelCnt1_eq_rank1 hb hx0_pow, popcountEntry, ← FourRussians.rank1_eq_popcount]
          exact congrArg₂ (FourRussians.rank1 p.b) (Fin.ext (Nat.mod_eq_of_lt hx0_pow).symm)
            (Fin.ext hm)
        rw [hcnt1, readPacked_writePacked_self _ _ _ _ _ (popcountEntry_lt_two_pow p.b x0)]
      · exact (readPacked_writePacked_of_ne hv.w_pos _ hne _).trans (hpop1 x (by omega))
    · exact hpop1 x ((hmod_ne hm).2 ▸ hx)
  · rw [show readPacked (p.base + p.offSel) p.b p.w (popSelMem2 p hb k (popSelMem1 p hb k t.mem))
        (x * p.b + rk) = readPacked (p.base + p.offSel) p.b p.w (popSelMem1 p hb k t.mem)
        (x * p.b + rk) by
      unfold popSelMem2
      split_ifs
      · exact readPacked_writePacked_disjoint hv.w_pos (p.selIdx_lt hx hrk) hx0 hv.disj_pop_sel.symm
      · rfl]
    rcases eq_or_ne x x0 with rfl | hne
    · have hsb0 : seenBitsFin p.b x0 k = ⟨bit, hbit.trans (Nat.lt_succ_self p.b)⟩ :=
        Fin.ext (seenBits_succ_self hb (k := k)).1
      have hsb1 : seenBitsFin p.b x0 (k + 1) = ⟨bit + 1, Nat.succ_lt_succ hbit⟩ :=
        Fin.ext (seenBits_succ_self hb (k := k)).2
      rw [hsb1, FourRussians.rank1_succ_of_testBit p.b ⟨x0, hx0_pow⟩ hbit]
      by_cases htb : x0.testBit bit
      · simp only [popSelMem1, ← hx0_def, ← hbit_def, htb, ↓reduceIte]
        rcases eq_or_ne rk (popSelCnt0 p.b k hb) with rfl | hrne
        · rw [readPacked_writePacked_self _ _ _ _ _ (hbit.trans Nat.lt_two_pow_self),
            hcnt0_eq, select1Entry_rank1_of_testBit hx0_pow hbit htb]
          simp
        · rw [readPacked_writePacked_of_ne hv.w_pos t.mem (by omega) bit, hsel x0 hx rk hrk, hsb0]
          simp only [← hcnt0_eq]
          split_ifs <;> first | rfl | omega
      · simp only [popSelMem1, ← hx0_def, ← hbit_def, htb, Bool.false_eq_true, ↓reduceIte,
          Nat.add_zero]
        rw [hsel x0 hx rk hrk, hsb0]
    · rw [show seenBitsFin p.b x (k + 1) = seenBitsFin p.b x k from
        Fin.ext (seenBits_succ_ne hb hne)]
      by_cases htb : (k / p.b).testBit (k % p.b)
      · simp only [popSelMem1, htb, ↓reduceIte]
        exact (readPacked_writePacked_of_ne hv.w_pos t.mem
          (fun h => hne (by nlinarith [hx0_def])) bit).trans (hsel x hx rk hrk)
      · simp only [popSelMem1, htb, Bool.false_eq_true, ↓reduceIte]
        exact hsel x hx rk hrk

private theorem initPopSel_step_iter_ft
    (hv : p.Valid s₀.frontier) {k : ℕ} (hk : k < p.powB * p.b) {st : ℕ × ℕ}
    (hinv : PopSelInv p s₀ hv k st t) :
    (p.w = p.w ∧ p.Valid t.frontier) ∧
      Memory.FramedTriple p.w t (initPopSelStepGenProg (p, st)) 9 (p.popRegion ∪ p.selRegion)
        (PopSelInv p s₀ hv (k + 1)) := by
  have hb := hv.b_pos
  rcases st with ⟨s1, acc⟩
  rcases hinv with ⟨hst, htfr, htwf, hacc, hpop, hsel'⟩
  dsimp only at hst hacc
  subst s1
  have hx0 : k / p.b < p.powB := Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hk)
  have hcnt0_eq : (if k % p.b = 0 then 0 else acc) = popSelCnt0 p.b k hb := by
    split_ifs with h0
    · simp [popSelCnt0, h0, FourRussians.rank1]
    · exact hacc h0
  have hc := popSelCnt0_lt hb (hv.powB_eq ▸ hx0)
  have hbase_lt : p.base < t.frontier := htfr ▸ hv.base_lt_frontier
  have hpost := initPopSel_step_post hv hk htfr htwf hpop hsel'
  refine ⟨⟨rfl, htfr ▸ hv⟩, ?_⟩
  by_cases htb : (k / p.b).testBit (k % p.b)
  · have hwrSel := framedTriple_writePackedGen (S := p.popRegion ∪ p.selRegion) hv.w_pos hv.b_le_w
      (p.selIdx_lt hx0 hc) htwf (htfr ▸ hv.sel_in_bounds) Set.subset_union_right (val := k % p.b)
    have hcnt1 : popSelCnt0 p.b k hb + 1 = popSelCnt1 p.b k hb := by simp [popSelCnt1, htb]
    have hmem1 : popSelMem1 p hb k t.mem =
        writePacked (p.base + p.offSel) p.b p.w t.mem (k / p.b * p.b + popSelCnt0 p.b k hb)
          (k % p.b) := by simp [popSelMem1, htb]
    have hwrPop := framedTriple_writePackedGen (S := p.popRegion ∪ p.selRegion) hv.w_pos hv.b_le_w
      hx0 (wellFormed_writePacked hv.b_le_w htwf) (htfr ▸ hv.pop_in_bounds) Set.subset_union_left
      (val := popSelCnt1 p.b k hb) (s := ⟨writePacked (p.base + p.offSel) p.b p.w t.mem
        (k / p.b * p.b + popSelCnt0 p.b k hb) (k % p.b), t.frontier⟩)
    simp only [initPopSelStepGenProg, pure_bind, hk, ↓reduceIte, hcnt0_eq,
      Nat.shiftRight_and_one, htb, Bool.toNat_true, hc, hcnt1]
    framed_triple
    · simpa [popSelMem2, hmem1, ‹k % p.b + 1 = p.b›] using hpost
    · simpa [popSelMem2, hmem1, ‹k % p.b + 1 ≠ p.b›] using hpost
  · have hbf := Bool.eq_false_iff.mpr htb
    have hcnt1 : popSelCnt0 p.b k hb = popSelCnt1 p.b k hb := by simp [popSelCnt1, hbf]
    have hmem1 : popSelMem1 p hb k t.mem = t.mem := by simp [popSelMem1, hbf]
    have hwrPop := framedTriple_writePackedGen (S := p.popRegion ∪ p.selRegion) hv.w_pos hv.b_le_w
      hx0 htwf (htfr ▸ hv.pop_in_bounds) Set.subset_union_left (val := popSelCnt1 p.b k hb)
    simp only [initPopSelStepGenProg, pure_bind, hk, ↓reduceIte, hcnt0_eq,
      Nat.shiftRight_and_one, hbf, Bool.toNat_false, zero_ne_one, hcnt1]
    framed_triple
    · simpa [popSelMem2, hmem1, ‹k % p.b + 1 = p.b›] using hpost
    · simpa [popSelMem2, hmem1, ‹k % p.b + 1 ≠ p.b›] using hpost

private theorem initPopSel_framedTriple (p : FRTablesParams) (s₀ : Memory.State)
    (hwf : Memory.WellFormed p.w s₀) (hv : p.Valid s₀.frontier)
    (hsel : ∀ i < p.powB * p.b, readPacked (p.base + p.offSel) p.b p.w s₀.mem i = p.b) :
    iterationSafe initPopSelStepGenProg
        (fun w' (p', _) s' => p'.w = w' ∧ p'.Valid s'.frontier) p.w p (p.powB * p.b) (0, 0) s₀ ∧
      Memory.FramedTriple p.w s₀ (initPopSelIterGenProg ((p, (0, 0)), p.powB * p.b))
        (9 * (p.powB * p.b)) (p.popRegion ∪ p.selRegion) (fun _ t => PopSelPost p s₀ t) := by
  refine Memory.FramedTriple.iterate (PopSelInv p s₀ hv)
    ⟨rfl, rfl, hwf, fun h => absurd (Nat.zero_mod _) h, fun _ h => by simp at h,
      fun x hx rk hrk => by
        simpa [seenBitsFin, seenBits, FourRussians.rank1] using hsel _ (p.selIdx_lt hx hrk)⟩
    (fun _ hk _ _ hinv _ => initPopSel_step_iter_ft hv hk hinv)
    fun _ _ ⟨_, htfr, htwf, _, hpop, hsel'⟩ _ => ?_
  rw [Nat.mul_div_cancel _ hv.b_pos] at hpop
  refine ⟨htfr, htwf, hpop, fun x hx k hk => ?_⟩
  have hfull : seenBitsFin p.b x (p.powB * p.b) = ⟨p.b, Nat.lt_succ_self _⟩ :=
    Fin.ext (seenBits_full (by
      have := Nat.succ_mul x p.b ▸ Nat.mul_le_mul_right p.b hx
      omega))
  rw [hsel' x hx k hk, hfull, FourRussians.rank1_eq_popcount]
  split_ifs with hlt
  · rfl
  · exact (select1Entry_eq_of_ge_popcount (by
      simpa [popcountEntry, Nat.mod_eq_of_lt (hv.powB_eq ▸ hx)] using not_lt.mp hlt)).symm

end InitPopSel

/-! ## Section 4: Pass 3 — `findKickTab` Construction -/

section InitFindKick

private def probeFindKickStepProg : ((FRTablesParams × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | (((p, word), (bS, thr)), r) => do
    let pLast ← readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), word * p.b + (bS - 1))
    let pPrev ←
      if r = 0 then pure 0
      else do
        let v ← readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), word * p.b + (r - 1))
        pure (v + 1)
    let pCur ← readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), word * p.b + r)
    if r ≤ pPrev then
      if pPrev ≤ pCur then
        if pCur ≤ p.b then
          let startNib := pPrev - r
          let nibCnt := pCur - r - startNib
          let dataWord := word >>> (pLast + 1)
          let entry := (dataWord >>> (4 * startNib)) &&& ((1 <<< (4 * nibCnt)) - 1)
          if thr ≤ entry then pure 1 else pure 0
        else pure 0
      else pure 0
    else pure 0

private theorem realizesBounded_probeFindKickStep :
    RealizesBounded .exact probeFindKickStepProg
      (appendWords (appendWords (appendWords frTablesParamsWords wordWords)
        (WordEncoding.encode (α := ℕ × ℕ))) wordWords)
      (WordEncoding.encode (α := ℕ))
      (fun w (((p, word), (bS, _)), r) s => p.w = w ∧ p.Valid s.frontier ∧
        word < p.powBHalf ∧ bS < p.b ∧ 0 < bS ∧ r < bS)
      (fun _ _ => 0) := by
  realize [realizesBounded_readPackedGen] cases ⟨⟨⟨p, word⟩, ⟨bS, thr⟩⟩, r⟩
  all_goals
    obtain ⟨rfl, hv, hwd, hbS, hbS0, hr⟩ := h
    have h4b := hv.four_b_lt_w
    have := hv.b_pos
    have := hv.powB_mul_b_lt
    have hidx (k : ℕ) (hk : k < p.b) := p.selIdx_lt (hwd.trans_le hv.powBHalf_le_powB) hk
    have hLast := hidx (bS - 1) (by omega)
    have hPrev := hidx (r - 1) (by omega)
    have hCur := hidx r (hr.trans hbS)
    have hrd (idx : ℕ) (hi : idx < p.powB * p.b) :
        (Memory.spec 0).clientState s
          (readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), idx)) = s ∧
        (Memory.spec 0).clientResult s
          (readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), idx)) < 2 ^ p.b :=
      ⟨rfl, readPacked_lt _ _ _ _ _⟩
    have hpb_lt := hv.two_pow_b_lt_two_pow_w
    have := (hrd _ hLast).2
    have := (hrd _ hPrev).2
    have := (hrd _ hCur).2
    simp only [(hrd _ hLast).1, (hrd _ hPrev).1] at *
    first
    | exact ⟨p.powB * p.b, trivial, hv.w_pos, hv.b_le_w, by assumption, by fits [hv.sel_in_bounds]⟩
    | fits
    | omega
    | exact Nat.one_shiftLeft _ ▸ Nat.one_le_two_pow
    | exact Nat.one_shiftLeft _ ▸ Nat.pow_lt_pow_right Nat.one_lt_two (by omega)

private def initFindKickStepGenProg : FRTablesParams × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (p, (stepIdx, found)) => do
    let _ ← Memory.read p.base
    let limit ← pure (p.powBHalf * p.b * p.b * p.b)
    if stepIdx < limit then
      let r ← pure (stepIdx % p.b)
      let q0 ← pure (stepIdx / p.b)
      let thr ← pure (q0 % p.b)
      let q1 ← pure (q0 / p.b)
      let bS ← pure (q1 % p.b)
      let word ← pure (q1 / p.b)
      let cur ← pure (if r = 0 then p.b else found)
      let nxt ←
        if r < bS then
          if cur = p.b then do
            let ok ← probeFindKickStepProg (((p, word), (bS, thr)), r)
            if ok = 1 then pure r else pure cur
          else pure cur
        else pure cur
      if r + 1 = p.b then
        writePackedGenProg ((((p.base, p.offKick), (p.b, p.w)), q0), nxt)
        pure (stepIdx + 1, nxt)
      else
        pure (stepIdx + 1, nxt)
    else
      pure (stepIdx, found)

private theorem one_le_memoryCost_initFindKickStep (d : FRTablesParams × (ℕ × ℕ))
    (s : Memory.State) :
    1 ≤ memoryCost (initFindKickStepGenProg d) s := by
  rcases d with ⟨p, stepIdx, found⟩
  exact one_le_memoryCost_liftBind _ _ s

private structure FindKickStepBounds (p : FRTablesParams) (step : ℕ) : Prop where
  q0_lt : step / p.b < p.powBHalf * p.b * p.b
  word_lt : ((step / p.b) / p.b) / p.b < p.powBHalf
  bS_lt : ((step / p.b) / p.b) % p.b < p.b

private theorem findKick_step_bounds {p : FRTablesParams} {step frontier : ℕ}
    (hv : p.Valid frontier) (hstep : step < p.powBHalf * p.b * p.b * p.b) :
    FindKickStepBounds p step := by
  have hq0 : step / p.b < p.powBHalf * p.b * p.b :=
    Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hstep)
  have hq1 : (step / p.b) / p.b < p.powBHalf * p.b :=
    Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hq0)
  exact ⟨hq0, Nat.div_lt_of_lt_mul (Nat.mul_comm .. ▸ hq1), Nat.mod_lt _ hv.b_pos⟩

private theorem realizesBounded_initFindKickStep :
    RealizesBounded .exact initFindKickStepGenProg
      (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (p, _) s => p.w = w ∧ p.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_probeFindKickStep, realizesBounded_writePackedGen] cases ⟨p, step, found⟩
  all_goals
    obtain ⟨rfl, hv⟩ := h
    have hf_w : Fits p.w found := by
      have h1 := hwords (Fin.natAdd 8 ⟨1, Nat.lt_succ_self 1⟩)
      simp only [appendWords, Function.Embedding.trans_apply, Fin.appendEquiv_apply,
        Function.Embedding.coeFn_mk, Fin.append_right] at h1
      exact h1
    have := hv.b_pos
    have := hv.base_lt_frontier
    have := hv.powBHalf_mul_cube_lt
    have := hv.four_b_lt_w
    have hpK3_w : Fits p.w (p.powBHalf * p.b * p.b) := by fits
    have hpK2_w : Fits p.w (p.powBHalf * p.b) := by fits
    have hpBh_w : Fits p.w p.powBHalf := by fits
    first
    | fits
    | omega
    | exact ⟨p.powBHalf * p.b * p.b, rfl, hv.w_pos, hv.b_le_w,
        (findKick_step_bounds hv ‹_›).q0_lt, by fits [hv.kick_in_bounds]⟩
    | exact (findKick_step_bounds hv ‹_›).word_lt
    | exact (findKick_step_bounds hv ‹_›).bS_lt

private def initFindKickIterGenProg : (FRTablesParams × (ℕ × ℕ)) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((p, st), fuel) => iterate initFindKickStepGenProg p fuel st

private theorem realizesBounded_initFindKickIter :
    RealizesBounded .exact initFindKickIterGenProg
      (appendWords (appendWords frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ)))
        wordWords)
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w ((p, st), fuel) s => iterationSafe initFindKickStepGenProg
        (fun w' (p', _) s' => p'.w = w' ∧ p'.Valid s'.frontier) w p fuel st s)
      (fun _ _ => 0) :=
  RealizesBounded.iterate₀ frTablesParamsWords (WordEncoding.encode (α := ℕ × ℕ))
    realizesBounded_initFindKickStep one_le_memoryCost_initFindKickStep

private def partialFindKick (b word bS thr m : ℕ) : ℕ :=
  if bS = 0 then b
  else ((List.range (min m bS)).find? (findKickPred b word bS thr)).getD b

private theorem partialFindKick_le {b : ℕ} (word bS thr m : ℕ) (hbS : bS ≤ b) :
    partialFindKick b word bS thr m ≤ b := by
  unfold partialFindKick
  split_ifs
  · exact le_rfl
  · cases hf : (List.range (min m bS)).find? (findKickPred b word bS thr) with
    | none => simp
    | some r =>
      exact ((List.mem_range.mp (List.mem_of_find?_eq_some hf)).le.trans
        (Nat.min_le_right _ _)).trans hbS

private theorem partialFindKick_step {b : ℕ} (word bS thr m : ℕ) (hbS : bS ≤ b) :
    partialFindKick b word bS thr (m + 1) =
      if m < bS ∧ partialFindKick b word bS thr m = b then
        if findKickPred b word bS thr m then m else b
      else partialFindKick b word bS thr m := by
  unfold partialFindKick
  by_cases h0 : bS = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    by_cases hm : m < bS
    · rw [Nat.min_eq_left hm.le, Nat.min_eq_left hm, List.range_succ, List.find?_append]
      cases hf : (List.range m).find? (findKickPred b word bS thr) with
      | none => by_cases hp : findKickPred b word bS thr m <;> simp [hm, hp]
      | some r =>
        have hr : r < m := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        simp [hm, show r ≠ b by omega]
    · simp [hm, Nat.min_eq_right (not_lt.mp hm), Nat.min_eq_right (by omega : bS ≤ m + 1)]

/-- Pure partial scan value for step `k` before probing `r = k % b`. -/
private def findKickCur (b k : ℕ) : ℕ :=
  partialFindKick b (((k / b) / b) / b) (((k / b) / b) % b) ((k / b) % b) (k % b)

/-- Pure partial scan value for step `k` after probing `r = k % b`. -/
private def findKickNext (b k : ℕ) : ℕ :=
  partialFindKick b (((k / b) / b) / b) (((k / b) / b) % b) ((k / b) % b) (k % b + 1)

/-- Memory after the conditional `findKickTab` write at the end of step `k`. -/
private def findKickMem' (p : FRTablesParams) (k : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  if k % p.b + 1 = p.b then
    writePacked (p.base + p.offKick) p.b p.w mem (k / p.b) (findKickNext p.b k)
  else mem

private theorem probeFindKick_framedTriple {p : FRTablesParams} {s : Memory.State}
    {word bS thr r : ℕ} (hv : p.Valid s.frontier)
    (hsel : ∀ x < p.powB, ∀ k < p.b,
      readPacked (p.base + p.offSel) p.b p.w s.mem (x * p.b + k) = select1Entry p.b x k)
    (hwd : word < p.powBHalf) (hbS : bS < p.b) (hr : r < bS) :
    Memory.FramedTriple p.w s (probeFindKickStepProg (((p, word), (bS, thr)), r)) 6 ∅
      fun res t => res = (if findKickPred p.b word bS thr r then 1 else 0) ∧ t = s := by
  have hwd_pow := hwd.trans_le hv.powBHalf_le_powB
  have hrSel (k : ℕ) (hk : k < p.b) :
      Memory.FramedTriple p.w s
        (readPackedGenProg (((p.base, p.offSel), (p.b, p.w)), word * p.b + k)) 2 ∅
        fun res t => res = select1Entry p.b word k ∧ t = s :=
    (framedTriple_readPackedGen hv.w_pos (p.selIdx_lt hwd_pow hk) hv.sel_in_bounds).mono le_rfl
      fun _ _ ⟨hrd, ht⟩ => ⟨hrd.trans (hsel word hwd_pow k hk), ht⟩
  have hL := hrSel (bS - 1) (by omega)
  have hC := hrSel r (hr.trans hbS)
  by_cases hr0 : r = 0
  · subst hr0
    simp only [probeFindKickStepProg, ↓reduceIte, pure_bind]
    framed_triple [Nat.one_shiftLeft]
    all_goals simp_all [findKickPred, extractSubChunkEntry]
  · have hP := hrSel (r - 1) (by omega)
    simp only [probeFindKickStepProg, hr0, ↓reduceIte, pure_bind]
    framed_triple [Nat.one_shiftLeft]
    all_goals simp_all [findKickPred, extractSubChunkEntry]

private structure FindKickInv (p : FRTablesParams) (s₀ : Memory.State) (k : ℕ) (st : ℕ × ℕ)
    (t : Memory.State) : Prop where
  step_eq : st.1 = k
  frontier_eq : t.frontier = s₀.frontier
  wellFormed : Memory.WellFormed p.w t
  found_eq : k % p.b ≠ 0 → st.2 = findKickCur p.b k
  kick_done : ∀ q < k / p.b,
    readPacked (p.base + p.offKick) p.b p.w t.mem q =
      findKickPure p.b ((q / p.b) / p.b) ((q / p.b) % p.b) (q % p.b)

private structure FindKickPost (p : FRTablesParams) (s₀ t : Memory.State) : Prop where
  frontier_eq : t.frontier = s₀.frontier
  wellFormed : Memory.WellFormed p.w t
  kick_eq : ∀ word < p.powBHalf, ∀ bS < p.b, ∀ thr < p.b,
    readPacked (p.base + p.offKick) p.b p.w t.mem ((word * p.b + bS) * p.b + thr) =
      findKickPure p.b word bS thr

variable {p : FRTablesParams} {s₀ t : Memory.State}

private theorem initFindKick_step_post {k : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powBHalf * p.b * p.b * p.b)
    (htfr : t.frontier = s₀.frontier) (htwf : Memory.WellFormed p.w t)
    (hkick : ∀ q < k / p.b, readPacked (p.base + p.offKick) p.b p.w t.mem q =
      findKickPure p.b ((q / p.b) / p.b) ((q / p.b) % p.b) (q % p.b)) :
    FindKickInv p s₀ (k + 1) (k + 1, findKickNext p.b k) ⟨findKickMem' p k t.mem, t.frontier⟩ := by
  have hb := hv.b_pos
  have hs := findKick_step_bounds hv hk
  have hwf' : Memory.WellFormed p.w ⟨findKickMem' p k t.mem, t.frontier⟩ := by
    unfold findKickMem'
    split_ifs <;> first | exact wellFormed_writePacked hv.b_le_w htwf | exact htwf
  have hmod_ne (hfin : k % p.b + 1 ≠ p.b) :
      (k + 1) % p.b = k % p.b + 1 ∧ (k + 1) / p.b = k / p.b := by
    have h1 : (k + 1) % p.b = k % p.b + 1 := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt (Nat.lt_of_le_of_ne (Nat.mod_lt k hb) hfin)]
    exact ⟨h1, by simp [Nat.succ_div, Nat.dvd_iff_mod_eq_zero, h1]⟩
  refine ⟨rfl, htfr, hwf', fun hm => ?_, fun q hq => ?_⟩
  · by_cases hfin : k % p.b + 1 = p.b
    · exact absurd (by rw [← Nat.mod_add_mod, hfin, Nat.mod_self]) hm
    · obtain ⟨hmod, hdiv⟩ := hmod_ne hfin
      rw [findKickCur, findKickNext, hmod, hdiv]
  · unfold findKickMem'
    split_ifs with hfin
    · have hdiv : (k + 1) / p.b = k / p.b + 1 := by
        simp [Nat.succ_div, Nat.dvd_iff_mod_eq_zero, ← Nat.mod_add_mod, hfin]
      rw [hdiv] at hq
      rcases eq_or_ne q (k / p.b) with rfl | hne
      · dsimp only
        rw [findKickNext, readPacked_writePacked_self _ _ _ _ _
            ((partialFindKick_le _ _ _ _ hs.bS_lt.le).trans_lt Nat.lt_two_pow_self),
          hfin, partialFindKick, findKickPure, Nat.min_eq_right hs.bS_lt.le]
      · exact (readPacked_writePacked_of_ne hv.w_pos t.mem hne _).trans (hkick q (by omega))
    · exact hkick q ((hmod_ne hfin).2 ▸ hq)

private theorem initFindKick_step_ft {k found : ℕ}
    (hv : p.Valid s₀.frontier) (hk : k < p.powBHalf * p.b * p.b * p.b)
    (htfr : t.frontier = s₀.frontier) (htwf : Memory.WellFormed p.w t)
    (hsel : ∀ x < p.powB, ∀ k' < p.b,
      readPacked (p.base + p.offSel) p.b p.w t.mem (x * p.b + k') = select1Entry p.b x k')
    (hacc : k % p.b ≠ 0 → found = findKickCur p.b k)
    (hkick : ∀ q < k / p.b, readPacked (p.base + p.offKick) p.b p.w t.mem q =
      findKickPure p.b ((q / p.b) / p.b) ((q / p.b) % p.b) (q % p.b)) :
    Memory.FramedTriple p.w t (initFindKickStepGenProg (p, (k, found))) 11 p.kickRegion
      (FindKickInv p s₀ (k + 1)) := by
  have hs := findKick_step_bounds hv hk
  have hcur : (if k % p.b = 0 then p.b else found) = findKickCur p.b k := by
    split_ifs with hr0
    · simp [findKickCur, partialFindKick, hr0]
    · exact hacc hr0
  have hstep_eq : findKickNext p.b k =
      if k % p.b < ((k / p.b) / p.b) % p.b ∧ findKickCur p.b k = p.b then
        if findKickPred p.b (((k / p.b) / p.b) / p.b) (((k / p.b) / p.b) % p.b)
            ((k / p.b) % p.b) (k % p.b) then k % p.b else p.b
      else findKickCur p.b k :=
    partialFindKick_step _ _ _ _ hs.bS_lt.le
  have hbase_lt : p.base < t.frontier := htfr ▸ hv.base_lt_frontier
  have hpost := initFindKick_step_post hv hk htfr htwf hkick
  have hwr := framedTriple_writePackedGen (S := p.kickRegion) hv.w_pos hv.b_le_w hs.q0_lt htwf
    (htfr ▸ hv.kick_in_bounds) Set.Subset.rfl (val := findKickNext p.b k)
  by_cases hr : k % p.b < ((k / p.b) / p.b) % p.b
  · by_cases hc : findKickCur p.b k = p.b
    · have hpr := probeFindKick_framedTriple (thr := (k / p.b) % p.b) (htfr ▸ hv) hsel
        hs.word_lt hs.bS_lt hr
      cases hp : findKickPred p.b (((k / p.b) / p.b) / p.b) (((k / p.b) / p.b) % p.b)
          ((k / p.b) % p.b) (k % p.b)
      · have hnxt : findKickNext p.b k = p.b := by simp [hstep_eq, hr, hc, hp]
        rw [hnxt] at hwr
        simp only [initFindKickStepGenProg, pure_bind, hk, ↓reduceIte, hcur, hr, hc]
        framed_triple [hp, Bool.false_eq_true, zero_ne_one]
        · simpa [findKickMem', hnxt, ‹k % p.b + 1 = p.b›] using hpost
        · simpa [findKickMem', hnxt, ‹k % p.b + 1 ≠ p.b›] using hpost
      · have hnxt : findKickNext p.b k = k % p.b := by simp [hstep_eq, hr, hc, hp]
        rw [hnxt] at hwr
        simp only [initFindKickStepGenProg, pure_bind, hk, ↓reduceIte, hcur, hr, hc]
        framed_triple [hp]
        · simpa [findKickMem', hnxt, ‹k % p.b + 1 = p.b›] using hpost
        · simpa [findKickMem', hnxt, ‹k % p.b + 1 ≠ p.b›] using hpost
    · have hnxt : findKickNext p.b k = findKickCur p.b k := by simp [hstep_eq, hr, hc]
      rw [hnxt] at hwr
      simp only [initFindKickStepGenProg, pure_bind, hk, ↓reduceIte, hcur, hr, hc]
      framed_triple
      · simpa [findKickMem', hnxt, ‹k % p.b + 1 = p.b›] using hpost
      · simpa [findKickMem', hnxt, ‹k % p.b + 1 ≠ p.b›] using hpost
  · have hnxt : findKickNext p.b k = findKickCur p.b k := by simp [hstep_eq, hr]
    rw [hnxt] at hwr
    simp only [initFindKickStepGenProg, pure_bind, hk, ↓reduceIte, hcur, hr]
    framed_triple
    · simpa [findKickMem', hnxt, ‹k % p.b + 1 = p.b›] using hpost
    · simpa [findKickMem', hnxt, ‹k % p.b + 1 ≠ p.b›] using hpost

private theorem initFindKick_framedTriple (p : FRTablesParams) (s₀ : Memory.State)
    (hwf : Memory.WellFormed p.w s₀) (hv : p.Valid s₀.frontier)
    (hsel : ∀ x < p.powB, ∀ k < p.b,
      readPacked (p.base + p.offSel) p.b p.w s₀.mem (x * p.b + k) = select1Entry p.b x k) :
    iterationSafe initFindKickStepGenProg
        (fun w' (p', _) s' => p'.w = w' ∧ p'.Valid s'.frontier) p.w p
        (p.powBHalf * p.b * p.b * p.b) (0, p.b) s₀ ∧
      Memory.FramedTriple p.w s₀
        (initFindKickIterGenProg ((p, (0, p.b)), p.powBHalf * p.b * p.b * p.b))
        (11 * (p.powBHalf * p.b * p.b * p.b)) p.kickRegion (fun _ t => FindKickPost p s₀ t) := by
  refine Memory.FramedTriple.iterate (FindKickInv p s₀)
    ⟨rfl, rfl, hwf, fun h => absurd (Nat.zero_mod _) h, fun _ h => by simp at h⟩
    (fun k hk st t hinv hm => ?_)
    fun _ _ ⟨_, htfr, htwf, _, hkick⟩ _ => ⟨htfr, htwf, fun word hwd bS hbS thr hthr => by
      rw [Nat.mul_div_cancel _ hv.b_pos] at hkick
      rw [hkick _ (p.kickIdx_lt hwd hbS hthr)]
      have hm (x y : ℕ) (hy : y < p.b) : (x * p.b + y) / p.b = x ∧ (x * p.b + y) % p.b = y :=
        ⟨by rw [Nat.mul_comm, Nat.mul_add_div hv.b_pos, Nat.div_eq_of_lt hy, Nat.add_zero],
         by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]⟩
      rw [(hm _ _ hthr).1, (hm _ _ hthr).2, (hm _ _ hbS).1, (hm _ _ hbS).2]⟩
  rcases st with ⟨s1, found⟩
  rcases hinv with ⟨hst, htfr, htwf, hacc, hkick⟩
  dsimp only at hst hacc
  subst s1
  exact ⟨⟨rfl, htfr ▸ hv⟩, initFindKick_step_ft hv hk htfr htwf (fun x hx k' hk' =>
    hsel x hx k' hk' ▸ readPacked_congr hv.w_pos (fun a haS => hm.mem_eq_of_not_mem (by
      have := hv.sel_in_bounds
      omega) (Set.disjoint_left.mp hv.disjoint_sel_kick haS)) (p.selIdx_lt hx hk')) hacc hkick⟩

end InitFindKick

/-! ## Section 5: Combined Initialization Program and Specifications -/

/-- Deterministic `O(p.powB * p.b + p.powBHalf * p.b ^ 3)` Word-RAM subroutine initializing
`popcountTab`, `select1Tab`, and `findKickTab` in `p.allRegion`. -/
def initFRTablesGenProg (p : FRTablesParams) : Memory.Prog Unit := do
  let limSel ← pure (p.powB * p.b)
  let _ ← fillSelectIterGenProg ((p, 0), limSel)
  let _ ← initPopSelIterGenProg ((p, (0, 0)), limSel)
  let limKick ← pure (p.powBHalf * p.b * p.b * p.b)
  let _ ← initFindKickIterGenProg ((p, (0, p.b)), limKick)
  pure ()

/-- Postcondition of `initFRTablesGenProg`: frontier preserved, word well-formedness maintained,
and all three Four-Russians lookup tables populated in `t.mem`. -/
structure FRTablesInitPost (p : FRTablesParams) (s₀ t : Memory.State) : Prop where
  /-- Heap frontier is unchanged. -/
  frontier_eq : t.frontier = s₀.frontier
  /-- Resulting memory state fits in `p.w`-bit machine words. -/
  wellFormed : Memory.WellFormed p.w t
  /-- Lookup tables match their pure specifications. -/
  rep : FRTablesRep p t.mem

/-- Frontier-bounded `RealizesBounded .exact` certificate for `initFRTablesGenProg`. -/
theorem realizesBounded_initFRTablesGen :
    RealizesBounded .exact initFRTablesGenProg frTablesParamsWords
      (WordEncoding.encode (α := Unit))
      (fun w p s => p.w = w ∧ p.Valid s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_fillSelectIter, realizesBounded_initPopSelIter,
    realizesBounded_initFindKickIter]
  all_goals
    obtain ⟨rfl, hv⟩ := h
    have := hv.b_pos
    have := hv.powB_mul_b_lt
    have := hv.powBHalf_mul_cube_lt
    have := hv.four_b_lt_w
    obtain ⟨hsafe1, hft1⟩ := fillSelect_framedTriple d s hmem hv
    obtain ⟨hfr1, hwf1, hsel1⟩ := hft1.post
    obtain ⟨hsafe2, hft2⟩ := initPopSel_framedTriple d _ hwf1 (hfr1 ▸ hv) hsel1
    obtain ⟨hfr2, hwf2, _, hsel2⟩ := hft2.post
    obtain ⟨hsafe3, _⟩ := initFindKick_framedTriple d _ hwf2 ((hfr2.trans hfr1) ▸ hv) hsel2
    first
    | fits
    | exact hsafe1
    | simpa only [clientState_width d.w] using hsafe2
    | simpa only [clientState_width d.w] using hsafe3

/-- `Memory.FramedTriple` specification for `initFRTablesGenProg`: initializes `FRTablesRep` in
`p.allRegion` within `14 * (p.powB * p.b) + 11 * (p.powBHalf * p.b * p.b * p.b)` charges. -/
theorem framedTriple_initFRTablesGen (p : FRTablesParams) (s₀ : Memory.State)
    (hwf : Memory.WellFormed p.w s₀) (hv : p.Valid s₀.frontier) :
    Memory.FramedTriple p.w s₀ (initFRTablesGenProg p)
      (14 * (p.powB * p.b) + 11 * (p.powBHalf * p.b * p.b * p.b)) p.allRegion
      (fun _ t => FRTablesInitPost p s₀ t) := by
  obtain ⟨_, t₁, _, _, h1e, _, hfr1, hwf1, hsel1⟩ :=
    (fillSelect_framedTriple p s₀ hwf hv).2.exists_eq
  obtain ⟨_, t₂, _, _, h2e, _, hfr2, hwf2, hpop2, hsel2⟩ :=
    (initPopSel_framedTriple p t₁ hwf1 (hfr1 ▸ hv) hsel1).2.exists_eq
  obtain ⟨_, t₃, _, _, h3e, hmod3, hfr3, hwf3, hkick3⟩ :=
    (initFindKick_framedTriple p t₂ hwf2 (hfr2 ▸ hfr1 ▸ hv) hsel2).2.exists_eq
  have hpost : FRTablesInitPost p s₀ t₃ := by
    refine ⟨hfr3.trans (hfr2.trans hfr1), hwf3, fun x hx => ?_, fun x hx k hk => ?_, hkick3⟩
    · rw [← hpop2 x hx]
      exact readPacked_congr hv.w_pos (fun a haP => hmod3.mem_eq_of_not_mem (by
        have := hv.pop_in_bounds
        omega) (Set.disjoint_left.mp hv.disjoint_pop_kick haP)) hx
    · rw [← hsel2 x hx k hk]
      exact readPacked_congr hv.w_pos (fun a haS => hmod3.mem_eq_of_not_mem (by
        have := hv.sel_in_bounds
        omega) (Set.disjoint_left.mp hv.disjoint_sel_kick haS)) (p.selIdx_lt hx hk)
  unfold initFRTablesGenProg
  simp only [pure_bind]
  have h3 := h3e.call_eq (S := p.allRegion) (k := fun _ => pure ()) Set.subset_union_right
    (Memory.FramedTriple.pure (c := 0) (Q := fun _ t => FRTablesInitPost p s₀ t) hpost)
  have h2 := h2e.call_eq (S := p.allRegion) (k := fun _ => _) Set.subset_union_left h3
  exact (h1e.call_eq (k := fun _ => _) (Set.subset_union_right.trans Set.subset_union_left)
    h2).mono (by omega) fun _ _ => id

end Cslib.DataStructure.Dictionary.WordRAM.FourRussians

end
