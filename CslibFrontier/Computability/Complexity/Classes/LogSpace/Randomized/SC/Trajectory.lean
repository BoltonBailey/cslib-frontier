/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.SC.Machine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact trajectory, seed-finding, and step-count analysis of `nisanQM`

Establishes the complete step-by-step execution semantics of the flat deterministic `QueryMachine`
`nisanQM M` defined in `SC.Machine`:
1. **Inner walks and counting loops** (`runFrom_walk`, `runFrom_countLoop`): evaluates each
   `walkLenOf`-step pseudorandom walk and accumulates hit counts over `x < 2 ^ b`.
2. **Pairwise squaring check** (`runFrom_pairCheck_q2Loop`, `runFrom_pairCheck`): for each vertex
   pair `(q1, q3) ∈ (Fin N)²`, computes `∑ q2, P(q1, q2) * P(q2, q3)` in phases `0` and `1` and
   adds the exact integer discrepancy `|2^b · P'(q1, q3) - ∑ q2, P(q1, q2) · P(q2, q3)|` in
   phase `2`.
3. **Candidate and level loops** (`runFrom_candCheck`, `exists_good_seed_at_level`,
   `runFrom_level`, `runFrom_all_levels`): finds the first packed Toeplitz seed `h* < 2^(3b - 1)`
   meeting the `8 · 2^dLvl · err ≤ 2^(2b)` threshold at each of the `dLvl` doubling levels.
4. **Final acceptance tally** (`runFrom_full`): runs phase `3` over all `x < 2 ^ b` to count
   accepting pseudorandom walks and halts in phase `4`, returning a `FullRunResult` witness.

## Main results

* `Cslib.Complexity.NisanSC.runFrom_full`: complete end-to-end halting trajectory, `ValidState`
  preservation, polynomial step budget, and exact halting acceptance count for `nisanQM M`.

## Implementation notes

Every loop layer is proved via `RunsValid.iterate` over an explicit intermediate-state function
(`walkState`, `countLoopState`, `pairQ2State`, `candPairState`), keeping all arithmetic on
non-exposed `pOf` fields (`pOf_twoPowB`, `pOf_twoPowDLvl`, etc.) to prevent `whnf` blowup.
All internal trajectory states and loop lemmas remain `private`; only `runFrom_full` is exported.
-/

public section

namespace Cslib.Complexity.NisanSC

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeNTM.ConfigurationGraph
open Cslib.Probability Finset
open scoped BigOperators

private theorem sum_range_le_mul (f : ℕ → ℕ) (B : ℕ) (hf : ∀ j, f j ≤ B) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i ≤ n * B := by
  simpa only [Finset.card_range, smul_eq_mul] using
    Finset.sum_le_card_nsmul (Finset.range n) f B fun j _ => hf j

section Trajectory

variable {k : ℕ} {State : Type} [Fintype State] (M : MultiTapePTM k Bool State)
variable (D d : ℕ) (w : List Bool)

private theorem nisanQM_halted_false {s : NisanState} (h : s.sc.phase < 4) :
    (nisanQM M).halted s = false :=
  decide_eq_false (Nat.not_le_of_lt h)

private theorem RunsValid.valid_end {s s' : NisanState} {steps : ℕ}
    (h : RunsValid M D d w s steps s') : ValidState M D d w s' :=
  h.eq ▸ h.valid steps le_rfl

/-! ### 1. Single walk and seed-counting loop -/

/-- Exact state after `t ≤ walkLenOf s.sc` steps of a single walk in `nisanQM`. -/
private noncomputable def walkState (s : NisanState) (hcur : s.sc.cur < (pOf M D d w).N)
    (t : ℕ) : NisanState :=
  let P := pOf M D d w
  let seeds := if s.sc.phase = 2 then s.sc.hCand :: s.hs else s.hs
  ⟨s.hs, { s.sc with
    r := t
    cur := ((List.range t).foldl
      (fun q r => compactCoinStep M D w q ((blockOfSeeds P.b seeds s.sc.x r).testBit 0))
      ⟨s.sc.cur, hcur⟩).val }⟩

/-- Run a single walk of length `walkLenOf s.sc` (`phase < 4`, `x < twoPowB`, `r = 0`). -/
private theorem runFrom_walk (s : NisanState) (hvs : ValidState M D d w s)
    (hph : s.sc.phase < 4) (hx : s.sc.x < (pOf M D d w).twoPowB) (hr0 : s.sc.r = 0) :
    ∀ t ≤ walkLenOf s.sc, (nisanQM M).runFrom w s t = walkState M D d w s hvs.cur_lt t := by
  intro t ht
  induction t with
  | zero =>
    rw [QueryMachine.runFrom_zero]
    rcases s with ⟨hs, sc⟩
    cases sc
    cases hr0
    rfl
  | succ t ih =>
    have hlt : t < walkLenOf s.sc := ht
    have hcoin : coinBit s.hs ⟨(pOf M D d w).b, s.sc.lvl, s.sc.hCand, s.sc.phase, s.sc.x, t⟩ =
        (blockOfSeeds (pOf M D d w).b
          (if s.sc.phase = 2 then s.sc.hCand :: s.hs else s.hs) s.sc.x t).testBit 0 := by
      refine coinBit_eq_blockOfSeeds _ _ hvs.lvl_eq ?_
      have hlt' : t < 2 ^ (if s.sc.phase = 2 then s.sc.hCand :: s.hs else s.hs).length :=
        hvs.walkLen_eq_two_pow ▸ hlt
      split_ifs at hlt' ⊢ <;> simpa only [List.length_cons] using hlt'
    rw [QueryMachine.runFrom_succ, ih (Nat.le_of_succ_le ht), QueryMachine.step,
      nisanQM_halted_false M (s := walkState M D d w s hvs.cur_lt t) hph]
    dsimp only [walkLenOf] at hlt
    simp only [Bool.false_eq_true, ↓reduceIte, nisanQM, QueryMachine.read, NisanState.coinArgs,
      scalarNext, walkState, walkLenOf, hvs.p_eq, Nat.not_le_of_lt hph, hx, hlt, hcoin]
    refine NisanState.ext rfl ?_
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      compactCoinStep, pOf_B, pOf_m]

/-- Active hit predicate evaluated on a vertex `v : Fin N` for phase `ph ∈ {0, 1, 2, 3}`. -/
private noncomputable def phaseHit (sc : NisanScalars) (v : Fin (pOf M D d w).N) : Bool :=
  if sc.phase = 0 then decide (v.val = sc.q2)
  else if sc.phase = 1 then decide (v.val = sc.q3)
  else if sc.phase = 2 then decide (v.val = sc.q3)
  else bad (k := k) (State := State) (pOf M D d w).B (pOf M D d w).m v.val

/-- Prefix count of hits over the first `j` seeds in `runFrom_countLoop`. -/
private noncomputable def countLoopPrefix (s : NisanState)
    (hstart_lt : startVertexOf s.sc < (pOf M D d w).N) (j : ℕ) : ℕ :=
  let P := pOf M D d w
  let seeds := if s.sc.phase = 2 then s.sc.hCand :: s.hs else s.hs
  ((List.range j).filter fun x =>
    phaseHit M D d w s.sc
      (walkOfSeeds (compactCoinStep M D w) P.b seeds x ⟨startVertexOf s.sc, hstart_lt⟩)).length

/-- State of `nisanQM` after processing the first `j` walks in `runFrom_countLoop`. -/
private noncomputable def countLoopState (s : NisanState)
    (hstart_lt : startVertexOf s.sc < (pOf M D d w).N) (j : ℕ) : NisanState :=
  ⟨s.hs,
    { s.sc with
      x := j, accCnt := countLoopPrefix M D d w s hstart_lt j, r := 0, cur := startVertexOf s.sc }⟩

/-- State at the end of a `countLoop` over all `twoPowB` seeds with final tally `cnt`. -/
private noncomputable def countLoopDoneState (s : NisanState) (cnt : ℕ) : NisanState :=
  ⟨s.hs, { s.sc with x := (pOf M D d w).twoPowB, accCnt := cnt, r := 0, cur := startVertexOf s.sc }⟩

private theorem countLoopState_valid (s : NisanState) (hvs : ValidState M D d w s)
    (hstart_lt : startVertexOf s.sc < (pOf M D d w).N) {m : ℕ} (hm : m ≤ (pOf M D d w).twoPowB) :
    ValidState M D d w (countLoopState M D d w s hstart_lt m) := by
  have hcnt : countLoopPrefix M D d w s hstart_lt m ≤ m := by
    simpa only [countLoopPrefix, List.length_range] using List.length_filter_le _ (List.range m)
  exact hvs.withWalk hm (hcnt.trans hm) (Nat.zero_le _) hstart_lt

/-- One round of `runFrom_countLoop`: walk `L` steps for seed `j` and update `accCnt`. -/
private theorem runFrom_countLoop_round (s : NisanState) (hvs : ValidState M D d w s)
    (hph : s.sc.phase < 4) (hstart_lt : startVertexOf s.sc < (pOf M D d w).N)
    {j : ℕ} (hj : j < (pOf M D d w).twoPowB) :
    RunsValid M D d w (countLoopState M D d w s hstart_lt j) (walkLenOf s.sc + 1)
      (countLoopState M D d w s hstart_lt (j + 1)) := by
  let P := pOf M D d w
  let seeds := if s.sc.phase = 2 then s.sc.hCand :: s.hs else s.hs
  let L := walkLenOf s.sc
  let stAt := countLoopState M D d w s hstart_lt
  have hvj := countLoopState_valid M D d w s hvs hstart_lt hj.le
  have hwalk := runFrom_walk M D d w (stAt j) hvj hph hj rfl
  have hwalk_rv : RunsValid M D d w (stAt j) L (walkState M D d w (stAt j) hstart_lt L) :=
    ⟨hwalk L le_rfl,
      fun t ht => hwalk t ht ▸
        hvj.withWalk hvj.x_le hvj.accCnt_le (ht.trans hvs.walkLen_le) (Fin.isLt _),
      fun t ht => hwalk t ht.le ▸ nisanQM_halted_false M hph⟩
  refine hwalk_rv.snoc (nisanQM_halted_false M hph) ?_
    (countLoopState_valid M D d w s hvs hstart_lt hj)
  have hhit_eq : walkHitOf k (State := State) (walkState M D d w (stAt j) hstart_lt L).sc =
      phaseHit M D d w s.sc
        (walkOfSeeds (compactCoinStep M D w) P.b seeds j ⟨startVertexOf s.sc, hstart_lt⟩) := by
    simp only [walkHitOf, phaseHit, walkState, walkOfSeeds, stAt, countLoopState, hvs.p_eq,
      hvs.walkLen_eq_two_pow, L, seeds, P]
    rfl
  have hcnt_succ : countLoopPrefix M D d w s hstart_lt (j + 1) =
      if phaseHit M D d w s.sc
          (walkOfSeeds (compactCoinStep M D w) P.b seeds j ⟨startVertexOf s.sc, hstart_lt⟩) then
        countLoopPrefix M D d w s hstart_lt j + 1
      else countLoopPrefix M D d w s hstart_lt j := by
    dsimp only [countLoopPrefix]
    rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
    cases phaseHit M D d w s.sc
        (walkOfSeeds (compactCoinStep M D w) P.b seeds j ⟨startVertexOf s.sc, hstart_lt⟩) <;>
      simp only [List.length_cons, List.length_nil, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
  have hnot4 : ¬ 4 ≤ (walkState M D d w (stAt j) hstart_lt L).sc.phase := Nat.not_le_of_lt hph
  have hxlt : (walkState M D d w (stAt j) hstart_lt L).sc.x <
      (walkState M D d w (stAt j) hstart_lt L).sc.p.twoPowB := by
    dsimp only [walkState, stAt, countLoopState]
    rwa [hvs.p_eq]
  have hnotr : ¬ (walkState M D d w (stAt j) hstart_lt L).sc.r <
      walkLenOf (walkState M D d w (stAt j) hstart_lt L).sc := Nat.lt_irrefl L
  simp only [nisanQM, QueryMachine.read, scalarNext, hnot4, hxlt, hnotr, hhit_eq,
    ↓reduceIte, Bool.false_eq_true]
  refine NisanState.ext rfl ?_
  dsimp only [walkState, stAt, countLoopState, startVertexOf]
  rw [hcnt_succ]
  rfl

/-- Counting over all `x < twoPowB` walks of length `L = walkLenOf s.sc` in
`twoPowB * (L + 1)` steps. -/
private theorem runFrom_countLoop (s : NisanState) (hvs : ValidState M D d w s)
    (hph : s.sc.phase < 4)
    (hx0 : s.sc.x = 0) (hacc0 : s.sc.accCnt = 0) (hr0 : s.sc.r = 0)
    (hstart_eq : s.sc.cur = startVertexOf s.sc)
    (hstart_lt : startVertexOf s.sc < (pOf M D d w).N) :
    RunsValid M D d w s ((pOf M D d w).twoPowB * (walkLenOf s.sc + 1))
      (countLoopDoneState M D d w s
        (countLoopPrefix M D d w s hstart_lt (pOf M D d w).twoPowB)) := by
  have hst0 : countLoopState M D d w s hstart_lt 0 = s := by
    rcases s with ⟨hs, ⟨p, lvl, t2, hC, q1, q3, q2, te, sp, c1, ph, x, ac, r, cur⟩⟩
    simp only [countLoopState, countLoopPrefix, List.range_zero, List.filter_nil, List.length_nil]
    congr 1
    simp only [NisanScalars.mk.injEq, true_and]
    exact ⟨hx0.symm, hacc0.symm, hr0.symm, hstart_eq.symm⟩
  exact RunsValid.iterate M D d w (countLoopState M D d w s hstart_lt) (walkLenOf s.sc + 1)
    (pOf M D d w).twoPowB hst0 hvs fun _ hj =>
      runFrom_countLoop_round M D d w s hvs hph hstart_lt hj

/-- Combined count-loop + single phase-transition step combinator shared by phases `0`, `1`, `2`,
and `3` of `nisanQM`. -/
private theorem runFrom_countPhase_snoc (s sNext : NisanState) (hvs : ValidState M D d w s)
    (hph : s.sc.phase < 4) (hx0 : s.sc.x = 0) (hacc0 : s.sc.accCnt = 0) (hr0 : s.sc.r = 0)
    (hstart_eq : s.sc.cur = startVertexOf s.sc)
    (hstart_lt : startVertexOf s.sc < (pOf M D d w).N)
    {L cnt : ℕ} (hL : walkLenOf s.sc = L)
    (hcnt : countLoopPrefix M D d w s hstart_lt (pOf M D d w).twoPowB = cnt)
    (hstep :
      (nisanQM M).next (countLoopDoneState M D d w s cnt,
        (nisanQM M).read w (countLoopDoneState M D d w s cnt)) = sNext)
    (hvNext : ValidState M D d w sNext) :
    RunsValid M D d w s ((pOf M D d w).twoPowB * (L + 1) + 1) sNext := by
  have hc := runFrom_countLoop M D d w s hvs hph hx0 hacc0 hr0 hstart_eq hstart_lt
  rw [hL, hcnt] at hc
  exact hc.snoc (nisanQM_halted_false M hph) hstep hvNext

/-! ### 2. Inner `q2` loop and single-pair `(q1, q3)` squaring check -/

/-- Single `q2`-summand `P(q1, q2) * P(q2, q3)` for `runFrom_pairCheck_q2Loop`. -/
private noncomputable def pairTerm (hs : List ℕ) (q1F q3F : Fin (pOf M D d w).N) (j : ℕ) : ℕ :=
  if hj : j < (pOf M D d w).N then
    transCount (compactCoinStep M D w) (pOf M D d w).b hs q1F ⟨j, hj⟩ *
    transCount (compactCoinStep M D w) (pOf M D d w).b hs ⟨j, hj⟩ q3F
  else 0

private theorem pairTerm_le (hs : List ℕ) (q1F q3F : Fin (pOf M D d w).N) (j : ℕ) :
    pairTerm M D d w hs q1F q3F j ≤ (pOf M D d w).twoPow2B := by
  dsimp only [pairTerm]
  split_ifs with hj
  · exact (Nat.mul_le_mul (transCount_le_twoPowB M D d w ..)
      (transCount_le_twoPowB M D d w ..)).trans_eq (pOf_twoPowB_mul M D d w)
  · exact Nat.zero_le _

/-- Prefix sum of `pairTerm` over `0 .. j - 1`. -/
private noncomputable def pairSumPrefix (hs : List ℕ) (q1F q3F : Fin (pOf M D d w).N)
    (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, pairTerm M D d w hs q1F q3F i

/-- Full inner product `∑ q2, P(q1, q2) * P(q2, q3)` for a vertex pair `(q1F, q3F)`. -/
private noncomputable def pairSqSum (hs : List ℕ) (q1F q3F : Fin (pOf M D d w).N) : ℕ :=
  ∑ q2 : Fin (pOf M D d w).N,
    transCount (compactCoinStep M D w) (pOf M D d w).b hs q1F q2 *
    transCount (compactCoinStep M D w) (pOf M D d w).b hs q2 q3F

private theorem pairSumPrefix_fin (hs : List ℕ) (q1F q3F : Fin (pOf M D d w).N) :
    pairSumPrefix M D d w hs q1F q3F (pOf M D d w).N = pairSqSum M D d w hs q1F q3F := by
  rw [pairSumPrefix, pairSqSum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [pairTerm, i.isLt, ↓reduceDIte]
    rfl

/-- State after completing `j` iterations of the `q2` loop in `runFrom_pairCheck_q2Loop`. -/
private noncomputable def pairQ2State (s : NisanState) (hvs : ValidState M D d w s)
    (j : ℕ) : NisanState :=
  let P := pOf M D d w
  let q1F : Fin P.N := ⟨s.sc.q1, hvs.q1_lt⟩
  let q3F : Fin P.N := ⟨s.sc.q3, hvs.q3_lt⟩
  if hj : j < P.N then
    ⟨s.hs, { s.sc with
      q2 := j
      sumProd := pairSumPrefix M D d w s.hs q1F q3F j
      cnt1 := if _ : j = 0 then 0 else
        transCount (compactCoinStep M D w) P.b s.hs q1F
          ⟨j - 1, Nat.lt_of_le_of_lt (Nat.sub_le j 1) hj⟩
      phase := 0, x := 0, accCnt := 0, r := 0, cur := s.sc.q1 }⟩
  else
    ⟨s.hs, { s.sc with
      q2 := P.N - 1
      sumProd := pairSumPrefix M D d w s.hs q1F q3F P.N
      cnt1 := transCount (compactCoinStep M D w) P.b s.hs q1F
        ⟨P.N - 1, Nat.sub_lt (pOf_N_pos M D d w) Nat.one_pos⟩
      phase := 2, x := 0, accCnt := 0, r := 0, cur := s.sc.q1 }⟩

/-- Intermediate state between phase 0 and phase 1 for iteration `j < N` of the `q2` loop. -/
private noncomputable def pairQ2MidState (s : NisanState) (hvs : ValidState M D d w s)
    {j : ℕ} (hj : j < (pOf M D d w).N) : NisanState :=
  let P := pOf M D d w
  let q1F : Fin P.N := ⟨s.sc.q1, hvs.q1_lt⟩
  let q3F : Fin P.N := ⟨s.sc.q3, hvs.q3_lt⟩
  ⟨s.hs, { s.sc with
    q2 := j
    sumProd := pairSumPrefix M D d w s.hs q1F q3F j
    cnt1 := transCount (compactCoinStep M D w) P.b s.hs q1F ⟨j, hj⟩
    phase := 1, x := 0, accCnt := 0, r := 0, cur := j }⟩

/-- Phase-2 entry state after finishing the `q2` loop with inner product `sumP`. -/
private noncomputable def pairQ2EndState (s : NisanState) (hvs : ValidState M D d w s)
    (sumP : ℕ) : NisanState :=
  let P := pOf M D d w
  ⟨s.hs, { s.sc with
    q2 := P.N - 1
    sumProd := sumP
    cnt1 := transCount (compactCoinStep M D w) P.b s.hs ⟨s.sc.q1, hvs.q1_lt⟩
      ⟨P.N - 1, Nat.sub_lt (pOf_N_pos M D d w) Nat.one_pos⟩
    phase := 2, x := 0, accCnt := 0, r := 0, cur := s.sc.q1 }⟩

private theorem pairQ2State_valid (s : NisanState) (hvs : ValidState M D d w s)
    {j : ℕ} (hj : j ≤ (pOf M D d w).N) :
    ValidState M D d w (pairQ2State M D d w s hvs j) := by
  have hsum_le (m : ℕ) := sum_range_le_mul _ (pOf M D d w).twoPow2B
    (pairTerm_le M D d w s.hs ⟨s.sc.q1, hvs.q1_lt⟩ ⟨s.sc.q3, hvs.q3_lt⟩) m
  dsimp only [pairQ2State]
  by_cases hlt : j < (pOf M D d w).N
  · simp only [hlt, ↓reduceDIte]
    refine hvs.withPhase hlt ((hsum_le j).trans (Nat.mul_le_mul_right _ hj)) ?_
      (Nat.zero_le 4) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hvs.q1_lt
    split_ifs
    · exact Nat.zero_le _
    · exact transCount_le_twoPowB M D d w ..
  · simp only [hlt, ↓reduceDIte]
    exact hvs.withPhase (Nat.sub_lt (pOf_N_pos M D d w) Nat.one_pos) (hsum_le (pOf M D d w).N)
      (transCount_le_twoPowB M D d w ..) (by decide) (Nat.zero_le _) (Nat.zero_le _)
      (Nat.zero_le _) hvs.q1_lt

private theorem pairQ2MidState_valid (s : NisanState) (hvs : ValidState M D d w s)
    {j : ℕ} (hj : j < (pOf M D d w).N) :
    ValidState M D d w (pairQ2MidState M D d w s hvs hj) :=
  let hsum := sum_range_le_mul _ (pOf M D d w).twoPow2B
    (pairTerm_le M D d w s.hs ⟨s.sc.q1, hvs.q1_lt⟩ ⟨s.sc.q3, hvs.q3_lt⟩) j
  hvs.withPhase hj (hsum.trans (Nat.mul_le_mul_right _ hj.le))
    (transCount_le_twoPowB M D d w ..) (by decide) (Nat.zero_le _) (Nat.zero_le _)
    (Nat.zero_le _) hj

/-- Relate `countLoopPrefix` over `twoPowB` seeds to `transCount` for phases 0, 1, and 2. -/
private theorem countLoop_eq_transCount (s : NisanState) (seeds : List ℕ)
    (hseeds : (if s.sc.phase = 2 then s.sc.hCand :: s.hs else s.hs) = seeds)
    (u v : Fin (pOf M D d w).N) (hu : startVertexOf s.sc = u.val)
    (hhit : ∀ x : Fin (pOf M D d w).N, phaseHit M D d w s.sc x = decide (x = v)) :
    countLoopPrefix M D d w s (hu ▸ u.isLt) (pOf M D d w).twoPowB =
      transCount (compactCoinStep M D w) (pOf M D d w).b seeds u v := by
  have hu' : (⟨startVertexOf s.sc, hu ▸ u.isLt⟩ : Fin (pOf M D d w).N) = u := Fin.ext hu
  simp only [countLoopPrefix, hseeds, hu', hhit, pOf_twoPowB]
  exact (transCount_eq (compactCoinStep M D w) (pOf M D d w).b seeds u v).symm

/-- Phase 0 leg of one `q2` iteration: count `P(q1, j)` and transition to phase 1. -/
private theorem runFrom_pairCheck_q2_phase0 (s : NisanState) (hvs : ValidState M D d w s)
    {j : ℕ} (hj : j < (pOf M D d w).N) :
    RunsValid M D d w (pairQ2State M D d w s hvs j)
      ((pOf M D d w).twoPowB * (s.sc.twoPowLvl + 1) + 1)
      (pairQ2MidState M D d w s hvs hj) := by
  have hvj := pairQ2State_valid M D d w s hvs hj.le
  simp only [pairQ2State, hj, ↓reduceDIte] at hvj ⊢
  refine runFrom_countPhase_snoc M D d w _ (pairQ2MidState M D d w s hvs hj) hvj
    (by decide : 0 < 4) rfl rfl rfl rfl hvs.q1_lt rfl
    (countLoop_eq_transCount M D d w _ s.hs rfl ⟨s.sc.q1, hvs.q1_lt⟩ ⟨j, hj⟩ rfl
      fun x => by simp only [phaseHit, ↓reduceIte, Fin.ext_iff]) ?_
    (pairQ2MidState_valid M D d w s hvs hj)
  simp only [nisanQM, QueryMachine.read, scalarNext, countLoopDoneState, startVertexOf, hvs.p_eq,
    show ¬ 4 ≤ (0 : ℕ) by decide, Nat.lt_irrefl, ↓reduceIte, Bool.false_eq_true, pairQ2MidState]
  rfl

/-- Phase 1 leg of one `q2` iteration: count `P(j, q3)` and advance to `pairQ2State (j + 1)`. -/
private theorem runFrom_pairCheck_q2_phase1 (s : NisanState) (hvs : ValidState M D d w s)
    {j : ℕ} (hj : j < (pOf M D d w).N) :
    RunsValid M D d w (pairQ2MidState M D d w s hvs hj)
      ((pOf M D d w).twoPowB * (s.sc.twoPowLvl + 1) + 1)
      (pairQ2State M D d w s hvs (j + 1)) := by
  let q1F : Fin (pOf M D d w).N := ⟨s.sc.q1, hvs.q1_lt⟩
  let q3F : Fin (pOf M D d w).N := ⟨s.sc.q3, hvs.q3_lt⟩
  have hsum_succ : pairSumPrefix M D d w s.hs q1F q3F (j + 1) =
      pairSumPrefix M D d w s.hs q1F q3F j +
        transCount (compactCoinStep M D w) (pOf M D d w).b s.hs q1F ⟨j, hj⟩ *
        transCount (compactCoinStep M D w) (pOf M D d w).b s.hs ⟨j, hj⟩ q3F := by
    simp only [pairSumPrefix, Finset.sum_range_succ, pairTerm, hj, ↓reduceDIte]
  dsimp only [q1F, q3F] at hsum_succ
  refine runFrom_countPhase_snoc M D d w (pairQ2MidState M D d w s hvs hj)
    (pairQ2State M D d w s hvs (j + 1)) (pairQ2MidState_valid M D d w s hvs hj)
    (by decide : 1 < 4) rfl rfl rfl rfl hj rfl
    (countLoop_eq_transCount M D d w (pairQ2MidState M D d w s hvs hj) s.hs rfl ⟨j, hj⟩ q3F rfl
      fun x => by
        simp only [phaseHit, pairQ2MidState, q3F, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
          Fin.ext_iff]
        rfl) ?_
    (pairQ2State_valid M D d w s hvs hj)
  simp only [nisanQM, QueryMachine.read, scalarNext, countLoopDoneState, pairQ2MidState,
    startVertexOf, hvs.p_eq, show ¬ 4 ≤ (1 : ℕ) by decide, show (1 : ℕ) ≠ 0 by decide,
    Nat.lt_irrefl, ↓reduceIte]
  by_cases hnext : j + 1 < (pOf M D d w).N
  · simp only [hnext, Bool.false_eq_true, ↓reduceIte, pairQ2State, hvs.p_eq, ↓reduceDIte,
      Nat.add_one_ne_zero, Nat.add_sub_cancel, q3F]
    rw [hsum_succ]
    rfl
  · have hjN : j = (pOf M D d w).N - 1 := by omega
    have hj1N : j + 1 = (pOf M D d w).N := by omega
    simp only [hnext, Bool.false_eq_true, ↓reduceIte, pairQ2State, hvs.p_eq, ↓reduceDIte, q3F]
    refine NisanState.ext rfl ?_
    simp only [NisanScalars.mk.injEq, true_and, and_true]
    exact ⟨hjN, hsum_succ.symm.trans (congrArg (pairSumPrefix M D d w s.hs _ _) hj1N),
      congrArg (transCount (compactCoinStep M D w) (pOf M D d w).b s.hs q1F) (Fin.ext hjN)⟩

/-- Stage 1 of `runFrom_pairCheck`: run all `N` values of `q2` (`phase 0` + `phase 1`) for a
fixed `(q1, q3)`, arriving at `phase 2` with `sumProd = pairSqSum`. -/
private theorem runFrom_pairCheck_q2Loop (s : NisanState) (hvs : ValidState M D d w s)
    (hq2_0 : s.sc.q2 = 0) (hsp0 : s.sc.sumProd = 0) (hc1_0 : s.sc.cnt1 = 0)
    (hph0 : s.sc.phase = 0) (hx0 : s.sc.x = 0) (hacc0 : s.sc.accCnt = 0)
    (hr0 : s.sc.r = 0) (hcur : s.sc.cur = s.sc.q1) :
    RunsValid M D d w s
      ((pOf M D d w).N * (2 * ((pOf M D d w).twoPowB * (s.sc.twoPowLvl + 1) + 1)))
      (pairQ2EndState M D d w s hvs
        (pairSqSum M D d w s.hs ⟨s.sc.q1, hvs.q1_lt⟩ ⟨s.sc.q3, hvs.q3_lt⟩)) := by
  have hst0 : pairQ2State M D d w s hvs 0 = s := by
    rcases s with ⟨hs, ⟨p, lvl, t2, hC, q1, q3, q2, te, sp, c1, ph, x, ac, r, cur⟩⟩
    simp only [pairQ2State, pairSumPrefix, pOf_N_pos M D d w, ↓reduceDIte, Finset.sum_range_zero]
    congr 1
    simp only [NisanScalars.mk.injEq, true_and]
    exact ⟨hq2_0.symm, hsp0.symm, hc1_0.symm, hph0.symm, hx0.symm, hacc0.symm, hr0.symm, hcur.symm⟩
  have hit := RunsValid.iterate M D d w (pairQ2State M D d w s hvs)
    (2 * ((pOf M D d w).twoPowB * (s.sc.twoPowLvl + 1) + 1)) (pOf M D d w).N hst0 hvs
    fun j hj => by
      have hboth := (runFrom_pairCheck_q2_phase0 M D d w s hvs hj).trans
        (runFrom_pairCheck_q2_phase1 M D d w s hvs hj)
      rwa [← two_mul] at hboth
  have hend : pairQ2State M D d w s hvs (pOf M D d w).N =
      pairQ2EndState M D d w s hvs
        (pairSqSum M D d w s.hs ⟨s.sc.q1, hvs.q1_lt⟩ ⟨s.sc.q3, hvs.q3_lt⟩) := by
    simp only [pairQ2State, pairQ2EndState, Nat.lt_irrefl, ↓reduceDIte, pairSumPrefix_fin]
    rfl
  rwa [hend] at hit

/-- State produced by the final phase-2 transition step of `nisanQM`. -/
private def phase2NextState (P : NisanParams) (hs : List ℕ)
    (lvl twoPowLvl hCand q1 q3 newErr : ℕ) : NisanState :=
  if q3 + 1 < P.N then
    ⟨hs, { NisanScalars.fresh P lvl twoPowLvl hCand 0 q1 with
      q1, q3 := q3 + 1, totalErr := newErr }⟩
  else if q1 + 1 < P.N then
    ⟨hs, { NisanScalars.fresh P lvl twoPowLvl hCand 0 (q1 + 1) with
      q1 := q1 + 1, totalErr := newErr }⟩
  else if 8 * P.twoPowDLvl * newErr ≤ P.twoPow2B then
    let nextLvl := lvl + 1
    let nextTwoPow := twoPowLvl + twoPowLvl
    if nextLvl < P.dLvl then ⟨hCand :: hs, .fresh P nextLvl nextTwoPow 0 0 0⟩
    else ⟨hCand :: hs, .fresh P nextLvl nextTwoPow 0 3 P.u0⟩
  else
    ⟨hs, .fresh P lvl twoPowLvl (hCand + 1) 0 0⟩

/-- Evaluate the final phase-2 transition step of `runFrom_pairCheck`. -/
private theorem runFrom_pairCheck_finalStep (s : NisanState) (hvs : ValidState M D d w s)
    (sumP cntDir : ℕ) :
    (nisanQM M).next
      (countLoopDoneState M D d w (pairQ2EndState M D d w s hvs sumP) cntDir,
        (nisanQM M).read w
          (countLoopDoneState M D d w (pairQ2EndState M D d w s hvs sumP) cntDir)) =
      phase2NextState (pOf M D d w) s.hs s.sc.lvl s.sc.twoPowLvl s.sc.hCand s.sc.q1 s.sc.q3
        (s.sc.totalErr + Nat.dist ((pOf M D d w).twoPowB * cntDir) sumP) := by
  have hdist (a c : ℕ) : (a - c) + (c - a) = Nat.dist a c := rfl
  simp only [nisanQM, QueryMachine.read, phase2NextState, countLoopDoneState, pairQ2EndState,
    startVertexOf, scalarNext, NisanScalars.fresh, hvs.p_eq, show ¬ 4 ≤ (2 : ℕ) by decide,
    show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, Nat.lt_irrefl, ↓reduceIte, hdist]
  split_ifs <;> simp_all

/-- Updated `totalErr` after evaluating the `(s.sc.q1, s.sc.q3)` squaring discrepancy term. -/
private noncomputable def pairErrNext (s : NisanState) (hvs : ValidState M D d w s) : ℕ :=
  s.sc.totalErr + Nat.dist
    ((pOf M D d w).twoPowB *
      transCount (compactCoinStep M D w) (pOf M D d w).b (s.sc.hCand :: s.hs)
        ⟨s.sc.q1, hvs.q1_lt⟩ ⟨s.sc.q3, hvs.q3_lt⟩)
    (pairSqSum M D d w s.hs ⟨s.sc.q1, hvs.q1_lt⟩ ⟨s.sc.q3, hvs.q3_lt⟩)

/-- Run all `N` values of `q2` (`phase 0` + `phase 1`) and then `phase 2` for one fixed `(q1, q3)`,
updating `totalErr` by the `(q1, q3)` squaring discrepancy term. -/
private theorem runFrom_pairCheck (s : NisanState) (hvs : ValidState M D d w s)
    (hq2_0 : s.sc.q2 = 0) (hsp0 : s.sc.sumProd = 0) (hc1_0 : s.sc.cnt1 = 0)
    (hph0 : s.sc.phase = 0) (hx0 : s.sc.x = 0) (hacc0 : s.sc.accCnt = 0)
    (hr0 : s.sc.r = 0) (hcur : s.sc.cur = s.sc.q1)
    (hvNext :
      ValidState M D d w
        (phase2NextState (pOf M D d w) s.hs s.sc.lvl s.sc.twoPowLvl s.sc.hCand s.sc.q1 s.sc.q3
          (pairErrNext M D d w s hvs))) :
    RunsValid M D d w s
      (pairStepsOf (pOf M D d w).N (pOf M D d w).twoPowB s.sc.twoPowLvl)
      (phase2NextState (pOf M D d w) s.hs s.sc.lvl s.sc.twoPowLvl s.sc.hCand s.sc.q1 s.sc.q3
        (pairErrNext M D d w s hvs)) := by
  let q1F : Fin (pOf M D d w).N := ⟨s.sc.q1, hvs.q1_lt⟩
  let q3F : Fin (pOf M D d w).N := ⟨s.sc.q3, hvs.q3_lt⟩
  let stN := pairQ2EndState M D d w s hvs (pairSqSum M D d w s.hs q1F q3F)
  have h2loop := runFrom_pairCheck_q2Loop M D d w s hvs hq2_0 hsp0 hc1_0 hph0 hx0 hacc0 hr0 hcur
  refine h2loop.trans <| runFrom_countPhase_snoc M D d w stN _
    h2loop.valid_end (by decide : 2 < 4) rfl rfl rfl rfl hvs.q1_lt
    (by simp only [walkLenOf, stN, pairQ2EndState, ↓reduceIte, two_mul])
    (countLoop_eq_transCount M D d w stN (s.sc.hCand :: s.hs) rfl q1F q3F rfl fun x => by
      simp [phaseHit, stN, pairQ2EndState, q3F, Fin.ext_iff])
    (runFrom_pairCheck_finalStep M D d w s hvs _ _) hvNext

/-! ### 3. Candidate check, per-level hash finder, and full halting run -/

/-- Single `(u, v)` discrepancy summand for `runFrom_candCheck`. -/
private noncomputable def candCellErr (hs : List ℕ) (hCand u v : ℕ) : ℕ :=
  let P := pOf M D d w
  if h : u < P.N ∧ v < P.N then
    Nat.dist (P.twoPowB * transCount (compactCoinStep M D w) P.b (hCand :: hs) ⟨u, h.1⟩ ⟨v, h.2⟩)
      (pairSqSum M D d w hs ⟨u, h.1⟩ ⟨v, h.2⟩)
  else 0

private theorem candCellErr_le (hs : List ℕ) (hCand u v : ℕ) :
    candCellErr M D d w hs hCand u v ≤ ((pOf M D d w).N + 1) * (pOf M D d w).twoPow2B := by
  let P := pOf M D d w
  dsimp only [candCellErr, pairSqSum]
  split_ifs with h
  · have hlhs : P.twoPowB * transCount (compactCoinStep M D w) P.b (hCand :: hs) ⟨u, h.1⟩ ⟨v, h.2⟩ ≤
        P.twoPow2B :=
      (Nat.mul_le_mul_left _ (transCount_le_twoPowB M D d w ..)).trans_eq (pOf_twoPowB_mul M D d w)
    have hrhs : (∑ q2 : Fin P.N, transCount (compactCoinStep M D w) P.b hs ⟨u, h.1⟩ q2 *
        transCount (compactCoinStep M D w) P.b hs q2 ⟨v, h.2⟩) ≤ P.N * P.twoPow2B :=
      (Finset.sum_le_sum fun q2 _ =>
        (Nat.mul_le_mul (transCount_le_twoPowB M D d w ..)
          (transCount_le_twoPowB M D d w ..)).trans_eq (pOf_twoPowB_mul M D d w)).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
    have hdist (a b : ℕ) : Nat.dist a b ≤ max a b := by
      rw [Nat.dist]
      omega
    exact (hdist _ _).trans (max_le (hlhs.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      (hrhs.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))))
  · exact Nat.zero_le _

/-- Prefix sum of `candCellErr` over row-major pair indices `0 .. m - 1`. -/
private noncomputable def candErrPrefix (hs : List ℕ) (hCand m : ℕ) : ℕ :=
  ∑ idx ∈ Finset.range m, candCellErr M D d w hs hCand (idx / (pOf M D d w).N)
    (idx % (pOf M D d w).N)

private theorem candErrPrefix_full (hs : List ℕ) (hCand : ℕ) :
    candErrPrefix M D d w hs hCand ((pOf M D d w).N * (pOf M D d w).N) =
      squaringErrNat (compactCoinStep M D w) (pOf M D d w).b hs hCand := by
  rw [candErrPrefix, squaringErrNat, ← Fin.sum_univ_eq_sum_range,
    Fintype.sum_equiv finProdFinEquiv.symm _
      (fun p : Fin (pOf M D d w).N × Fin (pOf M D d w).N =>
        candCellErr M D d w hs hCand p.1.val p.2.val) (fun idx => by
      have hsym : finProdFinEquiv.symm idx =
          (⟨idx.val / (pOf M D d w).N, Nat.div_lt_of_lt_mul idx.isLt⟩,
            ⟨idx.val % (pOf M D d w).N, Nat.mod_lt _ (pOf_N_pos M D d w)⟩) := by
        rw [Equiv.symm_apply_eq, Fin.ext_iff, finProdFinEquiv_apply_val]
        have := Nat.div_add_mod idx.val (pOf M D d w).N
        dsimp only
        omega
      rw [hsym]), Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
    simp only [candCellErr, pairSqSum, u.isLt, v.isLt, and_self, ↓reduceDIte, pOf_twoPowB]
    rfl

/-- Target state after checking all `N * N` pairs for candidate `hCand`. -/
private noncomputable def candFinalState (hs : List ℕ) (hCand : ℕ) : NisanState :=
  let P := pOf M D d w
  if 8 * P.twoPowDLvl * squaringErrNat (compactCoinStep M D w) P.b hs hCand ≤ P.twoPow2B then
    levelEntryState P (hCand :: hs)
  else
    ⟨hs, .fresh P hs.length (2 ^ hs.length) (hCand + 1) 0 0⟩

/-- State after checking the first `m ≤ N * N` pairs for candidate `hCand`. -/
private noncomputable def candPairState (hs : List ℕ) (hCand m : ℕ) : NisanState :=
  let P := pOf M D d w
  if m < P.N * P.N then
    ⟨hs, { NisanScalars.fresh P hs.length (2 ^ hs.length) hCand 0 (m / P.N) with
      q1 := m / P.N, q3 := m % P.N, totalErr := candErrPrefix M D d w hs hCand m }⟩
  else candFinalState M D d w hs hCand

private theorem candPairState_valid (hs : List ℕ) (hCand : ℕ)
    (hlvl_lt : hs.length < (pOf M D d w).dLvl)
    (hhs_lt : ∀ h ∈ hs, h < (pOf M D d w).twoPow3B1)
    (hhC_lt : hCand < (pOf M D d w).twoPow3B1)
    (hu0_lt : (pOf M D d w).u0 < (pOf M D d w).N)
    {m : ℕ} (hm : m ≤ (pOf M D d w).N * (pOf M D d w).N) :
    ValidState M D d w (candPairState M D d w hs hCand m) := by
  let P := pOf M D d w
  have hcons_lt : ∀ h ∈ hCand :: hs, h < P.twoPow3B1 := fun h hh =>
    (List.mem_cons.mp hh).elim (fun e => e ▸ hhC_lt) (hhs_lt h)
  dsimp only [candPairState]
  split_ifs with hlt
  · have hdiv : m / P.N < P.N := Nat.div_lt_of_lt_mul hlt
    refine ⟨rfl, rfl, hlvl_lt.le, rfl, hhs_lt, hhC_lt.le, hdiv, Nat.mod_lt _ (pOf_N_pos M D d w),
      pOf_N_pos M D d w, ?_, Nat.zero_le _, Nat.zero_le _, Nat.zero_le 4, Nat.zero_le _,
      Nat.zero_le _, Nat.zero_le _, hdiv⟩
    have hpref := sum_range_le_mul _ ((P.N + 1) * P.twoPow2B)
      (fun idx => candCellErr_le M D d w hs hCand (idx / P.N) (idx % P.N)) m
    exact hpref.trans ((Nat.mul_le_mul_right _ hm).trans_eq (by ring))
  · dsimp only [candFinalState, levelEntryState]
    split_ifs
    · exact ValidState.of_fresh M D d w hlvl_lt hcons_lt (Nat.zero_le _) (Nat.zero_le 4)
        (pOf_N_pos M D d w)
    · exact ValidState.of_fresh M D d w hlvl_lt hcons_lt (Nat.zero_le _) (by decide) hu0_lt
    · exact ValidState.of_fresh M D d w hlvl_lt.le hhs_lt hhC_lt (Nat.zero_le 4)
        (pOf_N_pos M D d w)

/-- Row-major index advance matching `runFrom_pairCheck` to `candPairState`. -/
private theorem candPair_advance (hs : List ℕ) (hCand : ℕ)
    {m : ℕ} (hmlt : m < (pOf M D d w).N * (pOf M D d w).N) :
    phase2NextState (pOf M D d w) hs hs.length (2 ^ hs.length) hCand
      (m / (pOf M D d w).N) (m % (pOf M D d w).N) (candErrPrefix M D d w hs hCand (m + 1)) =
    candPairState M D d w hs hCand (m + 1) := by
  have hN_pos := pOf_N_pos M D d w
  have hdiv : m / (pOf M D d w).N < (pOf M D d w).N := Nat.div_lt_of_lt_mul hmlt
  have hmod : m % (pOf M D d w).N < (pOf M D d w).N := Nat.mod_lt m hN_pos
  have hdm := Nat.div_add_mod m (pOf M D d w).N
  dsimp only [phase2NextState]
  by_cases hq3 : m % (pOf M D d w).N + 1 < (pOf M D d w).N
  · have hm1 : m + 1 < (pOf M D d w).N * (pOf M D d w).N := by nlinarith
    have h1 : m + 1 = m % (pOf M D d w).N + 1 + (pOf M D d w).N * (m / (pOf M D d w).N) := by omega
    have hd1 : (m + 1) / (pOf M D d w).N = m / (pOf M D d w).N := by
      rw [h1, Nat.add_mul_div_left _ _ hN_pos, Nat.div_eq_of_lt hq3, Nat.zero_add]
    have hmod1 : (m + 1) % (pOf M D d w).N = m % (pOf M D d w).N + 1 := by
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hq3]
    simp only [hq3, ↓reduceIte, candPairState, hm1, hd1, hmod1]
  · have h1 : m + 1 = (pOf M D d w).N * (m / (pOf M D d w).N + 1) := by nlinarith
    by_cases hq1 : m / (pOf M D d w).N + 1 < (pOf M D d w).N
    · have hm1 : m + 1 < (pOf M D d w).N * (pOf M D d w).N := by nlinarith
      have hd1 : (m + 1) / (pOf M D d w).N = m / (pOf M D d w).N + 1 := by
        rw [h1, Nat.mul_div_cancel_left _ hN_pos]
      have hmod1 : (m + 1) % (pOf M D d w).N = 0 := by rw [h1, Nat.mul_mod_right]
      simp [hq3, hq1, candPairState, hm1, hd1, hmod1, NisanScalars.fresh]
    · have hm1 : m + 1 = (pOf M D d w).N * (pOf M D d w).N := by nlinarith
      simp [hq3, hq1, candPairState, hm1, candErrPrefix_full M D d w hs hCand, candFinalState,
        levelEntryState, pow_succ, mul_two]

/-- Checking all `N * N` pairs `(q1, q3)` for one candidate `hCand` in
`N * N * pairStepsOf P.N P.twoPowB (2 ^ lvl)` steps. -/
private theorem runFrom_candCheck (hs : List ℕ) (hCand : ℕ)
    (hlvl_lt : hs.length < (pOf M D d w).dLvl)
    (hhs_lt : ∀ h ∈ hs, h < (pOf M D d w).twoPow3B1)
    (hhC_lt : hCand < (pOf M D d w).twoPow3B1)
    (hu0_lt : (pOf M D d w).u0 < (pOf M D d w).N) :
    RunsValid M D d w
      ⟨hs, .fresh (pOf M D d w) hs.length (2 ^ hs.length) hCand 0 0⟩
      ((pOf M D d w).N * (pOf M D d w).N *
        pairStepsOf (pOf M D d w).N (pOf M D d w).twoPowB (2 ^ hs.length))
      (candFinalState M D d w hs hCand) := by
  have h0 : candPairState M D d w hs hCand 0 =
      ⟨hs, .fresh (pOf M D d w) hs.length (2 ^ hs.length) hCand 0 0⟩ := by
    simp only [candPairState, candErrPrefix, Nat.mul_pos (pOf_N_pos M D d w) (pOf_N_pos M D d w),
      ↓reduceIte, Nat.zero_div, Nat.zero_mod, Finset.sum_range_zero]
    rfl
  have hv0 := h0 ▸ candPairState_valid M D d w hs hCand hlvl_lt hhs_lt hhC_lt hu0_lt (Nat.zero_le _)
  have hit := RunsValid.iterate M D d w (candPairState M D d w hs hCand)
    (pairStepsOf (pOf M D d w).N (pOf M D d w).twoPowB (2 ^ hs.length))
    ((pOf M D d w).N * (pOf M D d w).N) h0 hv0 fun m hmlt => by
      have hvm := candPairState_valid M D d w hs hCand hlvl_lt hhs_lt hhC_lt hu0_lt hmlt.le
      simp only [candPairState, hmlt, ↓reduceIte] at hvm ⊢
      have hdiv : m / (pOf M D d w).N < (pOf M D d w).N := Nat.div_lt_of_lt_mul hmlt
      have hmod : m % (pOf M D d w).N < (pOf M D d w).N := Nat.mod_lt _ (pOf_N_pos M D d w)
      have hnewErr : pairErrNext M D d w _ hvm = candErrPrefix M D d w hs hCand (m + 1) := by
        simp only [pairErrNext, candErrPrefix, Finset.sum_range_succ, NisanScalars.fresh,
          candCellErr, hdiv, hmod, and_self, ↓reduceDIte]
      have hnext_eq :
          phase2NextState (pOf M D d w) hs hs.length (2 ^ hs.length) hCand
            (m / (pOf M D d w).N) (m % (pOf M D d w).N) (pairErrNext M D d w _ hvm) =
          candPairState M D d w hs hCand (m + 1) := by
        rw [hnewErr]
        exact candPair_advance M D d w hs hCand hmlt
      have hpc := runFrom_pairCheck M D d w _ hvm rfl rfl rfl rfl rfl rfl rfl rfl
        (hnext_eq ▸ candPairState_valid M D d w hs hCand hlvl_lt hhs_lt hhC_lt hu0_lt hmlt)
      change RunsValid M D d w _ _ (phase2NextState (pOf M D d w) hs hs.length (2 ^ hs.length)
        hCand (m / (pOf M D d w).N) (m % (pOf M D d w).N) (pairErrNext M D d w _ hvm)) at hpc
      rwa [hnext_eq] at hpc
  simpa only [candPairState, Nat.lt_irrefl, ↓reduceIte] using hit

/-- Existence of a good Toeplitz hash seed `h < twoPow3B1` at level `hs`. -/
private theorem exists_good_seed_at_level (hs : List ℕ) :
    ∃ h, h < (pOf M D d w).twoPow3B1 ∧
      8 * (pOf M D d w).twoPowDLvl *
        squaringErrNat (compactCoinStep M D w) (pOf M D d w).b hs h ≤
        (pOf M D d w).twoPow2B := by
  set P := pOf M D d w
  let logN := D * Fintype.card (Register k) * (Nat.log2 w.length + 2)
  let half := 2 * logN + P.dLvl + 3
  have hb_eq : P.b = 2 * half := pOf_b M D d w
  obtain ⟨h, hh_lt, herr⟩ :=
    exists_lt_two_pow_squaringErrNat_le (compactCoinStep M D w) (by omega : 1 ≤ half) hs
  rw [← hb_eq] at hh_lt herr
  refine ⟨h, (pOf_twoPow3B1 M D d w).symm ▸ hh_lt, ?_⟩
  have hN_le : P.N ≤ 2 ^ logN := by
    rw [pOf_N, vertexBound_eq_pow]
    have hm2 : w.length + 2 ≤ 2 ^ (Nat.log2 w.length + 2) := by
      have : w.length < 2 ^ (Nat.log2 w.length + 1) := Nat.lt_log2_self
      rw [pow_succ]
      omega
    exact (Nat.pow_le_pow_left hm2 _).trans_eq (by rw [← pow_mul, mul_comm])
  have h1 : 8 * P.twoPowDLvl * P.N ^ 2 ≤ 2 ^ half := by
    have h2d : P.twoPowDLvl = 2 ^ P.dLvl := pOf_twoPowDLvl M D d w
    rw [h2d]
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN_le 2)).trans_eq ?_
    rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_mul, mul_comm logN 2, ← pow_add, ← pow_add]
    exact congrArg (2 ^ ·) (by dsimp only [half]; omega)
  have h22b : ((2 : ℝ) ^ P.b) ^ 2 = (P.twoPow2B : ℝ) := by
    rw [pOf_twoPow2B]
    push_cast
    rw [← pow_mul, mul_comm]
  rw [div_le_div_iff₀ (by positivity) (by positivity), h22b] at herr
  have h1r : (8 * P.twoPowDLvl * P.N ^ 2 : ℝ) ≤ (2 : ℝ) ^ half := by exact_mod_cast h1
  have herr' : (squaringErrNat (compactCoinStep M D w) P.b hs h : ℝ) * (2 : ℝ) ^ half ≤
      (P.N : ℝ) ^ 2 * (P.twoPow2B : ℝ) := herr
  exact_mod_cast le_of_mul_le_mul_right (a := (2 : ℝ) ^ half) (calc
      (8 * (P.twoPowDLvl : ℝ) * (squaringErrNat (compactCoinStep M D w) P.b hs h : ℝ)) *
        (2 : ℝ) ^ half
      = 8 * (P.twoPowDLvl : ℝ) *
          ((squaringErrNat (compactCoinStep M D w) P.b hs h : ℝ) * (2 : ℝ) ^ half) := by ring
    _ ≤ 8 * (P.twoPowDLvl : ℝ) * ((P.N : ℝ) ^ 2 * (P.twoPow2B : ℝ)) :=
        mul_le_mul_of_nonneg_left herr' (by positivity)
    _ = (8 * (P.twoPowDLvl : ℝ) * (P.N : ℝ) ^ 2) * (P.twoPow2B : ℝ) := by ring
    _ ≤ (2 : ℝ) ^ half * (P.twoPow2B : ℝ) := mul_le_mul_of_nonneg_right h1r (by positivity)
    _ = (P.twoPow2B : ℝ) * (2 : ℝ) ^ half := mul_comm _ _) (by positivity)

/-- Finding the first good seed `h* < twoPow3B1` for level `hs.length < dLvl`. -/
private theorem runFrom_level (hs : List ℕ)
    (hlvl_lt : hs.length < (pOf M D d w).dLvl)
    (hhs_lt : ∀ h ∈ hs, h < (pOf M D d w).twoPow3B1)
    (hu0_lt : (pOf M D d w).u0 < (pOf M D d w).N) :
    ∃ (hStar steps : ℕ),
      hStar < (pOf M D d w).twoPow3B1 ∧
      8 * (pOf M D d w).twoPowDLvl *
        squaringErrNat (compactCoinStep M D w) (pOf M D d w).b hs hStar ≤
        (pOf M D d w).twoPow2B ∧
      1 ≤ steps ∧
      steps ≤ (pOf M D d w).twoPow3B1 *
        ((pOf M D d w).N * (pOf M D d w).N *
          pairStepsOf (pOf M D d w).N (pOf M D d w).twoPowB (2 ^ hs.length)) ∧
      RunsValid M D d w
        ⟨hs, .fresh (pOf M D d w) hs.length (2 ^ hs.length) 0 0 0⟩ steps
        (levelEntryState (pOf M D d w) (hStar :: hs)) := by
  classical
  let P := pOf M D d w
  have hex := exists_good_seed_at_level M D d w hs
  set hStar := Nat.find hex
  have hStar_spec := Nat.find_spec hex
  let cs := P.N * P.N * pairStepsOf P.N P.twoPowB (2 ^ hs.length)
  have hcs_pos : 1 ≤ cs := Nat.mul_pos (Nat.mul_pos (pOf_N_pos M D d w) (pOf_N_pos M D d w))
    (by dsimp only [pairStepsOf]; omega)
  let stH (j : ℕ) : NisanState := ⟨hs, .fresh P hs.length (2 ^ hs.length) j 0 0⟩
  have hv0 : ValidState M D d w (stH 0) :=
    ValidState.of_fresh M D d w hlvl_lt.le hhs_lt (Nat.zero_le _) (Nat.zero_le 4)
      (pOf_N_pos M D d w)
  have hpre := RunsValid.iterate M D d w stH cs hStar rfl hv0 fun j hjlt => by
    have hj_lt3 : j < P.twoPow3B1 := hjlt.trans hStar_spec.1
    have hnot_good : ¬ 8 * (pOf M D d w).twoPowDLvl *
        squaringErrNat (compactCoinStep M D w) (pOf M D d w).b hs j ≤ (pOf M D d w).twoPow2B :=
      fun hok => Nat.find_min hex hjlt ⟨hj_lt3, hok⟩
    simpa only [candFinalState, hnot_good, ↓reduceIte] using
      runFrom_candCheck M D d w hs j hlvl_lt hhs_lt hj_lt3 hu0_lt
  have hlast_ok : RunsValid M D d w (stH hStar) cs (levelEntryState P (hStar :: hs)) := by
    have hok : 8 * (pOf M D d w).twoPowDLvl *
        squaringErrNat (compactCoinStep M D w) (pOf M D d w).b hs hStar ≤ (pOf M D d w).twoPow2B :=
      hStar_spec.2
    simpa only [candFinalState, hok, ↓reduceIte] using
      runFrom_candCheck M D d w hs hStar hlvl_lt hhs_lt hStar_spec.1 hu0_lt
  refine ⟨hStar, (hStar + 1) * cs, hStar_spec.1, hStar_spec.2,
    Nat.mul_pos (Nat.succ_pos _) hcs_pos, Nat.mul_le_mul_right cs hStar_spec.1, ?_⟩
  simpa only [← Nat.succ_mul] using hpre.trans hlast_ok

/-- Inductive execution of all levels `0 .. ℓ` of `nisanQM` from `mkNisanStart`. -/
private theorem runFrom_all_levels (c : ℕ)
    (hs_run : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) (ℓ : ℕ)
    (hℓ : ℓ ≤ (pOf M (radixExponent State c) d w).dLvl) :
    ∃ (hs : List ℕ) (steps : ℕ),
      hs.length = ℓ ∧
      (∀ h ∈ hs, h < (pOf M (radixExponent State c) d w).twoPow3B1) ∧
      GoodSeedList M (radixExponent State c) d w hs ∧
      steps ≤ ℓ * ((pOf M (radixExponent State c) d w).twoPow3B1 *
        ((pOf M (radixExponent State c) d w).N * (pOf M (radixExponent State c) d w).N *
          pairStepsOf (pOf M (radixExponent State c) d w).N
            (pOf M (radixExponent State c) d w).twoPowB
            (pOf M (radixExponent State c) d w).twoPowDLvl)) ∧
      RunsValid M (radixExponent State c) d w
        (mkNisanStart k M (radixExponent State c) d w.length) steps
        (levelEntryState (pOf M (radixExponent State c) d w) hs) := by
  set D := radixExponent State c
  set P := pOf M D d w
  have hu0_lt := pOf_u0_lt M d w c hs_run
  induction ℓ with
  | zero =>
    refine ⟨[], 0, rfl, (fun _ h => nomatch h), (fun _ hj => absurd hj (Nat.not_lt_zero _)),
      Nat.zero_le _, ⟨?_, fun t ht => ?_, fun _ ht => absurd ht (Nat.not_lt_zero _)⟩⟩
    · have hd0 : 0 < P.dLvl := Nat.lt_of_lt_of_le Nat.zero_lt_one (pOf_dLvl_pos M D d w)
      simp only [QueryMachine.runFrom_zero, levelEntryState, List.length_nil, pow_zero, hd0,
        ↓reduceIte]
      rfl
    · obtain rfl := Nat.le_zero.mp ht
      rw [QueryMachine.runFrom_zero]
      exact ValidState.of_fresh M D d w (Nat.zero_le _) (fun _ h => nomatch h) (Nat.zero_le _)
        (Nat.zero_le 4) (pOf_N_pos M D d w)
  | succ ℓ ih =>
    obtain ⟨hs, st1, hlen, hlt3, hgood, hst1_le, hrv1⟩ := ih (Nat.le_of_succ_le hℓ)
    have hhs_lt : hs.length < P.dLvl := hlen ▸ hℓ
    simp only [levelEntryState, hhs_lt, ↓reduceIte] at hrv1
    obtain ⟨hStar, st2, hhStar_lt, hhStar_good, _, hst2_le, hrv2⟩ :=
      runFrom_level M D d w hs hhs_lt hlt3 hu0_lt
    refine ⟨hStar :: hs, st1 + st2, by simp only [List.length_cons, hlen],
      fun h hh => (List.mem_cons.mp hh).elim (fun e => e ▸ hhStar_lt) (hlt3 h), ?_, ?_,
      hrv1.trans hrv2⟩
    · rintro (_ | j) hj
      · simpa only [List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero] using hhStar_good
      · simpa only [List.drop_succ_cons, List.getElem_cons_succ] using
          hgood j (Nat.lt_of_succ_lt_succ hj)
    · have hpow : 2 ^ hs.length ≤ P.twoPowDLvl :=
        (pOf_twoPowDLvl M D d w).symm ▸ Nat.pow_le_pow_right two_pos hhs_lt.le
      have hst2' : st2 ≤ P.twoPow3B1 * (P.N * P.N * pairStepsOf P.N P.twoPowB P.twoPowDLvl) := by
        refine hst2_le.trans ?_
        dsimp only [pairStepsOf]
        gcongr
      rw [Nat.succ_mul]
      exact Nat.add_le_add hst1_le hst2'

/-- Complete end-to-end execution of `nisanQM` from `mkNisanStart` to halting (`phase = 4`). -/
theorem runFrom_full (c : ℕ)
    (hs_run : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) :
    ∃ (hsFinal : List ℕ) (steps : ℕ), FullRunResult M c d w hs_run hsFinal steps := by
  let D := radixExponent State c
  let P := pOf M D d w
  have hu0_lt := pOf_u0_lt M d w c hs_run
  obtain ⟨hsFinal, stLvl, hlenF, -, hgoodF, hstLvl_le, hrvLvl⟩ :=
    runFrom_all_levels M d w c hs_run (pOf M (radixExponent State c) d w).dLvl le_rfl
  simp only [levelEntryState, hlenF, Nat.lt_irrefl, ↓reduceIte] at hrvLvl
  let s3 : NisanState :=
    ⟨hsFinal, .fresh (pOf M (radixExponent State c) d w) (pOf M (radixExponent State c) d w).dLvl
      (2 ^ (pOf M (radixExponent State c) d w).dLvl) 0 3 (pOf M (radixExponent State c) d w).u0⟩
  have hvs3 : ValidState M D d w s3 := hrvLvl.valid_end
  let accFinal := ((List.range P.twoPowB).filter fun x =>
    bad (k := k) (State := State) P.B P.m
      (walkOfSeeds (compactCoinStep M D w) P.b hsFinal x ⟨P.u0, hu0_lt⟩).val).length
  let sHalt : NisanState :=
    ⟨hsFinal, { s3.sc with phase := 4, x := P.twoPowB, accCnt := accFinal }⟩
  have hvsHalt : ValidState M D d w sHalt :=
    hvs3.withPhase (pOf_N_pos M D d w) (Nat.zero_le _) (Nat.zero_le _) le_rfl le_rfl
      (by simpa only [List.length_range] using List.length_filter_le _ (List.range P.twoPowB))
      (Nat.zero_le _) hu0_lt
  have htot := hrvLvl.trans <| runFrom_countPhase_snoc M D d w s3 sHalt hvs3 (by decide : 3 < 4)
    rfl rfl rfl rfl hu0_lt (L := P.twoPowDLvl) (cnt := accFinal)
    (by
      dsimp only [walkLenOf, s3, NisanScalars.fresh]
      simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
      exact (pOf_twoPowDLvl M D d w).symm)
    (by
      simp only [countLoopPrefix, phaseHit, startVertexOf, s3, NisanScalars.fresh, D,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide,
        ↓reduceIte]
      rfl)
    (by simp [nisanQM, scalarNext, countLoopDoneState, s3, sHalt, startVertexOf,
      NisanScalars.fresh, P, D])
    hvsHalt
  refine ⟨hsFinal, stLvl + (P.twoPowB * (P.twoPowDLvl + 1) + 1),
    ⟨hlenF, hgoodF, by omega, Nat.add_le_add_right hstLvl_le _, ?_, htot.notHalted, htot.valid, ?_,
      by rw [htot.eq]⟩⟩
  · rw [htot.eq]
    exact decide_eq_true le_rfl
  · rw [htot.eq]
    rfl

end Trajectory

end Cslib.Complexity.NisanSC
