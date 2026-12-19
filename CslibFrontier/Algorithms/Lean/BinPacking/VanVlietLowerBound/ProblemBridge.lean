/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.BinPacking.VanVlietLowerBound.LPBound
public import CslibFrontier.DataStructure.Online.Basic

/-!
# Canonical `Online.Problem` Bridge for Bin Packing

Packages integer-capacity online bin packing as `binPackingProblem C`, establishes exact
correspondence between offline bin packings and valid schedules, constructs a computable
bidirectional fidelity bridge between `OnlinePacker C` and `DetStrategy (binPackingProblem C)`,
witnesses `2`-competitiveness of First Fit, and transfers all Sylvester / Brown–Liang / van Vliet
ratio violations onto `DetStrategy (binPackingProblem C)`.

## Main definitions

- `Cslib.Algorithms.Lean.BinPacking.binPackingProblem`: canonical `Online.Problem` charging `1`
  per newly opened bin.
- `Cslib.Algorithms.Lean.BinPacking.OnlinePacker.toDetStrategy`,
  `Cslib.Algorithms.Lean.BinPacking.findInsertedBin`,
  `Cslib.Algorithms.Lean.BinPacking.DetStrategy.toOnlinePacker`: computable bidirectional
  conversion between `OnlinePacker C` and `DetStrategy (binPackingProblem C)`.

## Main results

- `Cslib.Algorithms.Lean.BinPacking.scheduleCost_binPackingProblem`,
  `Cslib.Algorithms.Lean.BinPacking.isPacking_finalState_of_validSchedule`,
  `Cslib.Algorithms.Lean.BinPacking.exists_validSchedule_of_isPacking`: schedule-cost telescoping
  and exact offline packing correspondence.
- `Cslib.Algorithms.Lean.BinPacking.OnlinePacker.toDetStrategy_cost`,
  `Cslib.Algorithms.Lean.BinPacking.DetStrategy.toOnlinePacker_run_length`,
  `Cslib.Algorithms.Lean.BinPacking.firstFitPacker_toDetStrategy_isCompetitive_two`: bidirectional
  cost fidelity and First Fit `2`-competitiveness.
- `Cslib.Algorithms.Lean.BinPacking.DetStrategy.exists_ratio_violation_of_lt_sylvester`,
  `Cslib.Algorithms.Lean.BinPacking.DetStrategy.exists_ratio_violation_gt_15401`,
  `Cslib.Algorithms.Lean.BinPacking.DetStrategy.exists_ratio_violation_gt_15401474`: deterministic
  lower-bound corollaries.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinPacking

public section

open Cslib.DataStructure.Online

/-- Canonical online bin-packing instance of `Cslib.DataStructure.Online.Problem` with bin
capacity `C`, charging `1` whenever a step opens a new bin and `0` otherwise. -/
@[expose, reducible] def binPackingProblem (C : ℕ) : Problem where
  State := List (List ℕ)
  Req := { a : ℕ // a ≤ C }
  ValidInit bins := bins = []
  ValidStep bins r bins' := ∃ o : Option ℕ, bins' = onlineInsert C r.val o bins
  stepCost bins _ bins' := bins'.length - bins.length

/-- Inserting an item never decreases the number of open bins. -/
theorem length_le_onlineInsert (C a : ℕ) (o : Option ℕ) (bins : List (List ℕ)) :
    bins.length ≤ (onlineInsert C a o bins).length := by
  fun_induction onlineInsert C a o bins with
  | case1 | case3 => simp
  | case2 b bs ih | case4 b bs _ ih | case5 i b bs ih =>
    simpa only [List.length_cons] using Nat.succ_le_succ ih

/-- Telescoping schedule cost: for any valid schedule of `binPackingProblem C`, total schedule
cost plus initial bin count equals the final bin count. -/
theorem scheduleCost_binPackingProblem {C : ℕ} (bins : List (List ℕ))
    (reqs : List (binPackingProblem C).Req) (states : List (List (List ℕ)))
    (h : (binPackingProblem C).ValidSchedule bins reqs states) :
    (binPackingProblem C).scheduleCost bins reqs states + bins.length =
      ((binPackingProblem C).finalState bins states).length := by
  induction h using Problem.ValidSchedule.induction (P := binPackingProblem C) with
  | nil s => simp [Problem.scheduleCost, Problem.finalState]
  | cons s r rs s' ss hstep _ ih =>
    rcases hstep with ⟨o, rfl⟩
    have := length_le_onlineInsert C r.val o s
    rw [Problem.scheduleCost_cons, Problem.finalState_cons]
    simp only [binPackingProblem] at ih ⊢
    omega

/-- Every valid schedule of `binPackingProblem C` starting from `[]` produces a valid packing
whose bin count equals the schedule cost. -/
theorem isPacking_finalState_of_validSchedule {C : ℕ}
    {reqs : List (binPackingProblem C).Req} {states : List (List (List ℕ))}
    (h : (binPackingProblem C).ValidSchedule [] reqs states) :
    IsPacking C (reqs.map Subtype.val) ((binPackingProblem C).finalState [] states) := by
  suffices hgen : ∀ (bins : List (List ℕ)) (reqs : List (binPackingProblem C).Req)
      (states : List (List (List ℕ))),
      (binPackingProblem C).ValidSchedule bins reqs states →
      (∀ b ∈ bins, b.sum ≤ C) →
      ((binPackingProblem C).finalState bins states).flatten.Perm
        (reqs.map Subtype.val ++ bins.flatten) ∧
      ∀ b ∈ (binPackingProblem C).finalState bins states, b.sum ≤ C by
    rcases hgen [] reqs states h (by simp) with ⟨hperm, hsum⟩
    exact ⟨by simpa using hperm, hsum⟩
  intro bins reqs states hv
  induction hv using Problem.ValidSchedule.induction (P := binPackingProblem C) with
  | nil s =>
    exact fun hbins => ⟨by simp [Problem.finalState], by simpa [Problem.finalState] using hbins⟩
  | cons s r rs s' ss hstep _ ih =>
    intro hbins
    rcases hstep with ⟨o, rfl⟩
    rcases ih (sum_le_of_mem_onlineInsert r.property hbins) with ⟨hperm, hsum⟩
    rw [Problem.finalState_cons]
    exact ⟨by
      rw [List.map_cons, List.cons_append]
      exact hperm.trans ((List.Perm.append_left _ (flatten_onlineInsert_perm C r.val o s)).trans
        List.perm_middle), hsum⟩

private theorem onlineInsert_none_eq (C a : ℕ) (bins : List (List ℕ)) :
    onlineInsert C a none bins = bins ++ [[a]] := by
  induction bins with
  | nil => rfl
  | cons b bs ih => simp [onlineInsert, ih]

private theorem onlineInsert_some_eq {C a : ℕ} :
    ∀ {i : ℕ} {bins : List (List ℕ)} (hi : i < bins.length), bins[i].sum + a ≤ C →
      onlineInsert C a (some i) bins = bins.set i (bins[i] ++ [a])
  | _, [], hi, _ => by simp at hi
  | 0, _ :: _, _, hfit => by
    simp only [List.getElem_cons_zero] at hfit ⊢
    simp [onlineInsert, hfit]
  | j + 1, b :: bs, hi, hfit => by
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
    simp only [List.getElem_cons_succ] at hfit ⊢
    simp [onlineInsert, onlineInsert_some_eq hi hfit]

private theorem flatten_set_erase_perm :
    ∀ {l : List (List ℕ)} {i a : ℕ} (hi : i < l.length), a ∈ l[i] →
      (l.set i (l[i].erase a)).flatten.Perm (l.flatten.erase a)
  | [], _, _, hi, _ => by simp at hi
  | b :: bs, 0, a, _, ha => by
    simp only [List.getElem_cons_zero] at ha ⊢
    rw [List.set_cons_zero, List.flatten_cons, List.flatten_cons, List.erase_append_left _ ha]
  | b :: bs, j + 1, a, hi, ha => by
    simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
    simp only [List.getElem_cons_succ] at ha ⊢
    simp only [List.set_cons_succ, List.flatten_cons]
    have hmem_bs : a ∈ bs.flatten := List.mem_flatten.mpr ⟨bs[j], List.getElem_mem hi, ha⟩
    have h2 := List.perm_middle.symm.trans
      (List.Perm.append_left b (List.perm_cons_erase hmem_bs).symm)
    exact (List.Perm.append_left b (flatten_set_erase_perm hi ha)).trans
      ((List.perm_cons a).mp (h2.trans (List.perm_cons_erase (List.mem_append_right b hmem_bs))))

private theorem sum_erase_add {b : List ℕ} {a : ℕ} (ha : a ∈ b) :
    (b.erase a).sum + a = b.sum := by
  have hsum := (List.perm_cons_erase ha).sum_eq
  simp only [List.sum_cons] at hsum
  omega

private structure ScheduleInv (C : ℕ) (s rem unopened : List (List ℕ)) (items : List ℕ) : Prop where
  len_eq : rem.length = s.length
  fit : ∀ i (hi : i < s.length), s[i].sum + (rem[i]'(by omega)).sum ≤ C
  unopened_le : ∀ b ∈ unopened, b.sum ≤ C
  perm : (rem.flatten ++ unopened.flatten).Perm items

private theorem scheduleInv_step_open {C a : ℕ} {s rem unopened : List (List ℕ)} {rs : List ℕ}
    (inv : ScheduleInv C s rem unopened (a :: rs)) (hrem : a ∈ rem.flatten) :
    ∃ i rem',
      ScheduleInv C (onlineInsert C a (some i) s) rem' unopened rs ∧
      (onlineInsert C a (some i) s).length = s.length := by
  rcases List.mem_flatten.mp hrem with ⟨b, hb_mem, ha_b⟩
  rcases List.mem_iff_getElem.mp hb_mem with ⟨i, hi_rem, rfl⟩
  have hi_s : i < s.length := inv.len_eq ▸ hi_rem
  have hfit : s[i].sum + a ≤ C := by
    have := List.le_sum_of_mem ha_b
    have := inv.fit i hi_s
    omega
  have hs'_eq := onlineInsert_some_eq hi_s hfit
  let rem' := rem.set i (rem[i].erase a)
  refine ⟨i, rem', ⟨by simp [rem', hs'_eq, inv.len_eq], ?_, inv.unopened_le, ?_⟩, by simp [hs'_eq]⟩
  · intro j hj
    have hj_s : j < s.length := by simpa [hs'_eq] using hj
    by_cases hji : j = i
    · subst hji
      simp only [hs'_eq, rem', List.getElem_set_self, List.sum_append, List.sum_singleton]
      have := sum_erase_add ha_b
      have := inv.fit j hi_s
      omega
    · simp only [hs'_eq, rem', List.getElem_set_ne (Ne.symm hji)]
      exact inv.fit j hj_s
  · have h1 := List.Perm.append_right unopened.flatten (flatten_set_erase_perm hi_rem ha_b)
    rw [← List.erase_append_left unopened.flatten hrem] at h1
    exact h1.trans (by simpa [List.erase_cons_head] using inv.perm.erase a)

private theorem scheduleInv_step_new {C a : ℕ} {s rem unopened : List (List ℕ)} {rs : List ℕ}
    (inv : ScheduleInv C s rem unopened (a :: rs)) (hun : a ∈ unopened.flatten) :
    ∃ rem' unopened',
      ScheduleInv C (onlineInsert C a none s) rem' unopened' rs ∧
      (onlineInsert C a none s).length = s.length + 1 ∧
      unopened'.length + 1 = unopened.length := by
  rcases List.mem_flatten.mp hun with ⟨b, hb_mem, ha_b⟩
  have hs'_eq := onlineInsert_none_eq C a s
  let rem' := rem ++ [b.erase a]
  let unopened' := unopened.erase b
  refine ⟨rem', unopened', ⟨by simp [rem', hs'_eq, inv.len_eq], ?_,
      fun b' hb' => inv.unopened_le b' (List.mem_of_mem_erase hb'), ?_⟩,
    by simp [hs'_eq], ?_⟩
  · intro j hj
    have hj_lt : j < s.length + 1 := by simpa [hs'_eq] using hj
    by_cases hjs : j < s.length
    · simp only [hs'_eq, rem', List.getElem_append_left hjs,
        List.getElem_append_left (inv.len_eq.symm ▸ hjs)]
      exact inv.fit j hjs
    · obtain rfl : j = s.length := by omega
      have hsj : (onlineInsert C a none s)[s.length]'(by simp [hs'_eq]) = [a] := by simp [hs'_eq]
      have hremj : rem'[s.length]'(by simp [rem', inv.len_eq]) = b.erase a := by
        simp [rem', inv.len_eq]
      rw [hsj, hremj, List.sum_singleton]
      have := sum_erase_add ha_b
      have := inv.unopened_le b hb_mem
      omega
  · have hflat_un : unopened.flatten.Perm (b ++ unopened'.flatten) := by
      simpa [List.flatten_cons] using (List.perm_cons_erase hb_mem).flatten
    have ha : (rem'.flatten ++ unopened'.flatten).Perm
        (rem.flatten ++ (b.erase a ++ unopened'.flatten)) := by
      simp [rem', List.flatten_append, List.append_assoc]
    have hb2 := List.Perm.append_left rem.flatten
      (by
        simpa [List.cons_append] using (List.perm_cons_erase ha_b).symm.append_right
          unopened'.flatten)
    exact (List.perm_cons a).mp ((((List.perm_cons a).mpr ha).trans
      (List.perm_middle.symm.trans (hb2.trans (List.Perm.append_left _ hflat_un.symm)))).trans
      inv.perm)
  · have hlen := (List.perm_cons_erase hb_mem).length_eq
    simp only [List.length_cons] at hlen
    dsimp only [unopened']
    omega

private theorem exists_validSchedule_aux {C : ℕ} :
    ∀ (reqs : List (binPackingProblem C).Req) (s rem unopened : List (List ℕ)),
      ScheduleInv C s rem unopened (reqs.map Subtype.val) →
      ∃ offStates,
        (binPackingProblem C).ValidSchedule s reqs offStates ∧
        (binPackingProblem C).scheduleCost s reqs offStates ≤ unopened.length
  | [], s, _, _, _ => ⟨[], Problem.validSchedule_nil _ _, Nat.zero_le _⟩
  | r :: rs, s, rem, unopened, inv => by
    have hr_mem : r.val ∈ rem.flatten ++ unopened.flatten := inv.perm.mem_iff.mpr (by simp)
    rcases List.mem_append.mp hr_mem with hrem | hun
    · rcases scheduleInv_step_open inv hrem with ⟨i, rem', inv', hlen⟩
      rcases exists_validSchedule_aux rs _ rem' unopened inv' with ⟨offStates, hvalid, hcost⟩
      refine ⟨onlineInsert C r.val (some i) s :: offStates, ⟨⟨some i, rfl⟩, hvalid⟩, ?_⟩
      rw [Problem.scheduleCost_cons]
      have : (binPackingProblem C).stepCost s r (onlineInsert C r.val (some i) s) = 0 := by
        simp [hlen]
      omega
    · rcases scheduleInv_step_new inv hun with ⟨rem', unopened', inv', hlen, hlen_un⟩
      rcases exists_validSchedule_aux rs _ rem' unopened' inv' with ⟨offStates, hvalid, hcost⟩
      refine ⟨onlineInsert C r.val none s :: offStates, ⟨⟨none, rfl⟩, hvalid⟩, ?_⟩
      rw [Problem.scheduleCost_cons]
      have : (binPackingProblem C).stepCost s r (onlineInsert C r.val none s) = 1 := by
        simp [hlen]
      omega

/-- Every offline bin packing `Q` of `reqs.map Subtype.val` realizes a valid schedule of
`binPackingProblem C` starting from `[]` with schedule cost at most `Q.length`. -/
theorem exists_validSchedule_of_isPacking {C : ℕ}
    {reqs : List (binPackingProblem C).Req} {Q : List (List ℕ)}
    (hQ : IsPacking C (reqs.map Subtype.val) Q) :
    ∃ offStates,
      (binPackingProblem C).ValidSchedule [] reqs offStates ∧
      (binPackingProblem C).scheduleCost [] reqs offStates ≤ Q.length :=
  exists_validSchedule_aux reqs [] [] Q
    ⟨rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim, hQ.sum_le, by simpa using hQ.perm⟩

/-- Convert an `OnlinePacker C` into a canonical `DetStrategy (binPackingProblem C)`. -/
@[expose] def OnlinePacker.toDetStrategy {C : ℕ} (A : OnlinePacker C) :
    DetStrategy (binPackingProblem C) where
  Mem := List ℕ × List (List ℕ)
  ValidMem _ := True
  project m := m.2
  init bins := ([], bins)
  step m r := (m.1 ++ [r.val], onlineInsert C r.val (A.place m.1 m.2 r.val) m.2)
  valid_init _ := ⟨trivial, rfl⟩
  valid_step {m} r _ := ⟨trivial, ⟨A.place m.1 m.2 r.val, rfl⟩⟩

private theorem toDetStrategy_runMem {C : ℕ} (A : OnlinePacker C)
    (hist : List ℕ) (bins : List (List ℕ)) (reqs : List (binPackingProblem C).Req) :
    (A.toDetStrategy.runMem (hist, bins) reqs).2 =
      A.runFrom hist bins (reqs.map Subtype.val) := by
  induction reqs generalizing hist bins with
  | nil => rfl
  | cons r rs ih =>
    simpa [DetStrategy.runMem, OnlinePacker.toDetStrategy, OnlinePacker.runFrom] using
      ih (hist ++ [r.val]) (onlineInsert C r.val (A.place hist bins r.val) bins)

/-- Exact final-state fidelity of `OnlinePacker.toDetStrategy`. -/
theorem OnlinePacker.toDetStrategy_finalState {C : ℕ} (A : OnlinePacker C)
    (reqs : List (binPackingProblem C).Req) :
    (binPackingProblem C).finalState [] (A.toDetStrategy.states [] reqs) =
      A.run (reqs.map Subtype.val) := by
  have h := A.toDetStrategy.finalState_statesFrom (A.toDetStrategy.init []) reqs
  simpa [DetStrategy.states, OnlinePacker.toDetStrategy, OnlinePacker.run] using
    h.trans (toDetStrategy_runMem A [] [] reqs)

/-- Exact cost fidelity of `OnlinePacker.toDetStrategy`: strategy cost equals the number of bins
opened by `A.run`. -/
theorem OnlinePacker.toDetStrategy_cost {C : ℕ} (A : OnlinePacker C)
    (reqs : List (binPackingProblem C).Req) :
    A.toDetStrategy.cost [] reqs = (A.run (reqs.map Subtype.val)).length := by
  have hcost := scheduleCost_binPackingProblem [] reqs (A.toDetStrategy.states [] reqs)
    (A.toDetStrategy.validSchedule_states rfl reqs)
  rw [A.toDetStrategy_finalState reqs] at hcost
  simpa [DetStrategy.cost, DetStrategy.states] using hcost

/-- Computably locate the bin index modified by a single `onlineInsert` step (returning `none`
when a new bin is opened). -/
@[expose] def findInsertedBin : List (List ℕ) → List (List ℕ) → Option ℕ
  | [], _ => none
  | _, [] => none
  | b :: bs, b' :: bs' =>
      if b = b' then (findInsertedBin bs bs').map (· + 1) else some 0

/-- `findInsertedBin` recovers an exact `onlineInsert` choice for every valid bin-packing step. -/
theorem onlineInsert_findInsertedBin (C a : ℕ) (o : Option ℕ) (bins : List (List ℕ)) :
    onlineInsert C a (findInsertedBin bins (onlineInsert C a o bins)) bins =
      onlineInsert C a o bins := by
  fun_induction onlineInsert C a o bins with
  | case1 => rfl
  | case3 b bs hfit =>
    have hne : b ≠ b ++ [a] := fun h => by
      have := congrArg List.length h
      simp at this
    simp [findInsertedBin, hne, onlineInsert, hfit]
  | case2 b bs ih | case4 b bs _ ih | case5 i b bs ih =>
    simp only [findInsertedBin, ↓reduceIte, onlineInsert_map_succ, ih]

/-- Computably convert a canonical `DetStrategy (binPackingProblem C)` into an `OnlinePacker C`
with zero choice axioms. -/
@[expose] def DetStrategy.toOnlinePacker {C : ℕ}
    (S : DetStrategy (binPackingProblem C)) : OnlinePacker C where
  place hist bins a :=
    if h : a ≤ C then
      let m := hist.foldl (fun acc x => if hx : x ≤ C then S.step acc ⟨x, hx⟩ else acc) (S.init [])
      findInsertedBin bins (S.project (S.step m ⟨a, h⟩))
    else
      none

private theorem foldl_replay_eq_runMem {C : ℕ} (S : DetStrategy (binPackingProblem C))
    (m : S.Mem) (reqs : List (binPackingProblem C).Req) :
    (reqs.map Subtype.val).foldl
      (fun acc x => if hx : x ≤ C then S.step acc ⟨x, hx⟩ else acc) m =
      S.runMem m reqs := by
  induction reqs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.foldl_cons, DetStrategy.runMem, r.property, ↓reduceDIte]
    exact ih (S.step m r)

private theorem toOnlinePacker_runFrom {C : ℕ} (S : DetStrategy (binPackingProblem C))
    (pref reqs : List (binPackingProblem C).Req)
    (hm : S.ValidMem (S.runMem (S.init []) pref)) :
    (DetStrategy.toOnlinePacker S).runFrom (pref.map Subtype.val)
      (S.project (S.runMem (S.init []) pref)) (reqs.map Subtype.val) =
      (binPackingProblem C).finalState (S.project (S.runMem (S.init []) pref))
        (S.statesFrom (S.runMem (S.init []) pref) reqs) := by
  induction reqs generalizing pref with
  | nil => simp [OnlinePacker.runFrom, DetStrategy.statesFrom, Problem.finalState]
  | cons r rs ih =>
    rcases S.valid_step r hm with ⟨hm', o, ho⟩
    have hplace :
        onlineInsert C r.val
          ((DetStrategy.toOnlinePacker S).place (pref.map Subtype.val)
            (S.project (S.runMem (S.init []) pref)) r.val)
          (S.project (S.runMem (S.init []) pref)) =
        S.project (S.step (S.runMem (S.init []) pref) r) := by
      simp only [DetStrategy.toOnlinePacker, r.property, ↓reduceDIte, foldl_replay_eq_runMem, ho]
      exact onlineInsert_findInsertedBin C r.val o (S.project (S.runMem (S.init []) pref))
    have hrun : S.runMem (S.init []) (pref ++ [r]) = S.step (S.runMem (S.init []) pref) r := by
      rw [S.runMem_append]
      rfl
    simp only [List.map_cons, OnlinePacker.runFrom, DetStrategy.statesFrom, hplace]
    rw [← List.map_singleton, ← List.map_append, ← hrun]
    exact ih (pref ++ [r]) (hrun.symm ▸ hm')

/-- Exact final-state fidelity of `DetStrategy.toOnlinePacker`. -/
theorem DetStrategy.toOnlinePacker_run {C : ℕ} (S : DetStrategy (binPackingProblem C))
    (reqs : List (binPackingProblem C).Req) :
    (DetStrategy.toOnlinePacker S).run (reqs.map Subtype.val) =
      (binPackingProblem C).finalState [] (S.states [] reqs) := by
  rcases S.valid_init (rfl : (binPackingProblem C).ValidInit []) with ⟨hmem, hproj⟩
  have h := toOnlinePacker_runFrom S [] reqs (by simpa [DetStrategy.runMem] using hmem)
  simpa [OnlinePacker.run, DetStrategy.runMem, DetStrategy.states, hproj] using h

/-- Exact cost fidelity of `DetStrategy.toOnlinePacker`: the packer's bin count equals the
strategy's cost. -/
theorem DetStrategy.toOnlinePacker_run_length {C : ℕ} (S : DetStrategy (binPackingProblem C))
    (reqs : List (binPackingProblem C).Req) :
    ((DetStrategy.toOnlinePacker S).run (reqs.map Subtype.val)).length = S.cost [] reqs := by
  have hcost := scheduleCost_binPackingProblem [] reqs (S.states [] reqs)
    (S.validSchedule_states rfl reqs)
  rw [← DetStrategy.toOnlinePacker_run S reqs] at hcost
  simpa [DetStrategy.cost, DetStrategy.states] using hcost.symm

/-- Positive non-vacuity witness: `firstFitPacker C` yields a `2`-competitive deterministic
strategy (with additive constant `0`) for `binPackingProblem C`. -/
theorem firstFitPacker_toDetStrategy_isCompetitive_two (C : ℕ) :
    (firstFitPacker C).toDetStrategy.IsCompetitive 2 0 := by
  intro s₀ hs₀ reqs offStates hvalid
  cases hs₀
  rw [(firstFitPacker C).toDetStrategy_cost reqs, run_firstFitPacker]
  have hpack := isPacking_finalState_of_validSchedule hvalid
  have hcost := scheduleCost_binPackingProblem [] reqs offStates hvalid
  simp only [List.length_nil, add_zero] at hcost
  rw [hcost]
  cases reqs with
  | nil => simp [firstFit]
  | cons _ _ =>
    have := length_firstFit_lt hpack (by simp)
    omega

private theorem detStrategy_ratio_violation_of_packer {C a b c : ℕ}
    (S : DetStrategy (binPackingProblem C))
    (h : ∃ l Q,
      IsPacking C l Q ∧
      (∀ x ∈ l, x ≤ C) ∧
      (∀ Q' : List (List ℕ), IsPacking C l Q' → Q.length ≤ Q'.length) ∧
      a * Q.length + c < b * ((DetStrategy.toOnlinePacker S).run l).length) :
    ∃ reqs offStates,
      (binPackingProblem C).ValidSchedule [] reqs offStates ∧
      a * (binPackingProblem C).scheduleCost [] reqs offStates + c < b * S.cost [] reqs := by
  rcases h with ⟨l, Q, hQ, hle, _, hstrict⟩
  let reqs : List (binPackingProblem C).Req := l.attach.map fun ⟨x, hx⟩ => ⟨x, hle x hx⟩
  have hmap : reqs.map Subtype.val = l := by simp [reqs]
  rcases exists_validSchedule_of_isPacking (hmap.symm ▸ hQ) with ⟨offStates, hvalid, hcost_le⟩
  rw [← hmap, DetStrategy.toOnlinePacker_run_length S reqs] at hstrict
  have := Nat.mul_le_mul_left a hcost_le
  exact ⟨reqs, offStates, hvalid, by omega⟩

/-- General `k`-phase Sylvester ratio violation transferred onto `DetStrategy` at minimal
capacity `sylvesterCap k`. -/
theorem DetStrategy.exists_ratio_violation_of_lt_sylvester {k : ℕ} (hk : 1 ≤ k)
    (S : DetStrategy (binPackingProblem (sylvesterCap k))) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) (c : ℕ) :
    ∃ reqs offStates,
      (binPackingProblem (sylvesterCap k)).ValidSchedule [] reqs offStates ∧
      a * (binPackingProblem (sylvesterCap k)).scheduleCost [] reqs offStates + c <
        b * S.cost [] reqs :=
  detStrategy_ratio_violation_of_packer S
    ((DetStrategy.toOnlinePacker S).exists_ratio_violation_of_lt_sylvester hk hab c)

/-- General `k`-phase Sylvester ratio violation transferred onto `DetStrategy` for every integer
capacity `C ≥ k * sylvesterPred k`. -/
theorem DetStrategy.exists_ratio_violation_sylvester_of_ge_cap {k C : ℕ} (hk : 1 ≤ k)
    (hC : k * sylvesterPred k ≤ C) (S : DetStrategy (binPackingProblem C)) {a b : ℕ}
    (hab : sylvesterDen k * a < sylvesterNum k * b) (c : ℕ) :
    ∃ reqs offStates,
      (binPackingProblem C).ValidSchedule [] reqs offStates ∧
      a * (binPackingProblem C).scheduleCost [] reqs offStates + c < b * S.cost [] reqs :=
  detStrategy_ratio_violation_of_packer S
    ((DetStrategy.toOnlinePacker S).exists_ratio_violation_sylvester_of_ge_cap hk hC hab c)

/-- Brown–Liang (`> 1.536`) ratio violation for any `DetStrategy (binPackingProblem 1805)`. -/
theorem DetStrategy.exists_ratio_violation_gt_1536
    (S : DetStrategy (binPackingProblem 1805)) {a b : ℕ}
    (hab : 1000 * a ≤ 1536 * b) (hb : 0 < b) (c : ℕ) :
    ∃ reqs offStates,
      (binPackingProblem 1805).ValidSchedule [] reqs offStates ∧
      a * (binPackingProblem 1805).scheduleCost [] reqs offStates + c < b * S.cost [] reqs :=
  detStrategy_ratio_violation_of_packer S
    ((DetStrategy.toOnlinePacker S).exists_ratio_violation_gt_1536 hab hb c)

/-- van Vliet (`> 1.5401`) ratio violation for any `DetStrategy (binPackingProblem 3263441)`. -/
theorem DetStrategy.exists_ratio_violation_gt_15401
    (S : DetStrategy (binPackingProblem 3263441)) {a b : ℕ}
    (hab : 10000 * a ≤ 15401 * b) (hb : 0 < b) (c : ℕ) :
    ∃ reqs offStates,
      (binPackingProblem 3263441).ValidSchedule [] reqs offStates ∧
      a * (binPackingProblem 3263441).scheduleCost [] reqs offStates + c < b * S.cost [] reqs :=
  detStrategy_ratio_violation_of_packer S
    ((DetStrategy.toOnlinePacker S).exists_ratio_violation_gt_15401 hab hb c)

/-- Six-phase van Vliet (`> 1.5401474`) ratio violation for any
`DetStrategy (binPackingProblem 10650056950805)`. -/
theorem DetStrategy.exists_ratio_violation_gt_15401474
    (S : DetStrategy (binPackingProblem 10650056950805)) {a b : ℕ}
    (hab : 10000000 * a ≤ 15401474 * b) (hb : 0 < b) (c : ℕ) :
    ∃ reqs offStates,
      (binPackingProblem 10650056950805).ValidSchedule [] reqs offStates ∧
      a * (binPackingProblem 10650056950805).scheduleCost [] reqs offStates + c <
        b * S.cost [] reqs :=
  detStrategy_ratio_violation_of_packer S
    ((DetStrategy.toOnlinePacker S).exists_ratio_violation_gt_15401474 hab hb c)

/-- Arbitrary-capacity van Vliet (`> 1.5401`) ratio violation for any
`DetStrategy (binPackingProblem C)` with `C ≥ 16317210`. -/
theorem DetStrategy.exists_ratio_violation_gt_15401_of_ge {C : ℕ} (hC : 16317210 ≤ C)
    (S : DetStrategy (binPackingProblem C)) {a b : ℕ}
    (hab : 10000 * a ≤ 15401 * b) (hb : 0 < b) (c : ℕ) :
    ∃ reqs offStates,
      (binPackingProblem C).ValidSchedule [] reqs offStates ∧
      a * (binPackingProblem C).scheduleCost [] reqs offStates + c < b * S.cost [] reqs :=
  detStrategy_ratio_violation_of_packer S
    ((DetStrategy.toOnlinePacker S).exists_ratio_violation_gt_15401_of_ge hC hab hb c)

end

end Cslib.Algorithms.Lean.BinPacking
