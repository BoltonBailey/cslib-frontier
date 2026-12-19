/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.MachineSimulation
public import Mathlib.Basic.Sign.Defs

import Mathlib.Tactic.FinCases

/-!
# Hierarchical 2-adic tapes and pure functional TM simulator

Implements the uniform bidirectional hierarchical 2-adic tape `HierTape α K` and the oblivious
functional multi-tape Turing machine simulator `SimCfg`/`simRun` behind the Pippenger–Fischer
`O((n + t) log(n + t))` circuit simulation [PippengerFischer1979], [Wegener1987, Theorem 9.2.3],
together with exact step-by-step correspondence `simRun_out_eq` against `MachineSimulation.cfgAt`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean.PippengerFischer.Internal

open Turing Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean

/-! ### Hierarchical 2-adic blocks and exact list semantics -/

/-- A `2 ^ j`-cell tape chunk at level `j`. -/
abbrev Chunk (α : Type*) (j : ℕ) : Type _ := Fin (2 ^ j) → α

/-- Split a level-`(j + 1)` chunk into its first (head-side) level-`j` half. -/
def splitChunk₀ {α : Type*} {j : ℕ} (c : Chunk α (j + 1)) : Chunk α j :=
  fun i => c ⟨i.val, lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ j))⟩

/-- Split a level-`(j + 1)` chunk into its second (far-side) level-`j` half. -/
def splitChunk₁ {α : Type*} {j : ℕ} (c : Chunk α (j + 1)) : Chunk α j :=
  fun i => c ⟨2 ^ j + i.val, by
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.add_lt_add_left i.isLt (2 ^ j)⟩

/-- Merge two level-`j` chunks into one level-`(j + 1)` chunk. -/
def mergeChunk {α : Type*} {j : ℕ} (c₀ c₁ : Chunk α j) : Chunk α (j + 1) :=
  fun i => if h : i.val < 2 ^ j then c₀ ⟨i.val, h⟩
    else c₁ ⟨i.val - 2 ^ j, by
      have hi := i.isLt
      have h2 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ, Nat.mul_two]
      omega⟩

private theorem ofFn_splitChunk {α : Type*} {j : ℕ} (c : Chunk α (j + 1)) :
    List.ofFn (splitChunk₀ c) ++ List.ofFn (splitChunk₁ c) = List.ofFn c := by
  conv_rhs =>
    rw [List.ofFn_congr (show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by rw [Nat.pow_succ, Nat.mul_two]),
      List.ofFn_add]
  rfl

private theorem ofFn_mergeChunk {α : Type*} {j : ℕ} (c₀ c₁ : Chunk α j) :
    List.ofFn (mergeChunk c₀ c₁) = List.ofFn c₀ ++ List.ofFn c₁ := by
  rw [List.ofFn_congr (show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by rw [Nat.pow_succ, Nat.mul_two]),
    List.ofFn_add]
  congr 1 <;> exact congrArg List.ofFn (funext fun i => by simp [mergeChunk])

/-- A level-`j` block holding `cnt ∈ {0..5}` active chunks of width `2 ^ j` in slots `0..cnt-1`. -/
structure Block (α : Type*) (j : ℕ) where
  /-- Number of currently active chunks in `0..5`. -/
  cnt : Fin 6
  /-- Fixed five-slot array storing active chunks in `0..cnt-1`. -/
  slots : Fin 5 → Chunk α j

private def Block.toList {α : Type*} {j : ℕ} (b : Block α j) : List α :=
  ((List.finRange 5).take b.cnt.val).flatMap fun r => List.ofFn (b.slots r)

private theorem Block.toList_eq_two {α : Type*} {j : ℕ} {b : Block α j} (h : b.cnt.val = 2) :
    b.toList = List.ofFn (b.slots 0) ++ List.ofFn (b.slots 1) := by
  simp [Block.toList, h, List.finRange_succ]

/-- Push a chunk onto the front of a block (safe whenever `b.cnt < 5`). -/
def Block.push {α : Type*} {j : ℕ} (c : Chunk α j) (b : Block α j) : Block α j where
  cnt := if h : b.cnt.val < 5 then ⟨b.cnt.val + 1, by omega⟩ else b.cnt
  slots
    | ⟨0, _⟩ => c
    | ⟨1, _⟩ => b.slots 0
    | ⟨2, _⟩ => b.slots 1
    | ⟨3, _⟩ => b.slots 2
    | ⟨4, _⟩ => b.slots 3

/-- Pop the front chunk of a block (safe whenever `1 ≤ b.cnt`). -/
def Block.pop {α : Type*} {j : ℕ} (b : Block α j) : Block α j where
  cnt := if b.cnt.val > 0 then ⟨b.cnt.val - 1, by omega⟩ else b.cnt
  slots
    | ⟨0, _⟩ => b.slots 1
    | ⟨1, _⟩ => b.slots 2
    | ⟨2, _⟩ => b.slots 3
    | ⟨3, _⟩ => b.slots 4
    | ⟨4, _⟩ => b.slots 4

private theorem Block.toList_push {α : Type*} {j : ℕ} (c : Chunk α j) {b : Block α j}
    (hb : b.cnt.val ≤ 4) : (b.push c).toList = List.ofFn c ++ b.toList := by
  rcases b with ⟨cnt, s⟩
  fin_cases cnt <;> first | (dsimp only at hb; omega) |
    simp [Block.toList, Block.push, List.finRange_succ]

private theorem Block.toList_pop {α : Type*} {j : ℕ} {b : Block α j} (hb : 1 ≤ b.cnt.val) :
    b.toList = List.ofFn (b.slots 0) ++ b.pop.toList := by
  rcases b with ⟨cnt, s⟩
  fin_cases cnt <;> first | (dsimp only at hb; omega) |
    simp [Block.toList, Block.pop, List.finRange_succ]

/-- New child occupancy after rebalancing (`2` for even counts, `3` for odd counts). -/
def rebalanceFstCnt (cb : Fin 6) : Fin 6 :=
  match cb with
  | ⟨0, _⟩ | ⟨2, _⟩ | ⟨4, _⟩ => ⟨2, by omega⟩
  | ⟨1, _⟩ | ⟨3, _⟩ | ⟨5, _⟩ => ⟨3, by omega⟩

/-- New child slots after rebalancing level `j` against parent head chunk `sp0`. -/
def rebalanceFstSlots {α : Type*} {j : ℕ} (cb : Fin 6) (sb : Fin 5 → Chunk α j)
    (sp0 : Chunk α (j + 1)) : Fin 5 → Chunk α j
  | ⟨0, _⟩ => if cb.val = 0 then splitChunk₀ sp0 else sb 0
  | ⟨1, _⟩ => if cb.val = 0 then splitChunk₁ sp0 else if cb.val = 1 then splitChunk₀ sp0 else sb 1
  | ⟨2, _⟩ => if cb.val = 1 then splitChunk₁ sp0 else sb 2
  | ⟨3, _⟩ => sb 3
  | ⟨4, _⟩ => sb 4

/-- New parent block after rebalancing level `j` into level `j + 1`. -/
def rebalanceSnd {α : Type*} {j : ℕ} (cb : Fin 6) (sb : Fin 5 → Chunk α j)
    (p : Block α (j + 1)) : Block α (j + 1) :=
  if cb.val ≤ 1 then p.pop
  else if cb.val = 4 then p.push (mergeChunk (sb 2) (sb 3))
  else if cb.val = 5 then p.push (mergeChunk (sb 3) (sb 4))
  else p

/-- Middle slots (`1, 2, 3`) of `rebalanceSnd` shift by `-1`, `0`, or `+1`. -/
theorem rebalanceSnd_slots_mid {α : Type*} {j : ℕ} (cb : Fin 6)
    (sb : Fin 5 → Chunk α j) (p : Block α (j + 1)) (r : Fin 3) :
    (rebalanceSnd cb sb p).slots ⟨r.val + 1, by omega⟩ =
      if cb.val ≤ 1 then p.slots ⟨r.val + 2, by omega⟩
      else if 4 ≤ cb.val then p.slots ⟨r.val, by omega⟩
      else p.slots ⟨r.val + 1, by omega⟩ := by
  fin_cases r <;> fin_cases cb <;> rfl

/-- Last slot (`4`) of `rebalanceSnd` takes slot `3` on a push and stays slot `4` otherwise. -/
theorem rebalanceSnd_slots_four {α : Type*} {j : ℕ} (cb : Fin 6)
    (sb : Fin 5 → Chunk α j) (p : Block α (j + 1)) :
    (rebalanceSnd cb sb p).slots 4 = if 4 ≤ cb.val then p.slots 3 else p.slots 4 := by
  fin_cases cb <;> rfl

/-- Rebalance adjacent levels `j` and `j + 1`. -/
def rebalancePair {α : Type*} {j : ℕ} (b : Block α j) (p : Block α (j + 1)) :
    Block α j × Block α (j + 1) :=
  (⟨rebalanceFstCnt b.cnt, rebalanceFstSlots b.cnt b.slots (p.slots 0)⟩,
   rebalanceSnd b.cnt b.slots p)

private abbrev Slack (s c : ℕ) : Prop :=
  2 - s ≤ c ∧ c ≤ 3 + s

private theorem rebalancePair_cnt_fst {α : Type*} {j : ℕ} (b : Block α j) (p : Block α (j + 1)) :
    Slack 0 (rebalancePair b p).1.cnt.val := by
  rcases b with ⟨cb, sb⟩
  fin_cases cb <;> simp [Slack, rebalancePair, rebalanceFstCnt]

private theorem rebalancePair_cnt_snd {α : Type*} {j s : ℕ} (b : Block α j) (p : Block α (j + 1))
    (hp : Slack s p.cnt.val) :
    Slack (s + 1) (rebalancePair b p).2.cnt.val := by
  dsimp only [Slack, rebalancePair, rebalanceSnd, Block.pop, Block.push] at hp ⊢
  split_ifs
  all_goals try dsimp only
  all_goals omega

private theorem rebalancePair_toList {α : Type*} {j : ℕ} (b : Block α j) (p : Block α (j + 1))
    (hp1 : 1 ≤ p.cnt.val) (hp4 : p.cnt.val ≤ 4) :
    (rebalancePair b p).1.toList ++ (rebalancePair b p).2.toList = b.toList ++ p.toList := by
  rcases b with ⟨cb, sb⟩
  have hpush (c : Chunk α (j + 1)) := Block.toList_push c hp4
  have hpop := Block.toList_pop (b := p) hp1
  have hsplit := (ofFn_splitChunk (p.slots 0)).symm
  fin_cases cb <;>
    simp [rebalancePair, rebalanceSnd, rebalanceFstCnt, hpush, hpop, ofFn_mergeChunk, hsplit] <;>
    simp [Block.toList, List.finRange_succ, List.append_assoc, rebalanceFstSlots]

/-- A one-sided hierarchical half-tape of height `K` (levels `0, …, K`). -/
abbrev HalfTape (α : Type*) (K : ℕ) : Type _ := (j : Fin (K + 1)) → Block α j

private def HalfTape.toList {α : Type*} {K : ℕ} (ht : HalfTape α K) : List α :=
  (List.finRange (K + 1)).flatMap fun j => (ht j).toList

/-- Apply `rebalancePair` at level `j` (`j < K`) and its parent `j + 1`. -/
def rebalanceOne {α : Type*} {K : ℕ} (ht : HalfTape α K) (j : ℕ) (hj : j < K) : HalfTape α K :=
  let pair := rebalancePair (ht ⟨j, by omega⟩) (ht ⟨j + 1, by omega⟩)
  fun m =>
    if hm : m.val = j then hm ▸ pair.1
    else if hm' : m.val = j + 1 then hm' ▸ pair.2
    else ht m

/-- Level `j` after `rebalanceOne` is the first component of `rebalancePair`. -/
theorem rebalanceOne_apply_eq {α : Type*} {K : ℕ} (ht : HalfTape α K) (j : ℕ) (hj : j < K) :
    rebalanceOne ht j hj ⟨j, by omega⟩ =
      (rebalancePair (ht ⟨j, by omega⟩) (ht ⟨j + 1, by omega⟩)).1 := by
  simp [rebalanceOne]

/-- Level `j + 1` after `rebalanceOne` is the second component of `rebalancePair`. -/
theorem rebalanceOne_apply_succ {α : Type*} {K : ℕ} (ht : HalfTape α K) (j : ℕ) (hj : j < K) :
    rebalanceOne ht j hj ⟨j + 1, by omega⟩ =
      (rebalancePair (ht ⟨j, by omega⟩) (ht ⟨j + 1, by omega⟩)).2 := by
  simp [rebalanceOne]

/-- Levels distinct from `j` and `j + 1` are untouched by `rebalanceOne`. -/
theorem rebalanceOne_apply_ne {α : Type*} {K : ℕ} (ht : HalfTape α K) (j : ℕ)
    (hj : j < K) (m : Fin (K + 1)) (h1 : m.val ≠ j) (h2 : m.val ≠ j + 1) :
    rebalanceOne ht j hj m = ht m := by
  simp [rebalanceOne, h1, h2]

private theorem flatMap_finRange_split {α : Type*} {N : ℕ} (f : Fin N → List α) {j : ℕ}
    (hj : j + 1 < N) :
    (List.finRange N).flatMap f =
      ((List.finRange N).take j).flatMap f ++
        (f ⟨j, by omega⟩ ++ f ⟨j + 1, hj⟩) ++
        ((List.finRange N).drop (j + 2)).flatMap f := by
  have h1 : List.finRange N = (List.finRange N).take j ++
      ⟨j, by omega⟩ :: ⟨j + 1, hj⟩ :: (List.finRange N).drop (j + 2) := by
    conv_lhs =>
      rw [← List.take_append_drop j (List.finRange N),
        List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
    simp
  conv_lhs => rw [h1]
  simp [List.flatMap_append, List.append_assoc]

private theorem HalfTape.toList_rebalanceOne {α : Type*} {K : ℕ} (ht : HalfTape α K) {j : ℕ}
    (hj : j < K) (hp1 : 1 ≤ (ht ⟨j + 1, by omega⟩).cnt.val)
    (hp4 : (ht ⟨j + 1, by omega⟩).cnt.val ≤ 4) :
    (rebalanceOne ht j hj).toList = ht.toList := by
  unfold HalfTape.toList
  rw [flatMap_finRange_split _ (show j + 1 < K + 1 by omega),
    flatMap_finRange_split (fun m => (ht m).toList) (show j + 1 < K + 1 by omega),
    rebalanceOne_apply_eq, rebalanceOne_apply_succ, rebalancePair_toList _ _ hp1 hp4]
  congr 1
  · congr 1
    refine List.flatMap_congr fun m hm => congrArg Block.toList ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    simp only [List.length_take, List.length_finRange] at hi
    apply rebalanceOne_apply_ne <;>
      simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast] <;> omega
  · refine List.flatMap_congr fun m hm => congrArg Block.toList ?_
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    apply rebalanceOne_apply_ne <;>
      simp only [List.getElem_drop, List.getElem_finRange, Fin.val_cast] <;> omega

/-- Rebalance levels `0, …, m - 1` whenever `2 ^ (j + 1) ∣ stepNum`. -/
def rebalanceUpTo {α : Type*} {K : ℕ} (stepNum : ℕ) :
    (m : ℕ) → m ≤ K → HalfTape α K → HalfTape α K
  | 0, _, ht => ht
  | m + 1, hm, ht =>
    let ht' := rebalanceUpTo stepNum m (by omega) ht
    if 2 ^ (m + 1) ∣ stepNum then rebalanceOne ht' m (by omega) else ht'

/-- Full oblivious 2-adic rebalancing pass across all levels `0, …, K - 1` of a half-tape. -/
def rebalanceHalfTape {α : Type*} {K : ℕ} (stepNum : ℕ) (ht : HalfTape α K) : HalfTape α K :=
  rebalanceUpTo stepNum K le_rfl ht

/-- Update level `0` of a half-tape. -/
def HalfTape.update0 {α : Type*} {K : ℕ} (ht : HalfTape α K) (b0 : Block α 0) : HalfTape α K :=
  fun j => if hj : j.val = 0 then hj ▸ b0 else ht j

private theorem HalfTape.toList_update0 {α : Type*} {K : ℕ} (ht : HalfTape α K) (b0 : Block α 0) :
    (ht.update0 b0).toList = b0.toList ++ ((List.finRange K).map Fin.succ).flatMap
      fun j => (ht j).toList := by
  unfold HalfTape.toList
  rw [List.finRange_succ, List.flatMap_cons]
  exact congrArg₂ (· ++ ·) (by simp [HalfTape.update0]) (List.flatMap_congr fun j hj => by
    obtain ⟨j', _, rfl⟩ := List.mem_map.1 hj
    simp [HalfTape.update0])

private theorem HalfTape.toList_cons_tail {α : Type*} {K : ℕ} (ht : HalfTape α K) :
    ht.toList = (ht 0).toList ++ ((List.finRange K).map Fin.succ).flatMap
      fun j => (ht j).toList := by
  simp [HalfTape.toList, List.finRange_succ]

/-! ### Exact 2-adic count invariant `levelBound` -/

private def levelBound (t j : ℕ) : ℕ :=
  (t / 2 ^ j) % 2

private theorem levelBound_le_one (t j : ℕ) : levelBound t j ≤ 1 := by
  unfold levelBound
  omega

private theorem two_dvd_div_pow_iff {n j : ℕ} (hdvd : 2 ^ j ∣ n) :
    2 ∣ n / 2 ^ j ↔ 2 ^ (j + 1) ∣ n := by
  rw [Nat.dvd_div_iff_mul_dvd hdvd, Nat.pow_succ, Nat.mul_comm]

private theorem levelBound_eq_one_of_dvd_succ {t j : ℕ} (hdvd : 2 ^ (j + 1) ∣ t + 1) :
    levelBound t j = 1 ∧ levelBound (t + 1) j = 0 := by
  have hdvd_j : 2 ^ j ∣ t + 1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ j)) hdvd
  have hdiv : (t + 1) / 2 ^ j = t / 2 ^ j + 1 := Nat.succ_div_of_dvd hdvd_j
  have h2 : 2 ∣ (t + 1) / 2 ^ j := (two_dvd_div_pow_iff hdvd_j).2 hdvd
  unfold levelBound
  omega

private theorem levelBound_eq_zero_of_dvd_not_succ {t j : ℕ} (hdvd : 2 ^ j ∣ t + 1)
    (hndvd : ¬ 2 ^ (j + 1) ∣ t + 1) :
    levelBound t j = 0 ∧ levelBound (t + 1) j = 1 := by
  have hdiv : (t + 1) / 2 ^ j = t / 2 ^ j + 1 := Nat.succ_div_of_dvd hdvd
  have h2 : ¬ 2 ∣ (t + 1) / 2 ^ j := mt (two_dvd_div_pow_iff hdvd).1 hndvd
  unfold levelBound
  omega

private theorem levelBound_eq_of_not_dvd {t j : ℕ} (hndvd : ¬ 2 ^ j ∣ t + 1) :
    levelBound (t + 1) j = levelBound t j := by
  simp [levelBound, Nat.succ_div_of_not_dvd hndvd]

private def HalfTape.ValidAt {α : Type*} {K : ℕ} (t : ℕ) (ht : HalfTape α K) : Prop :=
  ∀ j : Fin (K + 1), Slack (levelBound t j.val) (ht j).cnt.val

private theorem HalfTape.validAt_le_bounds {α : Type*} {K t : ℕ} {ht : HalfTape α K}
    (hv : ht.ValidAt t) (j : Fin (K + 1)) :
    1 ≤ (ht j).cnt.val ∧ (ht j).cnt.val ≤ 4 := by
  have ⟨h1, h2⟩ := hv j
  have hb := levelBound_le_one t j.val
  omega

private theorem rebalanceUpTo_apply_of_gt {α : Type*} {K : ℕ} (stepNum : ℕ) (ht : HalfTape α K) :
    ∀ (m : ℕ) (hm : m ≤ K) (j : Fin (K + 1)),
      (if 2 ^ m ∣ stepNum then m < j.val else m ≤ j.val) →
      rebalanceUpTo stepNum m hm ht j = ht j
  | 0, _, _, _ => rfl
  | m + 1, hm, j, hj => by
    by_cases hdvd : 2 ^ (m + 1) ∣ stepNum
    · have hdvd_m : 2 ^ m ∣ stepNum := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ m)) hdvd
      simp only [rebalanceUpTo, hdvd, ↓reduceIte] at hj ⊢
      rw [rebalanceOne_apply_ne _ m (by omega) j (by omega) (by omega)]
      exact rebalanceUpTo_apply_of_gt stepNum ht m (by omega) j
        (by simp [hdvd_m, Nat.lt_of_succ_lt hj])
    · simp only [rebalanceUpTo, hdvd, ↓reduceIte] at hj ⊢
      exact rebalanceUpTo_apply_of_gt stepNum ht m (by omega) j (by split_ifs <;> omega)

private theorem rebalanceUpTo_spec {α : Type*} {K t : ℕ} {ht : HalfTape α K}
    (h0 : Slack (levelBound t 0 + 1) (ht 0).cnt.val)
    (hrest : ∀ j : Fin (K + 1), 0 < j.val → Slack (levelBound t j.val) (ht j).cnt.val) :
    ∀ (m : ℕ) (hm : m ≤ K),
      (rebalanceUpTo (t + 1) m hm ht).toList = ht.toList ∧
      (∀ j : Fin (K + 1), j.val < m →
        Slack (levelBound (t + 1) j.val) (rebalanceUpTo (t + 1) m hm ht j).cnt.val) ∧
      (2 ^ m ∣ t + 1 →
        Slack (levelBound t m + 1) (rebalanceUpTo (t + 1) m hm ht ⟨m, by omega⟩).cnt.val)
  | 0, _ => ⟨rfl, fun _ hj => by omega, fun _ => h0⟩
  | m + 1, hm => by
    obtain ⟨ih_list, ih_lt, ih_m⟩ := rebalanceUpTo_spec h0 hrest m (by omega)
    set ht' := rebalanceUpTo (t + 1) m (by omega) ht
    by_cases hdvd : 2 ^ (m + 1) ∣ t + 1
    · have hdvd_m : 2 ^ m ∣ t + 1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ m)) hdvd
      have hm1_eq : ht' ⟨m + 1, by omega⟩ = ht ⟨m + 1, by omega⟩ :=
        rebalanceUpTo_apply_of_gt (t + 1) ht m (by omega) ⟨m + 1, by omega⟩ (by simp [hdvd_m])
      have hp_valid := hrest ⟨m + 1, by omega⟩ (Nat.succ_pos m)
      have hlb_p := levelBound_le_one t (m + 1)
      have hp_b : 1 ≤ (ht' ⟨m + 1, by omega⟩).cnt.val ∧ (ht' ⟨m + 1, by omega⟩).cnt.val ≤ 4 := by
        rw [hm1_eq]
        dsimp only [Slack] at hp_valid
        omega
      refine ⟨by simpa [rebalanceUpTo, hdvd] using
        (HalfTape.toList_rebalanceOne ht' (by omega) hp_b.1 hp_b.2).trans ih_list, ?_, ?_⟩
      · intro j hj
        simp only [rebalanceUpTo, hdvd, ↓reduceIte]
        by_cases hjm : j.val = m
        · rw [show j = ⟨m, by omega⟩ from Fin.ext hjm, rebalanceOne_apply_eq,
            (levelBound_eq_one_of_dvd_succ hdvd).2]
          exact rebalancePair_cnt_fst _ _
        · rw [rebalanceOne_apply_ne ht' m (by omega) j hjm (by omega)]
          exact ih_lt j (by omega)
      · intro _
        have hp' : Slack (levelBound t (m + 1)) (ht' ⟨m + 1, by omega⟩).cnt.val := by
          rw [hm1_eq]
          exact hp_valid
        simp only [rebalanceUpTo, hdvd, ↓reduceIte, rebalanceOne_apply_succ]
        exact rebalancePair_cnt_snd (ht' ⟨m, by omega⟩) (ht' ⟨m + 1, by omega⟩) hp'
    · refine ⟨by simpa [rebalanceUpTo, hdvd] using ih_list, ?_, fun h => absurd h hdvd⟩
      intro j hj
      simp only [rebalanceUpTo, hdvd, ↓reduceIte]
      by_cases hjm : j.val = m
      · rw [show j = ⟨m, by omega⟩ from Fin.ext hjm]
        by_cases hdvd_m : 2 ^ m ∣ t + 1
        · have hlb := levelBound_eq_zero_of_dvd_not_succ hdvd_m hdvd
          simpa [hlb.1, hlb.2] using ih_m hdvd_m
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h => hdvd_m (by simp [h])
          rw [rebalanceUpTo_apply_of_gt (t + 1) ht m (by omega) ⟨m, by omega⟩ (by simp [hdvd_m]),
            levelBound_eq_of_not_dvd hdvd_m]
          exact hrest ⟨m, by omega⟩ hm_pos
      · exact ih_lt j (by omega)

private theorem rebalanceHalfTape_spec {α : Type*} {K t : ℕ} {ht : HalfTape α K}
    (hstep : t + 1 < 2 ^ K) (h0 : Slack (levelBound t 0 + 1) (ht 0).cnt.val)
    (hrest : ∀ j : Fin (K + 1), 0 < j.val → Slack (levelBound t j.val) (ht j).cnt.val) :
    (rebalanceHalfTape (t + 1) ht).toList = ht.toList ∧
      (rebalanceHalfTape (t + 1) ht).ValidAt (t + 1) := by
  obtain ⟨hlist, hlt, -⟩ := rebalanceUpTo_spec h0 hrest K le_rfl
  refine ⟨hlist, fun j => ?_⟩
  by_cases hj : j.val < K
  · exact hlt j hj
  · have hjK : j.val = K := by omega
    have hndvd : ¬ 2 ^ K ∣ t + 1 := fun hd => (Nat.le_of_dvd (Nat.succ_pos t) hd).not_gt hstep
    have hK_pos : 0 < K := Nat.pos_of_ne_zero fun h => by simp [h] at hstep
    have hlb : levelBound (t + 1) j.val = levelBound t j.val := by
      rw [hjK]
      exact levelBound_eq_of_not_dvd hndvd
    rw [rebalanceHalfTape,
      rebalanceUpTo_apply_of_gt (t + 1) ht K le_rfl j (by simp [hndvd, hjK]), hlb]
    exact hrest j (by omega)

/-- Initialize a `HalfTape` with `cnt = 2` at every level `j ≤ K`, storing `f 0, f 1, …`. -/
def initHalfTape {α : Type*} (f : ℕ → α) (blank : α) (K : ℕ) : HalfTape α K :=
  fun j =>
    { cnt := ⟨2, by omega⟩
      slots := fun r idx =>
        if r.val < 2 then f (2 * (2 ^ j.val - 1) + r.val * 2 ^ j.val + idx.val) else blank }

private theorem initHalfTape_validAt_zero {α : Type*} (f : ℕ → α) (blank : α) (K : ℕ) :
    (initHalfTape f blank K).ValidAt 0 := fun j => by
  simp [Slack, initHalfTape, levelBound]

private theorem toList_initHalfTape {α : Type*} (f : ℕ → α) (blank : α) (K : ℕ) :
    (initHalfTape f blank K).toList =
      List.ofFn fun i : Fin (2 * (2 ^ (K + 1) - 1)) => f i.val := by
  induction K with
  | zero => simp [HalfTape.toList, initHalfTape, Block.toList, List.finRange_succ]
  | succ K ih =>
    unfold HalfTape.toList
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    change (initHalfTape f blank K).toList ++
      (initHalfTape f blank (K + 1) (Fin.last (K + 1))).toList = _
    rw [ih, Block.toList_eq_two rfl]
    simp only [initHalfTape, Fin.val_last, Fin.val_zero, Fin.val_one]
    have hlen : 2 * (2 ^ (K + 2) - 1) = 2 * (2 ^ (K + 1) - 1) + (2 ^ (K + 1) + 2 ^ (K + 1)) := by
      have : 1 ≤ 2 ^ (K + 1) := Nat.one_le_two_pow
      have : 2 ^ (K + 2) = 2 * 2 ^ (K + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    conv_rhs => rw [List.ofFn_congr hlen, List.ofFn_add, List.ofFn_add]
    simp only [Fin.val_cast, Fin.val_natAdd]
    congr 2 <;> exact congrArg List.ofFn (funext fun i => by simp [Nat.add_assoc])

/-! ### Bidirectional hierarchical tape semantics -/

/-- Bidirectional hierarchical tape centered at the head cell `head`. -/
structure HierTape (α : Type*) (K : ℕ) where
  /-- Cell currently under the head. -/
  head : α
  /-- Hierarchical half-tape to the left of the head. -/
  left : HalfTape α K
  /-- Hierarchical half-tape to the right of the head. -/
  right : HalfTape α K

private def HierTape.ValidAt {α : Type*} {K : ℕ} (t : ℕ) (ht : HierTape α K) : Prop :=
  ht.left.ValidAt t ∧ ht.right.ValidAt t

private theorem HierTape.init_validAt_zero {α : Type*} {K : ℕ} (h bL bR : α) (fL fR : ℕ → α) :
    ({ head := h, left := initHalfTape fL bL K, right := initHalfTape fR bR K } :
      HierTape α K).ValidAt 0 :=
  ⟨initHalfTape_validAt_zero _ _ _, initHalfTape_validAt_zero _ _ _⟩

/-- Shift level `0` of a half-tape: pop on `.neg`, push `w` on `.pos`, keep on `.zero`. -/
def HalfTape.shift0 {α : Type*} {K : ℕ} (ht : HalfTape α K) (w : α) : SignType → HalfTape α K
  | .zero => ht
  | .neg => ht.update0 (ht 0).pop
  | .pos => ht.update0 ((ht 0).push fun _ => w)

/-- Write `w` at the head and move by `m ∈ {-1, 0, +1}` (updating only level `0`). -/
def HierTape.shift {α : Type*} {K : ℕ} (ht : HierTape α K) (w : α) (m : SignType) :
    HierTape α K :=
  { head := match m with
      | .zero => w
      | .pos => (ht.right 0).slots 0 0
      | .neg => (ht.left 0).slots 0 0
    left := ht.left.shift0 w m
    right := ht.right.shift0 w (-m) }

private theorem HierTape.shift_head_zero {α : Type*} {K : ℕ} (ht : HierTape α K) :
    ht.shift ht.head .zero = ht := by
  cases ht
  rfl

/-- Rebalance both halves of a `HierTape` at step `stepNum`. -/
def HierTape.rebalance {α : Type*} {K : ℕ} (stepNum : ℕ) (ht : HierTape α K) : HierTape α K :=
  { ht with left := rebalanceHalfTape stepNum ht.left,
            right := rebalanceHalfTape stepNum ht.right }

private def HierTape.evalAt {α : Type*} {K : ℕ} (bL bR : α) (ht : HierTape α K) (d : ℤ) : α :=
  if d = 0 then ht.head
  else if 0 < d then ht.right.toList.getD (d.toNat - 1) bR
  else ht.left.toList.getD ((-d).toNat - 1) bL

private theorem HierTape.evalAt_zero {α : Type*} {K : ℕ} (bL bR : α) (ht : HierTape α K) :
    ht.evalAt bL bR 0 = ht.head := by
  simp [HierTape.evalAt]

private theorem HierTape.evalAt_init {α : Type*} {K : ℕ} (h bL bR : α) (fL fR : ℕ → α) (d : ℤ) :
    HierTape.evalAt bL bR
      { head := h, left := initHalfTape fL bL K, right := initHalfTape fR bR K } d =
    if d = 0 then h
    else if 0 < d then
      if d.toNat - 1 < 2 * (2 ^ (K + 1) - 1) then fR (d.toNat - 1) else bR
    else
      if (-d).toNat - 1 < 2 * (2 ^ (K + 1) - 1) then fL ((-d).toNat - 1) else bL := by
  simp only [HierTape.evalAt, toList_initHalfTape]
  split_ifs with hd0 hdpos hlt hlt' <;> simp [List.getD_eq_getElem?_getD, *]

private theorem HalfTape.toList_cons_pop0 {α : Type*} {K : ℕ} (ht : HalfTape α K)
    (hpos : 1 ≤ (ht 0).cnt.val) :
    ht.toList = (ht 0).slots 0 0 :: (ht.update0 (ht 0).pop).toList := by
  have h := Block.toList_pop (j := 0) (b := ht 0) hpos
  simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append] at h
  rw [HalfTape.toList_cons_tail ht, HalfTape.toList_update0 ht (ht 0).pop, ← List.cons_append]
  exact congrArg (· ++ _) h

private theorem HalfTape.toList_push0 {α : Type*} {K : ℕ} (ht : HalfTape α K) (w : α)
    (hle : (ht 0).cnt.val ≤ 4) :
    (ht.update0 ((ht 0).push fun _ => w)).toList = w :: ht.toList := by
  rw [HalfTape.toList_update0, HalfTape.toList_cons_tail ht, ← List.cons_append]
  exact congrArg (· ++ _) (by
    simpa [List.ofFn_succ] using Block.toList_push (j := 0) (fun _ => w) (b := ht 0) hle)

private theorem HalfTape.rebalance_shift0 {α : Type*} {K t : ℕ} {ht : HalfTape α K}
    (hv : ht.ValidAt t) (hstep : t + 1 < 2 ^ K) (w : α) (m : SignType) :
    (ht.shift0 w m).toList = (rebalanceHalfTape (t + 1) (ht.shift0 w m)).toList ∧
      (rebalanceHalfTape (t + 1) (ht.shift0 w m)).ValidAt (t + 1) := by
  have h0 := hv 0
  dsimp only [Fin.val_zero] at h0
  have h0b := HalfTape.validAt_le_bounds hv 0
  have ⟨hl, hv'⟩ := rebalanceHalfTape_spec (ht := ht.shift0 w m) hstep
    (by
      cases m <;>
        simp [Slack, HalfTape.shift0, HalfTape.update0, Block.pop, Block.push,
          show 0 < (ht 0).cnt.val by omega, show (ht 0).cnt.val < 5 by omega] <;>
        omega)
    (fun j hj => by
      cases m <;>
        simp only [Slack, HalfTape.shift0, HalfTape.update0, show j.val ≠ 0 by omega,
          ↓reduceDIte] <;>
        exact hv j)
  exact ⟨hl.symm, hv'⟩

private theorem getD_cons_eq {α : Type*} (a : α) (l : List α) (k : ℕ) (b : α) :
    (a :: l).getD k b = if k = 0 then a else l.getD (k - 1) b := by
  cases k <;> rfl

private theorem HierTape.evalAt_rebalance {α : Type*} {K t : ℕ} (bL bR : α)
    {ht : HierTape α K} (hv : ht.ValidAt t) (hstep : t + 1 < 2 ^ K) (w : α) (m : SignType) :
    (ht.shift w m |>.rebalance (t + 1)).ValidAt (t + 1) ∧
      ∀ d : ℤ, (ht.shift w m |>.rebalance (t + 1)).evalAt bL bR d =
        if d + (m : ℤ) = 0 then w else ht.evalAt bL bR (d + (m : ℤ)) := by
  have hL0_b := HalfTape.validAt_le_bounds hv.1 0
  have hR0_b := HalfTape.validAt_le_bounds hv.2 0
  have hstepL := HalfTape.rebalance_shift0 hv.1 hstep w m
  have hstepR := HalfTape.rebalance_shift0 hv.2 hstep w (-m)
  refine ⟨⟨hstepL.2, hstepR.2⟩, fun d => ?_⟩
  simp only [HierTape.rebalance, HierTape.evalAt, HierTape.shift, ← hstepL.1, ← hstepR.1]
  cases m with
  | zero =>
    simp only [HalfTape.shift0, SignType.zero_eq_zero, SignType.coe_zero, Int.add_zero]
    split_ifs <;> rfl
  | neg =>
    simp only [HalfTape.shift0, SignType.neg_eq_neg_one, SignType.coe_neg_one]
    rw [ht.right.toList_push0 w hR0_b.2]
    conv_rhs => rw [ht.left.toList_cons_pop0 hL0_b.1]
    simp only [getD_cons_eq]
    split_ifs <;> first | rfl | omega | exact congrArg (fun k => List.getD _ k _) (by omega)
  | pos =>
    simp only [HalfTape.shift0, SignType.pos_eq_one, SignType.coe_one]
    rw [ht.left.toList_push0 w hL0_b.2]
    conv_rhs => rw [ht.right.toList_cons_pop0 hR0_b.1]
    simp only [getD_cons_eq]
    split_ifs <;> first | rfl | omega | exact congrArg (fun k => List.getD _ k _) (by omega)

private theorem HierTape.evalAt_rebalance_only {α : Type*} {K t : ℕ} (bL bR : α)
    {ht : HierTape α K} (hv : ht.ValidAt t) (hstep : t + 1 < 2 ^ K) :
    (ht.rebalance (t + 1)).ValidAt (t + 1) ∧
      ∀ d : ℤ, (ht.rebalance (t + 1)).evalAt bL bR d = ht.evalAt bL bR d := by
  have h := HierTape.evalAt_rebalance bL bR hv hstep ht.head .zero
  rw [HierTape.shift_head_zero] at h
  refine ⟨h.1, fun d => ?_⟩
  rw [h.2 d]
  by_cases hd : d = 0 <;> simp [hd, HierTape.evalAt]

/-! ### Boundary-clamped input tape and pure functional simulator `SimCfg` -/

/-- Four-valued input tape cell carrying local left/right boundary markers. -/
inductive InCell : Type where
  /-- Left boundary sentinel (`z ≤ 0`). -/
  | leftEnd
  /-- Right boundary sentinel (`z ≥ n + 1`). -/
  | rightEnd
  /-- Input bit cell (`1 ≤ z ≤ n`). -/
  | bit (b : Bool)
  deriving DecidableEq, Fintype

/-- Project an `InCell` to the underlying Turing-machine input tape symbol (`Option Bool`). -/
def InCell.toSymbol : InCell → Option Bool
  | .leftEnd | .rightEnd => none
  | .bit b => some b

/-- Clamping an attempted input-head move locally using `InCell`. -/
def clampInputMove (c : InCell) (m : SignType) : SignType :=
  match c, m with
  | .leftEnd, .neg => .zero
  | .rightEnd, .pos => .zero
  | _, m => m

/-- The infinite input tape with boundary markers at `z ≤ 0` and `z ≥ n + 1`. -/
def inTapeFun {n : ℕ} (x : BitString n) (z : ℤ) : InCell :=
  if z ≤ 0 then .leftEnd
  else if h : (z - 1).toNat < n then .bit (x ⟨(z - 1).toNat, h⟩)
  else .rightEnd

private theorem inTapeFun_toSymbol {n : ℕ} (x : BitString n) (p : Fin (n + 2)) :
    (inTapeFun x p.val).toSymbol = inputAt (List.ofFn x) p.val := by
  have hp := p.isLt
  by_cases h0 : p.val = 0
  · simp [inTapeFun, h0, InCell.toSymbol, inputAt]
  · by_cases hn : p.val = n + 1
    · rw [show inTapeFun x p.val = .rightEnd by simp [inTapeFun, hn]]
      simp [InCell.toSymbol, inputAt, hn]
    · have htoNat : ((p.val : ℤ) - 1).toNat = p.val - 1 := by omega
      simp [inTapeFun, htoNat, show p.val - 1 < n by omega, InCell.toSymbol, inputAt, h0]

private theorem clampInputMove_eq {n : ℕ} (x : BitString n) (p : Fin (n + 2)) (m : SignType) :
    ((moveInputPos p m).val : ℤ) = (p.val : ℤ) + (clampInputMove (inTapeFun x p.val) m : ℤ) := by
  rw [val_moveInputPos_eq]
  have hp := p.isLt
  have htoNat : ((p.val : ℤ) - 1).toNat = p.val - 1 := by omega
  have hcell : (p.val = 0 ∧ inTapeFun x p.val = .leftEnd) ∨
      (p.val = n + 1 ∧ inTapeFun x p.val = .rightEnd) ∨
      (0 < p.val ∧ p.val < n + 1 ∧ ∃ b, inTapeFun x p.val = .bit b) := by
    by_cases h0 : p.val = 0
    · exact Or.inl ⟨h0, by simp [inTapeFun, h0]⟩
    · by_cases hn : p.val = n + 1
      · exact Or.inr (Or.inl ⟨hn, by simp [inTapeFun, hn]⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, x ⟨p.val - 1, by omega⟩, by
          simp [inTapeFun, show p ≠ 0 from fun h => h0 (congrArg Fin.val h), htoNat,
            show p.val - 1 < n by omega]⟩)
  rcases hcell with ⟨h0, hc⟩ | ⟨hn, hc⟩ | ⟨h0, hn, _, hc⟩ <;>
    rw [hc] <;> cases m <;>
    simp only [clampInputMove, SignType.zero_eq_zero, SignType.coe_zero,
      SignType.neg_eq_neg_one, SignType.coe_neg_one, SignType.pos_eq_one, SignType.coe_one] <;>
    omega

/-- Full configuration of the oblivious hierarchical-tape simulator. -/
structure SimCfg (k : ℕ) (State : Type) (K : ℕ) where
  /-- Current control state (`none` when halted). -/
  state : Option State
  /-- Bounded output view (`OutView`). -/
  out : OutView
  /-- Hierarchical representation of the read-only input tape. -/
  inTape : HierTape InCell K
  /-- Hierarchical representations of the `k` work tapes. -/
  workTapes : Fin k → HierTape (Option Bool) K

/-- Initial hierarchical-tape simulator configuration on input `x`. -/
def initSimCfg {k n : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) (K : ℕ)
    (x : BitString n) : SimCfg k State K where
  state := some tm.q₀
  out := .empty
  inTape := {
    head := inTapeFun x 1
    left := initHalfTape (fun _ => .leftEnd) .leftEnd K
    right := initHalfTape (fun r => inTapeFun x (2 + r)) .rightEnd K }
  workTapes _ := {
    head := none
    left := initHalfTape (fun _ => none) none K
    right := initHalfTape (fun _ => none) none K }

/-- The active `Situation` read by `sc` when in control state `some q`. -/
def simSit {k K : ℕ} {State : Type} (sc : SimCfg k State K) (q : State) : Situation k State :=
  ⟨q, sc.inTape.head.toSymbol, fun i => (sc.workTapes i).head⟩

/-- Clamped input-head move selected by `localStep` (`.zero` when halted). -/
noncomputable def localInMove {k K : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (sc : SimCfg k State K) : SignType :=
  match sc.state with
  | none => .zero
  | some q => clampInputMove sc.inTape.head (tm.actionOf (simSit sc q)).inputTape

/-- Work-tape write symbol selected by `localStep` for tape `i` (preserves head when halted). -/
noncomputable def localWkWrite {k K : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (sc : SimCfg k State K) (i : Fin k) : Option Bool :=
  match sc.state with
  | none => (sc.workTapes i).head
  | some q => ((tm.actionOf (simSit sc q)).workTapes i).1.getD (sc.workTapes i).head

/-- Work-tape head move selected by `localStep` for tape `i` (`.zero` when halted). -/
noncomputable def localWkMove {k K : ℕ} {State : Type} (tm : MultiTapeTM k Bool State)
    (sc : SimCfg k State K) (i : Fin k) : SignType :=
  match sc.state with
  | none => .zero
  | some q => ((tm.actionOf (simSit sc q)).workTapes i).2

/-- Phase A of step `t + 1`: local TM transition + level-0 shifts on all `k + 1` tapes. -/
noncomputable def localStep {k : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) {K : ℕ}
    (sc : SimCfg k State K) : SimCfg k State K where
  state := match sc.state with | none => none | some q => (tm.actionOf (simSit sc q)).state
  out := match sc.state with
    | none => sc.out
    | some q => sc.out.push (tm.actionOf (simSit sc q)).output
  inTape := sc.inTape.shift sc.inTape.head (localInMove tm sc)
  workTapes i := (sc.workTapes i).shift (localWkWrite tm sc i) (localWkMove tm sc i)

/-- Phase B of step `t + 1`: oblivious 2-adic rebalancing on all `k + 1` tapes. -/
def rebalanceSimCfg {k : ℕ} {State : Type} {K : ℕ} (stepNum : ℕ)
    (sc : SimCfg k State K) : SimCfg k State K :=
  { sc with
    inTape := sc.inTape.rebalance stepNum
    workTapes i := (sc.workTapes i).rebalance stepNum }

/-- Run the oblivious hierarchical-tape simulator for `t` steps. -/
noncomputable def simRun {k n : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) (K : ℕ)
    (x : BitString n) : ℕ → SimCfg k State K
  | 0 => initSimCfg tm K x
  | t + 1 => rebalanceSimCfg (t + 1) (localStep tm (simRun tm K x t))

private theorem simRun_correct_aux {k n : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) {K : ℕ}
    (hK_n : n ≤ 2 * (2 ^ (K + 1) - 1)) (x : BitString n) :
    ∀ t : ℕ, t < 2 ^ K →
      (simRun tm K x t).state = (MachineSimulation.cfgAt tm t x).state ∧
      (simRun tm K x t).out = OutView.ofList (MachineSimulation.cfgAt tm t x).output ∧
      (simRun tm K x t).inTape.ValidAt t ∧
      (∀ d : ℤ, (simRun tm K x t).inTape.evalAt .leftEnd .rightEnd d =
        inTapeFun x ((MachineSimulation.cfgAt tm t x).inputPos.val + d)) ∧
      (∀ i, ((simRun tm K x t).workTapes i).ValidAt t) ∧
      (∀ i (d : ℤ), ((simRun tm K x t).workTapes i).evalAt none none d =
        (MachineSimulation.cfgAt tm t x).workTapes i
          ((MachineSimulation.cfgAt tm t x).workTapePos i + d))
  | 0, _ => by
    have hcfg0 : MachineSimulation.cfgAt tm 0 x = Cfg.init tm.q₀ (List.ofFn x) := rfl
    refine ⟨rfl, rfl, HierTape.init_validAt_zero .., fun d => ?_,
      fun _ => HierTape.init_validAt_zero .., fun i d => by
        rw [hcfg0]
        simp [simRun, initSimCfg, Cfg.init, HierTape.evalAt_init]⟩
    rw [hcfg0]
    have hpos1 : ((1 : Fin ((List.ofFn x).length + 2)).val : ℤ) = 1 := by simp
    simp only [simRun, initSimCfg, Cfg.init, HierTape.evalAt_init, ite_self, hpos1]
    split_ifs with hd0 hdpos hlt
    · simp [hd0]
    · exact congrArg (inTapeFun x) (by omega)
    · simp only [inTapeFun, show ¬ (1 + d ≤ 0) by omega,
        show ¬ ((1 + d - 1).toNat < n) by omega, ↓reduceIte, ↓reduceDIte]
    · simp [inTapeFun, show 1 + d ≤ 0 by omega]
  | t + 1, ht => by
    obtain ⟨hst, hout, hinV, hinE, hwkV, hwkE⟩ := simRun_correct_aux tm hK_n x t (by omega)
    rw [MachineSimulation.cfgAt_succ tm t x]
    set sc := simRun tm K x t
    set cfg := MachineSimulation.cfgAt tm t x
    rw [show simRun tm K x (t + 1) = rebalanceSimCfg (t + 1) (localStep tm sc) from rfl]
    rcases hq : cfg.state with _ | q
    · have hin0 := HierTape.evalAt_rebalance_only .leftEnd .rightEnd hinV ht
      have hwk0 (i) := HierTape.evalAt_rebalance_only (none : Option Bool) none (hwkV i) ht
      simp only [MultiTapeTM.step_of_halt hq, rebalanceSimCfg, localStep, localInMove,
        localWkWrite, localWkMove, hst.trans hq, HierTape.shift_head_zero]
      exact ⟨hq.symm, hout, hin0.1, fun d => (hin0.2 d).trans (hinE d),
        fun i => (hwk0 i).1, fun i d => ((hwk0 i).2 d).trans (hwkE i d)⟩
    · have hin_head : sc.inTape.head = inTapeFun x cfg.inputPos.val := by
        simpa [HierTape.evalAt_zero] using hinE 0
      have hin_sym : sc.inTape.head.toSymbol = cfg.inputSymbol := by
        simpa [hin_head, Cfg.inputSymbol_eq_inputAt] using
          inTapeFun_toSymbol x (cfg.inputPos.cast (by simp))
      have hwk_head (i) : (sc.workTapes i).head = cfg.workTapeSymbols i := by
        simpa [HierTape.evalAt_zero, Cfg.workTapeSymbols] using hwkE i 0
      rw [MultiTapeTM.step_of_state hq]
      set act := tm.tr q cfg.inputSymbol cfg.workTapeSymbols
      have hact : tm.actionOf (simSit sc q) = act := by
        simp [act, actionOf, simSit, hin_sym, funext hwk_head]
      have hin_step := HierTape.evalAt_rebalance .leftEnd .rightEnd hinV ht
        sc.inTape.head (clampInputMove sc.inTape.head act.inputTape)
      have hwk_step (i) := HierTape.evalAt_rebalance (none : Option Bool) none (hwkV i) ht
        ((act.workTapes i).1.getD (sc.workTapes i).head) (act.workTapes i).2
      simp only [rebalanceSimCfg, localStep, localInMove, localWkWrite, localWkMove,
        hst.trans hq, hact]
      refine ⟨rfl, by simp [hout, OutView.ofList_append_toList],
        hin_step.1, fun d => ?_, fun i => (hwk_step i).1, fun i d => ?_⟩
      · have hpos : ((moveInputPos cfg.inputPos act.inputTape).val : ℤ) + d =
            (cfg.inputPos.val : ℤ) + (d + (clampInputMove sc.inTape.head act.inputTape : ℤ)) := by
          have := clampInputMove_eq x (cfg.inputPos.cast (by simp)) act.inputTape
          simp only [val_moveInputPos_eq, Fin.val_cast, List.length_ofFn, ← hin_head] at this ⊢
          omega
        rw [Action.apply_inputPos, hpos, hin_step.2 d]
        split_ifs with h0 <;> first | exact hinE _ | simpa [h0] using hin_head
      · rw [Action.apply_workTapes_eq_ite, Action.apply_workTapePos, (hwk_step i).2 d,
          show cfg.workTapePos i + ((act.workTapes i).2 : ℤ) + d =
            cfg.workTapePos i + (d + ((act.workTapes i).2 : ℤ)) by omega]
        split_ifs with h0 h1 <;>
          first | omega | exact hwkE i _ | simp [h1, hwk_head i, Cfg.workTapeSymbols]

/-- Output view of `simRun` matches `OutView.ofList (MachineSimulation.cfgAt tm t x).output`. -/
theorem simRun_out_eq {k n : ℕ} {State : Type} (tm : MultiTapeTM k Bool State) {K : ℕ}
    (hK_n : n ≤ 2 * (2 ^ (K + 1) - 1)) (x : BitString n) (t : ℕ) (ht : t < 2 ^ K) :
    (simRun tm K x t).out = OutView.ofList (MachineSimulation.cfgAt tm t x).output :=
  (simRun_correct_aux tm hK_n x t ht).2.1

end Cslib.Circuits.Boolean.PippengerFischer.Internal
