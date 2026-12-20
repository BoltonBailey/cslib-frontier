/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.TimeSpace
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.SemanticReadK
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.PermMatrixUpper
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.MatchingIPGraph
import Mathlib.Tactic.Ring

/-!
# Linear-Size Semantic Read-`2` Deterministic Upper Bound for `matchingIP`

Proves `exists_semanticReadTwo_bp_matchingIP`: for every `m : ℕ`, the perfect-matching inner
product `matchingIP m` is computed by a deterministic branching program of size
`≤ 12 * m * (2 * m - 1) + 2` and time `≤ 4 * m ^ 2` that is all-input semantically read-`2`
(`Q.IsSemanticReadK 2`) and reads every vertex payload bit `Sum.inr i` at most once on every input.

## Main results

* `Cslib.BranchingPrograms.exists_semanticReadTwo_bp_matchingIP`: compiles `matchingGraph` and
  combines its edge-query budget (`≤ 2`), payload-query budget (`≤ 1`), and evaluation invariant.

## Implementation notes

* The payload-query budget (`matchingYBudget`) tracks whether vertex `x` can still be queried
  either as `p.val.fst` (during its own scan row `u = x`) or as `p.val.snd` (on a later back-edge
  `u' > x` when `x` has degree `1` in all preceding rows). The invariant `matchingInv` ensures
  at most one such back-edge exists whenever `x < u`, bounding every payload query count by `1`.
* Evaluation correctness (`matchingGraph_eval`) matches `matchingEvalSpec` by strong induction on
  `matchingRank`, decomposing the double fold in `matchingIP` into row parities
  (`matchingRowParity`) and tail parities (`matchingTailParity`).
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Payload-query invariant and budget for `matchingGraph` -/

section MatchingYBudget

variable {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)

private def matchingInv : MatchingNode m → Prop
  | .sink _ => True
  | .edgeStep u j _ seen =>
    (∀ a : Fin (2 * m), a < u → matchingDegAll w a = 1) ∧
    (if seen then
      ((List.finRange (2 * m - 1)).take j.val).countP
        (fun j' => matchingHasEdge w u (matchingOther u j')) = 1
     else
      ((List.finRange (2 * m - 1)).take j.val).countP
        (fun j' => matchingHasEdge w u (matchingOther u j')) = 0)
  | .yFirst p _ =>
    (∀ a : Fin (2 * m), a < p.val.fst → matchingDegAll w a = 1) ∧
    matchingHasEdge w p.val.fst p.val.snd = true ∧
    ((List.finRange (2 * m - 1)).take p.val.snd.val).countP
      (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 0
  | .ySecond p _ =>
    (∀ a : Fin (2 * m), a < p.val.fst → matchingDegAll w a = 1) ∧
    matchingHasEdge w p.val.fst p.val.snd = true ∧
    ((List.finRange (2 * m - 1)).take p.val.snd.val).countP
      (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 0

private def matchingYBudget (x : Fin (2 * m)) : MatchingNode m → ℕ
  | .sink _ => 0
  | .edgeStep u j _ seen =>
    if x < u then
      if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
          matchingStepPos u j ≤
            matchingStepPos u' ⟨x.val, lt_of_lt_of_le hxu' (Nat.le_sub_one_of_lt u'.isLt)⟩
        then 1 else 0
    else if x = u then
      if (!seen ∧ ∃ v : Fin (2 * m), v < x ∧ j.val ≤ v.val ∧ matchingHasEdge w x v = true) ∨
          (∀ v : Fin (2 * m), v < x → matchingHasEdge w x v = false) then 1 else 0
    else 1
  | .yFirst p _ =>
    if x = p.val.fst then 1
    else if x = p.val.snd then 1
    else if p.val.fst < x then 1
    else if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
        matchingStepPos p.val.fst (matchingPairIdx p) <
          matchingStepPos u' ⟨x.val, lt_of_lt_of_le hxu' (Nat.le_sub_one_of_lt u'.isLt)⟩
      then 1
    else 0
  | .ySecond p _ =>
    if x = p.val.fst then 0
    else if x = p.val.snd then 1
    else if p.val.fst < x then 1
    else if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
        matchingStepPos p.val.fst (matchingPairIdx p) <
          matchingStepPos u' ⟨x.val, lt_of_lt_of_le hxu' (Nat.le_sub_one_of_lt u'.isLt)⟩
      then 1
    else 0

private theorem ite_one_zero_le {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) :
    (if P then (1 : ℕ) else 0) ≤ (if Q then 1 else 0) := by
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h h1) h2
  · omega
  · exact le_rfl

private theorem countP_take_succ_finRange (n : ℕ) (f : Fin n → Bool) (k : ℕ) (hk : k < n) :
    ((List.finRange n).take (k + 1)).countP f =
      ((List.finRange n).take k).countP f + if f ⟨k, hk⟩ then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem (by simp [hk]), List.countP_append, List.countP_cons,
    List.countP_nil]
  simp only [List.getElem_finRange, Fin.cast_mk]
  cases f ⟨k, hk⟩ <;> simp

private theorem matchingHasEdge_unique_of_degAll {a b₁ b₂ : Fin (2 * m)}
    (hdeg : matchingDegAll w a = 1) (h1 : matchingHasEdge w a b₁ = true)
    (h2 : matchingHasEdge w a b₂ = true) : b₁ = b₂ := by
  by_contra hne
  have hsub : ({b₁, b₂} : Finset (Fin (2 * m))) ⊆
      ((List.finRange (2 * m)).filter fun v => matchingHasEdge w a v).toFinset := fun v hv => by
    simp only [Finset.mem_insert, Finset.mem_singleton, List.mem_toFinset, List.mem_filter,
      List.mem_finRange, true_and] at hv ⊢
    rcases hv with rfl | rfl <;> assumption
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hne, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)] at hle
  change 2 ≤ matchingDegAll w a at hle
  omega

private theorem matchingAfterEdge_inv_budget
    (x u : Fin (2 * m)) (j : Fin (2 * m - 1)) (acc seen' : Bool)
    (hprev : ∀ a : Fin (2 * m), a < u → matchingDegAll w a = 1)
    (htake : if seen' then
        ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
          (fun j' => matchingHasEdge w u (matchingOther u j')) = 1
      else
        ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
          (fun j' => matchingHasEdge w u (matchingOther u j')) = 0) :
    matchingInv w (matchingAfterEdge u j acc seen') ∧
    matchingYBudget w x (matchingAfterEdge u j acc seen') ≤
      (if x < u then
        if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
            matchingStepPos u j <
              matchingStepPos u' ⟨x.val, lt_of_lt_of_le hxu' (Nat.le_sub_one_of_lt u'.isLt)⟩
          then 1 else 0
       else if x = u then
        if (!seen' ∧ ∃ v : Fin (2 * m), v < x ∧ j.val + 1 ≤ v.val ∧
              matchingHasEdge w x v = true) ∨
            (∀ v : Fin (2 * m), v < x → matchingHasEdge w x v = false) then 1 else 0
       else 1) := by
  dsimp only [matchingAfterEdge]
  by_cases hj : j.val + 1 < 2 * m - 1
  · rw [dite_eq_left hj]
    refine ⟨⟨hprev, htake⟩, ?_⟩
    dsimp only [matchingYBudget]
    by_cases hxu : x < u
    · simp only [hxu, ↓reduceIte]
      exact ite_one_zero_le fun ⟨u', hu', he, hsp⟩ => ⟨u', hu', he, by
        dsimp only [matchingStepPos] at hsp ⊢
        omega⟩
    · by_cases hxe : x = u <;> simp only [hxu, hxe, lt_irrefl, ↓reduceIte, le_rfl]
  · rw [dite_eq_right hj]
    by_cases hs : (!seen') = true
    · rw [ite_eq_left hs]
      exact ⟨trivial, Nat.zero_le _⟩
    · rw [ite_eq_right hs]
      by_cases hu : u.val + 1 < 2 * m
      · rw [dite_eq_left hu]
        have hj_eq : j.val + 1 = 2 * m - 1 := by
          have := j.isLt
          omega
        have hst : seen' = true := by cases seen' <;> simp_all
        have hdeg_u : matchingDegAll w u = 1 := by
          rw [matchingDegAll_eq_degFrom, matchingDegFrom, List.drop_zero]
          rw [hst, hj_eq] at htake
          simp only [↓reduceIte] at htake
          rwa [List.take_of_length_le (by simp)] at htake
        have hprev' : ∀ a : Fin (2 * m), a < ⟨u.val + 1, hu⟩ → matchingDegAll w a = 1 :=
          fun a ha =>
            if hau : a < u then hprev a hau
            else (Fin.ext (by
              simp only [Fin.lt_def] at ha hau
              omega) : a = u) ▸ hdeg_u
        refine ⟨⟨hprev', by simp⟩, ?_⟩
        dsimp only [matchingYBudget]
        have hstep_next : ∀ (u' : Fin (2 * m)) (j' : Fin (2 * m - 1)),
            matchingStepPos ⟨u.val + 1, hu⟩ ⟨0, by omega⟩ ≤ matchingStepPos u' j' ↔
              matchingStepPos u j < matchingStepPos u' j' := fun u' j' => by
          have : (u.val + 1) * (2 * m - 1) = u.val * (2 * m - 1) + (2 * m - 1) :=
            Nat.succ_mul u.val (2 * m - 1)
          dsimp only [matchingStepPos]
          omega
        by_cases hxu : x < u
        · have hxu' : x < ⟨u.val + 1, hu⟩ := lt_trans hxu (by simp [Fin.lt_def])
          simp only [hxu, hxu', ↓reduceIte]
          exact ite_one_zero_le fun ⟨u', hu', he, hsp⟩ => ⟨u', hu', he, (hstep_next u' _).mp hsp⟩
        · by_cases hxe : x = u
          · subst hxe
            simp only [lt_irrefl, show x < ⟨x.val + 1, hu⟩ by simp [Fin.lt_def], ↓reduceIte]
            exact ite_one_zero_le fun ⟨u', hu', he, _⟩ => Or.inr fun v hv => by
              by_contra hve
              exact lt_asymm hu' (matchingHasEdge_unique_of_degAll w hdeg_u he
                (Bool.eq_true_of_not_eq_false hve) ▸ hv)
          · simp only [hxu, hxe, ↓reduceIte]
            split_ifs <;> omega
      · rw [dite_eq_right hu]
        exact ⟨trivial, Nat.zero_le _⟩

private theorem matchingYBudget_afterEdge_le
    (x u : Fin (2 * m)) (j : Fin (2 * m - 1)) (acc seen seen' : Bool)
    (hseen : seen = true → seen' = true) :
    (if x < u then
      if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
          matchingStepPos u j <
            matchingStepPos u' ⟨x.val, lt_of_lt_of_le hxu' (Nat.le_sub_one_of_lt u'.isLt)⟩
        then 1 else 0
     else if x = u then
      if (!seen' ∧ ∃ v : Fin (2 * m), v < x ∧ j.val + 1 ≤ v.val ∧
            matchingHasEdge w x v = true) ∨
          (∀ v : Fin (2 * m), v < x → matchingHasEdge w x v = false) then 1 else 0
     else 1) ≤ matchingYBudget w x (.edgeStep u j acc seen) := by
  dsimp only [matchingYBudget]
  by_cases hxu : x < u
  · simp only [hxu, ↓reduceIte]
    exact ite_one_zero_le fun ⟨u', hu', he, hsp⟩ => ⟨u', hu', he, hsp.le⟩
  · by_cases hxe : x = u
    · subst hxe
      simp only [lt_irrefl, ↓reduceIte]
      refine ite_one_zero_le fun h => h.imp (fun ⟨hs', v, hv, hjv, hve⟩ =>
        ⟨by cases hs : seen <;> simp_all, v, hv, by omega, hve⟩) id
    · simp only [hxu, hxe, ↓reduceIte, le_rfl]

private theorem matchingY_take_after
    (p : {p : Fin (2 * m) × Fin (2 * m) // p.snd < p.fst})
    (he : matchingHasEdge w p.val.fst p.val.snd = true)
    (hcnt : ((List.finRange (2 * m - 1)).take p.val.snd.val).countP
      (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 0) :
    ((List.finRange (2 * m - 1)).take (p.val.snd.val + 1)).countP
      (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 1 := by
  let j : Fin (2 * m - 1) := matchingPairIdx p
  have hoth_j : matchingOther p.val.fst j = p.val.snd := by
    simp [matchingOther, j, matchingPairIdx, p.property]
  change ((List.finRange (2 * m - 1)).take (j.val + 1)).countP
    (fun j' => matchingHasEdge w p.val.fst (matchingOther p.val.fst j')) = 1
  rw [countP_take_succ_finRange (2 * m - 1) _ j.val j.isLt, hoth_j, he]
  simpa [j, matchingPairIdx] using hcnt

/-- Budget comparison when transitioning from `edgeStep u j acc false` to `yFirst (u, v) acc`
on a newly discovered true back-edge `v = matchingOther u j < u`. -/
private theorem matchingYBudget_yFirst_le_edgeStep (x u : Fin (2 * m)) (j : Fin (2 * m - 1))
    (acc : Bool) (hlt : matchingOther u j < u)
    (he : matchingHasEdge w u (matchingOther u j) = true) :
    matchingYBudget w x (.yFirst ⟨(u, matchingOther u j), hlt⟩ acc) ≤
      matchingYBudget w x (.edgeStep u j acc false) := by
  have hjeq : (matchingOther u j).val = j.val := by
    simp [matchingOther, (matchingOther_lt_iff u j).mp hlt]
  dsimp only [matchingYBudget]
  by_cases hxu : x < u
  · simp only [hxu, ne_of_lt hxu, not_lt.mpr hxu.le, ↓reduceIte]
    by_cases hxv : x = matchingOther u j
    · subst hxv
      simp only [↓reduceIte]
      rw [ite_eq_left ⟨u, hlt, (matchingHasEdge_symm w _ _).trans he, by
        dsimp only [matchingStepPos]
        omega⟩]
    · simp only [hxv, ↓reduceIte]
      exact ite_one_zero_le fun ⟨u', hu', he', hsp⟩ => ⟨u', hu', he', by
        dsimp only [matchingStepPos, matchingPairIdx] at hsp ⊢
        rw [hjeq] at hsp
        omega⟩
  · by_cases hxe : x = u
    · subst hxe
      simp only [lt_irrefl, Bool.not_false, true_and, ↓reduceIte]
      rw [ite_eq_left (Or.inl ⟨matchingOther x j, hlt, hjeq.symm.le, he⟩)]
    · have hugtx : u < x := lt_of_le_of_ne (not_lt.mp hxu) (Ne.symm hxe)
      simp only [hxu, hxe, ne_of_gt (lt_trans hlt hugtx), hugtx, ↓reduceIte, le_rfl]

/-- Shared tail-budget monotonicity after finishing payload queries at `p` for `x ≠ p.fst`. -/
private theorem matchingYBudget_afterPair_other_le
    (x : Fin (2 * m)) (p : {p : Fin (2 * m) × Fin (2 * m) // p.snd < p.fst})
    (hxu : x ≠ p.val.fst) :
    (if x < p.val.fst then
      if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
          matchingStepPos p.val.fst (matchingPairIdx p) <
            matchingStepPos u' ⟨x.val, lt_of_lt_of_le hxu' (Nat.le_sub_one_of_lt u'.isLt)⟩
        then 1 else 0
     else if x = p.val.fst then
      if (!true ∧ ∃ v : Fin (2 * m), v < x ∧ (matchingPairIdx p).val + 1 ≤ v.val ∧
            matchingHasEdge w x v = true) ∨
          (∀ v : Fin (2 * m), v < x → matchingHasEdge w x v = false) then 1 else 0
     else 1) ≤
    (if p.val.fst < x then 1
     else if ∃ (u' : Fin (2 * m)) (hxu' : x < u'), matchingHasEdge w x u' = true ∧
         matchingStepPos p.val.fst (matchingPairIdx p) <
           matchingStepPos u' ⟨x.val, lt_of_lt_of_le hxu' (Nat.le_sub_one_of_lt u'.isLt)⟩
       then 1 else 0) := by
  by_cases hlt : x < p.val.fst
  · simp only [hlt, not_lt.mpr hlt.le, ↓reduceIte, le_rfl]
  · simp only [hlt, hxu, lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxu), ↓reduceIte, le_rfl]

/-- Every vertex payload bit `Sum.inr x` is queried at most `matchingYBudget w x v` times from any
reachable state `v` satisfying `matchingInv w v`. -/
private theorem matchingGraph_y_count (hm : 1 ≤ m)
    (Q : BranchingProgram (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool)
    (idx : MatchingNode m ≃ Fin Q.size)
    (hQsink : ∀ v b, (matchingGraph hm).node v = .sink b → Q.stepOf (idx v) = .sink b)
    (hQbranch : ∀ v i next, (matchingGraph hm).node v = .branch i next →
      Q.stepOf (idx v) = .branch i fun a => idx (next a))
    (x : Fin (2 * m)) :
    ∀ (r : ℕ) (v : MatchingNode m), matchingRank v = r → matchingInv w v →
      (BranchingProgram.Nodes.queryTrace w Q.nodes (idx v)).count (Sum.inr x) ≤
        matchingYBudget w x v := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hr hinv
    cases v with
    | sink b =>
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_sink Q.nodes w (hQsink (.sink b) b rfl)]
      simp
    | edgeStep u j acc seen =>
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.edgeStep u j acc seen) _ _ rfl), List.count_cons]
      have hbeq : ((Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j)) :
          Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inr x) = false := rfl
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero]
      set b := w (Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j)))
      have hb_edge : matchingHasEdge w u (matchingOther u j) = b := by
        simp [matchingHasEdge, matchingOther_ne u j, b]
      have htake_succ := countP_take_succ_finRange (2 * m - 1)
        (fun j' => matchingHasEdge w u (matchingOther u j')) j.val j.isLt
      rcases hinv with ⟨hprev, htake_cur⟩
      cases hb : b
      · simp only [Bool.not_false, ↓reduceIte]
        obtain ⟨hinv', hbud'⟩ := matchingAfterEdge_inv_budget w x u j acc seen hprev (by
          rw [htake_succ, hb_edge, hb]
          simpa using htake_cur)
        exact ((ih _ (hr ▸ matchingRank_afterEdge_lt u j acc seen (by decide)) _ rfl hinv').trans
          hbud').trans (matchingYBudget_afterEdge_le w x u j acc seen seen id)
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases seen with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at htake_cur ⊢
          by_cases hlt : matchingOther u j < u
          · rw [dite_eq_left hlt]
            have hjeq : (matchingOther u j).val = j.val := by
              simp [matchingOther, (matchingOther_lt_iff u j).mp hlt]
            have hr' : matchingRank (.yFirst ⟨(u, matchingOther u j), hlt⟩ acc) < r := by
              rw [← hr]
              dsimp only [matchingRank, matchingStepPos, matchingPairIdx]
              rw [hjeq]
              omega
            exact (ih _ hr' _ rfl ⟨hprev, hb_edge.trans hb, hjeq ▸ htake_cur⟩).trans
              (matchingYBudget_yFirst_le_edgeStep w x u j acc hlt (hb_edge.trans hb))
          · rw [dite_eq_right hlt]
            obtain ⟨hinv', hbud'⟩ := matchingAfterEdge_inv_budget w x u j acc true hprev
              (by simp only [↓reduceIte, htake_succ, hb_edge, hb, htake_cur])
            exact ((ih _ (hr ▸ matchingRank_afterEdge_lt u j acc true (by decide)) _ rfl
              hinv').trans hbud').trans
              (matchingYBudget_afterEdge_le w x u j acc false true (fun h => by cases h))
        | true =>
          simp only [↓reduceIte]
          rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_sink Q.nodes w
            (hQsink (.sink false) false rfl)]
          simp
    | yFirst p acc =>
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.yFirst p acc) _ _ rfl), List.count_cons]
      let j : Fin (2 * m - 1) := matchingPairIdx p
      by_cases hyu : w (Sum.inr p.val.fst) = true
      · rw [ite_eq_left hyu]
        have hih := ih _ (show matchingRank (.ySecond p acc) < r by
          rw [← hr]
          dsimp only [matchingRank]
          omega) (.ySecond p acc) rfl hinv
        by_cases hxu : x = p.val.fst
        · subst hxu
          dsimp only [matchingYBudget] at hih ⊢
          simp only [beq_self_eq_true, ↓reduceIte] at hih ⊢
          omega
        · have hbeq : ((Sum.inr p.val.fst : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inr x) =
              false := beq_false_of_ne fun h => hxu (Sum.inr.inj h).symm
          dsimp only [matchingYBudget] at hih ⊢
          simp only [hbeq, hxu, Bool.false_eq_true, ↓reduceIte, add_zero] at hih ⊢
          exact hih
      · rw [ite_eq_right hyu]
        obtain ⟨hinv', hbud'⟩ := matchingAfterEdge_inv_budget w x p.val.fst j acc true hinv.1
          (by simpa only [↓reduceIte, j, matchingPairIdx] using
            matchingY_take_after w p hinv.2.1 hinv.2.2)
        have hih := ih _ (hr ▸ matchingRank_afterEdge_lt p.val.fst j acc true (by decide)) _ rfl
          hinv'
        by_cases hxu : x = p.val.fst
        · subst hxu
          have hnotall : ¬ (∀ v : Fin (2 * m), v < p.val.fst →
              matchingHasEdge w p.val.fst v = false) := fun hall => by
            have := hall p.val.snd p.property
            rw [hinv.2.1] at this
            cases this
          simp only [beq_self_eq_true, ↓reduceIte, matchingYBudget]
          rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl] at hbud'
          simp only [Bool.not_true, Bool.false_eq_true, false_and, false_or, hnotall,
            ↓reduceIte] at hbud'
          have hle0 := hih.trans hbud'
          dsimp only [j] at hle0
          omega
        · have hbeq : ((Sum.inr p.val.fst : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inr x) =
              false := beq_false_of_ne fun h => hxu (Sum.inr.inj h).symm
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero, matchingYBudget, hxu]
          by_cases hxv0 : x = p.val.snd
          · subst hxv0
            simp only [↓reduceIte]
            exact (hih.trans hbud').trans (by split_ifs <;> omega)
          · simp only [hxv0, ↓reduceIte]
            exact (hih.trans hbud').trans (matchingYBudget_afterPair_other_le w x p hxu)
    | ySecond p acc =>
      rw [BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.ySecond p acc) _ _ rfl), List.count_cons]
      let j : Fin (2 * m - 1) := matchingPairIdx p
      obtain ⟨hinv', hbud'⟩ := matchingAfterEdge_inv_budget w x p.val.fst j
        (if w (Sum.inr p.val.snd) then !acc else acc) true hinv.1
        (by simpa only [↓reduceIte, j, matchingPairIdx] using
          matchingY_take_after w p hinv.2.1 hinv.2.2)
      have hih := ih _ (hr ▸ matchingRank_afterEdge_lt p.val.fst j _ true (by decide)) _ rfl hinv'
      by_cases hxv0 : x = p.val.snd
      · subst hxv0
        have hno_u' : ¬ ∃ (u' : Fin (2 * m)) (hxu' : p.val.snd < u'),
            matchingHasEdge w p.val.snd u' = true ∧
            matchingStepPos p.val.fst j <
              matchingStepPos u'
                ⟨p.val.snd.val, lt_of_lt_of_le hxu' (Nat.le_sub_one_of_lt u'.isLt)⟩ := by
          rintro ⟨u', _, he, hsp⟩
          have heq := matchingHasEdge_unique_of_degAll w (hinv.1 p.val.snd p.property) he
            ((matchingHasEdge_symm w _ _).trans hinv.2.1)
          subst heq
          exact lt_irrefl _ hsp
        simp only [p.property, hno_u', ↓reduceIte] at hbud'
        have hle0 := hih.trans hbud'
        dsimp only [j] at hle0
        simp only [beq_self_eq_true, ↓reduceIte, matchingYBudget, ne_of_lt p.property]
        omega
      · have hbeq : ((Sum.inr p.val.snd : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) == Sum.inr x) =
            false := beq_false_of_ne fun h => hxv0 (Sum.inr.inj h).symm
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, add_zero, matchingYBudget, hxv0]
        by_cases hxu : x = p.val.fst
        · subst hxu
          have hnotall : ¬ (∀ v : Fin (2 * m), v < p.val.fst →
              matchingHasEdge w p.val.fst v = false) := fun hall => by
            have := hall p.val.snd p.property
            rw [hinv.2.1] at this
            cases this
          simp only [↓reduceIte]
          rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl] at hbud'
          simp only [Bool.not_true, Bool.false_eq_true, false_and, false_or, hnotall,
            ↓reduceIte] at hbud'
          exact hih.trans hbud'
        · simp only [hxu, ↓reduceIte]
          exact (hih.trans hbud').trans (matchingYBudget_afterPair_other_le w x p hxu)

end MatchingYBudget

/-! ### Row/tail parity decomposition and evaluation correctness -/

section MatchingEval

variable {m : ℕ} (w : Fin (m * (2 * m - 1)) ⊕ Fin (2 * m) → Bool)

private def matchingRowParity (u : Fin (2 * m)) (k : ℕ) : Bool :=
  ((List.finRange (2 * m)).drop k).foldl (fun a v =>
    if h : v < u then
      if w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) &&
          w (Sum.inr v) && w (Sum.inr u) then !a else a
    else a) false

private def matchingTailParity (u0 : ℕ) : Bool :=
  ((List.finRange (2 * m)).drop u0).foldl (fun acc v =>
    (List.finRange (2 * m)).foldl (fun a u =>
      if h : u < v then
        if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
            w (Sum.inr u) && w (Sum.inr v) then !a else a
      else a) acc) false

private theorem matchingRowFold_eq (u : Fin (2 * m)) :
    (fun a v => if h : v < u then
        if w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) &&
            w (Sum.inr v) && w (Sum.inr u) then !a else a
      else a) =
    fun a v => if (if h : v < u then
        w (Sum.inl (matchingEdgeIdx v u (Fin.ne_of_lt h))) && w (Sum.inr v) && w (Sum.inr u)
      else false) then !a else a := by
  funext a v
  by_cases h : v < u <;> simp [h]

private theorem foldl_xor_eq_false_of_forall {α : Type*} (l : List α) (f : α → Bool)
    (hf : ∀ x ∈ l, f x = false) :
    l.foldl (fun a x => if f x then !a else a) false = false := by
  rw [foldl_xor_eq_decide_countP, List.countP_eq_zero.mpr (by simpa using hf)]
  rfl

private theorem matchingRowParity_step (u : Fin (2 * m)) (k : ℕ) (hk : k < 2 * m) :
    matchingRowParity w u k =
      xor (if h : (⟨k, hk⟩ : Fin (2 * m)) < u then
          w (Sum.inl (matchingEdgeIdx ⟨k, hk⟩ u (Fin.ne_of_lt h))) &&
            w (Sum.inr ⟨k, hk⟩) && w (Sum.inr u)
        else false) (matchingRowParity w u (k + 1)) := by
  dsimp only [matchingRowParity]
  rw [List.drop_eq_getElem_cons (by simp [hk])]
  simp only [List.getElem_finRange, Fin.cast_mk, List.foldl_cons]
  rw [matchingRowFold_eq, foldl_xor_bool]
  by_cases h : (⟨k, hk⟩ : Fin (2 * m)) < u
  · simp only [h, ↓reduceDIte]
    cases (w (Sum.inl (matchingEdgeIdx ⟨k, hk⟩ u (Fin.ne_of_lt h))) &&
        w (Sum.inr ⟨k, hk⟩) && w (Sum.inr u)) <;> simp
  · simp [h]

private theorem matchingRowParity_eq_false_of_ge (u : Fin (2 * m)) {k : ℕ} (hk : u.val ≤ k) :
    matchingRowParity w u k = false := by
  rw [matchingRowParity, matchingRowFold_eq]
  refine foldl_xor_eq_false_of_forall _ _ fun v hv => ?_
  rcases List.getElem_of_mem hv with ⟨idx, _, rfl⟩
  simp only [List.getElem_drop, List.getElem_finRange]
  rw [dite_eq_right (by
    simp only [Fin.lt_def, Fin.val_cast]
    omega)]

private theorem matchingRowParity_eq_false_of_degFrom_zero (u : Fin (2 * m)) (k : ℕ)
    (hdeg0 : matchingDegFrom w u k = 0) :
    (if k < u.val then matchingRowParity w u k else false) = false := by
  by_cases h1 : k < u.val
  · rw [ite_eq_left h1, matchingRowParity, matchingRowFold_eq]
    refine foldl_xor_eq_false_of_forall _ _ fun v hv => ?_
    rcases List.getElem_of_mem hv with ⟨idx, hidx, rfl⟩
    simp only [List.length_drop, List.length_finRange] at hidx
    simp only [List.getElem_drop, List.getElem_finRange, Fin.cast_mk]
    by_cases hvu : (⟨k + idx, by omega⟩ : Fin (2 * m)) < u
    · have hvu_val : k + idx < u.val := Fin.lt_def.mp hvu
      let jv : Fin (2 * m - 1) := ⟨k + idx, by
        have := u.isLt
        omega⟩
      have hjv_mem : jv ∈ (List.finRange (2 * m - 1)).drop k := by
        rw [List.mem_iff_getElem]
        refine ⟨idx, ?_, ?_⟩
        · simp only [List.length_drop, List.length_finRange]
          have := u.isLt
          omega
        · simp [jv]
      have hall0 := List.countP_eq_zero.mp hdeg0 jv hjv_mem
      have hothv : matchingOther u jv = ⟨k + idx, by omega⟩ := by
        simp [matchingOther, jv, hvu_val]
      rw [hothv, matchingHasEdge, dite_eq_left (Fin.ne_of_lt hvu).symm,
        matchingEdgeIdx_symm] at hall0
      simp [hvu, Bool.eq_false_iff.mpr hall0]
    · simp [hvu]
  · rw [ite_eq_right h1]

private theorem matchingTailParity_step (u0 : ℕ) (hu0 : u0 < 2 * m) :
    matchingTailParity w u0 =
      xor (matchingRowParity w ⟨u0, hu0⟩ 0) (matchingTailParity w (u0 + 1)) := by
  dsimp only [matchingTailParity, matchingRowParity]
  rw [List.drop_eq_getElem_cons (by simp [hu0])]
  simp only [List.getElem_finRange, Fin.cast_mk, List.foldl_cons, List.drop_zero]
  have houter : ∀ (l : List (Fin (2 * m))) (init : Bool),
      l.foldl (fun acc v =>
        (List.finRange (2 * m)).foldl (fun a u =>
          if h : u < v then
            if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
                w (Sum.inr u) && w (Sum.inr v) then !a else a
          else a) acc) init =
      xor init (l.foldl (fun acc v =>
        (List.finRange (2 * m)).foldl (fun a u =>
          if h : u < v then
            if w (Sum.inl (matchingEdgeIdx u v (Fin.ne_of_lt h))) &&
                w (Sum.inr u) && w (Sum.inr v) then !a else a
          else a) acc) false) := by
    intro l
    induction l with
    | nil =>
      intro init
      simp
    | cons v t ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, ih (List.foldl _ false _), matchingRowFold_eq,
        foldl_xor_bool _ _ init, Bool.xor_assoc]
  rw [houter]

private def matchingEvalSpec : MatchingNode m → Prop
  | .sink b => b = true
  | .edgeStep u j acc seen =>
    (if seen then matchingDegFrom w u j.val = 0 else matchingDegFrom w u j.val = 1) ∧
    (∀ u' : Fin (2 * m), u.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ∧
    xor acc (xor (if j.val < u.val then matchingRowParity w u j.val else false)
      (matchingTailParity w (u.val + 1))) = true
  | .yFirst p acc =>
    matchingDegFrom w p.val.fst (p.val.snd.val + 1) = 0 ∧
    (∀ u' : Fin (2 * m), p.val.fst.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ∧
    xor (xor acc (w (Sum.inr p.val.fst) && w (Sum.inr p.val.snd)))
      (matchingTailParity w (p.val.fst.val + 1)) = true
  | .ySecond p acc =>
    matchingDegFrom w p.val.fst (p.val.snd.val + 1) = 0 ∧
    (∀ u' : Fin (2 * m), p.val.fst.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ∧
    xor (xor acc (w (Sum.inr p.val.snd)))
      (matchingTailParity w (p.val.fst.val + 1)) = true

private theorem matchingEvalSpec_afterEdge
    (u : Fin (2 * m)) (j : Fin (2 * m - 1)) (acc seen' : Bool) :
    matchingEvalSpec w (matchingAfterEdge u j acc seen') ↔
      (if seen' then matchingDegFrom w u (j.val + 1) = 0
       else matchingDegFrom w u (j.val + 1) = 1) ∧
      (∀ u' : Fin (2 * m), u.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ∧
      xor acc (xor (if j.val + 1 < u.val then matchingRowParity w u (j.val + 1) else false)
        (matchingTailParity w (u.val + 1))) = true := by
  dsimp only [matchingAfterEdge]
  by_cases hj : j.val + 1 < 2 * m - 1
  · rw [dite_eq_left hj]
    rfl
  · rw [dite_eq_right hj]
    have hjeq : j.val + 1 = 2 * m - 1 := by
      have := j.isLt
      omega
    have hdeg0 : matchingDegFrom w u (j.val + 1) = 0 := by
      dsimp only [matchingDegFrom]
      rw [List.drop_eq_nil_of_le (List.length_finRange.trans_le hjeq.symm.le), List.countP_nil]
    have hnotlt : ¬ j.val + 1 < u.val := by
      have := u.isLt
      omega
    cases seen'
    · simp [matchingEvalSpec, hdeg0]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hu : u.val + 1 < 2 * m
      · rw [dite_eq_left hu]
        have hsplit_u : (∀ u' : Fin (2 * m), u.val + 1 ≤ u'.val → matchingDegAll w u' = 1) ↔
            (matchingDegFrom w ⟨u.val + 1, hu⟩ 0 = 1 ∧
              ∀ u' : Fin (2 * m), u.val + 2 ≤ u'.val → matchingDegAll w u' = 1) := by
          rw [← matchingDegAll_eq_degFrom]
          exact ⟨fun h => ⟨h ⟨u.val + 1, hu⟩ le_rfl, fun u' h' => h u' (by omega)⟩,
            fun ⟨h1, h2⟩ u' h' =>
              if heq : u'.val = u.val + 1 then (Fin.ext heq : u' = ⟨u.val + 1, hu⟩) ▸ h1
              else h2 u' (by omega)⟩
        dsimp only [matchingEvalSpec]
        rw [hdeg0, ite_eq_right hnotlt, ite_eq_left (Nat.zero_lt_succ _), hsplit_u,
          matchingTailParity_step w (u.val + 1) hu]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor, true_and, and_assoc]
      · rw [dite_eq_right hu]
        have htp : matchingTailParity w (u.val + 1) = false := by
          dsimp only [matchingTailParity]
          rw [List.drop_eq_nil_of_le (by
            rw [List.length_finRange]
            omega), List.foldl_nil]
        simp only [matchingEvalSpec, hdeg0, hnotlt, htp, ↓reduceIte, Bool.xor_false, true_and]
        exact ⟨fun h => ⟨fun u' h' => absurd u'.isLt (by omega), h⟩, And.right⟩

private theorem matchingGraph_eval (hm : 1 ≤ m)
    (Q : BranchingProgram (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool)
    (idx : MatchingNode m ≃ Fin Q.size)
    (hQsink : ∀ v b, (matchingGraph hm).node v = .sink b → Q.stepOf (idx v) = .sink b)
    (hQbranch : ∀ v i next, (matchingGraph hm).node v = .branch i next →
      Q.stepOf (idx v) = .branch i fun a => idx (next a)) :
    ∀ (r : ℕ) (v : MatchingNode m), matchingRank v = r →
      (Q.nodes.eval w (idx v) = true ↔ matchingEvalSpec w v) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro v hr
    cases v with
    | sink b =>
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_sink Q.nodes w (hQsink (.sink b) b rfl)]
      rfl
    | edgeStep u j acc seen =>
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.edgeStep u j acc seen) _ _ rfl)]
      set b := w (Sum.inl (matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j)))
      have hb_edge : matchingHasEdge w u (matchingOther u j) = b := by
        simp [matchingHasEdge, matchingOther_ne u j, b]
      have hdeg_step := countP_drop_finRange_eq_one_iff (2 * m - 1)
        (fun j' => matchingHasEdge w u (matchingOther u j')) j.val seen
      simp only [j.isLt, ↓reduceDIte, hb_edge] at hdeg_step
      -- Peel the `j`-th term off `matchingRowParity w u j.val` when `j < u`.
      have hrow_rel : (if j.val < u.val then matchingRowParity w u j.val else false) =
          xor (if j.val < u.val then b && w (Sum.inr (matchingOther u j)) && w (Sum.inr u)
            else false)
          (if j.val + 1 < u.val then matchingRowParity w u (j.val + 1) else false) := by
        by_cases hlt : j.val < u.val
        · have hlt2 : j.val < 2 * m := lt_trans hlt u.isLt
          have hoth : matchingOther u j = ⟨j.val, hlt2⟩ := by simp [matchingOther, hlt]
          have hr1 := matchingRowParity_step w u j.val hlt2
          have hltF : (⟨j.val, hlt2⟩ : Fin (2 * m)) < u := hlt
          simp only [hlt, hltF, ↓reduceIte, ↓reduceDIte] at hr1 ⊢
          rw [hr1, show matchingEdgeIdx ⟨j.val, hlt2⟩ u (Fin.ne_of_lt hltF) =
            matchingEdgeIdx u (matchingOther u j) (matchingOther_ne u j) by
            rw [matchingEdgeIdx_symm]
            congr 1
            exact hoth.symm, ← hoth]
          by_cases hlt' : j.val + 1 < u.val
          · simp [hlt', b]
          · simp [hlt', matchingRowParity_eq_false_of_ge w u (by omega : u.val ≤ j.val + 1), b]
        · simp [hlt, show ¬ j.val + 1 < u.val by omega]
      cases hb : b
      · simp only [Bool.not_false, ↓reduceIte]
        rw [ih _ (hr ▸ matchingRank_afterEdge_lt u j acc seen (by decide)) _ rfl,
          matchingEvalSpec_afterEdge]
        dsimp only [matchingEvalSpec]
        rw [hrow_rel, hb]
        simp only [Bool.false_and, ite_self, Bool.false_xor]
        refine and_congr_left fun _ => ?_
        dsimp only [matchingDegFrom]
        rw [hdeg_step, hb]
        cases seen <;> simp
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases hseen : seen
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hdeg_iff : matchingDegFrom w u (j.val + 1) = 0 ↔ matchingDegFrom w u j.val = 1 := by
            dsimp only [matchingDegFrom]
            rw [hseen, hb] at hdeg_step
            exact hdeg_step.symm
          by_cases hlt : matchingOther u j < u
          · rw [dite_eq_left hlt]
            have hlt' : j.val < u.val := (matchingOther_lt_iff u j).mp hlt
            have hjeq : (matchingOther u j).val = j.val := by simp [matchingOther, hlt']
            have hr' : matchingRank (.yFirst ⟨(u, matchingOther u j), hlt⟩ acc) < r := by
              rw [← hr]
              dsimp only [matchingRank, matchingStepPos, matchingPairIdx]
              rw [hjeq]
              omega
            rw [ih _ hr' _ rfl]
            dsimp only [matchingEvalSpec]
            simp only [hjeq, Bool.false_eq_true, ↓reduceIte]
            rw [← hdeg_iff]
            refine and_congr_right fun h1 => and_congr_right fun _ => ?_
            rw [hrow_rel, ite_eq_left hlt', hb, Bool.true_and,
              matchingRowParity_eq_false_of_degFrom_zero w u (j.val + 1) h1, Bool.xor_false,
              Bool.and_comm, Bool.xor_assoc]
          · rw [dite_eq_right hlt]
            rw [ih _ (hr ▸ matchingRank_afterEdge_lt u j acc true (by decide)) _ rfl,
              matchingEvalSpec_afterEdge]
            dsimp only [matchingEvalSpec]
            simp only [↓reduceIte, Bool.false_eq_true]
            refine and_congr hdeg_iff (and_congr_right fun _ => ?_)
            rw [hrow_rel, ite_eq_right (fun h => hlt ((matchingOther_lt_iff u j).mpr h)),
              Bool.false_xor]
        · simp only [↓reduceIte]
          rw [BranchingProgram.Nodes.eval_eq_of_stepOf_sink Q.nodes w
            (hQsink (.sink false) false rfl)]
          dsimp only [matchingEvalSpec]
          rw [hseen, hb] at hdeg_step
          exact ⟨fun h => (by cases h), fun h => False.elim (hdeg_step.mp h.1)⟩
    | yFirst p acc =>
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.yFirst p acc) _ _ rfl)]
      let j : Fin (2 * m - 1) := matchingPairIdx p
      cases hyu : w (Sum.inr p.val.fst)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih _ (hr ▸ matchingRank_afterEdge_lt p.val.fst j acc true (by decide)) _ rfl,
          matchingEvalSpec_afterEdge]
        dsimp only [matchingEvalSpec]
        simp only [↓reduceIte, hyu, Bool.false_and, Bool.xor_false]
        refine and_congr_right fun h1 => and_congr_right fun _ => ?_
        rw [matchingRowParity_eq_false_of_degFrom_zero w p.val.fst (j.val + 1) h1, Bool.false_xor]
      · simp only [↓reduceIte]
        rw [ih _ (show matchingRank (.ySecond p acc) < r by
          rw [← hr]
          dsimp only [matchingRank]
          omega) (.ySecond p acc) rfl]
        simp only [matchingEvalSpec, hyu, Bool.true_and, Bool.xor_assoc]
    | ySecond p acc =>
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch Q.nodes w
        (hQbranch (.ySecond p acc) _ _ rfl)]
      let j : Fin (2 * m - 1) := matchingPairIdx p
      rw [ih _ (hr ▸ matchingRank_afterEdge_lt p.val.fst j _ true (by decide)) _ rfl,
        matchingEvalSpec_afterEdge]
      dsimp only [matchingEvalSpec]
      simp only [↓reduceIte]
      refine and_congr_right fun h1 => and_congr_right fun _ => ?_
      rw [matchingRowParity_eq_false_of_degFrom_zero w p.val.fst (j.val + 1) h1, Bool.false_xor]
      cases w (Sum.inr p.val.snd) <;> cases acc <;> simp

end MatchingEval

/-- Each undirected edge index `e` has at most two ordered scan-position preimages `(u, j)`. -/
private theorem card_matchingEdgeIdx_preimage_le_two (m' : ℕ)
    (e : Fin ((m' + 1) * (2 * (m' + 1) - 1))) :
    #{uj : Fin (2 * (m' + 1)) × Fin (2 * (m' + 1) - 1) |
      matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd)
        (matchingOther_ne uj.fst uj.snd) = e} ≤ 2 := by
  set S := univ.filter fun uj : Fin (2 * (m' + 1)) × Fin (2 * (m' + 1) - 1) =>
    matchingEdgeIdx uj.fst (matchingOther uj.fst uj.snd) (matchingOther_ne uj.fst uj.snd) = e
  by_cases hne : S.Nonempty
  · obtain ⟨⟨u₀, j₀⟩, h₀⟩ := hne
    have he0 := (Finset.mem_filter.mp h₀).2
    let v₀ := matchingOther u₀ j₀
    have hne_val : u₀.val ≠ v₀.val := Fin.val_ne_of_ne (matchingOther_ne u₀ j₀)
    let j₀' : Fin (2 * (m' + 1) - 1) :=
      if hlt : u₀.val < v₀.val then ⟨u₀.val, by omega⟩ else ⟨u₀.val - 1, by omega⟩
    have hoth0' : matchingOther v₀ j₀' = u₀ := by
      by_cases hlt : u₀.val < v₀.val
      · simp [j₀', hlt, matchingOther]
      · simp only [j₀', hlt, ↓reduceDIte, matchingOther]
        rw [dite_eq_right (by omega)]
        exact Fin.ext (Nat.sub_add_cancel (by omega))
    have hsub : S ⊆ {(u₀, j₀), (v₀, j₀')} := fun ⟨u, j⟩ huj => by
      have hpair := (matchingEdgeIdx_eq_iff (matchingOther_ne u j)
        (matchingOther_ne u₀ j₀)).mp ((Finset.mem_filter.mp huj).2.trans he0.symm)
      rcases hpair with ⟨rfl, hv⟩ | ⟨rfl, hv⟩
      · rw [matchingOther_injective u hv]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
          (Prod.ext rfl (matchingOther_injective v₀ (hv.trans hoth0'.symm))))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

/-! ### Main semantic read-`2` upper bound for `matchingIP m` -/

/-- **Linear-size, linear-time, all-input deterministic `IsSemanticReadK 2` upper bound for
`matchingIP m`**: scanning each vertex `u : Fin (2 * m)` in order and querying `y u, y v` only on
the first true edge `{v, u}` with `v < u` (short-circuiting on `y u = false`) ensures every edge
bit is queried `≤ 2` times and every vertex payload bit `Sum.inr i` is queried `≤ 1` time on
every input (accepting or rejecting). -/
theorem exists_semanticReadTwo_bp_matchingIP (m : ℕ) :
    ∃ Q : BranchingProgram (Fin (m * (2 * m - 1)) ⊕ Fin (2 * m)) Bool,
      Q.IsSemanticReadK 2 ∧
      (∀ w i, (Q.queryTrace w).count (Sum.inr i) ≤ 1) ∧
      Q.RunsInTime (4 * m ^ 2) ∧
      Q.size ≤ 12 * m * (2 * m - 1) + 2 ∧
      ∀ w, Q.eval w = matchingIP m w := by
  cases m with
  | zero =>
    refine ⟨BranchingProgram.const _ Bool false, fun _ i => i.elim Fin.elim0 Fin.elim0,
      fun _ i => i.elim0, fun _ => le_rfl, by decide, fun _ => by simp [matchingIP]⟩
  | succ m' =>
    have hm : 1 ≤ m' + 1 := Nat.succ_pos m'
    let : Fintype (MatchingNode (m' + 1)) := Fintype.ofEquiv _ (matchingNodeEquiv (m' + 1)).symm
    obtain ⟨Q, idx, hQstart, hQs, hQb⟩ := (matchingGraph hm).exists_branchingProgram_stepOf
    -- Size bound from `matchingNodeEquiv`.
    have hcard : Q.size = 12 * (m' + 1) * (2 * (m' + 1) - 1) + 2 := by
      rw [← Fintype.card_fin Q.size, Fintype.card_congr (idx.symm.trans (matchingNodeEquiv _))]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      rw [card_lt_pairs_fin, show 2 * (m' + 1) * (2 * (m' + 1) - 1) / 2 =
        (m' + 1) * (2 * (m' + 1) - 1) by
        rw [Nat.mul_assoc]
        exact Nat.mul_div_cancel_left _ two_pos]
      ring
    -- Payload-query bound (`≤ 1`) and all-input semantic read-`2` bound.
    have hy_le1 : ∀ w i, (Q.queryTrace w).count (Sum.inr i) ≤ 1 := fun w i => by
      have h := matchingGraph_y_count w hm Q idx (fun _ _ => hQs) (fun _ _ _ => hQb) i _
        (matchingGraph hm).start rfl ⟨fun a ha => absurd ha (Nat.not_lt_zero _), by simp⟩
      rw [BranchingProgram.queryTrace, hQstart]
      refine h.trans ?_
      dsimp only [matchingYBudget, matchingGraph]
      split_ifs <;> omega
    have hsem2 : Q.IsSemanticReadK 2 := by
      rw [BranchingProgram.isSemanticReadK_iff_count_queryTrace]
      intro w coord
      cases coord with
      | inl e =>
        have h := matchingGraph_edge_count w hm Q idx (fun _ _ => hQs) (fun _ _ _ => hQb) e
          _ (matchingGraph hm).start rfl
        have hle : (Q.queryTrace w).count (Sum.inl e) ≤ 2 := by
          rw [BranchingProgram.queryTrace, hQstart]
          exact h.trans ((Finset.card_le_card fun uj huj => by
            simp only [mem_filter, mem_univ, true_and] at huj ⊢
            exact huj.1).trans (card_matchingEdgeIdx_preimage_le_two m' e))
        convert hle
      | inr i => convert (hy_le1 w i).trans (by decide : 1 ≤ 2)
    -- Linear time bound from summing edge (`≤ 2`) and payload (`≤ 1`) query counts.
    have htime : Q.RunsInTime (4 * (m' + 1) ^ 2) := fun w => by
      rw [BranchingProgram.evalTime_eq_sum_count_queryTrace, Fintype.sum_sum_type]
      have hL : (∑ e : Fin ((m' + 1) * (2 * (m' + 1) - 1)),
          @List.count _ instBEqOfDecidableEq (Sum.inl e) (Q.queryTrace w)) ≤
          2 * ((m' + 1) * (2 * (m' + 1) - 1)) :=
        (Finset.sum_le_sum fun e _ => by
          convert (BranchingProgram.isSemanticReadK_iff_count_queryTrace 2 Q).mp
            hsem2 w (Sum.inl e)).trans (by simp [Nat.mul_comm])
      have hR : (∑ i : Fin (2 * (m' + 1)),
          @List.count _ instBEqOfDecidableEq (Sum.inr i) (Q.queryTrace w)) ≤ 2 * (m' + 1) :=
        (Finset.sum_le_sum fun i _ => by convert hy_le1 w i).trans (by simp)
      have hsq : 2 * ((m' + 1) * (2 * (m' + 1) - 1)) + 2 * (m' + 1) = 4 * (m' + 1) ^ 2 := by
        rw [show 2 * (m' + 1) - 1 = 2 * m' + 1 by omega]
        ring
      omega
    -- Evaluation correctness matching `matchingIP (m' + 1)`.
    refine ⟨Q, hsem2, hy_le1, htime, hcard.le, fun w => ?_⟩
    rw [Bool.eq_iff_iff, BranchingProgram.eval, hQstart,
      matchingGraph_eval w hm Q idx (fun _ _ => hQs) (fun _ _ _ => hQb) _ _ rfl]
    dsimp only [matchingEvalSpec, matchingGraph]
    simp only [Bool.false_eq_true, ↓reduceIte, lt_irrefl, Bool.false_xor]
    have htp0 : matchingTailParity w 0 = matchingTailParity w 1 := by
      rw [matchingTailParity_step w 0 (by omega),
        matchingRowParity_eq_false_of_ge w ⟨0, by omega⟩ le_rfl, Bool.false_xor]
    have hmip : matchingIP (m' + 1) w = true ↔
        (∀ u : Fin (2 * (m' + 1)), matchingDegAll w u = 1) ∧ matchingTailParity w 0 = true := by
      rw [matchingIP, Bool.and_eq_true, List.all_eq_true]
      simp only [List.mem_finRange, true_implies, beq_iff_eq]
      rfl
    rw [hmip, htp0, ← matchingDegAll_eq_degFrom]
    exact ⟨fun ⟨h0', hrest, htp⟩ => ⟨fun u =>
        if hu0 : u.val = 0 then (Fin.ext hu0 : u = ⟨0, by omega⟩) ▸ h0'
        else hrest u (by omega), htp⟩,
      fun ⟨hall, htp⟩ => ⟨hall ⟨0, by omega⟩, fun u _ => hall u, htp⟩⟩

end Cslib.BranchingPrograms
