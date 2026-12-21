/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Optimality
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Foundations.Data.List.TakeQuantifiers
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Internal relabel-to-front `discharge` engine and `3(n - 1)` relabeling bound

Implements the pure executable relabel-to-front primitives (`saturateNeg`, `moveToFront`,
`pushArc`, `discharge`, `refineLoop`) together with the inner discharge loop invariant
(`DischargeInv`), potential-drop telescoping against a `(2ε)`-optimal base flow, and per-vertex
work potentials (`uWork`, `dischargeRank`) shared by `Internal.Refine` and the Word-RAM specs.

## Implementation notes

* `DischargeStepPost` bundles the five step postconditions shared across push, cursor-advance, and
  relabel branches of `discharge` without introducing `let`-bindings in theorem statements.
* `relabelPi` and `initDischarge` name the repeated potential-update and initial discharge-state
  expressions used in both the pure invariant proofs and the Word-RAM specs.
* `curInv_update_succ` and `uWork_cur_succ` are shared between the saturating-push branch and the
  inadmissible-slot cursor-advance branch of `discharge_step_inv`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

/-! ### Helper sum lemmas and pseudoflow extensionality -/

section Helpers

theorem sum_ite_and_fin_left {n : ℕ} (a b x : Fin n) (c : ℤ) :
    (∑ p : Fin n, if p = a ∧ x = b then c else 0) = if x = b then c else 0 := by
  by_cases h : x = b
  · subst h
    simp only [and_true, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  · simp [h]

theorem sum_ite_and_fin_right {n : ℕ} (a b x : Fin n) (c : ℤ) :
    (∑ q : Fin n, if x = a ∧ q = b then c else 0) = if x = a then c else 0 := by
  by_cases h : x = a
  · subst h
    simp only [true_and, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
  · simp [h]

theorem pseudoflow_ext {n : ℕ} {M : CostNetwork (Fin n) ℤ} {a b : Pseudoflow M}
    (h : a.toFun = b.toFun) : a = b := by
  cases a
  cases b
  congr

end Helpers

/-! ### Executable `refine(ε)` subroutines -/

section CoreDefs

/-- Convert a zero-excess pseudoflow into a feasible `CostNetwork.Flow`. -/
@[expose] def pseudoflowToFlow {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f : Pseudoflow M)
    (h0 : ∀ v, f.excess v = 0) : M.Flow where
  toFun := f.toFun
  le_cap := f.le_cap
  balance_eq v := sub_eq_of_eq_add (sub_eq_zero.mp (h0 v)).symm

/-- Residual arc corresponding to slot `idx < 2 * n` leaving vertex `u`. -/
@[expose] def slotArc {n : ℕ} (u : Fin n) (idx : ℕ) (hidx : idx < 2 * n) : ResArc (Fin n) :=
  if h : idx < n then ⟨u, ⟨idx, h⟩, true⟩
  else ⟨u, ⟨idx - n, Nat.sub_lt_left_of_lt_add (not_lt.mp h) (Nat.two_mul n ▸ hidx)⟩, false⟩

/-- Saturate every negative-reduced-cost residual arc of `(f, π)` on `M`, yielding a `0`-optimal
pseudoflow. -/
@[expose] def saturateNeg {n : ℕ} (M : CostNetwork (Fin n) ℤ) (f : Pseudoflow M) (π : Fin n → ℤ) :
    Pseudoflow M where
  toFun u v :=
    let rc := reducedCost M π u v
    if rc < 0 then M.cap u v
    else if 0 < rc then 0
    else f.toFun u v
  le_cap u v := by
    dsimp only
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
    · exact f.le_cap u v

/-- Move vertex at index `pos` to the head of `ord`. -/
@[expose] def moveToFront {α : Type*} (ord : List α) (pos : ℕ) : List α :=
  match ord[pos]? with
  | none => ord
  | some u => u :: ord.take pos ++ ord.drop (pos + 1)

/-- Push `δ` units along residual arc `a` (updating `flow` while keeping capacities valid). -/
@[expose] def pushArc {n : ℕ} {M : CostNetwork (Fin n) ℤ} (f : Pseudoflow M) (a : ResArc (Fin n))
    (δ : ℕ) (hδ : δ ≤ f.resCap a) : Pseudoflow M where
  toFun x y :=
    if a.isFwd then
      if x = a.src ∧ y = a.dst then f.toFun x y + δ else f.toFun x y
    else
      if x = a.dst ∧ y = a.src then f.toFun x y - δ else f.toFun x y
  le_cap x y := by
    split_ifs with hf hxy hxy'
    · rcases hxy with ⟨rfl, rfl⟩
      simp only [Pseudoflow.resCap, hf, ↓reduceIte] at hδ
      exact (Nat.add_le_add_left hδ _).trans (Nat.add_sub_of_le (f.le_cap a.src a.dst)).le
    · exact f.le_cap x y
    · exact (Nat.sub_le _ _).trans (f.le_cap x y)
    · exact f.le_cap x y

/-- Decrease potential `π` at vertex `u` by `ε`. -/
abbrev relabelPi {n : ℕ} (π : Fin n → ℤ) (u : Fin n) (ε : ℕ) : Fin n → ℤ :=
  Function.update π u (π u - (ε : ℤ))

/-- Result of discharging a single active vertex `u` inside `refine(ε)`. -/
structure DischargeResult {n : ℕ} (M : CostNetwork (Fin n) ℤ) where
  /-- Updated pseudoflow after discharging `u`. -/
  flow : Pseudoflow M
  /-- Updated integer node potentials. -/
  pi : Fin n → ℤ
  /-- Updated current-arc cursors. -/
  cur : Fin n → ℕ
  /-- Updated per-vertex relabel counters. -/
  relCount : Fin n → ℕ
  /-- Updated nonsaturating push counter. -/
  nonsatPushes : ℕ
  /-- Whether vertex `u` was relabeled during this discharge call. -/
  didRelabel : Bool

/-- Initial discharge record extracted from a `RefineState` before discharging the active vertex. -/
abbrev initDischarge {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M) :
    DischargeResult M :=
  ⟨st.flow, st.pi, st.cur, st.relCount, st.nonsatPushes, false⟩

/-- Discharge loop on vertex `u` at scale `ε` with explicit fuel. -/
@[expose] def discharge {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (u : Fin n) :
    ℕ → DischargeResult M → DischargeResult M
  | 0, r => r
  | fuel + 1, r =>
    if 0 < r.flow.excess u then
      if hlt : r.cur u < 2 * n then
        let a := slotArc u (r.cur u) hlt
        let rcCap := r.flow.resCap a
        if 0 < rcCap ∧ resReducedCost M r.pi a < 0 then
          let exNat := (r.flow.excess u).toNat
          let δ := min exNat rcCap
          let f' := pushArc r.flow a δ (Nat.min_le_right _ _)
          let cur' := if δ = rcCap then Function.update r.cur u (r.cur u + 1) else r.cur
          let nsp' := if δ < rcCap then r.nonsatPushes + 1 else r.nonsatPushes
          discharge M ε u fuel ⟨f', r.pi, cur', r.relCount, nsp', r.didRelabel⟩
        else
          discharge M ε u fuel
            ⟨r.flow, r.pi, Function.update r.cur u (r.cur u + 1), r.relCount,
              r.nonsatPushes, r.didRelabel⟩
      else
        let pi' := relabelPi r.pi u ε
        let cur' := Function.update r.cur u 0
        let rels' := Function.update r.relCount u (r.relCount u + 1)
        discharge M ε u fuel ⟨r.flow, pi', cur', rels', r.nonsatPushes, true⟩
    else r

/-- Transition a `RefineState` after discharging the vertex at `st.pos`. -/
abbrev refineNext {n : ℕ} {M : CostNetwork (Fin n) ℤ} (st : RefineState M)
    (res : DischargeResult M) : RefineState M :=
  if res.didRelabel then
    ⟨res.flow, res.pi, res.cur, moveToFront st.ord st.pos, 1, res.relCount, res.nonsatPushes⟩
  else
    ⟨res.flow, res.pi, res.cur, st.ord, st.pos + 1, res.relCount, res.nonsatPushes⟩

/-- Outer relabel-to-front loop for one `refine(ε)` phase with explicit fuel. -/
@[expose] def refineLoop {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) :
    ℕ → RefineState M → RefineState M
  | 0, st => st
  | fuel + 1, st =>
    if st.pos < n then
      match st.ord[st.pos]? with
      | none => st
      | some u =>
        let innerFuel := (3 * n + 1) * (2 * n + 1) + 2
        let res := discharge M ε u innerFuel (initDischarge st)
        refineLoop M ε fuel (refineNext st res)
    else st

/-- Initial `RefineState` formed by saturating negative-reduced-cost arcs of `(f₀, π₀)`. -/
abbrev initRefineState {n : ℕ} (M : CostNetwork (Fin n) ℤ) (f₀ : Pseudoflow M)
    (π₀ : Fin n → ℤ) : RefineState M :=
  ⟨saturateNeg M f₀ π₀, π₀, fun _ => 0, List.finRange n, 0, fun _ => 0, 0⟩

end CoreDefs

/-! ### Saturation, excess, push, and order invariants -/

section BasicInvariants

variable {n : ℕ} {M : CostNetwork (Fin n) ℤ}

theorem saturateNeg_zero_optimal (M : CostNetwork (Fin n) ℤ) (f : Pseudoflow M) (π : Fin n → ℤ) :
    (saturateNeg M f π).IsEpsOptimal π 0 := by
  intro ⟨u, v, b⟩ ha
  cases b
  · simp only [Pseudoflow.resCap, Bool.false_eq_true, ↓reduceIte, saturateNeg] at ha
    rw [show (⟨u, v, false⟩ : ResArc (Fin n)) = flipArc ⟨v, u, true⟩ from rfl,
      resReducedCost_flipArc, neg_zero]
    split_ifs at ha with hlt hgt
    · exact neg_nonneg.mpr hlt.le
    · exact absurd ha (Nat.not_lt_zero _)
    · exact neg_nonneg.mpr (not_lt.mp hgt)
  · simp only [Pseudoflow.resCap, ↓reduceIte, saturateNeg] at ha
    rw [neg_zero]
    split_ifs at ha with hlt hgt
    · exact absurd (Nat.sub_self _ ▸ ha) (Nat.not_lt_zero _)
    · exact hgt.le
    · exact not_lt.mp hlt

private theorem pseudoflow_sum_excess_eq_zero (f₀ : M.Flow) (f : Pseudoflow M) :
    (∑ v : Fin n, f.excess v) = 0 := by
  unfold Pseudoflow.excess
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_balance_eq_zero_of_flow f₀, zero_add,
    Finset.sum_comm (f := fun v u => (f.toFun u v : ℤ)), sub_self]

theorem pseudoflow_excess_eq_zero_of_le_zero (f₀ : M.Flow) (f : Pseudoflow M)
    (hle : ∀ v, f.excess v ≤ 0) (v : Fin n) : f.excess v = 0 := by
  by_contra hne
  have hpos : 0 < ∑ x : Fin n, (-f.excess x) := Finset.sum_pos'
    (fun x _ => neg_nonneg.mpr (hle x))
    ⟨v, Finset.mem_univ v, neg_pos.mpr (lt_of_le_of_ne (hle v) hne)⟩
  rw [Finset.sum_neg_distrib, pseudoflow_sum_excess_eq_zero f₀ f, neg_zero] at hpos
  exact lt_irrefl 0 hpos

theorem pseudoflow_excess_pushArc (f : Pseudoflow M) {a : ResArc (Fin n)} (hne : a.src ≠ a.dst)
    (δ : ℕ) (hδ : δ ≤ f.resCap a) (x : Fin n) :
    (pushArc f a δ hδ).excess x =
      f.excess x - (if x = a.src then (δ : ℤ) else 0) + (if x = a.dst then (δ : ℤ) else 0) := by
  rcases a with ⟨u, v, b⟩
  dsimp only at hne ⊢
  cases b
  · have hle_f : δ ≤ f.toFun v u := by simpa [Pseudoflow.resCap] using hδ
    have hcoe (p q : Fin n) : ((pushArc f ⟨u, v, false⟩ δ hδ).toFun p q : ℤ) =
        (f.toFun p q : ℤ) - (if p = v ∧ q = u then (δ : ℤ) else 0) := by
      simp only [pushArc, Bool.false_eq_true, ↓reduceIte]
      split_ifs with h
      · exact Int.ofNat_sub (h.1 ▸ h.2 ▸ hle_f)
      · exact (sub_zero _).symm
    unfold Pseudoflow.excess
    simp only [hcoe, Finset.sum_sub_distrib, sum_ite_and_fin_left, sum_ite_and_fin_right]
    rw [← add_sub_assoc, sub_eq_add_neg _ (_ - _), neg_sub, ← add_sub_assoc, add_sub_right_comm,
      sub_right_comm]
  · have hcoe (p q : Fin n) : ((pushArc f ⟨u, v, true⟩ δ hδ).toFun p q : ℤ) =
        (f.toFun p q : ℤ) + (if p = u ∧ q = v then (δ : ℤ) else 0) := by
      simp only [pushArc, ↓reduceIte]
      split_ifs
      · exact Nat.cast_add _ _
      · exact (add_zero _).symm
    unfold Pseudoflow.excess
    simp only [hcoe, Finset.sum_add_distrib, sum_ite_and_fin_left, sum_ite_and_fin_right]
    rw [← add_assoc, ← sub_sub, add_sub_right_comm, add_sub_right_comm]

private theorem pushArc_resCap_pos_imp {f : Pseudoflow M} {a b : ResArc (Fin n)} {δ : ℕ}
    (hδ : δ ≤ f.resCap a) (hb : 0 < (pushArc f a δ hδ).resCap b) :
    0 < f.resCap b ∨ b = flipArc a := by
  rcases a with ⟨u, v, fa⟩
  rcases b with ⟨x, y, fb⟩
  cases fa <;> cases fb <;> simp only [Pseudoflow.resCap, pushArc, flipArc, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hb ⊢
  · split_ifs at hb
    · exact Or.inl (Nat.lt_of_lt_of_le hb (Nat.sub_le _ _))
    · exact Or.inl hb
  · split_ifs at hb with h
    · exact Or.inr (h.1 ▸ h.2 ▸ rfl)
    · exact Or.inl hb
  · split_ifs at hb with h
    · exact Or.inr (h.1 ▸ h.2 ▸ rfl)
    · exact Or.inl hb
  · split_ifs at hb
    · exact Or.inl (Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
        (Nat.lt_of_sub_pos hb)))
    · exact Or.inl hb

private theorem pushArc_resCap_self {f : Pseudoflow M} {a : ResArc (Fin n)} {δ : ℕ}
    (hδ : δ ≤ f.resCap a) : (pushArc f a δ hδ).resCap a = f.resCap a - δ := by
  rcases a with ⟨u, v, b⟩
  cases b
  · simp [Pseudoflow.resCap, pushArc]
  · simp only [Pseudoflow.resCap, pushArc, ↓reduceIte, and_self, Nat.sub_add_eq]

private theorem pushArc_preserves_epsOptimal {f : Pseudoflow M} {π : Fin n → ℤ} {ε : ℤ}
    (hε : 0 ≤ ε) (hopt : f.IsEpsOptimal π ε) {a : ResArc (Fin n)} (hadm : f.IsAdmissible π a)
    {δ : ℕ} (hδ : δ ≤ f.resCap a) : (pushArc f a δ hδ).IsEpsOptimal π ε := fun b hb =>
  (pushArc_resCap_pos_imp hδ hb).elim (hopt b) fun hfl => by
    rw [hfl, resReducedCost_flipArc]
    exact (neg_nonpos.mpr hε).trans (neg_nonneg.mpr hadm.2.le)

private theorem pushArc_preserves_not_admissible {f : Pseudoflow M} {π : Fin n → ℤ}
    {a b : ResArc (Fin n)} (hadm : f.IsAdmissible π a) {δ : ℕ} (hδ : δ ≤ f.resCap a)
    (hnb : ¬ f.IsAdmissible π b) : ¬ (pushArc f a δ hδ).IsAdmissible π b := fun ⟨hbcap, hbrc⟩ =>
  (pushArc_resCap_pos_imp hδ hbcap).elim (fun hfb => hnb ⟨hfb, hbrc⟩) fun hfl => by
    rw [hfl, resReducedCost_flipArc] at hbrc
    exact not_lt_of_gt (neg_pos.mpr hadm.2) hbrc

private theorem pushArc_preserves_admissibleOrdered {f : Pseudoflow M} {π : Fin n → ℤ}
    {ord : List (Fin n)} (hord : AdmissibleOrdered f π ord) {a : ResArc (Fin n)}
    (hadm : f.IsAdmissible π a) {δ : ℕ} (hδ : δ ≤ f.resCap a) :
    AdmissibleOrdered (pushArc f a δ hδ) π ord :=
  ⟨hord.nodup, hord.mem, fun b hb => (pushArc_resCap_pos_imp hδ hb.1).elim
    (fun hfb => hord.idxOf_lt b ⟨hfb, hb.2⟩) fun hfl => by
      have h1 := hb.2
      rw [hfl, resReducedCost_flipArc] at h1
      exact absurd h1 (not_lt_of_gt (neg_pos.mpr hadm.2))⟩

private theorem mem_slotArc_iff {u : Fin n} (a : ResArc (Fin n)) (hsrc : a.src = u) :
    ∃ (j : ℕ) (hj : j < 2 * n), slotArc u j hj = a := by
  rcases a with ⟨s, v, b⟩
  dsimp only at hsrc
  subst hsrc
  cases b
  · refine ⟨n + v.val, Nat.two_mul n ▸ Nat.add_lt_add_left v.isLt n, ?_⟩
    simp only [slotArc, dite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right n v.val)),
      Nat.add_sub_cancel_left, Fin.eta]
  · refine ⟨v.val, Nat.lt_of_lt_of_le v.isLt (Nat.le_mul_of_pos_left n (Nat.succ_pos 1)), ?_⟩
    simp only [slotArc, dite_eq_left v.isLt, Fin.eta]

theorem admissible_ne_endpoints {f : Pseudoflow M} {π : Fin n → ℤ} {ord : List (Fin n)}
    (hord : AdmissibleOrdered f π ord) {a : ResArc (Fin n)} (ha : f.IsAdmissible π a) :
    a.src ≠ a.dst := by
  intro heq
  have hlt := hord.idxOf_lt a ha
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

private theorem ord_length_eq {ord : List (Fin n)} (hnd : ord.Nodup) (hmem : ∀ v : Fin n, v ∈ ord) :
    ord.length = n :=
  (hnd.length_eq_card_of_forall_mem hmem).trans (Fintype.card_fin n)

theorem admissibleOrdered_length_eq {f : Pseudoflow M} {π : Fin n → ℤ} {ord : List (Fin n)}
    (hord : AdmissibleOrdered f π ord) : ord.length = n :=
  ord_length_eq hord.nodup hord.mem

theorem moveToFront_eq_cons {α : Type*} {ord : List α} {pos : ℕ} {u : α}
    (hget : ord[pos]? = some u) :
    moveToFront ord pos = u :: (ord.take pos ++ ord.drop (pos + 1)) := by
  simp [moveToFront, hget]

private theorem moveToFront_nodup_mem {ord : List (Fin n)} (hnd : ord.Nodup)
    (hmem : ∀ v : Fin n, v ∈ ord) {pos : ℕ} {u : Fin n} (hget : ord[pos]? = some u) :
    (moveToFront ord pos).Nodup ∧ (∀ v : Fin n, v ∈ moveToFront ord pos) := by
  rw [moveToFront_eq_cons hget]
  have hsplit := List.take_append_cons_drop hget
  rw [← hsplit] at hnd
  obtain ⟨hnd_take, hnd_cons, hdisj⟩ := List.nodup_append.mp hnd
  obtain ⟨hu_not_drop, hnd_drop⟩ := List.nodup_cons.mp hnd_cons
  refine ⟨List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hnd_take, hnd_drop, fun a ha b hb =>
      hdisj a ha b (List.mem_cons_of_mem u hb)⟩⟩, fun v => ?_⟩
  · intro hm
    rcases List.mem_append.mp hm with htake | hdrop
    · exact hdisj u htake u List.mem_cons_self rfl
    · exact hu_not_drop hdrop
  · have hv := hmem v
    rw [← hsplit, List.mem_append, List.mem_cons] at hv
    simp only [List.mem_cons, List.mem_append]
    tauto

private theorem idxOf_eq_of_getElem?_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {i : ℕ} {x : α} (hg : l[i]? = some x) : l.idxOf x = i := by
  obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hg
  exact hnd.idxOf_getElem i hlt

private theorem moveToFront_idxOf_lt {ord : List (Fin n)} {pos : ℕ} {u : Fin n}
    (hget : ord[pos]? = some u) {x y : Fin n} (hx : x ≠ u) (hy : y ≠ u)
    (hlt : ord.idxOf x < ord.idxOf y) :
    (moveToFront ord pos).idxOf x < (moveToFront ord pos).idxOf y := by
  rw [moveToFront_eq_cons hget]
  have hsplit := List.take_append_cons_drop hget
  set A := ord.take pos
  set B := ord.drop (pos + 1)
  rw [← hsplit] at hlt
  rw [List.idxOf_cons_ne _ hx.symm, List.idxOf_cons_ne _ hy.symm]
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · rw [List.idxOf_append_of_mem hxA, List.idxOf_append_of_mem hyA] at hlt ⊢
    exact Nat.succ_lt_succ hlt
  · rw [List.idxOf_append_of_mem hxA, List.idxOf_append_of_notMem hyA]
    exact Nat.succ_lt_succ ((List.idxOf_lt_length_iff.mpr hxA).trans_le (Nat.le_add_right _ _))
  · rw [List.idxOf_append_of_notMem hxA, List.idxOf_append_of_mem hyA] at hlt
    exact absurd hlt (Nat.not_lt_of_ge ((List.idxOf_lt_length_iff.mpr hyA).le.trans
      (Nat.le_add_right _ _)))
  · rw [List.idxOf_append_of_notMem hxA, List.idxOf_append_of_notMem hyA] at hlt ⊢
    rw [List.idxOf_cons_ne _ hx.symm, List.idxOf_cons_ne _ hy.symm] at hlt
    exact Nat.succ_lt_succ (Nat.add_lt_add_left (Nat.lt_of_succ_lt_succ
      (Nat.lt_of_add_lt_add_left (by simpa only [Nat.add_succ] using hlt))) _)

private theorem relabel_preserves_invariants {ε : ℕ} {f : Pseudoflow M} {π : Fin n → ℤ}
    {ord : List (Fin n)} {pos : ℕ} {u : Fin n}
    (hopt : f.IsEpsOptimal π (ε : ℤ)) (hord : AdmissibleOrdered f π ord)
    (hget : ord[pos]? = some u)
    (hno_out : ∀ a : ResArc (Fin n), a.src = u → 0 < f.resCap a → 0 ≤ resReducedCost M π a) :
    f.IsEpsOptimal (relabelPi π u ε) (ε : ℤ) ∧
      AdmissibleOrdered f (relabelPi π u ε) (moveToFront ord pos) ∧
      ∀ a : ResArc (Fin n), a.src ≠ u → ¬ f.IsAdmissible π a →
        ¬ f.IsAdmissible (relabelPi π u ε) a := by
  have hrc (a : ResArc (Fin n)) : resReducedCost M (relabelPi π u ε) a =
      resReducedCost M π a - (if a.src = u then (ε : ℤ) else 0) +
        (if a.dst = u then (ε : ℤ) else 0) := by
    unfold resReducedCost relabelPi
    by_cases hs : a.src = u <;> by_cases hd : a.dst = u
    · simp only [hs, hd, ↓reduceIte, Function.update_self]
      rw [← add_sub_assoc, sub_sub_sub_cancel_right, sub_add_cancel]
    · simp only [hs, hd, ↓reduceIte, Function.update_self, Function.update_of_ne hd]
      rw [← add_sub_assoc, sub_right_comm, add_zero]
    · simp only [hs, hd, ↓reduceIte, Function.update_self, Function.update_of_ne hs]
      rw [sub_zero, sub_eq_add_neg _ (π u - _), neg_sub, ← add_sub_assoc, add_sub_right_comm]
    · simp only [hs, hd, ↓reduceIte, Function.update_of_ne hs, Function.update_of_ne hd,
        sub_zero, add_zero]
  have hopt' : f.IsEpsOptimal (relabelPi π u ε) (ε : ℤ) := fun a ha => by
    rw [hrc a]
    by_cases hs : a.src = u <;> by_cases hd : a.dst = u <;> simp only [hs, hd, ↓reduceIte,
      sub_add_cancel, add_zero, sub_zero]
    · exact hopt a ha
    · exact zero_sub (ε : ℤ) ▸ sub_le_sub_right (hno_out a hs ha) (ε : ℤ)
    · exact (hopt a ha).trans (le_add_of_nonneg_right (Int.natCast_nonneg ε))
    · exact hopt a ha
  obtain ⟨hnd', hmem'⟩ := moveToFront_nodup_mem hord.nodup hord.mem hget
  refine ⟨hopt', ⟨hnd', hmem', fun a ⟨hacap, harc⟩ => ?_⟩, fun a hne hna ⟨hacap, harc⟩ => ?_⟩
  · rw [hrc a] at harc
    by_cases hd : a.dst = u
    · by_cases hs : a.src = u
      · simp only [hs, hd, ↓reduceIte, sub_add_cancel] at harc
        exact absurd harc (not_lt_of_ge (hno_out a hs hacap))
      · simp only [hs, hd, ↓reduceIte, sub_zero] at harc
        exact absurd harc (not_lt_of_ge (neg_add_cancel (ε : ℤ) ▸
          Int.add_le_add_right (hopt a hacap) (ε : ℤ)))
    · by_cases hs : a.src = u
      · rw [moveToFront_eq_cons hget, hs, List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hd)]
        exact Nat.zero_lt_succ _
      · simp only [hs, hd, ↓reduceIte, sub_zero, add_zero] at harc
        exact moveToFront_idxOf_lt hget hs hd (hord.idxOf_lt a ⟨hacap, harc⟩)
  · rw [hrc a] at harc
    by_cases hd : a.dst = u
    · simp only [hne, hd, ↓reduceIte, sub_zero] at harc
      exact not_lt_of_ge (neg_add_cancel (ε : ℤ) ▸ Int.add_le_add_right (hopt a hacap) (ε : ℤ)) harc
    · simp only [hne, hd, ↓reduceIte, sub_zero, add_zero] at harc
      exact hna ⟨hacap, harc⟩

end BasicInvariants

/-! ### Deficit-path telescoping and sharp `3(n - 1)` relabeling bound -/

section Telescoping

variable {n : ℕ} {M : CostNetwork (Fin n) ℤ}

private theorem int_step_cancel {m a b a0 b0 c d : ℤ}
    (h1 : c ≤ m + a - b) (h2 : -d ≤ -m + b0 - a0) : (a0 - a) - (b0 - b) ≤ d - c := by omega

private theorem exists_deficit_path {f₀ : M.Flow} {f : Pseudoflow M} {u : Fin n}
    (hpos : 0 < f.excess u) :
    ∃ w : Fin n, f.excess w < 0 ∧ Relation.ReflTransGen (flowDiffRel f₀.toFun f.toFun) u w := by
  classical
  by_contra hnone
  push Not at hnone
  let S : Finset (Fin n) := Finset.univ.filter fun z =>
    Relation.ReflTransGen (flowDiffRel f₀.toFun f.toFun) u z
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Relation.ReflTransGen.refl⟩
  have hsum_pos : 0 < ∑ x ∈ S, f.excess x :=
    Finset.sum_pos'
      (fun x hx => not_lt.mp fun hlt => hnone x hlt (Finset.mem_filter.mp hx).2) ⟨u, huS, hpos⟩
  have hex_diff (x : Fin n) : f.excess x = ∑ y : Fin n,
      (((f.toFun y x : ℤ) - (f₀ y x : ℤ)) - ((f.toFun x y : ℤ) - (f₀ x y : ℤ))) := by
    unfold Pseudoflow.excess
    rw [← f₀.balance_eq x]
    simp only [Finset.sum_sub_distrib]
    rw [sub_eq_add_neg (_ - _) (_ - _), neg_sub, ← add_sub_assoc, sub_add_eq_add_sub,
      sub_add_eq_add_sub (∑ y : Fin n, (f.toFun y x : ℤ)),
      add_comm (∑ y : Fin n, (f.toFun y x : ℤ))]
  have hcut : (∑ x ∈ S, f.excess x) =
      ∑ x ∈ S, ∑ y ∈ Finset.univ \ S,
        (((f.toFun y x : ℤ) - (f₀ y x : ℤ)) - ((f.toFun x y : ℤ) - (f₀ x y : ℤ))) := by
    rw [Finset.sum_congr rfl fun x _ => hex_diff x]
    exact sum_sdiff_antisymm S (fun x y => (f.toFun y x : ℤ) - (f₀ y x : ℤ))
  have hnonpos : (∑ x ∈ S, ∑ y ∈ Finset.univ \ S,
      (((f.toFun y x : ℤ) - (f₀ y x : ℤ)) - ((f.toFun x y : ℤ) - (f₀ x y : ℤ)))) ≤ 0 :=
    Finset.sum_nonpos fun x hx => Finset.sum_nonpos fun y hy => by
      have hnot := not_or.mp fun hxy : flowDiffRel f₀.toFun f.toFun x y =>
        (Finset.mem_sdiff.mp hy).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hx).2.tail hxy⟩)
      exact sub_nonpos.mpr ((sub_nonpos.mpr (Int.ofNat_le.mpr (not_lt.mp hnot.2))).trans
        (sub_nonneg.mpr (Int.ofNat_le.mpr (not_lt.mp hnot.1))))
  exact not_lt_of_ge (hcut ▸ hnonpos) hsum_pos

private theorem step_potential_diff_le {ε : ℕ} {f₀ : M.Flow} {π₀ : Fin n → ℤ}
    (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) {f : Pseudoflow M} {π : Fin n → ℤ}
    {x y : Fin n} (hrel : flowDiffRel f₀.toFun f.toFun x y) {c : ℤ}
    (hstep : ∀ a : ResArc (Fin n), a.src = x → a.dst = y → 0 < f.resCap a →
      c ≤ resReducedCost M π a) :
    (π₀ x - π x) - (π₀ y - π y) ≤ 2 * (ε : ℤ) - c := by
  rcases hrel with hlt | hlt
  · have h1 := hstep ⟨x, y, true⟩ rfl rfl (Nat.sub_pos_of_lt (hlt.trans_le (f₀.le_cap x y)))
    have h2 := hopt₀ ⟨y, x, false⟩ (Nat.zero_lt_of_lt hlt)
    simp only [resReducedCost, CostNetwork.resCost, ↓reduceIte, Bool.false_eq_true] at h1 h2
    exact int_step_cancel h1 h2
  · have h1 := hstep ⟨x, y, false⟩ rfl rfl (Nat.zero_lt_of_lt hlt)
    have h2 := hopt₀ ⟨y, x, true⟩ (Nat.sub_pos_of_lt (hlt.trans_le (f.le_cap y x)))
    simp only [resReducedCost, CostNetwork.resCost, ↓reduceIte, Bool.false_eq_true] at h1 h2
    exact int_step_cancel (m := -M.cost y x) h1 (by simpa only [neg_neg] using h2)

private theorem path_potential_telescope {ε : ℕ} {f₀ : M.Flow} {π₀ : Fin n → ℤ}
    (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) {f : Pseudoflow M} {π : Fin n → ℤ}
    (hopt : f.IsEpsOptimal π (ε : ℤ)) :
    ∀ (p : List (Fin n)) (x y : Fin n),
      p.head? = some x → p.getLast? = some y →
      (∀ e ∈ p.consecutivePairs, flowDiffRel f₀.toFun f.toFun e.fst e.snd) →
      (π₀ x - π x) - (π₀ y - π y) ≤ ((p.length - 1 : ℕ) : ℤ) * (3 * (ε : ℤ))
  | [], _, _, hh, _, _ => by simp at hh
  | [z], x, y, hh, hl, _ => by
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hh hl
    subst hh hl
    simp
  | z :: w :: qs, x, y, hh, hl, harcs => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    obtain rfl : z = x := hh
    have hlast' : (w :: qs).getLast? = some y := by simpa [List.getLast?_cons_cons] using hl
    have h1 := step_potential_diff_le hopt₀ (harcs (z, w) (by simp))
      (fun a _ _ ha => hopt a ha)
    have ih := path_potential_telescope hopt₀ hopt (w :: qs) w y rfl hlast'
      fun e he => harcs e (List.mem_cons_of_mem _ he)
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ (3 * (ε : ℤ))]
    have h2 : 2 * (ε : ℤ) - -(ε : ℤ) = 3 * (ε : ℤ) := by
      rw [sub_neg_eq_add, show (3 : ℤ) = 2 + 1 from rfl, add_mul, one_mul]
    rw [h2] at h1
    exact sub_add_sub_cancel (π₀ z - π z) (π₀ w - π w) (π₀ y - π y) ▸ add_le_add h1 ih

/-- Sharp first-arc path telescoping bound: right before relabeling active vertex `u`,
`π₀ u - π u + ε ≤ 3 * (n - 1) * ε`. -/
private theorem relabel_potential_drop_le {ε : ℕ} {f₀ : M.Flow} {π₀ : Fin n → ℤ}
    (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) {f : Pseudoflow M} {π : Fin n → ℤ}
    (hopt : f.IsEpsOptimal π (ε : ℤ)) (hdef : ∀ w, f.excess w < 0 → π w = π₀ w)
    {u : Fin n} (hpos : 0 < f.excess u)
    (hno_out : ∀ a : ResArc (Fin n), a.src = u → 0 < f.resCap a → 0 ≤ resReducedCost M π a) :
    π₀ u - π u + (ε : ℤ) ≤ (3 * (n - 1) : ℕ) * (ε : ℤ) := by
  obtain ⟨w, hw_neg, hreach⟩ := exists_deficit_path (f₀ := f₀) hpos
  obtain ⟨p, hnd, hh, hl, harcs⟩ := exists_nodup_list_of_reflTransGen hreach
  have huw : u ≠ w := fun heq => not_lt_of_gt hpos (heq ▸ hw_neg)
  have hlen : p.length ≤ n := by
    simpa [Fintype.card_fin] using hnd.length_le_card
  cases p with
  | nil => simp at hh
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    obtain rfl : a = u := hh
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      exact absurd hl huw
    | cons v₁ qs =>
      have hlast' : (v₁ :: qs).getLast? = some w := by simpa [List.getLast?_cons_cons] using hl
      have hfirst := step_potential_diff_le hopt₀ (harcs (a, v₁) (by simp))
        (fun arc hs _ hcap => hno_out arc hs hcap)
      have htail := path_potential_telescope hopt₀ hopt (v₁ :: qs) v₁ w rfl hlast'
        fun e he => harcs e (List.mem_cons_of_mem _ he)
      rw [hdef w hw_neg, sub_self, sub_zero] at htail
      rw [sub_zero] at hfirst
      simp only [List.length_cons, Nat.add_sub_cancel] at htail hlen
      have h1 : π₀ a - π a + (ε : ℤ) ≤ ((qs.length + 1 : ℕ) : ℤ) * (3 * (ε : ℤ)) := by
        have hsum := Int.add_le_add_right (sub_add_cancel (π₀ a - π a) (π₀ v₁ - π v₁) ▸
          add_le_add hfirst htail) (ε : ℤ)
        have hrhs : 2 * (ε : ℤ) + (qs.length : ℤ) * (3 * (ε : ℤ)) + (ε : ℤ) =
            ((qs.length + 1 : ℕ) : ℤ) * (3 * (ε : ℤ)) := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_right_comm,
            show (3 : ℤ) * (ε : ℤ) = 2 * (ε : ℤ) + (ε : ℤ) by
              rw [show (3 : ℤ) = 2 + 1 from rfl, add_mul, one_mul], add_comm]
        exact hrhs ▸ hsum
      have h2 := Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr (Nat.le_sub_of_add_le hlen))
        (Int.mul_nonneg (Int.natCast_nonneg 3) (Int.natCast_nonneg ε))
      have h3 : ((n - 1 : ℕ) : ℤ) * (3 * (ε : ℤ)) = (3 * (n - 1) : ℕ) * (ε : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, mul_comm ((n - 1 : ℕ) : ℤ) 3]
      exact (h1.trans h2).trans h3.le

end Telescoping

/-! ### `DischargeInv`, `discharge` step invariants, and termination -/

section DischargeInvariants

/-- Loop invariant maintained across every push, cursor advance, and relabel inside `discharge`. -/
structure DischargeInv {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : M.Flow)
    (π₀ : Fin n → ℤ) (ord₀ : List (Fin n)) (pos₀ : ℕ) (u : Fin n)
    (rel₀ : Fin n → ℕ) (nsp₀ : ℕ) (r : DischargeResult M) : Prop where
  /-- Current pseudoflow and potentials are `ε`-optimal. -/
  epsOpt : r.flow.IsEpsOptimal r.pi (ε : ℤ)
  /-- Admissible arcs respect the current vertex ordering. -/
  ordOk : AdmissibleOrdered r.flow r.pi (if r.didRelabel then moveToFront ord₀ pos₀ else ord₀)
  /-- If `u` has not been relabeled yet, every vertex strictly before `pos₀` remains inactive. -/
  prefixInact : r.didRelabel = false →
    ∀ i < pos₀, ∀ x, ord₀[i]? = some x → r.flow.excess x ≤ 0
  /-- Every vertex cursor lies in `[0, 2 * n]`. -/
  curLe : ∀ x, r.cur x ≤ 2 * n
  /-- No residual arc before cursor `r.cur x` is admissible. -/
  curInv : ∀ x j (_hj : j < r.cur x) (hj2 : j < 2 * n),
    ¬ r.flow.IsAdmissible r.pi (slotArc x j hj2)
  /-- Vertices with negative excess retain their phase-start potential `π₀`. -/
  deficitEq : ∀ w, r.flow.excess w < 0 → r.pi w = π₀ w
  /-- Each vertex potential equals `π₀ v - relCount v * ε`. -/
  piTrack : ∀ v, r.pi v = π₀ v - (r.relCount v : ℤ) * (ε : ℤ)
  /-- Every vertex is relabeled at most `3 * (n - 1)` times per phase. -/
  relBound : ∀ v, r.relCount v ≤ 3 * (n - 1)
  /-- Relabel counts of vertices other than `u` are untouched during `discharge u`. -/
  relOther : ∀ v, v ≠ u → r.relCount v = rel₀ v
  /-- Relabel count of `u` never decreases. -/
  relMono : rel₀ u ≤ r.relCount u
  /-- If `didRelabel = true`, then `u` was relabeled at least once. -/
  relIf : r.didRelabel = true → rel₀ u + 1 ≤ r.relCount u
  /-- If `didRelabel = false`, then `u`'s relabel count is unchanged. -/
  relNot : r.didRelabel = false → r.relCount u = rel₀ u
  /-- At most one nonsaturating push occurs per discharge, ending active status of `u`. -/
  nspBound : r.nonsatPushes ≤ nsp₀ + (if r.flow.excess u ≤ 0 then 1 else 0)

/-- Remaining per-vertex relabel-and-scan work potential for `u`. -/
@[expose] def uWork {n : ℕ} {M : CostNetwork (Fin n) ℤ} (u : Fin n)
    (r : DischargeResult M) : ℕ :=
  (3 * (n - 1) - r.relCount u) * (2 * n + 1) + (2 * n - r.cur u)

/-- Strict termination measure for `discharge` on vertex `u`. -/
@[expose] def dischargeRank {n : ℕ} {M : CostNetwork (Fin n) ℤ} (u : Fin n)
    (r : DischargeResult M) : ℕ :=
  uWork u r + (if 0 < r.flow.excess u then 1 else 0)

/-- Bundled postcondition for one step `r₁ = discharge M ε u 1 r` of an active vertex `u`. -/
structure DischargeStepPost {n : ℕ} (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (f₀ : M.Flow)
    (π₀ : Fin n → ℤ) (ord₀ : List (Fin n)) (pos₀ : ℕ) (u : Fin n)
    (rel₀ : Fin n → ℕ) (nsp₀ : ℕ) (r r₁ : DischargeResult M) : Prop where
  /-- `DischargeInv` is preserved. -/
  inv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r₁
  /-- `dischargeRank` strictly decreases. -/
  rank_lt : dischargeRank u r₁ < dischargeRank u r
  /-- Either `u` becomes inactive or `uWork u` drops by at least `1`. -/
  drop_or_done : r₁.flow.excess u ≤ 0 ∨ uWork u r₁ + 1 ≤ uWork u r
  /-- `uWork u` is nonincreasing. -/
  uWork_le : uWork u r₁ ≤ uWork u r
  /-- Cursors of vertices other than `u` are unchanged. -/
  cur_other : ∀ v, v ≠ u → r₁.cur v = r.cur v

variable {n : ℕ}

theorem discharge_of_not_pos (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (u : Fin n)
    (r : DischargeResult M) (h : ¬ 0 < r.flow.excess u) :
    ∀ fuel, discharge M ε u fuel r = r
  | 0 => rfl
  | fuel + 1 => by simp [discharge, h]

theorem discharge_succ_eq (M : CostNetwork (Fin n) ℤ) (ε : ℕ) (u : Fin n)
    (fuel : ℕ) (r : DischargeResult M) :
    discharge M ε u (fuel + 1) r = discharge M ε u fuel (discharge M ε u 1 r) := by
  conv_lhs => unfold discharge
  conv_rhs =>
    rhs
    unfold discharge
  by_cases hact : 0 < r.flow.excess u
  · simp only [hact, ↓reduceIte]
    by_cases hlt : r.cur u < 2 * n
    · simp only [hlt, ↓reduceDIte]
      split_ifs <;> rfl
    · simp only [hlt, ↓reduceDIte]
      rfl
  · simp only [hact, ↓reduceIte]
    exact (discharge_of_not_pos M ε u r hact fuel).symm

private theorem curLe_update {cur : Fin n → ℕ} {u : Fin n} {val : ℕ}
    (hcur : ∀ x, cur x ≤ 2 * n) (hval : val ≤ 2 * n) (x : Fin n) :
    Function.update cur u val x ≤ 2 * n := by
  by_cases hxu : x = u
  · subst hxu
    simpa using hval
  · simp [Function.update_of_ne hxu, hcur x]

private theorem curInv_update_succ {M : CostNetwork (Fin n) ℤ} {f : Pseudoflow M} {π : Fin n → ℤ}
    {cur : Fin n → ℕ} {u : Fin n}
    (hcur : ∀ x j (_hj : j < cur x) (hj2 : j < 2 * n), ¬ f.IsAdmissible π (slotArc x j hj2))
    (hlt : cur u < 2 * n) (hnot_u : ¬ f.IsAdmissible π (slotArc u (cur u) hlt))
    (x : Fin n) (j : ℕ) (hj : j < Function.update cur u (cur u + 1) x) (hj2 : j < 2 * n) :
    ¬ f.IsAdmissible π (slotArc x j hj2) := by
  by_cases hxu : x = u
  · subst hxu
    simp only [Function.update_self] at hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
    · exact hcur x j hj' hj2
    · exact hnot_u
  · simp only [Function.update_of_ne hxu] at hj
    exact hcur x j hj hj2

private theorem pushArc_excess_other_ge {M : CostNetwork (Fin n) ℤ} (f : Pseudoflow M)
    {a : ResArc (Fin n)} {u : Fin n} (ha_src : a.src = u) (hne : a.src ≠ a.dst)
    (δ : ℕ) (hδ : δ ≤ f.resCap a) {x : Fin n} (hxu : x ≠ u) :
    f.excess x ≤ (pushArc f a δ hδ).excess x := by
  rw [pseudoflow_excess_pushArc f hne δ hδ x, ite_eq_right (ha_src.symm ▸ hxu), sub_zero]
  split_ifs
  · exact le_add_of_nonneg_right (Int.natCast_nonneg δ)
  · rw [add_zero]

private theorem uWork_cur_succ {M : CostNetwork (Fin n) ℤ} (r : DischargeResult M) {u : Fin n}
    (hlt : r.cur u < 2 * n) (f' : Pseudoflow M) (nsp' : ℕ) :
    uWork u ⟨f', r.pi, Function.update r.cur u (r.cur u + 1), r.relCount, nsp', r.didRelabel⟩ + 1 =
      uWork u r := by
  simp only [uWork, Function.update_self]
  rw [Nat.add_assoc, Nat.sub_succ (2 * n)]
  exact congrArg _ (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hlt))

private theorem no_admissible_out_of_cur_eq {M : CostNetwork (Fin n) ℤ} {f : Pseudoflow M}
    {π : Fin n → ℤ} {cur : Fin n → ℕ} {u : Fin n} (hcur_eq : cur u = 2 * n)
    (hcurInv : ∀ x j (_hj : j < cur x) (hj2 : j < 2 * n), ¬ f.IsAdmissible π (slotArc x j hj2))
    (a : ResArc (Fin n)) (hs : a.src = u) (hcap : 0 < f.resCap a) :
    0 ≤ resReducedCost M π a := by
  obtain ⟨j, hj, hslot⟩ := mem_slotArc_iff a hs
  exact not_lt.mp fun hlt0 => hcurInv u j (hcur_eq ▸ hj) hj (hslot.symm ▸ ⟨hcap, hlt0⟩)

private theorem uWork_relabel_succ {M : CostNetwork (Fin n) ℤ} {ε : ℕ} (r : DischargeResult M)
    {u : Fin n} (hcur_eq : r.cur u = 2 * n) (hrel_lt : r.relCount u + 1 ≤ 3 * (n - 1)) :
    uWork u ⟨r.flow, relabelPi r.pi u ε, Function.update r.cur u 0,
      Function.update r.relCount u (r.relCount u + 1), r.nonsatPushes, true⟩ + 1 =
      uWork u r := by
  simp only [uWork, Function.update_self, hcur_eq, Nat.sub_self, Nat.sub_zero, add_zero]
  have hsub : 3 * (n - 1) - r.relCount u = (3 * (n - 1) - (r.relCount u + 1)) + 1 := by
    rw [Nat.sub_succ]
    exact (Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt (Nat.lt_of_succ_le hrel_lt))).symm
  rw [hsub, Nat.add_mul, one_mul, Nat.add_assoc]

section StepProofs

variable {M : CostNetwork (Fin n) ℤ} {ε : ℕ} {f₀ : M.Flow} {π₀ : Fin n → ℤ}
variable {ord₀ : List (Fin n)} {pos₀ : ℕ} {u : Fin n} {rel₀ : Fin n → ℕ} {nsp₀ : ℕ}

private theorem pushArc_preserves_prefixInact {r : DischargeResult M}
    (hget : ord₀[pos₀]? = some u)
    (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r)
    {a : ResArc (Fin n)} (ha_src : a.src = u) (ha_adm : r.flow.IsAdmissible r.pi a)
    (hne_end : a.src ≠ a.dst) {δ : ℕ} (hδ : δ ≤ r.flow.resCap a)
    (hrel : r.didRelabel = false) {i : ℕ} (hi : i < pos₀) {x : Fin n} (hgx : ord₀[i]? = some x) :
    (pushArc r.flow a δ hδ).excess x ≤ 0 := by
  have hord_raw : AdmissibleOrdered r.flow r.pi ord₀ := by
    simpa only [hrel, Bool.false_eq_true, ↓reduceIte] using hinv.ordOk
  have hord_u := idxOf_eq_of_getElem?_nodup hord_raw.nodup hget
  have hord_x := idxOf_eq_of_getElem?_nodup hord_raw.nodup hgx
  have hxa_dst : x ≠ a.dst := fun heq => by
    have hlt := hord_raw.idxOf_lt a ha_adm
    rw [ha_src, ← heq, hord_u, hord_x] at hlt
    exact Nat.not_lt_of_ge hi.le hlt
  have hxs : x ≠ a.src :=
    ha_src.symm ▸ fun heq => Nat.ne_of_lt hi (hord_x.symm.trans (heq ▸ hord_u))
  have hsame := pseudoflow_excess_pushArc r.flow hne_end δ hδ x
  rw [ite_eq_right hxs, ite_eq_right hxa_dst, sub_zero, add_zero] at hsame
  exact hsame.symm ▸ hinv.prefixInact hrel i hi x hgx

private theorem pushArc_preserves_curInv {r : DischargeResult M}
    (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r)
    (hlt : r.cur u < 2 * n)
    (ha_adm : r.flow.IsAdmissible r.pi (slotArc u (r.cur u) hlt))
    {δ : ℕ} (hδ : δ ≤ r.flow.resCap (slotArc u (r.cur u) hlt))
    (x : Fin n) (j : ℕ)
    (hj : j < (if δ = r.flow.resCap (slotArc u (r.cur u) hlt)
      then Function.update r.cur u (r.cur u + 1) else r.cur) x)
    (hj2 : j < 2 * n) :
    ¬ (pushArc r.flow (slotArc u (r.cur u) hlt) δ hδ).IsAdmissible r.pi (slotArc x j hj2) := by
  have hprev (y : Fin n) (k : ℕ) (hk : k < r.cur y) (hk2 : k < 2 * n) :=
    pushArc_preserves_not_admissible ha_adm hδ (hinv.curInv y k hk hk2)
  split_ifs at hj with hsat
  · refine curInv_update_succ hprev hlt (fun ⟨hcap', _⟩ => ?_) x j hj hj2
    rw [pushArc_resCap_self, hsat, Nat.sub_self] at hcap'
    exact Nat.not_lt_zero _ hcap'
  · exact hprev x j hj hj2

private theorem discharge_push_step_inv (hget : ord₀[pos₀]? = some u)
    (r : DischargeResult M) (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r)
    (hact : 0 < r.flow.excess u) (hlt : r.cur u < 2 * n)
    (hadm : 0 < r.flow.resCap (slotArc u (r.cur u) hlt) ∧
      resReducedCost M r.pi (slotArc u (r.cur u) hlt) < 0) :
    DischargeStepPost M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r (discharge M ε u 1 r) := by
  set a := slotArc u (r.cur u) hlt
  set rcCap := r.flow.resCap a
  have hne_end : a.src ≠ a.dst := admissible_ne_endpoints hinv.ordOk hadm
  have ha_src : a.src = u := by
    simp only [a, slotArc]
    split_ifs <;> rfl
  set exNat := (r.flow.excess u).toNat
  set δ := min exNat rcCap
  set f' := pushArc r.flow a δ (Nat.min_le_right _ _)
  set cur' := if δ = rcCap then Function.update r.cur u (r.cur u + 1) else r.cur
  set nsp' := if δ < rcCap then r.nonsatPushes + 1 else r.nonsatPushes
  have hex_u : f'.excess u = r.flow.excess u - (δ : ℤ) := by
    simpa only [ha_src, ha_src ▸ hne_end, ↓reduceIte, add_zero] using
      pseudoflow_excess_pushArc r.flow hne_end δ (Nat.min_le_right _ _) u
  have hex_u_nonneg : 0 ≤ f'.excess u := hex_u.symm ▸ sub_nonneg.mpr
    ((Int.ofNat_le.mpr (Nat.min_le_left exNat rcCap)).trans (Int.toNat_of_nonneg hact.le).le)
  have hex_u_zero (h : δ < rcCap) : f'.excess u = 0 := by
    rw [hex_u, show δ = exNat from Nat.min_eq_left (Nat.le_of_not_gt fun hgt =>
      Nat.ne_of_lt h (Nat.min_eq_right hgt.le)), Int.toNat_of_nonneg hact.le, sub_self]
  have hinv' : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀
      ⟨f', r.pi, cur', r.relCount, nsp', r.didRelabel⟩ :=
    { hinv with
      epsOpt := pushArc_preserves_epsOptimal (Int.natCast_nonneg ε) hinv.epsOpt hadm
        (Nat.min_le_right _ _)
      ordOk := pushArc_preserves_admissibleOrdered hinv.ordOk hadm (Nat.min_le_right _ _)
      prefixInact := fun hrel _ hi _ hgx => pushArc_preserves_prefixInact hget hinv ha_src hadm
        hne_end (Nat.min_le_right _ _) hrel hi hgx
      curLe := fun x => by
        by_cases hsat : δ = rcCap <;> simp [cur', hsat,
          curLe_update hinv.curLe (val := r.cur u + 1) (Nat.succ_le_of_lt hlt), hinv.curLe]
      curInv := pushArc_preserves_curInv hinv hlt hadm (Nat.min_le_right _ _)
      deficitEq := fun w (hw : f'.excess w < 0) => hinv.deficitEq w (lt_of_le_of_lt
        (pushArc_excess_other_ge r.flow ha_src hne_end δ (Nat.min_le_right _ _)
          fun heq => absurd (heq ▸ hex_u_nonneg) (not_le.mpr hw)) hw)
      nspBound := by
        have hnsp : r.nonsatPushes ≤ nsp₀ := by
          simpa only [ite_eq_right (not_le_of_gt hact), add_zero] using hinv.nspBound
        dsimp only [nsp']
        by_cases hlt_rc : δ < rcCap
        · simpa only [hlt_rc, (hex_u_zero hlt_rc).le, ↓reduceIte] using Nat.add_le_add_right hnsp 1
        · exact (ite_eq_right hlt_rc).symm ▸ hnsp.trans (Nat.le_add_right _ _) }
  rw [show discharge M ε u 1 r = ⟨f', r.pi, cur', r.relCount, nsp', r.didRelabel⟩ by
    simpa only [discharge, hact, ↓reduceIte, hlt, ↓reduceDIte] using ite_eq_left hadm]
  by_cases hsat : δ = rcCap
  · have hcu : cur' = Function.update r.cur u (r.cur u + 1) := ite_eq_left hsat
    have huw : uWork u ⟨f', r.pi, cur', r.relCount, nsp', r.didRelabel⟩ + 1 = uWork u r :=
      hcu ▸ uWork_cur_succ r hlt f' nsp'
    exact ⟨hinv', by
        simp only [dischargeRank, hact, ↓reduceIte, ← huw]
        exact Nat.lt_succ_of_le
          (Nat.add_le_add_left (by split_ifs <;> exact Nat.le_of_ble_eq_true rfl) _),
      Or.inr huw.le, (Nat.le_succ _).trans huw.le,
      fun v hvu => (congrFun hcu v).trans (Function.update_of_ne hvu _ _)⟩
  · have hcu : cur' = r.cur := ite_eq_right hsat
    have hnot_pos : ¬ 0 < f'.excess u := not_lt_of_ge
      (hex_u_zero (Nat.lt_of_le_of_ne (Nat.min_le_right _ _) hsat)).le
    exact ⟨hinv', by
        simpa only [dischargeRank, uWork, hcu, hact, hnot_pos, ↓reduceIte, add_zero] using
          Nat.lt_succ_self _,
      Or.inl (not_lt.mp hnot_pos), by simp [uWork, hcu], fun v _ => congrFun hcu v⟩

private theorem relabel_preserves_discharge_ord {r : DischargeResult M}
    (hget : ord₀[pos₀]? = some u)
    (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r)
    (hno_out : ∀ a : ResArc (Fin n), a.src = u → 0 < r.flow.resCap a →
      0 ≤ resReducedCost M r.pi a) :
    AdmissibleOrdered r.flow (relabelPi r.pi u ε) (moveToFront ord₀ pos₀) ∧
      r.flow.IsEpsOptimal (relabelPi r.pi u ε) (ε : ℤ) ∧
      ∀ a : ResArc (Fin n), a.src ≠ u → ¬ r.flow.IsAdmissible r.pi a →
        ¬ r.flow.IsAdmissible (relabelPi r.pi u ε) a := by
  let ord₁ := if r.didRelabel then moveToFront ord₀ pos₀ else ord₀
  let p₁ := if r.didRelabel then 0 else pos₀
  have hget₁ : ord₁[p₁]? = some u := by
    cases hdid : r.didRelabel
    · simpa only [ord₁, p₁, hdid, Bool.false_eq_true, ↓reduceIte] using hget
    · simp only [ord₁, p₁, hdid, ↓reduceIte, moveToFront_eq_cons hget]
      rfl
  have hmtf : moveToFront ord₁ p₁ = moveToFront ord₀ pos₀ := by
    cases hdid : r.didRelabel
    · simp [ord₁, p₁, hdid]
    · simp only [ord₁, p₁, hdid, ↓reduceIte]
      rw [moveToFront_eq_cons hget]
      simp [moveToFront]
  obtain ⟨hopt', hord', hna'⟩ := relabel_preserves_invariants hinv.epsOpt hinv.ordOk hget₁ hno_out
  exact ⟨hmtf ▸ hord', hopt', hna'⟩

private theorem discharge_relabel_step_inv (hε : 0 < ε)
    (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ))) (hget : ord₀[pos₀]? = some u)
    (r : DischargeResult M) (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r)
    (hact : 0 < r.flow.excess u) (hlt : ¬ r.cur u < 2 * n) :
    DischargeStepPost M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r (discharge M ε u 1 r) := by
  have hcur_eq : r.cur u = 2 * n := le_antisymm (hinv.curLe u) (not_lt.mp hlt)
  have hno_out := no_admissible_out_of_cur_eq hcur_eq hinv.curInv
  have hdrop := relabel_potential_drop_le hopt₀ hinv.epsOpt hinv.deficitEq hact hno_out
  have hrel_lt : r.relCount u + 1 ≤ 3 * (n - 1) := by
    rw [hinv.piTrack u, sub_sub_cancel, ← add_one_mul, ← Nat.cast_one, ← Nat.cast_add] at hdrop
    exact Int.ofNat_le.mp (Int.le_of_mul_le_mul_right hdrop (Int.natCast_pos.mpr hε))
  obtain ⟨hord', hopt', hna'⟩ := relabel_preserves_discharge_ord hget hinv hno_out
  have hinv' : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀
      ⟨r.flow, relabelPi r.pi u ε, Function.update r.cur u 0,
        Function.update r.relCount u (r.relCount u + 1), r.nonsatPushes, true⟩ :=
    { epsOpt := hopt'
      ordOk := by simpa only [↓reduceIte] using hord'
      prefixInact := fun h => by simp at h
      curLe := curLe_update hinv.curLe (Nat.zero_le _)
      curInv := fun x j hj hj2 => by
        by_cases hxu : x = u
        · subst hxu
          simp only [Function.update_self] at hj
          exact absurd hj (Nat.not_lt_zero _)
        · have hsrc_ne : (slotArc x j hj2).src ≠ u := by
            simp only [slotArc]
            split_ifs <;> exact hxu
          exact hna' _ hsrc_ne
            (hinv.curInv x j (by simpa only [Function.update_of_ne hxu] using hj) hj2)
      deficitEq := fun w hw => by
        have hwu : w ≠ u := fun heq => not_lt_of_gt hact (heq ▸ hw)
        simpa only [relabelPi, Function.update_of_ne hwu] using hinv.deficitEq w hw
      piTrack := fun v => by
        by_cases hvu : v = u
        · subst hvu
          simp only [relabelPi, Function.update_self, hinv.piTrack v, Nat.cast_add, Nat.cast_one,
            add_mul, one_mul, sub_sub]
        · simpa only [relabelPi, Function.update_of_ne hvu] using hinv.piTrack v
      relBound := fun v => by
        by_cases hvu : v = u
        · subst hvu
          simpa only [Function.update_self] using hrel_lt
        · simpa only [Function.update_of_ne hvu] using hinv.relBound v
      relOther := fun v hvu => by simpa only [Function.update_of_ne hvu] using hinv.relOther v hvu
      relMono := by simpa only [Function.update_self] using Nat.le_succ_of_le hinv.relMono
      relIf := fun _ => by simpa only [Function.update_self] using Nat.succ_le_succ hinv.relMono
      relNot := fun h => by simp at h
      nspBound := hinv.nspBound }
  have hr1 : discharge M ε u 1 r =
      ⟨r.flow, relabelPi r.pi u ε, Function.update r.cur u 0,
        Function.update r.relCount u (r.relCount u + 1), r.nonsatPushes, true⟩ := by
    simp only [discharge, hact, ↓reduceIte, hlt, ↓reduceDIte]
  have huw := uWork_relabel_succ (ε := ε) r hcur_eq hrel_lt
  rw [hr1]
  exact ⟨hinv', by
      simp only [dischargeRank, hact, ↓reduceIte]
      exact Nat.lt_of_succ_le (Nat.add_right_comm _ 1 1 ▸ congrArg (· + 1) huw).le,
    Or.inr huw.le, (Nat.le_succ _).trans huw.le, fun v hvu => Function.update_of_ne hvu _ _⟩

theorem discharge_step_inv (hε : 0 < ε) (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    (hget : ord₀[pos₀]? = some u) (r : DischargeResult M)
    (hinv : DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r) (hact : 0 < r.flow.excess u) :
    DischargeStepPost M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r (discharge M ε u 1 r) := by
  by_cases hlt : r.cur u < 2 * n
  · by_cases hadm : 0 < r.flow.resCap (slotArc u (r.cur u) hlt) ∧
        resReducedCost M r.pi (slotArc u (r.cur u) hlt) < 0
    · exact discharge_push_step_inv hget r hinv hact hlt hadm
    · have hr1 : discharge M ε u 1 r =
          ⟨r.flow, r.pi, Function.update r.cur u (r.cur u + 1), r.relCount,
            r.nonsatPushes, r.didRelabel⟩ := by
        simp only [discharge, hact, ↓reduceIte, hlt, ↓reduceDIte, hadm]
      have huw := uWork_cur_succ r hlt r.flow r.nonsatPushes
      rw [hr1]
      exact ⟨{ hinv with
          curLe := curLe_update hinv.curLe (Nat.succ_le_of_lt hlt)
          curInv := curInv_update_succ hinv.curInv hlt hadm },
        by simp only [dischargeRank, hact, ↓reduceIte]
           exact Nat.lt_of_succ_le (Nat.add_right_comm _ 1 1 ▸ congrArg (· + 1) huw).le,
        Or.inr huw.le, (Nat.le_succ _).trans huw.le, fun v hvu => Function.update_of_ne hvu _ _⟩
  · exact discharge_relabel_step_inv hε hopt₀ hget r hinv hact hlt

theorem discharge_spec (hε : 0 < ε) (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    (hget : ord₀[pos₀]? = some u) :
    ∀ (fuel : ℕ) (r : DischargeResult M),
      DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r →
      dischargeRank u r ≤ fuel →
      DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ (discharge M ε u fuel r) ∧
        (discharge M ε u fuel r).flow.excess u ≤ 0
  | 0, r, hinv, hrank => by
    unfold dischargeRank at hrank
    have hnot : ¬ 0 < r.flow.excess u := fun hpos => by simp [hpos] at hrank
    exact ⟨hinv, not_lt.mp hnot⟩
  | fuel + 1, r, hinv, hrank => by
    rw [discharge_succ_eq]
    by_cases hact : 0 < r.flow.excess u
    · obtain ⟨hinv₁, hrank₁, _, _, _⟩ := discharge_step_inv hε hopt₀ hget r hinv hact
      exact discharge_spec hε hopt₀ hget fuel _ hinv₁
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hrank₁ hrank))
    · rw [discharge_of_not_pos M ε u r hact 1, discharge_of_not_pos M ε u r hact fuel]
      exact ⟨hinv, not_lt.mp hact⟩

theorem discharge_cur_other_and_uWork (hε : 0 < ε) (hopt₀ : IsEpsOptimal M f₀ π₀ (2 * (ε : ℤ)))
    (hget : ord₀[pos₀]? = some u) :
    ∀ (fuel : ℕ) (r : DischargeResult M),
      DischargeInv M ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r →
      uWork u (discharge M ε u fuel r) ≤ uWork u r ∧
        ∀ v, v ≠ u → (discharge M ε u fuel r).cur v = r.cur v
  | 0, _, _ => ⟨le_rfl, fun _ _ => rfl⟩
  | fuel + 1, r, hinv => by
    rw [discharge_succ_eq]
    by_cases hact : 0 < r.flow.excess u
    · obtain ⟨hinv₁, _, _, huw₁, hcur₁⟩ := discharge_step_inv hε hopt₀ hget r hinv hact
      obtain ⟨huw₂, hcur₂⟩ := discharge_cur_other_and_uWork hε hopt₀ hget fuel _ hinv₁
      exact ⟨huw₂.trans huw₁, fun v hvu => (hcur₂ v hvu).trans (hcur₁ v hvu)⟩
    · rw [discharge_of_not_pos M ε u r hact 1, discharge_of_not_pos M ε u r hact fuel]
      exact ⟨le_rfl, fun _ _ => rfl⟩

end StepProofs

end DischargeInvariants

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
