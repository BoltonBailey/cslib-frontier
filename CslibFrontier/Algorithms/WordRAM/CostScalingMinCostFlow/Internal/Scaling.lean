/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Optimality
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Discharge
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Refine
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Size

/-!
# Internal outer cost-scaling loop and Phase-I feasibility network

Defines the halving cost-scaling loop (`costScaleLoop`, `maxScaledCost`, `initScale`), the
Phase-I unit-cost auxiliary feasibility network (`phase1Network`, `balanceCheck`,
`Phase1Saturated`), flow restriction maps (`restrictPhase1Flow`, `restrictPhase1Pseudoflow`),
and their correctness proofs shared by `Solver` and the Word-RAM proofs in `Internal.WordRAM*`.

## Implementation notes

* `Phase1Saturated` expresses artificial-arc saturation using `Fin.last inst.n` and `v.castSucc`,
  avoiding repeated inline `let r := ⟨inst.n, ...⟩` / `let v' := ⟨v.val, ...⟩` bindings across
  theorem statements.
* `phase1_saturated_of_feasible_minCost` factors out the core Phase-I optimality argument: whenever
  `inst.toCostNetwork` admits a feasible flow, every minimum-cost flow on `phase1Network inst`
  saturates every artificial arc incident to `Fin.last inst.n`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

/-! ### Outer halving cost-scaling loop -/

section CostScaleLoop

/-- Outer halving cost-scaling loop running `refine(ε')` while `1 < ε`. -/
@[expose] def costScaleLoop {n : ℕ} (M : CostNetwork (Fin n) ℤ) :
    ℕ → ℕ → Pseudoflow M → (Fin n → ℤ) → Pseudoflow M × (Fin n → ℤ)
  | 0, _, f, pi => (f, pi)
  | fuel + 1, ε, f, pi =>
    if 1 < ε then
      let ε' := ε / 2
      let st := refineLoop M ε' (3 * n * n * n + n + 1) (initRefineState M f pi)
      costScaleLoop M fuel ε' st.flow st.pi
    else (f, pi)

/-- Maximum scaled absolute arc cost `max_{u,v} |(n + 1) * M.cost u v|`. -/
@[expose] def maxScaledCost {n : ℕ} (M : CostNetwork (Fin n) ℤ) : ℕ :=
  Finset.univ.sup fun p : Fin n × Fin n => ((scaledNetwork M).cost p.fst p.snd).natAbs

/-- Initial power-of-two scale `2 ^ (maxScaledCost M).size`. -/
@[expose] def initScale {n : ℕ} (M : CostNetwork (Fin n) ℤ) : ℕ :=
  2 ^ (maxScaledCost M).size

theorem costScaleLoop_spec {n : ℕ} {M : CostNetwork (Fin n) ℤ} :
    ∀ (k : ℕ) (f₀ : M.Flow) (π₀ : Fin n → ℤ),
      IsEpsOptimal M f₀ π₀ ((2 ^ k : ℕ) : ℤ) →
      (∀ v, (costScaleLoop M k (2 ^ k) (ofFlow f₀) π₀).fst.excess v = 0) ∧
        (costScaleLoop M k (2 ^ k) (ofFlow f₀) π₀).fst.IsEpsOptimal
          (costScaleLoop M k (2 ^ k) (ofFlow f₀) π₀).snd 1 ∧
        ∀ v, 0 ≤ π₀ v - (costScaleLoop M k (2 ^ k) (ofFlow f₀) π₀).snd v ∧
          π₀ v - (costScaleLoop M k (2 ^ k) (ofFlow f₀) π₀).snd v ≤
            (3 * (n - 1) : ℕ) * (((2 ^ k - 1 : ℕ) : ℤ))
  | 0, f₀, π₀, hopt => by
    simp only [costScaleLoop, pow_zero, Nat.sub_self, Nat.cast_zero, mul_zero]
    exact ⟨fun v => sub_eq_zero.mpr (by
        simp only [ofFlow]
        rw [← f₀.balance_eq v, sub_add_cancel]),
      fun a ha => hopt a ha, fun v => ⟨by rw [sub_self], by rw [sub_self]⟩⟩
  | k + 1, f₀, π₀, hopt => by
    have hgt1 : 1 < 2 ^ (k + 1) := by
      rw [pow_succ, Nat.mul_two]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos k))
        (Nat.add_le_add_right Nat.one_le_two_pow _)
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ, Nat.mul_div_cancel _ (Nat.succ_pos 1)]
    have hopt2 : IsEpsOptimal M f₀ π₀ (2 * ((2 ^ k : ℕ) : ℤ)) := fun a ha => by
      simpa only [pow_succ', Nat.cast_mul, Nat.cast_ofNat] using hopt a ha
    obtain ⟨hex1, hopt1, _, _, _, hpi1⟩ := refinePhase_core_bounds (Nat.two_pow_pos k) hopt2
    set st := refineLoop M (2 ^ k) (3 * n * n * n + n + 1) (initRefineState M (ofFlow f₀) π₀)
    obtain ⟨ih_ex, ih_opt, ih_pi⟩ :=
      costScaleLoop_spec k (pseudoflowToFlow st.flow hex1) st.pi (fun a ha => hopt1 a ha)
    simp only [costScaleLoop, hgt1, ↓reduceIte, hdiv]
    refine ⟨ih_ex, ih_opt, fun v => ⟨sub_add_sub_cancel (π₀ v) (st.pi v) _ ▸
      add_nonneg (hpi1 v).1 (ih_pi v).1, ?_⟩⟩
    have hpow_sub : ((2 ^ (k + 1) - 1 : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) + ((2 ^ k - 1 : ℕ) : ℤ) := by
      rw [← Nat.cast_add, pow_succ, Nat.mul_two, Nat.add_sub_assoc Nat.one_le_two_pow]
    rw [hpow_sub, mul_add]
    exact sub_add_sub_cancel (π₀ v) (st.pi v) _ ▸ add_le_add (hpi1 v).2 (ih_pi v).2

theorem two_pow_size_sub_one_le (m : ℕ) : 2 ^ m.size - 1 ≤ 2 * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact Nat.zero_le 0
  · have hs : 1 ≤ m.size := Nat.size_pos.mpr hpos
    have h1 : 2 ^ (m.size - 1) ≤ m := Nat.le_of_not_lt
      (Nat.size_le.not.mp (not_le_of_gt (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hs)
        Nat.zero_lt_one)))
    have h2 : 2 ^ m.size = 2 * 2 ^ (m.size - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ']
    exact (Nat.sub_le _ 1).trans (h2 ▸ Nat.mul_le_mul_left 2 h1)

theorem isEpsOptimal_init_zero_pi {n : ℕ} (M : CostNetwork (Fin n) ℤ)
    (f₀Sc : (scaledNetwork M).Flow) :
    IsEpsOptimal (scaledNetwork M) f₀Sc (fun _ => 0) ((2 ^ (maxScaledCost M).size : ℕ) : ℤ) := by
  intro a _
  have ha_le : ((scaledNetwork M).resCost a).natAbs ≤ maxScaledCost M :=
    resCost_natAbs_le (scaledNetwork M) (fun u v =>
      Finset.le_sup (f := fun p : Fin n × Fin n => ((scaledNetwork M).cost p.fst p.snd).natAbs)
        (Finset.mem_univ (u, v))) a
  simp only [resReducedCost, add_zero, sub_zero]
  exact (neg_le_neg (Int.ofNat_le.mpr (ha_le.trans (Nat.lt_size_self _).le))).trans
    ((le_total 0 ((scaledNetwork M).resCost a)).elim
      (fun h => (neg_nonpos.mpr (Int.natCast_nonneg _)).trans h)
      (fun h => by rw [Int.ofNat_natAbs_of_nonpos h, neg_neg]))

end CostScaleLoop

/-! ### Phase-I auxiliary feasibility network and saturation characterization -/

section Phase1

/-- Phase-I unit-cost `(n + 1)`-vertex auxiliary circulation network for feasibility testing. -/
@[expose] def phase1Network (inst : CostFlowInstance) : CostNetwork (Fin (inst.n + 1)) ℤ where
  cap u v :=
    if hu : u.val < inst.n then
      if hv : v.val < inst.n then inst.cap ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else if inst.balance ⟨u.val, hu⟩ < 0 then (-inst.balance ⟨u.val, hu⟩).toNat else 0
    else
      if hv : v.val < inst.n then
        if 0 < inst.balance ⟨v.val, hv⟩ then (inst.balance ⟨v.val, hv⟩).toNat else 0
      else 0
  cost u v :=
    if hu : u.val < inst.n then
      if v.val < inst.n then 0
      else if inst.balance ⟨u.val, hu⟩ < 0 then -1 else 0
    else
      if hv : v.val < inst.n then
        if 0 < inst.balance ⟨v.val, hv⟩ then -1 else 0
      else 0
  balance _ := 0

/-- Quick linear-time balance check before running Phase I. -/
@[expose] def balanceCheck (inst : CostFlowInstance) : Bool :=
  decide ((∑ v : Fin inst.n, inst.balance v) = 0 ∧
    ∀ v : Fin inst.n,
      (0 ≤ inst.balance v → inst.balance v ≤ ∑ w : Fin inst.n, (inst.cap v w : ℤ)) ∧
      (inst.balance v < 0 → -inst.balance v ≤ ∑ u : Fin inst.n, (inst.cap u v : ℤ)))

/-- Predicate stating that flow matrix `g` saturates every artificial arc incident to the Phase-I
auxiliary vertex `Fin.last inst.n`. -/
abbrev Phase1Saturated (inst : CostFlowInstance) (g : Fin (inst.n + 1) → Fin (inst.n + 1) → ℕ) :
    Prop :=
  ∀ v : Fin inst.n,
    g (Fin.last inst.n) v.castSucc = (phase1Network inst).cap (Fin.last inst.n) v.castSucc ∧
      g v.castSucc (Fin.last inst.n) = (phase1Network inst).cap v.castSucc (Fin.last inst.n)

private theorem phase1Network_cap_last_castSucc (inst : CostFlowInstance) (v : Fin inst.n) :
    (phase1Network inst).cap (Fin.last inst.n) v.castSucc =
      if 0 < inst.balance v then (inst.balance v).toNat else 0 := by
  simp [phase1Network, v.isLt]

private theorem phase1Network_cap_castSucc_last (inst : CostFlowInstance) (v : Fin inst.n) :
    (phase1Network inst).cap v.castSucc (Fin.last inst.n) =
      if inst.balance v < 0 then (-inst.balance v).toNat else 0 := by
  simp [phase1Network, v.isLt]

private theorem phase1Network_cost_last_castSucc (inst : CostFlowInstance) (v : Fin inst.n) :
    (phase1Network inst).cost (Fin.last inst.n) v.castSucc =
      if 0 < inst.balance v then -1 else 0 := by
  simp [phase1Network, v.isLt]

private theorem phase1Network_cost_castSucc_last (inst : CostFlowInstance) (v : Fin inst.n) :
    (phase1Network inst).cost v.castSucc (Fin.last inst.n) =
      if inst.balance v < 0 then -1 else 0 := by
  simp [phase1Network, v.isLt]

theorem phase1_cost_le_one (inst : CostFlowInstance) (u v : Fin (inst.n + 1)) :
    ((phase1Network inst).cost u v).natAbs ≤ 1 := by
  unfold phase1Network
  dsimp only
  split_ifs <;> exact Nat.le_of_ble_eq_true rfl

theorem sum_fin_natCast_le_mul {m : ℕ} (g : Fin m → ℕ) (B : ℕ) (hg : ∀ a, g a ≤ B) :
    (∑ a : Fin m, (g a : ℤ)) ≤ (m * B : ℕ) := by
  have hle : (∑ a : Fin m, g a) ≤ m * B := (Finset.sum_le_sum fun a _ => hg a).trans (by simp)
  exact_mod_cast hle

theorem balanceCheck_of_flow (inst : CostFlowInstance) (f : inst.toCostNetwork.Flow) :
    balanceCheck inst = true := by
  rw [balanceCheck, decide_eq_true_eq]
  refine ⟨sum_balance_eq_zero_of_flow f, fun v => ?_⟩
  have hbal : (∑ w : Fin inst.n, (f v w : ℤ)) - (∑ u : Fin inst.n, (f u v : ℤ)) =
      inst.balance v := f.balance_eq v
  have hout_le : (∑ w : Fin inst.n, (f v w : ℤ)) ≤ ∑ w : Fin inst.n, (inst.cap v w : ℤ) :=
    Finset.sum_le_sum fun w _ => Int.ofNat_le.mpr (f.le_cap v w)
  have hin_le : (∑ u : Fin inst.n, (f u v : ℤ)) ≤ ∑ u : Fin inst.n, (inst.cap u v : ℤ) :=
    Finset.sum_le_sum fun u _ => Int.ofNat_le.mpr (f.le_cap u v)
  exact ⟨fun _ => (hbal ▸ sub_le_self _ (Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _)).trans
      hout_le,
    fun _ => (by rw [← hbal, neg_sub] : -inst.balance v = _).trans_le
      ((sub_le_self _ (Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _)).trans hin_le)⟩

private theorem phase1_totalCost_eq (inst : CostFlowInstance) (g : (phase1Network inst).Flow) :
    g.totalCost =
      -(∑ v : Fin inst.n,
        ((g (Fin.last inst.n) v.castSucc : ℤ) + (g v.castSucc (Fin.last inst.n) : ℤ))) := by
  unfold CostNetwork.Flow.totalCost
  rw [Finset.sum_congr rfl fun u _ => Fin.sum_univ_castSucc (fun v =>
      g u v • (phase1Network inst).cost u v), Finset.sum_add_distrib]
  have hA : (∑ u : Fin (inst.n + 1), ∑ v : Fin inst.n,
      g u v.castSucc • (phase1Network inst).cost u v.castSucc) =
      -(∑ v : Fin inst.n, (g (Fin.last inst.n) v.castSucc : ℤ)) := by
    rw [Fin.sum_univ_castSucc, Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => by
      simp [phase1Network, u.isLt, v.isLt], zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hcap := phase1Network_cap_last_castSucc inst v ▸ g.le_cap (Fin.last inst.n) v.castSucc
    rw [phase1Network_cost_last_castSucc]
    by_cases hpos : 0 < inst.balance v
    · simp only [hpos, ↓reduceIte, nsmul_eq_mul, mul_neg_one]
    · simp only [hpos, ↓reduceIte] at hcap ⊢
      simp [Nat.eq_zero_of_le_zero hcap]
  have hB : (∑ u : Fin (inst.n + 1),
      g u (Fin.last inst.n) • (phase1Network inst).cost u (Fin.last inst.n)) =
      -(∑ v : Fin inst.n, (g v.castSucc (Fin.last inst.n) : ℤ)) := by
    rw [Fin.sum_univ_castSucc, show (phase1Network inst).cost (Fin.last inst.n) (Fin.last inst.n) =
      0 by simp [phase1Network], nsmul_zero, add_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hcap := phase1Network_cap_castSucc_last inst v ▸ g.le_cap v.castSucc (Fin.last inst.n)
    rw [phase1Network_cost_castSucc_last]
    by_cases hneg : inst.balance v < 0
    · simp only [hneg, ↓reduceIte, nsmul_eq_mul, mul_neg_one]
    · simp only [hneg, ↓reduceIte] at hcap ⊢
      simp [Nat.eq_zero_of_le_zero hcap]
  rw [hA, hB, Finset.sum_add_distrib, neg_add]

/-- Extend a feasible flow on `inst.toCostNetwork` to a saturating circulation on
`phase1Network inst`. -/
private abbrev extendFlowToPhase1Fn (inst : CostFlowInstance) (f : inst.toCostNetwork.Flow)
    (u v : Fin (inst.n + 1)) : ℕ :=
  if hu : u.val < inst.n then
    if hv : v.val < inst.n then f ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else if inst.balance ⟨u.val, hu⟩ < 0 then (-inst.balance ⟨u.val, hu⟩).toNat else 0
  else
    if hv : v.val < inst.n then
      if 0 < inst.balance ⟨v.val, hv⟩ then (inst.balance ⟨v.val, hv⟩).toNat else 0
    else 0

private theorem extendFlowToPhase1_le_cap (inst : CostFlowInstance) (f : inst.toCostNetwork.Flow)
    (u v : Fin (inst.n + 1)) :
    extendFlowToPhase1Fn inst f u v ≤ (phase1Network inst).cap u v := by
  dsimp only [extendFlowToPhase1Fn, phase1Network]
  split_ifs
  · exact f.le_cap _ _
  all_goals exact le_rfl

theorem net_extend_of_lt {n : ℕ} (g : Fin (n + 1) → Fin (n + 1) → ℕ)
    (f : Fin n → Fin n → ℕ)
    (hagree : ∀ u v : Fin n, g u.castSucc v.castSucc = f u v)
    (x : Fin (n + 1)) (hx : x.val < n) :
    (∑ w : Fin (n + 1), (g x w : ℤ)) - (∑ u : Fin (n + 1), (g u x : ℤ)) =
      ((∑ w : Fin n, (f ⟨x.val, hx⟩ w : ℤ)) + (g x (Fin.last n) : ℤ)) -
        ((∑ u : Fin n, (f u ⟨x.val, hx⟩ : ℤ)) + (g (Fin.last n) x : ℤ)) := by
  have hx_eq : x = (⟨x.val, hx⟩ : Fin n).castSucc := Fin.ext rfl
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun w _ =>
      (congrArg (fun z => (g z w.castSucc : ℤ)) hx_eq).trans (congrArg Nat.cast (hagree _ _))
  · congr 1
    exact Finset.sum_congr rfl fun u _ =>
      (congrArg (fun z => (g u.castSucc z : ℤ)) hx_eq).trans (congrArg Nat.cast (hagree _ _))

private theorem extendFlowToPhase1Fn_last_castSucc (inst : CostFlowInstance)
    (f : inst.toCostNetwork.Flow) (v : Fin inst.n) :
    extendFlowToPhase1Fn inst f (Fin.last inst.n) v.castSucc =
      if 0 < inst.balance v then (inst.balance v).toNat else 0 := by
  simp [extendFlowToPhase1Fn, v.isLt]

private theorem extendFlowToPhase1Fn_castSucc_last (inst : CostFlowInstance)
    (f : inst.toCostNetwork.Flow) (v : Fin inst.n) :
    extendFlowToPhase1Fn inst f v.castSucc (Fin.last inst.n) =
      if inst.balance v < 0 then (-inst.balance v).toNat else 0 := by
  simp [extendFlowToPhase1Fn, v.isLt]

private theorem extendFlowToPhase1_balance_eq (inst : CostFlowInstance)
    (f : inst.toCostNetwork.Flow) (x : Fin (inst.n + 1)) :
    (∑ w : Fin (inst.n + 1), (extendFlowToPhase1Fn inst f x w : ℤ)) -
      (∑ u : Fin (inst.n + 1), (extendFlowToPhase1Fn inst f u x : ℤ)) =
        (phase1Network inst).balance x := by
  have hbal0 : (∑ v : Fin inst.n, inst.balance v) = 0 :=
    (decide_eq_true_eq.mp (balanceCheck_of_flow inst f)).1
  by_cases hx : x.val < inst.n
  · let xv : Fin inst.n := ⟨x.val, hx⟩
    rw [net_extend_of_lt (extendFlowToPhase1Fn inst f) (fun u v => f u v)
      (fun u v => by simp [extendFlowToPhase1Fn, u.isLt, v.isLt]) x hx]
    have hfb := f.balance_eq xv
    simp only [CostFlowInstance.toCostNetwork] at hfb
    simp only [extendFlowToPhase1Fn, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, hx, phase1Network]
    change (∑ w : Fin inst.n, (f xv w : ℤ)) +
        ((if inst.balance xv < 0 then (-inst.balance xv).toNat else 0 : ℕ) : ℤ) -
      ((∑ u : Fin inst.n, (f u xv : ℤ)) +
        ((if 0 < inst.balance xv then (inst.balance xv).toNat else 0 : ℕ) : ℤ)) = 0
    split_ifs <;> omega
  · have hx_last : x = Fin.last inst.n := Fin.ext (by
      simp only [Fin.val_last]
      have hxlt := x.isLt
      omega)
    subst hx_last
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hll : extendFlowToPhase1Fn inst f (Fin.last inst.n) (Fin.last inst.n) = 0 := by
      simp [extendFlowToPhase1Fn]
    have hsum_eq :
        (∑ w : Fin inst.n,
          ((if 0 < inst.balance w then (inst.balance w).toNat else 0 : ℕ) : ℤ)) -
        (∑ u : Fin inst.n,
          ((if inst.balance u < 0 then (-inst.balance u).toNat else 0 : ℕ) : ℤ)) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ v : Fin inst.n,
          ((if 0 < inst.balance v then (inst.balance v).toNat else 0 : ℕ) : ℤ) -
            ((if inst.balance v < 0 then (-inst.balance v).toNat else 0 : ℕ) : ℤ) =
            inst.balance v := fun v => by split_ifs <;> omega
      rw [Finset.sum_congr rfl fun v _ => hpt v, hbal0]
    simp only [extendFlowToPhase1Fn_last_castSucc, extendFlowToPhase1Fn_castSucc_last, hll,
      Nat.cast_zero, add_zero, phase1Network]
    exact hsum_eq

/-- Feasible circulation on `phase1Network inst` extending a feasible flow `f` on
`inst.toCostNetwork`. -/
private def extendFlowToPhase1 (inst : CostFlowInstance) (f : inst.toCostNetwork.Flow) :
    (phase1Network inst).Flow where
  toFun := extendFlowToPhase1Fn inst f
  le_cap := extendFlowToPhase1_le_cap inst f
  balance_eq := extendFlowToPhase1_balance_eq inst f

/-- Zero circulation on `phase1Network inst` (the starting flow for Phase I). -/
@[expose] def phase1WitnessFlow (inst : CostFlowInstance) : (phase1Network inst).Flow :=
  CostNetwork.Flow.zero (phase1Network inst) fun _ => rfl

theorem restrictPhase1_le_cap (inst : CostFlowInstance)
    {g : Fin (inst.n + 1) → Fin (inst.n + 1) → ℕ}
    (hle : ∀ u v, g u v ≤ (phase1Network inst).cap u v) (u v : Fin inst.n) :
    g u.castSucc v.castSucc ≤ inst.toCostNetwork.cap u v := by
  simpa [phase1Network, CostFlowInstance.toCostNetwork, u.isLt, v.isLt] using
    hle u.castSucc v.castSucc

theorem restrictPhase1Flow_balance_eq (inst : CostFlowInstance) (g : (phase1Network inst).Flow)
    (hsat : Phase1Saturated inst g.toFun) (v : Fin inst.n) :
    (∑ w : Fin inst.n, (g v.castSucc w.castSucc : ℤ)) -
      (∑ u : Fin inst.n, (g u.castSucc v.castSucc : ℤ)) = inst.toCostNetwork.balance v := by
  have hgb := g.balance_eq v.castSucc
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hgb
  obtain ⟨hrv, hvr⟩ := hsat v
  rw [hrv, hvr, phase1Network_cap_last_castSucc, phase1Network_cap_castSucc_last] at hgb
  simp only [phase1Network, CostFlowInstance.toCostNetwork] at hgb ⊢
  split_ifs at hgb <;> omega

/-- Restrict a pseudoflow on `phase1Network inst` to the original `Fin inst.n` vertices. -/
@[expose] def restrictPhase1Pseudoflow (inst : CostFlowInstance)
    (f₁ : Pseudoflow (phase1Network inst)) :
    Pseudoflow inst.toCostNetwork where
  toFun u v := f₁.toFun u.castSucc v.castSucc
  le_cap := restrictPhase1_le_cap inst f₁.le_cap

/-- Restrict a saturating circulation on `phase1Network inst` to a feasible flow on
`inst.toCostNetwork`. -/
@[expose] def restrictPhase1Flow (inst : CostFlowInstance) (g : (phase1Network inst).Flow)
    (hsat : Phase1Saturated inst g.toFun) : inst.toCostNetwork.Flow where
  toFun u v := g u.castSucc v.castSucc
  le_cap := restrictPhase1_le_cap inst g.le_cap
  balance_eq := restrictPhase1Flow_balance_eq inst g hsat

/-- If `inst.toCostNetwork` is feasible, then every minimum-cost circulation on
`phase1Network inst` saturates all artificial arcs incident to `Fin.last inst.n`. -/
theorem phase1_saturated_of_feasible_minCost (inst : CostFlowInstance)
    (g : (phase1Network inst).Flow) (hgmin : g.IsMinCost) (f : inst.toCostNetwork.Flow) :
    Phase1Saturated inst g.toFun := by
  have hg_ext := hgmin (extendFlowToPhase1 inst f)
  rw [phase1_totalCost_eq inst g, phase1_totalCost_eq inst (extendFlowToPhase1 inst f),
    neg_le_neg_iff] at hg_ext
  have he1 (v : Fin inst.n) : (extendFlowToPhase1 inst f) (Fin.last inst.n) v.castSucc =
      (phase1Network inst).cap (Fin.last inst.n) v.castSucc := by
    simp [extendFlowToPhase1, extendFlowToPhase1Fn_last_castSucc, phase1Network_cap_last_castSucc]
  have he2 (v : Fin inst.n) : (extendFlowToPhase1 inst f) v.castSucc (Fin.last inst.n) =
      (phase1Network inst).cap v.castSucc (Fin.last inst.n) := by
    simp [extendFlowToPhase1, extendFlowToPhase1Fn_castSucc_last, phase1Network_cap_castSucc_last]
  have hle_pt (v : Fin inst.n) :
      (g (Fin.last inst.n) v.castSucc : ℤ) + (g v.castSucc (Fin.last inst.n) : ℤ) ≤
      ((extendFlowToPhase1 inst f) (Fin.last inst.n) v.castSucc : ℤ) +
        ((extendFlowToPhase1 inst f) v.castSucc (Fin.last inst.n) : ℤ) := by
    rw [he1 v, he2 v]
    exact add_le_add (Int.ofNat_le.mpr (g.le_cap _ _)) (Int.ofNat_le.mpr (g.le_cap _ _))
  have heq_sum : (∑ x : Fin inst.n,
      ((((extendFlowToPhase1 inst f) (Fin.last inst.n) x.castSucc : ℤ) +
        ((extendFlowToPhase1 inst f) x.castSucc (Fin.last inst.n) : ℤ)) -
       ((g (Fin.last inst.n) x.castSucc : ℤ) + (g x.castSucc (Fin.last inst.n) : ℤ)))) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact le_antisymm hg_ext (Finset.sum_le_sum fun x _ => hle_pt x)
  intro v
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ => sub_nonneg.mpr (hle_pt x)).mp
    heq_sum v (Finset.mem_univ v)
  rw [he1 v, he2 v, sub_eq_zero] at hterm0
  have h1 := g.le_cap (Fin.last inst.n) v.castSucc
  have h2 := g.le_cap v.castSucc (Fin.last inst.n)
  have hsum : g (Fin.last inst.n) v.castSucc + g v.castSucc (Fin.last inst.n) =
      (phase1Network inst).cap (Fin.last inst.n) v.castSucc +
        (phase1Network inst).cap v.castSucc (Fin.last inst.n) :=
    Int.ofNat.inj (by simpa only [Int.ofNat_eq_natCast, Nat.cast_add] using hterm0.symm)
  exact ⟨Nat.le_antisymm h1 (Nat.le_of_not_lt fun hlt =>
      Nat.ne_of_lt (Nat.add_lt_add_of_lt_of_le hlt h2) hsum),
    Nat.le_antisymm h2 (Nat.le_of_not_lt fun hlt =>
      Nat.ne_of_lt (Nat.add_lt_add_of_le_of_lt h1 hlt) hsum)⟩

end Phase1

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
