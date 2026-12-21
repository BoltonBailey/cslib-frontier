/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Optimality
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Solver
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Scaling
import Mathlib.Algebra.BigOperators.Fin

/-!
# Exact `O(n³ log(n + 2))` maximum-flow specialization of cost scaling

Reduces an integral maximum-flow `Network (Fin n)` to an `(n + 1)`-vertex unit-cost
`CostFlowInstance` (`ofMaxFlowInstance`) by introducing an auxiliary vertex `Fin.last n` with a
cost-`(-1)` return path `t → r → s`, and derives `maxFlow_of_costScaling`: the fixed cost-scaling
Word-RAM `program` computes an exact maximum `s`–`t` flow in `mcfTime (n + 1) 1` instructions.

## Main definitions and results

* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.ofMaxFlowInstance`: unit-cost circulation
  embedding of a maximum-flow network `N : Network (Fin n)`.
* `Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.maxFlow_of_costScaling`: unconditional
  `O(n³ log(n + 2))` Word-RAM execution and exact max-flow optimality certificate.

## Implementation notes

* Uses `Internal.net_extend_of_lt` privately to verify flow conservation on original vertices in
  `extendMaxFlow_balance_eq`.
* `extendMaxFlowFn_last_castSucc` and `extendMaxFlowFn_castSucc_last` simplify evaluation on the
  auxiliary return arcs incident to `Fin.last n`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.WordRAM

/-- Embed a maximum-flow `Network (Fin n)` into an `(n + 1)`-vertex unit-cost
`CostFlowInstance` by adding an auxiliary vertex `r = n` with return path `t → r → s`
carrying cost `-1` on `(r, s)` and capacity `∑ v, cap s v`. -/
@[expose] def ofMaxFlowInstance {n : ℕ} (N : Network (Fin n)) : CostFlowInstance where
  n := n + 1
  cap u v :=
    if hu : u.val < n then
      if hv : v.val < n then N.cap ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else if N.s ≠ N.t ∧ u.val = N.t.val then ∑ w : Fin n, N.cap N.s w
      else 0
    else
      if v.val < n then
        if N.s ≠ N.t ∧ v.val = N.s.val then ∑ w : Fin n, N.cap N.s w
        else 0
      else 0
  cost u v :=
    if u.val = n ∧ v.val = N.s.val ∧ N.s ≠ N.t then -1 else 0
  balance _ := 0

section MaxFlowSpecialization

variable {n : ℕ} (N : Network (Fin n))

private theorem maxAbsCost_ofMaxFlowInstance_le_one :
    (ofMaxFlowInstance N).maxAbsCost ≤ 1 := by
  refine Finset.sup_le fun p _ => ?_
  dsimp only [ofMaxFlowInstance]
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le 1

private theorem inputFits_ofMaxFlowInstance {w : ℕ}
    (hw : Fits w (ofMaxFlowInstance N).wordBound) :
    InputFits w (ofMaxFlowInstance N).encode := by
  set M := ofMaxFlowInstance N
  have hU : 16 * (M.n + 1) ^ 2 * (M.maxCap + 2) ≤ M.wordBound :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hC : 8 * (24 * M.n + 2) * (M.n + 2) * (M.maxAbsCost + 2) ≤ M.wordBound :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have h1sq : 1 ≤ (M.n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
  have hnsq : M.n ≤ (M.n + 1) ^ 2 :=
    Nat.pow_two (M.n + 1) ▸ (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hmnsq : M.n * M.n ≤ (M.n + 1) ^ 2 :=
    Nat.pow_two (M.n + 1) ▸ Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hlen : M.encode.length ≤ M.wordBound := by
    rw [M.length_encode, Nat.mul_assoc]
    have h4 : 1 + 2 * (M.n * M.n) + M.n ≤ 4 * (M.n + 1) ^ 2 := by
      have hsum := Nat.add_le_add (Nat.add_le_add h1sq (Nat.mul_le_mul_left 2 hmnsq)) hnsq
      have h4eq : (M.n + 1) ^ 2 + 2 * (M.n + 1) ^ 2 + (M.n + 1) ^ 2 = 4 * (M.n + 1) ^ 2 := by
        rw [Nat.succ_mul 3, Nat.succ_mul 2, Nat.add_comm ((M.n + 1) ^ 2) (2 * _)]
      exact h4eq ▸ hsum
    have h4_32 : 4 * (M.n + 1) ^ 2 ≤ 16 * (M.n + 1) ^ 2 * (M.maxCap + 2) :=
      (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl : 4 ≤ 16)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    exact h4.trans (h4_32.trans hU)
  refine ⟨hw.of_le hlen, fun x hx => ?_⟩
  unfold CostFlowInstance.encode at hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hw.of_le ((M.length_encode ▸ Nat.le_add_left M.n _).trans hlen)
  · rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hx
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
        exact hw.of_le (((M.cap_le_maxCap u v).trans (Nat.le_add_right _ 2)).trans
          ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos 15) h1sq)).trans hU))
      · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hx
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hu
        have henc : Signed.encode (M.cost u v) ≤ 2 * (M.maxAbsCost + 2) :=
          (Signed.encode_le_two_mul_add_one (M.cost_natAbs_le_maxAbsCost u v)).trans (by
            rw [Nat.mul_add]
            exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _)
        have hcoef : 2 ≤ 8 * (24 * M.n + 2) * (M.n + 2) :=
          ((Nat.le_of_ble_eq_true rfl : 2 ≤ 8).trans
            (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans
              (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
        exact hw.of_le (henc.trans ((Nat.mul_le_mul_right _ hcoef).trans hC))
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
      exact hw.of_le (Nat.zero_le _)

private theorem mcfTime_mono_cost {m C₁ C₂ : ℕ} (h : C₁ ≤ C₂) :
    mcfTime m C₁ ≤ mcfTime m C₂ :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.log_mono_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1)) 2)) 1)) _

private theorem restrictMaxFlow_le_cap (g : (ofMaxFlowInstance N).toCostNetwork.Flow)
    (u v : Fin n) : g u.castSucc v.castSucc ≤ N.cap u v := by
  have h := g.le_cap u.castSucc v.castSucc
  simpa [ofMaxFlowInstance, CostFlowInstance.toCostNetwork, u.isLt, v.isLt] using h

private theorem flow_castSucc_balance_of_ne_t (g : (ofMaxFlowInstance N).toCostNetwork.Flow)
    {v : Fin n} (hvt : v ≠ N.t) :
    (∑ w : Fin n, (g v.castSucc w.castSucc : ℤ)) -
      (∑ u : Fin n, (g u.castSucc v.castSucc : ℤ)) = (g (Fin.last n) v.castSucc : ℤ) := by
  have hgb := g.balance_eq v.castSucc
  change (∑ w : Fin (n + 1), (g v.castSucc w : ℤ)) -
    (∑ u : Fin (n + 1), (g u v.castSucc : ℤ)) = 0 at hgb
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hgb
  have hvr0 : g v.castSucc (Fin.last n) = 0 := Nat.eq_zero_of_le_zero (by
    have hne : v.val ≠ N.t.val := fun heq => hvt (Fin.ext heq)
    simpa [ofMaxFlowInstance, CostFlowInstance.toCostNetwork, v.isLt, hne] using
      g.le_cap v.castSucc (Fin.last n))
  rw [hvr0, Nat.cast_zero, add_zero] at hgb
  exact sub_eq_of_eq_add' (sub_eq_zero.mp hgb)

private theorem restrictMaxFlow_conserve (g : (ofMaxFlowInstance N).toCostNetwork.Flow)
    (v : Fin n) (hvs : v ≠ N.s) (hvt : v ≠ N.t) :
    (∑ u : Fin n, g u.castSucc v.castSucc) = ∑ w : Fin n, g v.castSucc w.castSucc := by
  have hbal := flow_castSucc_balance_of_ne_t N g hvt
  have hrv0 : g (Fin.last n) v.castSucc = 0 := Nat.eq_zero_of_le_zero (by
    have hne : v.val ≠ N.s.val := fun heq => hvs (Fin.ext heq)
    simpa [ofMaxFlowInstance, CostFlowInstance.toCostNetwork, v.isLt, hne] using
      g.le_cap (Fin.last n) v.castSucc)
  rw [hrv0, Nat.cast_zero] at hbal
  have hcast := (sub_eq_zero.mp hbal).symm
  rw [← Nat.cast_sum, ← Nat.cast_sum] at hcast
  exact Int.ofNat.inj hcast

private def restrictMaxFlow (g : (ofMaxFlowInstance N).toCostNetwork.Flow) : N.Flow where
  toFun u v := g u.castSucc v.castSucc
  le_cap := restrictMaxFlow_le_cap N g
  conserve := restrictMaxFlow_conserve N g

private theorem totalCost_ofMaxFlowInstance (hst : N.s ≠ N.t)
    (g : (ofMaxFlowInstance N).toCostNetwork.Flow) :
    g.totalCost = -(g (Fin.last n) N.s.castSucc : ℤ) := by
  let r : Fin (n + 1) := Fin.last n
  let s' : Fin (n + 1) := N.s.castSucc
  change (∑ u : Fin (n + 1), ∑ v : Fin (n + 1),
      g u v • (ofMaxFlowInstance N).toCostNetwork.cost u v) = -(g r s' : ℤ)
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s']
    · simp [ofMaxFlowInstance, CostFlowInstance.toCostNetwork, r, s', hst]
    · intro v _ hvne
      have hne : v.val ≠ N.s.val := fun h => hvne (Fin.ext h)
      simp [ofMaxFlowInstance, CostFlowInstance.toCostNetwork, r, hne]
    · intro h
      exact absurd (Finset.mem_univ s') h
  · intro u _ hune
    refine Finset.sum_eq_zero fun v _ => ?_
    have hne : u.val ≠ n := fun h => hune (Fin.ext h)
    simp [ofMaxFlowInstance, CostFlowInstance.toCostNetwork, hne]
  · intro h
    exact absurd (Finset.mem_univ r) h

private abbrev extendMaxFlowFn (f : N.Flow) (u v : Fin (n + 1)) : ℕ :=
  if hu : u.val < n then
    if hv : v.val < n then f ⟨u.val, hu⟩ ⟨v.val, hv⟩
    else if u.val = N.t.val then f.value.toNat else 0
  else
    if v.val = N.s.val then f.value.toNat else 0

private theorem extendMaxFlowFn_last_castSucc (f : N.Flow) (w : Fin n) :
    extendMaxFlowFn N f (Fin.last n) w.castSucc =
      if w.val = N.s.val then f.value.toNat else 0 := by
  simp [extendMaxFlowFn]

private theorem extendMaxFlowFn_castSucc_last (f : N.Flow) (u : Fin n) :
    extendMaxFlowFn N f u.castSucc (Fin.last n) =
      if u.val = N.t.val then f.value.toNat else 0 := by
  simp [extendMaxFlowFn, u.isLt]

private theorem extendMaxFlow_le_cap (hst : N.s ≠ N.t) (f : N.Flow) (hnonneg : 0 ≤ f.value)
    (u v : Fin (n + 1)) :
    extendMaxFlowFn N f u v ≤ (ofMaxFlowInstance N).toCostNetwork.cap u v := by
  have hval_le : f.value.toNat ≤ ∑ w : Fin n, N.cap N.s w := by
    have hout : (∑ w : Fin n, (f N.s w : ℤ)) ≤
        ((∑ w : Fin n, N.cap N.s w : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum fun w _ => Nat.cast_le.mpr (f.le_cap N.s w)
    have hin : (0 : ℤ) ≤ ∑ x : Fin n, (f x N.s : ℤ) :=
      Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
    have hv : f.value = (∑ w : Fin n, (f N.s w : ℤ)) -
        ∑ x : Fin n, (f x N.s : ℤ) := rfl
    have hcast : (f.value.toNat : ℤ) = f.value := Int.toNat_of_nonneg hnonneg
    exact Int.ofNat_le.mp (hcast.symm ▸ (Int.sub_le_self _ hin).trans hout)
  dsimp only [extendMaxFlowFn, ofMaxFlowInstance, CostFlowInstance.toCostNetwork]
  by_cases hu : u.val < n
  · simp only [hu, ↓reduceDIte]
    by_cases hv : v.val < n
    · simp only [hv, ↓reduceDIte]
      exact f.le_cap _ _
    · simp only [hv, ↓reduceDIte]
      by_cases hut : u.val = N.t.val
      · simp only [hut, hst, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        exact hval_le
      · simp [hut]
  · simp only [hu, ↓reduceDIte]
    by_cases hv : v.val < n
    · simp only [hv, ↓reduceIte]
      by_cases hvs : v.val = N.s.val
      · simp only [hvs, hst, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        exact hval_le
      · simp [hvs]
    · have hne : v.val ≠ N.s.val :=
        Nat.ne_of_gt (Nat.lt_of_lt_of_le N.s.isLt (Nat.le_of_not_lt hv))
      simp [hv, hne]

private theorem extendMaxFlow_balance_eq (hst : N.s ≠ N.t) (f : N.Flow) (hnonneg : 0 ≤ f.value)
    (x : Fin (n + 1)) :
    (∑ w : Fin (n + 1), (extendMaxFlowFn N f x w : ℤ)) -
      (∑ u : Fin (n + 1), (extendMaxFlowFn N f u x : ℤ)) =
        (ofMaxFlowInstance N).toCostNetwork.balance x := by
  have htot_net : (∑ y : Fin n, f.netOut y) = 0 := by
    simp only [Network.Flow.netOut, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr Finset.sum_comm
  have ht_net : f.netOut N.t = -f.value := by
    have h1 := Fintype.sum_eq_add N.s N.t hst fun y hy => f.netOut_eq_zero hy.1 hy.2
    exact eq_neg_of_add_eq_zero_right (h1.symm.trans htot_net)
  change (∑ w : Fin (n + 1), (extendMaxFlowFn N f x w : ℤ)) -
    (∑ u : Fin (n + 1), (extendMaxFlowFn N f u x : ℤ)) = 0
  by_cases hx : x.val < n
  · let xv : Fin n := ⟨x.val, hx⟩
    rw [Internal.net_extend_of_lt (extendMaxFlowFn N f) (fun u v => f u v)
      (fun u v => by simp [extendMaxFlowFn, u.isLt, v.isLt]) x hx]
    simp only [extendMaxFlowFn, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte, hx]
    have hnet_eq : (∑ w : Fin n, (f ⟨x.val, hx⟩ w : ℤ)) - (∑ u : Fin n, (f u ⟨x.val, hx⟩ : ℤ)) =
        f.netOut xv := rfl
    have hval_cast : (f.value.toNat : ℤ) = f.value := Int.toNat_of_nonneg hnonneg
    by_cases hxs : xv = N.s
    · rw [ite_eq_right (fun h => hst (hxs ▸ Fin.ext h)), ite_eq_left (congrArg Fin.val hxs),
        Nat.cast_zero, add_zero, hval_cast, sub_add_eq_sub_sub, hnet_eq, hxs]
      exact sub_self _
    · have hxs_val : x.val ≠ N.s.val := fun h => hxs (Fin.ext h)
      by_cases hxt : xv = N.t
      · rw [ite_eq_left (congrArg Fin.val hxt), ite_eq_right hxs_val, Nat.cast_zero, add_zero,
          hval_cast, add_sub_right_comm, hnet_eq, hxt, ht_net]
        exact neg_add_cancel _
      · rw [ite_eq_right (fun h => hxt (Fin.ext h)), ite_eq_right hxs_val, Nat.cast_zero,
          add_zero, add_zero, hnet_eq]
        exact f.netOut_eq_zero hxs hxt
  · have hx_last : x = Fin.last n :=
      Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ x.isLt) (Nat.le_of_not_lt hx))
    subst hx_last
    have hll : extendMaxFlowFn N f (Fin.last n) (Fin.last n) = 0 := by
      simp [extendMaxFlowFn, Nat.ne_of_gt N.s.isLt]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [extendMaxFlowFn_last_castSucc, extendMaxFlowFn_castSucc_last, hll,
      Nat.cast_zero, add_zero]
    have hsum_eq : ∀ (a : Fin n),
        (∑ w : Fin n, ((if w.val = a.val then f.value.toNat else 0 : ℕ) : ℤ)) =
          (f.value.toNat : ℤ) := fun a => by
      rw [Finset.sum_eq_single a
        (fun w _ hne => by simp [show w.val ≠ a.val from fun h => hne (Fin.ext h)])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp
    rw [hsum_eq N.s, hsum_eq N.t, sub_self]

private def extendMaxFlow (hst : N.s ≠ N.t) (f : N.Flow) (hnonneg : 0 ≤ f.value) :
    (ofMaxFlowInstance N).toCostNetwork.Flow where
  toFun := extendMaxFlowFn N f
  le_cap := extendMaxFlow_le_cap N hst f hnonneg
  balance_eq := extendMaxFlow_balance_eq N hst f hnonneg

private theorem isMaxFlow_restrictMaxFlow_of_isMinCost
    {g : (ofMaxFlowInstance N).toCostNetwork.Flow} (hgmin : g.IsMinCost) :
    (restrictMaxFlow N g).IsMaxFlow := by
  intro h
  by_cases hst : N.s = N.t
  · rw [h.value_eq_zero_of_s_eq_t hst, (restrictMaxFlow N g).value_eq_zero_of_s_eq_t hst]
  · have hval_f : (restrictMaxFlow N g).value = (g (Fin.last n) N.s.castSucc : ℤ) :=
      flow_castSucc_balance_of_ne_t N g hst
    by_cases hneg : h.value < 0
    · exact hval_f.symm ▸ hneg.le.trans (Int.natCast_nonneg _)
    · have hnonneg : 0 ≤ h.value := not_lt.mp hneg
      have hcmp := hgmin (extendMaxFlow N hst h hnonneg)
      rw [totalCost_ofMaxFlowInstance N hst g,
        totalCost_ofMaxFlowInstance N hst (extendMaxFlow N hst h hnonneg)] at hcmp
      have hext_rs : (extendMaxFlow N hst h hnonneg) (Fin.last n) N.s.castSucc = h.value.toNat := by
        simp [extendMaxFlow, extendMaxFlowFn]
      rw [hext_rs, Int.toNat_of_nonneg hnonneg, neg_le_neg_iff] at hcmp
      exact hval_f.symm ▸ hcmp

/-- **Exact `O(n³ log(n + 2))` deterministic Word-RAM maximum flow via cost scaling:**
running `program` on `ofMaxFlowInstance N` halts in `mcfTime (n + 1) 1` instructions
and outputs an exact maximum `s`–`t` flow on `N`. -/
theorem maxFlow_of_costScaling {w : ℕ} (hw : Fits w (ofMaxFlowInstance N).wordBound) :
    (∃ steps ≤ mcfTime (n + 1) 1,
      ExecutesList w program (.init (ofMaxFlowInstance N).encode)
        (ofMaxFlowInstance N).answerWords steps) ∧
      ∃ res, (ofMaxFlowInstance N).solve = some res ∧
        ∃ f : N.Flow,
          (∀ u v : Fin n,
            f u v = res.fst ⟨u.val, Nat.lt_succ_of_lt u.isLt⟩
              ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩) ∧
          f.IsMaxFlow := by
  have hin := inputFits_ofMaxFlowInstance N hw
  obtain ⟨steps, hle, hex⟩ := program_spec (ofMaxFlowInstance N) hw hin
  have hle1 : steps ≤ mcfTime (n + 1) 1 :=
    hle.trans (mcfTime_mono_cost (maxAbsCost_ofMaxFlowInstance_le_one N))
  have hfeas : Nonempty (ofMaxFlowInstance N).toCostNetwork.Flow :=
    ⟨CostNetwork.Flow.zero _ fun _ => rfl⟩
  have hne_none : (ofMaxFlowInstance N).solve ≠ none :=
    mt (CostFlowInstance.solve_eq_none_iff _).mp (not_not.mpr hfeas)
  cases hsol : (ofMaxFlowInstance N).solve with
  | none => exact absurd hsol hne_none
  | some res =>
    obtain ⟨g, hgeq, hgmin, _, _⟩ := CostFlowInstance.solve_some_isMinCost hsol
    exact ⟨⟨steps, hle1, hex⟩, res, rfl, restrictMaxFlow N g,
      fun u v => congrFun (congrFun hgeq u.castSucc) v.castSucc,
      isMaxFlow_restrictMaxFlow_of_isMinCost N hgmin⟩

end MaxFlowSpecialization

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
