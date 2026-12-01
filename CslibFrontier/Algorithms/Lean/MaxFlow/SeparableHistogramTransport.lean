/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.MaxFlow.MinCostFlow
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Separable grid transport as a layered minimum-cost flow

Integral transport between histograms on the grid `{0, …, L - 1}^d` under an additively separable
cost `c(a, b) = ∑ s, cₛ(aₛ, bₛ)` has the same costs as integral flow on a network with `d + 1`
layers, in which the arcs from layer `s` to layer `s + 1` change only coordinate `s`. The network
has `(d + 1) L ^ d` vertices and `d L ^ (d + 1)` arcs of positive capacity, against `L ^ (2 * d)`
arcs for the bipartite transportation graph.

Every integral plan induces a flow of the same cost (`totalCost_flowOfIntegralPlan`), and for every
flow there is an integral plan of the same cost (`exists_integralPlan_of_flow`). Moreover a
minimum-cost flow costs at most any real coupling of the two histograms
(`totalCost_le_realCoupling_of_isMinCost`).

These results are a step after [AuricchioEtAl2018] (Section 3, Theorem 1, and its `d`-dimensional
separable form in the Additional Material): they give the source's equality of costs for natural
number histograms, flows, plans and costs. The source has probability measures, real flows and
plans, costs in `[0, ∞]` and uncapacitated arcs; here the arcs have capacity `k + 1` for total mass
`k`, which no feasible flow attains.

## Main definitions

* `Cslib.Algorithms.Lean.MaxFlow.IsIntegralTransportPlan`: integral transport plans with row sums
  `p` and column sums `q`.
* `Cslib.Algorithms.Lean.MaxFlow.separablePairCost`,
  `Cslib.Algorithms.Lean.MaxFlow.separablePlanCost`: the separable cost of a pair of grid points
  and of a plan.
* `Cslib.Algorithms.Lean.MaxFlow.separableGridCostNetwork`: the layered cost network.
* `Cslib.Algorithms.Lean.MaxFlow.layerHybridPoint`: the point of layer `t` between two grid points.
* `Cslib.Algorithms.Lean.MaxFlow.flowOfIntegralPlan`: the flow induced by an integral plan
  (`flowOfIntegralPlan_apply`).

## Main results

* `Cslib.Algorithms.Lean.MaxFlow.totalCost_flowOfIntegralPlan`: the flow induced by a plan has the
  cost of the plan.
* `Cslib.Algorithms.Lean.MaxFlow.exists_integralPlan_of_flow`: for every feasible flow there is
  an integral plan of the same cost.
* `Cslib.Algorithms.Lean.MaxFlow.flow_le_supply_on_separableGridCostNetwork`: a feasible flow
  carries at most `k` units on every arc.
* `Cslib.Algorithms.Lean.MaxFlow.totalCost_le_realCoupling_of_isMinCost`: a minimum-cost flow costs
  at most every real coupling.

## References

* [G. Auricchio, F. Bassetti, S. Gualandi and M. Veneroni, *Computing Kantorovich-Wasserstein
  Distances on d-dimensional histograms using (d+1)-partite graphs*][AuricchioEtAl2018]
-/

public section

namespace Cslib.Algorithms.Lean.MaxFlow

open Finset

/-- An integral transport plan between nonnegative integer histograms `p, q` on `(Fin d → Fin L)`
is a matrix `M` with row sums `p` and column sums `q`. -/
structure IsIntegralTransportPlan {d L : ℕ} (p q : (Fin d → Fin L) → ℕ)
    (M : (Fin d → Fin L) → (Fin d → Fin L) → ℕ) : Prop where
  /-- Row-sum marginal constraint `∑ b, M a b = p a`. -/
  row_sum : ∀ a, ∑ b, M a b = p a
  /-- Column-sum marginal constraint `∑ a, M a b = q b`. -/
  col_sum : ∀ b, ∑ a, M a b = q b

/-- Additively separable cost `∑ s : Fin d, coordCost s (a s) (b s)` between grid points `a, b`. -/
@[expose] def separablePairCost {d L : ℕ} (coordCost : Fin d → Fin L → Fin L → ℕ)
    (a b : Fin d → Fin L) : ℕ :=
  ∑ s : Fin d, coordCost s (a s) (b s)

/-- Total cost of an integral transport plan `M` under `separablePairCost coordCost`. -/
@[expose] def separablePlanCost {d L : ℕ} (coordCost : Fin d → Fin L → Fin L → ℕ)
    (M : (Fin d → Fin L) → (Fin d → Fin L) → ℕ) : ℕ :=
  ∑ a, ∑ b, M a b * separablePairCost coordCost a b

/-- Hybrid grid point after routing coordinates `0, …, t - 1` from `a` to `b`:
coordinates `< t.val` equal `b`, and coordinates `≥ t.val` equal `a`. -/
@[expose] def layerHybridPoint {d L : ℕ} (a b : Fin d → Fin L) (t : Fin (d + 1)) : Fin d → Fin L :=
  fun j => if j.val < t.val then b j else a j

@[simp]
theorem layerHybridPoint_zero {d L : ℕ} (a b : Fin d → Fin L) :
    layerHybridPoint a b 0 = a := by
  funext j
  simp [layerHybridPoint]

@[simp]
theorem layerHybridPoint_last {d L : ℕ} (a b : Fin d → Fin L) :
    layerHybridPoint a b (Fin.last d) = b := by
  funext j
  simp [layerHybridPoint, j.isLt]

theorem layerHybridPoint_succ {d L : ℕ} (a b : Fin d → Fin L) (s : Fin d) :
    layerHybridPoint a b s.succ = Function.update (layerHybridPoint a b s.castSucc) s (b s) := by
  funext j
  by_cases hjs : j = s
  · subst hjs
    simp [layerHybridPoint]
  · have hval : j.val ≠ s.val := fun h => hjs (Fin.ext h)
    have hiff : (j.val < s.val + 1) ↔ (j.val < s.val) := by omega
    simp only [layerHybridPoint, Fin.val_succ, Fin.val_castSucc, Function.update_of_ne hjs, hiff]

/-- For some `s`, `u` is in layer `s`, `v` is in layer `s + 1` and they differ at most in
coordinate `s`. -/
@[expose] def IsLayerStep {d L : ℕ} (u v : Fin (d + 1) × (Fin d → Fin L)) : Prop :=
  ∃ s : Fin d, u.1 = s.castSucc ∧ v.1 = s.succ ∧ ∀ j : Fin d, j ≠ s → u.2 j = v.2 j

instance instDecidableIsLayerStep {d L : ℕ} (u v : Fin (d + 1) × (Fin d → Fin L)) :
    Decidable (IsLayerStep u v) := by
  unfold IsLayerStep
  infer_instance

/-- `u → v` is a layer step iff `v` lies one layer after `u` and the two points agree outside the
coordinate numbered by the layer of `u`. -/
theorem isLayerStep_iff {d L : ℕ} {u v : Fin (d + 1) × (Fin d → Fin L)} :
    IsLayerStep u v ↔
      u.1.val < d ∧ v.1.val = u.1.val + 1 ∧ ∀ j : Fin d, j.val ≠ u.1.val → u.2 j = v.2 j := by
  constructor
  · rintro ⟨s, hu, hv, hj⟩
    refine ⟨by simp [hu], by simp [hu, hv], fun j hne => hj j ?_⟩
    intro heq
    apply hne
    simp [hu, heq]
  · rintro ⟨hlt, hv, hj⟩
    refine ⟨⟨u.1.val, hlt⟩, Fin.ext rfl, Fin.ext hv, fun j hne => hj j (Fin.val_ne_of_ne hne)⟩

/-- The $(d + 1)$-layer `CostNetwork` on `Fin (d + 1) × (Fin d → Fin L)` for histograms `p, q`
of total mass `k` and coordinate costs `coordCost`. Layer steps have capacity `k + 1`, which no
feasible flow attains (`flow_le_supply_on_separableGridCostNetwork`). -/
@[expose] def separableGridCostNetwork {d L : ℕ} (k : ℕ) (p q : (Fin d → Fin L) → ℕ)
    (coordCost : Fin d → Fin L → Fin L → ℕ) :
    CostNetwork (Fin (d + 1) × (Fin d → Fin L)) ℤ where
  cap u v := if IsLayerStep u v then k + 1 else 0
  cost u v :=
    if h : IsLayerStep u v then
      have hs : u.1.val < d := (isLayerStep_iff.mp h).1
      (coordCost ⟨u.1.val, hs⟩ (u.2 ⟨u.1.val, hs⟩) (v.2 ⟨u.1.val, hs⟩) : ℤ)
    else 0
  balance u :=
    (if u.1 = 0 then (p u.2 : ℤ) else 0) - (if u.1 = Fin.last d then (q u.2 : ℤ) else 0)

@[simp]
theorem separableGridCostNetwork_cost_step {d L : ℕ} (k : ℕ) (p q : (Fin d → Fin L) → ℕ)
    (coordCost : Fin d → Fin L → Fin L → ℕ) (s : Fin d) (x : Fin d → Fin L) (c : Fin L) :
    (separableGridCostNetwork k p q coordCost).cost
      (s.castSucc, x) (s.succ, Function.update x s c) =
      (coordCost s (x s) c : ℤ) := by
  have hstep : IsLayerStep (s.castSucc, x) (s.succ, Function.update x s c) :=
    ⟨s, rfl, rfl, fun j hj => (Function.update_of_ne hj c x).symm⟩
  have hs_eq : (⟨(s.castSucc).val, (isLayerStep_iff.mp hstep).1⟩ : Fin d) = s := Fin.ext rfl
  simp only [separableGridCostNetwork, dite_eq_left_of_eq_true (eq_true hstep), hs_eq,
    Function.update_self]

/-- Arc flow that routes `M a b` units from `a` to `b` along the path of hybrid points, for every
pair `a, b`. -/
private def pathFlow {d L : ℕ} (M : (Fin d → Fin L) → (Fin d → Fin L) → ℕ)
    (u v : Fin (d + 1) × (Fin d → Fin L)) : ℕ :=
  ∑ a, ∑ b, ∑ s : Fin d,
    if u = (s.castSucc, layerHybridPoint a b s.castSucc) ∧
      v = (s.succ, layerHybridPoint a b s.succ) then M a b else 0

/-- A weighted sum of `pathFlow M` over all arcs is the weighted sum along the paths. -/
private theorem sum_pathFlow {d L : ℕ} (M : (Fin d → Fin L) → (Fin d → Fin L) → ℕ)
    (w : Fin (d + 1) × (Fin d → Fin L) → Fin (d + 1) × (Fin d → Fin L) → ℤ) :
    ∑ u, ∑ v, (pathFlow M u v : ℤ) * w u v =
      ∑ a, ∑ b, (M a b : ℤ) * ∑ s : Fin d,
        w (s.castSucc, layerHybridPoint a b s.castSucc)
          (s.succ, layerHybridPoint a b s.succ) := by
  simp only [pathFlow, Nat.cast_sum, Finset.sum_mul, Nat.cast_ite, ite_and, ite_mul, Nat.cast_zero,
    zero_mul]
  simp_rw [Finset.sum_comm (s := (univ : Finset (Fin (d + 1) × (Fin d → Fin L))))
      (t := (univ : Finset (Fin d → Fin L))),
    Finset.sum_comm (s := (univ : Finset (Fin (d + 1) × (Fin d → Fin L))))
      (t := (univ : Finset (Fin d)))]
  simp [Finset.mul_sum]

private theorem isLayerStep_layerHybridPoint {d L : ℕ} (a b : Fin d → Fin L) (s : Fin d) :
    IsLayerStep (s.castSucc, layerHybridPoint a b s.castSucc)
      (s.succ, layerHybridPoint a b s.succ) :=
  ⟨s, rfl, rfl, fun j hj => by simp [layerHybridPoint_succ, hj]⟩

private theorem sum_castSucc_sub_succ {d : ℕ} {A : Type*} [AddCommGroup A] (F : Fin (d + 1) → A) :
    ∑ s : Fin d, (F s.castSucc - F s.succ) = F 0 - F (Fin.last d) := by
  rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add, ← Fin.sum_univ_castSucc,
    Fin.sum_univ_succ]

private theorem balance_pathFlow {d L k : ℕ} {p q : (Fin d → Fin L) → ℕ}
    {M : (Fin d → Fin L) → (Fin d → Fin L) → ℕ} (hM : IsIntegralTransportPlan p q M)
    (coordCost : Fin d → Fin L → Fin L → ℕ) (x : Fin (d + 1) × (Fin d → Fin L)) :
    (∑ w, (pathFlow M x w : ℤ)) - ∑ u, (pathFlow M u x : ℤ) =
      (separableGridCostNetwork k p q coordCost).balance x := by
  have h := sum_pathFlow M fun u v => (if u = x then 1 else 0) - if v = x then 1 else 0
  have tel a b := sum_castSucc_sub_succ fun t =>
    if (t, layerHybridPoint a b t) = x then (1 : ℤ) else 0
  simp only [layerHybridPoint_zero, layerHybridPoint_last] at tel
  simp only [tel, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero] at h
  rw [Finset.sum_comm (f := fun u v => if u = x then (pathFlow M u v : ℤ) else 0),
    Finset.sum_comm (f := fun a b => if (Fin.last d, b) = x then (M a b : ℤ) else 0)] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [h]
  obtain ⟨t, z⟩ := x
  simp only [separableGridCostNetwork, Prod.mk.injEq, ite_and, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Nat.cast_sum,
    hM.row_sum, hM.col_sum, eq_comm (a := t)]

/-- The flow on `separableGridCostNetwork k p q coordCost` that an integral transport plan `M` of
total mass `k` induces: each unit moved from `a` to `b` changes coordinate `s` from `a s` to `b s`
between layers `s` and `s + 1`. -/
def flowOfIntegralPlan {d L k : ℕ} {p q : (Fin d → Fin L) → ℕ}
    (coordCost : Fin d → Fin L → Fin L → ℕ)
    {M : (Fin d → Fin L) → (Fin d → Fin L) → ℕ}
    (hM : IsIntegralTransportPlan p q M) (hk : ∑ a, p a = k) :
    (separableGridCostNetwork k p q coordCost).Flow where
  toFun := pathFlow M
  balance_eq := balance_pathFlow hM coordCost
  le_cap u v := by
    by_cases h : IsLayerStep u v
    · simp only [separableGridCostNetwork, h, ↓reduceIte]
      refine Nat.le_succ_of_le (le_of_le_of_eq (Finset.sum_le_sum fun a _ =>
        Finset.sum_le_sum fun b _ => ?_) ((Finset.sum_congr rfl fun a _ => hM.row_sum a).trans hk))
      obtain ⟨s, hu, -, -⟩ := h
      rw [Finset.sum_eq_single s]
      · split_ifs <;> omega
      · rintro s' - hne
        refine ite_eq_right fun ⟨h1, _⟩ => hne (Fin.castSucc_injective _ ?_)
        rw [← hu, h1]
      · simp
    · simp only [separableGridCostNetwork, h, ↓reduceIte, Nat.le_zero, pathFlow]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        Finset.sum_eq_zero fun s _ => ite_eq_right ?_
      rintro ⟨rfl, rfl⟩
      exact h (isLayerStep_layerHybridPoint a b s)

/-- The flow induced by `M` on an arc counts the units whose path of hybrid points uses the arc. -/
theorem flowOfIntegralPlan_apply {d L k : ℕ} {p q : (Fin d → Fin L) → ℕ}
    {M : (Fin d → Fin L) → (Fin d → Fin L) → ℕ} (hM : IsIntegralTransportPlan p q M)
    (hk : ∑ a, p a = k) (coordCost : Fin d → Fin L → Fin L → ℕ)
    (u v : Fin (d + 1) × (Fin d → Fin L)) :
    flowOfIntegralPlan coordCost hM hk u v = ∑ a, ∑ b, ∑ s : Fin d,
      if u = (s.castSucc, layerHybridPoint a b s.castSucc) ∧
        v = (s.succ, layerHybridPoint a b s.succ) then M a b else 0 := by
  rfl

/-- The flow induced by an integral transport plan `M` has the cost of `M`. -/
theorem totalCost_flowOfIntegralPlan {d L k : ℕ} {p q : (Fin d → Fin L) → ℕ}
    (coordCost : Fin d → Fin L → Fin L → ℕ)
    {M : (Fin d → Fin L) → (Fin d → Fin L) → ℕ}
    (hM : IsIntegralTransportPlan p q M) (hk : ∑ a, p a = k) :
    (flowOfIntegralPlan coordCost hM hk).totalCost = (separablePlanCost coordCost M : ℤ) := by
  simp only [CostNetwork.Flow.totalCost, nsmul_eq_mul, separablePlanCost, separablePairCost]
  refine (sum_pathFlow M (separableGridCostNetwork k p q coordCost).cost).trans ?_
  simp only [layerHybridPoint_succ, separableGridCostNetwork_cost_step]
  simp [layerHybridPoint]

private theorem isLayerStep_of_flow_ne_zero {d L k : ℕ} {p q : (Fin d → Fin L) → ℕ}
    {coordCost : Fin d → Fin L → Fin L → ℕ} (f : (separableGridCostNetwork k p q coordCost).Flow)
    {u v : Fin (d + 1) × (Fin d → Fin L)} (h : f u v ≠ 0) : IsLayerStep u v := by
  by_contra hns
  have hle := f.le_cap u v
  simp only [separableGridCostNetwork, hns, ↓reduceIte] at hle
  omega

/-- Every feasible flow on `separableGridCostNetwork k p q coordCost` with `∑ a, p a = k` carries
at most `k` units on every arc, so no layer arc is saturated. -/
theorem flow_le_supply_on_separableGridCostNetwork {d L k : ℕ} {p q : (Fin d → Fin L) → ℕ}
    {coordCost : Fin d → Fin L → Fin L → ℕ} (hk : ∑ a, p a = k)
    (f : (separableGridCostNetwork k p q coordCost).Flow)
    (u v : Fin (d + 1) × (Fin d → Fin L)) :
    f u v ≤ k := by
  by_cases h0 : f u v = 0
  · omega
  obtain ⟨s, hu, hv, -⟩ := isLayerStep_of_flow_ne_zero f h0
  let S : Finset (Fin (d + 1) × (Fin d → Fin L)) := univ.filter fun w => w.1 ≤ s.castSucc
  have hin : ∑ w ∈ S, ∑ z ∈ Sᶜ, (f z w : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun w hw => Finset.sum_eq_zero fun z hz => ?_
    by_contra hne
    obtain ⟨r, hz', hw', -⟩ := isLayerStep_of_flow_ne_zero f (by exact_mod_cast hne)
    simp only [S, mem_compl, mem_filter_univ, hw', hz', Fin.le_def, Fin.val_succ,
      Fin.val_castSucc] at hw hz
    omega
  have hbal : ∑ w ∈ S, (separableGridCostNetwork k p q coordCost).balance w = k := by
    simp only [S, Finset.sum_filter, Fintype.sum_prod_type, separableGridCostNetwork]
    rw [Finset.sum_eq_single 0 (fun t _ ht => ?_) (by simp)]
    · have : (0 : Fin (d + 1)) ≠ Fin.last d := (Fin.zero_le _).trans_lt s.castSucc_lt_last |>.ne
      simp [this, ← hk]
    · refine Finset.sum_eq_zero fun x _ => ?_
      split_ifs with hts hl <;> simp_all [Fin.le_def]
      omega
  have hcut := f.sum_cut_sub_sum_cut S
  rw [hin, hbal, sub_zero] at hcut
  have hu' : u ∈ S := by simp [S, hu]
  have hv' : v ∈ Sᶜ := by simp [S, hv]
  have h1 : (f u v : ℤ) ≤ ∑ z ∈ Sᶜ, (f u z : ℤ) :=
    Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) hv'
  have h2 : ∑ z ∈ Sᶜ, (f u z : ℤ) ≤ ∑ w ∈ S, ∑ z ∈ Sᶜ, (f w z : ℤ) :=
    Finset.single_le_sum (f := fun w => ∑ z ∈ Sᶜ, (f w z : ℤ))
      (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hu'
  exact_mod_cast (h1.trans h2).trans hcut.le

/-- Two integral marginals of equal total mass have an integral coupling. -/
private theorem exists_natCoupling {A B : Type*} [Fintype A] [Fintype B]
    {r : A → ℕ} {c : B → ℕ} (h : ∑ a, r a = ∑ b, c b) :
    ∃ K : A → B → ℕ, (∀ a, ∑ b, K a b = r a) ∧ ∀ b, ∑ a, K a b = c b := by
  classical
  let e : (Σ a, Fin (r a)) ≃ Σ b, Fin (c b) := Fintype.equivOfCardEq (by simpa using h)
  refine ⟨fun a b => (univ.filter fun x : Fin (r a) => (e ⟨a, x⟩).1 = b).card, fun a => ?_,
    fun b => ?_⟩
  · simpa using (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (r a))))
      (t := (univ : Finset B)) (f := fun x => (e ⟨a, x⟩).1) (fun _ _ => by simp)).symm
  · simp only [Finset.card_filter]
    rw [← Fintype.sum_sigma' (f := fun a (x : Fin (r a)) => if (e ⟨a, x⟩).1 = b then 1 else 0),
      e.sum_comp (fun y => if y.1 = b then 1 else 0), Fintype.sum_sigma]
    simp [apply_ite Finset.card]

private theorem sum_flow_out {d L k : ℕ} {p q : (Fin d → Fin L) → ℕ}
    {coordCost : Fin d → Fin L → Fin L → ℕ} (f : (separableGridCostNetwork k p q coordCost).Flow)
    (s : Fin d) (x : Fin d → Fin L) {A : Type*} [AddCommMonoid A]
    (w : Fin (d + 1) × (Fin d → Fin L) → A) :
    ∑ v, f (s.castSucc, x) v • w v = ∑ y, f (s.castSucc, x) (s.succ, y) • w (s.succ, y) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s.succ (fun t _ ht => ?_) (by simp)]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [show f (s.castSucc, x) (t, y) = 0 from ?_, zero_nsmul]
  by_contra h
  obtain ⟨r, hr, ht', -⟩ := isLayerStep_of_flow_ne_zero f h
  exact ht (ht'.trans (congrArg Fin.succ (Fin.castSucc_injective _ hr).symm))

private theorem sum_flow_in {d L k : ℕ} {p q : (Fin d → Fin L) → ℕ}
    {coordCost : Fin d → Fin L → Fin L → ℕ} (f : (separableGridCostNetwork k p q coordCost).Flow)
    (s : Fin d) (y : Fin d → Fin L) :
    ∑ u, f u (s.succ, y) = ∑ x, f (s.castSucc, x) (s.succ, y) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s.castSucc (fun t _ ht => ?_) (by simp)]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_contra h
  obtain ⟨r, ht', hr, -⟩ := isLayerStep_of_flow_ne_zero f h
  exact ht (ht'.trans (congrArg Fin.castSucc (Fin.succ_injective _ hr).symm))

private theorem eq_update_of_flow_ne_zero {d L k : ℕ} {p q : (Fin d → Fin L) → ℕ}
    {coordCost : Fin d → Fin L → Fin L → ℕ} (f : (separableGridCostNetwork k p q coordCost).Flow)
    {s : Fin d} {x y : Fin d → Fin L} (h : f (s.castSucc, x) (s.succ, y) ≠ 0) :
    y = Function.update x s (y s) := by
  obtain ⟨r, hr, -, hstep⟩ := isLayerStep_of_flow_ne_zero f h
  obtain rfl : s = r := Fin.castSucc_injective _ hr
  exact Function.eq_update_iff.mpr ⟨rfl, fun j hj => (hstep j hj).symm⟩

/-- For every feasible flow on `separableGridCostNetwork` there is an integral transport plan of the
same cost. -/
theorem exists_integralPlan_of_flow {d L k : ℕ} {p q : (Fin d → Fin L) → ℕ}
    {coordCost : Fin d → Fin L → Fin L → ℕ} (f : (separableGridCostNetwork k p q coordCost).Flow) :
    ∃ M, IsIntegralTransportPlan p q M ∧ (separablePlanCost coordCost M : ℤ) = f.totalCost := by
  -- Compose the layers one at a time, keeping the coordinates not yet routed equal.
  have key (t : Fin (d + 1)) : ∃ W : (Fin d → Fin L) → (Fin d → Fin L) → ℕ,
      (∀ a, ∑ x, W a x = p a) ∧
      (∀ x, ∑ a, W a x = ∑ v, f (t, x) v + if t = Fin.last d then q x else 0) ∧
      (∀ a x, W a x ≠ 0 → ∀ j : Fin d, t ≤ j.castSucc → x j = a j) ∧
      ∀ j : Fin d, j.castSucc < t → ∑ a, ∑ x, W a x * coordCost j (a j) (x j) =
        ∑ x, ∑ y, f (j.castSucc, x) (j.succ, y) * coordCost j (x j) (y j) := by
    induction t using Fin.induction with
    | zero =>
      refine ⟨fun a x => if a = x then p a else 0, by simp, fun x => ?_, ?_, by simp⟩
      · have hb := f.balance_eq (0, x)
        have h0 : ∑ u, (f u (0, x) : ℤ) = 0 := Finset.sum_eq_zero fun u _ => by
          by_contra h
          obtain ⟨r, -, hr, -⟩ := isLayerStep_of_flow_ne_zero f (by exact_mod_cast h)
          exact Fin.succ_ne_zero r hr.symm
        simp only [separableGridCostNetwork, ↓reduceIte, h0, sub_zero] at hb
        simp only [Finset.sum_ite_eq', mem_univ, ↓reduceIte]
        zify
        split_ifs at hb ⊢ <;> linarith
      · intro a x h j _
        simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at h
        rw [h.1]
    | succ s ih =>
      obtain ⟨W, hrow, hcol, hsupp, hcost⟩ := ih
      have hout x : ∑ a, W a x = ∑ y, f (s.castSucc, x) (s.succ, y) := by
        simpa [s.castSucc_lt_last.ne] using (hcol x).trans
          (by simpa [s.castSucc_lt_last.ne] using sum_flow_out f s x fun _ => (1 : ℕ))
      choose K hKrow hKcol using fun x => exists_natCoupling (hout x)
      have hKW x a y (h : K x a y ≠ 0) : W a x ≠ 0 := by
        have := Finset.single_le_sum (f := K x a) (fun _ _ => Nat.zero_le _) (mem_univ y)
        rw [hKrow] at this; omega
      have hKf x a y (h : K x a y ≠ 0) (j : Fin d) (hj : j ≠ s) : y j = x j := by
        have := Finset.single_le_sum (f := fun a => K x a y) (fun _ _ => Nat.zero_le _) (mem_univ a)
        rw [hKcol] at this
        rw [eq_update_of_flow_ne_zero f (s := s) (x := x) (y := y) (by omega),
          Function.update_of_ne hj]
      refine ⟨fun a y => ∑ x, K x a y, fun a => ?_, fun y => ?_, fun a y h j hj => ?_,
        fun j hj => ?_⟩
      · rw [Finset.sum_comm, ← hrow a]
        exact Finset.sum_congr rfl fun x _ => hKrow x a
      · rw [Finset.sum_comm, Finset.sum_congr rfl fun x _ => hKcol x y, ← sum_flow_in]
        have hb := f.balance_eq (s.succ, y)
        simp only [separableGridCostNetwork, Fin.succ_ne_zero, ↓reduceIte] at hb
        zify
        split_ifs at hb ⊢ <;> linarith
      · obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        rw [hKf x a y hx j fun e => by simp [e] at hj]
        exact hsupp a x (hKW x a y hx) j (s.castSucc_lt_succ.le.trans hj)
      · simp only [Finset.sum_mul]
        rcases (Fin.castSucc_lt_succ_iff.mp hj).eq_or_lt with rfl | hlt
        · calc _ = ∑ a, ∑ y, ∑ x, K x a y * coordCost j (x j) (y j) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun y _ =>
                  Finset.sum_congr rfl fun x _ => ?_
                by_cases h : K x a y = 0
                · simp [h]
                · rw [hsupp a x (hKW x a y h) j le_rfl]
            _ = _ := by
                simp_rw [← hKcol, Finset.sum_mul]
                rw [Finset.sum_comm]
                conv_rhs => rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun y _ => Finset.sum_comm
        · rw [← hcost j (by simpa using hlt)]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← hKrow, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h : K x a y = 0
          · simp [h]
          · rw [hKf x a y h j hlt.ne]
  obtain ⟨M, hrow, hcol, -, hcost⟩ := key (Fin.last d)
  have hlast x v : f (Fin.last d, x) v = 0 := by
    by_contra h
    obtain ⟨r, hr, -, -⟩ := isLayerStep_of_flow_ne_zero f h
    exact r.castSucc_lt_last.ne hr.symm
  refine ⟨M, ⟨hrow, fun b => by simp [hcol, hlast]⟩, ?_⟩
  rw [CostNetwork.Flow.totalCost, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  simp only [hlast, zero_nsmul, Finset.sum_const_zero, add_zero, sum_flow_out]
  simp only [separablePlanCost, separablePairCost, Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (univ : Finset (Fin d → Fin L))) (t := (univ : Finset (Fin d)))]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hcost s s.castSucc_lt_last]
  push_cast
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : f (s.castSucc, x) (s.succ, y) = 0
  · simp [h]
  · rw [nsmul_eq_mul, eq_update_of_flow_ne_zero f h, separableGridCostNetwork_cost_step,
      Function.update_self]

/-- A minimum-cost integral flow on `separableGridCostNetwork k p q coordCost` (`∑ a, p a = k`)
costs at most every nonnegative real coupling `W` of `p` and `q`. -/
theorem totalCost_le_realCoupling_of_isMinCost {d L k : ℕ} {p q : (Fin d → Fin L) → ℕ}
    {coordCost : Fin d → Fin L → Fin L → ℕ} (hk : ∑ a, p a = k)
    {f : (separableGridCostNetwork k p q coordCost).Flow} (hf : f.IsMinCost)
    {W : (Fin d → Fin L) → (Fin d → Fin L) → ℝ}
    (hW_nn : ∀ a b, 0 ≤ W a b)
    (hW_row : ∀ a, ∑ b, W a b = (p a : ℝ))
    (hW_col : ∀ b, ∑ a, W a b = (q b : ℝ)) :
    (f.totalCost : ℝ) ≤ ∑ a, ∑ b, W a b * (separablePairCost coordCost a b : ℝ) := by
  let N := separableGridCostNetwork k p q coordCost
  obtain ⟨π, hcs⟩ := (CostNetwork.isMinCost_iff_exists_compSlackness (M := N) (f := f)).mp hf
  -- No layer arc is saturated, so every layer arc has nonnegative reduced cost.
  have hred {u v} (h : IsLayerStep u v) : 0 ≤ N.cost u v + π u - π v := by
    refine hcs.1 u v ?_
    have hle := flow_le_supply_on_separableGridCostNetwork hk f u v
    simp only [N, separableGridCostNetwork, h, ↓reduceIte]
    omega
  have hpair (a b : Fin d → Fin L) :
      π (Fin.last d, b) - π (0, a) ≤ (separablePairCost coordCost a b : ℤ) := by
    have htel := sum_castSucc_sub_succ fun t => π (t, layerHybridPoint a b t)
    have hsum := Finset.sum_nonneg (s := univ) fun s _ => hred (isLayerStep_layerHybridPoint a b s)
    simp only [N, layerHybridPoint_succ, separableGridCostNetwork_cost_step, add_sub_assoc,
      Finset.sum_add_distrib] at hsum
    simp only [← layerHybridPoint_succ, htel, layerHybridPoint_zero, layerHybridPoint_last] at hsum
    simp only [layerHybridPoint, Fin.val_castSucc, lt_self_iff_false, ↓reduceIte] at hsum
    rw [separablePairCost, Nat.cast_sum]
    linarith
  -- Complementary slackness makes the reduced cost vanish wherever `f` is positive.
  have hdual : f.totalCost + ∑ u, N.balance u * π u = 0 := by
    simp only [← smul_eq_mul, ← N.sum_balance_smul_potential f π, CostNetwork.Flow.totalCost,
      ← Finset.sum_add_distrib, ← nsmul_add, ← add_sub_assoc]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases h0 : f u v = 0
    · simp [h0]
    · rw [le_antisymm (hcs.2 u v (Nat.pos_of_ne_zero h0))
        (hred (isLayerStep_of_flow_ne_zero f h0)), nsmul_zero]
  have hcost : f.totalCost = ∑ b, (q b : ℤ) * π (Fin.last d, b) - ∑ a, (p a : ℤ) * π (0, a) := by
    simp only [N, separableGridCostNetwork, sub_mul, ite_mul, zero_mul, Fintype.sum_prod_type,
      Finset.sum_sub_distrib, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
      mem_univ, ↓reduceIte] at hdual
    exact (eq_neg_of_add_eq_zero_left hdual).trans (neg_sub _ _)
  calc (f.totalCost : ℝ)
      = ∑ a, ∑ b, W a b * ((π (Fin.last d, b) : ℝ) - π (0, a)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hW_row]
        rw [Finset.sum_comm, hcost]
        simp_rw [← Finset.sum_mul, hW_col]
        push_cast
        rfl
    _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left (mod_cast hpair a b) (hW_nn a b)

end Cslib.Algorithms.Lean.MaxFlow
