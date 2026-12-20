/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Market.Basic
public import CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith

/-!
# Spending-constraint utilities and piecewise-linear concave Fisher markets

This module formalizes Exercises 5.3, 5.4, and 5.5 of [Vazirani2007] (Chapter 5, pp. 133–134)
on spending-constraint utility functions in Fisher's market model and their fixed-point relation to
separable piecewise-linear concave (PLC) Fisher markets:

1. **Spending-constraint Fisher markets (`SpendingConstraintMarket`, Exercise 5.3, p. 133):**
   Each buyer `i : I` has budget `budget i ≥ 0` and, for each good `g : G`, a finite list of
   budget segments (`SpendingSegment`, with marginal utility rate `rate ≥ 0` per unit of good `g`
   and maximum spendable budget `cap ≥ 0`, representing a nonincreasing step rate function
   `r_{i g} : [0, e_i] → ℝ_+`). At positive prices `p : G → ℝ`, spending `s` on a segment yields
   utility `(rate / p g) * s`.
   * **Exercise 5.3(a) (Optimal bundle algorithm):** `optimalSpending` sorts buyer `i`'s segments
     in decreasing order of bang-per-buck `rate / p g` and greedily allocates `budget i` down the
     list. We prove optimality (`optimalSpending_spec`) and the exact marginal bang-per-buck
     threshold characterization (`isOptimalSpending_iff_exists_threshold`).
   * **Exercise 5.3(b)–(c) (Equilibrium test and allocation via max-flow):** using each buyer's
     unique optimal marginal bang-per-buck `marginalBangPerBuck`, forced spending (`rate / p g > α`)
     is deducted from budgets and good revenues, and equality segments (`rate / p g = α`) populate
     the bipartite network `spendingFlowNetwork`. We prove that `p > 0` is an equilibrium price
     vector if and only if forced spending does not exceed good revenues, aggregate revenue equals
     aggregate budget, and the maximum `s`–`t` flow in `spendingFlowNetwork` saturates all
     remaining budgets (`exists_isEquilibrium_iff_isMaxRealFlow`), and explicitly construct an
     equilibrium segment allocation from any maximum flow (`allocationOfFlow_isEquilibrium`).

2. **Uniqueness of equilibrium prices (Exercise 5.4, p. 133):**
   `price_eq_of_isEquilibrium` proves that whenever every good has positive supply and every
   buyer's budget can be absorbed by positive-rate segments (`budget i ≤ ∑_{rate > 0} cap`),
   equilibrium prices of a `SpendingConstraintMarket` are unique.

3. **Fixed-point characterization of PLC Fisher equilibria (Exercise 5.5, pp. 133–134):**
   A `PLCFisherMarket` specifies separable piecewise-linear concave utilities via quantity-capped
   segments (`PLCSegment`: marginal utility `rate ≥ 0`, quantity capacity `qtyCap ≥ 0`). Given
   positive prices `p`, `PLCFisherMarket.toSpendingConstraint p` sets each segment's spending cap
   to `p g * qtyCap` (corresponding to `h_{i g}(y) = g_{i g}(y / p_g)`; note the printed typo
   `p_{ij}` for `p_j` on p. 133). We prove `isEquilibriumPrice_iff_spendingFixedPoint` and
   `isEquilibriumPrice_iff_eq_spendingEquilibrium`: `p` is an equilibrium price vector of the PLC
   market if and only if `p` is a fixed point (`p = p'`) of the spending-constraint equilibrium
   price map.

## Main definitions

* `Cslib.GameTheory.Market.SpendingSegment`,
  `Cslib.GameTheory.Market.SpendingConstraintMarket`: spending-constraint Fisher market model.
* `Cslib.GameTheory.Market.SpendingConstraintMarket.optimalSpending`,
  `Cslib.GameTheory.Market.SpendingConstraintMarket.marginalBangPerBuck`: greedy optimal bundle
  algorithm and optimal marginal bang-per-buck threshold (Exercise 5.3(a)).
* `Cslib.GameTheory.Market.SpendingConstraintMarket.SpendingFlowVertex`,
  `Cslib.GameTheory.Market.SpendingConstraintMarket.spendingFlowNetwork`,
  `Cslib.GameTheory.Market.SpendingConstraintMarket.allocationOfFlow`: bipartite equality-segment
  flow network and flow-to-allocation map (Exercise 5.3(b)–(c)).
* `Cslib.GameTheory.Market.PLCSegment`,
  `Cslib.GameTheory.Market.PLCFisherMarket`,
  `Cslib.GameTheory.Market.PLCFisherMarket.toSpendingConstraint`: separable piecewise-linear
  concave Fisher market and its price-indexed spending-constraint market (Exercise 5.5).

## Main results

* `Cslib.GameTheory.Market.SpendingConstraintMarket.optimalSpending_spec`,
  `Cslib.GameTheory.Market.SpendingConstraintMarket.isOptimalSpending_iff_exists_threshold`:
  correctness of the greedy optimal-bundle algorithm and threshold characterization
  (Exercise 5.3(a)).
* `Cslib.GameTheory.Market.SpendingConstraintMarket.exists_isEquilibrium_iff_isMaxRealFlow`,
  `Cslib.GameTheory.Market.SpendingConstraintMarket.allocationOfFlow_isEquilibrium`: max-flow
  characterization of equilibrium prices and allocation construction (Exercise 5.3(b)–(c)).
* `Cslib.GameTheory.Market.SpendingConstraintMarket.price_eq_of_isEquilibrium`: uniqueness of
  spending-constraint equilibrium prices (Exercise 5.4).
* `Cslib.GameTheory.Market.PLCFisherMarket.isEquilibriumPrice_iff_spendingFixedPoint`,
  `Cslib.GameTheory.Market.PLCFisherMarket.isEquilibriumPrice_iff_eq_spendingEquilibrium`:
  fixed-point characterization of PLC Fisher equilibrium prices (Exercise 5.5).

## References

* [Vazirani2007]
-/

public section

namespace Cslib.GameTheory.Market

open Finset Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut

/-! ### Exercise 5.3: Spending-constraint Fisher markets -/

/-- A constant-rate budget segment of a spending-constraint utility function ([Vazirani2007],
Exercise 5.3, p. 133): spending up to `cap` dollars on this segment yields utility at rate `rate`
per unit of good received (i.e., `rate / p_g` utility per dollar spent at price `p_g`). -/
structure SpendingSegment where
  /-- Marginal utility derived per unit of good received on this segment. -/
  rate : ℝ
  /-- Maximum budget spendable on this segment. -/
  cap : ℝ
  /-- Marginal utility rate is nonnegative. -/
  rate_nonneg : 0 ≤ rate
  /-- Spending capacity is nonnegative. -/
  cap_nonneg : 0 ≤ cap

/-- A **spending-constraint Fisher market** ([Vazirani2007], Exercise 5.3, p. 133): buyers `I` have
budgets `budget i ≥ 0`, goods `G` have supplies `supply g ≥ 0`, and each pair `(i, g)` has a finite
list of budget segments `segments i g` (representing a decreasing step rate function `r_{i g}`). -/
structure SpendingConstraintMarket (I G : Type*) where
  /-- Exogenous money budget `budget i` of buyer `i`. -/
  budget : I → ℝ
  /-- Available supply `supply g` of good `g`. -/
  supply : G → ℝ
  /-- Budget segments of buyer `i` for good `g`. -/
  segments : I → G → List SpendingSegment
  /-- Buyer budgets are nonnegative. -/
  budget_nonneg : ∀ i : I, 0 ≤ budget i
  /-- Good supplies are nonnegative. -/
  supply_nonneg : ∀ g : G, 0 ≤ supply g

namespace SpendingConstraintMarket

section Basic

variable {I G : Type*} (M : SpendingConstraintMarket I G)

/-- A segment index `(g, k)` for buyer `i`: good `g` paired with a valid index `k` into
`M.segments i g`. -/
abbrev Seg (i : I) := Σ g : G, Fin (M.segments i g).length

/-- The `SpendingSegment` at index `seg` for buyer `i`. -/
def segAt (i : I) (seg : M.Seg i) : SpendingSegment :=
  (M.segments i seg.fst)[seg.snd]

/-- Utility rate of segment `seg` for buyer `i`. -/
def segRate (i : I) (seg : M.Seg i) : ℝ :=
  (M.segAt i seg).rate

theorem segRate_eq (i : I) (seg : M.Seg i) :
    M.segRate i seg = (M.segments i seg.fst)[seg.snd].rate := by rfl

/-- Spending capacity of segment `seg` for buyer `i`. -/
def segCap (i : I) (seg : M.Seg i) : ℝ :=
  (M.segAt i seg).cap

theorem segCap_eq (i : I) (seg : M.Seg i) :
    M.segCap i seg = (M.segments i seg.fst)[seg.snd].cap := by rfl

theorem segRate_nonneg (i : I) (seg : M.Seg i) : 0 ≤ M.segRate i seg :=
  (M.segAt i seg).rate_nonneg

theorem segCap_nonneg (i : I) (seg : M.Seg i) : 0 ≤ M.segCap i seg :=
  (M.segAt i seg).cap_nonneg

/-- Bang-per-buck `rate / p g` of segment `seg` for buyer `i` at prices `p`. -/
noncomputable def segBpb (p : G → ℝ) (i : I) (seg : M.Seg i) : ℝ :=
  M.segRate i seg / p seg.fst

theorem segBpb_eq (p : G → ℝ) (i : I) (seg : M.Seg i) :
    M.segBpb p i seg = M.segRate i seg / p seg.fst := by rfl

theorem segBpb_nonneg {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) (i : I) (seg : M.Seg i) :
    0 ≤ M.segBpb p i seg :=
  div_nonneg (M.segRate_nonneg i seg) (hp seg.fst)

variable [Fintype G]

/-- A segment spending vector `s : M.Seg i → ℝ` is **budget-feasible** for buyer `i` if every
segment's spending lies in `[0, segCap]` and total spending is at most `M.budget i`. -/
@[expose] def IsFeasibleSpending (i : I) (s : M.Seg i → ℝ) : Prop :=
  (∀ seg, 0 ≤ s seg ∧ s seg ≤ M.segCap i seg) ∧ ∑ seg : M.Seg i, s seg ≤ M.budget i

/-- Utility obtained by buyer `i` from segment spending `s` at prices `p`. -/
noncomputable def spendingUtility (p : G → ℝ) (i : I) (s : M.Seg i → ℝ) : ℝ :=
  ∑ seg : M.Seg i, M.segBpb p i seg * s seg

/-- Segment spending `s` is **optimal** for buyer `i` at prices `p` if it is budget-feasible and
maximizes `spendingUtility p i` over all budget-feasible segment spendings. -/
@[expose] def IsOptimalSpending (p : G → ℝ) (i : I) (s : M.Seg i → ℝ) : Prop :=
  M.IsFeasibleSpending i s ∧
    ∀ s', M.IsFeasibleSpending i s' → M.spendingUtility p i s' ≤ M.spendingUtility p i s

/-- Total money spent by buyer `i` on good `g` under segment spending `s`. -/
def goodSpend (i : I) (s : M.Seg i → ℝ) (g : G) : ℝ :=
  ∑ k : Fin (M.segments i g).length, s ⟨g, k⟩

omit [Fintype G] in
theorem goodSpend_eq (i : I) (s : M.Seg i → ℝ) (g : G) :
    M.goodSpend i s g = ∑ k : Fin (M.segments i g).length, s ⟨g, k⟩ := by rfl

theorem sum_goodSpend_eq_sum (i : I) (s : M.Seg i → ℝ) :
    ∑ g : G, M.goodSpend i s g = ∑ seg : M.Seg i, s seg := by
  rw [Fintype.sum_sigma]
  rfl

/-- Total positive-rate segment capacity available to buyer `i`. -/
noncomputable def posRateCapSum (i : I) : ℝ :=
  open scoped Classical in
  ∑ seg : M.Seg i, if 0 < M.segRate i seg then M.segCap i seg else 0

theorem posRateCapSum_eq (i : I) :
    M.posRateCapSum i =
      open scoped Classical in
      ∑ seg : M.Seg i, if 0 < M.segRate i seg then M.segCap i seg else 0 := by rfl

/-- Total segment capacity available to buyer `i`. -/
def totalCapSum (i : I) : ℝ :=
  ∑ seg : M.Seg i, M.segCap i seg

theorem posRateCapSum_le_totalCapSum (i : I) : M.posRateCapSum i ≤ M.totalCapSum i :=
  open scoped Classical in Finset.sum_le_sum fun seg _ => by
    split_ifs <;> [exact le_rfl; exact M.segCap_nonneg i seg]

/-- A **spending-constraint market equilibrium** ([Vazirani2007], Exercise 5.3, p. 133): strictly
positive prices `p` and segment spendings `s i` for every buyer `i` such that each buyer chooses an
optimal segment spending, every buyer exhausts her budget, and total spending on every good `g`
equals `p g * M.supply g` (so total allocated quantity `(∑ i, goodSpend i (s i) g) / p g` equals
`M.supply g`). -/
@[expose] def IsEquilibrium [Fintype I] (s : ∀ i : I, M.Seg i → ℝ) (p : G → ℝ) : Prop :=
  (∀ g, 0 < p g) ∧
    (∀ i, M.IsOptimalSpending p i (s i)) ∧
    (∀ i, ∑ seg : M.Seg i, s i seg = M.budget i) ∧
    (∀ g, ∑ i : I, M.goodSpend i (s i) g = p g * M.supply g)

theorem IsEquilibrium.sum_price_mul_supply [Fintype I] {M : SpendingConstraintMarket I G}
    {s : ∀ i : I, M.Seg i → ℝ} {p : G → ℝ} (heq : M.IsEquilibrium s p) :
    ∑ g : G, p g * M.supply g = ∑ i : I, M.budget i := by
  simp_rw [← heq.2.2.2]
  exact Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun i _ => (M.sum_goodSpend_eq_sum i (s i)).trans (heq.2.2.1 i)

/-! ### Exercise 5.3(a): Threshold characterization and greedy optimal-bundle algorithm -/

/-- Threshold optimality condition: every segment strictly above `α` is saturated (`s = cap`),
every segment strictly below `α` receives `0`, and if `α > 0` the budget is exhausted. -/
@[expose] def IsThresholdSpending (p : G → ℝ) (i : I) (α : ℝ) (s : M.Seg i → ℝ) : Prop :=
  M.IsFeasibleSpending i s ∧
    0 ≤ α ∧
    (∀ seg, α < M.segBpb p i seg → s seg = M.segCap i seg) ∧
    (∀ seg, M.segBpb p i seg < α → s seg = 0) ∧
    (0 < α → ∑ seg : M.Seg i, s seg = M.budget i)

/-- Algebraic decomposition of the utility gap `U(s) - U(s')` relative to a threshold `α`, together
with nonnegativity of each summand whenever `s` satisfies `IsThresholdSpending p i α s` and `s'` is
budget-feasible. -/
private theorem spendingUtility_sub_decomp {M : SpendingConstraintMarket I G}
    {p : G → ℝ} {i : I} {α : ℝ} {s s' : M.Seg i → ℝ}
    (ht : M.IsThresholdSpending p i α s) (hs' : M.IsFeasibleSpending i s') :
    M.spendingUtility p i s - M.spendingUtility p i s' =
      (∑ seg : M.Seg i, (M.segBpb p i seg - α) * (s seg - s' seg)) +
        α * ((∑ seg : M.Seg i, s seg) - ∑ seg : M.Seg i, s' seg) ∧
    (∀ seg : M.Seg i, 0 ≤ (M.segBpb p i seg - α) * (s seg - s' seg)) ∧
    0 ≤ α * ((∑ seg : M.Seg i, s seg) - ∑ seg : M.Seg i, s' seg) := by
  refine ⟨?_, fun seg => ?_, ?_⟩
  · sum_ring [spendingUtility]
  · rcases lt_trichotomy (M.segBpb p i seg) α with hlt | heq | hgt
    · rw [ht.2.2.2.1 seg hlt]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith [(hs'.1 seg).1])
    · rw [heq, sub_self, zero_mul]
    · rw [ht.2.2.1 seg hgt]
      exact mul_nonneg (by linarith) (by linarith [(hs'.1 seg).2])
  · rcases ht.2.1.eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
    · rw [ht.2.2.2.2 hpos]
      exact mul_nonneg hpos.le (sub_nonneg.2 hs'.2)

/-- Every threshold spending is optimal for buyer `i` at prices `p`. -/
theorem IsThresholdSpending.isOptimalSpending {M : SpendingConstraintMarket I G}
    {p : G → ℝ} {i : I} {α : ℝ} {s : M.Seg i → ℝ}
    (ht : M.IsThresholdSpending p i α s) :
    M.IsOptimalSpending p i s :=
  ⟨ht.1, fun s' hs' => by
    obtain ⟨hdiff, hterm_nn, h2⟩ := spendingUtility_sub_decomp ht hs'
    linarith [Finset.sum_nonneg fun seg (_ : seg ∈ Finset.univ) => hterm_nn seg]⟩

/-- Greedy allocation along a list of segments `l` with remaining budget `rem`. -/
private noncomputable def greedyList (i : I) :
    List (M.Seg i) → ℝ → (M.Seg i → ℝ)
  | [], _ => fun _ => 0
  | seg :: rest, rem =>
      open scoped Classical in
      let alloc := min (M.segCap i seg) (max 0 rem)
      let tail := greedyList i rest (rem - alloc)
      fun seg' => if seg' = seg then alloc else tail seg'

omit [Fintype G] in
private theorem greedyList_bounds (i : I) :
    ∀ (l : List (M.Seg i)) (rem : ℝ),
      let s := M.greedyList i l rem
      (∀ seg, 0 ≤ s seg ∧ s seg ≤ M.segCap i seg) ∧ (∀ seg, seg ∉ l → s seg = 0)
  | [], _ => ⟨fun _ => ⟨le_rfl, M.segCap_nonneg i _⟩, fun _ _ => rfl⟩
  | seg :: rest, rem => by
    classical
    obtain ⟨hbnd, hout⟩ := greedyList_bounds i rest (rem - min (M.segCap i seg) (max 0 rem))
    refine ⟨fun seg' => by
        by_cases h : seg' = seg <;>
          simp [greedyList, h, hbnd seg', le_min (M.segCap_nonneg i seg) (le_max_left _ _)],
      fun seg' hmem => by
        rcases not_or.1 (mt List.mem_cons.2 hmem) with ⟨hne, hnr⟩
        simpa only [greedyList, hne, ↓reduceIte] using hout seg' hnr⟩

omit [Fintype G] in
private theorem greedyList_sum_eq (i : I) :
    ∀ (l : List (M.Seg i)) (_hnodup : l.Nodup) (rem : ℝ) (_hrem : 0 ≤ rem),
      (l.map (M.greedyList i l rem)).sum = min rem (l.map (M.segCap i)).sum
  | [], _, rem, hrem => by simp [greedyList, min_eq_right hrem]
  | seg :: rest, hnodup, rem, hrem => by
    classical
    rw [List.nodup_cons] at hnodup
    let alloc := min (M.segCap i seg) (max 0 rem)
    have halloc_eq : alloc = min (M.segCap i seg) rem := by simp [alloc, max_eq_right hrem]
    have hmap_rest : rest.map (M.greedyList i (seg :: rest) rem) =
        rest.map (M.greedyList i rest (rem - alloc)) :=
      List.map_congr_left fun a ha => ite_eq_right fun h : a = seg => hnodup.1 (h ▸ ha)
    have hcap_nn : 0 ≤ (rest.map (M.segCap i)).sum :=
      List.sum_nonneg fun _ hx => (List.mem_map.1 hx).elim fun x hx => hx.2 ▸ M.segCap_nonneg i x
    rw [List.map_cons, List.sum_cons, hmap_rest,
      greedyList_sum_eq i rest hnodup.2 (rem - alloc) (sub_nonneg.2 (halloc_eq ▸ min_le_right _ _)),
      List.map_cons, List.sum_cons,
      show M.greedyList i (seg :: rest) rem seg = alloc by simp [greedyList, alloc],
      add_min, add_sub_cancel, halloc_eq]
    rcases le_total (M.segCap i seg) rem with hle | hle
    · rw [min_eq_left hle]
    · rw [min_eq_right hle, min_eq_left (by linarith), min_eq_left (by linarith)]

omit [Fintype G] in
private theorem greedyList_eq_zero_of_nonpos (i : I) :
    ∀ (l : List (M.Seg i)) {rem : ℝ}, rem ≤ 0 → ∀ seg, M.greedyList i l rem seg = 0
  | [], _, _, _ => rfl
  | seg :: rest, rem, hrem, seg' => by
    classical
    have h0 : min (M.segCap i seg) (max 0 rem) = 0 := by
      simp [max_eq_left hrem, min_eq_right (M.segCap_nonneg i seg)]
    simp only [greedyList, h0, sub_zero, greedyList_eq_zero_of_nonpos i rest hrem seg', ite_self]

omit [Fintype G] in
private theorem greedyList_spec (p : G → ℝ) (hp : ∀ g, 0 < p g) (i : I) :
    ∀ (l : List (M.Seg i)) (_hnodup : l.Nodup)
      (_hsorted : l.Pairwise (fun a b => M.segBpb p i b ≤ M.segBpb p i a))
      (rem : ℝ) (_hrem : 0 ≤ rem),
      let s := M.greedyList i l rem
      ∃ α : ℝ, 0 ≤ α ∧
        (α = 0 ∨ ∃ b ∈ l, α = M.segBpb p i b) ∧
        (∀ seg ∈ l, α < M.segBpb p i seg → s seg = M.segCap i seg) ∧
        (∀ seg ∈ l, M.segBpb p i seg < α → s seg = 0) ∧
        (0 < α → rem ≤ (l.map (M.segCap i)).sum)
  | [], _, _, _, _ =>
    ⟨0, le_rfl, Or.inl rfl, fun _ h => by simp at h, fun _ h => by simp at h,
      fun h => absurd h (lt_irrefl 0)⟩
  | seg :: rest, hnodup, hsorted, rem, hrem => by
    classical
    obtain ⟨hseg_not_mem, hrest_nodup⟩ := List.nodup_cons.1 hnodup
    obtain ⟨hseg_ge, hrest_sorted⟩ := List.pairwise_cons.1 hsorted
    set alloc := min (M.segCap i seg) (max 0 rem)
    have halloc_eq : alloc = min (M.segCap i seg) rem := by simp [alloc, max_eq_right hrem]
    have htail_eq {seg' : M.Seg i} (hmr : seg' ∈ rest) :
        M.greedyList i (seg :: rest) rem seg' = M.greedyList i rest (rem - alloc) seg' :=
      ite_eq_right fun h : seg' = seg => hseg_not_mem (h ▸ hmr)
    by_cases hfull : M.segCap i seg ≤ rem
    · have ha : alloc = M.segCap i seg := halloc_eq.trans (min_eq_left hfull)
      obtain ⟨α_t, hαt_nn, hαt_mem, hgt_t, hlt_t, hpos_t⟩ :=
        greedyList_spec p hp i rest hrest_nodup hrest_sorted (rem - alloc)
          (sub_nonneg.2 (halloc_eq ▸ min_le_right _ _))
      have hαt_le_seg : α_t ≤ M.segBpb p i seg :=
        hαt_mem.elim (fun h => h ▸ M.segBpb_nonneg (fun g => (hp g).le) i seg)
          fun ⟨b, hb, hbeq⟩ => hbeq ▸ hseg_ge b hb
      refine ⟨α_t, hαt_nn, hαt_mem.imp id fun ⟨b, hb, hbeq⟩ => ⟨b, List.mem_cons_of_mem _ hb, hbeq⟩,
        fun seg' hmem hgt => (List.mem_cons.1 hmem).elim
          (fun h => h.symm ▸ by simpa only [greedyList, ↓reduceIte] using ha)
          (fun hmr => (htail_eq hmr).trans (hgt_t seg' hmr hgt)),
        fun seg' hmem hlt => (List.mem_cons.1 hmem).elim
          (fun h => absurd (h ▸ hlt) (not_lt_of_ge hαt_le_seg))
          (fun hmr => (htail_eq hmr).trans (hlt_t seg' hmr hlt)),
        fun hpos => by
          rw [List.map_cons, List.sum_cons]
          linarith [ha ▸ hpos_t hpos]⟩
    · have ha : alloc = rem := halloc_eq.trans (min_eq_right (not_le.1 hfull).le)
      have hcap_nn : 0 ≤ (rest.map (M.segCap i)).sum :=
        List.sum_nonneg fun _ hx => (List.mem_map.1 hx).elim fun x hx => hx.2 ▸ M.segCap_nonneg i x
      refine ⟨M.segBpb p i seg, M.segBpb_nonneg (fun g => (hp g).le) i seg,
        Or.inr ⟨seg, List.mem_cons_self .., rfl⟩,
        fun seg' hmem hgt => absurd hgt (not_lt_of_ge <|
          (List.mem_cons.1 hmem).elim (fun h => h ▸ le_rfl) (hseg_ge seg')),
        fun seg' hmem hlt => (List.mem_cons.1 hmem).elim
          (fun h => absurd (h ▸ hlt) (lt_irrefl _))
          (fun hmr => (htail_eq hmr).trans
            (M.greedyList_eq_zero_of_nonpos i rest (by linarith) seg')),
        fun _ => by
          rw [List.map_cons, List.sum_cons]
          linarith⟩

/-- List of all segments of buyer `i` sorted in nonincreasing order of bang-per-buck at prices
`p`. -/
noncomputable def sortedSegments (p : G → ℝ) (i : I) : List (M.Seg i) :=
  open scoped Classical in
  ((Finset.univ : Finset (M.Seg i)).toList).mergeSort
    (fun a b => decide (M.segBpb p i b ≤ M.segBpb p i a))

/-- **Exercise 5.3(a) greedy optimal-bundle algorithm** ([Vazirani2007], p. 133): sort buyer `i`'s
segments in decreasing order of bang-per-buck `rate / p g` and greedily allocate `M.budget i`. -/
noncomputable def optimalSpending (p : G → ℝ) (i : I) : M.Seg i → ℝ :=
  M.greedyList i (M.sortedSegments p i) (M.budget i)

/-- **Exercise 5.3(a) correctness** ([Vazirani2007], p. 133): at any positive prices `p`,
`optimalSpending p i` satisfies the threshold optimality condition for some `α ≥ 0` and is an
optimal segment spending for buyer `i` (exhausting `M.budget i` whenever `M.budget i ≤
M.totalCapSum i`). -/
theorem optimalSpending_spec {p : G → ℝ} (hp : ∀ g, 0 < p g) (i : I) :
    (∃ α : ℝ, M.IsThresholdSpending p i α (M.optimalSpending p i)) ∧
      M.IsOptimalSpending p i (M.optimalSpending p i) ∧
      ∑ seg : M.Seg i, M.optimalSpending p i seg = min (M.budget i) (M.totalCapSum i) := by
  classical
  let l₀ := (Finset.univ : Finset (M.Seg i)).toList
  let r : M.Seg i → M.Seg i → Bool := fun a b => decide (M.segBpb p i b ≤ M.segBpb p i a)
  have hperm : (M.sortedSegments p i).Perm l₀ := List.mergeSort_perm l₀ r
  have hnodup : (M.sortedSegments p i).Nodup := hperm.nodup_iff.2 (Finset.nodup_toList _)
  have hmem (seg : M.Seg i) : seg ∈ M.sortedSegments p i :=
    hperm.mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ seg))
  have hsorted : (M.sortedSegments p i).Pairwise (fun a b => M.segBpb p i b ≤ M.segBpb p i a) :=
    (List.pairwise_mergeSort (le := r)
      (fun a b c hab hbc => decide_eq_true ((of_decide_eq_true hbc).trans (of_decide_eq_true hab)))
      (fun a b => Bool.or_eq_true_iff.2 ((le_total _ _).imp decide_eq_true decide_eq_true))
      l₀).imp fun h => of_decide_eq_true h
  obtain ⟨α, hα_nn, _, hgt, hlt, hpos⟩ :=
    M.greedyList_spec p hp i (M.sortedSegments p i) hnodup hsorted (M.budget i) (M.budget_nonneg i)
  have hsum_eq (f : M.Seg i → ℝ) :
      ((M.sortedSegments p i).map f).sum = ∑ seg : M.Seg i, f seg :=
    (Finset.eq_univ_iff_forall.2 fun seg => List.mem_toFinset.2 (hmem seg)) ▸
      (List.sum_toFinset f hnodup).symm
  have hsum_opt : ∑ seg : M.Seg i, M.optimalSpending p i seg =
      min (M.budget i) (M.totalCapSum i) := by
    rw [optimalSpending, totalCapSum, ← hsum_eq, ← hsum_eq]
    exact M.greedyList_sum_eq i (M.sortedSegments p i) hnodup (M.budget i) (M.budget_nonneg i)
  have hthresh : M.IsThresholdSpending p i α (M.optimalSpending p i) :=
    ⟨⟨(M.greedyList_bounds i (M.sortedSegments p i) (M.budget i)).1,
        hsum_opt.le.trans (min_le_left _ _)⟩,
      hα_nn, fun seg h => hgt seg (hmem seg) h, fun seg h => hlt seg (hmem seg) h,
      fun h => by
        rw [hsum_opt, totalCapSum, ← hsum_eq]
        exact min_eq_left (hpos h)⟩
  exact ⟨⟨α, hthresh⟩, hthresh.isOptimalSpending, hsum_opt⟩

/-- Marginal bang-per-buck threshold `α_i(p) ≥ 0` of buyer `i` at positive prices `p`, extracted
from the greedy optimal spending. -/
noncomputable def marginalBangPerBuck (p : G → ℝ) (i : I) : ℝ :=
  open scoped Classical in
  if h : ∃ α : ℝ, M.IsThresholdSpending p i α (M.optimalSpending p i) then
    Classical.choose h
  else 0

theorem isThresholdSpending_marginalBangPerBuck {p : G → ℝ} (hp : ∀ g, 0 < p g) (i : I) :
    M.IsThresholdSpending p i (M.marginalBangPerBuck p i) (M.optimalSpending p i) := by
  classical
  have hex := (M.optimalSpending_spec hp i).1
  simp only [marginalBangPerBuck, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

theorem isOptimalSpending_iff_isThresholdSpending_marginal {p : G → ℝ} (hp : ∀ g, 0 < p g)
    {i : I} {s : M.Seg i → ℝ} :
    M.IsOptimalSpending p i s ↔ M.IsThresholdSpending p i (M.marginalBangPerBuck p i) s := by
  refine ⟨fun hs_opt => ?_, IsThresholdSpending.isOptimalSpending⟩
  have hα_opt := M.isThresholdSpending_marginalBangPerBuck hp i
  set α := M.marginalBangPerBuck p i
  have hutil_eq : M.spendingUtility p i (M.optimalSpending p i) = M.spendingUtility p i s :=
    le_antisymm (hs_opt.2 _ hα_opt.1) ((M.optimalSpending_spec hp i).2.1.2 _ hs_opt.1)
  obtain ⟨hdiff, hterm_nn, h2_nn⟩ := spendingUtility_sub_decomp hα_opt hs_opt.1
  have hsum1_zero : ∑ seg : M.Seg i,
      (M.segBpb p i seg - α) * (M.optimalSpending p i seg - s seg) = 0 := by
    linarith [Finset.sum_nonneg fun seg (_ : seg ∈ Finset.univ) => hterm_nn seg]
  have h2_zero :
      α * ((∑ seg : M.Seg i, M.optimalSpending p i seg) - ∑ seg : M.Seg i, s seg) = 0 := by
    linarith
  have hterm_zero (seg : M.Seg i) :
      (M.segBpb p i seg - α) * (M.optimalSpending p i seg - s seg) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hterm_nn x).1 hsum1_zero seg (Finset.mem_univ seg)
  refine ⟨hs_opt.1, hα_opt.2.1,
    fun seg hgt => by
      linarith [(mul_eq_zero.1 (hα_opt.2.2.1 seg hgt ▸ hterm_zero seg)).resolve_left
        (sub_ne_zero.2 hgt.ne')],
    fun seg hlt => by
      linarith [(mul_eq_zero.1 (hα_opt.2.2.2.1 seg hlt ▸ hterm_zero seg)).resolve_left
        (sub_ne_zero.2 hlt.ne)],
    fun hpos => by linarith [hα_opt.2.2.2.2 hpos, (mul_eq_zero.1 h2_zero).resolve_left hpos.ne']⟩

/-- **Threshold characterization of optimal spending (Exercise 5.3(a))**: at positive prices `p`,
a segment spending `s` is optimal for buyer `i` if and only if it satisfies `IsThresholdSpending`
for some `α ≥ 0`. -/
theorem isOptimalSpending_iff_exists_threshold {p : G → ℝ} (hp : ∀ g, 0 < p g)
    {i : I} {s : M.Seg i → ℝ} :
    M.IsOptimalSpending p i s ↔ ∃ α : ℝ, M.IsThresholdSpending p i α s :=
  ⟨fun h => ⟨M.marginalBangPerBuck p i,
      (M.isOptimalSpending_iff_isThresholdSpending_marginal hp).1 h⟩,
   fun ⟨_, ht⟩ => ht.isOptimalSpending⟩

/-! ### Exercise 5.3(b)–(c): Max-flow equilibrium test and allocation construction -/

/-- Vertices of the spending-constraint equality network `N(p)` ([Vazirani2007],
Exercise 5.3(b)–(c), p. 133). -/
inductive SpendingFlowVertex (I G : Type*) where
  | source
  | good (g : G)
  | buyer (i : I)
  | sink
  deriving DecidableEq

private def spendingFlowVertexEquiv (I G : Type*) :
    SpendingFlowVertex I G ≃ (Unit ⊕ G) ⊕ (I ⊕ Unit) where
  toFun
    | .source => .inl (.inl ())
    | .good g => .inl (.inr g)
    | .buyer i => .inr (.inl i)
    | .sink => .inr (.inr ())
  invFun
    | .inl (.inl ()) => .source
    | .inl (.inr g) => .good g
    | .inr (.inl i) => .buyer i
    | .inr (.inr ()) => .sink
  left_inv
    | .source => rfl
    | .good _ => rfl
    | .buyer _ => rfl
    | .sink => rfl
  right_inv
    | .inl (.inl ()) => rfl
    | .inl (.inr _) => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr ()) => rfl

@[no_expose] instance instFintypeSpendingFlowVertex [Fintype I] :
    Fintype (SpendingFlowVertex I G) :=
  Fintype.ofEquiv _ (spendingFlowVertexEquiv I G).symm

private theorem sum_spendingFlowVertex [Fintype I] {α : Type*} [AddCommMonoid α]
    (h : SpendingFlowVertex I G → α) :
    ∑ v : SpendingFlowVertex I G, h v =
      h .source + (∑ g : G, h (.good g)) + ((∑ i : I, h (.buyer i)) + h .sink) := by
  rw [← (spendingFlowVertexEquiv I G).symm.sum_comp]
  simp [spendingFlowVertexEquiv, Fintype.sum_sum_type]

/-- Forced spending of buyer `i` on good `g` at prices `p`: total cap of segments with bang-per-buck
strictly exceeding `marginalBangPerBuck p i`. -/
noncomputable def forcedSpend (p : G → ℝ) (i : I) (g : G) : ℝ :=
  open scoped Classical in
  ∑ k : Fin (M.segments i g).length,
    if M.marginalBangPerBuck p i < M.segBpb p i ⟨g, k⟩ then M.segCap i ⟨g, k⟩ else 0

/-- Equality-segment capacity between good `g` and buyer `i` at prices `p`: total cap of segments
with bang-per-buck equal to `marginalBangPerBuck p i`. -/
noncomputable def equalityCap (p : G → ℝ) (i : I) (g : G) : ℝ :=
  open scoped Classical in
  ∑ k : Fin (M.segments i g).length,
    if M.segBpb p i ⟨g, k⟩ = M.marginalBangPerBuck p i then M.segCap i ⟨g, k⟩ else 0

/-- Remaining flexible budget of buyer `i` after deducting forced spending. -/
noncomputable def remBudget (p : G → ℝ) (i : I) : ℝ :=
  M.budget i - ∑ g : G, M.forcedSpend p i g

/-- Remaining unsold revenue of good `g` after deducting all buyers' forced spending on `g`. -/
noncomputable def remGoodRevenue [Fintype I] (p : G → ℝ) (g : G) : ℝ :=
  p g * M.supply g - ∑ i : I, M.forcedSpend p i g

theorem forcedSpend_nonneg (p : G → ℝ) (i : I) (g : G) : 0 ≤ M.forcedSpend p i g :=
  open scoped Classical in Finset.sum_nonneg fun k _ => by
    split_ifs <;> [exact M.segCap_nonneg i _; exact le_rfl]

theorem equalityCap_nonneg (p : G → ℝ) (i : I) (g : G) : 0 ≤ M.equalityCap p i g :=
  open scoped Classical in Finset.sum_nonneg fun k _ => by
    split_ifs <;> [exact M.segCap_nonneg i _; exact le_rfl]

theorem remBudget_nonneg {p : G → ℝ} (hp : ∀ g, 0 < p g) (i : I) : 0 ≤ M.remBudget p i := by
  classical
  have ht := M.isThresholdSpending_marginalBangPerBuck hp i
  have hle : ∑ g : G, M.forcedSpend p i g ≤ ∑ seg : M.Seg i, M.optimalSpending p i seg := by
    rw [← M.sum_goodSpend_eq_sum]
    refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun k _ => ?_
    split_ifs with hgt
    · exact (ht.2.2.1 ⟨g, k⟩ hgt).ge
    · exact (ht.1.1 ⟨g, k⟩).1
  rw [remBudget]
  linarith [ht.1.2]

/-- Bipartite flow network `N(p)` of Exercise 5.3(b)–(c) ([Vazirani2007], p. 133):
`(source, good g)` carries capacity `remGoodRevenue p g`, `(good g, buyer i)` carries capacity
`equalityCap p i g`, and `(buyer i, sink)` carries capacity `remBudget p i`. -/
noncomputable def spendingFlowNetwork [Fintype I] (p : G → ℝ) :
    SpendingFlowVertex I G → SpendingFlowVertex I G → ℝ
  | .source, .good g => M.remGoodRevenue p g
  | .good g, .buyer i => M.equalityCap p i g
  | .buyer i, .sink => M.remBudget p i
  | _, _ => 0

/-- Construct a concrete segment spending allocation from a feasible flow `f` in
`spendingFlowNetwork p` by filling forced segments completely, zeroing sub-threshold segments, and
distributing `f (.good g, .buyer i)` proportionally across equality segments of `(i, g)`. -/
noncomputable def allocationOfFlow (p : G → ℝ)
    (f : SpendingFlowVertex I G × SpendingFlowVertex I G → ℝ) (i : I) (seg : M.Seg i) : ℝ :=
  open scoped Classical in
  if M.marginalBangPerBuck p i < M.segBpb p i seg then M.segCap i seg
  else if M.segBpb p i seg = M.marginalBangPerBuck p i then
    if M.equalityCap p i seg.fst = 0 then 0
    else (f (.good seg.fst, .buyer i) / M.equalityCap p i seg.fst) * M.segCap i seg
  else 0

private theorem sum_remGoodRevenue_eq [Fintype I] {M : SpendingConstraintMarket I G}
    (p : G → ℝ) (hbal : ∑ g : G, p g * M.supply g = ∑ i : I, M.budget i) :
    ∑ g : G, M.remGoodRevenue p g = ∑ i : I, M.remBudget p i := by
  sum_ring [remGoodRevenue, remBudget, hbal]

/-- **Exercise 5.3(c) allocation soundness** ([Vazirani2007], p. 133): if `p > 0`, forced spending
does not exceed any good's revenue, total market value equals total budget, and `f` is a feasible
flow in `spendingFlowNetwork p` of value `∑ i, remBudget p i`, then `allocationOfFlow p f` is an
exact spending-constraint market equilibrium at prices `p`. -/
theorem allocationOfFlow_isEquilibrium [Fintype I] {p : G → ℝ} (hp : ∀ g, 0 < p g)
    (hbal : ∑ g : G, p g * M.supply g = ∑ i : I, M.budget i)
    {f : SpendingFlowVertex I G × SpendingFlowVertex I G → ℝ}
    (hf : IsFeasibleRealFlow (M.spendingFlowNetwork p) .source .sink f)
    (hval : realNetOut f .source = ∑ i : I, M.remBudget p i) :
    M.IsEquilibrium (M.allocationOfFlow p f) p := by
  classical
  have hsum_rem : ∑ g : G, M.remGoodRevenue p g = ∑ i : I, M.remBudget p i :=
    M.sum_remGoodRevenue_eq p hbal
  have hz : ∀ u v, M.spendingFlowNetwork p u v = 0 → f (u, v) = 0 :=
    fun _ _ h => le_antisymm (h ▸ hf.2.1 _ _) (hf.1 _ _)
  have hzero : (∀ v, f (v, .source) = 0) ∧ (∀ u, f (.sink, u) = 0) ∧
      (∀ g g', f (.good g, .good g') = 0) ∧ (∀ i i', f (.buyer i, .buyer i') = 0) ∧
      (∀ i g, f (.buyer i, .good g) = 0) ∧ (∀ i, f (.source, .buyer i) = 0) ∧
      (∀ g, f (.good g, .sink) = 0) ∧ f (.source, .sink) = 0 :=
    ⟨fun v => by cases v <;> exact hz _ _ rfl, fun u => by cases u <;> exact hz _ _ rfl,
      fun _ _ => hz _ _ rfl, fun _ _ => hz _ _ rfl, fun _ _ => hz _ _ rfl,
      fun _ => hz _ _ rfl, fun _ => hz _ _ rfl, hz _ _ rfl⟩
  have hsrc : realNetOut f .source = ∑ g : G, f (.source, .good g) := by
    simp [realNetOut, sum_spendingFlowVertex, hzero]
  have hf_src_sat (g : G) : f (.source, .good g) = M.remGoodRevenue p g :=
    (Finset.sum_eq_sum_iff_of_le fun g' _ => hf.2.1 .source (.good g')).1
      (hsrc.symm.trans (hval.trans hsum_rem.symm)) g (Finset.mem_univ g)
  have hf_good_bal (g : G) : ∑ i : I, f (.good g, .buyer i) = M.remGoodRevenue p g := by
    simpa [sum_spendingFlowVertex, hzero, hf_src_sat g] using
      (hf.2.2 (.good g) (by simp) (by simp)).symm
  have hf_buyer_bal (i : I) : ∑ g : G, f (.good g, .buyer i) = f (.buyer i, .sink) := by
    simpa [sum_spendingFlowVertex, hzero] using hf.2.2 (.buyer i) (by simp) (by simp)
  have hf_sink_sat (i : I) : f (.buyer i, .sink) = M.remBudget p i :=
    (Finset.sum_eq_sum_iff_of_le fun i' _ => hf.2.1 (.buyer i') .sink).1
      (by simp_rw [← hf_buyer_bal, ← Finset.sum_comm (f := fun g i => f (.good g, .buyer i)),
        hf_good_bal, hsum_rem, spendingFlowNetwork]) i (Finset.mem_univ i)
  have hgood_spend (i : I) (g : G) :
      M.goodSpend i (M.allocationOfFlow p f i) g = M.forcedSpend p i g + f (.good g, .buyer i) := by
    by_cases hcap0 : M.equalityCap p i g = 0
    · simp only [goodSpend, forcedSpend, allocationOfFlow, hcap0, ↓reduceIte, ite_self,
        hz (.good g) (.buyer i) hcap0, add_zero]
    · set q : ℝ := f (.good g, .buyer i) / M.equalityCap p i g
      rw [goodSpend, ← div_mul_cancel₀ (f (.good g, .buyer i)) hcap0,
        show f (.good g, .buyer i) / M.equalityCap p i g = q from rfl,
        forcedSpend, equalityCap, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [allocationOfFlow, hcap0, ↓reduceIte]
      rcases lt_trichotomy (M.segBpb p i ⟨g, k⟩) (M.marginalBangPerBuck p i) with h | h | h
      · simp [not_lt.2 h.le, h.ne]
      · simp [h, q]
      · simp [h, h.ne']
  have hbud (i : I) : ∑ seg : M.Seg i, M.allocationOfFlow p f i seg = M.budget i := by
    rw [← M.sum_goodSpend_eq_sum]
    sum_ring [hgood_spend, hf_buyer_bal, hf_sink_sat, remBudget]
  refine ⟨hp, fun i => (M.isOptimalSpending_iff_isThresholdSpending_marginal hp).2
    ⟨⟨fun seg => ?_, (hbud i).le⟩, (M.isThresholdSpending_marginalBangPerBuck hp i).2.1,
      fun seg hgt => by simp [allocationOfFlow, hgt],
      fun seg hlt => by simp [allocationOfFlow, not_lt.2 hlt.le, hlt.ne],
      fun _ => hbud i⟩, hbud, fun g => by sum_ring [hgood_spend, hf_good_bal, remGoodRevenue]⟩
  simp only [allocationOfFlow]
  split_ifs with _ _ h3 <;> try exact ⟨le_rfl, M.segCap_nonneg i seg⟩
  · exact ⟨M.segCap_nonneg i seg, le_rfl⟩
  · have hcap_pos := (M.equalityCap_nonneg p i seg.fst).lt_of_ne' h3
    exact ⟨mul_nonneg (div_nonneg (hf.1 _ _) hcap_pos.le) (M.segCap_nonneg i seg),
      mul_le_of_le_one_left (M.segCap_nonneg i seg) ((div_le_one hcap_pos).2 (hf.2.1 _ _))⟩

/-- **Exercise 5.3(b)–(c) max-flow equilibrium characterization** ([Vazirani2007], p. 133):
positive prices `p` are equilibrium prices of spending-constraint market `M` if and only if
(1) forced spending does not exceed any good's revenue (`0 ≤ remGoodRevenue p g`),
(2) aggregate good revenue equals aggregate buyer budget, and
(3) the maximum `source`–`sink` flow in `spendingFlowNetwork p` equals `∑ i, remBudget p i`. -/
theorem exists_isEquilibrium_iff_isMaxRealFlow [Fintype I] {p : G → ℝ} (hp : ∀ g, 0 < p g) :
    (∃ s, M.IsEquilibrium s p) ↔
      (∀ g, 0 ≤ M.remGoodRevenue p g) ∧
      (∑ g : G, p g * M.supply g = ∑ i : I, M.budget i) ∧
      IsMaxRealFlow (M.spendingFlowNetwork p) .source .sink (∑ i : I, M.remBudget p i) := by
  classical
  refine ⟨fun ⟨s, heq⟩ => ?_, fun ⟨_, hbal, ⟨f, hf, hval⟩, _⟩ =>
    ⟨M.allocationOfFlow p f, M.allocationOfFlow_isEquilibrium hp hbal hf hval⟩⟩
  have hthresh (i : I) := (M.isOptimalSpending_iff_isThresholdSpending_marginal hp).1 (heq.2.1 i)
  let flex : G → I → ℝ := fun g i =>
    ∑ k : Fin (M.segments i g).length,
      if M.segBpb p i ⟨g, k⟩ = M.marginalBangPerBuck p i then s i ⟨g, k⟩ else 0
  have hflex_split (i : I) (g : G) : M.goodSpend i (s i) g = M.forcedSpend p i g + flex g i := by
    rw [goodSpend, forcedSpend, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy (M.segBpb p i ⟨g, k⟩) (M.marginalBangPerBuck p i) with hlt | heq' | hgt
    · simp [not_lt.2 hlt.le, hlt.ne, (hthresh i).2.2.2.1 ⟨g, k⟩ hlt]
    · simp [heq']
    · simp [hgt, hgt.ne', (hthresh i).2.2.1 ⟨g, k⟩ hgt]
  have hflex_nn (g : G) (i : I) : 0 ≤ flex g i :=
    Finset.sum_nonneg fun k _ => by split_ifs <;> [exact ((hthresh i).1.1 _).1; exact le_rfl]
  have hflex_le (g : G) (i : I) : flex g i ≤ M.equalityCap p i g :=
    Finset.sum_le_sum fun k _ => by split_ifs <;> [exact ((hthresh i).1.1 _).2; exact le_rfl]
  have hflex_good (g : G) : ∑ i : I, flex g i = M.remGoodRevenue p g := by
    rw [remGoodRevenue, ← heq.2.2.2 g]
    sum_ring [hflex_split]
  have hflex_buyer (i : I) : ∑ g : G, flex g i = M.remBudget p i := by
    rw [remBudget, ← heq.2.2.1 i, ← M.sum_goodSpend_eq_sum]
    sum_ring [hflex_split]
  have hrem_nn (g : G) : 0 ≤ M.remGoodRevenue p g :=
    hflex_good g ▸ Finset.sum_nonneg fun i _ => hflex_nn g i
  let f : SpendingFlowVertex I G × SpendingFlowVertex I G → ℝ := fun e =>
    match e.1, e.2 with
    | .source, .good g => M.remGoodRevenue p g
    | .good g, .buyer i => flex g i
    | .buyer i, .sink => M.remBudget p i
    | _, _ => 0
  have hf_feas : IsFeasibleRealFlow (M.spendingFlowNetwork p) .source .sink f := by
    refine ⟨fun u v => ?_, fun u v => ?_, fun v hs ht => ?_⟩
    · cases u <;> cases v <;> simp only [f, le_refl]
      exacts [hrem_nn _, hflex_nn _ _, M.remBudget_nonneg hp _]
    · cases u <;> cases v <;> simp only [f, spendingFlowNetwork, le_refl]
      exact hflex_le _ _
    · cases v <;> simp_all [sum_spendingFlowVertex, f]
  refine ⟨hrem_nn, heq.sum_price_mul_supply,
    ⟨⟨f, hf_feas, by simp [realNetOut, sum_spendingFlowVertex, f,
      M.sum_remGoodRevenue_eq p heq.sum_price_mul_supply]⟩, ?_⟩⟩
  rintro _ ⟨f', hf', rfl⟩
  refine (hf'.realNetOut_le_cutWeight (X := Finset.univ.erase .sink)
    (by simp) (by simp)).trans_eq ?_
  simp [cutWeight, Finset.sdiff_erase, Finset.sum_erase_eq_sub, sum_spendingFlowVertex,
    spendingFlowNetwork]

/-! ### Exercise 5.4: Uniqueness of equilibrium prices for spending-constraint markets -/

private theorem spending_eq_posRateCap_of_threshold_zero {M : SpendingConstraintMarket I G}
    {p : G → ℝ} (hp : ∀ g, 0 < p g) {i : I} {s : M.Seg i → ℝ}
    (ht : M.IsThresholdSpending p i 0 s) (hbud : ∑ seg : M.Seg i, s seg = M.budget i)
    (hcap : M.budget i ≤ M.posRateCapSum i) (seg : M.Seg i) :
    open scoped Classical in
    s seg = if 0 < M.segRate i seg then M.segCap i seg else 0 := by
  classical
  have hle (x : M.Seg i) : (if 0 < M.segRate i x then M.segCap i x else 0) ≤ s x := by
    split_ifs with hr
    · exact (ht.2.2.1 x (div_pos hr (hp x.fst))).ge
    · exact (ht.1.1 x).1
  have hsum : ∑ x : M.Seg i, (if 0 < M.segRate i x then M.segCap i x else 0) =
      ∑ x : M.Seg i, s x :=
    le_antisymm (Finset.sum_le_sum fun x _ => hle x) (hbud.symm ▸ hcap)
  exact ((Finset.sum_eq_sum_iff_of_le fun x _ => hle x).1 hsum seg (Finset.mem_univ seg)).symm

/-- **Exercise 5.4** ([Vazirani2007], Chapter 5, p. 133): in a spending-constraint Fisher market
where every good has positive supply (`0 < M.supply g`) and every buyer has enough positive-rate
segment capacity to exhaust her budget (`M.budget i ≤ M.posRateCapSum i`), equilibrium prices are
unique. -/
theorem price_eq_of_isEquilibrium [Fintype I] {M : SpendingConstraintMarket I G}
    (hsup : ∀ g, 0 < M.supply g) (hcap : ∀ i, M.budget i ≤ M.posRateCapSum i)
    {s₁ s₂ : ∀ i : I, M.Seg i → ℝ} {p₁ p₂ : G → ℝ}
    (heq₁ : M.IsEquilibrium s₁ p₁) (heq₂ : M.IsEquilibrium s₂ p₂) :
    p₁ = p₂ := by
  classical
  by_contra hne
  have hG_ne : (Finset.univ : Finset G).Nonempty :=
    (Function.ne_iff.1 hne).imp fun g _ => Finset.mem_univ g
  set rmax := Finset.univ.sup' hG_ne fun g => p₂ g / p₁ g
  have hrmax_gt_one : 1 < rmax := by
    by_contra! hle
    have hmul_eq (g : G) : p₂ g * M.supply g = p₁ g * M.supply g :=
      (Finset.sum_eq_sum_iff_of_le fun g' _ => mul_le_mul_of_nonneg_right
        ((div_le_one (heq₁.1 g')).1 <|
          (Finset.le_sup' (fun g'' => p₂ g'' / p₁ g'') (Finset.mem_univ g')).trans hle)
        (hsup g').le).1
        (heq₂.sum_price_mul_supply.trans heq₁.sum_price_mul_supply.symm) g (Finset.mem_univ g)
    exact hne (funext fun g => (mul_right_cancel₀ (hsup g).ne' (hmul_eq g)).symm)
  let S : Finset G := Finset.univ.filter fun g => p₂ g / p₁ g = rmax
  obtain ⟨g₀, -, hg₀⟩ := Finset.exists_mem_eq_sup' hG_ne fun g => p₂ g / p₁ g
  have hp2_on_S (g : G) (hg : g ∈ S) : p₂ g = rmax * p₁ g :=
    (div_eq_iff (heq₁.1 g).ne').1 (Finset.mem_filter.1 hg).2
  have hp2_off_S (g : G) (hg : g ∉ S) : p₂ g < rmax * p₁ g :=
    (div_lt_iff₀ (heq₁.1 g)).1 <| lt_of_le_of_ne
      (Finset.le_sup' (fun g' => p₂ g' / p₁ g') (Finset.mem_univ g))
      fun h => hg (Finset.mem_filter.2 ⟨Finset.mem_univ g, h⟩)
  have hbuyer_le (i : I) : ∑ g ∈ S, M.goodSpend i (s₂ i) g ≤ ∑ g ∈ S, M.goodSpend i (s₁ i) g := by
    have ht₁ := (M.isOptimalSpending_iff_isThresholdSpending_marginal heq₁.1).1 (heq₁.2.1 i)
    have ht₂ := (M.isOptimalSpending_iff_isThresholdSpending_marginal heq₂.1).1 (heq₂.2.1 i)
    set α₁ := M.marginalBangPerBuck p₁ i
    set α₂ := M.marginalBangPerBuck p₂ i
    by_cases hcase : α₁ / rmax < α₂
    · exact Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun k _ =>
        (lt_or_ge α₁ (M.segBpb p₁ i ⟨g, k⟩)).elim
          (fun hgt => (ht₁.2.2.1 ⟨g, k⟩ hgt).symm ▸ (ht₂.1.1 ⟨g, k⟩).2)
          fun hle => (ht₂.2.2.2.1 ⟨g, k⟩ <| by
            rw [segBpb, hp2_on_S g hg, mul_comm, ← div_div]
            exact (div_le_div_of_nonneg_right hle (by linarith)).trans_lt hcase).symm ▸
            (ht₁.1.1 ⟨g, k⟩).1
    · push Not at hcase
      rcases ht₁.2.1.eq_or_lt with hα₁0 | hα₁_pos
      · have hα₂0 : α₂ = 0 := le_antisymm (by simpa [← hα₁0] using hcase) ht₂.2.1
        refine Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun k _ => le_of_eq ?_
        rw [M.spending_eq_posRateCap_of_threshold_zero heq₁.1 (hα₁0 ▸ ht₁) (heq₁.2.2.1 i) (hcap i),
          M.spending_eq_posRateCap_of_threshold_zero heq₂.1 (hα₂0 ▸ ht₂) (heq₂.2.2.1 i) (hcap i)]
      · have hoff_le : ∑ g ∈ Finset.univ \ S, M.goodSpend i (s₁ i) g ≤
            ∑ g ∈ Finset.univ \ S, M.goodSpend i (s₂ i) g :=
          Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun k _ =>
            (lt_or_ge (M.segBpb p₁ i ⟨g, k⟩) α₁).elim
              (fun hlt => (ht₁.2.2.2.1 ⟨g, k⟩ hlt).symm ▸ (ht₂.1.1 ⟨g, k⟩).1)
              fun hge => (ht₂.2.2.1 ⟨g, k⟩ <| hcase.trans_lt <|
                (div_le_div_of_nonneg_right hge (by linarith)).trans_lt <| by
                  rw [segBpb, segBpb, div_div, mul_comm (p₁ g)]
                  exact div_lt_div_of_pos_left ((div_pos_iff_of_pos_right (heq₁.1 g)).1
                    (hα₁_pos.trans_le hge)) (heq₂.1 g)
                    (hp2_off_S g (Finset.mem_sdiff.1 hg).2)).symm ▸
                (ht₁.1.1 ⟨g, k⟩).2
        linarith [Finset.sum_sdiff (Finset.subset_univ S) (f := M.goodSpend i (s₁ i)),
          Finset.sum_sdiff (Finset.subset_univ S) (f := M.goodSpend i (s₂ i)),
          M.sum_goodSpend_eq_sum i (s₁ i), M.sum_goodSpend_eq_sum i (s₂ i),
          heq₁.2.2.1 i, heq₂.2.2.1 i]
  have hS_le : ∑ g ∈ S, p₂ g * M.supply g ≤ ∑ g ∈ S, p₁ g * M.supply g := by
    simp_rw [← heq₂.2.2.2, ← heq₁.2.2.2]
    exact Finset.sum_comm.le.trans <|
      (Finset.sum_le_sum fun i _ => hbuyer_le i).trans_eq Finset.sum_comm
  have hS_pos : 0 < ∑ g ∈ S, p₁ g * M.supply g := (mul_pos (heq₁.1 g₀) (hsup g₀)).trans_le <|
    Finset.single_le_sum (fun g _ => mul_nonneg (heq₁.1 g).le (hsup g).le)
      (Finset.mem_filter.2 ⟨Finset.mem_univ g₀, hg₀.symm⟩)
  have hS_eq : ∑ g ∈ S, p₂ g * M.supply g = rmax * ∑ g ∈ S, p₁ g * M.supply g := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun g hg => by rw [hp2_on_S g hg, mul_assoc]
  linarith [mul_lt_mul_of_pos_right hrmax_gt_one hS_pos]

end Basic

end SpendingConstraintMarket

/-! ### Exercise 5.5: Piecewise-linear concave (PLC) Fisher markets and fixed points -/

/-- A constant-slope **quantity** segment of a separable piecewise-linear concave utility function
([Vazirani2007], Exercise 5.5, pp. 133–134): receiving up to `qtyCap` units of good `g` on this
segment yields marginal utility `rate` per unit received. -/
structure PLCSegment where
  /-- Marginal utility derived per unit of good received on this segment. -/
  rate : ℝ
  /-- Maximum quantity of good usable on this segment. -/
  qtyCap : ℝ
  /-- Marginal utility rate is nonnegative. -/
  rate_nonneg : 0 ≤ rate
  /-- Quantity capacity is nonnegative. -/
  qtyCap_nonneg : 0 ≤ qtyCap

/-- A **separable piecewise-linear concave (PLC) Fisher market** ([Vazirani2007], Exercise 5.5,
pp. 133–134): each buyer `i` has budget `budget i ≥ 0` and, for each good `g`, a finite list of
quantity-capped linear utility segments `segments i g` (the derivative steps `g_{i g}` of
`f_{i g}`). -/
structure PLCFisherMarket (I G : Type*) where
  /-- Exogenous money budget `budget i` of buyer `i`. -/
  budget : I → ℝ
  /-- Available supply `supply g` of good `g`. -/
  supply : G → ℝ
  /-- Quantity-capped utility segments of buyer `i` for good `g`. -/
  segments : I → G → List PLCSegment
  /-- Buyer budgets are nonnegative. -/
  budget_nonneg : ∀ i : I, 0 ≤ budget i
  /-- Good supplies are nonnegative. -/
  supply_nonneg : ∀ g : G, 0 ≤ supply g

namespace PLCFisherMarket

section FixedPoint

variable {I G : Type*} (M : PLCFisherMarket I G)

/-- Segment index `(g, k)` for buyer `i` in PLC Fisher market `M`. -/
abbrev Seg (i : I) := Σ g : G, Fin (M.segments i g).length

/-- Marginal utility rate of PLC segment `seg` for buyer `i`. -/
def segRate (i : I) (seg : M.Seg i) : ℝ :=
  ((M.segments i seg.fst)[seg.snd]).rate

theorem segRate_eq (i : I) (seg : M.Seg i) :
    M.segRate i seg = ((M.segments i seg.fst)[seg.snd]).rate := by rfl

/-- Quantity capacity of PLC segment `seg` for buyer `i`. -/
def segQtyCap (i : I) (seg : M.Seg i) : ℝ :=
  ((M.segments i seg.fst)[seg.snd]).qtyCap

theorem segQtyCap_eq (i : I) (seg : M.Seg i) :
    M.segQtyCap i seg = ((M.segments i seg.fst)[seg.snd]).qtyCap := by rfl

theorem segRate_nonneg (i : I) (seg : M.Seg i) : 0 ≤ M.segRate i seg :=
  ((M.segments i seg.fst)[seg.snd]).rate_nonneg

theorem segQtyCap_nonneg (i : I) (seg : M.Seg i) : 0 ≤ M.segQtyCap i seg :=
  ((M.segments i seg.fst)[seg.snd]).qtyCap_nonneg

variable [Fintype G]

/-- A segment quantity allocation `x : M.Seg i → ℝ` is budget-feasible at prices `p` if every
segment's quantity lies in `[0, segQtyCap]` and total expenditure is at most `M.budget i`. -/
@[expose] def IsFeasibleBundle (p : G → ℝ) (i : I) (x : M.Seg i → ℝ) : Prop :=
  (∀ seg, 0 ≤ x seg ∧ x seg ≤ M.segQtyCap i seg) ∧
    ∑ seg : M.Seg i, p seg.fst * x seg ≤ M.budget i

/-- Total PLC utility derived by buyer `i` from segment quantity allocation `x`. -/
def bundleUtility (i : I) (x : M.Seg i → ℝ) : ℝ :=
  ∑ seg : M.Seg i, M.segRate i seg * x seg

theorem bundleUtility_eq (i : I) (x : M.Seg i → ℝ) :
    M.bundleUtility i x = ∑ seg : M.Seg i, M.segRate i seg * x seg := by rfl

/-- Segment quantity allocation `x` is optimal for buyer `i` at prices `p`. -/
@[expose] def IsOptimalBundle (p : G → ℝ) (i : I) (x : M.Seg i → ℝ) : Prop :=
  M.IsFeasibleBundle p i x ∧
    ∀ x', M.IsFeasibleBundle p i x' → M.bundleUtility i x' ≤ M.bundleUtility i x

/-- Total quantity of good `g` allocated to buyer `i` across all segments of `(i, g)`. -/
def goodQty (i : I) (x : M.Seg i → ℝ) (g : G) : ℝ :=
  ∑ k : Fin (M.segments i g).length, x ⟨g, k⟩

omit [Fintype G] in
theorem goodQty_eq (i : I) (x : M.Seg i → ℝ) (g : G) :
    M.goodQty i x g = ∑ k : Fin (M.segments i g).length, x ⟨g, k⟩ := by rfl

/-- A **PLC Fisher market equilibrium** ([Vazirani2007], Exercise 5.5, pp. 133–134): positive
prices `p` and segment quantity allocations `x i` such that each buyer chooses an optimal bundle,
each buyer exhausts her budget, and aggregate consumption of every good equals `M.supply g`. -/
@[expose] def IsEquilibrium [Fintype I] (x : ∀ i : I, M.Seg i → ℝ) (p : G → ℝ) : Prop :=
  (∀ g, 0 < p g) ∧
    (∀ i, M.IsOptimalBundle p i (x i)) ∧
    (∀ i, ∑ seg : M.Seg i, p seg.fst * x i seg = M.budget i) ∧
    (∀ g, ∑ i : I, M.goodQty i (x i) g = M.supply g)

/-- **Induced spending-constraint market `H(p)`** ([Vazirani2007], Exercise 5.5, p. 133):
given nonnegative prices `p` (via `max 0 (p g)`), convert each quantity-capped segment
`(rate, qtyCap)` for good `g` into a spending-capped segment `(rate, max 0 (p g) * qtyCap)`,
formalizing `h_{i g}(y) = g_{i g}(y / p_g)`. -/
def toSpendingConstraint (p : G → ℝ) : SpendingConstraintMarket I G where
  budget := M.budget
  supply := M.supply
  segments i g :=
    (M.segments i g).map fun seg =>
      { rate := seg.rate
        cap := max 0 (p g) * seg.qtyCap
        rate_nonneg := seg.rate_nonneg
        cap_nonneg := mul_nonneg (le_max_left _ _) seg.qtyCap_nonneg }
  budget_nonneg := M.budget_nonneg
  supply_nonneg := M.supply_nonneg

omit [Fintype G] in
@[simp] theorem toSpendingConstraint_budget (p : G → ℝ) :
    (M.toSpendingConstraint p).budget = M.budget := by rfl

omit [Fintype G] in
@[simp] theorem toSpendingConstraint_supply (p : G → ℝ) :
    (M.toSpendingConstraint p).supply = M.supply := by rfl

/-- Canonical bijection between segment indices of `M` and `M.toSpendingConstraint p`. -/
def segEquiv (p : G → ℝ) (i : I) : M.Seg i ≃ (M.toSpendingConstraint p).Seg i where
  toFun seg := ⟨seg.fst, ⟨seg.snd.val, by simp [toSpendingConstraint, seg.snd.isLt]⟩⟩
  invFun seg := ⟨seg.fst, ⟨seg.snd.val, by simpa [toSpendingConstraint] using seg.snd.isLt⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype G] in
private theorem toSpendingConstraint_segRate (p : G → ℝ) (i : I) (seg : M.Seg i) :
    (M.toSpendingConstraint p).segRate i (M.segEquiv p i seg) = M.segRate i seg := by
  simp only [SpendingConstraintMarket.segRate, SpendingConstraintMarket.segAt, toSpendingConstraint,
    segEquiv, segRate, Fin.getElem_fin, List.getElem_map]
  rfl

omit [Fintype G] in
private theorem toSpendingConstraint_segCap {p : G → ℝ} (hp : ∀ g, 0 ≤ p g) (i : I)
    (seg : M.Seg i) :
    (M.toSpendingConstraint p).segCap i (M.segEquiv p i seg) = p seg.fst * M.segQtyCap i seg := by
  simp only [SpendingConstraintMarket.segCap, SpendingConstraintMarket.segAt, toSpendingConstraint,
    segEquiv, segQtyCap, Fin.getElem_fin, List.getElem_map, max_eq_right (hp _)]
  rfl

/-- **Exercise 5.5 (fixed-point equivalence)** ([Vazirani2007], Chapter 5, pp. 133–134):
positive prices `p` are equilibrium prices of the piecewise-linear concave Fisher market `M` if
and only if `p` are equilibrium prices of the induced spending-constraint market
`M.toSpendingConstraint p`. -/
theorem isEquilibriumPrice_iff_spendingFixedPoint [Fintype I] {p : G → ℝ} (hp : ∀ g, 0 < p g) :
    (∃ x, M.IsEquilibrium x p) ↔ (∃ s, (M.toSpendingConstraint p).IsEquilibrium s p) := by
  let toSpend : ∀ i, (M.Seg i → ℝ) → (M.toSpendingConstraint p).Seg i → ℝ :=
    fun i x seg' => p seg'.fst * x ((M.segEquiv p i).symm seg')
  have hsum_spend (i : I) (x : M.Seg i → ℝ) :
      ∑ seg' : (M.toSpendingConstraint p).Seg i, toSpend i x seg' =
        ∑ seg : M.Seg i, p seg.fst * x seg :=
    Fintype.sum_equiv (M.segEquiv p i).symm _ _ fun _ => rfl
  have hcancel (i : I) (s : (M.toSpendingConstraint p).Seg i → ℝ) :
      toSpend i (fun seg => s (M.segEquiv p i seg) / p seg.fst) = s :=
    funext fun seg' => by simp [toSpend, segEquiv, mul_div_cancel₀ _ (hp seg'.fst).ne']
  have hgood (i : I) (x : M.Seg i → ℝ) (g : G) :
      (M.toSpendingConstraint p).goodSpend i (toSpend i x) g = p g * M.goodQty i x g := by
    rw [SpendingConstraintMarket.goodSpend, goodQty, Finset.mul_sum]
    exact Fintype.sum_equiv (finCongr (by simp [toSpendingConstraint])) _ _ fun _ => rfl
  have hfeas_iff (i : I) (x : M.Seg i → ℝ) :
      M.IsFeasibleBundle p i x ↔ (M.toSpendingConstraint p).IsFeasibleSpending i (toSpend i x) := by
    simp only [IsFeasibleBundle, SpendingConstraintMarket.IsFeasibleSpending,
      hsum_spend, toSpendingConstraint_budget]
    refine and_congr_left fun _ => Equiv.forall_congr (M.segEquiv p i) fun seg => ?_
    rw [M.toSpendingConstraint_segCap (fun g => (hp g).le) i seg]
    simp only [toSpend, Equiv.symm_apply_apply, show (M.segEquiv p i seg).fst = seg.fst from rfl,
      mul_nonneg_iff_of_pos_left (hp seg.fst), mul_le_mul_iff_right₀ (hp seg.fst)]
  have hutil_eq (i : I) (x : M.Seg i → ℝ) :
      (M.toSpendingConstraint p).spendingUtility p i (toSpend i x) = M.bundleUtility i x :=
    Fintype.sum_equiv (M.segEquiv p i).symm _ _ fun seg' => by
      have hr := Equiv.apply_symm_apply (M.segEquiv p i) seg' ▸
        M.toSpendingConstraint_segRate p i ((M.segEquiv p i).symm seg')
      rw [SpendingConstraintMarket.segBpb, hr, ← mul_assoc, div_mul_cancel₀ _ (hp seg'.fst).ne']
  have hopt_iff (i : I) (x : M.Seg i → ℝ) :
      M.IsOptimalBundle p i x ↔ (M.toSpendingConstraint p).IsOptimalSpending p i (toSpend i x) :=
    and_congr (hfeas_iff i x)
      ⟨fun ho s' hs' => by
        let x' : M.Seg i → ℝ := fun seg => s' (M.segEquiv p i seg) / p seg.fst
        simpa only [← hutil_eq i x, ← hutil_eq i x', x', hcancel] using
          ho x' ((hfeas_iff i x').2 (hcancel i s' ▸ hs')),
       fun ho x' hx' => hutil_eq i x' ▸ hutil_eq i x ▸ ho (toSpend i x') ((hfeas_iff i x').1 hx')⟩
  refine ⟨fun ⟨x, _, hopt, hbud, hclear⟩ =>
      ⟨fun i => toSpend i (x i), hp, fun i => (hopt_iff i (x i)).1 (hopt i),
        fun i => (hsum_spend i (x i)).trans (hbud i),
        fun g => by simp_rw [hgood, ← Finset.mul_sum, hclear g, toSpendingConstraint_supply]⟩,
    fun ⟨s, _, hopt, hbud, hclear⟩ =>
      ⟨fun i seg => s i (M.segEquiv p i seg) / p seg.fst, hp,
        fun i => (hopt_iff i _).2 (hcancel i (s i) ▸ hopt i),
        fun i => (hsum_spend i _).symm.trans (hcancel i (s i) ▸ hbud i),
        fun g => mul_left_cancel₀ (hp g).ne' (by
          rw [Finset.mul_sum]
          simp_rw [← hgood, hcancel, hclear g, toSpendingConstraint_supply])⟩⟩

/-- **Exercise 5.5 combined with Exercise 5.4** ([Vazirani2007], Chapter 5, pp. 133–134):
if `p'` is an equilibrium price vector of the spending-constraint market
`M.toSpendingConstraint p` (whose equilibrium prices are unique under positive supply and
sufficient positive-rate capacity), then `p = p'` if and only if `p` is an equilibrium price
vector of the PLC Fisher market `M`. -/
theorem isEquilibriumPrice_iff_eq_spendingEquilibrium [Fintype I] {p p' : G → ℝ}
    (hp : ∀ g, 0 < p g)
    (hsup : ∀ g, 0 < M.supply g)
    (hcap : ∀ i, M.budget i ≤ (M.toSpendingConstraint p).posRateCapSum i)
    {s' : ∀ i : I, (M.toSpendingConstraint p).Seg i → ℝ}
    (heq' : (M.toSpendingConstraint p).IsEquilibrium s' p') :
    p = p' ↔ ∃ x, M.IsEquilibrium x p := by
  rw [M.isEquilibriumPrice_iff_spendingFixedPoint hp]
  exact ⟨fun h => ⟨s', h.symm ▸ heq'⟩,
    fun ⟨_, hs⟩ => SpendingConstraintMarket.price_eq_of_isEquilibrium hsup hcap hs heq'⟩

end FixedPoint

end PLCFisherMarket

end Cslib.GameTheory.Market
