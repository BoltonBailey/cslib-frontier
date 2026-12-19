/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaxFlow.RealFlow
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Bipartite flow networks, min-cut exchange lemmas, and max-flow oracle interface

Generic bipartite money-flow network layer for the DPSV algorithm ([Vazirani2007], Chapter 5):
`FlowVertex`, `bipCap`, `cutGoods`, `cutBuyers`, `mkCut`, `bipNbr`, min-cut exchange lemmas
(`source_minCut_bipCap_iff`, `maxMinCut_bipCap_spec`, `minCut_bipCap_add_le`,
`maxMinCut_bipCap_add_lt`, `minCut_bipCap_sub_le`), bipartite flow bridge (`IsBipFlow`,
`ofRealFlow`, `toRealFlow`, `exists_nat_bipFlow`), and max-flow oracle interface
(`MaxFlowQuery`, `IsValidMaxFlowOracle`, `canonicalMaxFlowOracle`, `residual_bipCap_good_iff`,
`residual_bipCap_buyer_iff`).

## References

* [Vazirani2007]
-/

public section

namespace Cslib.GameTheory.Market.LinearFisherMarket

open Cslib.Algorithms.Lean.MaxFlow Cslib.WeightedCut

universe u

/-! ### Bipartite flow-network vertices and generic `RealFlow` bridge -/

/-- Vertices of the bipartite money-flow network `N(p)` ([Vazirani2007], Section 5.3.1, p. 108). -/
inductive FlowVertex (I G : Type*) where
  | source
  | good (g : G)
  | buyer (i : I)
  | sink
  deriving DecidableEq

instance instFintypeFlowVertex {I G : Type*} [Fintype I] [Fintype G] :
    Fintype (FlowVertex I G) :=
  Fintype.ofEquiv ((Unit ⊕ G) ⊕ (I ⊕ Unit))
    { toFun
        | .inl (.inl ()) => .source
        | .inl (.inr g) => .good g
        | .inr (.inl i) => .buyer i
        | .inr (.inr ()) => .sink
      invFun
        | .source => .inl (.inl ())
        | .good g => .inl (.inr g)
        | .buyer i => .inr (.inl i)
        | .sink => .inr (.inr ())
      left_inv v := by rcases v with (⟨⟩ | g) | (i | ⟨⟩) <;> rfl
      right_inv v := by cases v <;> rfl }

private theorem sum_flowVertex {I G M : Type*} [Fintype I] [Fintype G] [AddCommMonoid M]
    (h : FlowVertex I G → M) :
    ∑ v : FlowVertex I G, h v =
      h .source + (∑ g : G, h (.good g)) + ((∑ i : I, h (.buyer i)) + h .sink) := by
  change ∑ v ∈ Finset.univ.map _, h v = _
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Fintype.sum_sum_type, Fintype.sum_unique]
  rfl

section BipartiteNetwork

variable {I G : Type*}

private def bigM (A : Finset G) (B : Finset I) (a : G → ℝ) (b : I → ℝ) : ℝ :=
  (∑ g ∈ A, a g) + (∑ i ∈ B, b i) + 1

private theorem sum_lt_bigM {A : Finset G} {B : Finset I} {a : G → ℝ} {b : I → ℝ}
    (hb : ∀ i ∈ B, 0 ≤ b i) : ∑ g ∈ A, a g < bigM A B a b := by
  unfold bigM
  linarith [Finset.sum_nonneg hb]

private theorem bigM_nonneg {A : Finset G} {B : Finset I} {a : G → ℝ} {b : I → ℝ}
    (ha : ∀ g ∈ A, 0 ≤ a g) (hb : ∀ i ∈ B, 0 ≤ b i) : 0 ≤ bigM A B a b :=
  ((Finset.sum_nonneg ha).trans_lt (sum_lt_bigM hb)).le

/-- Capacity matrix on `FlowVertex I G` for a bipartite subnetwork on active goods `A ⊆ G`, active
buyers `B ⊆ I`, capacities `a`, `b`, and bipartite edge relation `E : G → I → Prop`. -/
noncomputable def bipCap (A : Finset G) (B : Finset I)
    (a : G → ℝ) (b : I → ℝ) (E : G → I → Prop) :
    FlowVertex I G → FlowVertex I G → ℝ :=
  open scoped Classical in fun u v =>
    match u, v with
    | .source, .good g => if g ∈ A then a g else 0
    | .good g, .buyer i => if g ∈ A ∧ i ∈ B ∧ E g i then bigM A B a b else 0
    | .buyer i, .sink => if i ∈ B then b i else 0
    | _, _ => 0

/-- Entries of `bipCap A B a b E` are nonnegative when `a` on `A` and `b` on `B` are nonnegative. -/
theorem bipCap_nonneg {A : Finset G} {B : Finset I} {a : G → ℝ} {b : I → ℝ}
    {E : G → I → Prop} (ha : ∀ g ∈ A, 0 ≤ a g) (hb : ∀ i ∈ B, 0 ≤ b i)
    (u v : FlowVertex I G) : 0 ≤ bipCap A B a b E u v := by
  have hM := bigM_nonneg ha hb
  cases u <;> cases v <;> simp only [bipCap] <;> try exact le_rfl
  all_goals split_ifs with h <;> try exact le_rfl
  · exact ha _ h
  · exact hM
  · exact hb _ h

section CutHelpers

variable [DecidableEq I] [DecidableEq G]

/-- Active goods placed on the source side of cut `X`. -/
@[expose] def cutGoods (A : Finset G) (X : Finset (FlowVertex I G)) : Finset G :=
  A.filter fun g => .good g ∈ X

/-- Active buyers placed on the source side of cut `X`. -/
@[expose] def cutBuyers (B : Finset I) (X : Finset (FlowVertex I G)) : Finset I :=
  B.filter fun i => .buyer i ∈ X

/-- Membership characterization of `cutGoods`. -/
@[scoped grind =] theorem mem_cutGoods {A : Finset G} {X : Finset (FlowVertex I G)} {g : G} :
    g ∈ cutGoods A X ↔ g ∈ A ∧ FlowVertex.good g ∈ X :=
  Finset.mem_filter

/-- Membership characterization of `cutBuyers`. -/
@[scoped grind =] theorem mem_cutBuyers {B : Finset I} {X : Finset (FlowVertex I G)} {i : I} :
    i ∈ cutBuyers B X ↔ i ∈ B ∧ FlowVertex.buyer i ∈ X :=
  Finset.mem_filter

/-- Build the `s`–`t` cut `{.source} ∪ A₁ ∪ B₁`. -/
def mkCut (A₁ : Finset G) (B₁ : Finset I) : Finset (FlowVertex I G) :=
  insert .source (A₁.image .good ∪ B₁.image .buyer)

/-- The source vertex always belongs to `mkCut A₁ B₁`. -/
theorem source_mem_mkCut (A₁ : Finset G) (B₁ : Finset I) :
    FlowVertex.source ∈ mkCut A₁ B₁ :=
  Finset.mem_insert_self _ _

/-- The sink vertex never belongs to `mkCut A₁ B₁`. -/
theorem sink_notMem_mkCut (A₁ : Finset G) (B₁ : Finset I) :
    FlowVertex.sink ∉ mkCut A₁ B₁ := by
  simp [mkCut]

/-- A good vertex belongs to `mkCut A₁ B₁` iff its good lies in `A₁`. -/
@[scoped grind =] theorem good_mem_mkCut_iff (A₁ : Finset G) (B₁ : Finset I) (g : G) :
    FlowVertex.good g ∈ mkCut A₁ B₁ ↔ g ∈ A₁ := by
  simp [mkCut]

/-- A buyer vertex belongs to `mkCut A₁ B₁` iff its buyer lies in `B₁`. -/
@[scoped grind =] theorem buyer_mem_mkCut_iff (A₁ : Finset G) (B₁ : Finset I) (i : I) :
    FlowVertex.buyer i ∈ mkCut A₁ B₁ ↔ i ∈ B₁ := by
  simp [mkCut]

end CutHelpers

/-- Bipartite neighborhood `Γ_B(S)` of `S` inside `B` under edge relation `E`. -/
@[expose] noncomputable def bipNbr (B : Finset I) (E : G → I → Prop) (S : Finset G) : Finset I :=
  open scoped Classical in B.filter fun i => ∃ g ∈ S, E g i

/-- Membership characterization of `bipNbr`. -/
@[scoped grind =] theorem mem_bipNbr {B : Finset I} {E : G → I → Prop} {S : Finset G} {i : I} :
    i ∈ bipNbr B E S ↔ i ∈ B ∧ ∃ g ∈ S, E g i := by
  classical simp [bipNbr]

/-- The bipartite neighborhood of the empty set of goods is empty. -/
theorem bipNbr_empty (B : Finset I) (E : G → I → Prop) : bipNbr B E ∅ = ∅ := by
  ext i
  simp [mem_bipNbr]

/-- Bipartite neighborhoods distribute over union. -/
theorem bipNbr_union [DecidableEq I] [DecidableEq G] (B : Finset I) (E : G → I → Prop)
    (S₁ S₂ : Finset G) : bipNbr B E (S₁ ∪ S₂) = bipNbr B E S₁ ∪ bipNbr B E S₂ := by
  ext i
  simp only [mem_bipNbr, Finset.mem_union, or_and_right, exists_or, and_or_left]

/-- Bipartite neighborhood of an intersection is contained in the intersection of neighborhoods. -/
theorem bipNbr_inter_subset [DecidableEq I] [DecidableEq G] (B : Finset I)
    (E : G → I → Prop) (S₁ S₂ : Finset G) :
    bipNbr B E (S₁ ∩ S₂) ⊆ bipNbr B E S₁ ∩ bipNbr B E S₂ := fun _ _ => by grind

/-- Monotonicity of `bipNbr B E` in the good set. -/
theorem bipNbr_mono {B : Finset I} {E : G → I → Prop} {S T : Finset G} (hST : S ⊆ T) :
    bipNbr B E S ⊆ bipNbr B E T := fun _ _ => by grind

/-- Bipartite money flow feasibility predicate on a subnetwork `(A, B, a, b, E)`. -/
@[expose] def IsBipFlow (A : Finset G) (B : Finset I)
    (a : G → ℝ) (b : I → ℝ) (E : G → I → Prop) (f : G → I → ℝ) : Prop :=
  (∀ g i, 0 ≤ f g i) ∧
  (∀ g i, 0 < f g i → g ∈ A ∧ i ∈ B ∧ E g i) ∧
  (∀ g ∈ A, ∑ i ∈ B, f g i ≤ a g) ∧
  (∀ i ∈ B, ∑ g ∈ A, f g i ≤ b i)

section BipFlowAPI

variable {A : Finset G} {B : Finset I} {a : G → ℝ} {b : I → ℝ} {E : G → I → Prop} {f : G → I → ℝ}

/-- A bipartite flow vanishes outside its active support. -/
theorem IsBipFlow.eq_zero_of_not_support (hf : IsBipFlow A B a b E f) {g : G} {i : I}
    (h : ¬ (g ∈ A ∧ i ∈ B ∧ E g i)) : f g i = 0 :=
  le_antisymm (not_lt.1 fun hpos => h (hf.2.1 g i hpos)) (hf.1 g i)

/-- A bipartite flow vanishes on goods outside its active set. -/
theorem IsBipFlow.eq_zero_of_notMem_goods (hf : IsBipFlow A B a b E f) {g : G}
    (hg : g ∉ A) (i : I) : f g i = 0 :=
  hf.eq_zero_of_not_support fun h => hg h.1

/-- A bipartite flow vanishes on buyers outside its active set. -/
theorem IsBipFlow.eq_zero_of_notMem_buyers (hf : IsBipFlow A B a b E f) (g : G) {i : I}
    (hi : i ∉ B) : f g i = 0 :=
  hf.eq_zero_of_not_support fun h => hi h.2.1

/-- The money a buyer receives from a superset of active goods equals what it receives from `A`. -/
theorem IsBipFlow.sum_goods_of_subset (hf : IsBipFlow A B a b E f) {s : Finset G}
    (hs : A ⊆ s) (i : I) : ∑ g ∈ s, f g i = ∑ g ∈ A, f g i :=
  (Finset.sum_subset hs fun _ _ hg => hf.eq_zero_of_notMem_goods hg i).symm

/-- The money a good sends to any superset of active buyers equals what it sends to `B`. -/
theorem IsBipFlow.sum_buyers_of_subset (hf : IsBipFlow A B a b E f) {s : Finset I}
    (hs : B ⊆ s) (g : G) : ∑ i ∈ s, f g i = ∑ i ∈ B, f g i :=
  (Finset.sum_subset hs fun _ _ hi => hf.eq_zero_of_notMem_buyers g hi).symm

private theorem IsBipFlow.lt_bigM (ha : ∀ g ∈ A, 0 ≤ a g) (hb : ∀ i ∈ B, 0 ≤ b i)
    (hf : IsBipFlow A B a b E f) {g : G} (hg : g ∈ A) {i : I} (hi : i ∈ B) :
    f g i < bigM A B a b :=
  ((Finset.single_le_sum (fun i' _ => hf.1 g i') hi).trans
    ((hf.2.2.1 g hg).trans (Finset.single_le_sum ha hg))).trans_lt (sum_lt_bigM hb)

private theorem sum_le_of_support_subset {α : Type*} {s t : Finset α} {v : α → ℝ}
    (hv : ∀ x ∈ t, 0 ≤ v x) (hsupp : ∀ x ∈ s, v x ≠ 0 → x ∈ t) :
    ∑ x ∈ s, v x ≤ ∑ x ∈ t, v x := by
  classical
  rw [← Finset.sum_filter_of_ne hsupp]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ hx => (Finset.mem_filter.1 hx).2)
    fun x hx _ => hv x hx

/-- If all positive flow into buyers `H` comes from goods `J ⊆ A`, `H` receives at most `J`'s
outflow. -/
theorem IsBipFlow.sum_spent_le_of_closed (hf : IsBipFlow A B a b E f)
    {J : Finset G} {H : Finset I} (hJ : J ⊆ A) (hin : ∀ g ∈ A, ∀ i ∈ H, 0 < f g i → g ∈ J) :
    ∑ i ∈ H, ∑ g ∈ A, f g i ≤ ∑ g ∈ J, ∑ i ∈ B, f g i :=
  ((by
      rw [Finset.sum_comm]
      exact (Finset.sum_subset hJ fun g hg hgJ => Finset.sum_eq_zero fun i hi =>
        le_antisymm (not_lt.1 fun h => hgJ (hin g hg i hi h)) (hf.1 g i)).symm :
        ∑ i ∈ H, ∑ g ∈ A, f g i = ∑ g ∈ J, ∑ i ∈ H, f g i).trans_le <|
    Finset.sum_le_sum fun g _ => sum_le_of_support_subset (fun i _ => hf.1 g i) fun i _ h =>
      (hf.2.1 g i ((hf.1 g i).lt_of_ne' h)).2.1)

/-- If moreover all positive flow out of `J` goes to `H`, `H` receives exactly `J`'s outflow. -/
theorem IsBipFlow.sum_spent_eq_of_closed (hf : IsBipFlow A B a b E f)
    {J : Finset G} {H : Finset I} (hJ : J ⊆ A) (hin : ∀ g ∈ A, ∀ i ∈ H, 0 < f g i → g ∈ J)
    (hout : ∀ g ∈ J, ∀ i, 0 < f g i → i ∈ H) :
    ∑ i ∈ H, ∑ g ∈ A, f g i = ∑ g ∈ J, ∑ i ∈ B, f g i :=
  le_antisymm (hf.sum_spent_le_of_closed hJ hin) <|
    (Finset.sum_le_sum fun g hg => sum_le_of_support_subset (fun i _ => hf.1 g i)
      fun i _ h => hout g hg i ((hf.1 g i).lt_of_ne' h)).trans <| by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hJ fun g _ _ => hf.1 g i

end BipFlowAPI

variable [Fintype I] [Fintype G]

/-- The total flow of a bipartite flow is carried by its active goods and buyers. -/
theorem IsBipFlow.sum_univ {A : Finset G} {B : Finset I} {a : G → ℝ} {b : I → ℝ}
    {E : G → I → Prop} {f : G → I → ℝ} (hf : IsBipFlow A B a b E f) :
    ∑ g, ∑ i, f g i = ∑ g ∈ A, ∑ i ∈ B, f g i := by
  rw [← Finset.sum_subset (Finset.subset_univ A) fun g _ hg =>
    Finset.sum_eq_zero fun i _ => hf.eq_zero_of_notMem_goods hg i]
  exact Finset.sum_congr rfl fun g _ => hf.sum_buyers_of_subset (Finset.subset_univ B) g

section MinCutExchange

variable [DecidableEq I] [DecidableEq G]

private theorem cutWeight_le_of_minCut {W : FlowVertex I G → FlowVertex I G → ℝ}
    {X Y : Finset (FlowVertex I G)}
    (hmin : ↑(cutWeight W X) = minRealCutBetween W .source .sink)
    (hs : FlowVertex.source ∈ Y) (ht : FlowVertex.sink ∉ Y) :
    cutWeight W X ≤ cutWeight W Y :=
  WithTop.coe_le_coe.mp (hmin.trans_le (minRealCutBetween_le_cutWeight W hs ht))

private theorem cutWeight_bipCap {A : Finset G} {B : Finset I} {a : G → ℝ} {b : I → ℝ}
    {E : G → I → Prop} {X : Finset (FlowVertex I G)}
    (hs : FlowVertex.source ∈ X) (ht : FlowVertex.sink ∉ X) :
    cutWeight (bipCap A B a b E) X =
      (∑ g ∈ A \ cutGoods A X, a g) +
      (∑ g ∈ cutGoods A X, ∑ i ∈ B \ cutBuyers B X,
        open scoped Classical in if E g i then bigM A B a b else 0) +
      (∑ i ∈ cutBuyers B X, b i) := by
  classical
  have key : cutWeight (bipCap A B a b E) X =
      ∑ u : FlowVertex I G, ∑ v : FlowVertex I G,
        if u ∈ X ∧ v ∉ X then bipCap A B a b E u v else 0 := by
    rw [cutWeight, ← Finset.univ_inter X, ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sdiff_eq_filter, Finset.sum_filter]
    by_cases hu : u ∈ X <;> simp [hu]
  rw [key, sum_flowVertex]
  simp_rw [sum_flowVertex]
  simp only [bipCap, hs, ht, not_false_eq_true, true_and, and_true, false_and, ite_self,
    Finset.sum_const_zero, zero_add, add_zero]
  congr 1
  · congr 1
    · rw [← Finset.univ_inter (A \ cutGoods A X), ← Finset.sum_ite_mem]
      exact Finset.sum_congr rfl fun g _ => by grind
    · rw [← Finset.univ_inter (cutGoods A X), ← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.univ_inter (B \ cutBuyers B X), ← Finset.sum_ite_mem]
      by_cases hg : g ∈ cutGoods A X
      · simp only [hg, ↓reduceIte, mem_cutGoods.1 hg, true_and]
        exact Finset.sum_congr rfl fun i _ => by grind
      · simp only [hg, ↓reduceIte]
        exact Finset.sum_eq_zero fun i _ => by grind
  · rw [← Finset.univ_inter (cutBuyers B X), ← Finset.sum_ite_mem]
    exact Finset.sum_congr rfl fun i _ => by grind

/-- Weight of a bipartite `s`–`t` cut `X` crossing no active bipartite arc. -/
theorem cutWeight_bipCap_of_no_cross {A : Finset G} {B : Finset I} {a : G → ℝ} {b : I → ℝ}
    {E : G → I → Prop} {X : Finset (FlowVertex I G)} (hs : FlowVertex.source ∈ X)
    (ht : FlowVertex.sink ∉ X) (hnc : ∀ g ∈ cutGoods A X, ∀ i ∈ B \ cutBuyers B X, ¬ E g i) :
    cutWeight (bipCap A B a b E) X =
      (∑ g ∈ A \ cutGoods A X, a g) + ∑ i ∈ cutBuyers B X, b i := by
  classical
  rw [cutWeight_bipCap hs ht, Finset.sum_eq_zero fun g hg =>
    Finset.sum_eq_zero fun i hi => by simp [hnc g hg i hi], add_zero]

/-- The cut `{s} ∪ A' ∪ B'` with no active arc from `A'` to `B \ B'` weighs `a(A \ A') + b(B')`. -/
theorem cutWeight_bipCap_mkCut {A : Finset G} {B : Finset I} {a : G → ℝ} {b : I → ℝ}
    {E : G → I → Prop} {A' : Finset G} {B' : Finset I} (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hnc : ∀ g ∈ A', ∀ i ∈ B \ B', ¬ E g i) :
    cutWeight (bipCap A B a b E) (mkCut A' B') = (∑ g ∈ A \ A', a g) + ∑ i ∈ B', b i := by
  have hG : cutGoods A (mkCut A' B') = A' := Finset.ext fun _ => by grind
  have hB : cutBuyers B (mkCut A' B') = B' := Finset.ext fun _ => by grind
  rw [cutWeight_bipCap_of_no_cross (source_mem_mkCut _ _) (sink_notMem_mkCut _ _)
    (hG.symm ▸ hB.symm ▸ hnc), hG, hB]

/-- The source-singleton cut in `bipCap A B a b E` weighs `∑ g ∈ A, a g`. -/
theorem cutWeight_bipCap_source (A : Finset G) (B : Finset I) (a : G → ℝ) (b : I → ℝ)
    (E : G → I → Prop) :
    cutWeight (bipCap A B a b E) ({.source} : Finset (FlowVertex I G)) = ∑ g ∈ A, a g := by
  simpa [mkCut] using cutWeight_bipCap_mkCut (A := A) (B := B) (a := a) (b := b) (E := E)
    (Finset.empty_subset A) (Finset.empty_subset B) (by simp)

/-- The sink-complement cut in `bipCap A B a b E` weighs `∑ i ∈ B, b i`. -/
theorem cutWeight_bipCap_sink (A : Finset G) (B : Finset I) (a : G → ℝ) (b : I → ℝ)
    (E : G → I → Prop) :
    cutWeight (bipCap A B a b E) (Finset.univ \ ({.sink} : Finset (FlowVertex I G))) =
      ∑ i ∈ B, b i := by
  rw [cutWeight_bipCap (by simp) (by simp)]
  simp [cutGoods, cutBuyers]

variable {A : Finset G} {B : Finset I} {a : G → ℝ} {b : I → ℝ} {E : G → I → Prop}

private theorem sum_lt_cutWeight_bipCap_of_cross
    (ha : ∀ g ∈ A, 0 ≤ a g) (hb : ∀ i ∈ B, 0 ≤ b i)
    {X : Finset (FlowVertex I G)} (hs : FlowVertex.source ∈ X) (ht : FlowVertex.sink ∉ X)
    {g₀ : G} (hg₀ : g₀ ∈ cutGoods A X) {i₀ : I} (hi₀ : i₀ ∈ B \ cutBuyers B X) (hE : E g₀ i₀) :
    ∑ g ∈ A, a g < cutWeight (bipCap A B a b E) X := by
  classical
  have hterm_nn (g : G) (i : I) : 0 ≤ if E g i then bigM A B a b else 0 := by
    split_ifs <;> [exact bigM_nonneg ha hb; exact le_rfl]
  have hmid : bigM A B a b ≤ ∑ g ∈ cutGoods A X, ∑ i ∈ B \ cutBuyers B X,
      if E g i then bigM A B a b else 0 := by
    have h1 : bigM A B a b ≤ ∑ i ∈ B \ cutBuyers B X, if E g₀ i then bigM A B a b else 0 := by
      simpa [hE] using Finset.single_le_sum (f := fun i => if E g₀ i then bigM A B a b else 0)
        (fun i _ => hterm_nn g₀ i) hi₀
    exact h1.trans (Finset.single_le_sum
      (fun g _ => Finset.sum_nonneg fun i _ => hterm_nn g i) hg₀)
  rw [cutWeight_bipCap hs ht]
  linarith [sum_lt_bigM (A := A) (a := a) hb,
    Finset.sum_nonneg fun g (hg : g ∈ A \ cutGoods A X) => ha g (Finset.mem_sdiff.1 hg).1,
    Finset.sum_nonneg fun i (hi : i ∈ cutBuyers B X) => hb i (mem_cutBuyers.1 hi).1]

/-- No minimum `s`–`t` cut in `bipCap A B a b E` crosses an active bipartite arc. -/
theorem no_cross_of_minCut (ha : ∀ g ∈ A, 0 ≤ a g) (hb : ∀ i ∈ B, 0 ≤ b i)
    {X : Finset (FlowVertex I G)} (hs : FlowVertex.source ∈ X) (ht : FlowVertex.sink ∉ X)
    (hmin : ↑(cutWeight (bipCap A B a b E) X) =
      minRealCutBetween (bipCap A B a b E) .source .sink) :
    ∀ g ∈ cutGoods A X, ∀ i ∈ B \ cutBuyers B X, ¬ E g i := fun g₀ hg₀ i₀ hi₀ hE => by
  have hle := cutWeight_le_of_minCut hmin (Finset.mem_singleton_self _) (by simp)
  rw [cutWeight_bipCap_source] at hle
  linarith [sum_lt_cutWeight_bipCap_of_cross ha hb hs ht hg₀ hi₀ hE]

/-- Packaged properties of `maxMinCut` on a bipartite network `bipCap A B a b E`. -/
theorem maxMinCut_bipCap_spec (ha : ∀ g ∈ A, 0 ≤ a g) (hb : ∀ i ∈ B, 0 ≤ b i)
    {F : FlowVertex I G × FlowVertex I G → ℝ}
    (hF : IsFeasibleRealFlow (bipCap A B a b E) .source .sink F)
    (hFmax : IsMaxRealFlow (bipCap A B a b E) .source .sink (realNetOut F .source)) :
    let S := maxMinCut (bipCap A B a b E) F .sink
    FlowVertex.source ∈ S ∧ FlowVertex.sink ∉ S ∧
      ↑(cutWeight (bipCap A B a b E) S) = minRealCutBetween (bipCap A B a b E) .source .sink ∧
      ∀ g ∈ cutGoods A S, ∀ i ∈ B \ cutBuyers B S, ¬ E g i := by
  have hs := source_mem_maxMinCut hF hFmax (by simp)
  have ht := sink_notMem_maxMinCut (bipCap A B a b E) F .sink
  have hmc := cutWeight_maxMinCut (bipCap_nonneg ha hb (E := E)) (by simp) hF hFmax
  exact ⟨hs, ht, hmc, no_cross_of_minCut ha hb hs ht hmc⟩

/-- Moving `K ⊆ A \ cutGoods A X` and `L ⊆ B \ cutBuyers B X` (closed under `E`) to the source
side of a min-cut `X` shifts cut weight by `-a(K) + b(L)`, so `a(K) ≤ b(L)`. -/
theorem minCut_bipCap_add_le (ha : ∀ g ∈ A, 0 ≤ a g) (hb : ∀ i ∈ B, 0 ≤ b i)
    {X : Finset (FlowVertex I G)} (hs : FlowVertex.source ∈ X) (ht : FlowVertex.sink ∉ X)
    (hmin : ↑(cutWeight (bipCap A B a b E) X) =
      minRealCutBetween (bipCap A B a b E) .source .sink)
    {K : Finset G} (hK : K ⊆ A \ cutGoods A X) {L : Finset I} (hL : L ⊆ B \ cutBuyers B X)
    (hKL : ∀ g ∈ K, ∀ i ∈ (B \ cutBuyers B X) \ L, ¬ E g i) :
    cutWeight (bipCap A B a b E) (mkCut (cutGoods A X ∪ K) (cutBuyers B X ∪ L)) =
        cutWeight (bipCap A B a b E) X - (∑ g ∈ K, a g) + ∑ i ∈ L, b i ∧
      ∑ g ∈ K, a g ≤ ∑ i ∈ L, b i := by
  set A₁ := cutGoods A X
  set B₁ := cutBuyers B X
  have hnc := no_cross_of_minCut ha hb hs ht hmin
  have hX := cutWeight_bipCap_of_no_cross (a := a) (b := b) hs ht hnc
  have hY := cutWeight_bipCap_mkCut (A' := A₁ ∪ K) (B' := B₁ ∪ L) (a := a) (b := b) (E := E)
    (Finset.union_subset (Finset.filter_subset _ _) (hK.trans Finset.sdiff_subset))
    (Finset.union_subset (Finset.filter_subset _ _) (hL.trans Finset.sdiff_subset))
    fun g hg i hi => by grind
  rw [Finset.sdiff_union_distrib, ← Finset.sdiff_sdiff_left',
    Finset.sum_union (Finset.disjoint_sdiff.mono_right hL)] at hY
  have hle := cutWeight_le_of_minCut hmin
    (source_mem_mkCut (A₁ ∪ K) (B₁ ∪ L)) (sink_notMem_mkCut _ _)
  have hA₂ := Finset.sum_sdiff hK (f := a)
  exact ⟨by linarith, by linarith⟩

/-- For `maxMinCut`, `minCut_bipCap_add_le` is strict whenever `K` or `L` is nonempty. -/
theorem maxMinCut_bipCap_add_lt (ha : ∀ g ∈ A, 0 ≤ a g) (hb : ∀ i ∈ B, 0 ≤ b i)
    {F : FlowVertex I G × FlowVertex I G → ℝ}
    (hF : IsFeasibleRealFlow (bipCap A B a b E) .source .sink F)
    (hFmax : IsMaxRealFlow (bipCap A B a b E) .source .sink (realNetOut F .source))
    {K : Finset G} (hK : K ⊆ A \ cutGoods A (maxMinCut (bipCap A B a b E) F .sink))
    {L : Finset I} (hL : L ⊆ B \ cutBuyers B (maxMinCut (bipCap A B a b E) F .sink))
    (hKL : ∀ g ∈ K, ∀ i ∈ (B \ cutBuyers B (maxMinCut (bipCap A B a b E) F .sink)) \ L, ¬ E g i)
    (hne : K.Nonempty ∨ L.Nonempty) :
    ∑ g ∈ K, a g < ∑ i ∈ L, b i := by
  obtain ⟨hs, ht, hmc, -⟩ := maxMinCut_bipCap_spec ha hb hF hFmax
  obtain ⟨hY, hle⟩ := minCut_bipCap_add_le ha hb hs ht hmc hK hL hKL
  refine lt_of_le_of_ne hle fun heq => ?_
  have hYS := subset_maxMinCut_of_minCut (bipCap_nonneg ha hb) (by simp) hF hFmax
    (source_mem_mkCut _ _) (sink_notMem_mkCut _ _) ((congrArg _ (by linarith)).trans hmc)
  rcases hne with ⟨g, hg⟩ | ⟨i, hi⟩
  · have := hYS (good_mem_mkCut_iff _ _ g |>.2 (Finset.mem_union_right _ hg))
    grind
  · have := hYS (buyer_mem_mkCut_iff _ _ i |>.2 (Finset.mem_union_right _ hi))
    grind

/-- Moving `J ⊆ cutGoods A X` and `H ⊆ cutBuyers B X` (with no arc from `cutGoods A X \ J`
into `H`) to the sink side of a min-cut `X` shows `b(H) ≤ a(J)`. -/
theorem minCut_bipCap_sub_le (ha : ∀ g ∈ A, 0 ≤ a g) (hb : ∀ i ∈ B, 0 ≤ b i)
    {X : Finset (FlowVertex I G)} (hs : FlowVertex.source ∈ X) (ht : FlowVertex.sink ∉ X)
    (hmin : ↑(cutWeight (bipCap A B a b E) X) =
      minRealCutBetween (bipCap A B a b E) .source .sink)
    {J : Finset G} (hJ : J ⊆ cutGoods A X) {H : Finset I} (hH : H ⊆ cutBuyers B X)
    (hJH : ∀ g ∈ cutGoods A X \ J, ∀ i ∈ H, ¬ E g i) :
    ∑ i ∈ H, b i ≤ ∑ g ∈ J, a g := by
  set A₁ := cutGoods A X
  set B₁ := cutBuyers B X
  have hnc := no_cross_of_minCut ha hb hs ht hmin
  have hX := cutWeight_bipCap_of_no_cross (a := a) (b := b) hs ht hnc
  have hY := cutWeight_bipCap_mkCut (A' := A₁ \ J) (B' := B₁ \ H) (a := a) (b := b) (E := E)
    (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
    (Finset.sdiff_subset.trans (Finset.filter_subset _ _)) fun g hg i hi => by grind
  rw [Finset.sdiff_sdiff_eq_sdiff_union (hJ.trans (Finset.filter_subset _ _)),
    Finset.sum_union (Finset.sdiff_disjoint.mono_right hJ)] at hY
  have hle := cutWeight_le_of_minCut hmin
    (source_mem_mkCut (A₁ \ J) (B₁ \ H)) (sink_notMem_mkCut _ _)
  linarith [Finset.sum_sdiff hH (f := b)]

/-- **Generic Lemma 5.3 on any bipartite subnetwork**: `{.source}` is a min-cut in
`bipCap A B a b E` if and only if every `S ⊆ A` satisfies `∑ g ∈ S, a g ≤ ∑ i ∈ bipNbr B E S, b i`.
-/
theorem source_minCut_bipCap_iff (ha : ∀ g ∈ A, 0 ≤ a g) (hb : ∀ i ∈ B, 0 ≤ b i) :
    ↑(cutWeight (bipCap A B a b E) ({.source} : Finset (FlowVertex I G))) =
        minRealCutBetween (bipCap A B a b E) .source .sink ↔
      ∀ S ⊆ A, ∑ g ∈ S, a g ≤ ∑ i ∈ bipNbr B E S, b i := by
  refine ⟨fun hmin S hSA => ?_, fun hinv => le_antisymm ((le_minRealCutBetween_iff _ _).2
    fun X hs ht => ?_) (minRealCutBetween_le_cutWeight _ (Finset.mem_singleton_self _) (by simp))⟩
  · have hle := cutWeight_le_of_minCut hmin
      (source_mem_mkCut S (bipNbr B E S)) (sink_notMem_mkCut _ _)
    rw [cutWeight_bipCap_source,
      cutWeight_bipCap_mkCut (E := E) hSA (B' := bipNbr B E S) (fun i hi => by grind)
        fun g hg i hi => by grind] at hle
    linarith [Finset.sum_sdiff hSA (f := a)]
  · rw [WithTop.coe_le_coe, cutWeight_bipCap_source]
    by_cases hcross : ∃ g ∈ cutGoods A X, ∃ i ∈ B \ cutBuyers B X, E g i
    · obtain ⟨g₀, hg₀, i₀, hi₀, hE⟩ := hcross
      exact (sum_lt_cutWeight_bipCap_of_cross ha hb hs ht hg₀ hi₀ hE).le
    · push Not at hcross
      rw [cutWeight_bipCap_of_no_cross hs ht hcross]
      have hsubA : cutGoods A X ⊆ A := Finset.filter_subset _ _
      linarith [hinv (cutGoods A X) hsubA, Finset.sum_sdiff hsubA (f := a),
        Finset.sum_le_sum_of_subset_of_nonneg (show bipNbr B E (cutGoods A X) ⊆ cutBuyers B X from
          fun _ _ => by grind) fun i hi _ => hb i (mem_cutBuyers.1 hi).1]

end MinCutExchange

/-- Extract the bipartite money flow `g i ↦ F (.good g, .buyer i)` from a `RealFlow` `F`. -/
@[expose] def ofRealFlow (F : FlowVertex I G × FlowVertex I G → ℝ) (g : G) (i : I) : ℝ :=
  F (.good g, .buyer i)

/-- Lift a bipartite money flow `f : G → I → ℝ` to a flow on `FlowVertex I G`. -/
@[expose] def toRealFlow (f : G → I → ℝ) : FlowVertex I G × FlowVertex I G → ℝ
  | (.source, .good g) => ∑ i : I, f g i
  | (.good g, .buyer i) => f g i
  | (.buyer i, .sink) => ∑ g : G, f g i
  | _ => 0

/-- Lifting a feasible bipartite flow `f` via `toRealFlow` yields a feasible `RealFlow`. -/
theorem isFeasibleRealFlow_toRealFlow {A : Finset G} {B : Finset I}
    {a : G → ℝ} {b : I → ℝ} {E : G → I → Prop} {f : G → I → ℝ}
    (ha : ∀ g ∈ A, 0 ≤ a g) (hb : ∀ i ∈ B, 0 ≤ b i)
    (hf : IsBipFlow A B a b E f) :
    IsFeasibleRealFlow (bipCap A B a b E) .source .sink (toRealFlow f) := by
  classical
  refine ⟨fun u v => ?_, fun u v => ?_, fun v hvs hvt => ?_⟩
  · cases u <;> cases v <;> simp only [toRealFlow] <;> try exact le_rfl
    · exact Finset.sum_nonneg fun i _ => hf.1 _ i
    · exact hf.1 _ _
    · exact Finset.sum_nonneg fun g _ => hf.1 g _
  · cases u <;> cases v <;> simp only [toRealFlow, bipCap] <;> try exact le_rfl
    · split_ifs with hgA
      · exact (hf.sum_buyers_of_subset (Finset.subset_univ B) _).trans_le (hf.2.2.1 _ hgA)
      · exact (Finset.sum_eq_zero fun i _ => hf.eq_zero_of_notMem_goods hgA i).le
    · split_ifs with h
      · exact (hf.lt_bigM ha hb h.1 h.2.1).le
      · exact (hf.eq_zero_of_not_support h).le
    · split_ifs with hiB
      · exact (hf.sum_goods_of_subset (Finset.subset_univ A) _).trans_le (hf.2.2.2 _ hiB)
      · exact (Finset.sum_eq_zero fun g _ => hf.eq_zero_of_notMem_buyers g hiB).le
  · cases v with
    | source => exact absurd rfl hvs
    | sink => exact absurd rfl hvt
    | good _ | buyer _ =>
      rw [sum_flowVertex, sum_flowVertex]
      simp [toRealFlow]

/-- The net outflow of `toRealFlow f` at `.source` equals `∑ g, ∑ i, f g i`. -/
theorem realNetOut_toRealFlow (f : G → I → ℝ) :
    realNetOut (toRealFlow f) .source = ∑ g : G, ∑ i : I, f g i := by
  rw [realNetOut, sum_flowVertex, sum_flowVertex]
  simp [toRealFlow]

/-- Extracting `ofRealFlow F` from a feasible `RealFlow` `F` on `bipCap A B a b E` yields a
feasible `IsBipFlow` matching source/sink flows and total value. -/
theorem isBipFlow_ofRealFlow {A : Finset G} {B : Finset I}
    {a : G → ℝ} {b : I → ℝ} {E : G → I → Prop}
    {F : FlowVertex I G × FlowVertex I G → ℝ}
    (hF : IsFeasibleRealFlow (bipCap A B a b E) .source .sink F) :
    IsBipFlow A B a b E (ofRealFlow F) ∧
      (∀ g, F (.source, .good g) = ∑ i : I, ofRealFlow F g i) ∧
      (∀ i, F (.buyer i, .sink) = ∑ g : G, ofRealFlow F g i) ∧
      realNetOut F .source = ∑ g ∈ A, ∑ i ∈ B, ofRealFlow F g i := by
  classical
  have hzero {u v : FlowVertex I G} (hW : bipCap A B a b E u v = 0) : F (u, v) = 0 :=
    le_antisymm (hW ▸ hF.2.1 u v) (hF.1 u v)
  have h0 (u v : FlowVertex I G) (h : match u, v with
      | .source, .good _ | .good _, .buyer _ | .buyer _, .sink => False
      | _, _ => True) : F (u, v) = 0 := by
    cases u <;> cases v <;> first | exact False.elim h | exact hzero rfl
  have hsrc_eq (g : G) : F (.source, .good g) = ∑ i : I, ofRealFlow F g i := by
    have hcons := hF.2.2 (.good g) (by simp) (by simp)
    rw [sum_flowVertex, sum_flowVertex] at hcons
    simpa [ofRealFlow, h0] using hcons
  have hsink_eq (i : I) : F (.buyer i, .sink) = ∑ g : G, ofRealFlow F g i := by
    have hcons := hF.2.2 (.buyer i) (by simp) (by simp)
    rw [sum_flowVertex, sum_flowVertex] at hcons
    simpa [ofRealFlow, h0] using hcons.symm
  have hbip : IsBipFlow A B a b E (ofRealFlow F) :=
    ⟨fun _ _ => hF.1 _ _,
      fun g i hpos => by_contra fun h => hpos.ne' (hzero (by simp [bipCap, h])),
      fun g hgA => ((Finset.sum_le_univ_sum_of_nonneg fun _ => hF.1 _ _).trans_eq
        (hsrc_eq g).symm).trans (by simpa [bipCap, hgA] using hF.2.1 .source (.good g)),
      fun i hiB => ((Finset.sum_le_univ_sum_of_nonneg fun _ => hF.1 _ _).trans_eq
        (hsink_eq i).symm).trans (by simpa [bipCap, hiB] using hF.2.1 (.buyer i) .sink)⟩
  refine ⟨hbip, hsrc_eq, hsink_eq, ?_⟩
  rw [realNetOut, sum_flowVertex, sum_flowVertex, ← hbip.sum_univ]
  simp [hsrc_eq, h0]

omit [Fintype I] [Fintype G] in
/-- **Integral bipartite flows**: natural-number good/buyer capacities satisfying Hall's condition
admit a natural-number bipartite flow saturating every good of `A`. -/
theorem exists_nat_bipFlow [Finite I] [Finite G] {A : Finset G} {B : Finset I}
    {a : G → ℕ} {b : I → ℕ} {E : G → I → Prop}
    (hall : ∀ S ⊆ A, ∑ g ∈ S, (a g : ℝ) ≤ ∑ i ∈ bipNbr B E S, (b i : ℝ)) :
    ∃ F : G → I → ℕ, IsBipFlow A B (a ·) (b ·) E (fun g i => (F g i : ℝ)) ∧
      ∀ g ∈ A, ∑ i ∈ B, F g i = a g := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite G
  let W : FlowVertex I G → FlowVertex I G → ℕ
    | .source, .good g => if g ∈ A then a g else 0
    | .good g, .buyer i => if g ∈ A ∧ i ∈ B ∧ E g i then ∑ g ∈ A, a g + ∑ i ∈ B, b i + 1 else 0
    | .buyer i, .sink => if i ∈ B then b i else 0
    | _, _ => 0
  have hW (u v : FlowVertex I G) : (W u v : ℝ) = bipCap A B (a ·) (b ·) E u v := by
    cases u <;> cases v <;> simp only [W, bipCap, bigM, Nat.cast_zero] <;>
      split_ifs <;> simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_sum, Nat.cast_one]
  obtain ⟨f, X, -, hX, hval⟩ := (Network.mk W .source .sink).exists_maxFlow_eq_minCut (by simp)
  obtain ⟨hbip, -, -, hnet⟩ := isBipFlow_ofRealFlow (A := A) (B := B) (a := (a ·)) (b := (b ·))
    (E := E) (F := fun e => (f e.1 e.2 : ℝ))
    ⟨fun _ _ => Nat.cast_nonneg _, fun u v => hW u v ▸ Nat.cast_le.2 (f.le_cap u v),
      fun v hs ht => by
        dsimp only
        exact_mod_cast f.conserve v hs ht⟩
  refine ⟨fun g i => f (.good g) (.buyer i), hbip, fun g hg => ?_⟩
  have hcut : ∑ g ∈ A, (a g : ℝ) ≤ ∑ g ∈ A, ∑ i ∈ B, (f (.good g) (.buyer i) : ℝ) := by
    have hval' := congrArg (Int.cast : ℤ → ℝ) hval
    simp only [Network.Flow.value, Network.Flow.netOut, Network.cutCapacity, Int.cast_sub,
      Int.cast_sum, Int.cast_natCast, Nat.cast_sum, hW] at hval'
    rw [← WithTop.coe_le_coe, ← cutWeight_bipCap_source A B _ _ E,
      (source_minCut_bipCap_iff (by simp) (by simp)).2 hall]
    exact (minRealCutBetween_le_cutWeight _ hX.1.1 hX.1.2).trans_eq
      (congrArg _ (hval'.symm.trans hnet))
  have hsat := (Finset.sum_eq_sum_iff_of_le hbip.2.2.1).1
    (le_antisymm (Finset.sum_le_sum hbip.2.2.1) hcut) g hg
  dsimp only [ofRealFlow] at hsat
  exact_mod_cast hsat

end BipartiteNetwork

/-! ### Max-flow oracle signature and residual arcs on `bipCap` -/

section MaxFlowOracle

/-- Oracle query signature for single maximum-flow computations on bipartite networks over
`FlowVertex I G` ([Vazirani2007], Theorem 5.8 and Lemma 5.11). -/
inductive MaxFlowQuery (I G : Type u) : Type u → Type u where
  /-- Query a maximum `source`–`sink` flow on capacity matrix `W`. -/
  | maxFlow (W : FlowVertex I G → FlowVertex I G → ℝ) :
      MaxFlowQuery I G (FlowVertex I G × FlowVertex I G → ℝ)

/-- Validity predicate for a `MaxFlowQuery` oracle on nonnegative capacity matrices. -/
@[expose] def IsValidMaxFlowOracle {I G : Type u} [Fintype I] [Fintype G]
    (oracle : {ι : Type u} → MaxFlowQuery I G ι → ι) : Prop :=
  ∀ W : FlowVertex I G → FlowVertex I G → ℝ, (∀ u v, 0 ≤ W u v) →
    IsFeasibleRealFlow W .source .sink (oracle (.maxFlow W)) ∧
      IsMaxRealFlow W .source .sink (realNetOut (oracle (.maxFlow W)) .source)

/-- Canonical valid `MaxFlowQuery` oracle backed by `exists_isMaxRealFlow`. -/
noncomputable def canonicalMaxFlowOracle {I G : Type u} [Fintype I] [Fintype G] :
    {ι : Type u} → MaxFlowQuery I G ι → ι
  | _, .maxFlow W =>
    open scoped Classical in
    if h : ∀ u v, 0 ≤ W u v then (exists_isMaxRealFlow h .source .sink).choose else 0

/-- `canonicalMaxFlowOracle` satisfies `IsValidMaxFlowOracle`. -/
theorem isValidMaxFlowOracle_canonical {I G : Type u} [Fintype I] [Fintype G] :
    IsValidMaxFlowOracle (canonicalMaxFlowOracle (I := I) (G := G)) := by
  classical
  intro W hW
  simpa only [canonicalMaxFlowOracle, dite_eq_left hW] using
    (exists_isMaxRealFlow hW .source .sink).choose_spec

section ResidualCuts

variable {I G : Type*} [Fintype I] [Fintype G]
  {A : Finset G} {B : Finset I} {a : G → ℝ} {b : I → ℝ} {E : G → I → Prop}

private theorem not_residual_of_cap_zero {W : FlowVertex I G → FlowVertex I G → ℝ}
    {F : FlowVertex I G × FlowVertex I G → ℝ} (hF : IsFeasibleRealFlow W .source .sink F)
    {u v : FlowVertex I G} (h1 : W u v = 0) (h2 : W v u = 0) : ¬ Residual W F u v :=
  fun h => h.elim (fun hlt => (h1 ▸ hF.1 u v).not_gt hlt) (fun hlt => (h2 ▸ hF.2.1 v u).not_gt hlt)

/-- Outgoing residual arcs of a feasible flow `F` on `bipCap A B a b E` from `.good g` to any
vertex other than `.source` are precisely the active bipartite edges `(.good g, .buyer i)`. -/
theorem residual_bipCap_good_iff (ha : ∀ g ∈ A, 0 ≤ a g) (hb : ∀ i ∈ B, 0 ≤ b i)
    {F : FlowVertex I G × FlowVertex I G → ℝ}
    (hF : IsFeasibleRealFlow (bipCap A B a b E) .source .sink F)
    {g : G} {w : FlowVertex I G} (hw : w ≠ .source) :
    Residual (bipCap A B a b E) F (.good g) w ↔
      ∃ i, w = .buyer i ∧ g ∈ A ∧ i ∈ B ∧ E g i := by
  classical
  refine ⟨fun hres => ?_, fun ⟨i, hw, hg, hi, hE⟩ => Or.inl <| by
    subst hw
    simp only [bipCap, hg, hi, hE, and_self, ↓reduceIte]
    exact (isBipFlow_ofRealFlow hF).1.lt_bigM ha hb hg hi⟩
  cases w with
  | source => exact absurd rfl hw
  | sink | good _ => exact (not_residual_of_cap_zero hF rfl rfl hres).elim
  | buyer i => exact ⟨i, rfl, by_contra fun h => not_residual_of_cap_zero hF (by simp [bipCap, h])
      rfl hres⟩

/-- Outgoing residual arcs of a feasible flow `F` on `bipCap A B a b E` from `.buyer i` are
forward unsaturated edges to `.sink` and backward positive-flow edges to `.good g`. -/
theorem residual_bipCap_buyer_iff {F : FlowVertex I G × FlowVertex I G → ℝ}
    (hF : IsFeasibleRealFlow (bipCap A B a b E) .source .sink F)
    {i : I} {w : FlowVertex I G} :
    Residual (bipCap A B a b E) F (.buyer i) w ↔
      (w = .sink ∧ i ∈ B ∧ F (.buyer i, .sink) < b i) ∨
        ∃ g, w = .good g ∧ 0 < ofRealFlow F g i := by
  refine ⟨fun hres => ?_, fun h => h.elim (fun ⟨hw, hiB, hlt⟩ => Or.inl <| by
      subst hw
      simpa [bipCap, hiB] using hlt)
    fun ⟨_, hw, hpos⟩ => hw ▸ Or.inr hpos⟩
  cases w with
  | source | buyer _ => exact (not_residual_of_cap_zero hF rfl rfl hres).elim
  | sink =>
    by_cases hiB : i ∈ B
    · exact Or.inl ⟨rfl, hiB, hres.elim (by simp [bipCap, hiB]) fun h =>
        absurd h ((hF.2.1 .sink (.buyer i)).trans_eq rfl).not_gt⟩
    · exact (not_residual_of_cap_zero hF (by simp [bipCap, hiB]) rfl hres).elim
  | good g =>
    exact Or.inr ⟨g, rfl, hres.elim (fun h => absurd h (hF.1 (.buyer i) (.good g)).not_gt) id⟩

end ResidualCuts

end MaxFlowOracle

end Cslib.GameTheory.Market.LinearFisherMarket
