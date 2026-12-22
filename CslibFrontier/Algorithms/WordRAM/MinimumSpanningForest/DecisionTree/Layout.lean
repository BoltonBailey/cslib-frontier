/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.MinimumSpanningForest.DecisionTree.Canonical
public import CslibFrontier.Foundations.Data.Nat.IterLog
import CslibFrontier.Foundations.Data.Nat.Bitwise.Packing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decision-Tree Memory Layout, Threshold Bounds, and Canonical Bridges

Defines the lookup-table memory layout (`HoldsCompleteTree`, `HoldsDTTable`, `DTTableInBounds`),
pure decision-tree evaluation (`walkCompleteTree`) and skeleton decoding (`skelToTree`), the
vertex threshold `dtThreshold` (`O(log log log n₀)`) with its `dtPrecompCost` target budget, and
canonical bitmask reindexing (`dtGraphMask`) over `Cslib.Query.MinimumSpanningForest` primitives.

## Main definitions

* `dtPrecompCost`, `dtThreshold`: double-exponential table precomputation target budget and
  triple-log vertex threshold using `Nat.iterLog 3`.
* `HoldsCompleteTree`, `HoldsDTTable`, `DTTableInBounds`: Word-RAM memory predicates for
  optimal MSF decision trees indexed by canonical simple-graph bitmasks.
* `walkCompleteTree`, `skelToTree`, `walkSkelNode`: pure complete-tree walk and base-`choose e 2`
  skeleton decoder.
* `edgePairIdx`, `dtGraphMask`: canonical bitmask encoding of unordered edge-pair lists.

## Main results

* `dtPrecompCost_dtThreshold_le`, `dtPrecompCost_iterLog_le_of_ge_24`,
  `dtThreshold_eq_iterLog_of_large`: budget containment and asymptotic equality
  `dtThreshold n₀ = Nat.iterLog 3 n₀`.
* `walkCompleteTree_eval`, `holdsDTTable_for_le`: evaluation and bitmask table specialization.
* `holdsCompleteTree_skelToTree`, `exists_skelCode_of_complete_correct`: complete-tree skeleton
  decoding and separating-skeleton existence.
* `endsOfMask_reindex_dtGraphMask`: isomorphism between `dtGraphMask es` and explicit edge lists.
* `testBit_eq_decide_shift_and`: bitwise test equivalence for `((m >>> j) &&& 1 = 1)`.

## References

* [Pettie and Ramachandran, *An Optimal Minimum Spanning Tree Algorithm*,
  Journal of the ACM 49(1), 2002][PettieRamachandran2002]
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.Query.MinimumSpanningForest

/-! ## Section 1: Decision-Tree Threshold and Precomputation Cost Bounds -/

/-- Target double-exponential budget for decision-tree table precomputation on `r0` vertices. -/
@[expose] def dtPrecompCost (r0 : ℕ) : ℕ :=
  if r0 ≤ 1 then 64 else 2 ^ (2 ^ (4 * r0 ^ 4 + 16))

/-- Every precomputation cost bound is at least `64`. -/
theorem dtPrecompCost_ge_64 (r0 : ℕ) : 64 ≤ dtPrecompCost r0 := by
  dsimp only [dtPrecompCost]
  split_ifs
  · exact le_rfl
  · exact (by decide : 64 ≤ 2 ^ 6).trans <| Nat.pow_le_pow_right (by decide) <|
      (by decide : 6 ≤ 2 ^ 16).trans <| Nat.pow_le_pow_right (by decide) (by omega)

scoped grind_pattern dtPrecompCost_ge_64 => dtPrecompCost r0

/-- Precomputation cost equals `64` whenever `r0 ≤ 1`. -/
@[simp, scoped grind =]
theorem dtPrecompCost_of_le_one {r0 : ℕ} (h : r0 ≤ 1) : dtPrecompCost r0 = 64 := by
  simp [dtPrecompCost, h]

/-- Decision-tree vertex threshold `r0 ∈ [1, max 1 (Nat.iterLog 3 n₀)]` maximizing `r0`
subject to `dtPrecompCost r0 ≤ n₀`, falling back to `1` for small `n₀`. -/
@[expose] def dtThreshold (n₀ : ℕ) : ℕ :=
  ((List.range (max 1 (Nat.iterLog 3 n₀) + 1)).filter fun r =>
    decide (1 ≤ r ∧ dtPrecompCost r ≤ n₀)).foldl max 1

private theorem foldl_max_spec (xs : List ℕ) (init : ℕ) :
    init ≤ xs.foldl max init ∧
    (∀ x ∈ xs, x ≤ xs.foldl max init) ∧
    (∀ (P : ℕ → Prop), P init → (∀ x ∈ xs, P x) → P (xs.foldl max init)) := by
  induction xs generalizing init with
  | nil => exact ⟨le_rfl, by simp, fun _ hi _ => hi⟩
  | cons y rest ih =>
    obtain ⟨hinit, hmem, hprop⟩ := ih (max init y)
    refine ⟨(le_max_left init y).trans hinit, fun x hx => ?_, fun P hi hxs =>
      hprop P (by
        rcases max_choice init y with h | h
        · exact h.symm ▸ hi
        · exact h.symm ▸ hxs y List.mem_cons_self)
        fun z hz => hxs z (List.mem_cons_of_mem y hz)⟩
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact (le_max_right init x).trans hinit
    · exact hmem x hrest

/-- `dtThreshold n₀` is always at least `1`. -/
theorem dtThreshold_ge_one (n₀ : ℕ) : 1 ≤ dtThreshold n₀ :=
  (foldl_max_spec _ 1).1

/-- `dtThreshold n₀` never exceeds `max 1 (Nat.iterLog 3 n₀)`. -/
theorem dtThreshold_le_max_one_iterLog (n₀ : ℕ) :
    dtThreshold n₀ ≤ max 1 (Nat.iterLog 3 n₀) :=
  (foldl_max_spec _ 1).2.2 (· ≤ max 1 (Nat.iterLog 3 n₀)) (le_max_left _ _) fun r hr => by
    simp only [List.mem_filter, List.mem_range] at hr
    omega

/-- For `n₀ ≥ 64`, `dtPrecompCost (dtThreshold n₀) ≤ n₀`. -/
theorem dtPrecompCost_dtThreshold_le {n₀ : ℕ} (h : 64 ≤ n₀) :
    dtPrecompCost (dtThreshold n₀) ≤ n₀ :=
  (foldl_max_spec _ 1).2.2 (fun r => dtPrecompCost r ≤ n₀) (by grind) fun r hr => by
    simp only [List.mem_filter, decide_eq_true_eq] at hr
    exact hr.2.2

/-- Unconditional precomputation cost bound `dtPrecompCost (dtThreshold n₀) ≤ n₀ + 64`. -/
theorem dtPrecompCost_dtThreshold_le_add (n₀ : ℕ) :
    dtPrecompCost (dtThreshold n₀) ≤ n₀ + 64 := by
  by_cases h : 64 ≤ n₀
  · exact (dtPrecompCost_dtThreshold_le h).trans (Nat.le_add_right n₀ 64)
  · have hempty : ((List.range (max 1 (Nat.iterLog 3 n₀) + 1)).filter fun r =>
        decide (1 ≤ r ∧ dtPrecompCost r ≤ n₀)) = [] :=
      List.filter_eq_nil_iff.mpr fun r _ => by grind
    rw [dtThreshold, hempty, List.foldl_nil]
    simp

private theorem poly_le_two_pow_of_ge_24 {r : ℕ} (hr : 24 ≤ r) :
    4 * r ^ 4 + 16 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : 24 * k ^ 3 ≤ k ^ 4 := (Nat.mul_le_mul_right _ hk).trans_eq (by ring)
    have h2 : 24 * k ^ 2 ≤ k ^ 3 := (Nat.mul_le_mul_right _ hk).trans_eq (by ring)
    have h3 : 24 * k ≤ k ^ 2 := (Nat.mul_le_mul_right _ hk).trans_eq (by ring)
    have hexp : (k + 1) ^ 4 = k ^ 4 + 4 * k ^ 3 + 6 * k ^ 2 + 4 * k + 1 := by ring
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- When `24 ≤ Nat.iterLog 3 n₀`, the double-exponential decision-tree precomputation target
`dtPrecompCost (Nat.iterLog 3 n₀)` fits inside `n₀`. -/
theorem dtPrecompCost_iterLog_le_of_ge_24 {n₀ : ℕ} (hr : 24 ≤ Nat.iterLog 3 n₀) :
    dtPrecompCost (Nat.iterLog 3 n₀) ≤ n₀ := by
  set r := Nat.iterLog 3 n₀
  have hL2 : Nat.log 2 (Nat.log 2 n₀) ≠ 0 := fun h => by
    simp [r, Nat.iterLog_succ, h] at hr
  have hL1 : Nat.log 2 n₀ ≠ 0 := fun h => hL2 (by simp [h])
  have hn₀ : n₀ ≠ 0 := fun h => hL1 (by simp [h])
  have hp1 : 2 ^ r ≤ Nat.log 2 (Nat.log 2 n₀) := Nat.pow_log_le_self 2 hL2
  have hp2 : 2 ^ (2 ^ r) ≤ Nat.log 2 n₀ :=
    (Nat.pow_le_pow_right (by decide) hp1).trans (Nat.pow_log_le_self 2 hL1)
  have hp3 : 2 ^ (2 ^ (2 ^ r)) ≤ n₀ :=
    (Nat.pow_le_pow_right (by decide) hp2).trans (Nat.pow_log_le_self 2 hn₀)
  simp only [dtPrecompCost, show ¬r ≤ 1 by omega, ↓reduceIte]
  exact (Nat.pow_le_pow_right (by decide)
    (Nat.pow_le_pow_right (by decide) (poly_le_two_pow_of_ge_24 hr))).trans hp3

/-- For all sufficiently large `n₀`, `dtThreshold n₀` equals `Nat.iterLog 3 n₀`. -/
theorem dtThreshold_eq_iterLog_of_large :
    ∃ R₀ : ℕ, ∀ n₀ : ℕ, R₀ ≤ Nat.iterLog 3 n₀ → dtThreshold n₀ = Nat.iterLog 3 n₀ := by
  refine ⟨24, fun n₀ hr => ?_⟩
  set r := Nat.iterLog 3 n₀
  have hcost : dtPrecompCost r ≤ n₀ := dtPrecompCost_iterLog_le_of_ge_24 hr
  have hmax : max 1 r = r := max_eq_right (by omega)
  have hmem : r ∈ (List.range (max 1 r + 1)).filter fun k =>
      decide (1 ≤ k ∧ dtPrecompCost k ≤ n₀) := by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨by omega, by omega, hcost⟩
  exact le_antisymm (hmax ▸ dtThreshold_le_max_one_iterLog n₀) ((foldl_max_spec _ 1).2.1 r hmem)

/-! ## Section 2: Table Layouts and Canonical Decision-Tree Bridges -/

/-- Memory `mem` holds complete binary tree `T` of uniform depth `dInit` at subtree `(d, node)`
(`1`-indexed internal nodes at `intBase + 2 * (node - 1)`, leaves at
`leafBase + (node - 2 ^ dInit)`). -/
def HoldsCompleteTree {e : ℕ} (dInit intBase leafBase : ℕ) :
    ℕ → ℕ → (ℕ → ℕ) → MSFDT e → Prop
  | 0, node, mem, .leaf ans =>
    2 ^ dInit ≤ node ∧ node < 2 ^ (dInit + 1) ∧
    mem (leafBase + (node - 2 ^ dInit)) = maskOfFinset ans
  | d + 1, node, mem, .node i j l r =>
    1 ≤ node ∧ i.val < j.val ∧
    mem (intBase + 2 * (node - 1)) = i.val ∧
    mem (intBase + 2 * (node - 1) + 1) = j.val ∧
    HoldsCompleteTree dInit intBase leafBase d (2 * node) mem l ∧
    HoldsCompleteTree dInit intBase leafBase d (2 * node + 1) mem r
  | _, _, _, _ => False

/-- Unfolding equation for `HoldsCompleteTree` at depth `0` on a leaf. -/
@[simp, local grind =]
theorem holdsCompleteTree_leaf {e dInit intBase leafBase node : ℕ}
    {mem : ℕ → ℕ} {ans : Finset (Fin e)} :
    HoldsCompleteTree dInit intBase leafBase 0 node mem (.leaf ans) ↔
      2 ^ dInit ≤ node ∧ node < 2 ^ (dInit + 1) ∧
      mem (leafBase + (node - 2 ^ dInit)) = maskOfFinset ans := Iff.rfl

/-- Unfolding equation for `HoldsCompleteTree` at depth `d + 1` on an internal node. -/
@[simp, local grind =]
theorem holdsCompleteTree_node {e dInit intBase leafBase d node : ℕ}
    {mem : ℕ → ℕ} {i j : Fin e} {l r : MSFDT e} :
    HoldsCompleteTree dInit intBase leafBase (d + 1) node mem (.node i j l r) ↔
      1 ≤ node ∧ i.val < j.val ∧
      mem (intBase + 2 * (node - 1)) = i.val ∧
      mem (intBase + 2 * (node - 1) + 1) = j.val ∧
      HoldsCompleteTree dInit intBase leafBase d (2 * node) mem l ∧
      HoldsCompleteTree dInit intBase leafBase d (2 * node + 1) mem r := Iff.rfl

/-- `HoldsCompleteTree` is false at depth `0` on an internal node. -/
@[simp]
theorem holdsCompleteTree_zero_node {e dInit intBase leafBase node : ℕ}
    {mem : ℕ → ℕ} {i j : Fin e} {l r : MSFDT e} :
    ¬ HoldsCompleteTree dInit intBase leafBase 0 node mem (.node i j l r) := by
  simp [HoldsCompleteTree]

local grind_pattern holdsCompleteTree_zero_node =>
  HoldsCompleteTree dInit intBase leafBase 0 node mem (.node i j l r)

/-- `HoldsCompleteTree` is false at positive depth on a leaf. -/
@[simp]
theorem holdsCompleteTree_succ_leaf {e dInit intBase leafBase d node : ℕ}
    {mem : ℕ → ℕ} {ans : Finset (Fin e)} :
    ¬ HoldsCompleteTree dInit intBase leafBase (d + 1) node mem (.leaf ans) := by
  simp [HoldsCompleteTree]

scoped grind_pattern holdsCompleteTree_succ_leaf =>
  HoldsCompleteTree dInit intBase leafBase (d + 1) node mem (.leaf ans)

/-- Framing lemma for `HoldsCompleteTree`. -/
theorem HoldsCompleteTree.congr {e dInit intBase leafBase : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hint : ∀ a, intBase ≤ a → a < intBase + 2 * (2 ^ dInit - 1) → m₂ a = m₁ a)
    (hleaf : ∀ a, leafBase ≤ a → a < leafBase + 2 ^ dInit → m₂ a = m₁ a) :
    ∀ {d node : ℕ} {T : MSFDT e},
      d ≤ dInit → 1 ≤ node → node < 2 ^ (dInit - d + 1) →
      HoldsCompleteTree dInit intBase leafBase d node m₁ T →
      HoldsCompleteTree dInit intBase leafBase d node m₂ T := by
  intro d
  induction d with
  | zero =>
    intro node T _ _ _ h
    cases T with
    | node _ _ _ _ => grind
    | leaf ans =>
      have : 2 ^ (dInit + 1) = 2 ^ dInit + 2 ^ dInit := by ring
      grind
  | succ d ih =>
    intro node T hd _ hnode h
    cases T with
    | leaf _ => grind
    | node i j l r =>
      have hpow_le : 2 ^ (dInit - (d + 1) + 1) ≤ 2 ^ dInit :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have h2pow : 2 * 2 ^ (dInit - (d + 1) + 1) = 2 ^ (dInit - d + 1) := by
        rw [show dInit - d + 1 = (dInit - (d + 1) + 1) + 1 by omega, Nat.pow_succ']
        ring
      grind [ih (node := 2 * node) (T := l), ih (node := 2 * node + 1) (T := r)]

/-- Memory `mem` holds a valid optimal-`MSFDT` lookup table at `tableBase` for all simple graphs
on at most `r0` vertices (`mask < 2 ^ r0.choose 2`). -/
def HoldsDTTable (r0 tableBase : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ mask < 2 ^ r0.choose 2,
    let entryPtr := mem (tableBase + mask)
    let pairs := maskEdgePairs r0 mask
    let e := pairs.length
    let d := mem (entryPtr + 1)
    let intBase := entryPtr + 2 + e
    let leafBase := intBase + 2 * (2 ^ d - 1)
    mem entryPtr = e ∧
    d = optDepth (endsOfMask r0 mask) ∧
    (∀ j (hj : j < e),
      mem (entryPtr + 2 + j) = Nat.pairIdx (pairs[j]).1.val (pairs[j]).2.val) ∧
    ∃ T : MSFDT e,
      T.IsComplete d ∧
      T.Correct (endsOfMask r0 mask) ∧
      HoldsCompleteTree d intBase leafBase d 1 mem T

/-- Equivalence exposing the definition of `HoldsDTTable`. -/
theorem holdsDTTable_iff (r0 tableBase : ℕ) (mem : ℕ → ℕ) :
    HoldsDTTable r0 tableBase mem ↔
      ∀ mask < 2 ^ r0.choose 2,
        let entryPtr := mem (tableBase + mask)
        let pairs := maskEdgePairs r0 mask
        let e := pairs.length
        let d := mem (entryPtr + 1)
        let intBase := entryPtr + 2 + e
        let leafBase := intBase + 2 * (2 ^ d - 1)
        mem entryPtr = e ∧
        d = optDepth (endsOfMask r0 mask) ∧
        (∀ j (hj : j < e),
          mem (entryPtr + 2 + j) = Nat.pairIdx (pairs[j]).1.val (pairs[j]).2.val) ∧
        ∃ T : MSFDT e,
          T.IsComplete d ∧
          T.Correct (endsOfMask r0 mask) ∧
          HoldsCompleteTree d intBase leafBase d 1 mem T :=
  Iff.rfl

/-- Frontier-bounds predicate for a `HoldsDTTable` at `tableBase`. -/
def DTTableInBounds (r0 tableBase frontier : ℕ) (mem : ℕ → ℕ) : Prop :=
  tableBase + 2 ^ r0.choose 2 ≤ frontier ∧
  ∀ mask < 2 ^ r0.choose 2,
    let entryPtr := mem (tableBase + mask)
    let e := (maskEdgePairs r0 mask).length
    let d := mem (entryPtr + 1)
    entryPtr + 2 + e + 2 * (2 ^ d - 1) + 2 ^ d ≤ frontier

/-- Equivalence exposing the definition of `DTTableInBounds`. -/
theorem dtTableInBounds_iff (r0 tableBase frontier : ℕ) (mem : ℕ → ℕ) :
    DTTableInBounds r0 tableBase frontier mem ↔
      tableBase + 2 ^ r0.choose 2 ≤ frontier ∧
      ∀ mask < 2 ^ r0.choose 2,
        let entryPtr := mem (tableBase + mask)
        let e := (maskEdgePairs r0 mask).length
        let d := mem (entryPtr + 1)
        entryPtr + 2 + e + 2 * (2 ^ d - 1) + 2 ^ d ≤ frontier :=
  Iff.rfl

private theorem dtTable_entry_eq {r0 tableBase frontier mask : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hbnd : DTTableInBounds r0 tableBase frontier m₁)
    (heq : ∀ a < frontier, m₂ a = m₁ a) (hmask : mask < 2 ^ r0.choose 2) :
    m₂ (tableBase + mask) = m₁ (tableBase + mask) ∧
    m₂ (m₁ (tableBase + mask) + 1) = m₁ (m₁ (tableBase + mask) + 1) ∧
    1 ≤ 2 ^ m₁ (m₁ (tableBase + mask) + 1) ∧
    m₁ (tableBase + mask) + 2 + (maskEdgePairs r0 mask).length +
      2 * (2 ^ m₁ (m₁ (tableBase + mask) + 1) - 1) + 2 ^ m₁ (m₁ (tableBase + mask) + 1) ≤
        frontier := by
  have htb := hbnd.1
  have hent := hbnd.2 mask hmask
  dsimp only at hent
  have h2d : 1 ≤ 2 ^ m₁ (m₁ (tableBase + mask) + 1) := Nat.one_le_two_pow
  exact ⟨heq _ (by omega), heq _ (by omega), h2d, hent⟩

/-- Framing lemma for `HoldsDTTable`. -/
theorem HoldsDTTable.congr {r0 tableBase frontier : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hbnd : DTTableInBounds r0 tableBase frontier m₁)
    (heq : ∀ a < frontier, m₂ a = m₁ a)
    (htab : HoldsDTTable r0 tableBase m₁) : HoldsDTTable r0 tableBase m₂ := by
  intro mask hmask
  obtain ⟨hptr, hd_eq, h2d, hent⟩ := dtTable_entry_eq hbnd heq hmask
  have h1 := htab mask hmask
  dsimp only at hent h1 ⊢
  rw [hptr, hd_eq]
  refine ⟨(heq _ (by omega)).trans h1.1, h1.2.1, fun j hj => ?_, ?_⟩
  · exact (heq _ (by omega)).trans (h1.2.2.1 j hj)
  · obtain ⟨T, hcomp, hcorr, hhold⟩ := h1.2.2.2
    refine ⟨T, hcomp, hcorr, HoldsCompleteTree.congr (fun a ha1 ha2 => heq a (by omega))
      (fun a ha1 ha2 => heq a (by omega)) (le_refl _) (le_refl 1) (by simp) hhold⟩

/-- Monotonicity of `DTTableInBounds` under frontier growth and preservation below `frontier`. -/
theorem DTTableInBounds.mono {r0 tableBase f₁ f₂ : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hbnd : DTTableInBounds r0 tableBase f₁ m₁) (hf : f₁ ≤ f₂)
    (heq : ∀ a < f₁, m₂ a = m₁ a) : DTTableInBounds r0 tableBase f₂ m₂ := by
  refine ⟨hbnd.1.trans hf, fun mask hmask => ?_⟩
  obtain ⟨hptr, hd_eq, _, hent⟩ := dtTable_entry_eq hbnd heq hmask
  dsimp only at hent ⊢
  rw [hptr, hd_eq]
  exact hent.trans hf

/-- Transport completeness and `HoldsCompleteTree` along an edge-count equality `e₁ = e₂`. -/
theorem holdsCompleteTree_cast {e₁ e₂ : ℕ} (he : e₁ = e₂)
    {dInit intBase leafBase d node : ℕ} {mem : ℕ → ℕ} (T : MSFDT e₁)
    (hcomp : T.IsComplete d) (hhold : HoldsCompleteTree dInit intBase leafBase d node mem T) :
    let σ : Fin e₁ ≃ Fin e₂ := (Fin.castOrderIso he).toEquiv
    let T₂ : MSFDT e₂ := (T.mapLeaves (Finset.map σ.toEmbedding)).liftEmb σ
    T₂.IsComplete d ∧ HoldsCompleteTree dInit intBase leafBase d node mem T₂ := by
  subst he
  have hσ : (Fin.castOrderIso (rfl : e₁ = e₁)).toEquiv = Equiv.refl (Fin e₁) := by
    ext x
    rfl
  have hmap : Finset.map (Equiv.refl (Fin e₁)).toEmbedding = id := by
    ext s x
    simp
  dsimp only
  rw [hσ, hmap, MSFTree.mapLeaves_id, Equiv.coe_refl, MSFTree.liftEmb_id]
  exact ⟨hcomp, hhold⟩

/-- The number of edges in `maskEdgePairs r mask` never exceeds `r.choose 2`. -/
theorem length_maskEdgePairs_le (r mask : ℕ) : (maskEdgePairs r mask).length ≤ r.choose 2 := by
  rw [length_maskEdgePairs]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

scoped grind_pattern length_maskEdgePairs_le => (maskEdgePairs r mask).length

/-- Specialize a `HoldsDTTable r0` entry at `mask < 2 ^ v.choose 2` to `v ≤ r0`. -/
theorem holdsDTTable_for_le {r0 v tableBase mask : ℕ} {mem : ℕ → ℕ}
    (htab : HoldsDTTable r0 tableBase mem) (hvr : v ≤ r0)
    (hmask : mask < 2 ^ v.choose 2) :
    let entryPtr := mem (tableBase + mask)
    let pairs := maskEdgePairs v mask
    let e := pairs.length
    let d := mem (entryPtr + 1)
    let intBase := entryPtr + 2 + e
    let leafBase := intBase + 2 * (2 ^ d - 1)
    mask < 2 ^ r0.choose 2 ∧
    mem entryPtr = e ∧
    d = optDepth (endsOfMask v mask) ∧
    d ≤ optDepthMN e v ∧
    (∀ j (hj : j < e),
      mem (entryPtr + 2 + j) = Nat.pairIdx (pairs[j]).1.val (pairs[j]).2.val) ∧
    ∃ T : MSFDT e,
      T.IsComplete d ∧
      T.Correct (endsOfMask v mask) ∧
      HoldsCompleteTree d intBase leafBase d 1 mem T := by
  have hmask_r0 : mask < 2 ^ r0.choose 2 :=
    hmask.trans_le (Nat.pow_le_pow_right (by decide) (Nat.choose_le_choose 2 hvr))
  obtain ⟨he_r0, hd_r0, hpairs_r0, T_r0, hcomp_r0, hcorr_r0, hhold_r0⟩ := htab mask hmask_r0
  rw [MSFDT.correct_iff] at hcorr_r0
  have hcast := maskEdgePairs_cast hvr hmask
  have hlen : (maskEdgePairs r0 mask).length = (maskEdgePairs v mask).length := by
    rw [hcast, List.length_map]
  have hget : ∀ j (hj : j < (maskEdgePairs v mask).length),
      (maskEdgePairs r0 mask)[j]'(hlen.symm ▸ hj) =
        Prod.map (Fin.castLE hvr) (Fin.castLE hvr) (maskEdgePairs v mask)[j] := fun j hj => by
    simp [hcast]
  let σ : Fin (maskEdgePairs v mask).length ≃ Fin (maskEdgePairs r0 mask).length :=
    (Fin.castOrderIso hlen.symm).toEquiv
  let σinv : Fin (maskEdgePairs r0 mask).length ≃ Fin (maskEdgePairs v mask).length :=
    (Fin.castOrderIso hlen).toEquiv
  let T : MSFDT (maskEdgePairs v mask).length :=
    (T_r0.mapLeaves (Finset.map σinv.toEmbedding)).liftEmb σinv
  have haux := holdsCompleteTree_cast hlen T_r0 hcomp_r0 hhold_r0
  have hd_v : mem (mem (tableBase + mask) + 1) = optDepth (endsOfMask v mask) := by
    rw [hd_r0, optDepth_endsOfMask_le hvr hmask]
  refine ⟨hmask_r0, he_r0.trans hlen, hd_v, hd_v ▸ optDepth_endsOfMask_le_optDepthMN hmask le_rfl,
    fun j hj => by
      rw [hpairs_r0 j (hlen.symm ▸ hj), hget j hj]
      rfl,
    T, haux.1, (MSFDT.correct_iff _ _).mpr fun p => ?_, by simpa only [← hlen] using haux.2⟩
  let p' : Equiv.Perm (Fin (maskEdgePairs r0 mask).length) := σinv.trans (p.trans σ)
  have heval : T.eval p = (T_r0.eval p').map σinv.toEmbedding := by
    rw [← MSFTree.mapLeaves_eval (Finset.map σinv.toEmbedding) T_r0 p']
    exact MSFTree.liftEmb_eval σinv (T_r0.mapLeaves _) p' p fun _ _ => Iff.rfl
  have hmsf : Cslib.Multigraph.msf (endsOfMask r0 mask) p' Finset.univ =
      (Cslib.Multigraph.msf (endsOfMask v mask) p Finset.univ).map σ.toEmbedding :=
    msf_reindex_perm (endsOfMask v mask) (endsOfMask r0 mask) σ (Fin.castLEEmb hvr)
      (fun i => by
        dsimp only [endsOfMask]
        simp only [Fin.getElem_fin, show (σ i).val = i.val from rfl, hget i.val i.isLt]
        rfl)
      p p' fun _ _ => Iff.rfl
  rw [heval, hcorr_r0 p', hmsf, Finset.map_map,
    show σ.toEmbedding.trans σinv.toEmbedding = .refl _ from
      Function.Embedding.ext fun _ => by simp [σ, σinv], Finset.map_refl]

/-- Canonical pair index `Nat.pairIdx (min u v) (max u v)` of an undirected pair `(u, v)`. -/
@[expose] def edgePairIdx (u v : ℕ) : ℕ :=
  if u < v then Nat.pairIdx u v else Nat.pairIdx v u

/-- Every distinct pair `u ≠ v` below `n` has `edgePairIdx u v < n.choose 2`. -/
theorem edgePairIdx_lt_choose_two {n u v : ℕ} (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    edgePairIdx u v < n.choose 2 := by
  dsimp only [edgePairIdx]
  split_ifs with huv
  · exact Nat.pairIdx_lt_choose_two huv hv
  · exact Nat.pairIdx_lt_choose_two (by omega) hu

scoped grind_pattern edgePairIdx_lt_choose_two => edgePairIdx u v, n.choose 2

/-- Bitmask encoding the unordered edge set of `es : List (Fin v × Fin v)` over `allPairs v`. -/
@[expose] def dtGraphMask {v : ℕ} (es : List (Fin v × Fin v)) : ℕ :=
  es.foldl (fun acc e => acc ||| (1 <<< edgePairIdx e.1.val e.2.val)) 0

/-- Appending one edge to `dtGraphMask` ORs in its single pair-index bit. -/
@[simp]
theorem dtGraphMask_concat {v : ℕ} (es : List (Fin v × Fin v)) (e : Fin v × Fin v) :
    dtGraphMask (es ++ [e]) = dtGraphMask es ||| (1 <<< edgePairIdx e.1.val e.2.val) := by
  simp [dtGraphMask]

private theorem foldl_or_testBit {α : Type*} (f : α → ℕ) (xs : List α) (init k : ℕ) :
    (xs.foldl (fun acc x => acc ||| (1 <<< f x)) init).testBit k =
      (init.testBit k || decide (∃ x ∈ xs, f x = k)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, ih]
    simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
    by_cases hfx : f x = k
    · subst hfx
      simp
    · simp [hfx]

/-- Characterizes bit `k` of `dtGraphMask es` as existence of an edge with `edgePairIdx = k`. -/
theorem dtGraphMask_testBit {v : ℕ} (es : List (Fin v × Fin v)) (k : ℕ) :
    (dtGraphMask es).testBit k = decide (∃ e ∈ es, edgePairIdx e.1.val e.2.val = k) := by
  simp [dtGraphMask, foldl_or_testBit]

private theorem foldl_or_lt_two_pow {α : Type*} (f : α → ℕ) (xs : List α) (M init : ℕ)
    (hi : init < 2 ^ M) (hxs : ∀ x ∈ xs, f x < M) :
    xs.foldl (fun acc x => acc ||| (1 <<< f x)) init < 2 ^ M := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x rest ih =>
    refine ih _ (Nat.or_lt_two_pow hi ?_) fun y hy => hxs y (List.mem_cons_of_mem x hy)
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by decide) (hxs x List.mem_cons_self)

/-- `dtGraphMask es` is strictly below `2 ^ v.choose 2` for any loopless edge list `es`. -/
theorem dtGraphMask_lt {v : ℕ} (es : List (Fin v × Fin v))
    (hno : ∀ e ∈ es, e.1 ≠ e.2) : dtGraphMask es < 2 ^ v.choose 2 :=
  foldl_or_lt_two_pow (fun e : Fin v × Fin v => edgePairIdx e.1.val e.2.val)
    es (v.choose 2) 0 (Nat.two_pow_pos _) fun e he =>
      edgePairIdx_lt_choose_two e.1.isLt e.2.isLt (Fin.val_ne_of_ne (hno e he))

@[local grind =] private def canonPair {v : ℕ} (p : Fin v × Fin v) : Fin v × Fin v :=
  if p.1.val < p.2.val then p else (p.2, p.1)

/-- Canonical reindexing from a simple edge list `es : List (Fin v × Fin v)` to
`endsOfMask v (dtGraphMask es)`, preserving `pairIdx`, `Sym2` endpoints, length, and
`optDepth`. -/
theorem endsOfMask_reindex_dtGraphMask {v : ℕ} (es : List (Fin v × Fin v))
    (hsimp : IsSimple (fun i : Fin es.length => s(es[i.val].1, es[i.val].2))) :
    let mask := dtGraphMask es
    mask < 2 ^ v.choose 2 ∧
    (maskEdgePairs v mask).length = es.length ∧
    optDepth (fun i : Fin es.length => s(es[i.val].1, es[i.val].2)) =
      optDepth (endsOfMask v mask) ∧
    ∃ σ : Fin es.length ≃ Fin (maskEdgePairs v mask).length,
      (∀ k : Fin es.length,
        Nat.pairIdx ((maskEdgePairs v mask)[(σ k).val]).1.val
          ((maskEdgePairs v mask)[(σ k).val]).2.val =
          edgePairIdx es[k.val].1.val es[k.val].2.val) ∧
      (∀ k : Fin es.length,
        s(es[k.val].1, es[k.val].2) = endsOfMask v mask (σ k)) := by
  have hsimp' := (isSimple_iff _).mp hsimp
  have hno : ∀ e ∈ es, e.1 ≠ e.2 := fun e he heq => by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    exact hsimp'.1 ⟨k, hk⟩ (Sym2.mk_isDiag_iff.mpr heq)
  have hcp_lt (i : Fin es.length) : (canonPair es[i.val]).1.val < (canonPair es[i.val]).2.val := by
    have : es[i.val].1.val ≠ es[i.val].2.val := Fin.val_ne_of_ne (hno _ (List.getElem_mem i.isLt))
    grind
  have hcp_pidx (i : Fin es.length) :
      Nat.pairIdx (canonPair es[i.val]).1.val (canonPair es[i.val]).2.val =
        edgePairIdx es[i.val].1.val es[i.val].2.val := by grind [edgePairIdx]
  have hcp_sym2 (i : Fin es.length) :
      s((canonPair es[i.val]).1, (canonPair es[i.val]).2) = s(es[i.val].1, es[i.val].2) := by
    dsimp only [canonPair]
    split_ifs <;> first | rfl | exact Sym2.eq_swap
  have hmem (i : Fin es.length) : canonPair es[i.val] ∈ maskEdgePairs v (dtGraphMask es) := by
    rw [mem_maskEdgePairs_iff]
    refine ⟨hcp_lt i, ?_⟩
    rw [hcp_pidx i, dtGraphMask_testBit, decide_eq_true_iff]
    exact ⟨es[i.val], List.getElem_mem i.isLt, rfl⟩
  let f : Fin es.length → Fin (maskEdgePairs v (dtGraphMask es)).length := fun i =>
    ⟨(maskEdgePairs v (dtGraphMask es)).idxOf (canonPair es[i.val]),
      List.idxOf_lt_length_of_mem (hmem i)⟩
  have hf_get (i : Fin es.length) :
      (maskEdgePairs v (dtGraphMask es))[(f i).val] = canonPair es[i.val] :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem i))
  have hf_ends (i : Fin es.length) :
      s(es[i.val].1, es[i.val].2) = endsOfMask v (dtGraphMask es) (f i) := by
    dsimp only [endsOfMask]
    rw [Fin.getElem_fin, hf_get i, hcp_sym2 i]
  have hf_bij : Function.Bijective f := by
    refine ⟨fun i₁ i₂ he => hsimp'.2 ((hf_ends i₁).trans
        ((congrArg (endsOfMask v (dtGraphMask es)) he).trans (hf_ends i₂).symm)), fun k => ?_⟩
    obtain ⟨hlt, htb⟩ := mem_maskEdgePairs_iff.mp (List.getElem_mem k.isLt)
    rw [dtGraphMask_testBit, decide_eq_true_iff] at htb
    obtain ⟨e, he, hpe⟩ := htb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have h1 := getElem_allPairs_pairIdx (hcp_lt ⟨i, hi⟩)
    simp only [(hcp_pidx ⟨i, hi⟩).trans hpe] at h1
    exact ⟨⟨i, hi⟩, Fin.ext ((maskEdgePairs_nodup v (dtGraphMask es)).getElem_inj_iff.mp
      ((hf_get ⟨i, hi⟩).trans (h1.symm.trans (getElem_allPairs_pairIdx hlt))))⟩
  let σ := Equiv.ofBijective f hf_bij
  have hopt : optDepth (fun i : Fin es.length => s(es[i.val].1, es[i.val].2)) =
      optDepth (endsOfMask v (dtGraphMask es)) :=
    optDepth_reindex _ (endsOfMask v (dtGraphMask es)) σ (Equiv.refl (Fin v)).toEmbedding fun i =>
      by simpa only [Equiv.coe_toEmbedding, Equiv.coe_refl, Sym2.map_id, id_eq,
        σ, Equiv.ofBijective_apply] using hf_ends i
  refine ⟨dtGraphMask_lt es hno, by simpa using Fintype.card_congr σ.symm, hopt, σ, fun k => ?_,
    hf_ends⟩
  simpa only [σ, Equiv.ofBijective_apply, hf_get k] using hcp_pidx k

/-- Pure complete-tree walk matching edge comparison order `cmp : Fin e → Fin e → Bool`. -/
@[expose] def walkCompleteTree {e : ℕ} (intBase leafBase : ℕ) (mem : ℕ → ℕ)
    (cmp : Fin e → Fin e → Bool) : ℕ → ℕ → ℕ
  | 0, node => node
  | d + 1, node =>
    let a := mem (intBase + 2 * (node - 1))
    let b := mem (intBase + 2 * (node - 1) + 1)
    if h : a < e ∧ b < e then
      if cmp ⟨a, h.1⟩ ⟨b, h.2⟩ then
        walkCompleteTree intBase leafBase mem cmp d (2 * node)
      else
        walkCompleteTree intBase leafBase mem cmp d (2 * node + 1)
    else
      walkCompleteTree intBase leafBase mem cmp d (2 * node + 1)

/-- Zero-depth base equation for `walkCompleteTree`. -/
@[scoped grind =]
theorem walkCompleteTree_zero {e intBase leafBase node : ℕ} {mem : ℕ → ℕ}
    {cmp : Fin e → Fin e → Bool} :
    walkCompleteTree intBase leafBase mem cmp 0 node = node := rfl

/-- Evaluates `walkCompleteTree` on a complete decision tree stored in memory, proving leaf bounds
and agreement with `T.eval p`. -/
theorem walkCompleteTree_eval {e dInit intBase leafBase : ℕ} {mem : ℕ → ℕ}
    (p : Equiv.Perm (Fin e)) (cmp : Fin e → Fin e → Bool)
    (hcmp : ∀ a b : Fin e, cmp a b = true ↔ (p a).val < (p b).val) :
    ∀ {d node : ℕ} {T : MSFDT e},
      HoldsCompleteTree dInit intBase leafBase d node mem T →
      let endNode := walkCompleteTree intBase leafBase mem cmp d node
      2 ^ dInit ≤ endNode ∧ endNode < 2 ^ (dInit + 1) ∧
      mem (leafBase + (endNode - 2 ^ dInit)) = maskOfFinset (T.eval p) := by
  intro d
  induction d with
  | zero =>
    intro node T hhold
    cases T with
    | node _ _ _ _ => grind
    | leaf ans => exact holdsCompleteTree_leaf.mp hhold
  | succ d ih =>
    intro node T hhold
    cases T with
    | leaf _ => grind
    | node i j l r =>
      obtain ⟨_, _, h0, h1, hl, hr⟩ := holdsCompleteTree_node.mp hhold
      dsimp only [walkCompleteTree, MSFTree.eval]
      have ha : mem (intBase + 2 * (node - 1)) < e := h0 ▸ i.isLt
      have hb : mem (intBase + 2 * (node - 1) + 1) < e := h1 ▸ j.isLt
      rw [dite_eq_left ⟨ha, hb⟩, show (⟨mem (intBase + 2 * (node - 1)), ha⟩ : Fin e) = i from
        Fin.ext h0, show (⟨mem (intBase + 2 * (node - 1) + 1), hb⟩ : Fin e) = j from Fin.ext h1]
      by_cases hlt : (p i).val < (p j).val
      · simp only [(hcmp i j).mpr hlt, ↓reduceIte, hlt]
        exact ih hl
      · simp only [Bool.eq_false_iff.mpr fun h => hlt ((hcmp i j).mp h), Bool.false_eq_true,
          ↓reduceIte, hlt]
        exact ih hr

/-- Decode a base-`e.choose 2` skeleton integer `skelCode` and leaf bitmask table
`leafMask` into a complete `MSFDT e` of uniform depth `d`, rooted at `node`. -/
@[expose] def skelToTree (e : ℕ) (he : 2 ≤ e) (dInit skelCode : ℕ)
    (leafMask : ℕ → ℕ) : ℕ → ℕ → MSFDT e
  | 0, node =>
    let m := leafMask (node - 2 ^ dInit)
    .leaf (Finset.univ.filter fun i : Fin e => m.testBit i.val)
  | d + 1, node =>
    let numPairs := e.choose 2
    let pk := (skelCode / numPairs ^ (node - 1)) % numPairs
    let p := if h : pk < (allPairs e).length then (allPairs e)[pk]'h
             else (⟨0, by omega⟩, ⟨1, by omega⟩)
    .node p.1 p.2
      (skelToTree e he dInit skelCode leafMask d (2 * node))
      (skelToTree e he dInit skelCode leafMask d (2 * node + 1))

/-- Every tree constructed by `skelToTree` at depth `d` is complete of depth `d`. -/
theorem skelToTree_isComplete (e : ℕ) (he : 2 ≤ e) (dInit skelCode : ℕ)
    (leafMask : ℕ → ℕ) :
    ∀ d node, (skelToTree e he dInit skelCode leafMask d node).IsComplete d := by
  intro d
  induction d with
  | zero =>
    intro node
    simp [skelToTree]
  | succ d ih =>
    intro node
    dsimp only [skelToTree]
    split_ifs with h
    · exact MSFTree.isComplete_node.mpr
        ⟨allPairs_lt (List.getElem_mem h), ih (2 * node), ih (2 * node + 1)⟩
    · exact MSFTree.isComplete_node.mpr ⟨Nat.zero_lt_one, ih (2 * node), ih (2 * node + 1)⟩

/-! ## Section 3: Pure Skeleton Walk, Permutation Coding, and Arithmetic Bounds -/

private def pathFromRoot : ℕ → List Bool
  | 0 => []
  | 1 => []
  | q + 2 => pathFromRoot ((q + 2) / 2) ++ [decide ((q + 2) % 2 = 1)]
termination_by q => q

@[local grind =]
private theorem pathFromRoot_two_mul {q : ℕ} (hq : 1 ≤ q) :
    pathFromRoot (2 * q) = pathFromRoot q ++ [false] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, pathFromRoot]
  simp [show (2 * n + 2) / 2 = n + 1 by omega, show (2 * n + 2) % 2 = 0 by omega]

@[local grind =]
private theorem pathFromRoot_two_mul_add_one {q : ℕ} (hq : 1 ≤ q) :
    pathFromRoot (2 * q + 1) = pathFromRoot q ++ [true] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega, pathFromRoot]
  simp [show (2 * n + 1 + 2) / 2 = n + 1 by omega, show (2 * n + 1 + 2) % 2 = 1 by omega]

private def subtreeAtPath {e : ℕ} : MSFDT e → List Bool → MSFDT e
  | T, [] => T
  | .leaf ans, _ :: _ => .leaf ans
  | .node _ _ l r, b :: bs => if b then subtreeAtPath r bs else subtreeAtPath l bs

private theorem subtreeAtPath_nil {e : ℕ} (T : MSFDT e) : subtreeAtPath T [] = T := by
  cases T <;> rfl

private theorem subtreeAtPath_append {e : ℕ} (T : MSFDT e) (bs₁ bs₂ : List Bool) :
    subtreeAtPath T (bs₁ ++ bs₂) = subtreeAtPath (subtreeAtPath T bs₁) bs₂ := by
  induction bs₁ generalizing T with
  | nil => simp [subtreeAtPath_nil]
  | cons b bs₁ ih =>
    cases T with
    | leaf ans => cases bs₂ <;> simp [subtreeAtPath]
    | node _ _ l r =>
      dsimp only [List.cons_append, subtreeAtPath]
      split_ifs <;> exact ih _

private theorem subtreeAtPath_isComplete {e d k : ℕ} {T : MSFDT e}
    (hcomp : T.IsComplete (k + d)) (bs : List Bool) (hbs : bs.length = k) :
    (subtreeAtPath T bs).IsComplete d := by
  induction k generalizing T bs with
  | zero =>
    obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero hbs
    simpa [subtreeAtPath_nil] using hcomp
  | succ k ih =>
    cases bs with
    | nil => simp at hbs
    | cons b bs =>
      rw [show k + 1 + d = (k + d) + 1 by omega] at hcomp
      cases T with
      | leaf _ => exact absurd hcomp MSFTree.isComplete_succ_leaf
      | node i j l r =>
        obtain ⟨_, hl, hr⟩ := MSFTree.isComplete_node.mp hcomp
        dsimp only [subtreeAtPath]
        split_ifs
        · exact ih hr bs (by simpa using hbs)
        · exact ih hl bs (by simpa using hbs)

private theorem length_pathFromRoot_lt {k d : ℕ} (hk1 : 1 ≤ k) (hk2 : k < 2 ^ d) :
    (pathFromRoot k).length < d := by
  induction k using Nat.strongRecOn generalizing d with
  | ind k ih =>
    rcases k with _ | _ | q
    · omega
    · cases d with
      | zero => simp at hk2
      | succ d => simp [pathFromRoot]
    · cases d with
      | zero => simp at hk2
      | succ d =>
        have hq2 : (q + 2) / 2 < 2 ^ d := by
          rw [Nat.pow_succ'] at hk2
          omega
        have hih := ih ((q + 2) / 2) (by omega) (by omega) hq2
        rw [pathFromRoot]
        simp only [List.length_append, List.length_singleton]
        omega

private theorem lt_two_pow_of_length_pathFromRoot :
    ∀ q, 1 ≤ q → q < 2 ^ ((pathFromRoot q).length + 1) := by
  intro q hq
  induction q using Nat.strongRecOn with
  | ind q ih =>
    rcases q with _ | _ | q
    · omega
    · simp [pathFromRoot]
    · have hih := ih ((q + 2) / 2) (by omega) (by omega)
      rw [pathFromRoot]
      simp only [List.length_append, List.length_singleton, Nat.pow_succ']
      omega

/-- Walks internal comparisons of encoded skeleton `skelCode` for `d` levels starting at `node`
under comparison permutation `p`, returning the final `1`-indexed tree node. -/
@[expose] def walkSkelNode (e : ℕ) (he : 2 ≤ e) (skelCode : ℕ) :
    ℕ → ℕ → Equiv.Perm (Fin e) → ℕ
  | 0, node, _ => node
  | d + 1, node, p =>
    let numPairs := e.choose 2
    let pk := (skelCode / numPairs ^ (node - 1)) % numPairs
    let pr := if h : pk < (allPairs e).length then (allPairs e)[pk]'h
              else (⟨0, by omega⟩, ⟨1, by omega⟩)
    if (p pr.1).val < (p pr.2).val then
      walkSkelNode e he skelCode d (2 * node) p
    else
      walkSkelNode e he skelCode d (2 * node + 1) p

/-- Node-index range bounds `[node * 2^d, (node + 1) * 2^d)` after `d` skeleton steps. -/
theorem walkSkelNode_bounds (e : ℕ) (he : 2 ≤ e) (skelCode : ℕ)
    (p : Equiv.Perm (Fin e)) :
    ∀ d node, 1 ≤ node →
      node * 2 ^ d ≤ walkSkelNode e he skelCode d node p ∧
      walkSkelNode e he skelCode d node p < (node + 1) * 2 ^ d := by
  intro d
  induction d with
  | zero =>
    intro node _
    simp [walkSkelNode]
  | succ d ih =>
    intro node h1
    dsimp only [walkSkelNode]
    rw [Nat.pow_succ']
    have hL := ih (2 * node) (by omega)
    have hR := ih (2 * node + 1) (by omega)
    split_ifs <;> exact ⟨by nlinarith, by nlinarith⟩

scoped grind_pattern walkSkelNode_bounds => walkSkelNode e he skelCode d node p

/-- Evaluates `skelToTree` along `walkSkelNode` for any leaf bitmask assignment `leafMask`. -/
theorem skelToTree_eval_eq_leafMask (e : ℕ) (he : 2 ≤ e) (dInit skelCode : ℕ)
    (leafMask : ℕ → ℕ) (p : Equiv.Perm (Fin e)) :
    ∀ d node,
      (skelToTree e he dInit skelCode leafMask d node).eval p =
        Finset.univ.filter (fun i : Fin e =>
          (leafMask (walkSkelNode e he skelCode d node p - 2 ^ dInit)).testBit i.val) := by
  intro d
  induction d with
  | zero => exact fun _ => rfl
  | succ d ih =>
    intro node
    dsimp only [skelToTree, walkSkelNode, MSFTree.eval]
    split_ifs <;> exact ih _

/-- Memory predicate asserting that `(arrA[pk], arrB[pk])` stores the `pk`-th unordered pair
from `allPairs v` for all `pk < v.choose 2`. -/
abbrev HoldsAllPairs (v arrA arrB : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ (pk : ℕ) (hpk : pk < v.choose 2),
    mem (arrA + pk) = ((allPairs v)[pk]'(by rw [length_allPairs]; exact hpk)).1.val ∧
    mem (arrB + pk) = ((allPairs v)[pk]'(by rw [length_allPairs]; exact hpk)).2.val

/-- Memory realization bridge for `skelToTree` when internal pairs and leaves match memory. -/
theorem holdsCompleteTree_skelToTree {e dInit intBase leafBase allPairA allPairB
    skelCode : ℕ} (he : 2 ≤ e) (leafMask : ℕ → ℕ) {mem : ℕ → ℕ}
    (hleaf_lt : ∀ l < 2 ^ dInit, leafMask l < 2 ^ e)
    (hpairs : HoldsAllPairs e allPairA allPairB mem)
    (hint : ∀ k < 2 ^ dInit - 1,
      let pk := (skelCode / (e.choose 2) ^ k) % e.choose 2
      mem (intBase + 2 * k) = mem (allPairA + pk) ∧
      mem (intBase + 2 * k + 1) = mem (allPairB + pk))
    (hleaf : ∀ l < 2 ^ dInit, mem (leafBase + l) = leafMask l) :
    ∀ d node, d ≤ dInit → 2 ^ (dInit - d) ≤ node → node < 2 ^ (dInit - d + 1) →
      HoldsCompleteTree dInit intBase leafBase d node mem
        (skelToTree e he dInit skelCode leafMask d node) := by
  intro d
  induction d with
  | zero =>
    intro node hd hlo hhi
    rw [Nat.sub_zero] at hlo hhi
    have hsub : node - 2 ^ dInit < 2 ^ dInit := by
      rw [Nat.pow_succ'] at hhi
      omega
    have hmask : maskOfFinset
        (Finset.univ.filter fun i : Fin e => (leafMask (node - 2 ^ dInit)).testBit i.val) =
        leafMask (node - 2 ^ dInit) := by
      refine Nat.eq_of_testBit_eq fun k => ?_
      rw [testBit_maskOfFinset]
      by_cases hk : k < e
      · simp [hk]
      · simp only [hk]
        exact (Nat.testBit_eq_false_of_lt ((hleaf_lt _ hsub).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.not_lt.mp hk)))).symm
    exact holdsCompleteTree_leaf.mpr ⟨hlo, hhi, by rw [hleaf _ hsub, hmask]⟩
  | succ d ih =>
    intro node hd hlo hhi
    have h1_le : 1 ≤ node := (Nat.two_pow_pos _).trans_le hlo
    have hnode_lt : node < 2 ^ dInit := hhi.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hpk_lt' : (skelCode / (e.choose 2) ^ (node - 1)) % e.choose 2 < e.choose 2 :=
      Nat.mod_lt _ (Nat.choose_pos he)
    have hpk_lt : (skelCode / (e.choose 2) ^ (node - 1)) % e.choose 2 < (allPairs e).length := by
      rwa [length_allPairs]
    dsimp only [skelToTree]
    rw [dite_eq_left hpk_lt]
    obtain ⟨ha_mem, hb_mem⟩ := hpairs _ hpk_lt'
    obtain ⟨hi_a, hi_b⟩ := hint (node - 1) (by omega)
    have h2lo : 2 ^ (dInit - d) ≤ 2 * node := by
      rw [show dInit - d = (dInit - (d + 1)) + 1 by omega, Nat.pow_succ']
      omega
    have h2hi : 2 * node + 1 < 2 ^ (dInit - d + 1) := by
      rw [show dInit - d + 1 = (dInit - (d + 1) + 1) + 1 by omega, Nat.pow_succ']
      omega
    exact holdsCompleteTree_node.mpr ⟨h1_le, allPairs_lt (List.getElem_mem hpk_lt),
      hi_a.trans ha_mem, hi_b.trans hb_mem,
      ih (2 * node) (by omega) h2lo (by omega),
      ih (2 * node + 1) (by omega) (by omega) h2hi⟩

/-- Walking `rem` levels of a radix-packed skeleton encoding the internal comparison pairs of a
complete depth-`d` tree `T` lands at the leaf reached by evaluating `T` under `p`. -/
private theorem walkSkelNode_eval_leaf {e d : ℕ} (he : 2 ≤ e) (T : MSFDT e) (hcomp : T.IsComplete d)
    {f : ℕ → ℕ} (hf_lt : ∀ k < 2 ^ d - 1, f k < e.choose 2)
    (hf_node : ∀ k < 2 ^ d - 1, ∀ i j l r,
      subtreeAtPath T (pathFromRoot (k + 1)) = .node i j l r → f k = Nat.pairIdx i.val j.val)
    (rem node : ℕ) (p : Equiv.Perm (Fin e)) (h1 : 1 ≤ node)
    (hsum : (pathFromRoot node).length + rem = d) :
    let skelCode := BitString.packRadix (e.choose 2) (2 ^ d - 1) f
    ∃ ans, subtreeAtPath T (pathFromRoot (walkSkelNode e he skelCode rem node p)) = .leaf ans ∧
      ans = (subtreeAtPath T (pathFromRoot node)).eval p := by
  intro skelCode
  induction rem generalizing node with
  | zero =>
    have hsub := subtreeAtPath_isComplete (k := (pathFromRoot node).length) (d := 0)
      (by rwa [show (pathFromRoot node).length + 0 = d by omega]) (pathFromRoot node) rfl
    cases heq : subtreeAtPath T (pathFromRoot node) with
    | node _ _ _ _ => exact absurd (heq ▸ hsub) MSFTree.isComplete_zero_node
    | leaf ans => exact ⟨ans, heq, rfl⟩
  | succ rem ih =>
    have hnode_lt : node < 2 ^ d :=
      (lt_two_pow_of_length_pathFromRoot node h1).trans_le
        (Nat.pow_le_pow_right (by decide) (by omega))
    have hsub := subtreeAtPath_isComplete (k := (pathFromRoot node).length) (d := rem + 1)
      (hsum ▸ hcomp) (pathFromRoot node) rfl
    cases heq : subtreeAtPath T (pathFromRoot node) with
    | leaf _ => exact absurd (heq ▸ hsub) MSFTree.isComplete_succ_leaf
    | node i j l r =>
      obtain ⟨hij, _, _⟩ := MSFTree.isComplete_node.mp (heq ▸ hsub)
      have hdec : (skelCode / e.choose 2 ^ (node - 1)) % e.choose 2 = f (node - 1) :=
        BitString.packRadix_field f hf_lt (by omega)
      have hf_eq : f (node - 1) = Nat.pairIdx i.val j.val :=
        hf_node (node - 1) (by omega) i j l r (by rwa [Nat.sub_add_cancel h1])
      have hpk_lt : (skelCode / e.choose 2 ^ (node - 1)) % e.choose 2 < (allPairs e).length := by
        rw [length_allPairs]
        exact Nat.mod_lt _ (Nat.choose_pos he)
      have hpr : (allPairs e)[(skelCode / e.choose 2 ^ (node - 1)) % e.choose 2]'hpk_lt = (i, j) :=
        by simpa only [hdec, hf_eq] using getElem_allPairs_pairIdx hij
      dsimp only [walkSkelNode]
      rw [dite_eq_left hpk_lt, hpr]
      split_ifs with hlt
      · obtain ⟨ans, hl, ha⟩ := ih (2 * node) (by omega) (by grind)
        simp only [pathFromRoot_two_mul h1, subtreeAtPath_append, heq, subtreeAtPath,
          Bool.false_eq_true, ↓reduceIte, subtreeAtPath_nil] at ha
        exact ⟨ans, hl, by simpa only [MSFTree.eval, hlt, ↓reduceIte] using ha⟩
      · obtain ⟨ans, hl, ha⟩ := ih (2 * node + 1) (by omega) (by grind)
        simp only [pathFromRoot_two_mul_add_one h1, subtreeAtPath_append, heq, subtreeAtPath,
          ↓reduceIte, subtreeAtPath_nil] at ha
        exact ⟨ans, hl, by simpa only [MSFTree.eval, hlt, ↓reduceIte] using ha⟩

/-- Existence of a separating skeleton code `< (e.choose 2) ^ (2 ^ d - 1)` whenever
`optDepth ends ≤ d`. -/
theorem exists_skelCode_of_complete_correct {e n d : ℕ} (he : 2 ≤ e)
    (ends : Fin e → Sym2 (Fin n)) (hopt : optDepth ends ≤ d) :
    ∃ skelCode < (e.choose 2) ^ (2 ^ d - 1),
      ∀ p q : Equiv.Perm (Fin e),
        walkSkelNode e he skelCode d 1 p = walkSkelNode e he skelCode d 1 q →
        Cslib.Multigraph.msf ends p Finset.univ = Cslib.Multigraph.msf ends q Finset.univ := by
  obtain ⟨T, hcomp, hcorr⟩ := (exists_complete_correct_iff he ends d).mpr hopt
  rw [MSFDT.correct_iff] at hcorr
  let f : ℕ → ℕ := fun k =>
    if _ : k < 2 ^ d - 1 then
      match subtreeAtPath T (pathFromRoot (k + 1)) with
      | .leaf _ => 0
      | .node i j _ _ => Nat.pairIdx i.val j.val
    else 0
  have hf_lt : ∀ k < 2 ^ d - 1, f k < e.choose 2 := fun k hk => by
    simp only [f, hk, ↓reduceDIte]
    have hlen_lt := length_pathFromRoot_lt (k := k + 1) (d := d) (by omega) (by omega)
    have hsub := subtreeAtPath_isComplete (k := (pathFromRoot (k + 1)).length)
      (d := d - (pathFromRoot (k + 1)).length)
      ((Nat.add_sub_cancel' hlen_lt.le).symm ▸ hcomp) (pathFromRoot (k + 1)) rfl
    cases hst : subtreeAtPath T (pathFromRoot (k + 1)) with
    | leaf _ => exact Nat.choose_pos he
    | node i j _ _ =>
      rcases hdp : d - (pathFromRoot (k + 1)).length with _ | d'
      · omega
      · exact Nat.pairIdx_lt_choose_two (MSFTree.isComplete_node.mp (hdp ▸ hst ▸ hsub)).1 j.isLt
  have hf_node : ∀ k < 2 ^ d - 1, ∀ i j l r,
      subtreeAtPath T (pathFromRoot (k + 1)) = .node i j l r →
        f k = Nat.pairIdx i.val j.val :=
    fun k hk _ _ _ _ heq => by simp only [f, hk, ↓reduceDIte, heq]
  refine ⟨BitString.packRadix (e.choose 2) (2 ^ d - 1) f, BitString.packRadix_lt f hf_lt,
    fun p q heq => ?_⟩
  obtain ⟨ansP, hlp, hap⟩ := walkSkelNode_eval_leaf he T hcomp hf_lt hf_node d 1 p le_rfl
    (by simp [pathFromRoot])
  obtain ⟨ansQ, hlq, haq⟩ := walkSkelNode_eval_leaf he T hcomp hf_lt hf_node d 1 q le_rfl
    (by simp [pathFromRoot])
  simp only [pathFromRoot, subtreeAtPath] at hap haq
  rw [← hcorr p, ← hcorr q, ← hap, ← haq]
  rw [← heq, hlp] at hlq
  cases hlq
  rfl

/-- Bitwise test equivalence for `((m >>> j) &&& 1 = 1) ↔ m.testBit j = true`. -/
theorem testBit_eq_decide_shift_and (m j : ℕ) :
    ((m >>> j) &&& 1 = 1) ↔ m.testBit j = true := by
  rw [Nat.and_one_is_mod, Nat.testBit, Nat.and_comm 1 (m >>> j), Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one (m >>> j) with h | h <;> simp [h]

end Cslib.Algorithms.WordRAM.MinimumSpanningForest

end
