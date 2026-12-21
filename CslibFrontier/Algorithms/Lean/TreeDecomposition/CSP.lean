/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.TreeDecomposition.BagAssignment
public import CslibFrontier.Logics.Propositional.CSP.PrimalGraph
public import Mathlib.Data.Finset.Card

/-!
# Dynamic programming for CSPs on bounded treewidth

For a constraint satisfaction problem `F : CSP Rel V` over a finite inhabited domain `Fin q`
(`0 < q`), and a valid nice tree decomposition covering every constraint scope of `F` (from
`F.primalGraph` or `F.activePrimalGraph`), this module implements executable pure dynamic
programming procedures for both exact model counting (`cspCountNice`, `cspCountRooted`) and
satisfiability (`cspDecideNice`, `cspDecideRooted`).

Using `SimpleGraph.RootedTreeDecomposition.toNiceTreePruned`, any supplied rooted tree
decomposition `R` of width `w` is converted to a nice tree decomposition of width at most `w` and
size at most `(3 * w + 5) * (card V + 1)`. Machine-level running-time bounds over pre-serialized
nice tree decompositions and pre-materialized constraint truth tables (logarithmic-word decision
and single-word wide-word exact counting) live in
`CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP`.

## Main definitions

* `Cslib.Algorithms.Lean.TreeDecomposition.bagList`: canonical vertex list order at each nice-tree
  node.
* `Cslib.Algorithms.Lean.TreeDecomposition.cspCountTree`,
  `Cslib.Algorithms.Lean.TreeDecomposition.cspDecideTree`: bottom-up DP tables over a `NiceTree`.
* `Cslib.Algorithms.Lean.TreeDecomposition.cspCountNice`,
  `Cslib.Algorithms.Lean.TreeDecomposition.cspDecideNice`: root answers on nice decompositions of
  `F.primalGraph` (and `cspCountActiveNice`, `cspDecideActiveNice` on `F.activePrimalGraph`).
* `Cslib.Algorithms.Lean.TreeDecomposition.cspCountRooted`,
  `Cslib.Algorithms.Lean.TreeDecomposition.cspDecideRooted`: wrappers over arbitrary rooted tree
  decompositions via `toNiceTreePruned` (and active counterparts).

## Main results

* `Cslib.Algorithms.Lean.TreeDecomposition.cspCountNice_eq_modelCount`,
  `Cslib.Algorithms.Lean.TreeDecomposition.cspDecideNice_eq_true_iff`: exact agreement with
  `CSP.modelCount` and `CSP.Satisfiable`.
* `Cslib.Algorithms.Lean.TreeDecomposition.cspCountRooted_eq_modelCount`,
  `Cslib.Algorithms.Lean.TreeDecomposition.cspDecideRooted_eq_true_iff` (and active counterparts):
  exact agreement on rooted tree decompositions via `toNiceTreePruned`.
* `Cslib.Algorithms.Lean.TreeDecomposition.modelCount_semFin`,
  `Cslib.Algorithms.Lean.TreeDecomposition.satisfiable_semFin_iff`: reduction from an arbitrary
  `[Fintype D] [Inhabited D]` domain to `Fin (Fintype.card D)`.
-/

public section

namespace Cslib.Algorithms.Lean.TreeDecomposition

open Cslib.Logic.PL SimpleGraph

section BagOrder

variable {V : Type*} [DecidableEq V]

/-- Canonical variable listing of each bag in a `NiceTree`. -/
@[expose] def bagList : NiceTree V → List V
  | .leaf => []
  | .introduce v child => v :: bagList child
  | .forget v child => (bagList child).erase v
  | .join left _ => bagList left

theorem bagList_nodup_and_toFinset :
    ∀ {T : NiceTree V}, T.LocalValid → (bagList T).Nodup ∧ (bagList T).toFinset = T.bag
  | .leaf, _ => ⟨List.nodup_nil, rfl⟩
  | .introduce v child, hval =>
    let ⟨hnodup, hfin⟩ := bagList_nodup_and_toFinset hval.2
    ⟨List.nodup_cons.2 ⟨fun hv =>
      hval.1 (child.bag_subset_subtreeVerts (hfin ▸ List.mem_toFinset.2 hv)), hnodup⟩,
      by simp [bagList, NiceTree.bag, hfin]⟩
  | .forget v child, hval =>
    let ⟨hnodup, hfin⟩ := bagList_nodup_and_toFinset hval.2
    ⟨hnodup.erase v,
      Finset.ext fun _ => by simp [bagList, NiceTree.bag, hnodup.mem_erase_iff, ← hfin]⟩
  | .join left _, hval => bagList_nodup_and_toFinset (T := left) hval.2.2.1

theorem bagList_nodup {T : NiceTree V} (hval : T.LocalValid) : (bagList T).Nodup :=
  (bagList_nodup_and_toFinset hval).1

theorem toFinset_bagList {T : NiceTree V} (hval : T.LocalValid) : (bagList T).toFinset = T.bag :=
  (bagList_nodup_and_toFinset hval).2

theorem length_bagList {T : NiceTree V} (hval : T.LocalValid) :
    (bagList T).length = T.bag.card := by
  rw [← List.toFinset_card_of_nodup (bagList_nodup hval), toFinset_bagList hval]

theorem length_bagList_le {T : NiceTree V} (hval : T.LocalValid) :
    (bagList T).length ≤ T.width + 1 :=
  length_bagList hval ▸ T.card_bag_le_maxBagCard.trans le_tsub_add

end BagOrder

/-! ### Shared DP engine and correctness against `specDPCount` and `specDPDecide` -/

section Engine

variable {Rel V : Type*} [DecidableEq V]

/-- Semiring-like operations used by `dpTree` for both counting and decision. -/
structure DPAlg (β : Type) where
  /-- Additive identity (`0` for counting, `false` for decision). -/
  zero : β
  /-- Multiplicative identity (`1` for counting, `true` for decision). -/
  one : β
  /-- Aggregation across values of a forgotten variable. -/
  add : β → β → β
  /-- Combination of two join-branch table entries. -/
  mul : β → β → β

/-- Fold `g 0, …, g (k - 1)` from the left using `add` and initial value `z`. -/
@[expose] def dpAlgFold {β : Type} (z : β) (add : β → β → β) : ℕ → (ℕ → β) → β
  | 0, _ => z
  | k + 1, g => add (dpAlgFold z add k g) (g k)

theorem dpAlgFold_congr {β : Type} {z : β} {add : β → β → β} {k : ℕ}
    {g₁ g₂ : ℕ → β} (h : ∀ d < k, g₁ d = g₂ d) :
    dpAlgFold z add k g₁ = dpAlgFold z add k g₂ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg₂ add (ih fun _ hd => h _ (Nat.lt_succ_of_lt hd)) (h k (Nat.lt_succ_self k))

theorem dpAlgFold_nat (k : ℕ) (g : ℕ → ℕ) :
    dpAlgFold 0 (· + ·) k g = ∑ d ∈ Finset.range k, g d := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [dpAlgFold, Finset.sum_range_succ, ih]

theorem dpAlgFold_bool (k : ℕ) (g : ℕ → Bool) :
    dpAlgFold false (· || ·) k g = decide (∃ d < k, g d = true) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dpAlgFold, ih, ← Bool.decide_eq_true (b := g k), ← Bool.decide_or]
    exact decide_eq_decide.2
      ⟨fun h => h.elim (fun ⟨d, hd, hg⟩ => ⟨d, Nat.lt_succ_of_lt hd, hg⟩)
        (fun hg => ⟨k, Nat.lt_succ_self k, hg⟩),
        fun ⟨d, hd, hg⟩ =>
          (Nat.lt_succ_iff_lt_or_eq.1 hd).elim (fun h => .inl ⟨d, h, hg⟩)
            (fun h => .inr (h ▸ hg))⟩

/-- Generic bottom-up DP engine over a `NiceTree`, parameterized by `DPAlg`. -/
@[expose] def dpTree {β : Type} (A : DPAlg β) (q : ℕ) (hq : 0 < q)
    (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V) (vars : List V) :
    NiceTree V → Array β
  | .leaf =>
    let ok := F.all fun c => !decide (c.scope = []) || c.eval sem (fun _ => ⟨0, hq⟩)
    #[if ok then A.one else A.zero]
  | .introduce v child =>
    let childTbl := dpTree A q hq sem F vars child
    let LB := v :: bagList child
    Array.ofFn fun m : Fin (q ^ LB.length) =>
      let ok := F.all fun c =>
        !(decide (c.scope.toFinset ⊆ LB.toFinset) && decide (v ∈ c.scope)) ||
          c.eval sem (ofRadixFin q hq LB m.val)
      if ok then childTbl.getD (m.val / q) A.zero else A.zero
  | .forget v child =>
    let childTbl := dpTree A q hq sem F vars child
    let LB := (bagList child).erase v
    Array.ofFn fun m : Fin (q ^ LB.length) =>
      if v ∈ vars then
        dpAlgFold A.zero A.add q fun d =>
          let idx := toRadix q (bagList child) (Function.update (ofRadix q LB m.val) v d)
          childTbl.getD idx A.zero
      else
        let idx := toRadix q (bagList child) (Function.update (ofRadix q LB m.val) v 0)
        childTbl.getD idx A.zero
  | .join left right =>
    let leftTbl := dpTree A q hq sem F vars left
    let rightTbl := dpTree A q hq sem F vars right
    let LL := bagList left
    let LR := bagList right
    Array.ofFn fun m : Fin (q ^ LL.length) =>
      let mr := toRadix q LR (ofRadix q LL m.val)
      A.mul (leftTbl.getD m.val A.zero) (rightTbl.getD mr A.zero)

theorem size_dpTree {β : Type} (A : DPAlg β) (q : ℕ) (hq : 0 < q)
    (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V) (vars : List V) (T : NiceTree V) :
    (dpTree A q hq sem F vars T).size = q ^ (bagList T).length := by
  cases T <;> simp [dpTree, bagList]

/-- `DPAlg` instance over `ℕ` for exact model counting. -/
@[expose] def dpCountAlg : DPAlg ℕ where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)

/-- `DPAlg` instance over `Bool` for satisfiability decision. -/
@[expose] def dpDecideAlg : DPAlg Bool where
  zero := false
  one := true
  add := (· || ·)
  mul := (· && ·)

/-- Compute the bottom-up exact-count DP table on a nice tree decomposition over `Fin q`. -/
@[expose] def cspCountTree (q : ℕ) (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    (F : CSP Rel V) (vars : List V) (T : NiceTree V) : Array ℕ :=
  dpTree dpCountAlg q hq sem F vars T

/-- Compute the bottom-up satisfiability DP table on a nice tree decomposition over `Fin q`. -/
@[expose] def cspDecideTree (q : ℕ) (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    (F : CSP Rel V) (vars : List V) (T : NiceTree V) : Array Bool :=
  dpTree dpDecideAlg q hq sem F vars T

private theorem getD_ofFn {β : Type} {n : ℕ} (f : Fin n → β) {s : ℕ} (hs : s < n) (z : β) :
    (Array.ofFn f).getD s z = f ⟨s, hs⟩ := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, dite_eq_left hs, Option.getD_some]

private noncomputable def dpSpec {β : Type} (A : DPAlg β) {q : ℕ} (agg : (Fin q → β) → β)
    (hq : 0 < q) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V) (U : Finset V) :
    NiceTree V → (V → Fin q) → β
  | .leaf, _ =>
    if F.all (fun c => !decide (c.scope = []) || c.eval sem (fun _ => ⟨0, hq⟩)) then
      A.one
    else A.zero
  | .introduce v child, α =>
    if F.all (fun c => !(decide (c.scope.toFinset ⊆ insert v child.bag) && decide (v ∈ c.scope)) ||
        c.eval sem α) then
      dpSpec A agg hq sem F U child α
    else A.zero
  | .forget v child, α =>
    letI := Classical.propDecidable (v ∈ U)
    if v ∈ U then
      agg fun d => dpSpec A agg hq sem F U child (Function.update α v d)
    else
      dpSpec A agg hq sem F U child (Function.update α v ⟨0, hq⟩)
  | .join left right, α =>
    A.mul (dpSpec A agg hq sem F U left α) (dpSpec A agg hq sem F U right α)

private theorem dpSpec_congr {β : Type} (A : DPAlg β) {q : ℕ} (agg : (Fin q → β) → β)
    (hq : 0 < q) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V) (U : Finset V) :
    ∀ {T : NiceTree V}, T.LocalValid →
      ∀ {α₁ α₂ : V → Fin q}, (∀ v ∈ T.bag, α₁ v = α₂ v) →
        dpSpec A agg hq sem F U T α₁ = dpSpec A agg hq sem F U T α₂
  | .leaf, _, _, _, _ => rfl
  | .introduce v child, hval, _, _, h => by
    simp only [dpSpec,
      dpSpec_congr A agg hq sem F U hval.2 fun u hu => h u (Finset.mem_insert_of_mem hu)]
    rw [List.all_congr rfl fun c => if hc : c.scope.toFinset ⊆ insert v child.bag then
      by rw [Constraint.eval_congr fun u hu => h u (hc (List.mem_toFinset.2 hu))] else by simp [hc]]
  | .forget v child, hval, α₁, α₂, h => by
    dsimp only [dpSpec]
    split_ifs <;> simp [fun d => dpSpec_congr A agg hq sem F U hval.2
      (α₁ := Function.update α₁ v d) (α₂ := Function.update α₂ v d) fun u hu =>
        if huv : u = v then by simp [huv]
        else by simp [huv, h u (Finset.mem_erase.2 ⟨huv, hu⟩)]]
  | .join _ _, hval, _, _, h => by
    simp only [dpSpec, dpSpec_congr A agg hq sem F U hval.2.2.1 h,
      dpSpec_congr A agg hq sem F U hval.2.2.2 fun u hu => h u (hval.1 ▸ hu)]

private theorem getD_dpTree {β : Type} (A : DPAlg β) {q : ℕ} (agg : (Fin q → β) → β)
    (hagg : ∀ g : ℕ → β, dpAlgFold A.zero A.add q g = agg fun d => g d.val)
    (hq : 0 < q) (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V) :
    ∀ {T : NiceTree V}, T.LocalValid →
      ∀ {m : ℕ}, m < q ^ (bagList T).length →
        (dpTree A q hq sem F F.vars T).getD m A.zero =
          dpSpec A agg hq sem F F.vars.toFinset T (ofRadixFin q hq (bagList T) m)
  | .leaf, _, m, hm => (by simpa [bagList] using hm : m = 0) ▸ rfl
  | .introduce v child, hval, m, hm => by
    simp only [dpTree, getD_ofFn _ (by simpa only [bagList] using hm), bagList, dpSpec,
      toFinset_bagList hval.2, List.toFinset_cons]
    rw [getD_dpTree A agg hagg hq sem F hval.2 (Nat.div_lt_of_lt_mul (by
      simpa only [bagList, List.length_cons, Nat.pow_succ, Nat.mul_comm] using hm)),
      dpSpec_congr A agg hq sem F F.vars.toFinset hval.2
        (α₂ := ofRadixFin q hq (v :: bagList child) m) fun u hu => Fin.ext
          (ofRadix_cons_ne
            (fun h : u = v => hval.1 (child.bag_subset_subtreeVerts (h ▸ hu))) _ _).symm]
    exact if_congr (by simp) rfl rfl
  | .forget v child, hval, m, hm => by
    have hret (d : ℕ) (hd : d < q) :=
      (getD_dpTree A agg hagg hq sem F hval.2 (toRadix_lt hq (bagList child)
        (Function.update (ofRadix q ((bagList child).erase v) m) v d))).trans
      (dpSpec_congr A agg hq sem F F.vars.toFinset hval.2
        (α₂ := Function.update (ofRadixFin q hq ((bagList child).erase v) m) v ⟨d, hd⟩)
        fun u hu => Fin.ext <| by
          dsimp only [ofRadixFin]
          rw [ofRadix_toRadix hq (fun w _ => by by_cases h : w = v <;> simp [h, hd, ofRadix_lt hq])
            (List.mem_toFinset.1 (toFinset_bagList hval.2 ▸ hu))]
          by_cases huv : u = v <;> simp [huv, ofRadixFin])
    simp only [dpTree, getD_ofFn _ (by simpa only [bagList] using hm), bagList, dpSpec,
      List.mem_toFinset]
    split_ifs
    · exact (hagg _).trans (congrArg agg (funext fun d => hret d.val d.isLt))
    · exact hret 0 hq
  | .join left _, hval, m, hm => by
    simp only [dpTree, getD_ofFn _ (by simpa only [bagList] using hm), bagList, dpSpec]
    rw [getD_dpTree A agg hagg hq sem F hval.2.2.1 (by simpa only [bagList] using hm),
      getD_dpTree A agg hagg hq sem F hval.2.2.2 (toRadix_lt hq _ _),
      dpSpec_congr A agg hq sem F F.vars.toFinset hval.2.2.2
        (α₂ := ofRadixFin q hq (bagList left) m) fun u hu => Fin.ext
          (ofRadix_toRadix hq (fun _ _ => ofRadix_lt hq _ _ _)
            (List.mem_toFinset.1 (toFinset_bagList hval.2.2.2 ▸ hu)))]

private theorem dpSpec_dpCountAlg_eq {q : ℕ} (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    (F : CSP Rel V) (U : Finset V) (T : NiceTree V) (α : V → Fin q) :
    dpSpec dpCountAlg (fun f => ∑ d, f d) hq sem F U T α =
      @CSP.specDPCount _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩ sem F U T α := by
  induction T generalizing α <;> simp only [dpSpec, CSP.specDPCount, *]
  · exact if_congr (by simp [List.all_eq_true, imp_iff_not_or]) rfl rfl
  · exact if_congr (by simp [List.all_eq_true, imp_iff_not_or, or_assoc]) rfl rfl
  · rfl

private theorem dpSpec_dpDecideAlg_eq {q : ℕ} (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    (F : CSP Rel V) (U : Finset V) (T : NiceTree V) (α : V → Fin q) :
    dpSpec dpDecideAlg (fun f => decide (∃ d, f d = true)) hq sem F U T α =
      @CSP.specDPDecide _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩ sem F U T α := by
  induction T generalizing α <;> simp only [dpSpec, CSP.specDPDecide, *]
  · cases F.all _ <;> rfl
  · cases F.all _ <;> rfl
  · split_ifs <;> simp
  · rfl

theorem getD_cspCountTree {q : ℕ} (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    (F : CSP Rel V) {T : NiceTree V} (hval : T.LocalValid) {m : ℕ}
    (hm : m < q ^ (bagList T).length) :
    (cspCountTree q hq sem F F.vars T).getD m 0 =
      @CSP.specDPCount _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩
        sem F F.vars.toFinset T (ofRadixFin q hq (bagList T) m) :=
  (getD_dpTree dpCountAlg (fun f => ∑ d, f d)
    (fun g => (dpAlgFold_nat q g).trans (Fin.sum_univ_eq_sum_range g q).symm)
    hq sem F hval hm).trans (dpSpec_dpCountAlg_eq hq sem F _ _ _)

theorem getD_cspDecideTree {q : ℕ} (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    (F : CSP Rel V) {T : NiceTree V} (hval : T.LocalValid) {m : ℕ}
    (hm : m < q ^ (bagList T).length) :
    (cspDecideTree q hq sem F F.vars T).getD m false =
      @CSP.specDPDecide _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩
        sem F F.vars.toFinset T (ofRadixFin q hq (bagList T) m) :=
  (getD_dpTree dpDecideAlg (fun f => decide (∃ d, f d = true))
    (fun g => (dpAlgFold_bool q g).trans
      (decide_eq_decide.2 ⟨fun ⟨d, hd, h⟩ => ⟨⟨d, hd⟩, h⟩, fun ⟨d, h⟩ => ⟨d.val, d.isLt, h⟩⟩))
    hq sem F hval hm).trans (dpSpec_dpDecideAlg_eq hq sem F _ _ _)

end Engine

/-! ### Top-level CSP solvers on nice and rooted tree decompositions -/

section Wrappers

variable {Rel V : Type*} [DecidableEq V]

/-- Exact model count computed from a supplied nice tree `T`. -/
@[expose] def cspCountNiceTree (q : ℕ) (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    (F : CSP Rel V) (T : NiceTree V) : ℕ :=
  (cspCountTree q hq sem F F.vars T).getD 0 0

/-- Satisfiability decision computed from a supplied nice tree `T`. -/
@[expose] def cspDecideNiceTree (q : ℕ) (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    (F : CSP Rel V) (T : NiceTree V) : Bool :=
  (cspDecideTree q hq sem F F.vars T).getD 0 false

theorem cspCountNiceTree_eq_modelCount {q : ℕ} (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    {F : CSP Rel V} {T : NiceTree V} (hval : T.LocalValid) (hbag : T.bag = ∅)
    (hsub : F.vars.toFinset ⊆ T.subtreeVerts) (hcov : ∀ c ∈ F, T.CoversFinset c.scope.toFinset) :
    cspCountNiceTree q hq sem F T =
      @CSP.modelCount _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩ sem F :=
  (getD_cspCountTree hq sem F hval (Nat.one_le_pow _ _ hq)).trans
    (@CSP.specDPCount_eq_modelCount _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩
      sem F T hval hbag hsub hcov _)

theorem cspDecideNiceTree_eq_true_iff {q : ℕ} (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    {F : CSP Rel V} {T : NiceTree V} (hval : T.LocalValid) (hbag : T.bag = ∅)
    (hsub : F.vars.toFinset ⊆ T.subtreeVerts) (hcov : ∀ c ∈ F, T.CoversFinset c.scope.toFinset) :
    cspDecideNiceTree q hq sem F T = true ↔ CSP.Satisfiable sem F := by
  rw [cspDecideNiceTree, getD_cspDecideTree hq sem F hval (Nat.one_le_pow _ _ hq)]
  exact @CSP.specDPDecide_eq_true_iff_satisfiable _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩
    sem F T hval hbag hsub hcov _

/-- Exact model count on a nice tree decomposition of `F.primalGraph`. -/
@[expose] def cspCountNice (q : ℕ) (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    (F : CSP Rel V) (N : F.primalGraph.NiceTreeDecomposition) : ℕ :=
  cspCountNiceTree q hq sem F N.tree

/-- Satisfiability decision on a nice tree decomposition of `F.primalGraph`. -/
@[expose] def cspDecideNice (q : ℕ) (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    (F : CSP Rel V) (N : F.primalGraph.NiceTreeDecomposition) : Bool :=
  cspDecideNiceTree q hq sem F N.tree

theorem cspCountNice_eq_modelCount {q : ℕ} (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    {F : CSP Rel V} (N : F.primalGraph.NiceTreeDecomposition) :
    cspCountNice q hq sem F N =
      @CSP.modelCount _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩ sem F :=
  cspCountNiceTree_eq_modelCount hq sem N.localValid N.bag_root (fun v _ => N.exists_mem_bag v)
    (fun _ hc => F.exists_coversFinset_scope_of_mem N hc)

theorem cspDecideNice_eq_true_iff {q : ℕ} (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    {F : CSP Rel V} (N : F.primalGraph.NiceTreeDecomposition) :
    cspDecideNice q hq sem F N = true ↔ CSP.Satisfiable sem F :=
  cspDecideNiceTree_eq_true_iff hq sem N.localValid N.bag_root (fun v _ => N.exists_mem_bag v)
    (fun _ hc => F.exists_coversFinset_scope_of_mem N hc)

/-- Exact model count on a nice tree decomposition of `F.activePrimalGraph`. -/
@[expose] def cspCountActiveNice (q : ℕ) (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    (F : CSP Rel V) (N : F.activePrimalGraph.NiceTreeDecomposition) : ℕ :=
  cspCountNiceTree q hq sem F (CSP.liftActiveNiceTree N)

/-- Satisfiability decision on a nice tree decomposition of `F.activePrimalGraph`. -/
@[expose] def cspDecideActiveNice (q : ℕ) (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    (F : CSP Rel V) (N : F.activePrimalGraph.NiceTreeDecomposition) : Bool :=
  cspDecideNiceTree q hq sem F (CSP.liftActiveNiceTree N)

theorem cspCountActiveNice_eq_modelCount {q : ℕ} (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    {F : CSP Rel V} (N : F.activePrimalGraph.NiceTreeDecomposition) :
    cspCountActiveNice q hq sem F N =
      @CSP.modelCount _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩ sem F :=
  cspCountNiceTree_eq_modelCount hq sem (CSP.liftActiveNiceTree_localValid N)
    (CSP.liftActiveNiceTree_bag N) (CSP.liftActiveNiceTree_subtreeVerts N).ge
    (fun _ hc => CSP.liftActiveNiceTree_coversFinset N hc)

theorem cspDecideActiveNice_eq_true_iff {q : ℕ} (hq : 0 < q) (sem : Rel → List (Fin q) → Bool)
    {F : CSP Rel V} (N : F.activePrimalGraph.NiceTreeDecomposition) :
    cspDecideActiveNice q hq sem F N = true ↔ CSP.Satisfiable sem F :=
  cspDecideNiceTree_eq_true_iff hq sem (CSP.liftActiveNiceTree_localValid N)
    (CSP.liftActiveNiceTree_bag N) (CSP.liftActiveNiceTree_subtreeVerts N).ge
    (fun _ hc => CSP.liftActiveNiceTree_coversFinset N hc)

/-- Exact model count on a rooted tree decomposition of `F.primalGraph` via `toNiceTreePruned`. -/
@[expose] def cspCountRooted [LinearOrder V] (q : ℕ) (hq : 0 < q)
    (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V) {n : ℕ}
    (R : F.primalGraph.RootedTreeDecomposition n) : ℕ :=
  cspCountNice q hq sem F R.toNiceTreePruned

/-- Satisfiability decision on a rooted tree decomposition of `F.primalGraph` via
`toNiceTreePruned`. -/
@[expose] def cspDecideRooted [LinearOrder V] (q : ℕ) (hq : 0 < q)
    (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V) {n : ℕ}
    (R : F.primalGraph.RootedTreeDecomposition n) : Bool :=
  cspDecideNice q hq sem F R.toNiceTreePruned

theorem cspCountRooted_eq_modelCount [LinearOrder V] {q : ℕ} (hq : 0 < q)
    (sem : Rel → List (Fin q) → Bool) {F : CSP Rel V} {n : ℕ}
    (R : F.primalGraph.RootedTreeDecomposition n) :
    cspCountRooted q hq sem F R =
      @CSP.modelCount _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩ sem F :=
  cspCountNice_eq_modelCount hq sem R.toNiceTreePruned

theorem cspDecideRooted_eq_true_iff [LinearOrder V] {q : ℕ} (hq : 0 < q)
    (sem : Rel → List (Fin q) → Bool) {F : CSP Rel V} {n : ℕ}
    (R : F.primalGraph.RootedTreeDecomposition n) :
    cspDecideRooted q hq sem F R = true ↔ CSP.Satisfiable sem F :=
  cspDecideNice_eq_true_iff hq sem R.toNiceTreePruned

/-- Exact model count on a rooted tree decomposition of `F.activePrimalGraph` via
`toNiceTreePruned`. -/
@[expose] def cspCountActiveRooted [LinearOrder V] (q : ℕ) (hq : 0 < q)
    (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V) {n : ℕ}
    (R : F.activePrimalGraph.RootedTreeDecomposition n) : ℕ :=
  cspCountActiveNice q hq sem F R.toNiceTreePruned

/-- Satisfiability decision on a rooted tree decomposition of `F.activePrimalGraph` via
`toNiceTreePruned`. -/
@[expose] def cspDecideActiveRooted [LinearOrder V] (q : ℕ) (hq : 0 < q)
    (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V) {n : ℕ}
    (R : F.activePrimalGraph.RootedTreeDecomposition n) : Bool :=
  cspDecideActiveNice q hq sem F R.toNiceTreePruned

theorem cspCountActiveRooted_eq_modelCount [LinearOrder V] {q : ℕ} (hq : 0 < q)
    (sem : Rel → List (Fin q) → Bool) {F : CSP Rel V} {n : ℕ}
    (R : F.activePrimalGraph.RootedTreeDecomposition n) :
    cspCountActiveRooted q hq sem F R =
      @CSP.modelCount _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩ sem F :=
  cspCountActiveNice_eq_modelCount hq sem R.toNiceTreePruned

theorem cspDecideActiveRooted_eq_true_iff [LinearOrder V] {q : ℕ} (hq : 0 < q)
    (sem : Rel → List (Fin q) → Bool) {F : CSP Rel V} {n : ℕ}
    (R : F.activePrimalGraph.RootedTreeDecomposition n) :
    cspDecideActiveRooted q hq sem F R = true ↔ CSP.Satisfiable sem F :=
  cspDecideActiveNice_eq_true_iff hq sem R.toNiceTreePruned

end Wrappers

/-! ### Finite inhabited domain equivalence bridge -/

section DomainBridge

variable {Rel V D : Type*} [DecidableEq V] [Fintype D] [Inhabited D]

/-- Pull back constraint semantics across `e : D ≃ Fin q`. -/
@[expose] def semFin {q : ℕ} (sem : Rel → List D → Bool) (e : D ≃ Fin q) :
    Rel → List (Fin q) → Bool :=
  fun r xs => sem r (xs.map e.symm)

omit [DecidableEq V] [Fintype D] [Inhabited D] in
theorem eval_semFin {q : ℕ} (sem : Rel → List D → Bool) (e : D ≃ Fin q)
    (σ : V → Fin q) (F : CSP Rel V) :
    CSP.eval (semFin sem e) σ F = CSP.eval sem (fun v => e.symm (σ v)) F :=
  List.all_congr rfl fun _ => by simp [Constraint.eval, semFin, Function.comp_def]

omit [DecidableEq V] [Fintype D] [Inhabited D] in
theorem satisfiable_semFin_iff {q : ℕ} (sem : Rel → List D → Bool) (e : D ≃ Fin q)
    (F : CSP Rel V) :
    CSP.Satisfiable (semFin sem e) F ↔ CSP.Satisfiable sem F :=
  ⟨fun ⟨σ, hσ⟩ => ⟨fun v => e.symm (σ v), eval_semFin sem e σ F ▸ hσ⟩,
    fun ⟨τ, hτ⟩ => ⟨fun v => e (τ v), by simpa [eval_semFin] using hτ⟩⟩

theorem modelCount_semFin {q : ℕ} (hq : 0 < q) (sem : Rel → List D → Bool) (e : D ≃ Fin q)
    (F : CSP Rel V) :
    @CSP.modelCount _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩ (semFin sem e) F =
      CSP.modelCount sem F := by
  classical
  let _ : Inhabited (Fin q) := ⟨⟨0, hq⟩⟩
  refine Finset.card_equiv (Equiv.arrowCongr (Equiv.refl _) e.symm) fun σ => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_semFin]
  exact Iff.of_eq (congrArg (· = true)
    (CSP.eval_congr fun _ hv => by simp [List.mem_toFinset.2 hv]))

theorem cspCountNice_equiv (sem : Rel → List D → Bool) {F : CSP Rel V}
    (N : F.primalGraph.NiceTreeDecomposition) (e : D ≃ Fin (Fintype.card D)) :
    cspCountNice (Fintype.card D) Fintype.card_pos (semFin sem e) F N =
      CSP.modelCount sem F :=
  (cspCountNice_eq_modelCount Fintype.card_pos (semFin sem e) N).trans
    (modelCount_semFin Fintype.card_pos sem e F)

theorem cspDecideNice_equiv (sem : Rel → List D → Bool) {F : CSP Rel V}
    (N : F.primalGraph.NiceTreeDecomposition) (e : D ≃ Fin (Fintype.card D)) :
    cspDecideNice (Fintype.card D) Fintype.card_pos (semFin sem e) F N = true ↔
      CSP.Satisfiable sem F :=
  (cspDecideNice_eq_true_iff Fintype.card_pos (semFin sem e) N).trans
    (satisfiable_semFin_iff sem e F)

end DomainBridge

end Cslib.Algorithms.Lean.TreeDecomposition
