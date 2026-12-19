/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.Regular.DecisionDAG
public import CslibFrontier.Logics.Propositional.Resolution.Regular.Pyramid
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.NatLog
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Regular Resolution, Read-Once Decision DAGs, and Proof Complexity Separations

Use `Regular.DAG` for the proof representation, `Regular.DecisionDAG` for clause search
and `Regular.Pyramid` for the tree-like separation. This module imports all three and proves
the binary stone separation and the combined hierarchy.

The development treats **Regular Resolution** as a DAG-based refutation system in which no
root-to-leaf path resolves any propositional variable more than once, proves the exact size
equivalence with **Read-Once Decision DAGs** (Read-Once Branching Programs, ROBPs) solving the
falsified-clause search problem `Search(φ)`, and establishes the strict superpolynomial
(and quantitatively exponential) proof-complexity hierarchy

`Tree-Like Resolution ⊊ Regular Resolution ⊊ General Resolution`:

* **`Tree-Like ⊊ Regular`** (originally due to [Urquhart1995]): here mechanized via the
  XOR-pebbling pyramid space-vs-tree-size argument combining Ben-Sasson–Nordström and Klawe
  ([Nordstrom2013]; [Nordstrom2015Survey]; [BussNordstrom2021]; [Klawe1985];
  `le_clauseSpace_xorPebbling_pyramid` in `PebblingSpace.lean`) with Esteban–Torán's tree-size
  lower bound ([EstebanToran2001]; [Toran2004]; `CNF.Derivation.two_pow_le_size_add_one` in
  `TreeLikeSpace.lean`), giving regular size `≤ 13 * V + 5` and tree-like lower bound
  `2 ^ ((h - 5) / 4)` on `xorPebbling (pyramid h) (.top h)`.
* **`Regular ⊊ General`** (following the stone-formula paradigm of Alekhnovich, Johannsen,
  Pitassi, and Urquhart [AlekhnovichJohannsenPitassiUrquhart2007]): here formalized using
  a concrete variant `binaryStoneCNF` on `XorDagVertex r` (`xorPreds`, `xorSink`) with binary
  stone-index variables `StoneVar` (in place of unary vertex-stone indicators
  `P_{v,j}` and "some stone on every vertex" clauses), bespoke XOR-grid-tree DAGs `xorPreds r`
  (in place of pebbling-hard graphs), `2 ^ stoneBits r ≥ 256 * (N + 2) ^ 4` stones, general
  Resolution upper bound `8 * V ^ 4`, and an original regular Resolution lower bound
  `2 ^ (2 ^ (r - 7))` (`2 ^ Θ̃(V ^ (1 / 8))`).

## Main definitions

* `Cslib.Logic.PL.DAGStep`, `Cslib.Logic.PL.CNF.ResolutionDAG`: explicit DAG-indexed Resolution
  refutations where step `i` derives an axiom clause or resolves two earlier steps `< i`.
* `Cslib.Logic.PL.CNF.ResolutionDAG.IsRegular`, `Cslib.Logic.PL.CNF.RegularRefutableInSize`:
  Regular Resolution refutations (no path from `root` to an axiom resolves any variable twice).
* `Cslib.Logic.PL.DecisionStep`, `Cslib.Logic.PL.DecisionDAG`,
  `Cslib.Logic.PL.DecisionDAG.IsReadOnce`, `Cslib.Logic.PL.DecisionDAG.FindsFalsifiedClause`:
  decision DAGs and read-once search DAGs solving `Search(φ)`.
* `Cslib.Logic.PL.XorDagVertex`, `Cslib.Logic.PL.xorPreds`, `Cslib.Logic.PL.xorSink`,
  `Cslib.Logic.PL.stoneBits`, `Cslib.Logic.PL.StoneVar`, `Cslib.Logic.PL.stoneNeq`,
  `Cslib.Logic.PL.stoneSourceClause`, `Cslib.Logic.PL.stoneInternalClause`,
  `Cslib.Logic.PL.stoneSinkClause`, `Cslib.Logic.PL.binaryStoneCNF`: the XOR-grid-tree DAG and
  its binary Stone CNF formula family.

## Main results

* `Cslib.Logic.PL.CNF.ResolutionDAG.isRegular_of_decreasing`: rank-decreasing DAGs are regular.
* `Cslib.Logic.PL.CNF.RegularRefutableInSize.refutableInSize`: `Regular ⊆ General` in size.
* `Cslib.Logic.PL.CNF.refutableInSize_iff_exists_resolutionDAG`: exact size equivalence between
  `CNF.RefutableInSize` and `ResolutionDAG`.
* `Cslib.Logic.PL.CNF.regularRefutableInSize_iff_exists_readOnce_decisionDAG`: exact size
  equivalence between Regular Resolution refutations and Read-Once Decision DAGs for `Search(φ)`.
* `Cslib.Logic.PL.CNF.Derivation.exists_regularRefutableInSize`: `Tree-Like ⊆ Regular` in size.
* `Cslib.Logic.PL.treeLike_ssubset_regular`: strict superpolynomial separation
  `Tree-Like ⊊ Regular` via XOR-pebbling formulas on pyramids (quantitative `2 ^ ((h - 5) / 4)`
  lower bound in `two_pow_le_size_add_one_xorPebbling_pyramid`).
* `Cslib.Logic.PL.mem_binaryStoneCNF_iff`, `Cslib.Logic.PL.binaryStoneCNF_length_le`,
  `Cslib.Logic.PL.length_le_of_mem_binaryStoneCNF`,
  `Cslib.Logic.PL.refutableInSize_binaryStoneCNF_of_height`,
  `Cslib.Logic.PL.refutableInSize_binaryStoneCNF_xorDag`: membership, clause-count/width bounds,
  and `8 * V ^ 4` General Resolution upper bound on `binaryStoneCNF`.
* `Cslib.Logic.PL.two_pow_le_size_decisionDAG_binaryStoneCNF`,
  `Cslib.Logic.PL.two_pow_le_regularRefutableInSize_binaryStoneCNF`: `2 ^ 2 ^ (r - 7)` Regular
  Resolution lower bound on `binaryStoneCNF`.
* `Cslib.Logic.PL.regular_ssubset_general`: strict superpolynomial separation
  `Regular ⊊ General` (quantitative `2 ^ (2 ^ (r - 7))` lower bound in
  `two_pow_le_regularRefutableInSize_binaryStoneCNF`).
* `Cslib.Logic.PL.resolution_hierarchy`: combined Resolution hierarchy summary
  `Tree-Like ⊆ Regular ⊆ General` with both strict superpolynomial separations.
-/

public section

namespace Cslib.Logic.PL

open scoped Finset

/-! ### 5. `Regular ⊊ General` via XOR-DAG binary stone formulas -/

section RegularVsGeneral

private theorem eq_of_forall_testBit_lt {a b q : ℕ} (ha : a < 2 ^ q) (hb : b < 2 ^ q)
    (h : ∀ j : Fin q, a.testBit j.val = b.testBit j.val) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < q
  · exact h ⟨i, hi⟩
  · have hpow : 2 ^ q ≤ 2 ^ i := Nat.pow_le_pow_right two_pos (not_lt.1 hi)
    rw [Nat.testBit_eq_false_of_lt (ha.trans_le hpow),
      Nat.testBit_eq_false_of_lt (hb.trans_le hpow)]

/-- Vertices of the XOR-grid-tree DAG of parameter `r`: a grid of `2 ^ (r - 2) * r + 1` layers of
width `2 ^ r`, topped by a complete binary tree of depth `r` whose leaves attach to the top grid
layer. -/
inductive XorDagVertex (r : ℕ) where
  | grid (l : Fin (2 ^ (r - 2) * r + 1)) (x : Fin (2 ^ r))
  | tree (d : Fin r) (i : Fin (2 ^ d.val))
  deriving DecidableEq, Repr

instance (r : ℕ) : Fintype (XorDagVertex r) :=
  Fintype.ofEquiv
    ((Fin (2 ^ (r - 2) * r + 1) × Fin (2 ^ r)) ⊕ (Σ d : Fin r, Fin (2 ^ d.val)))
    { toFun := fun
        | .inl (l, x) => .grid l x
        | .inr ⟨d, i⟩ => .tree d i
      invFun := fun
        | .grid l x => .inl (l, x)
        | .tree d i => .inr ⟨d, i⟩
      left_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl
      right_inv := fun v => by cases v <;> rfl }

theorem card_xorDagVertex (r : ℕ) :
    Fintype.card (XorDagVertex r) = (2 ^ (r - 2) * r + 1) * 2 ^ r + (2 ^ r - 1) := by
  let e : XorDagVertex r ≃
      (Fin (2 ^ (r - 2) * r + 1) × Fin (2 ^ r)) ⊕ (Σ d : Fin r, Fin (2 ^ d.val)) :=
    { toFun := fun
        | .grid l x => .inl (l, x)
        | .tree d i => .inr ⟨d, i⟩
      invFun := fun
        | .inl (l, x) => .grid l x
        | .inr ⟨d, i⟩ => .tree d i
      left_inv := fun v => by cases v <;> rfl
      right_inv := by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma]
  simp only [Fintype.card_fin, Nat.sum_fin_two_pow]

/-- Unique sink of `XorDagVertex r` (`tree 0 0`) for `r > 0`. -/
@[expose] def xorSink (r : ℕ) (hr : 0 < r) : XorDagVertex r :=
  .tree ⟨0, hr⟩ ⟨0, by simp only [pow_zero, Nat.zero_lt_one]⟩

/-- Predecessor pair in the XOR-grid-tree DAG (`none` at grid layer `0` sources). -/
@[expose] def xorPreds (r : ℕ) : XorDagVertex r → Option (XorDagVertex r × XorDagVertex r)
  | .grid ⟨0, _⟩ _ => none
  | .grid ⟨k + 1, hk⟩ x =>
      have hr : 0 < r := by
        rcases r with _ | r
        · simp only [mul_zero, Nat.zero_add] at hk; omega
        · exact Nat.succ_pos r
      let u₁ : XorDagVertex r := .grid ⟨k, by omega⟩ x
      let bit := k % r
      have hbit_lt : 2 ^ bit < 2 ^ r := Nat.pow_lt_pow_right one_lt_two (Nat.mod_lt k hr)
      let u₂ : XorDagVertex r :=
        .grid ⟨k, by omega⟩ ⟨x.val ^^^ 2 ^ bit, Nat.xor_lt_two_pow x.isLt hbit_lt⟩
      some (u₁, u₂)
  | .tree ⟨d, hd⟩ ⟨i, hi⟩ =>
      have hi' : i < 2 ^ d := hi
      if hd1 : d + 1 < r then
        have hlt : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
        some (.tree ⟨d + 1, hd1⟩ ⟨2 * i, by dsimp only; rw [hlt]; omega⟩,
              .tree ⟨d + 1, hd1⟩ ⟨2 * i + 1, by dsimp only; rw [hlt]; omega⟩)
      else
        have hpow : 2 ^ r = 2 * 2 ^ d := by
          have : r = d + 1 := by omega
          rw [this, pow_succ, mul_comm]
        some (.grid ⟨2 ^ (r - 2) * r, Nat.lt_succ_self _⟩ ⟨2 * i, by rw [hpow]; omega⟩,
              .grid ⟨2 ^ (r - 2) * r, Nat.lt_succ_self _⟩ ⟨2 * i + 1, by rw [hpow]; omega⟩)

private def xorHeight {r : ℕ} : XorDagVertex r → ℕ
  | .grid l _ => l.val
  | .tree d _ => 2 ^ (r - 2) * r + (r - d.val)

private theorem xorPreds_height {r : ℕ} {v u₁ u₂ : XorDagVertex r}
    (h : xorPreds r v = some (u₁, u₂)) :
    xorHeight u₁ < xorHeight v ∧ xorHeight u₂ < xorHeight v := by
  cases v with
  | grid l x =>
    rcases l with ⟨_ | k, hk⟩
    · simp only [xorPreds] at h
      cases h
    · simp only [xorPreds, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [xorHeight]
      omega
  | tree d i =>
    rcases d with ⟨d, hd⟩
    rcases i with ⟨i, hi⟩
    by_cases hd1 : d + 1 < r
    · rw [xorPreds] at h
      simp only [hd1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [xorHeight]
      omega
    · rw [xorPreds] at h
      simp only [hd1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [xorHeight]
      omega

/-- Stone-bit width `q = 4 * ⌈log₂ (N + 2)⌉ + 8`, ensuring `2 ^ q ≥ 256 * (N + 2) ^ 4`. -/
@[expose] def stoneBits (r : ℕ) : ℕ :=
  4 * Nat.clog 2 (Fintype.card (XorDagVertex r) + 2) + 8

/-- Variables of the binary Stone principle over vertex type `V` with `2 ^ q` stones:
`.inl (v, j)` encodes bit `j` of the stone on vertex `v`; `.inr s` says stone `s` is red. -/
abbrev StoneVar (V : Type*) (q : ℕ) : Type _ :=
  (V × Fin q) ⊕ Fin (2 ^ q)

/-- Disjunction forcing the stone on `v` not to equal `s`. -/
@[expose] def stoneNeq {V : Type*} (q : ℕ) (v : V) (s : Fin (2 ^ q)) : Clause (StoneVar V q) :=
  List.ofFn fun j : Fin q => (.inl (v, j), !(s.val.testBit j.val))

/-- Source clause `b_v = s → r_s`. -/
@[expose] def stoneSourceClause {V : Type*} (q : ℕ) (v : V) (s : Fin (2 ^ q)) :
    Clause (StoneVar V q) :=
  stoneNeq q v s ++ [(.inr s, true)]

/-- Internal propagation clause
`b_v = s₃ ∧ b_{u₁} = s₁ ∧ b_{u₂} = s₂ ∧ r_{s₁} ∧ r_{s₂} → r_{s₃}`. -/
@[expose] def stoneInternalClause {V : Type*} (q : ℕ) (v u₁ u₂ : V) (s₃ s₁ s₂ : Fin (2 ^ q)) :
    Clause (StoneVar V q) :=
  stoneNeq q v s₃ ++ stoneNeq q u₁ s₁ ++ stoneNeq q u₂ s₂ ++
    [(.inr s₁, false), (.inr s₂, false), (.inr s₃, true)]

/-- Sink clause `b_t = s → ¬ r_s`. -/
@[expose] def stoneSinkClause {V : Type*} (q : ℕ) (t : V) (s : Fin (2 ^ q)) :
    Clause (StoneVar V q) :=
  stoneNeq q t s ++ [(.inr s, false)]

/-- The binary Stone CNF formula for a DAG `(preds, sink)` with `2 ^ q` stones. -/
@[expose] noncomputable def binaryStoneCNF {V : Type*} [Fintype V]
    (preds : V → Option (V × V)) (sink : V) (q : ℕ) : CNF (StoneVar V q) :=
  let verts := (Finset.univ : Finset V).toList
  let stones := List.finRange (2 ^ q)
  let sourceClauses :=
    (verts.filter fun v => (preds v).isNone).flatMap fun v =>
      stones.map fun s => stoneSourceClause q v s
  let internalClauses :=
    verts.flatMap fun v =>
      match preds v with
      | none => []
      | some (u₁, u₂) =>
        stones.flatMap fun s₃ =>
          stones.flatMap fun s₁ =>
            stones.map fun s₂ => stoneInternalClause q v u₁ u₂ s₃ s₁ s₂
  let sinkClauses := stones.map fun s => stoneSinkClause q sink s
  sourceClauses ++ internalClauses ++ sinkClauses

/-- Every source vertex yields `stoneSourceClause q v s` in `binaryStoneCNF`. -/
theorem stoneSourceClause_mem_binaryStoneCNF {V : Type*} [Fintype V]
    {preds : V → Option (V × V)} {sink : V} {q : ℕ} {v : V} (hv : preds v = none)
    (s : Fin (2 ^ q)) : stoneSourceClause q v s ∈ binaryStoneCNF preds sink q := by
  simp only [binaryStoneCNF, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, List.mem_finRange, true_and]
  left; left
  exact ⟨v, hv ▸ rfl, s, rfl⟩

/-- Every internal vertex yields `stoneInternalClause q v u₁ u₂ s₃ s₁ s₂` in `binaryStoneCNF`. -/
theorem stoneInternalClause_mem_binaryStoneCNF {V : Type*} [Fintype V]
    {preds : V → Option (V × V)} {sink : V} {q : ℕ} {v u₁ u₂ : V}
    (hv : preds v = some (u₁, u₂)) (s₃ s₁ s₂ : Fin (2 ^ q)) :
    stoneInternalClause q v u₁ u₂ s₃ s₁ s₂ ∈ binaryStoneCNF preds sink q := by
  simp only [binaryStoneCNF, List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, List.mem_finRange, true_and]
  left; right
  refine ⟨v, ?_⟩
  rw [hv]
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨s₃, s₁, s₂, rfl⟩

/-- Every stone yields `stoneSinkClause q sink s` in `binaryStoneCNF`. -/
theorem stoneSinkClause_mem_binaryStoneCNF {V : Type*} [Fintype V]
    (preds : V → Option (V × V)) (sink : V) (q : ℕ) (s : Fin (2 ^ q)) :
    stoneSinkClause q sink s ∈ binaryStoneCNF preds sink q := by
  simp only [binaryStoneCNF, List.mem_append, List.mem_map, List.mem_finRange, true_and]
  right
  exact ⟨s, rfl⟩

/-- Complete clause-membership characterization for `binaryStoneCNF`. -/
theorem mem_binaryStoneCNF_iff {V : Type*} [Fintype V] {preds : V → Option (V × V)}
    {sink : V} {q : ℕ} {c : Clause (StoneVar V q)} :
    c ∈ binaryStoneCNF preds sink q ↔
      (∃ v, preds v = none ∧ ∃ s : Fin (2 ^ q), c = stoneSourceClause q v s) ∨
      (∃ v u₁ u₂, preds v = some (u₁, u₂) ∧
        ∃ s₃ s₁ s₂ : Fin (2 ^ q), c = stoneInternalClause q v u₁ u₂ s₃ s₁ s₂) ∨
      (∃ s : Fin (2 ^ q), c = stoneSinkClause q sink s) := by
  simp only [binaryStoneCNF, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, List.mem_finRange, true_and]
  constructor
  · rintro ((⟨v, hv, s, rfl⟩ | ⟨v, hv⟩) | ⟨s, rfl⟩)
    · exact Or.inl ⟨v, by simpa using hv, s, rfl⟩
    · cases hpv : preds v with
      | none => simp [hpv] at hv
      | some p =>
        rcases p with ⟨u₁, u₂⟩
        simp only [hpv, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hv
        rcases hv with ⟨s₃, s₁, s₂, rfl⟩
        exact Or.inr (Or.inl ⟨v, u₁, u₂, hpv, s₃, s₁, s₂, rfl⟩)
    · exact Or.inr (Or.inr ⟨s, rfl⟩)
  · rintro (⟨v, hv, s, rfl⟩ | ⟨v, u₁, u₂, hpv, s₃, s₁, s₂, rfl⟩ | ⟨s, rfl⟩)
    · exact Or.inl (Or.inl ⟨v, by simp [hv], s, rfl⟩)
    · exact Or.inl (Or.inr ⟨v, by simp [hpv]⟩)
    · exact Or.inr ⟨s, rfl⟩

/-- Every clause of `binaryStoneCNF preds sink q` has length (and hence width) at most
`3 * q + 3`. -/
theorem length_le_of_mem_binaryStoneCNF {V : Type*} [Fintype V]
    {preds : V → Option (V × V)} {sink : V} {q : ℕ} {c : Clause (StoneVar V q)}
    (hc : c ∈ binaryStoneCNF preds sink q) : c.length ≤ 3 * q + 3 := by
  rcases mem_binaryStoneCNF_iff.1 hc with
    ⟨v, _, s, rfl⟩ | ⟨v, u₁, u₂, _, s₃, s₁, s₂, rfl⟩ | ⟨s, rfl⟩
  · simp [stoneSourceClause, stoneNeq]; omega
  · simp [stoneInternalClause, stoneNeq]; omega
  · simp [stoneSinkClause, stoneNeq]; omega

/-- Polynomial clause-count upper bound on `binaryStoneCNF`: at most
`#V * 2 ^ q + #V * (2 ^ q) ^ 3 + 2 ^ q` clauses. -/
theorem binaryStoneCNF_length_le {V : Type*} [Fintype V]
    (preds : V → Option (V × V)) (sink : V) (q : ℕ) :
    (binaryStoneCNF preds sink q).length ≤
      Fintype.card V * 2 ^ q + Fintype.card V * (2 ^ q) ^ 3 + 2 ^ q := by
  unfold binaryStoneCNF
  simp only [List.length_append]
  have hverts : ((Finset.univ : Finset V).toList).length = Fintype.card V :=
    Finset.length_toList _
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (by simp)
  · refine (List.length_flatMap_le (k := 2 ^ q) fun _ _ => by simp).trans ?_
    exact (Nat.mul_le_mul_right _ (List.length_filter_le _ _)).trans_eq (by rw [hverts])
  · refine (List.length_flatMap_le (k := (2 ^ q) ^ 3) fun v _ => ?_).trans (by rw [hverts])
    cases hpv : preds v with
    | none => simp
    | some p =>
      rcases p with ⟨u₁, u₂⟩
      refine (List.length_flatMap_le (k := (2 ^ q) ^ 2) fun _ _ => ?_).trans ?_
      · exact (List.length_flatMap_le (k := 2 ^ q) fun _ _ => by simp).trans (by simp [sq])
      · simp only [List.length_finRange]; ring_nf; exact le_rfl

/-- The stone-assignment negation clause `stoneNeq q v s` is falsified iff `v` carries stone `s`
in binary. -/
theorem stoneNeq_eval_false_iff {V : Type*} {q : ℕ} {v : V} {s : Fin (2 ^ q)}
    {σ : StoneVar V q → Bool} :
    (stoneNeq q v s).eval σ = false ↔ ∀ j : Fin q, σ (.inl (v, j)) = s.val.testBit j.val := by
  rw [Clause.eval_eq_false_iff]
  simp only [stoneNeq, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, Bool.not_not]

private theorem hypercube_collapse_isProof
    {W : Type*} [DecidableEq W] {φ : CNF W}
    (base : Clause W) (var : ℕ → W) (k : ℕ) :
    ∀ (ls : List (Clause W)), φ.IsProof ls →
      (∀ s : Fin (2 ^ k), ∃ c ∈ ls, ∀ l ∈ c,
        l ∈ base ∨ ∃ j : Fin k, l = (var j.val, !(s.val.testBit j.val))) →
      ∃ ls', φ.IsProof (ls' ++ ls) ∧ ls'.length + 1 ≤ 2 ^ k ∧
        ∃ c ∈ ls' ++ ls, ∀ l ∈ c, l ∈ base := by
  induction k generalizing base with
  | zero =>
    intro ls hls hcov
    obtain ⟨c, hc, hcb⟩ := hcov ⟨0, Nat.one_pos⟩
    refine ⟨[], hls, by simp only [List.length_nil, Nat.zero_add, pow_zero, le_refl],
      c, hc, fun l hl => ?_⟩
    rcases hcb l hl with h | ⟨j, _⟩
    · exact h
    · exact Fin.elim0 j
  | succ k ih =>
    intro ls hls hcov
    have hkpow : 2 ^ k < 2 ^ (k + 1) :=
      Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k)
    have hcov₀ : ∀ s : Fin (2 ^ k), ∃ c ∈ ls, ∀ l ∈ c,
        l ∈ (var k, true) :: base ∨ ∃ j : Fin k, l = (var j.val, !(s.val.testBit j.val)) := by
      intro s
      let s' : Fin (2 ^ (k + 1)) := ⟨s.val, Nat.lt_trans s.isLt hkpow⟩
      obtain ⟨c, hc, hcb⟩ := hcov s'
      refine ⟨c, hc, fun l hl => ?_⟩
      rcases hcb l hl with hb | ⟨⟨j, hj⟩, rfl⟩
      · exact Or.inl (List.mem_cons_of_mem _ hb)
      · by_cases hjk : j = k
        · subst hjk
          refine Or.inl (List.mem_cons.2 (Or.inl ?_))
          simp [s', Nat.testBit_eq_false_of_lt s.isLt]
        · exact Or.inr ⟨⟨j, by omega⟩, by simp [s']⟩
    obtain ⟨ls₀, hls₀, hlen₀, c₀, hc₀, hc₀b⟩ := ih ((var k, true) :: base) ls hls hcov₀
    by_cases hc₀_var : (var k, true) ∈ c₀
    · have hcov₁ : ∀ s : Fin (2 ^ k), ∃ c ∈ ls₀ ++ ls, ∀ l ∈ c,
          l ∈ (var k, false) :: base ∨ ∃ j : Fin k, l = (var j.val, !(s.val.testBit j.val)) := by
        intro s
        let s' : Fin (2 ^ (k + 1)) :=
          ⟨s.val ^^^ 2 ^ k, Nat.xor_lt_two_pow (Nat.lt_trans s.isLt hkpow) hkpow⟩
        obtain ⟨c, hc, hcb⟩ := hcov s'
        refine ⟨c, List.mem_append_right _ hc, fun l hl => ?_⟩
        rcases hcb l hl with hb | ⟨⟨j, hj⟩, rfl⟩
        · exact Or.inl (List.mem_cons_of_mem _ hb)
        · by_cases hjk : j = k
          · subst hjk
            refine Or.inl (List.mem_cons.2 (Or.inl ?_))
            simp only [s', Nat.testBit_xor, Nat.testBit_two_pow, decide_true,
              Nat.testBit_eq_false_of_lt s.isLt, Bool.false_xor, Bool.not_true]
          · refine Or.inr ⟨⟨j, by omega⟩, ?_⟩
            have hne : ¬ (k = j) := Ne.symm hjk
            simp only [s', Nat.testBit_xor, Nat.testBit_two_pow, hne, decide_false,
              Bool.xor_false]
      obtain ⟨ls₁, hls₁, hlen₁, c₁, hc₁, hc₁b⟩ :=
        ih ((var k, false) :: base) (ls₀ ++ ls) hls₀ hcov₁
      by_cases hc₁_var : (var k, false) ∈ c₁
      · refine ⟨c₀.resolvent c₁ (var k) :: (ls₁ ++ ls₀), ?_, ?_,
          c₀.resolvent c₁ (var k), List.mem_cons_self, fun l hl => ?_⟩
        · simpa only [List.cons_append, List.append_assoc] using
            hls₁.resolvent (var k) (List.mem_append_right _ hc₀) hc₁ hc₀_var hc₁_var
        · simp only [List.length_cons, List.length_append, pow_succ, mul_two]
          omega
        · rcases Clause.mem_resolvent.1 hl with ⟨hl₀, hne⟩ | ⟨hl₁, hne⟩
          · rcases List.mem_cons.1 (hc₀b l hl₀) with h | h
            · exact absurd h hne
            · exact h
          · rcases List.mem_cons.1 (hc₁b l hl₁) with h | h
            · exact absurd h hne
            · exact h
      · refine ⟨ls₁ ++ ls₀, by simpa only [List.append_assoc] using hls₁, ?_,
          c₁, by simpa only [List.append_assoc] using hc₁, fun l hl => ?_⟩
        · simp only [List.length_append, pow_succ, mul_two]
          omega
        · rcases List.mem_cons.1 (hc₁b l hl) with rfl | h
          · exact absurd hl hc₁_var
          · exact h
    · refine ⟨ls₀, hls₀, by simp only [pow_succ, mul_two]; omega, c₀, hc₀, fun l hl => ?_⟩
      rcases List.mem_cons.1 (hc₀b l hl) with rfl | h
      · exact absurd hl hc₀_var
      · exact h

private theorem isProof_extend_forall {W α : Type*} [DecidableEq W] {φ : CNF W}
    (P : α → Clause W → Prop) (k : ℕ) {ls₀ : List (Clause W)} (hls₀ : φ.IsProof ls₀)
    (hstep : ∀ (a : α) (ls' : List (Clause W)), φ.IsProof (ls' ++ ls₀) →
      ∃ ls'', φ.IsProof (ls'' ++ (ls' ++ ls₀)) ∧ ls''.length ≤ k ∧
        ∃ c ∈ ls'' ++ (ls' ++ ls₀), P a c)
    (xs : List α) :
    ∃ ls', φ.IsProof (ls' ++ ls₀) ∧ ls'.length ≤ xs.length * k ∧
      ∀ a ∈ xs, ∃ c ∈ ls' ++ ls₀, P a c := by
  induction xs with
  | nil =>
    exact ⟨[], hls₀, by simp only [List.length_nil, zero_mul, le_refl],
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons a rest ih =>
    obtain ⟨ls_r, hls_r, hlen_r, hcov_r⟩ := ih
    obtain ⟨ls_s, hls_s, hlen_s, c, hc, hcb⟩ := hstep a ls_r hls_r
    refine ⟨ls_s ++ ls_r, by simpa only [List.append_assoc] using hls_s, ?_, fun a' ha' => ?_⟩
    · calc (ls_s ++ ls_r).length = ls_s.length + ls_r.length := List.length_append
        _ ≤ k + rest.length * k := Nat.add_le_add hlen_s hlen_r
        _ = (a :: rest).length * k := by simp only [List.length_cons]; ring
    · rcases List.mem_cons.1 ha' with rfl | ha'
      · exact ⟨c, by simpa only [List.append_assoc] using hc, hcb⟩
      · obtain ⟨c', hc', hcb'⟩ := hcov_r a' ha'
        exact ⟨c', by simpa only [List.append_assoc] using List.mem_append_right _ hc', hcb'⟩

private theorem derive_internal_pairs
    {V : Type*} [Fintype V] [DecidableEq V]
    (preds : V → Option (V × V)) (sink : V) (q : ℕ)
    {v u₁ u₂ : V} (hv : preds v = some (u₁, u₂)) (s₃ : Fin (2 ^ q))
    {ls : List (Clause (StoneVar V q))} (hls : (binaryStoneCNF preds sink q).IsProof ls)
    (hu₁ : ∀ s₁, ∃ c ∈ ls, ∀ l ∈ c, l ∈ stoneNeq q u₁ s₁ ∨ l = (.inr s₁, true))
    (hu₂ : ∀ s₂, ∃ c ∈ ls, ∀ l ∈ c, l ∈ stoneNeq q u₂ s₂ ∨ l = (.inr s₂, true)) :
    ∀ pairs : List (Fin (2 ^ q) × Fin (2 ^ q)),
      ∃ ls', (binaryStoneCNF preds sink q).IsProof (ls' ++ ls) ∧
        ls'.length ≤ 3 * pairs.length ∧
        ∀ p ∈ pairs, ∃ c ∈ ls' ++ ls, ∀ l ∈ c,
          l ∈ stoneNeq q v s₃ ++ [(.inr s₃, true)] ++ stoneNeq q u₁ p.1 ++ stoneNeq q u₂ p.2 := by
  intro pairs
  obtain ⟨ls', hls', hlen', hcov'⟩ := isProof_extend_forall
    (fun (p : Fin (2 ^ q) × Fin (2 ^ q)) c => ∀ l ∈ c,
      l ∈ stoneNeq q v s₃ ++ [(.inr s₃, true)] ++ stoneNeq q u₁ p.1 ++ stoneNeq q u₂ p.2)
    3 hls (fun ⟨s₁, s₂⟩ ls_r hls_r => by
      obtain ⟨c₁, hc₁, hc₁b⟩ := hu₁ s₁
      by_cases h1 : (.inr s₁, true) ∈ c₁
      · obtain ⟨c₂, hc₂, hc₂b⟩ := hu₂ s₂
        by_cases h2 : (.inr s₂, true) ∈ c₂
        · let ax := stoneInternalClause q v u₁ u₂ s₃ s₁ s₂
          have hax : ax ∈ binaryStoneCNF preds sink q :=
            stoneInternalClause_mem_binaryStoneCNF hv s₃ s₁ s₂
          have hmem_s2 : (.inr s₂, false) ∈ ax := by
            simp [ax, stoneInternalClause]
          let d₁ := c₂.resolvent ax (.inr s₂)
          have hls_ax : (binaryStoneCNF preds sink q).IsProof (ax :: (ls_r ++ ls)) :=
            hls_r.mem hax
          have hls_d₁ : (binaryStoneCNF preds sink q).IsProof (d₁ :: ax :: (ls_r ++ ls)) :=
            hls_ax.resolvent (.inr s₂)
              (List.mem_cons_of_mem _ (List.mem_append_right _ hc₂)) List.mem_cons_self h2 hmem_s2
          have hd₁_bound : ∀ l ∈ d₁,
              (l ∈ stoneNeq q v s₃ ∨ l = (.inr s₃, true) ∨
                l ∈ stoneNeq q u₁ s₁ ∨ l ∈ stoneNeq q u₂ s₂) ∨
              (l = (.inr s₁, false) ∧ s₁ ≠ s₂) := by
            intro l hl
            rcases Clause.mem_resolvent.1 hl with ⟨hl₂, hne⟩ | ⟨hla, hne⟩
            · rcases hc₂b l hl₂ with hl₂ | rfl
              · exact Or.inl (by simp [hl₂])
              · exact absurd rfl hne
            · simp only [ax, stoneInternalClause, List.mem_append, List.mem_cons,
                List.not_mem_nil, or_false] at hla
              rcases hla with ((h | h) | h) | (h | h | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
              · exact Or.inr ⟨h, fun heq => hne (h.trans (by subst heq; rfl))⟩
              · exact absurd h hne
              · exact Or.inl (Or.inr (Or.inl h))
          by_cases hs12 : s₁ = s₂
          · refine ⟨[d₁, ax], hls_d₁, by simp only [List.length_cons, List.length_nil]; omega,
              d₁, List.mem_cons_self, fun l hl =>
                (hd₁_bound l hl).elim (fun h => by simpa [List.mem_append, List.mem_cons] using h)
                  (fun h => absurd hs12 h.2)⟩
          · have hmem_s1 : (.inr s₁, false) ∈ d₁ := by
              refine Clause.mem_resolvent.2 (Or.inr ⟨?_, fun heq =>
                hs12 (Sum.inr.inj (Prod.mk.inj heq).1)⟩)
              simp only [ax, stoneInternalClause, List.mem_append, List.mem_cons, true_or, or_true]
            let d₂ := c₁.resolvent d₁ (.inr s₁)
            have hls_d₂ : (binaryStoneCNF preds sink q).IsProof (d₂ :: d₁ :: ax :: (ls_r ++ ls)) :=
              hls_d₁.resolvent (.inr s₁)
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hc₁)))
                List.mem_cons_self h1 hmem_s1
            refine ⟨[d₂, d₁, ax], hls_d₂, by simp only [List.length_cons, List.length_nil]; omega,
              d₂, List.mem_cons_self, fun l hl => ?_⟩
            rcases Clause.mem_resolvent.1 hl with ⟨hl₁, hne₁⟩ | ⟨hld, hne₁⟩
            · exact (hc₁b l hl₁).elim (fun h => by simp [h]) (fun h => absurd h hne₁)
            · exact (hd₁_bound l hld).elim
                (fun h => by simpa [List.mem_append, List.mem_cons] using h)
                (fun h => absurd h.1 hne₁)
        · exact ⟨[], hls_r, Nat.zero_le _, c₂, List.mem_append_right ls_r hc₂, fun l hl =>
            (hc₂b l hl).elim (fun h' => by simp [h']) (fun h' => absurd (h' ▸ hl) h2)⟩
      · exact ⟨[], hls_r, Nat.zero_le _, c₁, List.mem_append_right ls_r hc₁, fun l hl =>
          (hc₁b l hl).elim (fun h' => by simp [h']) (fun h' => absurd (h' ▸ hl) h1)⟩) pairs
  exact ⟨ls', hls', by simpa only [Nat.mul_comm] using hlen', hcov'⟩

private theorem derive_internal_one_stone
    {V : Type*} [Fintype V] [DecidableEq V]
    (preds : V → Option (V × V)) (sink : V) (q : ℕ)
    {v u₁ u₂ : V} (hv : preds v = some (u₁, u₂)) (s₃ : Fin (2 ^ q))
    {ls : List (Clause (StoneVar V q))} (hls : (binaryStoneCNF preds sink q).IsProof ls)
    (hu₁ : ∀ s₁, ∃ c ∈ ls, ∀ l ∈ c, l ∈ stoneNeq q u₁ s₁ ∨ l = (.inr s₁, true))
    (hu₂ : ∀ s₂, ∃ c ∈ ls, ∀ l ∈ c, l ∈ stoneNeq q u₂ s₂ ∨ l = (.inr s₂, true)) :
    ∃ ls', (binaryStoneCNF preds sink q).IsProof (ls' ++ ls) ∧
      ls'.length ≤ 5 * (2 ^ q) ^ 2 ∧
      ∃ c ∈ ls' ++ ls, ∀ l ∈ c, l ∈ stoneNeq q v s₃ ∨ l = (.inr s₃, true) := by
  let allS := List.finRange (2 ^ q)
  let pairs := allS.flatMap fun s₁ => allS.map fun s₂ => (s₁, s₂)
  obtain ⟨ls₀, hls₀, hlen₀, hcov₀⟩ :=
    derive_internal_pairs preds sink q hv s₃ hls hu₁ hu₂ pairs
  have hlen_mul : ∀ (xs ys : List (Fin (2 ^ q))),
      (xs.flatMap fun s₁ => ys.map fun s₂ => (s₁, s₂)).length = xs.length * ys.length := by
    intro xs ys
    induction xs with
    | nil => simp only [List.flatMap_nil, List.length_nil, zero_mul]
    | cons _ xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
      rw [Nat.succ_mul, add_comm]
  have hlen_prod : pairs.length = (2 ^ q) ^ 2 := by
    simp only [pairs, hlen_mul, allS, List.length_finRange, sq]
  rw [hlen_prod] at hlen₀
  let varU₂ : ℕ → StoneVar V q := fun j =>
    if hj : j < q then .inl (u₂, ⟨j, hj⟩) else .inr s₃
  let varU₁ : ℕ → StoneVar V q := fun j =>
    if hj : j < q then .inl (u₁, ⟨j, hj⟩) else .inr s₃
  obtain ⟨ls₁, hls₁, hlen₁, hcov₁⟩ := isProof_extend_forall
    (fun s₁ c => ∀ l ∈ c, l ∈ stoneNeq q v s₃ ++ [(.inr s₃, true)] ++ stoneNeq q u₁ s₁)
    (2 ^ q) hls₀ (fun s₁ ls_r hls_r => by
      have hcov_s₂ : ∀ s₂ : Fin (2 ^ q), ∃ c ∈ ls_r ++ (ls₀ ++ ls), ∀ l ∈ c,
          l ∈ stoneNeq q v s₃ ++ [(.inr s₃, true)] ++ stoneNeq q u₁ s₁ ∨
            ∃ j : Fin q, l = (varU₂ j.val, !(s₂.val.testBit j.val)) := by
        intro s₂
        have hmem : (s₁, s₂) ∈ pairs := by
          simp only [pairs, List.mem_flatMap, List.mem_map]
          exact ⟨s₁, by simp only [allS, List.mem_finRange], s₂,
            by simp only [allS, List.mem_finRange], rfl⟩
        obtain ⟨c, hc, hcb⟩ := hcov₀ (s₁, s₂) hmem
        refine ⟨c, List.mem_append_right _ hc, fun l hl => ?_⟩
        rcases List.mem_append.1 (hcb l hl) with h | h
        · exact Or.inl h
        · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h
          exact Or.inr ⟨j, by simp [varU₂, j.isLt]⟩
      obtain ⟨ls_c, hls_c, hlen_c, c, hc, hcb⟩ :=
        hypercube_collapse_isProof (stoneNeq q v s₃ ++ [(.inr s₃, true)] ++ stoneNeq q u₁ s₁)
          varU₂ q (ls_r ++ (ls₀ ++ ls)) hls_r hcov_s₂
      exact ⟨ls_c, hls_c, by omega, c, hc, hcb⟩) allS
  have hlen_allS : allS.length = 2 ^ q := by simp [allS]
  rw [hlen_allS, ← sq] at hlen₁
  have hcov_s₁ : ∀ s₁ : Fin (2 ^ q), ∃ c ∈ ls₁ ++ (ls₀ ++ ls), ∀ l ∈ c,
      l ∈ stoneNeq q v s₃ ++ [(.inr s₃, true)] ∨
        ∃ j : Fin q, l = (varU₁ j.val, !(s₁.val.testBit j.val)) := by
    intro s₁
    obtain ⟨c, hc, hcb⟩ := hcov₁ s₁ (by simp [allS])
    refine ⟨c, hc, fun l hl => ?_⟩
    rcases List.mem_append.1 (hcb l hl) with h | h
    · exact Or.inl h
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h
      exact Or.inr ⟨j, by simp [varU₁, j.isLt]⟩
  obtain ⟨ls₂, hls₂, hlen₂, c, hc, hcb⟩ :=
    hypercube_collapse_isProof (stoneNeq q v s₃ ++ [(.inr s₃, true)])
      varU₁ q (ls₁ ++ (ls₀ ++ ls)) hls₁ hcov_s₁
  have hm1 : 2 ^ q ≤ (2 ^ q) ^ 2 := Nat.le_self_pow (by decide) _
  refine ⟨ls₂ ++ ls₁ ++ ls₀, by simpa only [List.append_assoc] using hls₂, ?_,
    c, by simpa only [List.append_assoc] using hc, fun l hl => ?_⟩
  · simp only [List.length_append]
    omega
  · simpa only [List.mem_append, List.mem_singleton] using hcb l hl

private theorem derive_vertex_all_stones
    {V : Type*} [Fintype V] [DecidableEq V]
    (preds : V → Option (V × V)) (sink : V) (q : ℕ) (v : V)
    {ls : List (Clause (StoneVar V q))} (hls : (binaryStoneCNF preds sink q).IsProof ls)
    (hpred : ∀ u₁ u₂, preds v = some (u₁, u₂) →
      (∀ s₁, ∃ c ∈ ls, ∀ l ∈ c, l ∈ stoneNeq q u₁ s₁ ∨ l = (.inr s₁, true)) ∧
      (∀ s₂, ∃ c ∈ ls, ∀ l ∈ c, l ∈ stoneNeq q u₂ s₂ ∨ l = (.inr s₂, true))) :
    ∃ ls', (binaryStoneCNF preds sink q).IsProof (ls' ++ ls) ∧
      ls'.length ≤ 5 * (2 ^ q) ^ 3 ∧
      ∀ s : Fin (2 ^ q), ∃ c ∈ ls' ++ ls, ∀ l ∈ c, l ∈ stoneNeq q v s ∨ l = (.inr s, true) := by
  cases hv : preds v with
  | none =>
    have hmem : ∀ s : Fin (2 ^ q), stoneSourceClause q v s ∈ binaryStoneCNF preds sink q :=
      fun s => stoneSourceClause_mem_binaryStoneCNF hv s
    obtain ⟨ls', hls', hlen', hcov'⟩ := isProof_extend_forall
      (fun s c => ∀ l ∈ c, l ∈ stoneNeq q v s ∨ l = (.inr s, true))
      1 hls (fun s _ hls_r =>
        ⟨[stoneSourceClause q v s], hls_r.mem (hmem s), le_rfl,
          stoneSourceClause q v s, List.mem_cons_self, fun l hl => by
            simpa only [stoneSourceClause, List.mem_append, List.mem_singleton] using hl⟩)
      (List.finRange (2 ^ q))
    have hpow1 : 2 ^ q ≤ 5 * (2 ^ q) ^ 3 := by
      have h1 : 1 ≤ (2 ^ q) ^ 2 := one_le_pow₀ Nat.one_le_two_pow
      calc 2 ^ q = 1 * 2 ^ q := (one_mul _).symm
        _ ≤ 5 * (2 ^ q) ^ 2 * 2 ^ q := Nat.mul_le_mul_right _ (by nlinarith)
        _ = 5 * (2 ^ q) ^ 3 := by ring
    exact ⟨ls', hls', (hlen'.trans (by simp only [List.length_finRange, mul_one, le_refl])).trans
      hpow1, fun s => hcov' s (List.mem_finRange s)⟩
  | some p =>
    rcases p with ⟨u₁, u₂⟩
    obtain ⟨hu₁, hu₂⟩ := hpred u₁ u₂ hv
    obtain ⟨ls', hls', hlen', hcov'⟩ := isProof_extend_forall
      (fun s c => ∀ l ∈ c, l ∈ stoneNeq q v s ∨ l = (.inr s, true))
      (5 * (2 ^ q) ^ 2) hls (fun s₃ _ hls_r =>
        derive_internal_one_stone preds sink q hv s₃ hls_r
          (fun s => let ⟨c, hc, hb⟩ := hu₁ s; ⟨c, List.mem_append_right _ hc, hb⟩)
          (fun s => let ⟨c, hc, hb⟩ := hu₂ s; ⟨c, List.mem_append_right _ hc, hb⟩))
      (List.finRange (2 ^ q))
    rw [List.length_finRange] at hlen'
    exact ⟨ls', hls', hlen'.trans (by nlinarith), fun s => hcov' s (List.mem_finRange s)⟩

private theorem derive_all_vertices_stone
    {V : Type*} [Fintype V] [DecidableEq V]
    (preds : V → Option (V × V)) (height : V → ℕ) (sink : V) (q : ℕ)
    (hheight : ∀ {v u₁ u₂}, preds v = some (u₁, u₂) →
      height u₁ < height v ∧ height u₂ < height v) :
    ∀ k : ℕ, k ≤ Fintype.card V →
      ∃ (S : Finset V) (ls : List (Clause (StoneVar V q))),
        S.card = k ∧
        (binaryStoneCNF preds sink q).IsProof ls ∧
        ls.length ≤ k * (5 * (2 ^ q) ^ 3) ∧
        ∀ v ∈ S, ∀ s : Fin (2 ^ q), ∃ c ∈ ls,
          ∀ l ∈ c, l ∈ stoneNeq q v s ∨ l = (.inr s, true) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, [], rfl, .nil, by simp only [List.length_nil, zero_mul, le_refl],
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, ls, hcard, hls, hlen, hcov⟩ := ih (Nat.le_of_succ_le hk)
    have hne : (Finset.univ \ S).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro h
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 h)
      rw [Finset.card_univ, hcard] at this
      omega
    obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image (Finset.univ \ S) height hne
    have hv_notS : v ∉ S := (Finset.mem_sdiff.1 hv_mem).2
    have hpreds_v : ∀ u₁ u₂, preds v = some (u₁, u₂) →
        (∀ s₁, ∃ c ∈ ls, ∀ l ∈ c, l ∈ stoneNeq q u₁ s₁ ∨ l = (.inr s₁, true)) ∧
        (∀ s₂, ∃ c ∈ ls, ∀ l ∈ c, l ∈ stoneNeq q u₂ s₂ ∨ l = (.inr s₂, true)) := by
      intro u₁ u₂ hv
      obtain ⟨hu₁h, hu₂h⟩ := hheight hv
      have hmemS : ∀ u, height u < height v → u ∈ S := fun u hu =>
        by_contra fun hun =>
          absurd (hv_min u (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hun⟩)) (by omega)
      exact ⟨hcov u₁ (hmemS u₁ hu₁h), hcov u₂ (hmemS u₂ hu₂h)⟩
    obtain ⟨ls_v, hls_v, hlen_v, hcov_v⟩ :=
      derive_vertex_all_stones preds sink q v hls hpreds_v
    refine ⟨insert v S, ls_v ++ ls, by rw [Finset.card_insert_of_notMem hv_notS, hcard], hls_v, ?_,
      fun w hw s => ?_⟩
    · simp only [List.length_append]
      calc ls_v.length + ls.length
          ≤ 5 * (2 ^ q) ^ 3 + k * (5 * (2 ^ q) ^ 3) := Nat.add_le_add hlen_v hlen
        _ = (k + 1) * (5 * (2 ^ q) ^ 3) := by ring
    · rcases Finset.mem_insert.1 hw with rfl | hwS
      · exact hcov_v s
      · obtain ⟨c, hc, hcb⟩ := hcov w hwS s
        exact ⟨c, List.mem_append_right _ hc, hcb⟩

private theorem strip_sink_stones
    {V : Type*} [Fintype V] [DecidableEq V]
    (preds : V → Option (V × V)) (sink : V) (q : ℕ)
    {ls : List (Clause (StoneVar V q))} (hls : (binaryStoneCNF preds sink q).IsProof ls)
    (hcov_sink : ∀ s : Fin (2 ^ q), ∃ c ∈ ls,
      ∀ l ∈ c, l ∈ stoneNeq q sink s ∨ l = (.inr s, true)) :
    ∀ ss : List (Fin (2 ^ q)),
      ∃ ls₁, (binaryStoneCNF preds sink q).IsProof (ls₁ ++ ls) ∧
        ls₁.length ≤ 2 * ss.length ∧
        ∀ s ∈ ss, ∃ c ∈ ls₁ ++ ls, ∀ l ∈ c, l ∈ stoneNeq q sink s := by
  intro ss
  obtain ⟨ls₁, hls₁, hlen₁, hcov₁⟩ := isProof_extend_forall
    (fun s c => ∀ l ∈ c, l ∈ stoneNeq q sink s)
    2 hls (fun s ls_r hls_r => by
      obtain ⟨c, hc, hcb⟩ := hcov_sink s
      by_cases hmem : (.inr s, true) ∈ c
      · let ax := stoneSinkClause q sink s
        have hax_neg : (.inr s, false) ∈ ax := by simp [ax, stoneSinkClause]
        let d := c.resolvent ax (.inr s)
        have hls_d : (binaryStoneCNF preds sink q).IsProof (d :: ax :: (ls_r ++ ls)) :=
          (hls_r.mem (stoneSinkClause_mem_binaryStoneCNF preds sink q s)).resolvent (.inr s)
            (List.mem_cons_of_mem _ (List.mem_append_right _ hc)) List.mem_cons_self hmem hax_neg
        refine ⟨[d, ax], hls_d, by simp only [List.length_cons, List.length_nil]; omega,
          d, List.mem_cons_self, fun l hl => ?_⟩
        rcases Clause.mem_resolvent.1 hl with ⟨hlc, hne⟩ | ⟨hla, hne⟩
        · exact (hcb l hlc).elim id (fun h => absurd h hne)
        · simp only [ax, stoneSinkClause, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hla
          exact hla.elim id (fun h => absurd h hne)
      · exact ⟨[], hls_r, Nat.zero_le _, c, List.mem_append_right ls_r hc,
          fun l hl => (hcb l hl).elim id (fun h => absurd (h ▸ hl) hmem)⟩) ss
  exact ⟨ls₁, hls₁, by simpa only [Nat.mul_comm] using hlen₁, hcov₁⟩

/-- A DAG of height-bounded predecessors has a polynomial-size General Resolution refutation
of `binaryStoneCNF preds sink q` of size at most `8 * #V * (2 ^ q) ^ 3`. -/
theorem refutableInSize_binaryStoneCNF_of_height
    {V : Type*} [Fintype V] [DecidableEq V]
    (preds : V → Option (V × V)) (height : V → ℕ) (sink : V) (q : ℕ)
    (hheight : ∀ {v u₁ u₂}, preds v = some (u₁, u₂) →
      height u₁ < height v ∧ height u₂ < height v) :
    (binaryStoneCNF preds sink q).RefutableInSize
      (8 * Fintype.card V * (2 ^ q) ^ 3) := by
  obtain ⟨S, ls, hcard, hls, hlen, hcov⟩ :=
    derive_all_vertices_stone preds height sink q hheight (Fintype.card V) le_rfl
  have hS_univ : S = Finset.univ := Finset.eq_univ_of_card S hcard
  obtain ⟨ls₁, hls₁, hlen₁, hcov₁⟩ := strip_sink_stones preds sink q hls
    (fun s => hcov sink (hS_univ ▸ Finset.mem_univ sink) s) (List.finRange (2 ^ q))
  rw [List.length_finRange] at hlen₁
  let varSink : ℕ → StoneVar V q := fun j =>
    if hj : j < q then .inl (sink, ⟨j, hj⟩) else .inr ⟨0, Nat.one_le_two_pow⟩
  have hcov_base : ∀ s : Fin (2 ^ q), ∃ c ∈ ls₁ ++ ls, ∀ l ∈ c,
      l ∈ ([] : Clause (StoneVar V q)) ∨
        ∃ j : Fin q, l = (varSink j.val, !(s.val.testBit j.val)) := fun s => by
    obtain ⟨c, hc, hcb⟩ := hcov₁ s (List.mem_finRange s)
    refine ⟨c, hc, fun l hl => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (hcb l hl)
    exact Or.inr ⟨j, by simp [varSink, j.isLt]⟩
  obtain ⟨ls₂, hls₂, hlen₂, c, hc, hcb⟩ :=
    hypercube_collapse_isProof [] varSink q (ls₁ ++ ls) hls₁ hcov_base
  have hnil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by
    simpa using hcb l hl
  subst hnil
  refine ⟨ls₂ ++ (ls₁ ++ ls), hls₂, hc, ?_⟩
  have hcard_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨sink⟩
  have hpow_le : 2 ^ q ≤ (2 ^ q) ^ 3 := Nat.le_self_pow (by decide) _
  simp only [List.length_append]
  nlinarith

/-- The XOR-DAG binary Stone formula has a General Resolution refutation of polynomial size
(bounded by `8 * N * m ^ 3 ≤ 8 * (numVars) ^ 4`). -/
theorem refutableInSize_binaryStoneCNF_xorDag (r : ℕ) (hr : 0 < r) :
    (binaryStoneCNF (xorPreds r) (xorSink r hr) (stoneBits r)).RefutableInSize
      (8 * Fintype.card (StoneVar (XorDagVertex r) (stoneBits r)) ^ 4) := by
  have hbase := refutableInSize_binaryStoneCNF_of_height
    (xorPreds r) xorHeight (xorSink r hr) (stoneBits r) xorPreds_height
  refine hbase.mono ?_
  have hV : Fintype.card (XorDagVertex r) ≤
      Fintype.card (StoneVar (XorDagVertex r) (stoneBits r)) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hq : 1 ≤ stoneBits r := by simp [stoneBits]
    calc Fintype.card (XorDagVertex r)
        = Fintype.card (XorDagVertex r) * 1 := (mul_one _).symm
      _ ≤ Fintype.card (XorDagVertex r) * stoneBits r := Nat.mul_le_mul_left _ hq
      _ ≤ Fintype.card (XorDagVertex r) * stoneBits r + Fintype.card (Fin (2 ^ stoneBits r)) :=
          Nat.le_add_right _ _
  have hm : 2 ^ stoneBits r ≤
      Fintype.card (StoneVar (XorDagVertex r) (stoneBits r)) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.le_add_left _ _
  calc 8 * Fintype.card (XorDagVertex r) * (2 ^ stoneBits r) ^ 3
      ≤ 8 * Fintype.card (StoneVar (XorDagVertex r) (stoneBits r)) *
          Fintype.card (StoneVar (XorDagVertex r) (stoneBits r)) ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 hV) (Nat.pow_le_pow_left hm 3)
    _ = 8 * Fintype.card (StoneVar (XorDagVertex r) (stoneBits r)) ^ 4 := by ring

/-- A top-down path through the XOR-grid of parameter `r`: a starting column `xTop` at layer
`2 ^ (r - 2) * r` and one Boolean XOR-choice bit at each grid edge downward. -/
private structure XorPath (r : ℕ) where
  xTop : Fin (2 ^ r)
  steps : Fin (2 ^ (r - 2) * r) → Bool
  deriving DecidableEq

private def xorPathEquiv (r : ℕ) : XorPath r ≃ Fin (2 ^ r) × (Fin (2 ^ (r - 2) * r) → Bool) where
  toFun P := (P.xTop, P.steps)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

private instance (r : ℕ) : Fintype (XorPath r) :=
  Fintype.ofEquiv _ (xorPathEquiv r).symm

private def pathGrid {r : ℕ} (P : XorPath r) (l : ℕ) : Fin (2 ^ r) :=
  if hl : l < 2 ^ (r - 2) * r then
    have hr : 0 < r := by
      rcases r with _ | r
      · simp only [zero_tsub, pow_zero, mul_zero, Nat.not_lt_zero] at hl
      · exact Nat.succ_pos r
    let next := pathGrid P (l + 1)
    if P.steps ⟨l, hl⟩ then
      ⟨next.val ^^^ 2 ^ (l % r),
        Nat.xor_lt_two_pow next.isLt (Nat.pow_lt_pow_right one_lt_two (Nat.mod_lt l hr))⟩
    else
      next
  else
    P.xTop
termination_by 2 ^ (r - 2) * r - l

private theorem pathGrid_top {r : ℕ} (P : XorPath r) :
    pathGrid P (2 ^ (r - 2) * r) = P.xTop := by
  rw [pathGrid]
  simp only [lt_irrefl (2 ^ (r - 2) * r), ↓reduceDIte]

private theorem pathGrid_step {r : ℕ} (P : XorPath r) {l : ℕ} (hl : l < 2 ^ (r - 2) * r) :
    pathGrid P l =
      if P.steps ⟨l, hl⟩ then
        have hr : 0 < r := by
          rcases r with _ | r
          · simp only [zero_tsub, pow_zero, mul_zero, Nat.not_lt_zero] at hl
          · exact Nat.succ_pos r
        ⟨(pathGrid P (l + 1)).val ^^^ 2 ^ (l % r),
          Nat.xor_lt_two_pow (pathGrid P (l + 1)).isLt
            (Nat.pow_lt_pow_right one_lt_two (Nat.mod_lt l hr))⟩
      else
        pathGrid P (l + 1) := by
  conv_lhs => rw [pathGrid]
  simp only [hl, ↓reduceDIte]

/-- Block index of a vertex in `XorDagVertex r` (`l / r` on the grid, `2 ^ (r - 2)` on the
binary tree). -/
private def blockOfVertex (r : ℕ) : XorDagVertex r → ℕ
  | .grid l _ => l.val / r
  | .tree _ _ => 2 ^ (r - 2)

/-- XOR the edge decisions of `P` inside block `j` with the `r`-bit mask `δ`. -/
private def shiftBlock {r : ℕ} (P : XorPath r) (j : ℕ) (δ : Fin (2 ^ r)) : XorPath r where
  xTop := P.xTop
  steps k := if k.val / r = j then Bool.xor (P.steps k) (δ.val.testBit (k.val % r)) else P.steps k

private theorem shiftBlock_zero {r : ℕ} (P : XorPath r) (j : ℕ) :
    shiftBlock P j ⟨0, Nat.one_le_two_pow⟩ = P := by
  cases P
  simp only [shiftBlock, Nat.zero_testBit, Bool.xor_false, ite_self]

private theorem shiftBlock_shiftBlock {r : ℕ} (P : XorPath r) (j : ℕ) (δ₁ δ₂ : Fin (2 ^ r)) :
    shiftBlock (shiftBlock P j δ₁) j δ₂ =
      shiftBlock P j ⟨δ₁.val ^^^ δ₂.val, Nat.xor_lt_two_pow δ₁.isLt δ₂.isLt⟩ := by
  cases P
  simp only [shiftBlock, XorPath.mk.injEq, true_and]
  funext k
  split_ifs with hk
  · simp only [Nat.testBit_xor, Bool.xor_assoc]
  · rfl

private theorem shiftBlock_idem {r : ℕ} (P : XorPath r) (j : ℕ) (δ : Fin (2 ^ r)) :
    shiftBlock (shiftBlock P j δ) j δ = P := by
  rw [shiftBlock_shiftBlock]
  have h0 : (⟨δ.val ^^^ δ.val, Nat.xor_lt_two_pow δ.isLt δ.isLt⟩ : Fin (2 ^ r)) =
      ⟨0, Nat.one_le_two_pow⟩ := Fin.ext (Nat.xor_self δ.val)
  rw [h0]
  exact shiftBlock_zero P j

private theorem shiftBlock_inj {r : ℕ} (hr : 0 < r) (P : XorPath r)
    {j : ℕ} (hj : j < 2 ^ (r - 2)) : Function.Injective (shiftBlock P j) := by
  intro δ₁ δ₂ h
  apply Fin.ext
  apply eq_of_forall_testBit_lt δ₁.isLt δ₂.isLt
  intro i
  have hk : j * r + i.val < 2 ^ (r - 2) * r := by
    have hi : i.val < r := i.isLt
    nlinarith
  have hdiv : (j * r + i.val) / r = j := by
    rw [Nat.add_comm, Nat.mul_comm j r, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt i.isLt,
      Nat.zero_add]
  have hmod : (j * r + i.val) % r = i.val := by
    rw [Nat.add_comm, Nat.mul_comm j r, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  have hstep := congrArg (fun Q : XorPath r => Q.steps ⟨j * r + i.val, hk⟩) h
  simp only [shiftBlock, hdiv, hmod, ↓reduceIte] at hstep
  have hxor : ∀ a b c : Bool, Bool.xor a b = Bool.xor a c → b = c := by decide
  exact hxor _ _ _ hstep

private theorem pathGrid_shiftBlock_of_ge {r : ℕ} (P : XorPath r) (j : ℕ) (δ : Fin (2 ^ r)) :
    ∀ l, (j + 1) * r ≤ l → pathGrid (shiftBlock P j δ) l = pathGrid P l := by
  intro l hl
  have hind : ∀ d l, d = 2 ^ (r - 2) * r - l → (j + 1) * r ≤ l →
      pathGrid (shiftBlock P j δ) l = pathGrid P l := by
    intro d
    induction d with
    | zero =>
      intro l hd hl
      have hge : 2 ^ (r - 2) * r ≤ l := by omega
      conv_lhs => rw [pathGrid]
      conv_rhs => rw [pathGrid]
      simp only [not_lt.2 hge, ↓reduceDIte]
      rfl
    | succ d ih =>
      intro l hd hl
      by_cases hlt : l < 2 ^ (r - 2) * r
      · rw [pathGrid_step (shiftBlock P j δ) hlt, pathGrid_step P hlt]
        have hdiv : l / r ≠ j := by
          intro heq
          rcases Nat.eq_zero_or_pos r with rfl | hr
          · simp only [mul_zero, Nat.not_lt_zero] at hlt
          · have : l < (j + 1) * r := by
              rw [← Nat.div_add_mod l r, heq]
              have := Nat.mod_lt l hr
              nlinarith
            omega
        have hstep : (shiftBlock P j δ).steps ⟨l, hlt⟩ = P.steps ⟨l, hlt⟩ := by
          simp only [shiftBlock, hdiv, ↓reduceIte]
        have hnext := ih (l + 1) (by omega) (by omega)
        simp only [hstep, hnext]
      · conv_lhs => rw [pathGrid]
        conv_rhs => rw [pathGrid]
        simp only [hlt, ↓reduceDIte]
        rfl
  exact hind _ l rfl hl

private theorem pathGrid_shiftBlock_in_block_testBit {r : ℕ} (hr : 0 < r)
    (P : XorPath r) {j : ℕ} (hj : j < 2 ^ (r - 2)) (δ : Fin (2 ^ r)) :
    ∀ l, j * r ≤ l → l ≤ (j + 1) * r → ∀ i,
      (pathGrid (shiftBlock P j δ) l).val.testBit i =
        ((pathGrid P l).val.testBit i ^^ (decide (i < r ∧ j * r + i ≥ l) && δ.val.testBit i)) := by
  have hind : ∀ d l, d = (j + 1) * r - l → j * r ≤ l → l ≤ (j + 1) * r → ∀ i,
      (pathGrid (shiftBlock P j δ) l).val.testBit i =
        ((pathGrid P l).val.testBit i ^^ (decide (i < r ∧ j * r + i ≥ l) && δ.val.testBit i)) := by
    intro d
    induction d with
    | zero =>
      intro l hd hj1 hj2 i
      have hl : l = (j + 1) * r := by omega
      subst hl
      rw [pathGrid_shiftBlock_of_ge P j δ ((j + 1) * r) le_rfl]
      by_cases hir : i < r
      · have hnot : ¬ (j * r + i ≥ (j + 1) * r) := by nlinarith only [hir]
        simp only [hir, hnot, and_false, decide_false, Bool.false_and, Bool.xor_false]
      · simp only [hir, false_and, decide_false, Bool.false_and, Bool.xor_false]
    | succ d ih =>
      intro l hd hj1 hj2 i
      have hlt_blk : l < (j + 1) * r := by omega
      have hlt_top : l < 2 ^ (r - 2) * r := by nlinarith only [hlt_blk, hj, hr]
      rw [pathGrid_step (shiftBlock P j δ) hlt_top, pathGrid_step P hlt_top]
      have hdiv : l / r = j := by
        rw [Nat.div_eq_of_lt_le] <;> nlinarith only [hj1, hlt_blk]
      have hnext := ih (l + 1) (by omega) (by omega) (by omega) i
      have hmod : l = j * r + l % r := by
        have := Nat.div_add_mod l r
        rw [hdiv, mul_comm r j] at this
        omega
      have hmod_lt : l % r < r := Nat.mod_lt l hr
      have hstep : (shiftBlock P j δ).steps ⟨l, hlt_top⟩ =
          Bool.xor (P.steps ⟨l, hlt_top⟩) (δ.val.testBit (l % r)) := by
        simp only [shiftBlock, hdiv, ↓reduceIte]
      rw [hstep]
      have htest_cond : ∀ (b : Bool) (n : Fin (2 ^ r)),
          (if b then (⟨n.val ^^^ 2 ^ (l % r),
            Nat.xor_lt_two_pow n.isLt (Nat.pow_lt_pow_right one_lt_two hmod_lt)⟩ : Fin (2 ^ r))
           else n).val.testBit i =
            (n.val.testBit i ^^ (b && decide (i = l % r))) := by
        intro b n
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false]
        · simp only [↓reduceIte, Bool.true_and, Nat.testBit_xor, Nat.testBit_two_pow]
          by_cases hie : l % r = i
          · simp only [hie, decide_true]
          · have hie' : i ≠ l % r := Ne.symm hie
            simp only [hie, decide_false, hie']
      rw [htest_cond, htest_cond, hnext]
      by_cases hie : i = l % r
      · subst hie
        have hlt_i : l % r < r := hmod_lt
        have hge_l : j * r + l % r ≥ l := by omega
        have hnot_l1 : ¬ (j * r + l % r ≥ l + 1) := by omega
        simp only [hlt_i, hge_l, hnot_l1, and_true, and_false, decide_true, decide_false,
          Bool.true_and, Bool.false_and, Bool.xor_false, Bool.and_true, decide_true]
        cases P.steps ⟨l, hlt_top⟩ <;> cases δ.val.testBit (l % r) <;>
          cases (pathGrid P (l + 1)).val.testBit (l % r) <;> rfl
      · have heq_ge : (i < r ∧ j * r + i ≥ l + 1) ↔ (i < r ∧ j * r + i ≥ l) := by omega
        simp only [hie, decide_false, Bool.and_false, Bool.xor_false, heq_ge]
  exact fun l h1 h2 i => hind _ l rfl h1 h2 i

private theorem pathGrid_shiftBlock_of_le {r : ℕ} (hr : 0 < r)
    (P : XorPath r) {j : ℕ} (hj : j < 2 ^ (r - 2)) (δ : Fin (2 ^ r)) :
    ∀ l, l ≤ j * r → (pathGrid (shiftBlock P j δ) l).val = (pathGrid P l).val ^^^ δ.val := by
  intro l hl
  have hbase : pathGrid (shiftBlock P j δ) (j * r) =
      ⟨(pathGrid P (j * r)).val ^^^ δ.val,
        Nat.xor_lt_two_pow (pathGrid P (j * r)).isLt δ.isLt⟩ := by
    apply Fin.ext
    apply eq_of_forall_testBit_lt (pathGrid (shiftBlock P j δ) (j * r)).isLt
      (Nat.xor_lt_two_pow (pathGrid P (j * r)).isLt δ.isLt)
    intro i
    rw [pathGrid_shiftBlock_in_block_testBit hr P hj δ (j * r) le_rfl (by nlinarith only []) i.val,
      Nat.testBit_xor]
    have hge : i.val < r ∧ j * r + i.val ≥ j * r := ⟨i.isLt, Nat.le_add_right _ _⟩
    simp only [hge, and_self, decide_true, Bool.true_and]
  have hind : ∀ k ≤ j * r,
      (pathGrid (shiftBlock P j δ) k).val = (pathGrid P k).val ^^^ δ.val := by
    intro k hk
    have hdiff : ∀ d k, d = j * r - k → k ≤ j * r →
        (pathGrid (shiftBlock P j δ) k).val = (pathGrid P k).val ^^^ δ.val := by
      intro d
      induction d with
      | zero =>
        intro k hd hk
        have heq : k = j * r := by omega
        subst heq
        exact congrArg Fin.val hbase
      | succ d ih =>
        intro k hd hk
        have hklt : k < j * r := by omega
        have hktop : k < 2 ^ (r - 2) * r := by nlinarith only [hklt, hj, hr]
        rw [pathGrid_step (shiftBlock P j δ) hktop, pathGrid_step P hktop]
        have hdiv : k / r ≠ j := by
          have : k / r < j := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          omega
        have hstep : (shiftBlock P j δ).steps ⟨k, hktop⟩ = P.steps ⟨k, hktop⟩ := by
          simp only [shiftBlock, hdiv, ↓reduceIte]
        have hnext := ih (k + 1) (by omega) (by omega)
        rw [hstep]
        cases P.steps ⟨k, hktop⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, hnext]
        · simp only [↓reduceIte, hnext]
          rw [Nat.xor_assoc, Nat.xor_comm δ.val, ← Nat.xor_assoc]
    exact hdiff _ k rfl hk
  exact hind l hl

/-- Path indicator on vertices of `XorDagVertex r`. -/
private def isOnPath {r : ℕ} (P : XorPath r) : XorDagVertex r → Bool
  | .grid l x => decide (1 ≤ l.val ∧ x = pathGrid P l.val)
  | .tree d i => decide (P.xTop.val / 2 ^ (r - d.val) = i.val)

private theorem le_grid_level_of_block_lt {r j : ℕ} {l : Fin (2 ^ (r - 2) * r + 1)}
    {x : Fin (2 ^ r)} (hv : j < blockOfVertex r (.grid l x)) : (j + 1) * r ≤ l.val := by
  have hr : 0 < r := by
    rcases r with _ | r
    · simp only [blockOfVertex, Nat.div_zero] at hv
      omega
    · exact Nat.succ_pos r
  simp only [blockOfVertex] at hv
  have hmul : r * (j + 1) ≤ r * (l.val / r) := Nat.mul_le_mul_left r hv
  have hdm := Nat.div_add_mod l.val r
  have hmod := Nat.mod_lt l.val hr
  rw [mul_comm r (j + 1), mul_comm r (l.val / r)] at hmul
  rw [mul_comm r (l.val / r)] at hdm
  omega

private theorem isOnPath_shiftBlock_gt {r : ℕ} {P : XorPath r} {j : ℕ} {δ : Fin (2 ^ r)}
    {v : XorDagVertex r} (hv : j < blockOfVertex r v) :
    isOnPath (shiftBlock P j δ) v = isOnPath P v := by
  cases v with
  | grid l x =>
    simp only [isOnPath, pathGrid_shiftBlock_of_ge P j δ l.val (le_grid_level_of_block_lt hv)]
  | tree d i => rfl

private theorem isOnPath_shiftBlock_lt {r : ℕ} (hr : 0 < r) {P : XorPath r} {j : ℕ}
    (hj : j < 2 ^ (r - 2)) (δ : Fin (2 ^ r)) {v : XorDagVertex r} (hv : blockOfVertex r v < j) :
    isOnPath (shiftBlock P j δ) v = true ↔
      ∃ l : Fin (2 ^ (r - 2) * r + 1), 1 ≤ l.val ∧ l.val < j * r ∧
        v = .grid l ⟨(pathGrid P l.val).val ^^^ δ.val,
            Nat.xor_lt_two_pow (pathGrid P l.val).isLt δ.isLt⟩ := by
  cases v with
  | grid l x =>
    simp only [blockOfVertex] at hv
    have hlt : l.val < j * r := Nat.lt_mul_of_div_lt hv hr
    have hgrid := pathGrid_shiftBlock_of_le hr P hj δ l.val hlt.le
    simp only [isOnPath, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨l, h1, hlt, congrArg (XorDagVertex.grid l) (Fin.ext hgrid)⟩
    · rintro ⟨l', h1, _, heq⟩
      injection heq with hl hx
      subst hl
      exact ⟨h1, Fin.ext ((congrArg Fin.val hx).trans hgrid.symm)⟩
  | tree d i =>
    simp only [blockOfVertex] at hv
    omega

private theorem isOnPath_grid_lt_inj {r : ℕ} (hr : 0 < r) {P : XorPath r} {j : ℕ}
    (hj : j < 2 ^ (r - 2)) {v : XorDagVertex r} (hv : blockOfVertex r v < j)
    {δ₁ δ₂ : Fin (2 ^ r)} (h₁ : isOnPath (shiftBlock P j δ₁) v = true)
    (h₂ : isOnPath (shiftBlock P j δ₂) v = true) : δ₁ = δ₂ := by
  obtain ⟨l, _, _, hv₁⟩ := (isOnPath_shiftBlock_lt hr hj δ₁ hv).1 h₁
  obtain ⟨l', _, _, hv₂⟩ := (isOnPath_shiftBlock_lt hr hj δ₂ hv).1 h₂
  rw [hv₁] at hv₂
  injection hv₂ with hl hx
  subst hl
  have hval := congrArg Fin.val hx
  dsimp only at hval
  apply Fin.ext
  calc δ₁.val = (pathGrid P l.val).val ^^^ ((pathGrid P l.val).val ^^^ δ₁.val) := by
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    _ = (pathGrid P l.val).val ^^^ ((pathGrid P l.val).val ^^^ δ₂.val) := by rw [hval]
    _ = δ₂.val := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem isOnPath_sink {r : ℕ} (hr : 0 < r) (P : XorPath r) :
    isOnPath P (xorSink r hr) = true := by
  simp only [isOnPath, xorSink, Nat.sub_zero, decide_eq_true_eq]
  exact Nat.div_eq_of_lt P.xTop.isLt

private theorem isOnPath_pred {r : ℕ} (hr10 : 10 ≤ r) (P : XorPath r) {v u₁ u₂ : XorDagVertex r}
    (hv : xorPreds r v = some (u₁, u₂)) (hon : isOnPath P v = true)
    (hnot1 : ∀ x : Fin (2 ^ r), v ≠ .grid ⟨1, by
      have : 1 ≤ 2 ^ (r - 2) * r := Nat.mul_pos Nat.one_le_two_pow (by omega)
      omega⟩ x) :
    isOnPath P u₁ = true ∨ isOnPath P u₂ = true := by
  have hr : 0 < r := by omega
  cases v with
  | grid l x =>
    rcases l with ⟨_ | k, hk⟩
    · simp only [xorPreds] at hv
      cases hv
    · rcases k with _ | k'
      · exact absurd rfl (hnot1 x)
      · simp only [isOnPath, decide_eq_true_eq] at hon
        obtain ⟨_, rfl⟩ := hon
        simp only [xorPreds, Option.some.injEq, Prod.mk.injEq] at hv
        obtain ⟨rfl, rfl⟩ := hv
        have hk_lt : k' + 1 < 2 ^ (r - 2) * r := by omega
        have hpg := pathGrid_step P hk_lt
        cases hb : P.steps ⟨k' + 1, hk_lt⟩
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hpg
          left
          simp only [isOnPath, decide_eq_true_eq]
          exact ⟨by omega, hpg.symm⟩
        · simp only [hb, ↓reduceIte] at hpg
          right
          simp only [isOnPath, decide_eq_true_eq]
          exact ⟨by omega, hpg.symm⟩
  | tree d i =>
    rcases d with ⟨d, hd⟩
    rcases i with ⟨i, hi⟩
    simp only [isOnPath, decide_eq_true_eq] at hon
    by_cases hd1 : d + 1 < r
    · rw [xorPreds] at hv
      simp only [hd1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      have hpow : 2 ^ (r - d) = 2 ^ (r - (d + 1)) * 2 := by
        have hsub : r - d = (r - (d + 1)) + 1 := by omega
        rw [hsub, pow_succ]
      have hdiv2 : (P.xTop.val / 2 ^ (r - (d + 1))) / 2 = i := by
        rw [Nat.div_div_eq_div_mul, ← hpow, hon]
      rcases Nat.mod_two_eq_zero_or_one (P.xTop.val / 2 ^ (r - (d + 1))) with hm | hm
      · left; simp only [isOnPath, decide_eq_true_eq]; omega
      · right; simp only [isOnPath, decide_eq_true_eq]; omega
    · rw [xorPreds] at hv
      simp only [hd1, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      have hsub : r - d = 1 := by omega
      rw [hsub, pow_one] at hon
      have hge1 : 1 ≤ 2 ^ (r - 2) * r := Nat.mul_pos Nat.one_le_two_pow hr
      have hdiv := Nat.div_add_mod P.xTop.val 2
      rcases Nat.mod_two_eq_zero_or_one P.xTop.val with hm | hm
      · left
        simp only [isOnPath, pathGrid_top, decide_eq_true_eq]
        exact ⟨hge1, Fin.ext (by dsimp only; omega)⟩
      · right
        simp only [isOnPath, pathGrid_top, decide_eq_true_eq]
        exact ⟨hge1, Fin.ext (by dsimp only; omega)⟩

/-- Truth assignment induced by stone embedding `π`, path `P`, and unused-stone coloring `ρ`. -/
private noncomputable def stoneAssign {r : ℕ} (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    (P : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool) :
    StoneVar (XorDagVertex r) (stoneBits r) → Bool
  | .inl (v, j) => (π v).val.testBit j.val
  | .inr s => Function.extend π (fun v => !(isOnPath P v)) ρ s

private theorem stoneAssign_inr_image {r : ℕ} (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    (P : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool) (v : XorDagVertex r) :
    stoneAssign π P ρ (.inr (π v)) = !(isOnPath P v) := by
  dsimp only [stoneAssign]
  exact π.injective.extend_apply _ _ v

private theorem stoneAssign_inr_notMem {r : ℕ} (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    (P : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool) {s : Fin (2 ^ stoneBits r)}
    (hs : ∀ v, π v ≠ s) : stoneAssign π P ρ (.inr s) = ρ s := by
  dsimp only [stoneAssign]
  exact Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => hs v hv

private theorem xorPreds_eq_none_grid {r : ℕ} {v : XorDagVertex r}
    (h : xorPreds r v = none) : ∃ hk x, v = .grid ⟨0, hk⟩ x := by
  cases v with
  | grid l x =>
    rcases l with ⟨_ | k, hk⟩
    · exact ⟨hk, x, rfl⟩
    · simp only [xorPreds] at h
      cases h
  | tree d i =>
    rcases d with ⟨d, hd⟩
    by_cases hd1 : d + 1 < r
    · rw [xorPreds] at h
      simp only [hd1, ↓reduceDIte] at h
      cases h
    · rw [xorPreds] at h
      simp only [hd1, ↓reduceDIte] at h
      cases h

private theorem not_eval_stoneAssign_grid_zero {r : ℕ} (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    (P : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool) {hk : 0 < 2 ^ (r - 2) * r + 1}
    {x : Fin (2 ^ r)}
    (h : Literal.eval (stoneAssign π P ρ) (.inr (π (.grid ⟨0, hk⟩ x)), true) = false) : False := by
  rw [Literal.eval_mk, stoneAssign_inr_image] at h
  have h0 : ¬ (1 ≤ 0 ∧ x = pathGrid P 0) := by omega
  simp only [isOnPath, h0, decide_false, Bool.not_false] at h
  cases h

private theorem stoneAssign_falsifies_layer1 {r : ℕ} (hr10 : 10 ≤ r)
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool)
    {c : Clause (StoneVar (XorDagVertex r) (stoneBits r))}
    (hc : c ∈ binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r))
    (heval : c.eval (stoneAssign π P ρ) = false) :
    ∃ (hl1 : 1 < 2 ^ (r - 2) * r + 1),
      (.inr (π (.grid ⟨1, hl1⟩ (pathGrid P 1))), true) ∈ c ∧
      ∀ l ∈ stoneNeq (stoneBits r) (.grid ⟨1, hl1⟩ (pathGrid P 1))
          (π (.grid ⟨1, hl1⟩ (pathGrid P 1))), l ∈ c := by
  have hr : 0 < r := by omega
  have hl1 : 1 < 2 ^ (r - 2) * r + 1 := by
    have : 1 ≤ 2 ^ (r - 2) * r := Nat.mul_pos Nat.one_le_two_pow hr
    omega
  have hneq_false : ∀ v s,
      (stoneNeq (stoneBits r) v s).eval (stoneAssign π P ρ) = false → s = π v := by
    intro v s hs
    rw [stoneNeq_eval_false_iff] at hs
    exact Fin.ext (eq_of_forall_testBit_lt s.isLt (π v).isLt fun j => (hs j).symm)
  simp only [binaryStoneCNF, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, List.mem_finRange, true_and] at hc
  rcases hc with (⟨v, hvnone, s, rfl⟩ | ⟨v, hvp⟩) | ⟨s, rfl⟩
  · simp only [stoneSourceClause, Clause.eval_append, Clause.eval_cons,
      Clause.eval_nil, Bool.or_false, Bool.or_eq_false_iff] at heval
    have hs : s = π v := hneq_false v s heval.1
    obtain ⟨hk, x, rfl⟩ := xorPreds_eq_none_grid
      (by simpa only [Option.isNone_iff_eq_none] using hvnone)
    exact False.elim (not_eval_stoneAssign_grid_zero π P ρ (hs ▸ heval.2))
  · rcases hxp : xorPreds r v with _ | ⟨u₁, u₂⟩
    · rw [hxp] at hvp
      exact absurd hvp List.not_mem_nil
    · rw [hxp] at hvp
      dsimp only at hvp
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hvp
      obtain ⟨s₃, s₁, s₂, rfl⟩ := hvp
      simp only [stoneInternalClause, Clause.eval_append, Clause.eval_cons,
        Clause.eval_nil, Bool.or_false, Bool.or_eq_false_iff] at heval
      obtain ⟨⟨⟨hs₃_eq, hs₁_eq⟩, hs₂_eq⟩, hr₁, hr₂, hr₃⟩ := heval
      have hs₃ : s₃ = π v := hneq_false v s₃ hs₃_eq
      rw [hneq_false u₁ s₁ hs₁_eq, Literal.eval_mk, stoneAssign_inr_image] at hr₁
      rw [hneq_false u₂ s₂ hs₂_eq, Literal.eval_mk, stoneAssign_inr_image] at hr₂
      rw [hs₃, Literal.eval_mk, stoneAssign_inr_image] at hr₃
      have hon_v : isOnPath P v = true := by
        cases h : isOnPath P v
        · simp [h] at hr₃
        · rfl
      have hoff_u₁ : isOnPath P u₁ = false := by
        cases h : isOnPath P u₁
        · rfl
        · simp [h] at hr₁
      have hoff_u₂ : isOnPath P u₂ = false := by
        cases h : isOnPath P u₂
        · rfl
        · simp [h] at hr₂
      have hv_eq : ∃ x, v = .grid ⟨1, hl1⟩ x := by
        by_contra hnot
        rcases isOnPath_pred hr10 P hxp hon_v (fun x heq => hnot ⟨x, heq⟩) with h | h
        · rw [hoff_u₁] at h
          cases h
        · rw [hoff_u₂] at h
          cases h
      obtain ⟨x, rfl⟩ := hv_eq
      simp only [isOnPath, decide_eq_true_eq] at hon_v
      obtain ⟨_, rfl⟩ := hon_v
      refine ⟨hl1, ?_, fun l hl => ?_⟩
      · simp only [stoneInternalClause, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr (Or.inr (Or.inr (hs₃ ▸ rfl)))
      · simp only [stoneInternalClause, List.mem_append]
        exact Or.inl (Or.inl (Or.inl (hs₃ ▸ hl)))
  · simp only [stoneSinkClause, Clause.eval_append, Clause.eval_cons,
      Clause.eval_nil, Bool.or_false, Bool.or_eq_false_iff] at heval
    have hs : s = π (xorSink r hr) := hneq_false (xorSink r hr) s heval.1
    have hl_red := heval.2
    rw [hs, Literal.eval_mk, stoneAssign_inr_image, isOnPath_sink hr P] at hl_red
    exact absurd hl_red (by decide)

/-! #### 5B.2. DAG prefix traversal, regularity disjointness, and the `JumpHit` bound -/

private def isLiveVar {V α : Type*} (D : DecisionDAG V α) (u : Fin D.size) (v : V) : Prop :=
  ∃ vs, D.Path u vs ∧ v ∈ vs

private theorem evalFrom_eq_of_eq_on_live {V α : Type*} (D : DecisionDAG V α)
    {u : Fin D.size} {σ τ : V → Bool}
    (h : ∀ v, isLiveVar D u v → σ v = τ v) : D.evalFrom u σ = D.evalFrom u τ := by
  have hind : ∀ n (u : Fin D.size), u.val ≤ n →
      (∀ v, isLiveVar D u v → σ v = τ v) → D.evalFrom u σ = D.evalFrom u τ := by
    intro n
    induction n with
    | zero =>
      intro u hu h
      cases hs : D.step u with
      | leaf a => simp only [DecisionDAG.evalFrom, decisionDAGEval_leaf _ hs]
      | branch v z o => exact Fin.elim0 ⟨z.val, Nat.lt_of_lt_of_le z.isLt hu⟩
    | succ n ih =>
      intro u hu h
      cases hs : D.step u with
      | leaf a => simp only [DecisionDAG.evalFrom, decisionDAGEval_leaf _ hs]
      | branch v z o =>
        simp only [DecisionDAG.evalFrom, decisionDAGEval_branch _ hs]
        have hv_live : isLiveVar D u v := by
          obtain ⟨vs, hvs⟩ := D.exists_path_from ⟨z.val, Nat.lt_trans z.isLt u.isLt⟩
          exact ⟨v :: vs, .branch_zero hs hvs, List.mem_cons_self⟩
        rw [h v hv_live]
        cases htv : τ v
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih ⟨z.val, Nat.lt_trans z.isLt u.isLt⟩
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le z.isLt hu)) fun w ⟨ws, hws, hw⟩ =>
            h w ⟨v :: ws, .branch_zero hs hws, List.mem_cons_of_mem _ hw⟩
        · simp only [↓reduceIte]
          exact ih ⟨o.val, Nat.lt_trans o.isLt u.isLt⟩
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le o.isLt hu)) fun w ⟨ws, hws, hw⟩ =>
            h w ⟨v :: ws, .branch_one hs hws, List.mem_cons_of_mem _ hw⟩
  exact hind u.val u le_rfl h

private inductive PrefixPath {V α : Type*} (D : DecisionDAG V α) :
    Fin D.size → Fin D.size → List V → Prop
  | refl (i : Fin D.size) : PrefixPath D i i []
  | step_zero {i j : Fin D.size} {v : V} {zero one : Fin i.val} {vs : List V} :
      D.step i = .branch v zero one →
      PrefixPath D ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ j vs →
      PrefixPath D i j (v :: vs)
  | step_one {i j : Fin D.size} {v : V} {zero one : Fin i.val} {vs : List V} :
      D.step i = .branch v zero one →
      PrefixPath D ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ j vs →
      PrefixPath D i j (v :: vs)

private theorem PrefixPath.append_path {V α : Type*} {D : DecisionDAG V α}
    {i u : Fin D.size} {pvars svars : List V}
    (hp : PrefixPath D i u pvars) (hs : D.Path u svars) :
    D.Path i (pvars ++ svars) := by
  induction hp with
  | refl _ => exact hs
  | step_zero h _ ih => exact .branch_zero h (ih hs)
  | step_one h _ ih => exact .branch_one h (ih hs)

private theorem PrefixPath.snoc_zero {V α : Type*} {D : DecisionDAG V α}
    {i j : Fin D.size} {pvars : List V} {v : V} {zero one : Fin j.val}
    (hp : PrefixPath D i j pvars) (hj : D.step j = .branch v zero one) :
    PrefixPath D i ⟨zero.val, Nat.lt_trans zero.isLt j.isLt⟩ (pvars ++ [v]) := by
  induction hp with
  | refl _ => exact .step_zero hj (.refl _)
  | step_zero h _ ih => exact .step_zero h (ih hj)
  | step_one h _ ih => exact .step_one h (ih hj)

private theorem PrefixPath.snoc_one {V α : Type*} {D : DecisionDAG V α}
    {i j : Fin D.size} {pvars : List V} {v : V} {zero one : Fin j.val}
    (hp : PrefixPath D i j pvars) (hj : D.step j = .branch v zero one) :
    PrefixPath D i ⟨one.val, Nat.lt_trans one.isLt j.isLt⟩ (pvars ++ [v]) := by
  induction hp with
  | refl _ => exact .step_one hj (.refl _)
  | step_zero h _ ih => exact .step_zero h (ih hj)
  | step_one h _ ih => exact .step_one h (ih hj)

private theorem PrefixPath.not_isLiveVar {V α : Type*} {D : DecisionDAG V α}
    (hro : D.IsReadOnce) {u : Fin D.size} {pvars : List V}
    (hp : PrefixPath D D.start u pvars) {v : V} (hv : v ∈ pvars) : ¬ isLiveVar D u v := by
  rintro ⟨svars, hs, hvs⟩
  have hnd := List.nodup_append.1 (hro _ (hp.append_path hs))
  exact hnd.2.2 v hv v hvs rfl

private def tracePrefix {V α : Type*} (D : DecisionDAG V α)
    (stop : Fin D.size → List V → Bool) (σ : V → Bool)
    (i : Fin D.size) (acc : List V) : Fin D.size × List V :=
  if stop i acc then (i, acc)
  else match D.step i with
    | .leaf _ => (i, acc)
    | .branch v zero one =>
        if σ v then tracePrefix D stop σ ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ (v :: acc)
        else tracePrefix D stop σ ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ (v :: acc)
termination_by i.val

private theorem tracePrefix_spec {V α : Type*} (D : DecisionDAG V α)
    (stop : Fin D.size → List V → Bool) (σ : V → Bool) (i : Fin D.size) (acc : List V) :
    let u := (tracePrefix D stop σ i acc).1
    let res := (tracePrefix D stop σ i acc).2
    ∃ suff : List V, res = suff.reverse ++ acc ∧ PrefixPath D i u suff ∧
      (∀ τ : V → Bool, (∀ v ∈ suff, τ v = σ v) → D.evalFrom i τ = D.evalFrom u τ) ∧
      (stop u res = true ∨ ∃ a, D.step u = .leaf a) := by
  dsimp only
  induction i using Fin.strong_induction_on generalizing acc with
  | _ i ih =>
    by_cases hstop : stop i acc = true
    · have htr : tracePrefix D stop σ i acc = (i, acc) := by
        rw [tracePrefix]
        simp only [hstop, ↓reduceIte]
      rw [htr]
      exact ⟨[], rfl, .refl i, fun _ _ => rfl, Or.inl hstop⟩
    · have hsf : stop i acc = false := Bool.eq_false_iff.2 hstop
      cases hst : D.step i with
      | leaf a =>
        have htr : tracePrefix D stop σ i acc = (i, acc) := by
          rw [tracePrefix]
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, hst]
        rw [htr]
        exact ⟨[], rfl, .refl i, fun _ _ => rfl, Or.inr ⟨a, hst⟩⟩
      | branch v z o =>
        have hstep : ∀ {b : Bool} {nxt : Fin D.size} (_ : nxt.val < i.val),
            σ v = b →
            tracePrefix D stop σ i acc = tracePrefix D stop σ nxt (v :: acc) →
            (∀ t suff, PrefixPath D nxt t suff → PrefixPath D i t (v :: suff)) →
            (∀ τ : V → Bool, τ v = b → D.evalFrom i τ = D.evalFrom nxt τ) →
            ∃ suff : List V, (tracePrefix D stop σ i acc).2 = suff.reverse ++ acc ∧
              PrefixPath D i (tracePrefix D stop σ i acc).1 suff ∧
              (∀ τ : V → Bool, (∀ v ∈ suff, τ v = σ v) →
                D.evalFrom i τ = D.evalFrom (tracePrefix D stop σ i acc).1 τ) ∧
              (stop (tracePrefix D stop σ i acc).1 (tracePrefix D stop σ i acc).2 = true ∨
                ∃ a, D.step (tracePrefix D stop σ i acc).1 = .leaf a) :=
          fun hnxt_lt hσ htr hmk hev => by
            rw [htr]
            obtain ⟨suff, hres, hp, heval, hterm⟩ := ih _ hnxt_lt (v :: acc)
            refine ⟨v :: suff, by simp [hres], hmk _ _ hp, fun τ hτ => ?_, hterm⟩
            rw [hev τ ((hτ v List.mem_cons_self).trans hσ)]
            exact heval τ fun w hw => hτ w (List.mem_cons_of_mem _ hw)
        cases hσ : σ v
        · exact hstep z.isLt hσ (by rw [tracePrefix]; simp only [hsf, Bool.false_eq_true,
              ↓reduceIte, hst, hσ]) (fun _ _ => .step_zero hst)
            (fun τ hτv => by rw [DecisionDAG.evalFrom, decisionDAGEval_branch _ hst, hτv]; rfl)
        · exact hstep o.isLt hσ (by rw [tracePrefix]; simp only [hsf, Bool.false_eq_true,
              ↓reduceIte, hst, hσ]) (fun _ _ => .step_one hst)
            (fun τ hτv => by rw [DecisionDAG.evalFrom, decisionDAGEval_branch _ hst, hτv]; rfl)

open scoped Classical in
private noncomputable def DeadRed {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size) : Finset (Fin (2 ^ stoneBits r)) :=
  Finset.univ.filter fun s => ¬ isLiveVar D u (.inr s)

open scoped Classical in
private noncomputable def UsedBits {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size) (v : XorDagVertex r) : Finset (Fin (stoneBits r)) :=
  Finset.univ.filter fun j => isLiveVar D u (.inl (v, j))

private noncomputable def unusedBit {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size) (v : XorDagVertex r) : Fin (stoneBits r) :=
  if h : (Finset.univ \ UsedBits D u v).Nonempty then
    (Finset.univ \ UsedBits D u v).min' h
  else
    ⟨0, by simp only [stoneBits]; omega⟩

private theorem unusedBit_not_live {r : ℕ}
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce) {u : Fin D.size} {pvars : List _}
    (hp : PrefixPath D D.start u pvars) {v : XorDagVertex r} {j₀ : Fin (stoneBits r)}
    (hj₀ : .inl (v, j₀) ∈ pvars) :
    ¬ isLiveVar D u (.inl (v, unusedBit D u v)) := by
  have hnot := PrefixPath.not_isLiveVar hro hp hj₀
  have hmem : j₀ ∈ Finset.univ \ UsedBits D u v := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, UsedBits, Finset.mem_filter, true_and]
    exact hnot
  have hne : (Finset.univ \ UsedBits D u v).Nonempty := ⟨j₀, hmem⟩
  have hmin : unusedBit D u v ∈ Finset.univ \ UsedBits D u v := by
    simp only [unusedBit, hne, ↓reduceDIte]
    exact Finset.min'_mem _ hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, UsedBits, Finset.mem_filter, true_and] at hmin
  exact hmin

private noncomputable def touchedLayer1 {r : ℕ}
    (acc : List (StoneVar (XorDagVertex r) (stoneBits r))) : Finset (Fin (2 ^ r)) :=
  acc.foldl (fun s var => match var with
    | .inl (.grid ⟨1, _⟩ x, _) => insert x s
    | _ => s) ∅

private theorem mem_touchedLayer1_iff {r : ℕ}
    (acc : List (StoneVar (XorDagVertex r) (stoneBits r))) (x : Fin (2 ^ r)) :
    x ∈ touchedLayer1 acc ↔
      ∃ (hl1 : 1 < 2 ^ (r - 2) * r + 1) (j : Fin (stoneBits r)),
        .inl (.grid ⟨1, hl1⟩ x, j) ∈ acc := by
  have hfold : ∀ (s : Finset (Fin (2 ^ r)))
      (xs : List (StoneVar (XorDagVertex r) (stoneBits r))),
      x ∈ xs.foldl (fun s var => match var with
        | .inl (.grid ⟨1, _⟩ y, _) => insert y s
        | _ => s) s ↔
        x ∈ s ∨ ∃ (hl1 : 1 < 2 ^ (r - 2) * r + 1) (j : Fin (stoneBits r)),
          .inl (.grid ⟨1, hl1⟩ x, j) ∈ xs := by
    intro s xs
    induction xs generalizing s with
    | nil => simp only [List.foldl_nil, List.not_mem_nil, exists_false, or_false]
    | cons var rest ih =>
      rw [List.foldl_cons, ih]
      cases var with
      | inl p =>
        rcases p with ⟨v, j⟩
        cases v with
        | grid l y =>
          rcases l with ⟨_ | _ | k, hk⟩
          · simp only [List.mem_cons]
            constructor
            · rintro (h | ⟨hl, j', hmem⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hl, j', Or.inr hmem⟩
            · rintro (h | ⟨hl, j', h | hmem⟩)
              · exact Or.inl h
              · have h0 := Fin.mk.inj (XorDagVertex.grid.inj (Prod.mk.inj (Sum.inl.inj h)).1).1
                omega
              · exact Or.inr ⟨hl, j', hmem⟩
          · simp only [Finset.mem_insert, List.mem_cons]
            constructor
            · rintro ((rfl | h) | ⟨hl, j', hmem⟩)
              · exact Or.inr ⟨hk, j, Or.inl rfl⟩
              · exact Or.inl h
              · exact Or.inr ⟨hl, j', Or.inr hmem⟩
            · rintro (h | ⟨hl, j', h | hmem⟩)
              · exact Or.inl (Or.inr h)
              · left; left
                exact (XorDagVertex.grid.inj (Prod.mk.inj (Sum.inl.inj h)).1).2
              · exact Or.inr ⟨hl, j', hmem⟩
          · simp only [List.mem_cons]
            constructor
            · rintro (h | ⟨hl, j', hmem⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hl, j', Or.inr hmem⟩
            · rintro (h | ⟨hl, j', h | hmem⟩)
              · exact Or.inl h
              · have h0 := Fin.mk.inj (XorDagVertex.grid.inj (Prod.mk.inj (Sum.inl.inj h)).1).1
                omega
              · exact Or.inr ⟨hl, j', hmem⟩
        | tree _ _ =>
          simp only [List.mem_cons]
          constructor
          · rintro (h | ⟨hl, j', hmem⟩)
            · exact Or.inl h
            · exact Or.inr ⟨hl, j', Or.inr hmem⟩
          · rintro (h | ⟨hl, j', h | hmem⟩)
            · exact Or.inl h
            · have hg := (Prod.mk.inj (Sum.inl.inj h)).1
              cases hg
            · exact Or.inr ⟨hl, j', hmem⟩
      | inr _ =>
        simp only [List.mem_cons]
        constructor
        · rintro (h | ⟨hl, j', hmem⟩)
          · exact Or.inl h
          · exact Or.inr ⟨hl, j', Or.inr hmem⟩
        · rintro (h | ⟨hl, j', h | hmem⟩)
          · exact Or.inl h
          · cases h
          · exact Or.inr ⟨hl, j', hmem⟩
  rw [touchedLayer1, hfold ∅ acc]
  simp only [Finset.notMem_empty, false_or]

private noncomputable def queriedRedVerts {r : ℕ}
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    (acc : List (StoneVar (XorDagVertex r) (stoneBits r))) : Finset (XorDagVertex r) :=
  haveI : DecidablePred fun v => .inr (π v) ∈ acc := Classical.decPred _
  Finset.univ.filter fun v => .inr (π v) ∈ acc

private noncomputable def stopPred {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    (_ : Fin D.size) (acc : List (StoneVar (XorDagVertex r) (stoneBits r))) : Bool :=
  decide ((touchedLayer1 acc).card = 32 * 2 ^ (r - 7) ∨
    (queriedRedVerts π acc).card = 2 * 2 ^ (r - 7))

private noncomputable def cleanBlocksAbove {r : ℕ}
    (P : XorPath r) (rv : Finset (XorDagVertex r)) (v : XorDagVertex r) : Finset ℕ :=
  let onBlocks := (rv.filter fun u => isOnPath P u).image (blockOfVertex r)
  let jMin := (insert (2 ^ (r - 2)) onBlocks).min' (Finset.insert_nonempty _ _)
  (Finset.range (2 ^ (r - 2))).filter fun j =>
    blockOfVertex r v < j ∧ j < jMin ∧ ∀ u ∈ rv, blockOfVertex r u ≠ j

private noncomputable def stoneVert? {r : ℕ} (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) :
    Fin (2 ^ stoneBits r) → Option (XorDagVertex r) :=
  Function.extend π some (fun _ => none)

private theorem stoneVert?_apply {r : ℕ} (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    (v : XorDagVertex r) : stoneVert? π (π v) = some v :=
  π.injective.extend_apply some (fun _ => none) v

private theorem stoneVert?_eq_some_iff {r : ℕ} (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    {s : Fin (2 ^ stoneBits r)} {v : XorDagVertex r} :
    stoneVert? π s = some v ↔ π v = s := by
  constructor
  · intro h
    by_cases hex : ∃ w, π w = s
    · obtain ⟨w, rfl⟩ := hex
      rw [stoneVert?_apply] at h
      exact congrArg π (Option.some.inj h).symm
    · rw [stoneVert?, Function.extend_apply' _ _ _ hex] at h
      cases h
  · rintro rfl
    exact stoneVert?_apply π v

private theorem stoneVert?_eq_none_iff {r : ℕ} (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    {s : Fin (2 ^ stoneBits r)} :
    stoneVert? π s = none ↔ ∀ v, π v ≠ s := by
  constructor
  · intro h v hv
    rw [← hv, stoneVert?_apply] at h
    cases h
  · intro h
    exact Function.extend_apply' _ _ _ fun ⟨v, hv⟩ => h v hv

private noncomputable def firstJumpTrace {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r)
    (ρ : Fin (2 ^ stoneBits r) → Bool)
    (i : Fin D.size) (acc : List (StoneVar (XorDagVertex r) (stoneBits r))) :
    Option (ℕ × ℕ × XorDagVertex r × Finset (XorDagVertex r) × Fin D.size) :=
  if stopPred D π i acc then none
  else match D.step i with
    | .leaf _ => none
    | .branch var zero one =>
      let next := if stoneAssign π P ρ var then
          firstJumpTrace D π P ρ ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ (var :: acc)
        else
          firstJumpTrace D π P ρ ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ (var :: acc)
      match var with
      | .inr stone =>
        match stoneVert? π stone with
        | some v =>
          let rv := queriedRedVerts π acc
          let cb := cleanBlocksAbove P rv v
          if hcb : isOnPath P v = true ∧ cb.Nonempty then
            some (rv.card, cb.max' hcb.2, v, rv, i)
          else next
        | none => next
      | .inl _ => next
termination_by i.val

private theorem queriedRedVerts_insert {r : ℕ}
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    (var : StoneVar (XorDagVertex r) (stoneBits r))
    (acc : List (StoneVar (XorDagVertex r) (stoneBits r))) :
    queriedRedVerts π (var :: acc) =
      match var with
      | .inl _ => queriedRedVerts π acc
      | .inr stone =>
          match stoneVert? π stone with
          | some v => insert v (queriedRedVerts π acc)
          | none => queriedRedVerts π acc := by
  cases var with
  | inl _ =>
    ext v
    simp only [queriedRedVerts, Finset.mem_filter, Finset.mem_univ, List.mem_cons, true_and,
      reduceCtorEq, false_or]
  | inr stone =>
    dsimp only
    cases hsv : stoneVert? π stone with
    | none =>
      have hne := (stoneVert?_eq_none_iff π).1 hsv
      ext v
      simp only [queriedRedVerts, Finset.mem_filter, Finset.mem_univ, List.mem_cons, true_and]
      exact ⟨fun h => h.elim (fun heq => absurd (Sum.inr.inj heq) (hne v)) id, Or.inr⟩
    | some w =>
      have hw := (stoneVert?_eq_some_iff π).1 hsv
      ext v
      simp only [queriedRedVerts, Finset.mem_filter, Finset.mem_univ, List.mem_cons, true_and,
        Finset.mem_insert]
      exact ⟨fun h => h.elim (fun heq => Or.inl (π.injective ((Sum.inr.inj heq).trans hw.symm)))
          Or.inr,
        fun h => h.elim (fun heq => Or.inl (heq ▸ congrArg Sum.inr hw)) Or.inr⟩

private theorem card_touchedLayer1_cons_le {r : ℕ}
    (var : StoneVar (XorDagVertex r) (stoneBits r))
    (acc : List (StoneVar (XorDagVertex r) (stoneBits r))) :
    (touchedLayer1 (var :: acc)).card ≤ (touchedLayer1 acc).card + 1 := by
  let target : Finset (Fin (2 ^ r)) := match var with
    | .inl (.grid ⟨1, _⟩ x, _) => insert x (touchedLayer1 acc)
    | _ => touchedLayer1 acc
  have hsub : touchedLayer1 (var :: acc) ⊆ target := by
    intro y hy
    obtain ⟨hl1, j, hmem⟩ := (mem_touchedLayer1_iff (var :: acc) y).1 hy
    rcases List.mem_cons.1 hmem with rfl | hmem
    · simp only [target, Finset.mem_insert, true_or]
    · have hy0 : y ∈ touchedLayer1 acc := (mem_touchedLayer1_iff acc y).2 ⟨hl1, j, hmem⟩
      rcases var with ⟨⟨⟨_ | _ | _, _⟩, _⟩ | ⟨_, _⟩, _⟩ | _ <;> simp [target, hy0]
  refine (Finset.card_le_card hsub).trans ?_
  rcases var with ⟨⟨⟨_ | _ | _, _⟩, _⟩ | ⟨_, _⟩, _⟩ | _
  · exact Nat.le_succ _
  · exact Finset.card_insert_le _ _
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · exact Nat.le_succ _

private theorem tracePrefix_stop_card_le {r : ℕ} (_hr10 : 10 ≤ r)
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    (σ : StoneVar (XorDagVertex r) (stoneBits r) → Bool) :
    let res := (tracePrefix D (stopPred D π) σ D.start []).2
    (touchedLayer1 res).card ≤ 32 * 2 ^ (r - 7) ∧
    (queriedRedVerts π res).card ≤ 2 * 2 ^ (r - 7) := by
  have hind : ∀ (i : Fin D.size) (acc : List (StoneVar (XorDagVertex r) (stoneBits r))),
      (touchedLayer1 acc).card ≤ 32 * 2 ^ (r - 7) →
      (queriedRedVerts π acc).card ≤ 2 * 2 ^ (r - 7) →
      (touchedLayer1 (tracePrefix D (stopPred D π) σ i acc).2).card ≤ 32 * 2 ^ (r - 7) ∧
      (queriedRedVerts π (tracePrefix D (stopPred D π) σ i acc).2).card ≤ 2 * 2 ^ (r - 7) := by
    intro i
    induction i using Fin.strong_induction_on with
    | _ i ih =>
      intro acc htb hrv
      by_cases hstop : stopPred D π i acc = true
      · rw [tracePrefix]
        simp only [hstop, ↓reduceIte]
        exact ⟨htb, hrv⟩
      · have hsf : stopPred D π i acc = false := Bool.eq_false_iff.2 hstop
        cases hst : D.step i with
        | leaf _ =>
          rw [tracePrefix]
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, hst]
          exact ⟨htb, hrv⟩
        | branch var z o =>
          simp only [stopPred, decide_eq_true_eq, not_or] at hstop
          have htb' : (touchedLayer1 (var :: acc)).card ≤ 32 * 2 ^ (r - 7) :=
            (card_touchedLayer1_cons_le var acc).trans (by omega)
          have hrv' : (queriedRedVerts π (var :: acc)).card ≤ 2 * 2 ^ (r - 7) := by
            rw [queriedRedVerts_insert]
            cases var with
            | inl _ => exact hrv
            | inr stone =>
              dsimp only
              cases stoneVert? π stone with
              | none => exact hrv
              | some v => exact (Finset.card_insert_le v _).trans (by omega)
          rw [tracePrefix]
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, hst]
          cases σ var
          · exact ih ⟨z.val, Nat.lt_trans z.isLt i.isLt⟩ z.isLt (var :: acc) htb' hrv'
          · exact ih ⟨o.val, Nat.lt_trans o.isLt i.isLt⟩ o.isLt (var :: acc) htb' hrv'
  exact hind D.start [] (by simp [touchedLayer1]) (by simp [queriedRedVerts])

private theorem tracePrefix_acc_subset {V α : Type*} (D : DecisionDAG V α)
    (stop : Fin D.size → List V → Bool) (σ : V → Bool) (i : Fin D.size) (acc : List V) :
    acc ⊆ (tracePrefix D stop σ i acc).2 := by
  obtain ⟨suff, hres, -, -⟩ := tracePrefix_spec D stop σ i acc
  intro x hx
  rw [hres]
  exact List.mem_append_right _ hx

private theorem queriedRedVerts_mono {r : ℕ} (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    {acc₁ acc₂ : List (StoneVar (XorDagVertex r) (stoneBits r))} (h : acc₁ ⊆ acc₂) :
    queriedRedVerts π acc₁ ⊆ queriedRedVerts π acc₂ := by
  intro v hv
  simp only [queriedRedVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact h hv

private abbrev branchNext {W α : Type*} {D : DecisionDAG W α} {i : Fin D.size}
    (b : Bool) (zero one : Fin i.val) : Fin D.size :=
  if b then ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ else ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩

private theorem branchNext_lt {W α : Type*} {D : DecisionDAG W α} {i : Fin D.size}
    (b : Bool) (zero one : Fin i.val) : (branchNext (D := D) b zero one).val < i.val := by
  cases b
  · exact zero.isLt
  · exact one.isLt

private theorem two_pow_sub_two_eq {r : ℕ} (hr10 : 10 ≤ r) :
    2 ^ (r - 2) = 32 * 2 ^ (r - 7) := by
  have : r - 2 = (r - 7) + 5 := by omega
  rw [this, pow_add, mul_comm]
  norm_num

private theorem clean_block_lt_of_firstJumpTrace_none {r : ℕ}
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    {π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)} {P : XorPath r}
    {ρ : Fin (2 ^ stoneBits r) → Bool} (i : Fin D.size)
    (acc : List (StoneVar (XorDagVertex r) (stoneBits r)))
    (hjmp : firstJumpTrace D π P ρ i acc = none)
    {j : ℕ} (hj : j < 2 ^ (r - 2))
    (hclean : ∀ u ∈ queriedRedVerts π
      (tracePrefix D (stopPred D π) (stoneAssign π P ρ) i acc).2, blockOfVertex r u ≠ j)
    (hpre : ∀ u ∈ queriedRedVerts π acc, isOnPath P u = true → j < blockOfVertex r u) :
    ∀ u ∈ queriedRedVerts π (tracePrefix D (stopPred D π) (stoneAssign π P ρ) i acc).2,
      isOnPath P u = true → j < blockOfVertex r u := by
  induction i using Fin.strong_induction_on generalizing acc with
  | _ i ih =>
    intro u hu hon
    by_cases hstop : stopPred D π i acc = true
    · rw [tracePrefix] at hu
      simp only [hstop, ↓reduceIte] at hu
      exact hpre u hu hon
    · have hsf : stopPred D π i acc = false := Bool.eq_false_iff.2 hstop
      rw [tracePrefix] at hu
      rw [firstJumpTrace] at hjmp
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hu hjmp
      cases hst : D.step i with
      | leaf _ =>
        simp only [hst] at hu
        exact hpre u hu hon
      | branch var zero one =>
        simp only [hst] at hu hjmp
        let nxt := branchNext (D := D) (stoneAssign π P ρ var) zero one
        have hnxt_lt : nxt.val < i.val := branchNext_lt _ zero one
        have htr_eq : tracePrefix D (stopPred D π) (stoneAssign π P ρ) i acc =
            tracePrefix D (stopPred D π) (stoneAssign π P ρ) nxt (var :: acc) := by
          conv_lhs => rw [tracePrefix]
          simp only [hsf, Bool.false_eq_true, ↓reduceIte, hst, nxt]
          split_ifs <;> rfl
        have hsub_step : queriedRedVerts π (var :: acc) ⊆
            queriedRedVerts π (tracePrefix D (stopPred D π) (stoneAssign π P ρ) i acc).2 :=
          htr_eq ▸ queriedRedVerts_mono π (tracePrefix_acc_subset D _ _ nxt (var :: acc))
        have ⟨hpre', hjmp'⟩ :
            (∀ w ∈ queriedRedVerts π (var :: acc), isOnPath P w = true → j < blockOfVertex r w) ∧
            firstJumpTrace D π P ρ nxt (var :: acc) = none := by
          have hcont : (if stoneAssign π P ρ var then
              firstJumpTrace D π P ρ ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ (var :: acc)
            else firstJumpTrace D π P ρ ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ (var :: acc)) =
              firstJumpTrace D π P ρ nxt (var :: acc) := by
            dsimp only [nxt]
            split_ifs <;> rfl
          cases var with
          | inl p => exact ⟨by rw [queriedRedVerts_insert]; exact hpre, hcont.symm.trans hjmp⟩
          | inr stone =>
            dsimp only at hjmp
            cases hsv : stoneVert? π stone with
            | none =>
              simp only [hsv] at hjmp
              exact ⟨by simp only [queriedRedVerts_insert, hsv]; exact hpre, hcont.symm.trans hjmp⟩
            | some v =>
              simp only [hsv] at hjmp
              by_cases hcb : isOnPath P v = true ∧
                  (cleanBlocksAbove P (queriedRedVerts π acc) v).Nonempty
              · simp only [hcb] at hjmp
                cases hjmp
              · simp only [hcb, ↓reduceDIte] at hjmp
                refine ⟨?_, hcont.symm.trans hjmp⟩
                simp only [queriedRedVerts_insert, hsv]
                intro w hw hwon
                rcases Finset.mem_insert.1 hw with rfl | hw_acc
                · by_contra hle
                  have hne_j : blockOfVertex r w ≠ j :=
                    hclean w (hsub_step (by simp [queriedRedVerts_insert, hsv]))
                  have hj_mem : j ∈ cleanBlocksAbove P (queriedRedVerts π acc) w := by
                    simp only [cleanBlocksAbove, Finset.mem_filter, Finset.mem_range, hj, true_and]
                    refine ⟨by omega, (Finset.lt_min'_iff _ _).2 fun b hb => ?_, fun w' hw' =>
                      hclean w' (hsub_step (by simp [queriedRedVerts_insert, hsv, hw']))⟩
                    rcases Finset.mem_insert.1 hb with rfl | hb
                    · exact hj
                    · obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hb
                      obtain ⟨hw'acc, hw'on⟩ := Finset.mem_filter.1 hw'
                      exact hpre w' hw'acc hw'on
                  exact hcb ⟨hwon, ⟨j, hj_mem⟩⟩
                · exact hpre w hw_acc hwon
        have hu' : u ∈ queriedRedVerts π
            (tracePrefix D (stopPred D π) (stoneAssign π P ρ) nxt (var :: acc)).2 := by
          dsimp only [nxt]
          split_ifs at hu ⊢ <;> exact hu
        exact ih nxt hnxt_lt (var :: acc) hjmp' (fun u' hu' => hclean u' (htr_eq ▸ hu'))
          hpre' u hu' hon

private theorem not_isOnPath_of_firstJumpTrace_none {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    {π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)} {P : XorPath r}
    {ρ : Fin (2 ^ stoneBits r) → Bool}
    (hnone : firstJumpTrace D π P ρ D.start [] = none) :
    let res := (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2
    ∀ v ∈ queriedRedVerts π res, blockOfVertex r v ≤ 28 * 2 ^ (r - 7) →
      isOnPath P v = false := by
  intro res v hv hle
  by_contra htrue
  have hon : isOnPath P v = true := Bool.eq_true_of_not_eq_false htrue
  have hcards := (tracePrefix_stop_card_le hr10 D π (stoneAssign π P ρ)).2
  change (queriedRedVerts π res).card ≤ 2 * 2 ^ (r - 7) at hcards
  let blocks := (queriedRedVerts π res).image (blockOfVertex r)
  have hB := two_pow_sub_two_eq hr10
  let interval := Finset.Ico (blockOfVertex r v + 1) (2 ^ (r - 2))
  have hcard_int : interval.card = 2 ^ (r - 2) - (blockOfVertex r v + 1) := Nat.card_Ico _ _
  have hgt : blocks.card < interval.card := by
    have h1 : blocks.card ≤ (queriedRedVerts π res).card := Finset.card_image_le
    have h2 : 1 ≤ 2 ^ (r - 7) := Nat.one_le_two_pow
    omega
  obtain ⟨j, hj_int, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hgt
  simp only [interval, Finset.mem_Ico] at hj_int
  have hclean : ∀ u ∈ queriedRedVerts π res, blockOfVertex r u ≠ j := fun u hu heq =>
    hj_not (Finset.mem_image.2 ⟨u, hu, heq⟩)
  have hlt_j : j < blockOfVertex r v :=
    clean_block_lt_of_firstJumpTrace_none D.start [] hnone hj_int.2 hclean
      (fun u hu => by simp [queriedRedVerts] at hu) v hv hon
  omega

private noncomputable def nthRedStep {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    (σ : StoneVar (XorDagVertex r) (stoneBits r) → Bool)
    (tStep : ℕ) (i : Fin D.size) (acc : List (StoneVar (XorDagVertex r) (stoneBits r))) :
    Option (Fin D.size × Finset (XorDagVertex r) × XorDagVertex r) :=
  if stopPred D π i acc then none
  else match D.step i with
    | .leaf _ => none
    | .branch var zero one =>
      let next := if σ var then
          nthRedStep D π σ tStep ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ (var :: acc)
        else
          nthRedStep D π σ tStep ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ (var :: acc)
      match var with
      | .inr stone =>
        match stoneVert? π stone with
        | some v =>
          let rv := queriedRedVerts π acc
          if rv.card = tStep then some (i, rv, v) else next
        | none => next
      | .inl _ => next
termination_by i.val

private theorem isOnPath_shiftBlock_eq_of_mem_rv {r : ℕ} {P : XorPath r} {jStar : ℕ}
    {δ : Fin (2 ^ r)} {wTarget : XorDagVertex r} {rvBefore : Finset (XorDagVertex r)}
    (hjcb : jStar ∈ cleanBlocksAbove P rvBefore wTarget)
    (hjgt : ∀ u ∈ rvBefore, isOnPath P u = true → jStar < blockOfVertex r u)
    (hq : ∀ u ∈ rvBefore, blockOfVertex r u < jStar → isOnPath (shiftBlock P jStar δ) u = false)
    {u : XorDagVertex r} (hu : u ∈ rvBefore) :
    isOnPath (shiftBlock P jStar δ) u = isOnPath P u := by
  have hne_j : blockOfVertex r u ≠ jStar := by
    simp only [cleanBlocksAbove, Finset.mem_filter] at hjcb
    exact hjcb.2.2.2 u hu
  rcases lt_trichotomy (blockOfVertex r u) jStar with hlt | heqj | hgt
  · have hpf : isOnPath P u = false := by
      cases hpv : isOnPath P u
      · rfl
      · have := hjgt u hu hpv
        omega
    rw [hq u hu hlt, hpf]
  · exact absurd heqj hne_j
  · exact isOnPath_shiftBlock_gt hgt

private theorem nthRedStep_of_branch_cont {r : ℕ}
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    {π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)}
    {σ σ' : StoneVar (XorDagVertex r) (stoneBits r) → Bool}
    {tStep : ℕ} {i : Fin D.size} {acc : List (StoneVar (XorDagVertex r) (stoneBits r))}
    {var : StoneVar (XorDagVertex r) (stoneBits r)} {zero one : Fin i.val}
    {res : Option (Fin D.size × Finset (XorDagVertex r) × XorDagVertex r)}
    (hsf : stopPred D π i acc = false) (hst : D.step i = .branch var zero one)
    (hval_eq : σ' var = σ var)
    (hne_t : ∀ stone v, var = .inr stone → stoneVert? π stone = some v →
      (queriedRedVerts π acc).card ≠ tStep)
    (hnext : nthRedStep D π σ' tStep
        (if σ var then ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩
         else ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩) (var :: acc) = res) :
    nthRedStep D π σ' tStep i acc = res := by
  have hnth_if : (if σ' var then
      nthRedStep D π σ' tStep ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ (var :: acc)
    else nthRedStep D π σ' tStep ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ (var :: acc)) = res := by
    rw [hval_eq]
    split_ifs at hnext ⊢ <;> exact hnext
  rw [nthRedStep]
  simp only [hsf, Bool.false_eq_true, ↓reduceIte, hst]
  cases hvar : var with
  | inl p => simpa only [hvar] using hnth_if
  | inr stone =>
    cases hsv : stoneVert? π stone with
    | none => simpa only [hvar, hsv] using hnth_if
    | some v =>
      have hne := hne_t stone v hvar hsv
      simpa only [hvar, hsv, hne, ↓reduceIte] using hnth_if

private theorem not_mem_queriedRedVerts_of_readOnce {r : ℕ}
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce) {π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)}
    {i : Fin D.size} {acc : List (StoneVar (XorDagVertex r) (stoneBits r))}
    {stone : Fin (2 ^ stoneBits r)} {zero one : Fin i.val} {v : XorDagVertex r}
    (hpre : PrefixPath D D.start i acc.reverse) (hst : D.step i = .branch (.inr stone) zero one)
    (hv_eq : π v = stone) : v ∉ queriedRedVerts π acc := by
  simp only [queriedRedVerts, Finset.mem_filter, Finset.mem_univ, true_and]
  intro hmem
  obtain ⟨svars, hsvars⟩ := D.exists_path_from ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩
  have hnd := List.nodup_append.1 (hro _ (hpre.append_path (.branch_zero hst hsvars)))
  exact hnd.2.2 (.inr stone) (by rwa [List.mem_reverse, ← hv_eq])
    (.inr stone) List.mem_cons_self rfl

private def FirstJumpProp {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r)
    (ρ : Fin (2 ^ stoneBits r) → Bool) (tStep jStar : ℕ) (wTarget : XorDagVertex r)
    (rvBefore : Finset (XorDagVertex r)) (nd : Fin D.size)
    (i : Fin D.size) (acc : List (StoneVar (XorDagVertex r) (stoneBits r))) : Prop :=
  tStep < 2 * 2 ^ (r - 7) ∧
  rvBefore.card = tStep ∧
  isOnPath P wTarget = true ∧
  jStar ∈ cleanBlocksAbove P rvBefore wTarget ∧
  (∀ j ∈ cleanBlocksAbove P rvBefore wTarget, j ≤ jStar) ∧
  queriedRedVerts π acc ⊆ rvBefore ∧
  (∀ u ∈ rvBefore, isOnPath P u = true → jStar < blockOfVertex r u) ∧
  ∀ δ : Fin (2 ^ r),
    (∀ u ∈ rvBefore, blockOfVertex r u < jStar →
      isOnPath (shiftBlock P jStar δ) u = false) →
    isOnPath (shiftBlock P jStar δ) wTarget = false →
    nthRedStep D π (stoneAssign π (shiftBlock P jStar δ) ρ) tStep i acc =
      some (nd, rvBefore, wTarget)

private theorem firstJumpProp_of_cont {r : ℕ}
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    {π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)} {P : XorPath r}
    {ρ : Fin (2 ^ stoneBits r) → Bool} {tStep jStar : ℕ} {wTarget : XorDagVertex r}
    {rvBefore : Finset (XorDagVertex r)} {nd i : Fin D.size}
    {acc : List (StoneVar (XorDagVertex r) (stoneBits r))}
    {var : StoneVar (XorDagVertex r) (stoneBits r)} {zero one : Fin i.val}
    (hsf : stopPred D π i acc = false) (hst : D.step i = .branch var zero one)
    (hnext : FirstJumpProp D π P ρ tStep jStar wTarget rvBefore nd
      (branchNext (D := D) (stoneAssign π P ρ var) zero one) (var :: acc))
    (hvar_ok : ∀ δ : Fin (2 ^ r),
      queriedRedVerts π (var :: acc) ⊆ rvBefore → rvBefore.card = tStep →
      jStar ∈ cleanBlocksAbove P rvBefore wTarget →
      (∀ u ∈ rvBefore, isOnPath P u = true → jStar < blockOfVertex r u) →
      (∀ u ∈ rvBefore, blockOfVertex r u < jStar →
        isOnPath (shiftBlock P jStar δ) u = false) →
      (stoneAssign π (shiftBlock P jStar δ) ρ var = stoneAssign π P ρ var) ∧
      (∀ stone v, var = .inr stone → stoneVert? π stone = some v →
        (queriedRedVerts π acc).card ≠ tStep)) :
    FirstJumpProp D π P ρ tStep jStar wTarget rvBefore nd i acc := by
  obtain ⟨ht, hcard, hwon, hjcb, hjmax, hsub, hjgt, hnth⟩ := hnext
  refine ⟨ht, hcard, hwon, hjcb, hjmax,
    (queriedRedVerts_mono π (List.subset_cons_self _ _)).trans hsub, hjgt, fun δ hq hw => ?_⟩
  obtain ⟨hval_eq, hne_t⟩ := hvar_ok δ hsub hcard hjcb hjgt hq
  exact nthRedStep_of_branch_cont hsf hst hval_eq hne_t (hnth δ hq hw)

private theorem firstJumpTrace_props_aux {r : ℕ}
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    {π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)} {P : XorPath r}
    {ρ : Fin (2 ^ stoneBits r) → Bool}
    {tStep jStar : ℕ} {wTarget : XorDagVertex r} {rvBefore : Finset (XorDagVertex r)}
    {nd : Fin D.size} (i : Fin D.size)
    (acc : List (StoneVar (XorDagVertex r) (stoneBits r)))
    (hrv : (queriedRedVerts π acc).card ≤ 2 * 2 ^ (r - 7))
    (hpre : PrefixPath D D.start i acc.reverse)
    (hjmp : firstJumpTrace D π P ρ i acc = some (tStep, jStar, wTarget, rvBefore, nd)) :
    FirstJumpProp D π P ρ tStep jStar wTarget rvBefore nd i acc := by
  induction i using Fin.strong_induction_on generalizing acc with
  | _ i ih =>
    by_cases hstop : stopPred D π i acc = true
    · rw [firstJumpTrace] at hjmp
      simp only [hstop] at hjmp
      cases hjmp
    · have hsf : stopPred D π i acc = false := Bool.eq_false_iff.2 hstop
      rw [firstJumpTrace] at hjmp
      simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hjmp
      have hrv_lt : (queriedRedVerts π acc).card < 2 * 2 ^ (r - 7) := by
        simp only [stopPred, decide_eq_false_iff_not, not_or] at hsf
        omega
      cases hst : D.step i with
      | leaf _ =>
        simp only [hst] at hjmp
        cases hjmp
      | branch var zero one =>
        simp only [hst] at hjmp
        let nxt := branchNext (D := D) (stoneAssign π P ρ var) zero one
        have hnxt_lt : nxt.val < i.val := branchNext_lt _ zero one
        have hpre' : PrefixPath D D.start nxt (var :: acc).reverse := by
          rw [List.reverse_cons]
          dsimp only [nxt, branchNext]
          split_ifs
          · exact hpre.snoc_one hst
          · exact hpre.snoc_zero hst
        have hcont_eq : (if stoneAssign π P ρ var then
            firstJumpTrace D π P ρ ⟨one.val, Nat.lt_trans one.isLt i.isLt⟩ (var :: acc)
          else firstJumpTrace D π P ρ ⟨zero.val, Nat.lt_trans zero.isLt i.isLt⟩ (var :: acc)) =
            firstJumpTrace D π P ρ nxt (var :: acc) := by
          dsimp only [nxt, branchNext]
          split_ifs <;> rfl
        cases var with
        | inl p =>
          exact firstJumpProp_of_cont hsf hst
            (ih nxt hnxt_lt _ (by rw [queriedRedVerts_insert]; exact hrv)
              hpre' (hcont_eq.symm.trans hjmp))
            fun _ _ _ _ _ _ => ⟨rfl, fun _ _ h => by cases h⟩
        | inr stone =>
          dsimp only at hjmp
          cases hsv : stoneVert? π stone with
          | none =>
            simp only [hsv] at hjmp
            exact firstJumpProp_of_cont hsf hst
              (ih nxt hnxt_lt _ (by simp only [queriedRedVerts_insert, hsv]; exact hrv)
                hpre' (hcont_eq.symm.trans hjmp))
              fun δ _ _ _ _ _ =>
                ⟨by rw [stoneAssign_inr_notMem π _ ρ ((stoneVert?_eq_none_iff π).1 hsv),
                    stoneAssign_inr_notMem π P ρ ((stoneVert?_eq_none_iff π).1 hsv)],
                  fun (s' : Fin (2 ^ stoneBits r)) _ h he => by
                    rw [← Sum.inr.inj h, hsv] at he
                    cases he⟩
          | some v =>
            simp only [hsv] at hjmp
            by_cases hcb : isOnPath P v = true ∧
                (cleanBlocksAbove P (queriedRedVerts π acc) v).Nonempty
            · simp only [hcb] at hjmp
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hjmp
              have hjmem := Finset.max'_mem _ hcb.2
              refine ⟨hrv_lt, rfl, hcb.1, hjmem, fun j hj => Finset.le_max' _ j hj, subset_rfl,
                fun u hu huon => ?_, fun δ _ _ => ?_⟩
              · simp only [cleanBlocksAbove, Finset.mem_filter] at hjmem
                exact lt_of_lt_of_le hjmem.2.2.1 (Finset.min'_le _ _ (Finset.mem_insert_of_mem
                  (Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨hu, huon⟩, rfl⟩)))
              · rw [nthRedStep]
                simp only [hsf, Bool.false_eq_true, ↓reduceIte, hst, hsv, eq_self]
            · simp only [hcb, ↓reduceDIte] at hjmp
              have hv_eq : π v = stone := (stoneVert?_eq_some_iff π).1 hsv
              have hrv' : (queriedRedVerts π (.inr stone :: acc)).card ≤ 2 * 2 ^ (r - 7) := by
                simp only [queriedRedVerts_insert, hsv]
                exact (Finset.card_insert_le _ _).trans (by omega)
              refine firstJumpProp_of_cont hsf hst
                (ih nxt hnxt_lt _ hrv' hpre' (hcont_eq.symm.trans hjmp))
                fun δ hsub hcard hjcb hjgt hq => ⟨?_, fun _ _ _ _ => ?_⟩
              · have hv_mem : v ∈ rvBefore := hsub (by simp [queriedRedVerts_insert, hsv])
                rw [← hv_eq, stoneAssign_inr_image, stoneAssign_inr_image,
                  isOnPath_shiftBlock_eq_of_mem_rv hjcb hjgt hq hv_mem]
              · have hv_notin := not_mem_queriedRedVerts_of_readOnce hro hpre hst hv_eq
                have hins : insert v (queriedRedVerts π acc) ⊆ rvBefore := by
                  simpa only [queriedRedVerts_insert, hsv] using hsub
                finset_card

private theorem firstJumpTrace_props {r : ℕ} (_hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    {π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)} {P : XorPath r}
    {ρ : Fin (2 ^ stoneBits r) → Bool}
    {tStep jStar : ℕ} {wTarget : XorDagVertex r} {rvBefore : Finset (XorDagVertex r)}
    {nd : Fin D.size}
    (hjmp : firstJumpTrace D π P ρ D.start [] = some (tStep, jStar, wTarget, rvBefore, nd)) :
    tStep < 2 * 2 ^ (r - 7) ∧
    rvBefore.card = tStep ∧
    isOnPath P wTarget = true ∧
    jStar ∈ cleanBlocksAbove P rvBefore wTarget ∧
    (∀ j ∈ cleanBlocksAbove P rvBefore wTarget, j ≤ jStar) ∧
    (∀ u ∈ rvBefore, blockOfVertex r u < jStar → isOnPath P u = false) ∧
    (∀ δ : Fin (2 ^ r),
      (∀ u ∈ rvBefore, blockOfVertex r u < jStar →
        isOnPath (shiftBlock P jStar δ) u = false) →
      isOnPath (shiftBlock P jStar δ) wTarget = false →
      nthRedStep D π (stoneAssign π (shiftBlock P jStar δ) ρ) tStep D.start [] =
        some (nd, rvBefore, wTarget) ∧
      ∀ u ∈ rvBefore, isOnPath (shiftBlock P jStar δ) u = isOnPath P u) := by
  obtain ⟨ht, hcard, hwon, hjcb, hjmax, _, hjgt, hnth⟩ :=
    firstJumpTrace_props_aux hro D.start [] (by simp [queriedRedVerts]) (.refl _) hjmp
  refine ⟨ht, hcard, hwon, hjcb, hjmax, fun u hu hlt => ?_,
    fun δ hq hw => ⟨hnth δ hq hw, fun u hu => isOnPath_shiftBlock_eq_of_mem_rv hjcb hjgt hq hu⟩⟩
  cases hp : isOnPath P u
  · rfl
  · have := hjgt u hu hp
    omega

open scoped Classical in
private noncomputable def jumpGoodShifts {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (ρ : Fin (2 ^ stoneBits r) → Bool)
    (P : XorPath r) : Finset (Fin (2 ^ r)) :=
  match firstJumpTrace D π P ρ D.start [] with
  | none => ∅
  | some (_, jStar, wTarget, rvBefore, _) =>
    Finset.univ.filter fun δ : Fin (2 ^ r) =>
      (∀ u ∈ rvBefore, blockOfVertex r u < jStar → isOnPath (shiftBlock P jStar δ) u = false) ∧
      isOnPath (shiftBlock P jStar δ) wTarget = false

open scoped Classical in
private noncomputable def jumpFiber {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (ρ : Fin (2 ^ stoneBits r) → Bool)
    (P : XorPath r) : Finset (XorPath r) :=
  match firstJumpTrace D π P ρ D.start [] with
  | none => ∅
  | some (_, jStar, _, _, _) => (jumpGoodShifts D π ρ P).image (shiftBlock P jStar)

private theorem jumpFiber_card_ge {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (ρ : Fin (2 ^ stoneBits r) → Bool)
    {P : XorPath r} {tStep jStar : ℕ} {wTarget : XorDagVertex r}
    {rvBefore : Finset (XorDagVertex r)} {nd : Fin D.size}
    (hjmp : firstJumpTrace D π P ρ D.start [] = some (tStep, jStar, wTarget, rvBefore, nd)) :
    126 * 2 ^ (r - 7) ≤ (jumpFiber D π ρ P).card := by
  classical
  have hr : 0 < r := by omega
  obtain ⟨ht, hcard, -, hjcb, -, -⟩ := firstJumpTrace_props hr10 hro hjmp
  have hjB : jStar < 2 ^ (r - 2) := by
    simp only [cleanBlocksAbove, Finset.mem_filter, Finset.mem_range] at hjcb
    exact hjcb.1
  have hw_lt : blockOfVertex r wTarget < jStar := by
    simp only [cleanBlocksAbove, Finset.mem_filter] at hjcb
    exact hjcb.2.1
  have hfib_eq : (jumpFiber D π ρ P).card = (jumpGoodShifts D π ρ P).card := by
    simp only [jumpFiber, hjmp]
    exact Finset.card_image_of_injective _ (shiftBlock_inj hr P hjB)
  rw [hfib_eq]
  let badShifts : Finset (Fin (2 ^ r)) :=
    (rvBefore.filter fun u => blockOfVertex r u < jStar).biUnion
      (fun u => Finset.univ.filter fun δ => isOnPath (shiftBlock P jStar δ) u = true) ∪
      (Finset.univ.filter fun δ => isOnPath (shiftBlock P jStar δ) wTarget = true)
  have hgood_cover : Finset.univ ⊆ jumpGoodShifts D π ρ P ∪ badShifts := by
    intro δ _
    by_cases hg : δ ∈ jumpGoodShifts D π ρ P
    · exact Finset.mem_union_left _ hg
    · refine Finset.mem_union_right _ ?_
      simp only [jumpGoodShifts, hjmp, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
        Bool.not_eq_false] at hg
      by_cases hu : ∀ u ∈ rvBefore, blockOfVertex r u < jStar →
          isOnPath (shiftBlock P jStar δ) u = false
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg hu⟩)
      · push Not at hu
        obtain ⟨u, hu_mem, hu_lt, hu_on⟩ := hu
        exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, Finset.mem_filter.2 ⟨hu_mem, hu_lt⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false hu_on⟩⟩)
  have hbad_card : badShifts.card ≤ rvBefore.card + 1 := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine Finset.card_biUnion_le.trans ?_
      calc ∑ u ∈ rvBefore.filter fun u => blockOfVertex r u < jStar,
            (Finset.univ.filter fun δ => isOnPath (shiftBlock P jStar δ) u = true).card
          ≤ ∑ _u ∈ rvBefore.filter fun u => blockOfVertex r u < jStar, 1 :=
            Finset.sum_le_sum fun u hu => Finset.card_le_one.2 fun δ₁ h1 δ₂ h2 =>
              isOnPath_grid_lt_inj hr hjB (Finset.mem_filter.1 hu).2
                (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
        _ = (rvBefore.filter fun u => blockOfVertex r u < jStar).card := by
            simp only [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ rvBefore.card := Finset.card_filter_le _ _
    · exact Finset.card_le_one.2 fun δ₁ h1 δ₂ h2 =>
        isOnPath_grid_lt_inj hr hjB hw_lt (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hW : 2 ^ r = 128 * 2 ^ (r - 7) := by
    have : r = (r - 7) + 7 := by omega
    rw [this, pow_add, mul_comm]
    norm_num
  have hcard_u : (Finset.univ : Finset (Fin (2 ^ r))).card = 128 * 2 ^ (r - 7) := by
    rw [Finset.card_univ, Fintype.card_fin, hW]
  finset_card

open scoped Classical in
private theorem jumpFiber_pairwiseDisjoint {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (ρ : Fin (2 ^ stoneBits r) → Bool)
    (tStep : ℕ) :
    ((Finset.univ.filter fun P : XorPath r =>
        (firstJumpTrace D π P ρ D.start []).map Prod.fst = some tStep :
        Set (XorPath r))).PairwiseDisjoint (jumpFiber D π ρ) := by
  have hr : 0 < r := by omega
  intro P₁ hP₁ P₂ hP₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro Q hQ₁ hQ₂
  apply hne
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hP₁ hP₂
  rcases Option.map_eq_some_iff.1 hP₁ with ⟨⟨t₁, j₁, w₁, rv₁, nd₁⟩, hjmp₁, ht₁⟩
  rcases Option.map_eq_some_iff.1 hP₂ with ⟨⟨t₂, j₂, w₂, rv₂, nd₂⟩, hjmp₂, ht₂⟩
  dsimp only at ht₁ ht₂
  subst ht₁
  have h12 : t₂ = t₁ := ht₂
  subst h12
  simp only [jumpFiber, hjmp₁, hjmp₂, jumpGoodShifts, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and] at hQ₁ hQ₂
  obtain ⟨δ₁, ⟨hδ₁_rv, hδ₁_w⟩, rfl⟩ := hQ₁
  obtain ⟨δ₂, ⟨hδ₂_rv, hδ₂_w⟩, hQeq⟩ := hQ₂
  obtain ⟨_, _, hw₁_on, hjcb₁, hjmax₁, _, hprop₁⟩ := firstJumpTrace_props hr10 hro hjmp₁
  obtain ⟨_, _, hw₂_on, hjcb₂, hjmax₂, _, hprop₂⟩ := firstJumpTrace_props hr10 hro hjmp₂
  obtain ⟨hnth₁, hon₁⟩ := hprop₁ δ₁ hδ₁_rv hδ₁_w
  obtain ⟨hnth₂, hon₂⟩ := hprop₂ δ₂ hδ₂_rv hδ₂_w
  rw [hQeq, hnth₁] at hnth₂
  simp only [Option.some.injEq, Prod.mk.injEq] at hnth₂
  obtain ⟨hnd_eq, hrv_eq, hw_eq⟩ := hnth₂
  subst hnd_eq hrv_eq hw_eq
  have hcb_eq : cleanBlocksAbove P₁ rv₁ w₁ = cleanBlocksAbove P₂ rv₁ w₁ := by
    have hfilt : rv₁.filter (fun u => isOnPath P₁ u) = rv₁.filter (fun u => isOnPath P₂ u) := by
      ext u
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro hu
      rw [← hon₁ u hu, ← hQeq, hon₂ u hu]
    simp only [cleanBlocksAbove, hfilt]
  have hj_eq : j₁ = j₂ := le_antisymm (hjmax₂ j₁ (hcb_eq ▸ hjcb₁)) (hjmax₁ j₂ (hcb_eq.symm ▸ hjcb₂))
  subst hj_eq
  have hjB : j₁ < 2 ^ (r - 2) := by
    simp only [cleanBlocksAbove, Finset.mem_filter, Finset.mem_range] at hjcb₁
    exact hjcb₁.1
  have hw_lt : blockOfVertex r w₁ < j₁ := by
    simp only [cleanBlocksAbove, Finset.mem_filter] at hjcb₁
    exact hjcb₁.2.1
  have hP₁_eq : P₁ = shiftBlock (shiftBlock P₁ j₁ δ₁) j₁ δ₁ := (shiftBlock_idem P₁ j₁ δ₁).symm
  have hP₂_eq : P₂ = shiftBlock (shiftBlock P₁ j₁ δ₁) j₁ δ₂ := by
    rw [← hQeq]
    exact (shiftBlock_idem P₂ j₁ δ₂).symm
  have hδ_eq : δ₁ = δ₂ := isOnPath_grid_lt_inj hr hjB hw_lt (hP₁_eq ▸ hw₁_on) (hP₂_eq ▸ hw₂_on)
  rw [hP₁_eq, hP₂_eq, hδ_eq]

open scoped Classical in
private theorem jumpHit_card_le {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (ρ : Fin (2 ^ stoneBits r) → Bool) :
    (Finset.univ.filter fun P : XorPath r =>
      (firstJumpTrace D π P ρ D.start []).isSome).card * 63 ≤ Fintype.card (XorPath r) := by
  let T := 2 * 2 ^ (r - 7)
  let A := Finset.univ.filter fun P : XorPath r => (firstJumpTrace D π P ρ D.start []).isSome
  let slice := fun tStep : ℕ =>
    Finset.univ.filter fun P : XorPath r =>
      (firstJumpTrace D π P ρ D.start []).map Prod.fst = some tStep
  have hA_sub : A ⊆ (Finset.range T).biUnion slice := by
    intro P hP
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hP
    obtain ⟨⟨tStep, jStar, wTarget, rvBefore, nd⟩, hjmp⟩ := hP
    obtain ⟨ht, -⟩ := firstJumpTrace_props hr10 hro hjmp
    refine Finset.mem_biUnion.2 ⟨tStep, Finset.mem_range.2 ht, ?_⟩
    simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and, hjmp, Option.map_some]
  have hslice_bound : ∀ tStep ∈ Finset.range T,
      (slice tStep).card * (126 * 2 ^ (r - 7)) ≤ Fintype.card (XorPath r) := by
    intro tStep _
    have hcard_each : ∀ P ∈ slice tStep, 126 * 2 ^ (r - 7) ≤ (jumpFiber D π ρ P).card := by
      intro P hP
      simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hP
      rcases Option.map_eq_some_iff.1 hP with ⟨⟨_, _, _, _, _⟩, hjmp, _⟩
      exact jumpFiber_card_ge hr10 hro π ρ hjmp
    have hbi := Finset.card_biUnion (jumpFiber_pairwiseDisjoint hr10 hro π ρ tStep)
    have hle_sum : (slice tStep).card * (126 * 2 ^ (r - 7)) ≤
        ∑ P ∈ slice tStep, (jumpFiber D π ρ P).card := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hcard_each
    dsimp only [slice] at hle_sum
    exact hle_sum.trans (hbi.symm.trans_le (Finset.card_le_univ _))
  have hmul : A.card * 63 * (2 * 2 ^ (r - 7)) ≤
      Fintype.card (XorPath r) * (2 * 2 ^ (r - 7)) := by
    calc A.card * 63 * (2 * 2 ^ (r - 7))
        = A.card * (126 * 2 ^ (r - 7)) := by ring
      _ ≤ ((Finset.range T).biUnion slice).card * (126 * 2 ^ (r - 7)) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hA_sub)
      _ ≤ (∑ tStep ∈ Finset.range T, (slice tStep).card) * (126 * 2 ^ (r - 7)) :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ tStep ∈ Finset.range T, (slice tStep).card * (126 * 2 ^ (r - 7)) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _tStep ∈ Finset.range T, Fintype.card (XorPath r) :=
          Finset.sum_le_sum hslice_bound
      _ = T * Fintype.card (XorPath r) := by
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ = Fintype.card (XorPath r) * (2 * 2 ^ (r - 7)) := by rw [mul_comm]
  convert Nat.le_of_mul_le_mul_right hmul (by positivity)

/-! #### 5B.3. Rerouting lemma, leaf impossibility, and the `DeadRed` parity killer -/

private def mixNat (a b : ℕ) (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
    let rest := mixNat a b l r
    if (if r = 0 ∨ l ≤ r then a.testBit r else b.testBit r) then rest ^^^ 2 ^ r else rest

private theorem mixNat_lt {a b l r : ℕ} : mixNat a b l r < 2 ^ r := by
  induction r with
  | zero => simp only [mixNat, pow_zero, Nat.zero_lt_one]
  | succ r ih =>
    simp only [mixNat]
    have hpow : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self r)
    by_cases h : (if r = 0 ∨ l ≤ r then a.testBit r else b.testBit r) = true
    · simp only [h, ↓reduceIte]
      exact Nat.xor_lt_two_pow (ih.trans hpow) hpow
    · have hf : (if r = 0 ∨ l ≤ r then a.testBit r else b.testBit r) = false :=
        Bool.eq_false_iff.2 h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      exact ih.trans hpow

private theorem mixNat_testBit {a b l r k : ℕ} :
    (mixNat a b l r).testBit k =
      if k < r then (if k = 0 ∨ l ≤ k then a.testBit k else b.testBit k) else false := by
  induction r with
  | zero => simp only [mixNat, Nat.zero_testBit, Nat.not_lt_zero, ↓reduceIte]
  | succ r ih =>
    simp only [mixNat]
    by_cases hbit : (if r = 0 ∨ l ≤ r then a.testBit r else b.testBit r) = true
    · simp only [hbit, ↓reduceIte, Nat.testBit_xor, Nat.testBit_two_pow, ih]
      by_cases hkr : k = r
      · subst hkr
        simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Bool.false_xor]
        exact hbit.symm
      · have hne : ¬ r = k := Ne.symm hkr
        simp only [hne, decide_false, Bool.xor_false]
        by_cases hlt : k < r
        · have hlt1 : k < r + 1 := Nat.lt_succ_of_lt hlt
          simp only [hlt, hlt1, ↓reduceIte]
        · have hn1 : ¬ (k < r + 1) := by omega
          simp only [hlt, hn1, ↓reduceIte]
    · have hbitf : (if r = 0 ∨ l ≤ r then a.testBit r else b.testBit r) = false :=
        Bool.eq_false_iff.2 hbit
      simp only [hbitf, Bool.false_eq_true, ↓reduceIte, ih]
      by_cases hkr : k = r
      · subst hkr
        simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self]
        exact hbitf.symm
      · by_cases hlt : k < r
        · have hlt1 : k < r + 1 := Nat.lt_succ_of_lt hlt
          simp only [hlt, hlt1, ↓reduceIte]
        · have hn1 : ¬ (k < r + 1) := by omega
          simp only [hlt, hn1, ↓reduceIte]

private def mixMask (r l : ℕ) (a b : Fin (2 ^ r)) : Fin (2 ^ r) :=
  ⟨mixNat a.val b.val l r, mixNat_lt⟩

private theorem mixMask_testBit {r l : ℕ} (a b : Fin (2 ^ r)) (i : Fin r) :
    (mixMask r l a b).val.testBit i.val =
      if i.val = 0 ∨ l ≤ i.val then a.val.testBit i.val else b.val.testBit i.val := by
  simp only [mixMask, mixNat_testBit, i.isLt, ↓reduceIte]

private def mixPairEquiv (r l : ℕ) : Fin (2 ^ r) × Fin (2 ^ r) ≃ Fin (2 ^ r) × Fin (2 ^ r) where
  toFun p := (mixMask r l p.1 p.2, mixMask r l p.2 p.1)
  invFun p := (mixMask r l p.1 p.2, mixMask r l p.2 p.1)
  left_inv := fun ⟨a, b⟩ => by
    ext
    · apply eq_of_forall_testBit_lt (mixMask r l _ _).isLt a.isLt
      intro i
      simp only [mixMask_testBit]
      split_ifs <;> rfl
    · apply eq_of_forall_testBit_lt (mixMask r l _ _).isLt b.isLt
      intro i
      simp only [mixMask_testBit]
      split_ifs <;> rfl
  right_inv := fun ⟨a, b⟩ => by
    ext
    · apply eq_of_forall_testBit_lt (mixMask r l _ _).isLt a.isLt
      intro i
      simp only [mixMask_testBit]
      split_ifs <;> rfl
    · apply eq_of_forall_testBit_lt (mixMask r l _ _).isLt b.isLt
      intro i
      simp only [mixMask_testBit]
      split_ifs <;> rfl

private def reroutePath {r : ℕ} (P : XorPath r) (jStar : ℕ) (y v_x : Fin (2 ^ r)) : XorPath r where
  xTop := P.xTop
  steps k :=
    if (jStar + 1) * r ≤ k.val then P.steps k
    else if jStar * r ≤ k.val then
      Bool.xor ((pathGrid P ((jStar + 1) * r)).val.testBit (k.val % r)) (y.val.testBit (k.val % r))
    else if 2 * r ≤ k.val then false
    else if r ≤ k.val then
      if k.val = r then Bool.xor (y.val.testBit 0) (v_x.val.testBit 0) else false
    else if 1 ≤ k.val then
      Bool.xor (y.val.testBit k.val) (v_x.val.testBit k.val)
    else false

private theorem pathGrid_reroutePath_of_ge {r : ℕ} (P : XorPath r) (jStar : ℕ)
    (y v_x : Fin (2 ^ r)) :
    ∀ l, (jStar + 1) * r ≤ l → pathGrid (reroutePath P jStar y v_x) l = pathGrid P l := by
  intro l hl
  have hind : ∀ d l, d = 2 ^ (r - 2) * r - l → (jStar + 1) * r ≤ l →
      pathGrid (reroutePath P jStar y v_x) l = pathGrid P l := by
    intro d
    induction d with
    | zero =>
      intro l hd hl
      have hge : 2 ^ (r - 2) * r ≤ l := by omega
      conv_lhs => rw [pathGrid]; simp only [not_lt.2 hge, ↓reduceDIte]
      conv_rhs => rw [pathGrid]; simp only [not_lt.2 hge, ↓reduceDIte]
      rfl
    | succ d ih =>
      intro l hd hl
      by_cases hlt : l < 2 ^ (r - 2) * r
      · rw [pathGrid_step (reroutePath P jStar y v_x) hlt, pathGrid_step P hlt]
        have hstep : (reroutePath P jStar y v_x).steps ⟨l, hlt⟩ = P.steps ⟨l, hlt⟩ := by
          simp only [reroutePath, hl, ↓reduceIte]
        have hnext := ih (l + 1) (by omega) (by omega)
        simp only [hstep, hnext]
      · conv_lhs => rw [pathGrid]; simp only [hlt, ↓reduceDIte]
        conv_rhs => rw [pathGrid]; simp only [hlt, ↓reduceDIte]
        rfl
  exact hind _ l rfl hl

private theorem isOnPath_reroutePath_gt {r : ℕ} {P : XorPath r} {jStar : ℕ}
    {y v_x : Fin (2 ^ r)} {v : XorDagVertex r} (hv : jStar < blockOfVertex r v) :
    isOnPath (reroutePath P jStar y v_x) v = isOnPath P v := by
  cases v with
  | grid l x =>
    simp only [isOnPath,
      pathGrid_reroutePath_of_ge P jStar y v_x l.val (le_grid_level_of_block_lt hv)]
  | tree d i => rfl

private theorem pathGrid_reroutePath_topBlock {r : ℕ} (hr : 0 < r) (P : XorPath r)
    {jStar : ℕ} (hj : jStar < 2 ^ (r - 2)) (y v_x : Fin (2 ^ r)) :
    pathGrid (reroutePath P jStar y v_x) (jStar * r) = y := by
  have hind : ∀ d l, d = (jStar + 1) * r - l → jStar * r ≤ l → l ≤ (jStar + 1) * r → ∀ i,
      (pathGrid (reroutePath P jStar y v_x) l).val.testBit i =
        if i < r ∧ jStar * r + i ≥ l then y.val.testBit i
        else (pathGrid P ((jStar + 1) * r)).val.testBit i := by
    intro d
    induction d with
    | zero =>
      intro l hd h1 h2 i
      have hl : l = (jStar + 1) * r := by omega
      subst hl
      rw [pathGrid_reroutePath_of_ge P jStar y v_x _ le_rfl]
      by_cases hir : i < r
      · have hnot : ¬ (jStar * r + i ≥ (jStar + 1) * r) := by nlinarith only [hir]
        simp only [hir, hnot, and_false, ↓reduceIte]
      · simp only [hir, false_and, ↓reduceIte]
    | succ d ih =>
      intro l hd h1 h2 i
      have hlt_blk : l < (jStar + 1) * r := by omega
      have hlt_top : l < 2 ^ (r - 2) * r := by nlinarith only [hlt_blk, hj, hr]
      rw [pathGrid_step (reroutePath P jStar y v_x) hlt_top]
      have hstep : (reroutePath P jStar y v_x).steps ⟨l, hlt_top⟩ =
          Bool.xor ((pathGrid P ((jStar + 1) * r)).val.testBit (l % r)) (y.val.testBit (l % r)) :=
              by
        simp only [reroutePath, not_le.2 hlt_blk, h1, ↓reduceIte]
      have hnext := ih (l + 1) (by omega) (by omega) (by omega) i
      have hmod : l = jStar * r + l % r := by
        have hdiv : l / r = jStar := by rw [Nat.div_eq_of_lt_le] <;> nlinarith only [h1, hlt_blk]
        have := Nat.div_add_mod l r
        rw [hdiv, mul_comm r jStar] at this
        omega
      have hmod_lt : l % r < r := Nat.mod_lt l hr
      have hnext_b : (pathGrid (reroutePath P jStar y v_x) (l + 1)).val.testBit (l % r) =
          (pathGrid P ((jStar + 1) * r)).val.testBit (l % r) := by
        have := ih (l + 1) (by omega) (by omega) (by omega) (l % r)
        have hnot : ¬ (jStar * r + l % r ≥ l + 1) := by omega
        simpa only [hmod_lt, hnot, and_false, ↓reduceIte] using this
      rw [hstep]
      by_cases hi : i = l % r
      · subst hi
        have hge : l % r < r ∧ jStar * r + l % r ≥ l := ⟨hmod_lt, by omega⟩
        simp only [hge, and_self, ↓reduceIte]
        cases hst : Bool.xor ((pathGrid P ((jStar + 1) * r)).val.testBit (l % r))
            (y.val.testBit (l % r))
        · simp only [Bool.false_eq_true, ↓reduceIte, hnext_b]
          cases ha : (pathGrid P ((jStar + 1) * r)).val.testBit (l % r) <;>
            cases hb : y.val.testBit (l % r) <;>
            simp only [ha, hb] at hst ⊢ <;> revert hst <;> decide
        · simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_two_pow, decide_true, hnext_b]
          cases ha : (pathGrid P ((jStar + 1) * r)).val.testBit (l % r) <;>
            cases hb : y.val.testBit (l % r) <;>
            simp only [ha, hb] at hst ⊢ <;> revert hst <;> decide
      · have hne : ¬ l % r = i := Ne.symm hi
        have heq_ge : (i < r ∧ jStar * r + i ≥ l + 1) ↔ (i < r ∧ jStar * r + i ≥ l) := by omega
        cases hst : Bool.xor ((pathGrid P ((jStar + 1) * r)).val.testBit (l % r))
            (y.val.testBit (l % r))
        · simp only [Bool.false_eq_true, ↓reduceIte, hnext, heq_ge]
        · simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_two_pow, hne, decide_false,
            Bool.xor_false, hnext, heq_ge]
  apply Fin.ext
  apply eq_of_forall_testBit_lt (pathGrid (reroutePath P jStar y v_x) (jStar * r)).isLt y.isLt
  intro i
  rw [hind _ (jStar * r) rfl le_rfl (by nlinarith only []) i.val]
  have hge : i.val < r ∧ jStar * r + i.val ≥ jStar * r := ⟨i.isLt, Nat.le_add_right _ _⟩
  simp only [hge, and_self, ↓reduceIte]

private theorem pathGrid_reroutePath_col {r : ℕ} (hr : 0 < r) (P : XorPath r)
    {jStar : ℕ} (_hj2 : 2 ≤ jStar) (hj : jStar < 2 ^ (r - 2)) (y v_x : Fin (2 ^ r)) :
    ∀ l, r + 1 ≤ l → l ≤ jStar * r → pathGrid (reroutePath P jStar y v_x) l = y := by
  have hind : ∀ d l, d = jStar * r - l → r + 1 ≤ l → l ≤ jStar * r →
      pathGrid (reroutePath P jStar y v_x) l = y := by
    intro d
    induction d with
    | zero =>
      intro l hd h1 h2
      have heq : l = jStar * r := by omega
      subst heq
      exact pathGrid_reroutePath_topBlock hr P hj y v_x
    | succ d ih =>
      intro l hd h1 h2
      have hlt_j : l < jStar * r := by omega
      have hlt_j1 : l < (jStar + 1) * r := by nlinarith only [hlt_j]
      have hlt_top : l < 2 ^ (r - 2) * r := by nlinarith only [hlt_j, hj, hr]
      rw [pathGrid_step (reroutePath P jStar y v_x) hlt_top]
      have hstep : (reroutePath P jStar y v_x).steps ⟨l, hlt_top⟩ = false := by
        by_cases h2r : 2 * r ≤ l
        · simp only [reroutePath, not_le.2 hlt_j1, not_le.2 hlt_j, h2r, ↓reduceIte]
        · have h1r : r ≤ l := by omega
          have hne_r : l ≠ r := by omega
          simp only [reroutePath, not_le.2 hlt_j1, not_le.2 hlt_j, h2r, h1r, hne_r, ↓reduceIte]
      simp only [hstep, Bool.false_eq_true, ↓reduceIte]
      exact ih (l + 1) (by omega) (by omega) (by omega)
  exact fun l h1 h2 => hind _ l rfl h1 h2

private theorem pathGrid_reroutePath_r {r : ℕ} (hr : 0 < r) (P : XorPath r)
    {jStar : ℕ} (hj2 : 2 ≤ jStar) (hj : jStar < 2 ^ (r - 2)) (y v_x : Fin (2 ^ r)) :
    pathGrid (reroutePath P jStar y v_x) r = mixMask r r v_x y := by
  have hr_top : r < 2 ^ (r - 2) * r := by nlinarith only [hj2, hj, hr]
  have hj_lt1 : r < (jStar + 1) * r := by nlinarith only [hj2, hr]
  have hj_lt0 : r < jStar * r := by nlinarith only [hj2, hr]
  have hr2 : ¬ 2 * r ≤ r := by omega
  rw [pathGrid_step (reroutePath P jStar y v_x) hr_top,
    pathGrid_reroutePath_col hr P hj2 hj y v_x (r + 1) le_rfl (by nlinarith only [hj2, hr])]
  have hstep : (reroutePath P jStar y v_x).steps ⟨r, hr_top⟩ =
      Bool.xor (y.val.testBit 0) (v_x.val.testBit 0) := by
    simp only [reroutePath, not_le.2 hj_lt1, not_le.2 hj_lt0, hr2, le_refl r, ↓reduceIte]
  rw [hstep]
  apply Fin.ext
  apply eq_of_forall_testBit_lt
  · split_ifs
    · exact Nat.xor_lt_two_pow y.isLt (Nat.pow_lt_pow_right one_lt_two (Nat.mod_lt r hr))
    · exact y.isLt
  · exact (mixMask r r v_x y).isLt
  · intro i
    rw [mixMask_testBit]
    have hmod0 : r % r = 0 := Nat.mod_self r
    have hge_r : ¬ (r ≤ i.val) := not_le.2 i.isLt
    simp only [hge_r, or_false]
    by_cases hi0 : i.val = 0
    · simp only [hi0, ↓reduceIte, hmod0]
      cases hst : Bool.xor (y.val.testBit 0) (v_x.val.testBit 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hy : y.val.testBit 0 <;> cases hv : v_x.val.testBit 0 <;>
          simp only [hy, hv] at hst ⊢ <;> revert hst <;> decide
      · simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_two_pow, decide_true]
        cases hy : y.val.testBit 0 <;> cases hv : v_x.val.testBit 0 <;>
          simp only [hy, hv] at hst ⊢ <;> revert hst <;> decide
    · have hne0 : ¬ 0 = i.val := Ne.symm hi0
      simp only [hi0, ↓reduceIte, hmod0]
      split_ifs
      · simp only [Nat.testBit_xor, Nat.testBit_two_pow, hne0, decide_false, Bool.xor_false]
      · rfl

private theorem pathGrid_reroutePath_low {r : ℕ} (hr : 0 < r) (P : XorPath r)
    {jStar : ℕ} (hj2 : 2 ≤ jStar) (hj : jStar < 2 ^ (r - 2)) (y v_x : Fin (2 ^ r)) :
    ∀ l, 1 ≤ l → l ≤ r → pathGrid (reroutePath P jStar y v_x) l = mixMask r l v_x y := by
  have hind : ∀ d l, d = r - l → 1 ≤ l → l ≤ r →
      pathGrid (reroutePath P jStar y v_x) l = mixMask r l v_x y := by
    intro d
    induction d with
    | zero =>
      intro l hd h1 h2
      have heq : l = r := by omega
      subst heq
      exact pathGrid_reroutePath_r hr P hj2 hj y v_x
    | succ d ih =>
      intro l hd h1 h2
      have hl_lt : l < r := by omega
      have htop : l < 2 ^ (r - 2) * r := by nlinarith only [hl_lt, hj2, hj, hr]
      rw [pathGrid_step (reroutePath P jStar y v_x) htop,
        ih (l + 1) (by omega) (by omega) (by omega)]
      have hstep : (reroutePath P jStar y v_x).steps ⟨l, htop⟩ =
          Bool.xor (y.val.testBit l) (v_x.val.testBit l) := by
        have hn1 : ¬ (jStar + 1) * r ≤ l := by nlinarith only [hl_lt, hj2, hr]
        have hn2 : ¬ jStar * r ≤ l := by nlinarith only [hl_lt, hj2, hr]
        have hn3 : ¬ 2 * r ≤ l := by omega
        have hn4 : ¬ r ≤ l := by omega
        simp only [reroutePath, hn1, hn2, hn3, hn4, h1, ↓reduceIte]
      rw [hstep]
      apply Fin.ext
      apply eq_of_forall_testBit_lt
      · split_ifs
        · exact Nat.xor_lt_two_pow (mixMask r (l + 1) v_x y).isLt
            (Nat.pow_lt_pow_right one_lt_two (Nat.mod_lt l hr))
        · exact (mixMask r (l + 1) v_x y).isLt
      · exact (mixMask r l v_x y).isLt
      · intro i
        rw [mixMask_testBit]
        have hmod : l % r = l := Nat.mod_eq_of_lt hl_lt
        by_cases hil : i.val = l
        · have hge_l : i.val = 0 ∨ l ≤ i.val := Or.inr (by omega)
          have hnot_l1 : ¬ (i.val = 0 ∨ l + 1 ≤ i.val) := by omega
          simp only [hge_l, ↓reduceIte, hmod]
          have hnext_b : (mixMask r (l + 1) v_x y).val.testBit l = y.val.testBit l := by
            have := mixMask_testBit (r := r) (l := l + 1) v_x y ⟨l, hl_lt⟩
            simpa only [hil ▸ hnot_l1, ↓reduceIte] using this
          cases hst : Bool.xor (y.val.testBit l) (v_x.val.testBit l)
          · simp only [Bool.false_eq_true, ↓reduceIte, hil, hnext_b]
            cases hy : y.val.testBit l <;> cases hv : v_x.val.testBit l <;>
              simp only [hy, hv] at hst ⊢ <;> revert hst <;> decide
          · simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_two_pow, hil, decide_true, hnext_b]
            cases hy : y.val.testBit l <;> cases hv : v_x.val.testBit l <;>
              simp only [hy, hv] at hst ⊢ <;> revert hst <;> decide
        · have hne : ¬ l = i.val := Ne.symm hil
          have heq : (i.val = 0 ∨ l + 1 ≤ i.val) ↔ (i.val = 0 ∨ l ≤ i.val) := by omega
          have hnext_b : (mixMask r (l + 1) v_x y).val.testBit i.val =
              if i.val = 0 ∨ l ≤ i.val then v_x.val.testBit i.val else y.val.testBit i.val := by
            rw [mixMask_testBit]
            simp only [heq]
          simp only [hmod]
          cases hst : Bool.xor (y.val.testBit l) (v_x.val.testBit l)
          · simp only [Bool.false_eq_true, ↓reduceIte, hnext_b]
          · simp only [↓reduceIte, Nat.testBit_xor, Nat.testBit_two_pow, hne, decide_false,
              Bool.xor_false, hnext_b]
  exact fun l h1 h2 => hind _ l rfl h1 h2

private theorem pathGrid_reroutePath_one {r : ℕ} (hr : 0 < r) (P : XorPath r)
    {jStar : ℕ} (hj2 : 2 ≤ jStar) (hj : jStar < 2 ^ (r - 2)) (y v_x : Fin (2 ^ r)) :
    pathGrid (reroutePath P jStar y v_x) 1 = v_x := by
  rw [pathGrid_reroutePath_low hr P hj2 hj y v_x 1 le_rfl hr]
  apply Fin.ext
  apply eq_of_forall_testBit_lt (mixMask r 1 v_x y).isLt v_x.isLt
  intro i
  rw [mixMask_testBit]
  have h1 : i.val = 0 ∨ 1 ≤ i.val := by omega
  simp only [h1, ↓reduceIte]

private theorem reroute_badPairs_card_le {r : ℕ} (_hr10 : 10 ≤ r) (P : XorPath r)
    (R : Finset (XorDagVertex r)) {jStar : ℕ} (hj2 : 2 ≤ jStar) (hjB : jStar < 2 ^ (r - 2))
    (hclean : ∀ u ∈ R, blockOfVertex r u ≠ jStar) :
    haveI : DecidablePred fun p : Fin (2 ^ r) × Fin (2 ^ r) =>
      ∃ u ∈ R, blockOfVertex r u ≤ jStar ∧ isOnPath (reroutePath P jStar p.2 p.1) u = true :=
      Classical.decPred _
    (Finset.univ.filter fun p : Fin (2 ^ r) × Fin (2 ^ r) =>
      ∃ u ∈ R, blockOfVertex r u ≤ jStar ∧
        isOnPath (reroutePath P jStar p.2 p.1) u = true).card ≤ R.card * 2 ^ r := by
  classical
  have hr : 0 < r := by omega
  let sliceU : XorDagVertex r → Finset (Fin (2 ^ r) × Fin (2 ^ r)) := fun u =>
    Finset.univ.filter fun p =>
      blockOfVertex r u ≤ jStar ∧ isOnPath (reroutePath P jStar p.2 p.1) u = true
  have hsub : (Finset.univ.filter fun p : Fin (2 ^ r) × Fin (2 ^ r) =>
      ∃ u ∈ R, blockOfVertex r u ≤ jStar ∧
        isOnPath (reroutePath P jStar p.2 p.1) u = true) ⊆ R.biUnion sliceU := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨u, huR, hule, hon⟩ := hp
    refine Finset.mem_biUnion.2 ⟨u, huR, ?_⟩
    simp only [sliceU, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hule, hon⟩
  refine (Finset.card_le_card (by convert hsub)).trans (Finset.card_biUnion_le.trans ?_)
  calc ∑ u ∈ R, (sliceU u).card
      ≤ ∑ _u ∈ R, 2 ^ r := by
        refine Finset.sum_le_sum fun u huR => ?_
        have hne_j : blockOfVertex r u ≠ jStar := hclean u huR
        cases u with
        | tree d i =>
          have hgt : ¬ blockOfVertex r (.tree d i) ≤ jStar := by
            simp only [blockOfVertex]; omega
          simp only [sliceU, hgt, false_and, Finset.filter_false, Finset.card_empty, Nat.zero_le]
        | grid l x_u =>
          by_cases hule : blockOfVertex r (.grid l x_u) ≤ jStar
          · have hl_lt : l.val < jStar * r := by
              have hlt : blockOfVertex r (.grid l x_u) < jStar := lt_of_le_of_ne hule hne_j
              simp only [blockOfVertex] at hlt
              exact Nat.lt_mul_of_div_lt hlt hr
            rcases Nat.eq_zero_or_pos l.val with hl0 | hl1
            · have hoff : ∀ p : Fin (2 ^ r) × Fin (2 ^ r),
                  isOnPath (reroutePath P jStar p.2 p.1) (.grid l x_u) = false := fun p => by
                simp only [isOnPath, hl0, decide_eq_false_iff_not]
                omega
              simp only [sliceU]
              have hemp : (Finset.univ.filter fun p : Fin (2 ^ r) × Fin (2 ^ r) =>
                  blockOfVertex r (.grid l x_u) ≤ jStar ∧
                    isOnPath (reroutePath P jStar p.2 p.1) (.grid l x_u) = true) = ∅ := by
                ext p; simp only [Finset.mem_filter, Finset.mem_univ, hoff p,
                  Bool.false_eq_true, and_false, Finset.notMem_empty]
              rw [hemp, Finset.card_empty]; exact Nat.zero_le _
            · by_cases hlr : l.val ≤ r
              · have hinj : sliceU (.grid l x_u) ⊆
                    Finset.univ.filter fun p : Fin (2 ^ r) × Fin (2 ^ r) =>
                      (mixPairEquiv r l.val p).1 = x_u := by
                  intro p hp
                  simp only [sliceU, Finset.mem_filter, Finset.mem_univ, true_and, isOnPath,
                    decide_eq_true_eq] at hp
                  rw [Finset.mem_filter]
                  refine ⟨Finset.mem_univ _, ?_⟩
                  dsimp only [mixPairEquiv, Equiv.coe_fn_mk]
                  rw [← pathGrid_reroutePath_low hr P hj2 hjB p.2 p.1 l.val hl1 hlr]
                  exact hp.2.2.symm
                refine (Finset.card_le_card hinj).trans ?_
                have himg : (Finset.univ.filter fun p : Fin (2 ^ r) × Fin (2 ^ r) =>
                    (mixPairEquiv r l.val p).1 = x_u).card =
                    (Finset.univ.filter fun q : Fin (2 ^ r) × Fin (2 ^ r) => q.1 = x_u).card := by
                  refine Finset.card_bij (fun p _ => mixPairEquiv r l.val p) ?_ ?_ ?_
                  · intro p hp
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
                    exact hp
                  · intro p₁ _ p₂ _ h
                    exact (mixPairEquiv r l.val).injective h
                  · intro q hq
                    refine ⟨(mixPairEquiv r l.val).symm q, ?_,
                      (mixPairEquiv r l.val).apply_symm_apply q⟩
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                      Equiv.apply_symm_apply] at hq ⊢
                    exact hq
                rw [himg]
                have hprod : (Finset.univ.filter fun q : Fin (2 ^ r) × Fin (2 ^ r) =>
                    q.1 = x_u) = ({x_u} : Finset _) ×ˢ Finset.univ := by
                  ext q
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
                    Finset.mem_singleton, and_true]
                rw [hprod, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
                  Fintype.card_fin]
              · have hgt_r : r + 1 ≤ l.val := by omega
                have hsub_col : sliceU (.grid l x_u) ⊆
                    (Finset.univ : Finset (Fin (2 ^ r))) ×ˢ ({x_u} : Finset _) := by
                  intro p hp
                  simp only [sliceU, Finset.mem_filter, Finset.mem_univ, true_and, isOnPath,
                    decide_eq_true_eq] at hp
                  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_singleton, true_and]
                  rw [← pathGrid_reroutePath_col hr P hj2 hjB p.2 p.1 l.val hgt_r hl_lt.le]
                  exact hp.2.2.symm
                refine (Finset.card_le_card hsub_col).trans ?_
                rw [Finset.card_product, Finset.card_singleton, mul_one, Finset.card_univ,
                  Fintype.card_fin]
          · simp only [sliceU, hule, false_and, Finset.filter_false, Finset.card_empty, Nat.zero_le]
    _ = R.card * 2 ^ r := by simp only [Finset.sum_const, smul_eq_mul]

private theorem exists_clean_block_for_reroute {r : ℕ} (_hr10 : 10 ≤ r)
    (R : Finset (XorDagVertex r)) (hR : R.card < 28 * 2 ^ (r - 7) - 2) :
    ∃ jStar, 2 ≤ jStar ∧ jStar < 28 * 2 ^ (r - 7) ∧ ∀ u ∈ R, blockOfVertex r u ≠ jStar := by
  let blocks := R.image (blockOfVertex r)
  let interval := Finset.Ico 2 (28 * 2 ^ (r - 7))
  have hlt : blocks.card < interval.card := by
    have h1 : blocks.card ≤ R.card := Finset.card_image_le
    rw [Nat.card_Ico]
    omega
  obtain ⟨jStar, hj_int, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [interval, Finset.mem_Ico] at hj_int
  refine ⟨jStar, hj_int.1, hj_int.2, fun u hu heq => ?_⟩
  exact hj_not (Finset.mem_image.2 ⟨u, hu, heq⟩)

private theorem reroutePath_agree_on_trace {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    {π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)} {P : XorPath r} {ρ : Fin (2 ^ stoneBits r) → Bool}
    (hnone : firstJumpTrace D π P ρ D.start [] = none)
    {jStar : ℕ} {v_x y : Fin (2 ^ r)}
    (_hj2 : 2 ≤ jStar) (hjlt : jStar < 28 * 2 ^ (r - 7))
    (hclean : ∀ u ∈ queriedRedVerts π
        (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2,
      blockOfVertex r u ≠ jStar)
    (havoid : ∀ u ∈ queriedRedVerts π
        (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2,
      blockOfVertex r u ≤ jStar → isOnPath (reroutePath P jStar y v_x) u = false) :
    ∀ var ∈ (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2,
      stoneAssign π (reroutePath P jStar y v_x) ρ var = stoneAssign π P ρ var := by
  intro var hvar
  cases var with
  | inl p => rfl
  | inr stone =>
    by_cases hs : ∃ u, π u = stone
    · obtain ⟨u, rfl⟩ := hs
      rw [stoneAssign_inr_image, stoneAssign_inr_image]
      have huR : u ∈ queriedRedVerts π
          (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2 := by
        simp only [queriedRedVerts, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hvar
      rcases lt_or_gt_of_ne (hclean u huR) with hlt | hgt
      · have hP'f := havoid u huR hlt.le
        have hPf := not_isOnPath_of_firstJumpTrace_none hr10 hnone u huR (by omega)
        rw [hP'f, hPf]
      · rw [isOnPath_reroutePath_gt hgt]
    · rw [stoneAssign_inr_notMem π (reroutePath P jStar y v_x) ρ (fun u hu => hs ⟨u, hu⟩),
        stoneAssign_inr_notMem π P ρ (fun u hu => hs ⟨u, hu⟩)]

private theorem exists_clean_block_and_badPairs {r : ℕ} (hr10 : 10 ≤ r) (P : XorPath r)
    (R : Finset (XorDagVertex r)) (hR_le : R.card ≤ 2 * 2 ^ (r - 7)) :
    ∃ jStar : ℕ, 2 ≤ jStar ∧ jStar < 28 * 2 ^ (r - 7) ∧
      (∀ u ∈ R, blockOfVertex r u ≠ jStar) ∧
      (Finset.univ.filter fun p : Fin (2 ^ r) × Fin (2 ^ r) =>
        ∃ u ∈ R, blockOfVertex r u ≤ jStar ∧
          isOnPath (reroutePath P jStar p.2 p.1) u = true).card ≤ R.card * 2 ^ r := by
  classical
  have ht8 : 8 ≤ 2 ^ (r - 7) := by
    have : 2 ^ 3 ≤ 2 ^ (r - 7) := Nat.pow_le_pow_right two_pos (by omega)
    omega
  obtain ⟨jStar, hj2, hj_lt28, hclean⟩ := exists_clean_block_for_reroute hr10 R (by omega)
  have hB := two_pow_sub_two_eq hr10
  refine ⟨jStar, hj2, hj_lt28, hclean, ?_⟩
  convert reroute_badPairs_card_le hr10 P R hj2 (by omega) hclean

private theorem reroute_exists_avoiding {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool)
    (forbid : Finset (Fin (2 ^ r))) (hforbid : forbid.card ≤ 32 * 2 ^ (r - 7) + 1) :
    let tr := tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []
    let R := queriedRedVerts π tr.2
    ∃ (jStar : ℕ) (v_x y : Fin (2 ^ r)),
      2 ≤ jStar ∧ jStar < 28 * 2 ^ (r - 7) ∧ v_x ∉ forbid ∧
      (∀ u ∈ R, blockOfVertex r u ≠ jStar) ∧
      (∀ u ∈ R, blockOfVertex r u ≤ jStar → isOnPath (reroutePath P jStar y v_x) u = false) := by
  classical
  let tr := tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []
  let R := queriedRedVerts π tr.2
  have hR_le : R.card ≤ 2 * 2 ^ (r - 7) :=
    (tracePrefix_stop_card_le hr10 D π (stoneAssign π P ρ)).2
  obtain ⟨jStar, hj2, hj_lt28, hclean, hbad⟩ := exists_clean_block_and_badPairs hr10 P R hR_le
  let T : Finset (Fin (2 ^ r)) := Finset.univ \ forbid
  have hW : 2 ^ r = 128 * 2 ^ (r - 7) := by
    have : r = (r - 7) + 7 := by omega
    rw [this, pow_add, mul_comm]
    norm_num
  have hT_card : R.card < T.card := by
    have h1 : 1 ≤ 2 ^ (r - 7) := Nat.one_le_two_pow
    have hu : (Finset.univ : Finset (Fin (2 ^ r))).card = 2 ^ r := by simp
    dsimp only [T]
    finset_card
  let badPairs := Finset.univ.filter fun p : Fin (2 ^ r) × Fin (2 ^ r) =>
    ∃ u ∈ R, blockOfVertex r u ≤ jStar ∧ isOnPath (reroutePath P jStar p.2 p.1) u = true
  have hgood_lt : badPairs.card < (T ×ˢ (Finset.univ : Finset (Fin (2 ^ r)))).card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact hbad.trans_lt (Nat.mul_lt_mul_of_pos_right hT_card (Nat.two_pow_pos r))
  obtain ⟨⟨v_x, y⟩, hxy_mem, hxy_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hgood_lt
  simp only [Finset.mem_product, Finset.mem_univ, and_true, T, Finset.mem_sdiff,
    true_and] at hxy_mem
  simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
    not_and, Bool.not_eq_true] at hxy_not
  exact ⟨jStar, v_x, y, hj2, hj_lt28, hxy_mem, hclean, hxy_not⟩

private theorem no_leaf_of_not_jump {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (_hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause
      (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r)))
    {π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)} {P : XorPath r} {ρ : Fin (2 ^ stoneBits r) → Bool}
    (hnone : firstJumpTrace D π P ρ D.start [] = none) :
    let tr := tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []
    stopPred D π tr.1 tr.2 = true := by
  classical
  have hr : 0 < r := by omega
  let tr := tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []
  obtain ⟨suff, hres, _, heval, hterm⟩ :=
    tracePrefix_spec D (stopPred D π) (stoneAssign π P ρ) D.start []
  rcases hterm with hstop | ⟨c, hleaf⟩
  · exact hstop
  · by_cases hstop : stopPred D π tr.1 tr.2 = true
    · exact hstop
    · exfalso
      have hcards := tracePrefix_stop_card_le hr10 D π (stoneAssign π P ρ)
      have heval_c : D.eval (stoneAssign π P ρ) = c := by
        rw [DecisionDAG.eval, heval _ (fun _ _ => rfl), DecisionDAG.evalFrom,
          decisionDAGEval_leaf _ hleaf]
      obtain ⟨hc_mem, hc_false⟩ := hfind (stoneAssign π P ρ)
      rw [heval_c] at hc_mem hc_false
      obtain ⟨hl1, hmem_red, _⟩ := stoneAssign_falsifies_layer1 hr10 π P ρ hc_mem hc_false
      have hforb : (insert (pathGrid P 1) (touchedLayer1 tr.2)).card ≤ 32 * 2 ^ (r - 7) + 1 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hcards.1 1)
      obtain ⟨jStar, v_x, y, hj2, hj_lt28, hvx_forb, hclean, havoid⟩ :=
        reroute_exists_avoiding hr10 (D := D) π P ρ
          (insert (pathGrid P 1) (touchedLayer1 tr.2)) hforb
      have hvx_ne : v_x ≠ pathGrid P 1 := fun h => hvx_forb (h ▸ Finset.mem_insert_self _ _)
      have hagree := reroutePath_agree_on_trace hr10 hnone hj2 hj_lt28 hclean havoid
      let P' := reroutePath P jStar y v_x
      have heval_c' : D.eval (stoneAssign π P' ρ) = c := by
        rw [DecisionDAG.eval, heval _ (fun var hvar =>
          hagree var (hres ▸ List.mem_append_left _ (List.mem_reverse.2 hvar))),
          DecisionDAG.evalFrom, decisionDAGEval_leaf _ hleaf]
      obtain ⟨_, hc_false'⟩ := hfind (stoneAssign π P' ρ)
      rw [heval_c'] at hc_false'
      have hB := two_pow_sub_two_eq hr10
      have hred_val : stoneAssign π P' ρ (.inr (π (.grid ⟨1, hl1⟩ (pathGrid P 1)))) = true := by
        rw [stoneAssign_inr_image]
        have hgrid1 : pathGrid P' 1 = v_x := pathGrid_reroutePath_one hr P hj2 (by omega) y v_x
        have hoff : isOnPath P' (.grid ⟨1, hl1⟩ (pathGrid P 1)) = false := by
          simp only [isOnPath, hgrid1, decide_eq_false_iff_not, not_and]
          exact fun _ heq => hvx_ne heq.symm
        rw [hoff]
        rfl
      have hc_true' : c.eval (stoneAssign π P' ρ) = true :=
        (Clause.eval_eq_true_iff _ _).2 ⟨_, hmem_red, hred_val⟩
      rw [hc_false'] at hc_true'
      exact absurd hc_true' (by decide)

/-! #### 5B.4. Parity killer, Case 2, Case 1 bit-flip injection, and `Regular ⊊ General` -/

private theorem descFactorial_add_right (b c k : ℕ) :
    b.descFactorial (c + k) = b.descFactorial c * (b - c).descFactorial k := by
  induction k with
  | zero => simp only [add_zero, Nat.descFactorial_zero, mul_one]
  | succ k ih =>
    rw [Nat.add_succ, Nat.descFactorial_succ, Nat.descFactorial_succ, ih]
    have hsub : b - (c + k) = (b - c) - k := by omega
    rw [hsub]
    ring

private theorem pow_sub_le_mul_pow (m d w : ℕ) (hd : d ≤ m) (hw : 0 < w) :
    m ^ w - (m - d) ^ w ≤ w * d * m ^ (w - 1) := by
  induction w with
  | zero => exact absurd hw (Nat.lt_irrefl 0)
  | succ w ih =>
    rcases Nat.eq_zero_or_pos w with rfl | hw'
    · simp only [Nat.zero_add, pow_one, Nat.sub_self, pow_zero, mul_one]
      omega
    · have hih := ih hw'
      have hpow_le : (m - d) ^ w ≤ m ^ w := Nat.pow_le_pow_left (Nat.sub_le m d) w
      have hm_eq : (m - d) + d = m := Nat.sub_add_cancel hd
      have hdiff : m ^ (w + 1) - (m - d) ^ (w + 1) =
          (m - d) * (m ^ w - (m - d) ^ w) + d * m ^ w := by
        have h1 : m ^ (w + 1) = (m - d) * m ^ w + d * m ^ w := by
          rw [pow_succ', ← add_mul, hm_eq]
        have h2 : (m - d) ^ (w + 1) = (m - d) * (m - d) ^ w := pow_succ' _ _
        have hmul_le : (m - d) * (m - d) ^ w ≤ (m - d) * m ^ w := Nat.mul_le_mul_left _ hpow_le
        rw [h1, h2, add_comm ((m - d) * m ^ w), Nat.add_sub_assoc hmul_le,
          ← Nat.mul_sub_left_distrib, add_comm]
      rw [hdiff]
      have hm_succ : m ^ w = m * m ^ (w - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hw', pow_succ']
      calc (m - d) * (m ^ w - (m - d) ^ w) + d * m ^ w
          ≤ m * (w * d * m ^ (w - 1)) + d * m ^ w :=
            Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le m d) hih) _
        _ = (w + 1) * d * m ^ w := by
            have hlhs : m * (w * d * m ^ (w - 1)) = w * d * m ^ w := by
              rw [← mul_assoc, mul_comm m (w * d), mul_assoc, ← hm_succ]
            rw [hlhs]
            ring

private theorem card_xorDagVertex_ge (r : ℕ) (hr10 : 10 ≤ r) :
    2 ^ (2 * r) ≤ Fintype.card (XorDagVertex r) := by
  rw [card_xorDagVertex]
  have h4 : 4 ≤ r := by omega
  have h1 : 2 ^ r ≤ 2 ^ (r - 2) * r := by
    have hpow : 2 ^ r = 2 ^ (r - 2) * 4 := by
      have hr2 : r = (r - 2) + 2 := by omega
      rw [hr2, pow_add]; norm_num
    rw [hpow]
    exact Nat.mul_le_mul_left _ h4
  have h2 : 2 ^ (2 * r) = 2 ^ r * 2 ^ r := by rw [two_mul, pow_add]
  have h3 : 2 ^ r * 2 ^ r ≤ 2 ^ (r - 2) * r * 2 ^ r := Nat.mul_le_mul_right _ h1
  have h5 : 2 ^ (r - 2) * r * 2 ^ r ≤ (2 ^ (r - 2) * r + 1) * 2 ^ r :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)
  omega

private theorem card_xorDagVertex_le (r : ℕ) (hr10 : 10 ≤ r) :
    Fintype.card (XorDagVertex r) + 2 ≤ 2 ^ (3 * r) := by
  rw [card_xorDagVertex, add_mul, one_mul]
  have h1 : 2 ^ (r - 2) * r * 2 ^ r ≤ 2 ^ (3 * r - 2) := by nat_log
  have h2 : 2 ^ r + (2 ^ r - 1) + 2 ≤ 2 ^ (3 * r - 2) :=
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.sub_le _ _) _) _).trans (by nat_log)
  have : (2 ^ (r - 2) * r * 2 ^ r) + (2 ^ r + (2 ^ r - 1) + 2) ≤ 2 ^ (3 * r) := by nat_log
  omega

private theorem stoneBits_le (r : ℕ) (hr10 : 10 ≤ r) : stoneBits r ≤ 12 * r + 8 := by
  rw [stoneBits]
  have hclog : Nat.clog 2 (Fintype.card (XorDagVertex r) + 2) ≤ 3 * r :=
    (Nat.clog_le_iff_le_pow one_lt_two).2 (card_xorDagVertex_le r hr10)
  omega

private theorem two_pow_stoneBits_ge_bound (r : ℕ) :
    256 * (Fintype.card (XorDagVertex r) + 2) ^ 4 ≤ 2 ^ stoneBits r := by
  rw [stoneBits]
  nat_log

private theorem numeric_r10_bounds (r : ℕ) (hr10 : 10 ≤ r) :
    32 * Fintype.card (XorDagVertex r) ^ 2 ≤ 2 ^ stoneBits r ∧
    (2 ^ stoneBits r) ^ (2 ^ r) ≤
      2 * (2 ^ stoneBits r - Fintype.card (XorDagVertex r)) ^ (2 ^ r) ∧
    28 * 2 ^ (r - 7) * 2 ^ r * 2 ^ r * 2 ^ (8 * 2 ^ (r - 7)) ≤
      2 ^ Fintype.card (XorDagVertex r) := by
  let N := Fintype.card (XorDagVertex r)
  have hm := two_pow_stoneBits_ge_bound r
  have hN2_le : N ^ 2 ≤ (N + 2) ^ 4 :=
    calc N ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (N + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h32 : 32 * N ^ 2 ≤ 2 ^ stoneBits r := by
    have : 32 * N ^ 2 ≤ 256 * (N + 2) ^ 4 := by omega
    exact this.trans hm
  refine ⟨h32, ?_, ?_⟩
  · have hW_pos : 0 < 2 ^ r := Nat.two_pow_pos r
    have hWN : 2 ^ r ≤ N := by
      have := card_xorDagVertex_ge r hr10
      exact (Nat.pow_le_pow_right two_pos (by omega : r ≤ 2 * r)).trans this
    have hNm : N ≤ 2 ^ stoneBits r := by
      have hN_ge := card_xorDagVertex_ge r hr10
      have hN1 : 1 ≤ N := (Nat.one_le_two_pow).trans hN_ge
      have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
      exact (hNN.trans (by omega : N ^ 2 ≤ 32 * N ^ 2)).trans h32
    have hdiff := pow_sub_le_mul_pow (2 ^ stoneBits r) N (2 ^ r) hNm hW_pos
    have hmul : 2 * (2 ^ r * N) ≤ 2 ^ stoneBits r := by
      have : 2 * (2 ^ r * N) ≤ 32 * N ^ 2 := by nlinarith only [hWN]
      exact this.trans h32
    have hm_pow : (2 ^ stoneBits r) ^ (2 ^ r) =
        2 ^ stoneBits r * (2 ^ stoneBits r) ^ (2 ^ r - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hW_pos, pow_succ']
    calc (2 ^ stoneBits r) ^ (2 ^ r)
        = 2 * (2 ^ stoneBits r) ^ (2 ^ r) - (2 ^ stoneBits r) ^ (2 ^ r) := by omega
      _ ≤ 2 * (2 ^ stoneBits r) ^ (2 ^ r) - 2 * (2 ^ r * N * (2 ^ stoneBits r) ^ (2 ^ r - 1)) := by
          have hle : 2 * (2 ^ r * N * (2 ^ stoneBits r) ^ (2 ^ r - 1)) ≤
              (2 ^ stoneBits r) ^ (2 ^ r) := by
            calc 2 * (2 ^ r * N * (2 ^ stoneBits r) ^ (2 ^ r - 1))
                = 2 * (2 ^ r * N) * (2 ^ stoneBits r) ^ (2 ^ r - 1) := by ring
              _ ≤ 2 ^ stoneBits r * (2 ^ stoneBits r) ^ (2 ^ r - 1) := Nat.mul_le_mul_right _ hmul
              _ = (2 ^ stoneBits r) ^ (2 ^ r) := hm_pow.symm
          exact Nat.sub_le_sub_left hle _
      _ ≤ 2 * (2 ^ stoneBits r) ^ (2 ^ r) -
            2 * ((2 ^ stoneBits r) ^ (2 ^ r) - (2 ^ stoneBits r - N) ^ (2 ^ r)) := by
          exact Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 hdiff) _
      _ ≤ 2 * (2 ^ stoneBits r - N) ^ (2 ^ r) := by
          have hsub_le : (2 ^ stoneBits r - N) ^ (2 ^ r) ≤ (2 ^ stoneBits r) ^ (2 ^ r) :=
            Nat.pow_le_pow_left (Nat.sub_le _ _) _
          omega
  · have hexp : 3 * r + 8 * 2 ^ (r - 7) ≤ N := by
      have hr2 : 2 ^ (2 * r) ≤ N := card_xorDagVertex_ge r hr10
      have h3r : 3 * r ≤ 2 ^ r := by
        have : r - 2 < 2 ^ (r - 2) := Nat.lt_two_pow_self
        have : 2 ^ r = 4 * 2 ^ (r - 2) := by
          rw [show r = (r - 2) + 2 by omega, pow_add, mul_comm]; norm_num
        omega
      have h8t : 8 * 2 ^ (r - 7) ≤ 2 ^ r := by nat_log
      have hadd : 2 ^ r + 2 ^ r ≤ 2 ^ (2 * r) := by nat_log
      omega
    nat_log

private theorem card_le_card_prod_of_slices {γ α β : Type*} [Fintype α]
    (S : Finset γ) (e : γ → α × β) (he : Function.Injective e)
    (slice : α → Finset β)
    (hmem : ∀ g ∈ S, (e g).2 ∈ slice (e g).1)
    (k M : ℕ) (hk : ∀ a : α, (slice a).card * k ≤ M) :
    S.card * k ≤ Fintype.card α * M := by
  classical
  let e' : γ → Σ _ : α, β := fun g => ⟨(e g).1, (e g).2⟩
  have he' : Function.Injective e' := by
    intro g₁ g₂ h
    have hf : (e g₁).1 = (e g₂).1 := congrArg Sigma.fst h
    have hs : (e g₁).2 = (e g₂).2 := congrArg (fun p : (Σ _ : α, β) => p.2) h
    exact he (Prod.ext hf hs)
  have hinj : Set.InjOn e' (S : Set γ) := fun x _ y _ h => he' h
  have hle : S.card ≤ ((Finset.univ : Finset α).sigma slice).card := by
    refine Finset.card_le_card_of_injOn e' ?_ hinj
    intro g hg
    exact Finset.mem_sigma.2 ⟨Finset.mem_univ _, hmem g hg⟩
  calc S.card * k
      ≤ ((Finset.univ : Finset α).sigma slice).card * k := Nat.mul_le_mul_right k hle
    _ = (∑ a : α, (slice a).card) * k := by rw [Finset.card_sigma]
    _ = ∑ a : α, (slice a).card * k := Finset.sum_mul _ _ _
    _ ≤ ∑ _a : α, M := Finset.sum_le_sum fun a _ => hk a
    _ = Fintype.card α * M := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]

private noncomputable def embHittingSet {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (S : Finset β) (k : ℕ) : Finset (α ↪ β) :=
  Finset.univ.filter fun π : α ↪ β => k ≤ (Finset.univ.filter fun x => π x ∈ S).card

private theorem mem_embHittingSet {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (S : Finset β) (k : ℕ) (π : α ↪ β) :
    π ∈ embHittingSet S k ↔ k ≤ (Finset.univ.filter fun x => π x ∈ S).card := by
  simp only [embHittingSet, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem card_emb_hitting_ge_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (S : Finset β) (k : ℕ)
    (hk : k ≤ Fintype.card α) (hba : Fintype.card α ≤ Fintype.card β) :
    (embHittingSet (α := α) S k).card * (Fintype.card β - Fintype.card α) ^ k ≤
      (Fintype.card α * S.card) ^ k * Fintype.card (α ↪ β) := by
  classical
  let a := Fintype.card α
  let b := Fintype.card β
  let hit : Finset (α ↪ β) := embHittingSet S k
  let piece : Finset α → Finset (α ↪ β) := fun R =>
    Finset.univ.filter fun π : α ↪ β => ∀ x ∈ R, π x ∈ S
  have hcover : hit ⊆ ((Finset.univ : Finset α).powersetCard k).biUnion piece := by
    intro π hπ
    rw [mem_embHittingSet] at hπ
    obtain ⟨R, hR_sub, hR_card⟩ := Finset.exists_subset_card_eq hπ
    refine Finset.mem_biUnion.2 ⟨R, Finset.mem_powersetCard.2 ⟨Finset.subset_univ R, hR_card⟩, ?_⟩
    simp only [piece, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x hxR
    exact (Finset.mem_filter.1 (hR_sub hxR)).2
  have hpiece_le : ∀ R ∈ (Finset.univ : Finset α).powersetCard k,
      (piece R).card * (b - a) ^ k ≤ S.card ^ k * Fintype.card (α ↪ β) := by
    intro R hR
    rw [Finset.mem_powersetCard] at hR
    let f : {π : α ↪ β // π ∈ piece R} →
        ({x : α // x ∈ R} ↪ {y : β // y ∈ S}) × ({x : α // x ∉ R} ↪ β) := fun π =>
      have hπ : ∀ x ∈ R, π.val x ∈ S := (Finset.mem_filter.1 π.property).2
      (⟨fun x => ⟨π.val x.val, hπ x.val x.property⟩,
          fun _ _ h => Subtype.ext (π.val.injective (congrArg Subtype.val h))⟩,
       ⟨fun x => π.val x.val, fun _ _ h => Subtype.ext (π.val.injective h)⟩)
    have hf_inj : Function.Injective f := by
      rintro ⟨π₁, _⟩ ⟨π₂, _⟩ heq
      apply Subtype.ext
      apply DFunLike.ext
      intro x
      by_cases hx : x ∈ R
      · exact congrArg (fun p => (p.1 ⟨x, hx⟩).val) heq
      · exact congrArg (fun p => p.2 ⟨x, hx⟩) heq
    have hcard_le : (piece R).card ≤ S.card.descFactorial k * b.descFactorial (a - k) := by
      rw [← Fintype.card_coe (piece R)]
      refine (Fintype.card_le_of_injective f hf_inj).trans ?_
      rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_embedding_eq,
        Fintype.card_coe, Fintype.card_coe, hR.2]
      have hnot : Fintype.card {x : α // x ∉ R} = a - k := by
        let e : {x : α // x ∉ R} ≃ {x : α // x ∈ (Finset.univ : Finset α) \ R} :=
          { toFun := fun x => ⟨x.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, x.property⟩⟩
            invFun := fun x => ⟨x.val, (Finset.mem_sdiff.1 x.property).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, hR.2]
      rw [hnot]
    calc (piece R).card * (b - a) ^ k
        ≤ S.card.descFactorial k * b.descFactorial (a - k) * (b - a) ^ k :=
          Nat.mul_le_mul_right _ hcard_le
      _ ≤ S.card ^ k * b.descFactorial (a - k) * (b - (a - k)).descFactorial k := by
          have h1 : S.card.descFactorial k ≤ S.card ^ k := Nat.descFactorial_le_pow _ _
          have h2 : (b - a) ^ k ≤ (b - (a - k)).descFactorial k :=
            (Nat.pow_le_pow_left (by omega) k).trans (Nat.pow_sub_le_descFactorial (b - (a - k)) k)
          calc S.card.descFactorial k * b.descFactorial (a - k) * (b - a) ^ k
              ≤ S.card ^ k * b.descFactorial (a - k) * (b - a) ^ k :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
            _ ≤ S.card ^ k * b.descFactorial (a - k) * (b - (a - k)).descFactorial k :=
                Nat.mul_le_mul_left _ h2
      _ = S.card ^ k * (b.descFactorial (a - k) * (b - (a - k)).descFactorial k) := by ring
      _ = S.card ^ k * b.descFactorial a := by
          rw [← descFactorial_add_right, Nat.sub_add_cancel hk]
      _ = S.card ^ k * Fintype.card (α ↪ β) := by rw [Fintype.card_embedding_eq]
  have hres : hit.card * (b - a) ^ k ≤ (a * S.card) ^ k * Fintype.card (α ↪ β) := by
    calc hit.card * (b - a) ^ k
        ≤ (((Finset.univ : Finset α).powersetCard k).biUnion piece).card * (b - a) ^ k :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hcover)
      _ ≤ (∑ R ∈ (Finset.univ : Finset α).powersetCard k, (piece R).card) * (b - a) ^ k :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ R ∈ (Finset.univ : Finset α).powersetCard k, (piece R).card * (b - a) ^ k :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _R ∈ (Finset.univ : Finset α).powersetCard k, S.card ^ k * Fintype.card (α ↪ β) :=
          Finset.sum_le_sum hpiece_le
      _ = a.choose k * (S.card ^ k * Fintype.card (α ↪ β)) := by
          simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul, a]
      _ ≤ a ^ k * (S.card ^ k * Fintype.card (α ↪ β)) := by
          have hch : a.choose k ≤ a ^ k := by
            have hmul := Nat.descFactorial_eq_factorial_mul_choose a k
            have hpow := Nat.descFactorial_le_pow a k
            have hpos := Nat.le_mul_of_pos_left (a.choose k) (Nat.factorial_pos k)
            omega
          exact Nat.mul_le_mul_right _ hch
      _ = (a * S.card) ^ k * Fintype.card (α ↪ β) := by
          rw [mul_pow]; ring
  dsimp only [hit, a, b] at hres
  exact hres

private theorem reroute_exists_for_trace {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r)
    (ρ : Fin (2 ^ stoneBits r) → Bool) :
    let tr := tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []
    let R := queriedRedVerts π tr.2
    ∃ (jStar : ℕ) (v_x y : Fin (2 ^ r)),
      2 ≤ jStar ∧ jStar < 28 * 2 ^ (r - 7) ∧ v_x ∉ touchedLayer1 tr.2 ∧
      (∀ u ∈ R, blockOfVertex r u ≠ jStar) ∧
      (∀ u ∈ R, blockOfVertex r u ≤ jStar → isOnPath (reroutePath P jStar y v_x) u = false) :=
  reroute_exists_avoiding hr10 (D := D) π P ρ _
    ((tracePrefix_stop_card_le hr10 D π (stoneAssign π P ρ)).1.trans (Nat.le_succ _))

private noncomputable def overwriteAssign {r : ℕ} (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    (P' : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    (s₀ : Fin (2 ^ stoneBits r)) : StoneVar (XorDagVertex r) (stoneBits r) → Bool
  | .inl (v, j) =>
      if v = .grid ⟨1, hl1⟩ (pathGrid P' 1) then s₀.val.testBit j.val
      else stoneAssign π P' ρ (.inl (v, j))
  | .inr s => stoneAssign π P' ρ (.inr s)

private theorem deadRed_overwrite_contradiction {r : ℕ} (hr10 : 10 ≤ r)
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P' : XorPath r)
    (ρ₁ ρ₂ : Fin (2 ^ stoneBits r) → Bool)
    {s₀ : Fin (2 ^ stoneBits r)} (hs₀_not : ∀ v, π v ≠ s₀)
    (hρ₁ : ρ₁ s₀ = false) (hρ₂ : ρ₂ s₀ = true)
    (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    {c : Clause (StoneVar (XorDagVertex r) (stoneBits r))}
    (hc_mem : c ∈ binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r))
    (hc₁ : c.eval (overwriteAssign π P' ρ₁ hl1 s₀) = false)
    (hc₂ : c.eval (overwriteAssign π P' ρ₂ hl1 s₀) = false) :
    False := by
  have hr : 0 < r := by omega
  let v₁ : XorDagVertex r := .grid ⟨1, hl1⟩ (pathGrid P' 1)
  let σ₁ := overwriteAssign π P' ρ₁ hl1 s₀
  let σ₂ := overwriteAssign π P' ρ₂ hl1 s₀
  change c.eval σ₁ = false at hc₁
  change c.eval σ₂ = false at hc₂
  have hneq₁ : ∀ v s, (stoneNeq (stoneBits r) v s).eval σ₁ = false →
      s = if v = v₁ then s₀ else π v := by
    intro v s hs
    rw [stoneNeq_eval_false_iff] at hs
    refine Fin.ext (eq_of_forall_testBit_lt s.isLt (if v = v₁ then s₀ else π v).isLt fun j => ?_)
    have hj := (hs j).symm
    by_cases hv : v = v₁
    · simpa only [σ₁, overwriteAssign, v₁, hv, ↓reduceIte] using hj
    · simpa only [σ₁, overwriteAssign, v₁, hv, ↓reduceIte, stoneAssign] using hj
  have hσ₁_s₀ : σ₁ (.inr s₀) = false := by
    change stoneAssign π P' ρ₁ (.inr s₀) = false
    rw [stoneAssign_inr_notMem π P' ρ₁ hs₀_not, hρ₁]
  have hσ₂_s₀ : σ₂ (.inr s₀) = true := by
    change stoneAssign π P' ρ₂ (.inr s₀) = true
    rw [stoneAssign_inr_notMem π P' ρ₂ hs₀_not, hρ₂]
  have hpred_absurd : ∀ {u s}, s = (if u = v₁ then s₀ else π u) →
      Literal.eval σ₁ (.inr s, false) = false → isOnPath P' u = true → False := by
    intro u s hs hlit hon
    by_cases huv₁ : u = v₁
    · simp only [huv₁, ↓reduceIte] at hs
      rw [hs, Literal.eval_mk, hσ₁_s₀] at hlit
      exact absurd hlit (by decide)
    · simp only [huv₁, ↓reduceIte] at hs
      rw [hs] at hlit
      change Literal.eval (stoneAssign π P' ρ₁) (.inr (π u), false) = false at hlit
      rw [Literal.eval_mk, stoneAssign_inr_image, hon] at hlit
      exact absurd hlit (by decide)
  simp only [binaryStoneCNF, List.mem_append, List.mem_flatMap, List.mem_filter, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, List.mem_finRange, true_and] at hc_mem
  rcases hc_mem with (⟨v, hvnone, s, rfl⟩ | ⟨v, hvp⟩) | ⟨s, rfl⟩
  · simp only [stoneSourceClause, Clause.eval_append, Clause.eval_cons,
      Clause.eval_nil, Bool.or_false, Bool.or_eq_false_iff] at hc₁
    obtain ⟨hk, x, rfl⟩ := xorPreds_eq_none_grid
      (by simpa only [Option.isNone_iff_eq_none] using hvnone)
    have hne_v₁ : XorDagVertex.grid ⟨0, hk⟩ x ≠ v₁ := fun heq => by
      have := Fin.mk.inj (XorDagVertex.grid.inj heq).1
      omega
    have hs_eq : s = π (.grid ⟨0, hk⟩ x) := by
      simpa only [hne_v₁, ↓reduceIte] using hneq₁ (.grid ⟨0, hk⟩ x) s hc₁.1
    exact not_eval_stoneAssign_grid_zero π P' ρ₁ (hs_eq ▸ hc₁.2)
  · rcases hxp : xorPreds r v with _ | ⟨u₁, u₂⟩
    · rw [hxp] at hvp
      exact absurd hvp List.not_mem_nil
    · rw [hxp] at hvp
      dsimp only at hvp
      simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hvp
      obtain ⟨s₃, s₁, s₂, rfl⟩ := hvp
      simp only [stoneInternalClause, Clause.eval_append, Clause.eval_cons,
        Clause.eval_nil, Bool.or_false, Bool.or_eq_false_iff] at hc₁ hc₂
      obtain ⟨⟨⟨hs₃_eq, hs₁_eq⟩, hs₂_eq⟩, hr₁, hr₂, hr₃⟩ := hc₁
      have hs₃ := hneq₁ v s₃ hs₃_eq
      by_cases hvv₁ : v = v₁
      · simp only [hvv₁, ↓reduceIte] at hs₃
        have hr₃₂ := hc₂.2.2.2
        rw [hs₃, Literal.eval_mk, hσ₂_s₀] at hr₃₂
        exact absurd hr₃₂ (by decide)
      · simp only [hvv₁, ↓reduceIte] at hs₃
        rw [hs₃] at hr₃
        change Literal.eval (stoneAssign π P' ρ₁) (.inr (π v), true) = false at hr₃
        rw [Literal.eval_mk, stoneAssign_inr_image] at hr₃
        have hon_v : isOnPath P' v = true := by
          cases h : isOnPath P' v
          · simp [h] at hr₃
          · rfl
        have hnot1 : ∀ x : Fin (2 ^ r), v ≠ .grid ⟨1, hl1⟩ x := fun x heq => by
          subst heq
          simp only [isOnPath, decide_eq_true_eq] at hon_v
          exact hvv₁ (congrArg (XorDagVertex.grid ⟨1, hl1⟩) hon_v.2)
        rcases isOnPath_pred hr10 P' hxp hon_v hnot1 with hon_u₁ | hon_u₂
        · exact hpred_absurd (hneq₁ u₁ s₁ hs₁_eq) hr₁ hon_u₁
        · exact hpred_absurd (hneq₁ u₂ s₂ hs₂_eq) hr₂ hon_u₂
  · simp only [stoneSinkClause, Clause.eval_append, Clause.eval_cons,
      Clause.eval_nil, Bool.or_false, Bool.or_eq_false_iff] at hc₁
    have hne_v₁ : xorSink r hr ≠ v₁ := fun heq => by
      simp only [xorSink, v₁] at heq
      cases heq
    have hs_eq : s = π (xorSink r hr) := by
      simpa only [hne_v₁, ↓reduceIte] using hneq₁ (xorSink r hr) s hc₁.1
    have hl_red := hc₁.2
    rw [hs_eq] at hl_red
    change Literal.eval (stoneAssign π P' ρ₁) (.inr (π (xorSink r hr)), false) = false at hl_red
    rw [Literal.eval_mk, stoneAssign_inr_image, isOnPath_sink hr P'] at hl_red
    exact absurd hl_red (by decide)

private noncomputable def rerouteTriple {r : ℕ} (hr10 : 10 ≤ r)
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r)
    (ρ : Fin (2 ^ stoneBits r) → Bool) :
    Fin (28 * 2 ^ (r - 7)) × Fin (2 ^ r) × Fin (2 ^ r) :=
  let hex := reroute_exists_for_trace hr10 (D := D) π P ρ
  (⟨hex.choose, hex.choose_spec.choose_spec.choose_spec.2.1⟩,
    hex.choose_spec.choose, hex.choose_spec.choose_spec.choose)

private theorem rerouteTriple_spec {r : ℕ} (hr10 : 10 ≤ r)
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r)
    (ρ : Fin (2 ^ stoneBits r) → Bool) :
    let tr := tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []
    let R := queriedRedVerts π tr.2
    let t := rerouteTriple hr10 D π P ρ
    2 ≤ t.1.val ∧ t.1.val < 28 * 2 ^ (r - 7) ∧ t.2.1 ∉ touchedLayer1 tr.2 ∧
    (∀ u ∈ R, blockOfVertex r u ≠ t.1.val) ∧
    (∀ u ∈ R, blockOfVertex r u ≤ t.1.val →
        isOnPath (reroutePath P t.1.val t.2.2 t.2.1) u = false) :=
  (reroute_exists_for_trace hr10 (D := D) π P ρ).choose_spec.choose_spec.choose_spec

private theorem mem_deadRed_iff {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size) (s : Fin (2 ^ stoneBits r)) :
    s ∈ DeadRed D u ↔ ¬ isLiveVar D u (.inr s) := by
  classical
  simp only [DeadRed, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem deadRed_enc_inj_ordered {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (_hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause
      (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r)))
    (u : Fin D.size) (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r)
    (F : Finset (Fin (2 ^ stoneBits r))) (hF_sub : F ⊆ DeadRed D u)
    (hF_disj : ∀ s ∈ F, ∀ v, π v ≠ s)
    {ρ₁ ρ₂ : Fin (2 ^ stoneBits r) → Bool}
    (hnone₁ : firstJumpTrace D π P ρ₁ D.start [] = none)
    (hu₁ : (tracePrefix D (stopPred D π) (stoneAssign π P ρ₁) D.start []).1 = u)
    (hnone₂ : firstJumpTrace D π P ρ₂ D.start [] = none)
    (hu₂ : (tracePrefix D (stopPred D π) (stoneAssign π P ρ₂) D.start []).1 = u)
    (hres_eq : (fun s : {s : Fin (2 ^ stoneBits r) // s ∉ F} => ρ₁ s.val) = fun s => ρ₂ s.val)
    (htr_eq : rerouteTriple hr10 D π P ρ₁ = rerouteTriple hr10 D π P ρ₂)
    {s₀ : Fin (2 ^ stoneBits r)} (hs₀F : s₀ ∈ F)
    (hρ₁_f : ρ₁ s₀ = false) (hρ₂_t : ρ₂ s₀ = true) :
    False := by
  have hr : 0 < r := by omega
  have hl1 : 1 < 2 ^ (r - 2) * r + 1 := by
    have : 1 ≤ 2 ^ (r - 2) * r := Nat.mul_pos Nat.one_le_two_pow hr
    omega
  have hex₁ := rerouteTriple_spec hr10 D π P ρ₁
  have hex₂ := rerouteTriple_spec hr10 D π P ρ₂
  dsimp only at hex₁ hex₂
  generalize rerouteTriple hr10 D π P ρ₁ = T at hex₁ htr_eq
  rw [← htr_eq] at hex₂
  rcases T with ⟨⟨jStar, hj_lt28⟩, v_x, y⟩
  dsimp only at hex₁ hex₂
  let P' := reroutePath P jStar y v_x
  have hj2 : 2 ≤ jStar := hex₁.1
  have hjB : jStar < 2 ^ (r - 2) := by
    have hB : 2 ^ (r - 2) = 32 * 2 ^ (r - 7) := by
      have : r - 2 = (r - 7) + 5 := by omega
      rw [this, pow_add, mul_comm]; norm_num
    omega
  have hagree₁ := reroutePath_agree_on_trace hr10 hnone₁ hex₁.1 hex₁.2.1
    hex₁.2.2.2.1 hex₁.2.2.2.2
  have hagree₂ := reroutePath_agree_on_trace hr10 hnone₂ hex₂.1 hex₂.2.1
    hex₂.2.2.2.1 hex₂.2.2.2.2
  have hgrid1 : pathGrid P' 1 = v_x := pathGrid_reroutePath_one hr P hj2 hjB y v_x
  let σ₁ := overwriteAssign π P' ρ₁ hl1 s₀
  let σ₂ := overwriteAssign π P' ρ₂ hl1 s₀
  obtain ⟨suff₁, hres₁, _, heval₁, _⟩ :=
    tracePrefix_spec D (stopPred D π) (stoneAssign π P ρ₁) D.start []
  obtain ⟨suff₂, hres₂, _, heval₂, _⟩ :=
    tracePrefix_spec D (stopPred D π) (stoneAssign π P ρ₂) D.start []
  have hsuff_of : ∀ (ρ : Fin (2 ^ stoneBits r) → Bool) (suff : List _),
      (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2 = suff.reverse ++ [] →
      v_x ∉ touchedLayer1 (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2 →
      (∀ var ∈ (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2,
        stoneAssign π P' ρ var = stoneAssign π P ρ var) →
      ∀ var ∈ suff, overwriteAssign π P' ρ hl1 s₀ var = stoneAssign π P ρ var := by
    intro ρ suff hres hvx_not hagree var hvar
    have hmem : var ∈ (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2 := by
      rw [hres]
      exact List.mem_append_left _ (List.mem_reverse.2 hvar)
    cases var with
    | inl p =>
      rcases p with ⟨v, j⟩
      have hv_ne : v ≠ .grid ⟨1, hl1⟩ (pathGrid P' 1) := by
        intro rfl
        exact hvx_not ((mem_touchedLayer1_iff _ _).2 ⟨hl1, j, hgrid1 ▸ hmem⟩)
      simp only [overwriteAssign, hv_ne, ↓reduceIte]
      rfl
    | inr s => exact hagree (.inr s) hmem
  have hsuff₁ := hsuff_of ρ₁ suff₁ hres₁ hex₁.2.2.1 hagree₁
  have hsuff₂ := hsuff_of ρ₂ suff₂ hres₂ hex₂.2.2.1 hagree₂
  have hev₁ : D.eval σ₁ = D.evalFrom u σ₁ := by
    rw [DecisionDAG.eval, heval₁ σ₁ hsuff₁, hu₁]
  have hev₂ : D.eval σ₂ = D.evalFrom u σ₂ := by
    rw [DecisionDAG.eval, heval₂ σ₂ hsuff₂, hu₂]
  have hlive : ∀ var, isLiveVar D u var → σ₁ var = σ₂ var := by
    intro var hvar
    cases var with
    | inl p =>
      rcases p with ⟨v, j⟩
      by_cases hv : v = .grid ⟨1, hl1⟩ (pathGrid P' 1)
      · simp only [σ₁, σ₂, overwriteAssign, hv, ↓reduceIte]
      · simp only [σ₁, σ₂, overwriteAssign, hv, ↓reduceIte, stoneAssign]
    | inr s =>
      by_cases hs : ∃ w, π w = s
      · obtain ⟨w, rfl⟩ := hs
        simp only [σ₁, σ₂, overwriteAssign, stoneAssign_inr_image]
      · have hsF : s ∉ F := fun hsF' => (mem_deadRed_iff D u s).1 (hF_sub hsF') hvar
        have hnot_im : ∀ w, π w ≠ s := fun w hw => hs ⟨w, hw⟩
        simp only [σ₁, σ₂, overwriteAssign]
        rw [stoneAssign_inr_notMem π P' ρ₁ hnot_im, stoneAssign_inr_notMem π P' ρ₂ hnot_im]
        exact congrFun hres_eq ⟨s, hsF⟩
  have hev_eq : D.eval σ₁ = D.eval σ₂ :=
    hev₁.trans ((evalFrom_eq_of_eq_on_live D hlive).trans hev₂.symm)
  obtain ⟨hc_mem, hc₁_f⟩ := hfind σ₁
  obtain ⟨_, hc₂_f⟩ := hfind σ₂
  rw [← hev_eq] at hc₂_f
  exact deadRed_overwrite_contradiction hr10 π P' ρ₁ ρ₂ (hF_disj s₀ hs₀F)
    hρ₁_f hρ₂_t hl1 hc_mem hc₁_f hc₂_f

private theorem deadRed_enc_inj {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause
      (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r)))
    (u : Fin D.size) (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r)
    (F : Finset (Fin (2 ^ stoneBits r))) (hF_sub : F ⊆ DeadRed D u)
    (hF_disj : ∀ s ∈ F, ∀ v, π v ≠ s) :
    Set.InjOn
      (fun ρ : Fin (2 ^ stoneBits r) → Bool =>
        (fun s : {s : Fin (2 ^ stoneBits r) // s ∉ F} => ρ s.val, rerouteTriple hr10 D π P ρ))
      {ρ : Fin (2 ^ stoneBits r) → Bool |
        firstJumpTrace D π P ρ D.start [] = none ∧
        (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).1 = u} := by
  intro ρ₁ hρ₁ ρ₂ hρ₂ heq
  by_contra hne
  have hres_eq : (fun s : {s : Fin (2 ^ stoneBits r) // s ∉ F} => ρ₁ s.val) =
      (fun s => ρ₂ s.val) := congrArg Prod.fst heq
  have htr_eq : rerouteTriple hr10 D π P ρ₁ = rerouteTriple hr10 D π P ρ₂ := congrArg Prod.snd heq
  have hdiff : ∃ s₀, ρ₁ s₀ ≠ ρ₂ s₀ := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨s₀, hs₀⟩ := hdiff
  have hs₀F : s₀ ∈ F := by
    by_contra hnotF
    exact hs₀ (congrFun hres_eq ⟨s₀, hnotF⟩)
  cases h1 : ρ₁ s₀ <;> cases h2 : ρ₂ s₀
  · exact absurd (h1.trans h2.symm) hs₀
  · exact deadRed_enc_inj_ordered hr10 hro hfind u π P F hF_sub hF_disj
      hρ₁.1 hρ₁.2 hρ₂.1 hρ₂.2 hres_eq htr_eq hs₀F h1 h2
  · exact deadRed_enc_inj_ordered hr10 hro hfind u π P F hF_sub hF_disj
      hρ₂.1 hρ₂.2 hρ₁.1 hρ₁.2 hres_eq.symm htr_eq.symm hs₀F h2 h1
  · exact absurd (h1.trans h2.symm) hs₀

@[irreducible] private noncomputable def deadRhoSet {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size) (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r) :
    Finset (Fin (2 ^ stoneBits r) → Bool) :=
  haveI : DecidablePred fun ρ : Fin (2 ^ stoneBits r) → Bool =>
    firstJumpTrace D π P ρ D.start [] = none ∧
    (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).1 = u :=
    Classical.decPred _
  Finset.univ.filter fun ρ : Fin (2 ^ stoneBits r) → Bool =>
    firstJumpTrace D π P ρ D.start [] = none ∧
    (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).1 = u

private theorem mem_deadRhoSet {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size) (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r)
    (ρ : Fin (2 ^ stoneBits r) → Bool) :
    ρ ∈ deadRhoSet D u π P ↔
      firstJumpTrace D π P ρ D.start [] = none ∧
      (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).1 = u := by
  unfold deadRhoSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem deadRed_target_card (r : ℕ) (F : Finset (Fin (2 ^ stoneBits r))) :
    Fintype.card (({s : Fin (2 ^ stoneBits r) // s ∉ F} → Bool) ×
      Fin (28 * 2 ^ (r - 7)) × Fin (2 ^ r) × Fin (2 ^ r)) =
      2 ^ (2 ^ stoneBits r - F.card) * (28 * 2 ^ (r - 7) * 2 ^ r * 2 ^ r) := by
  classical
  have hsub : Fintype.card {s : Fin (2 ^ stoneBits r) // s ∉ F} = 2 ^ stoneBits r - F.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, hsub,
    Fintype.card_fin, mul_assoc]

private theorem card_deadRho_le_of_inj {r : ℕ}
    (S : Finset (Fin (2 ^ stoneBits r) → Bool)) (F : Finset (Fin (2 ^ stoneBits r)))
    (enc : (Fin (2 ^ stoneBits r) → Bool) → ({s : Fin (2 ^ stoneBits r) // s ∉ F} → Bool) ×
      Fin (28 * 2 ^ (r - 7)) × Fin (2 ^ r) × Fin (2 ^ r))
    (henc : Set.InjOn enc (S : Set _)) :
    S.card ≤ 2 ^ (2 ^ stoneBits r - F.card) * (28 * 2 ^ (r - 7) * 2 ^ r * 2 ^ r) := by
  classical
  have hle := Finset.card_le_card_of_injOn enc (fun ρ _ => Finset.mem_univ (enc ρ)) henc
  rw [Finset.card_univ, deadRed_target_card r F] at hle
  exact hle

private theorem deadRed_parity_killer_of_F {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause
      (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r)))
    (u : Fin D.size) (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r)
    (F : Finset (Fin (2 ^ stoneBits r))) (hF_sub : F ⊆ DeadRed D u)
    (hF_disj : ∀ s ∈ F, ∀ v, π v ≠ s)
    (hF_card : Fintype.card (XorDagVertex r) ≤ F.card) :
    (deadRhoSet D u π P).card * 2 ^ (8 * 2 ^ (r - 7)) ≤ 2 ^ (2 ^ stoneBits r) := by
  let enc : (Fin (2 ^ stoneBits r) → Bool) → ({s : Fin (2 ^ stoneBits r) // s ∉ F} → Bool) ×
      Fin (28 * 2 ^ (r - 7)) × Fin (2 ^ r) × Fin (2 ^ r) := fun ρ =>
    (fun s => ρ s.val, rerouteTriple hr10 D π P ρ)
  have henc_inj : Set.InjOn enc ((deadRhoSet D u π P : Finset _) : Set _) := by
    have hbase := deadRed_enc_inj hr10 hro hfind u π P F hF_sub hF_disj
    intro ρ₁ hρ₁ ρ₂ hρ₂ heq
    rw [Finset.mem_coe, mem_deadRhoSet] at hρ₁ hρ₂
    exact hbase hρ₁ hρ₂ heq
  have hcard_target := card_deadRho_le_of_inj (deadRhoSet D u π P) F enc henc_inj
  have hnum := (numeric_r10_bounds r hr10).2.2
  have hpow : 28 * 2 ^ (r - 7) * 2 ^ r * 2 ^ r * 2 ^ (8 * 2 ^ (r - 7)) ≤ 2 ^ F.card :=
    hnum.trans (Nat.pow_le_pow_right two_pos hF_card)
  have hF_le : F.card ≤ 2 ^ stoneBits r := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ F
  calc (deadRhoSet D u π P).card * 2 ^ (8 * 2 ^ (r - 7))
      ≤ (2 ^ (2 ^ stoneBits r - F.card) * (28 * 2 ^ (r - 7) * 2 ^ r * 2 ^ r)) *
          2 ^ (8 * 2 ^ (r - 7)) := Nat.mul_le_mul_right _ hcard_target
    _ = 2 ^ (2 ^ stoneBits r - F.card) *
          (28 * 2 ^ (r - 7) * 2 ^ r * 2 ^ r * 2 ^ (8 * 2 ^ (r - 7))) :=
        mul_assoc _ _ _
    _ ≤ 2 ^ (2 ^ stoneBits r - F.card) * 2 ^ F.card := Nat.mul_le_mul_left _ hpow
    _ = 2 ^ (2 ^ stoneBits r) := by
        rw [← pow_add, Nat.sub_add_cancel hF_le]

private theorem deadRed_parity_killer {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause
      (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r)))
    (u : Fin D.size)
    (hdead : 2 * Fintype.card (XorDagVertex r) ≤ (DeadRed D u).card)
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r) :
    (deadRhoSet D u π P).card * 2 ^ (8 * 2 ^ (r - 7)) ≤ 2 ^ (2 ^ stoneBits r) := by
  classical
  let F : Finset (Fin (2 ^ stoneBits r)) := DeadRed D u \ Finset.univ.image π
  have hF_card : Fintype.card (XorDagVertex r) ≤ F.card := by
    have h3 : (Finset.univ.image π).card ≤ Fintype.card (XorDagVertex r) :=
      Finset.card_image_le.trans (by simp)
    dsimp only [F]
    finset_card
  exact deadRed_parity_killer_of_F hr10 hro hfind u π P F Finset.sdiff_subset
    (fun s hs v heq => (Finset.mem_sdiff.1 hs).2 (Finset.mem_image.2 ⟨v, Finset.mem_univ v, heq⟩))
    hF_card

private noncomputable abbrev NonLayer1 (r : ℕ) (hl1 : 1 < 2 ^ (r - 2) * r + 1) : Type _ :=
  {v : XorDagVertex r // ∀ x : Fin (2 ^ r), v ≠ .grid ⟨1, hl1⟩ x}

private noncomputable def nonLayer1Embed {r : ℕ} (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) :
    NonLayer1 r hl1 ↪ Fin (2 ^ stoneBits r) :=
  ⟨fun v => π v.val, fun _ _ h => Subtype.ext (π.injective h)⟩

private theorem card_nonLayer1 (r : ℕ) (hl1 : 1 < 2 ^ (r - 2) * r + 1) :
    Fintype.card (NonLayer1 r hl1) + 2 ^ r = Fintype.card (XorDagVertex r) := by
  classical
  let e : NonLayer1 r hl1 ⊕ Fin (2 ^ r) ≃ XorDagVertex r :=
    { toFun := Sum.elim Subtype.val (fun x => .grid ⟨1, hl1⟩ x)
      invFun := fun v =>
        if h : ∃ x, v = .grid ⟨1, hl1⟩ x then .inr h.choose
        else .inl ⟨v, fun x heq => h ⟨x, heq⟩⟩
      left_inv := by
        rintro (⟨v, hv⟩ | x)
        · have hnot : ¬ ∃ y, v = .grid ⟨1, hl1⟩ y := fun ⟨y, hy⟩ => hv y hy
          simp only [Sum.elim, hnot, ↓reduceDIte]
        · have hhex : ∃ y, XorDagVertex.grid ⟨1, hl1⟩ x = .grid ⟨1, hl1⟩ y := ⟨x, rfl⟩
          simp only [Sum.elim, hhex, ↓reduceDIte]
          congr 1
          exact (XorDagVertex.grid.inj hhex.choose_spec).2.symm
      right_inv := by
        intro v
        by_cases h : ∃ x, v = .grid ⟨1, hl1⟩ x
        · simp only [h, ↓reduceDIte, Sum.elim]
          exact h.choose_spec.symm
        · simp only [h, ↓reduceDIte, Sum.elim] }
  rw [← Fintype.card_congr e, Fintype.card_sum, Fintype.card_fin]

private def flipBit {q : ℕ} (s : Fin (2 ^ q)) (j : Fin q) : Fin (2 ^ q) :=
  ⟨s.val ^^^ 2 ^ j.val, Nat.xor_lt_two_pow s.isLt (Nat.pow_lt_pow_right one_lt_two j.isLt)⟩

private theorem flipBit_self {q : ℕ} (s : Fin (2 ^ q)) (j : Fin q) :
    flipBit (flipBit s j) j = s := by
  apply Fin.ext
  simp only [flipBit, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem flipBit_testBit_self {q : ℕ} (s : Fin (2 ^ q)) (j : Fin q) :
    (flipBit s j).val.testBit j.val = !(s.val.testBit j.val) := by
  simp only [flipBit, Nat.testBit_xor, Nat.testBit_two_pow, decide_true, Bool.xor_true]

private noncomputable def GoodCoords {r : ℕ} (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r)
    (ρ : Fin (2 ^ stoneBits r) → Bool) : Finset (Fin (2 ^ r)) :=
  haveI : DecidablePred fun w : Fin (2 ^ r) =>
    .grid ⟨1, hl1⟩ w ∈ queriedRedVerts π
      (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2 := Classical.decPred _
  haveI : DecidablePred fun w : Fin (2 ^ r) =>
    ¬ ∃ (jStar : ℕ) (y : Fin (2 ^ r)), 2 ≤ jStar ∧ jStar < 28 * 2 ^ (r - 7) ∧
      (∀ u ∈ queriedRedVerts π (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2,
        blockOfVertex r u ≠ jStar) ∧
      (∀ u ∈ queriedRedVerts π (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2,
        blockOfVertex r u ≤ jStar → isOnPath (reroutePath P jStar y w) u = false) :=
    Classical.decPred _
  let tr := tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []
  let R := queriedRedVerts π tr.2
  let R1 := Finset.univ.filter fun w : Fin (2 ^ r) => .grid ⟨1, hl1⟩ w ∈ R
  let BadR := Finset.univ.filter fun w : Fin (2 ^ r) =>
    ¬ ∃ (jStar : ℕ) (y : Fin (2 ^ r)), 2 ≤ jStar ∧ jStar < 28 * 2 ^ (r - 7) ∧
      (∀ u ∈ R, blockOfVertex r u ≠ jStar) ∧
      (∀ u ∈ R, blockOfVertex r u ≤ jStar → isOnPath (reroutePath P jStar y w) u = false)
  ((touchedLayer1 tr.2) \ R1) \ BadR

private theorem card_goodCoords_ge {r : ℕ} (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) (P : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool)
    (htb : (touchedLayer1
      (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2).card =
      32 * 2 ^ (r - 7)) :
    28 * 2 ^ (r - 7) ≤ (GoodCoords hl1 D π P ρ).card := by
  classical
  let tr := tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []
  let R := queriedRedVerts π tr.2
  change (touchedLayer1 tr.2).card = 32 * 2 ^ (r - 7) at htb
  have hcards := tracePrefix_stop_card_le hr10 D π (stoneAssign π P ρ)
  change (touchedLayer1 tr.2).card ≤ 32 * 2 ^ (r - 7) ∧ R.card ≤ 2 * 2 ^ (r - 7) at hcards
  let R1 := Finset.univ.filter fun w : Fin (2 ^ r) => .grid ⟨1, hl1⟩ w ∈ R
  have hR1_le : R1.card ≤ R.card := by
    have hinj : Function.Injective (fun w : Fin (2 ^ r) => XorDagVertex.grid ⟨1, hl1⟩ w) :=
      fun _ _ h => (XorDagVertex.grid.inj h).2
    have him : R1.image (fun w : Fin (2 ^ r) => XorDagVertex.grid ⟨1, hl1⟩ w) ⊆ R := by
      intro v hv
      simp only [Finset.mem_image, R1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      rcases hv with ⟨w, hw, rfl⟩
      exact hw
    rw [← Finset.card_image_of_injective R1 hinj]
    exact Finset.card_le_card him
  obtain ⟨jStar, hj2, hj_lt28, hclean, hbad⟩ := exists_clean_block_and_badPairs hr10 P R hcards.2
  let badPairs := Finset.univ.filter fun p : Fin (2 ^ r) × Fin (2 ^ r) =>
    ∃ u ∈ R, blockOfVertex r u ≤ jStar ∧ isOnPath (reroutePath P jStar p.2 p.1) u = true
  let BadR := Finset.univ.filter fun w : Fin (2 ^ r) =>
    ¬ ∃ (jS : ℕ) (y : Fin (2 ^ r)), 2 ≤ jS ∧ jS < 28 * 2 ^ (r - 7) ∧
      (∀ u ∈ R, blockOfVertex r u ≠ jS) ∧
      (∀ u ∈ R, blockOfVertex r u ≤ jS → isOnPath (reroutePath P jS y w) u = false)
  have hBadR_prod : BadR ×ˢ (Finset.univ : Finset (Fin (2 ^ r))) ⊆ badPairs := by
    rintro ⟨w, y⟩ hwy
    simp only [Finset.mem_product, Finset.mem_univ, and_true, BadR, Finset.mem_filter,
      true_and, not_exists, not_and] at hwy
    simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and]
    have hnot := hwy jStar y hj2 hj_lt28 hclean
    push Not at hnot
    obtain ⟨u, huR, hule, htrue⟩ := hnot
    exact ⟨u, huR, hule, Bool.eq_true_of_not_eq_false htrue⟩
  have hBadR_le : BadR.card ≤ R.card := by
    have h1 := (Finset.card_le_card hBadR_prod).trans hbad
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.two_pow_pos r)
  have hgood_eq : GoodCoords hl1 D π P ρ = (touchedLayer1 tr.2 \ R1) \ BadR := by
    ext w
    simp only [GoodCoords, tr, R, R1, BadR, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [hgood_eq]
  finset_card

private noncomputable def flipLayer1Coords {r : ℕ} (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size) (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r))
    (I : Finset (Fin (2 ^ r))) : Fin (2 ^ r) → Fin (2 ^ stoneBits r) := fun w =>
  if w ∈ I then flipBit (π (.grid ⟨1, hl1⟩ w)) (unusedBit D u (.grid ⟨1, hl1⟩ w))
  else π (.grid ⟨1, hl1⟩ w)

private theorem case1_flipMap_inj_of_ne {r : ℕ} (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause
      (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r)))
    (u : Fin D.size) (P : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool)
    {π₁ π₂ : XorDagVertex r ↪ Fin (2 ^ stoneBits r)} {I₁ I₂ : Finset (Fin (2 ^ r))}
    (hnone₁ : firstJumpTrace D π₁ P ρ D.start [] = none)
    (hu₁ : (tracePrefix D (stopPred D π₁) (stoneAssign π₁ P ρ) D.start []).1 = u)
    (hu₂ : (tracePrefix D (stopPred D π₂) (stoneAssign π₂ P ρ) D.start []).1 = u)
    (w₁ : Fin (2 ^ r)) (hw₁_1 : w₁ ∈ I₁) (hw₁_not2 : w₁ ∉ I₂)
    (hw₁_good : w₁ ∈ GoodCoords hl1 D π₁ P ρ)
    (heq : flipLayer1Coords hl1 D u π₁ I₁ = flipLayer1Coords hl1 D u π₂ I₂) :
    False := by
  classical
  simp only [GoodCoords, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
    not_not] at hw₁_good
  obtain ⟨⟨hw₁_touch, _⟩, jStar, y, hj2, hj_lt28, hclean, havoid⟩ := hw₁_good
  let P' := reroutePath P jStar y w₁
  have hagree₁ := reroutePath_agree_on_trace hr10 hnone₁ hj2 hj_lt28 hclean havoid
  obtain ⟨suff₁, hres₁, hp₁, heval₁, _⟩ :=
    tracePrefix_spec D (stopPred D π₁) (stoneAssign π₁ P ρ) D.start []
  obtain ⟨suff₂, hres₂, hp₂, heval₂, _⟩ :=
    tracePrefix_spec D (stopPred D π₂) (stoneAssign π₂ P ρ) D.start []
  let σ₁ : StoneVar (XorDagVertex r) (stoneBits r) → Bool := stoneAssign π₁ P' ρ
  let σ₂ : StoneVar (XorDagVertex r) (stoneBits r) → Bool := fun var =>
    if isLiveVar D u var then σ₁ var else stoneAssign π₂ P ρ var
  have hsuff₁ : ∀ var ∈ suff₁, σ₁ var = stoneAssign π₁ P ρ var := by
    intro var hvar
    rw [hres₁] at hagree₁
    exact hagree₁ var (List.mem_append_left _ (List.mem_reverse.2 hvar))
  have hsuff₂ : ∀ var ∈ suff₂, σ₂ var = stoneAssign π₂ P ρ var := by
    intro var hvar
    have hnot := PrefixPath.not_isLiveVar hro hp₂ hvar
    rw [hu₂] at hnot
    simp only [σ₂, hnot, ↓reduceIte]
  have hev₁ : D.eval σ₁ = D.evalFrom u σ₁ := by
    rw [DecisionDAG.eval, heval₁ σ₁ hsuff₁, hu₁]
  have hev₂ : D.eval σ₂ = D.evalFrom u σ₂ := by
    rw [DecisionDAG.eval, heval₂ σ₂ hsuff₂, hu₂]
  have hev_eq : D.eval σ₁ = D.eval σ₂ := by
    refine hev₁.trans ((evalFrom_eq_of_eq_on_live D ?_).trans hev₂.symm)
    intro var hlive
    simp only [σ₂, hlive, ↓reduceIte]
  obtain ⟨hc_mem, hc_f₁⟩ := hfind σ₁
  obtain ⟨_, hc_f₂⟩ := hfind σ₂
  rw [← hev_eq] at hc_f₂
  obtain ⟨hl1', _, hneq_c⟩ := stoneAssign_falsifies_layer1 hr10 π₁ P' ρ hc_mem hc_f₁
  have hB : 2 ^ (r - 2) = 32 * 2 ^ (r - 7) := by
    have : r - 2 = (r - 7) + 5 := by omega
    rw [this, pow_add, mul_comm]; norm_num
  have hpg1 : pathGrid P' 1 = w₁ := pathGrid_reroutePath_one (by omega) P hj2 (by omega) y w₁
  let vStar : XorDagVertex r := .grid ⟨1, hl1⟩ w₁
  have hv_eq : XorDagVertex.grid ⟨1, hl1'⟩ (pathGrid P' 1) = vStar := by
    simp only [vStar, hpg1]
  rw [hv_eq] at hneq_c
  let j₁ := unusedBit D u vStar
  have hj₁_mem : (.inl (vStar, j₁), !(π₁ vStar).val.testBit j₁.val) ∈
      stoneNeq (stoneBits r) vStar (π₁ vStar) := by
    simp only [stoneNeq, List.mem_ofFn]
    exact ⟨j₁, rfl⟩
  rw [Clause.eval_eq_false_iff] at hc_f₂
  have hlit_f : σ₂ (.inl (vStar, j₁)) = !(!(π₁ vStar).val.testBit j₁.val) :=
    hc_f₂ _ (hneq_c _ hj₁_mem)
  rw [mem_touchedLayer1_iff] at hw₁_touch
  obtain ⟨_, j₀, hj₀_mem⟩ := hw₁_touch
  have hj₀_suff : .inl (vStar, j₀) ∈ suff₁ := by
    rw [hres₁, List.append_nil, List.mem_reverse] at hj₀_mem
    exact hj₀_mem
  rw [hu₁] at hp₁
  have hj₁_dead : ¬ isLiveVar D u (.inl (vStar, j₁)) :=
    unusedBit_not_live hro hp₁ hj₀_suff
  have hσ₂_val : σ₂ (.inl (vStar, j₁)) = (π₂ vStar).val.testBit j₁.val := by
    simp only [σ₂, hj₁_dead, ↓reduceIte, stoneAssign]
  rw [hσ₂_val] at hlit_f
  have hbit_eq : (π₂ vStar).val.testBit j₁.val = (π₁ vStar).val.testBit j₁.val := by
    revert hlit_f
    cases (π₂ vStar).val.testBit j₁.val <;> cases (π₁ vStar).val.testBit j₁.val <;> decide
  have hflip := congrFun heq w₁
  simp only [flipLayer1Coords, hw₁_1, hw₁_not2, ↓reduceIte] at hflip
  have hbit_flip := congrArg (fun s : Fin (2 ^ stoneBits r) => s.val.testBit j₁.val) hflip
  have hflip_bit : (flipBit (π₁ vStar) j₁).val.testBit j₁.val = !((π₁ vStar).val.testBit j₁.val) :=
    flipBit_testBit_self (π₁ vStar) j₁
  rw [hflip_bit, hbit_eq] at hbit_flip
  revert hbit_flip
  cases (π₁ vStar).val.testBit j₁.val <;> decide

private noncomputable def case1FiberSet {r : ℕ} (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size) (π₀ : NonLayer1 r hl1 ↪ Fin (2 ^ stoneBits r))
    (P : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool) :
    Finset (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) :=
  haveI : DecidablePred fun π : XorDagVertex r ↪ Fin (2 ^ stoneBits r) =>
    nonLayer1Embed hl1 π = π₀ ∧
    firstJumpTrace D π P ρ D.start [] = none ∧
    (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).1 = u ∧
    (touchedLayer1 (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2).card =
      32 * 2 ^ (r - 7) := Classical.decPred _
  Finset.univ.filter fun π : XorDagVertex r ↪ Fin (2 ^ stoneBits r) =>
    nonLayer1Embed hl1 π = π₀ ∧
    firstJumpTrace D π P ρ D.start [] = none ∧
    (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).1 = u ∧
    (touchedLayer1 (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2).card =
      32 * 2 ^ (r - 7)

private theorem mem_case1FiberSet {r : ℕ} (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size) (π₀ : NonLayer1 r hl1 ↪ Fin (2 ^ stoneBits r))
    (P : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool)
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) :
    π ∈ case1FiberSet hl1 D u π₀ P ρ ↔
      nonLayer1Embed hl1 π = π₀ ∧
      firstJumpTrace D π P ρ D.start [] = none ∧
      (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).1 = u ∧
      (touchedLayer1 (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2).card =
        32 * 2 ^ (r - 7) := by
  simp only [case1FiberSet, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem case1_fiber_card_le {r : ℕ} (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause
      (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r)))
    (u : Fin D.size) (π₀ : NonLayer1 r hl1 ↪ Fin (2 ^ stoneBits r))
    (P : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool) :
    (case1FiberSet hl1 D u π₀ P ρ).card * 2 ^ (4 * 2 ^ (r - 7)) ≤ (2 ^ stoneBits r) ^ (2 ^ r) := by
  classical
  let fiber := case1FiberSet hl1 D u π₀ P ρ
  let t := 2 ^ (r - 7)
  let pairs := fiber.sigma fun π => (GoodCoords hl1 D π P ρ).powersetCard t
  let flipMap : (Σ π : XorDagVertex r ↪ Fin (2 ^ stoneBits r), Finset (Fin (2 ^ r))) →
      (Fin (2 ^ r) → Fin (2 ^ stoneBits r)) := fun p => flipLayer1Coords hl1 D u p.1 p.2
  have hinj : Set.InjOn flipMap (pairs : Set _) := by
    rintro ⟨π₁, I₁⟩ h₁ ⟨π₂, I₂⟩ h₂ heq
    simp only [Finset.mem_coe, pairs, Finset.mem_sigma, fiber, mem_case1FiberSet,
      Finset.mem_powersetCard] at h₁ h₂
    rcases h₁ with ⟨⟨hπ₁, hnone₁, hu₁, _⟩, hI₁_sub, hI₁_card⟩
    rcases h₂ with ⟨⟨hπ₂, _, hu₂, _⟩, _, hI₂_card⟩
    by_cases hI : I₁ = I₂
    · subst hI
      have hlayer : ∀ w : Fin (2 ^ r), π₁ (.grid ⟨1, hl1⟩ w) = π₂ (.grid ⟨1, hl1⟩ w) := by
        intro w
        have hw := congrFun heq w
        dsimp only [flipMap] at hw
        simp only [flipLayer1Coords] at hw
        by_cases hwI : w ∈ I₁
        · simp only [hwI, ↓reduceIte] at hw
          have hw' := congrArg (fun s => flipBit s (unusedBit D u (.grid ⟨1, hl1⟩ w))) hw
          have hfl₁ := flipBit_self (π₁ (.grid ⟨1, hl1⟩ w)) (unusedBit D u (.grid ⟨1, hl1⟩ w))
          have hfl₂ := flipBit_self (π₂ (.grid ⟨1, hl1⟩ w)) (unusedBit D u (.grid ⟨1, hl1⟩ w))
          rwa [hfl₁, hfl₂] at hw'
        · simp only [hwI, ↓reduceIte] at hw
          exact hw
      have hπeq : π₁ = π₂ := by
        apply DFunLike.ext
        intro v
        by_cases hv : ∃ w, v = .grid ⟨1, hl1⟩ w
        · obtain ⟨w, rfl⟩ := hv
          exact hlayer w
        · exact congrFun (congrArg DFunLike.coe (hπ₁.trans hπ₂.symm))
            ⟨v, fun w heqv => hv ⟨w, heqv⟩⟩
      subst hπeq
      rfl
    · have hne_sdiff : (I₁ \ I₂).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
        exact hI (Finset.eq_of_subset_of_card_le hempty (by omega))
      obtain ⟨w₁, hw₁_mem⟩ := hne_sdiff
      rw [Finset.mem_sdiff] at hw₁_mem
      exact False.elim (case1_flipMap_inj_of_ne hr10 hl1 hro hfind u P ρ hnone₁ hu₁ hu₂
        w₁ hw₁_mem.1 hw₁_mem.2 (hI₁_sub hw₁_mem.1) heq)
  have hpairs_le : pairs.card ≤ (2 ^ stoneBits r) ^ (2 ^ r) := by
    have hle := Finset.card_le_card_of_injOn flipMap
      (fun p _ => Finset.mem_univ (flipMap p)) hinj
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using hle
  have hchoose : 2 ^ (4 * t) ≤ (28 * t).choose t := by
    have h28 : 2 ^ 4 ≤ 28 := by norm_num
    calc 2 ^ (4 * t) = (2 ^ 4) ^ t := by rw [pow_mul]
      _ ≤ 28 ^ t := Nat.pow_le_pow_left h28 t
      _ ≤ (28 * t).choose t := by
          simpa using _root_.Nat.pow_mul_choose_le_choose_mul (by omega : 1 ≤ 28) t t
  have hsum_le : fiber.card * 2 ^ (4 * t) ≤ pairs.card := by
    calc fiber.card * 2 ^ (4 * t)
        = ∑ _π ∈ fiber, 2 ^ (4 * t) := by
          simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ π ∈ fiber, ((GoodCoords hl1 D π P ρ).powersetCard t).card := by
          refine Finset.sum_le_sum fun π hπ => ?_
          rw [mem_case1FiberSet] at hπ
          rw [Finset.card_powersetCard]
          exact hchoose.trans
            (Nat.choose_le_choose t (card_goodCoords_ge hr10 hl1 D π P ρ hπ.2.2.2))
      _ = pairs.card := by rw [← Finset.card_sigma]
  exact hsum_le.trans hpairs_le

private noncomputable def omegaJump {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))) :
    Finset ((XorDagVertex r ↪ Fin (2 ^ stoneBits r)) ×
      XorPath r × (Fin (2 ^ stoneBits r) → Bool)) :=
  haveI : DecidablePred fun ω :
      (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool) =>
      (firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start []).isSome = true := Classical.decPred _
  Finset.univ.filter fun ω => (firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start []).isSome = true

private noncomputable def omegaDead {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))) :
    Finset ((XorDagVertex r ↪ Fin (2 ^ stoneBits r)) ×
      XorPath r × (Fin (2 ^ stoneBits r) → Bool)) :=
  haveI : DecidablePred fun ω :
      (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool) =>
      firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start [] = none ∧
      2 * Fintype.card (XorDagVertex r) ≤
        (DeadRed D (tracePrefix D (stopPred D ω.1)
          (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).1).card :=
    Classical.decPred _
  Finset.univ.filter fun ω =>
    firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start [] = none ∧
    2 * Fintype.card (XorDagVertex r) ≤
      (DeadRed D (tracePrefix D (stopPred D ω.1)
        (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).1).card

private noncomputable def omegaCase2 {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))) :
    Finset ((XorDagVertex r ↪ Fin (2 ^ stoneBits r)) ×
      XorPath r × (Fin (2 ^ stoneBits r) → Bool)) :=
  haveI : DecidablePred fun ω :
      (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool) =>
      firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start [] = none ∧
      (DeadRed D (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).1).card <
        2 * Fintype.card (XorDagVertex r) ∧
      (queriedRedVerts ω.1
        (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).2).card =
        2 * 2 ^ (r - 7) := Classical.decPred _
  Finset.univ.filter fun ω =>
    firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start [] = none ∧
    (DeadRed D (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).1).card <
      2 * Fintype.card (XorDagVertex r) ∧
    (queriedRedVerts ω.1
      (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).2).card =
      2 * 2 ^ (r - 7)

private noncomputable def omegaCase1 {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))) :
    Finset ((XorDagVertex r ↪ Fin (2 ^ stoneBits r)) ×
      XorPath r × (Fin (2 ^ stoneBits r) → Bool)) :=
  haveI : DecidablePred fun ω :
      (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool) =>
      firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start [] = none ∧
      (touchedLayer1
        (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).2).card =
        32 * 2 ^ (r - 7) := Classical.decPred _
  Finset.univ.filter fun ω =>
    firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start [] = none ∧
    (touchedLayer1
      (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).2).card =
      32 * 2 ^ (r - 7)

private theorem jump_card_bound {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce) :
    (omegaJump D).card * 63 ≤
      Fintype.card
        ((XorDagVertex r ↪ Fin (2 ^ stoneBits r)) ×
          XorPath r × (Fin (2 ^ stoneBits r) → Bool)) := by
  classical
  let m := 2 ^ stoneBits r
  let Ω := (XorDagVertex r ↪ Fin m) × XorPath r × (Fin m → Bool)
  let e : Ω → ((XorDagVertex r ↪ Fin m) × (Fin m → Bool)) × XorPath r :=
    fun ⟨π, P, ρ⟩ => ((π, ρ), P)
  have he : Function.Injective e := by
    rintro ⟨π₁, P₁, ρ₁⟩ ⟨π₂, P₂, ρ₂⟩ h
    injection h with h1 h2
    injection h1 with hπ hρ
    subst hπ hρ h2
    rfl
  let sl : ((XorDagVertex r ↪ Fin m) × (Fin m → Bool)) → Finset (XorPath r) :=
    fun ⟨π, ρ⟩ =>
      Finset.univ.filter fun P : XorPath r => (firstJumpTrace D π P ρ D.start []).isSome
  have h1 := card_le_card_prod_of_slices (omegaJump D) e he sl
    (fun ⟨π, P, ρ⟩ hω => by
      simp only [omegaJump, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      simp only [sl, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hω)
    63 (Fintype.card (XorPath r)) fun ⟨π, ρ⟩ => jumpHit_card_le hr10 hro π ρ
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
  calc (omegaJump D).card * 63
      ≤ Fintype.card (XorDagVertex r ↪ Fin m) * 2 ^ m * Fintype.card (XorPath r) := h1
    _ = Fintype.card Ω := by
        simp only [Ω, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        ring

@[irreducible] private noncomputable def deadRedSlice {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size) :
    Finset ((XorDagVertex r ↪ Fin (2 ^ stoneBits r)) ×
      XorPath r × (Fin (2 ^ stoneBits r) → Bool)) :=
  haveI : DecidablePred fun ω :
      (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool) =>
      firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start [] = none ∧
      (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).1 = u ∧
      2 * Fintype.card (XorDagVertex r) ≤ (DeadRed D u).card := Classical.decPred _
  Finset.univ.filter fun ω =>
    firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start [] = none ∧
    (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).1 = u ∧
    2 * Fintype.card (XorDagVertex r) ≤ (DeadRed D u).card

private theorem mem_deadRedSlice {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size)
    (ω : (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool)) :
    ω ∈ deadRedSlice D u ↔
      firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start [] = none ∧
      (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).1 = u ∧
      2 * Fintype.card (XorDagVertex r) ≤ (DeadRed D u).card := by
  unfold deadRedSlice
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private theorem mem_deadRhoSet_of_mem_deadRedSlice {r : ℕ}
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    {u : Fin D.size}
    {g : (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool)}
    (hg : g ∈ deadRedSlice D u) :
    g.2.2 ∈ deadRhoSet D u g.1 g.2.1 := by
  rw [mem_deadRedSlice] at hg
  exact (mem_deadRhoSet D u g.1 g.2.1 g.2.2).2 ⟨hg.1, hg.2.1⟩

private theorem deadRed_slice_card_le {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause
      (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r)))
    (u : Fin D.size) :
    (deadRedSlice D u).card * 2 ^ (8 * 2 ^ (r - 7)) ≤
      Fintype.card
        ((XorDagVertex r ↪ Fin (2 ^ stoneBits r)) ×
          XorPath r × (Fin (2 ^ stoneBits r) → Bool)) := by
  let Ω := (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool)
  by_cases hdead : 2 * Fintype.card (XorDagVertex r) ≤ (DeadRed D u).card
  · let e : Ω →
        ((XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r) × (Fin (2 ^ stoneBits r) → Bool) :=
      fun g => ((g.1, g.2.1), g.2.2)
    have he : Function.Injective e := by
      rintro ⟨π₁, P₁, ρ₁⟩ ⟨π₂, P₂, ρ₂⟩ h
      simp only [e, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      rfl
    let sl : ((XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r) →
        Finset (Fin (2 ^ stoneBits r) → Bool) := fun p => deadRhoSet D u p.1 p.2
    have hmem : ∀ g ∈ deadRedSlice D u, (e g).2 ∈ sl (e g).1 := by
      intro g hg
      dsimp only [e, sl]
      exact mem_deadRhoSet_of_mem_deadRedSlice hg
    have hk : ∀ p : (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r,
        (sl p).card * 2 ^ (8 * 2 ^ (r - 7)) ≤ 2 ^ (2 ^ stoneBits r) :=
      fun p => deadRed_parity_killer hr10 hro hfind u hdead p.1 p.2
    have h1 := card_le_card_prod_of_slices (deadRedSlice D u) e he sl hmem
      (2 ^ (8 * 2 ^ (r - 7))) (2 ^ (2 ^ stoneBits r)) hk
    rw [Fintype.card_prod] at h1
    calc (deadRedSlice D u).card * 2 ^ (8 * 2 ^ (r - 7))
        ≤ Fintype.card (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) *
            Fintype.card (XorPath r) * 2 ^ (2 ^ stoneBits r) := h1
      _ = Fintype.card Ω := by
          simp only [Ω, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
            mul_assoc]
  · have hempty : deadRedSlice D u = ∅ := by
      ext ω
      rw [mem_deadRedSlice]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro _ _ h
      exact hdead h
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

private theorem card_bound_of_node_slices {α : Type*} [DecidableEq α] {n c t M : ℕ}
    {S : Finset α} {slice : Fin n → Finset α}
    (hsub : S ⊆ Finset.univ.biUnion slice)
    (hslice : ∀ u : Fin n, (slice u).card * 2 ^ ((c + 1) * t) ≤ M) (hn : n ≤ 2 ^ t) :
    S.card * 2 ^ (c * t) ≤ M := by
  have hmul : S.card * 2 ^ ((c + 1) * t) ≤ n * M := by
    calc S.card * 2 ^ ((c + 1) * t)
        ≤ (Finset.univ.biUnion slice).card * 2 ^ ((c + 1) * t) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ u : Fin n, (slice u).card) * 2 ^ ((c + 1) * t) :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ u : Fin n, (slice u).card * 2 ^ ((c + 1) * t) := Finset.sum_mul _ _ _
      _ ≤ ∑ _u : Fin n, M := Finset.sum_le_sum fun u _ => hslice u
      _ = n * M := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpow : 2 ^ ((c + 1) * t) = 2 ^ (c * t) * 2 ^ t := by
    rw [← pow_add]
    congr 1
    ring
  have hle_t : S.card * 2 ^ (c * t) * 2 ^ t ≤ M * 2 ^ t := by
    calc S.card * 2 ^ (c * t) * 2 ^ t
        = S.card * 2 ^ ((c + 1) * t) := by rw [hpow, mul_assoc]
      _ ≤ n * M := hmul
      _ ≤ 2 ^ t * M := Nat.mul_le_mul_right _ hn
      _ = M * 2 ^ t := mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hle_t (Nat.two_pow_pos t)

private theorem deadRed_card_bound {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause
      (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r)))
    (hD_le : D.size ≤ 2 ^ (2 ^ (r - 7))) :
    (omegaDead D).card * 2 ^ (7 * 2 ^ (r - 7)) ≤
      Fintype.card
        ((XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool)) :=
  card_bound_of_node_slices (c := 7) (slice := deadRedSlice D)
    (fun ω hω => by
      simp only [omegaDead, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      exact Finset.mem_biUnion.2
        ⟨_, Finset.mem_univ _, (mem_deadRedSlice D _ ω).2 ⟨hω.1, rfl, hω.2⟩⟩)
    (fun u => deadRed_slice_card_le hr10 hro hfind u) hD_le

private noncomputable def case2Slice {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size) :
    Finset ((XorDagVertex r ↪ Fin (2 ^ stoneBits r)) ×
      XorPath r × (Fin (2 ^ stoneBits r) → Bool)) :=
  haveI : DecidablePred fun ω :
      (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool) =>
      firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start [] = none ∧
      (DeadRed D u).card < 2 * Fintype.card (XorDagVertex r) ∧
      (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).1 = u ∧
      (queriedRedVerts ω.1
        (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).2).card =
        2 * 2 ^ (r - 7) := Classical.decPred _
  Finset.univ.filter fun ω =>
    firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start [] = none ∧
    (DeadRed D u).card < 2 * Fintype.card (XorDagVertex r) ∧
    (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).1 = u ∧
    (queriedRedVerts ω.1
      (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).2).card =
      2 * 2 ^ (r - 7)

private theorem mem_case2Slice {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size)
    (ω : (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool)) :
    ω ∈ case2Slice D u ↔
      firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start [] = none ∧
      (DeadRed D u).card < 2 * Fintype.card (XorDagVertex r) ∧
      (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).1 = u ∧
      (queriedRedVerts ω.1
        (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).2).card =
        2 * 2 ^ (r - 7) := by
  simp only [case2Slice, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem case2_emb_bound {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    {u : Fin D.size}
    (hdead : (DeadRed D u).card < 2 * Fintype.card (XorDagVertex r)) :
    (embHittingSet (α := XorDagVertex r) (DeadRed D u) (2 * 2 ^ (r - 7))).card *
        2 ^ (6 * 2 ^ (r - 7)) ≤
      Fintype.card (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) := by
  have hk_N : 2 * 2 ^ (r - 7) ≤ Fintype.card (XorDagVertex r) := by
    have hN_ge := card_xorDagVertex_ge r hr10
    have h2t : 2 * 2 ^ (r - 7) = 2 ^ (r - 6) := by
      have : r - 6 = (r - 7) + 1 := by omega
      rw [this, pow_add, mul_comm]; rfl
    exact (h2t ▸ Nat.pow_le_pow_right two_pos (by omega : r - 6 ≤ 2 * r)).trans hN_ge
  have h32 := (numeric_r10_bounds r hr10).1
  have hN1 : 1 ≤ Fintype.card (XorDagVertex r) :=
    (Nat.one_le_two_pow).trans (card_xorDagVertex_ge r hr10)
  have hNN : Fintype.card (XorDagVertex r) ≤ Fintype.card (XorDagVertex r) ^ 2 :=
    Nat.le_self_pow (by norm_num) _
  have hsq_pos : 0 < Fintype.card (XorDagVertex r) ^ 2 :=
    Nat.pow_pos hN1
  have hlt32 : Fintype.card (XorDagVertex r) ^ 2 < 32 * Fintype.card (XorDagVertex r) ^ 2 := by
    have := Nat.mul_lt_mul_of_pos_right (by decide : 1 < 32) hsq_pos
    simpa only [one_mul] using this
  have hN_lt_m : Fintype.card (XorDagVertex r) < 2 ^ stoneBits r :=
    (hNN.trans_lt hlt32).trans_le h32
  have hNm' : Fintype.card (XorDagVertex r) ≤ Fintype.card (Fin (2 ^ stoneBits r)) := by
    rw [Fintype.card_fin]
    exact hN_lt_m.le
  have h16 : 2 ^ 3 * (Fintype.card (XorDagVertex r) * (DeadRed D u).card) ≤
      16 * Fintype.card (XorDagVertex r) ^ 2 := by
    have h1 : Fintype.card (XorDagVertex r) * (DeadRed D u).card ≤
        Fintype.card (XorDagVertex r) * (2 * Fintype.card (XorDagVertex r)) :=
      Nat.mul_le_mul_left _ hdead.le
    rw [show (2 ^ 3 : ℕ) = 8 by norm_num]
    calc 8 * (Fintype.card (XorDagVertex r) * (DeadRed D u).card)
        ≤ 8 * (Fintype.card (XorDagVertex r) * (2 * Fintype.card (XorDagVertex r))) :=
          Nat.mul_le_mul_left 8 h1
      _ = 16 * Fintype.card (XorDagVertex r) ^ 2 := by ring
  have hpow_base : 2 ^ 3 * (Fintype.card (XorDagVertex r) * (DeadRed D u).card) ≤
      2 ^ stoneBits r - Fintype.card (XorDagVertex r) := by
    refine Nat.le_sub_of_add_le ?_
    calc 2 ^ 3 * (Fintype.card (XorDagVertex r) * (DeadRed D u).card) +
          Fintype.card (XorDagVertex r)
        ≤ 16 * Fintype.card (XorDagVertex r) ^ 2 + Fintype.card (XorDagVertex r) ^ 2 :=
          Nat.add_le_add h16 hNN
      _ = 17 * Fintype.card (XorDagVertex r) ^ 2 := by ring
      _ ≤ 32 * Fintype.card (XorDagVertex r) ^ 2 :=
          Nat.mul_le_mul_right _ (by decide)
      _ ≤ 2 ^ stoneBits r := h32
  have hpow_le : (2 ^ 3 * (Fintype.card (XorDagVertex r) * (DeadRed D u).card)) ^
        (2 * 2 ^ (r - 7)) ≤
      (2 ^ stoneBits r - Fintype.card (XorDagVertex r)) ^ (2 * 2 ^ (r - 7)) :=
    Nat.pow_le_pow_left hpow_base (2 * 2 ^ (r - 7))
  have hhit :=
    card_emb_hitting_ge_le (α := XorDagVertex r) (DeadRed D u) (2 * 2 ^ (r - 7)) hk_N hNm'
  rw [Fintype.card_fin] at hhit
  have hpow6 : 2 ^ (6 * 2 ^ (r - 7)) = (2 ^ 3) ^ (2 * 2 ^ (r - 7)) := by
    rw [← pow_mul, show 3 * (2 * 2 ^ (r - 7)) = 6 * 2 ^ (r - 7) by ring]
  have hfin : (embHittingSet (α := XorDagVertex r) (DeadRed D u) (2 * 2 ^ (r - 7))).card *
        2 ^ (6 * 2 ^ (r - 7)) *
        (2 ^ stoneBits r - Fintype.card (XorDagVertex r)) ^ (2 * 2 ^ (r - 7)) ≤
      Fintype.card (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) *
        (2 ^ stoneBits r - Fintype.card (XorDagVertex r)) ^ (2 * 2 ^ (r - 7)) := by
    calc (embHittingSet (α := XorDagVertex r) (DeadRed D u) (2 * 2 ^ (r - 7))).card *
          2 ^ (6 * 2 ^ (r - 7)) *
          (2 ^ stoneBits r - Fintype.card (XorDagVertex r)) ^ (2 * 2 ^ (r - 7))
        = (embHittingSet (α := XorDagVertex r) (DeadRed D u) (2 * 2 ^ (r - 7))).card *
            (2 ^ stoneBits r - Fintype.card (XorDagVertex r)) ^ (2 * 2 ^ (r - 7)) *
            (2 ^ 3) ^ (2 * 2 ^ (r - 7)) := by
          rw [hpow6, mul_right_comm]
      _ ≤ ((Fintype.card (XorDagVertex r) * (DeadRed D u).card) ^ (2 * 2 ^ (r - 7)) *
            Fintype.card (XorDagVertex r ↪ Fin (2 ^ stoneBits r))) *
            (2 ^ 3) ^ (2 * 2 ^ (r - 7)) :=
          Nat.mul_le_mul_right _ hhit
      _ = Fintype.card (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) *
            (2 ^ 3 * (Fintype.card (XorDagVertex r) * (DeadRed D u).card)) ^
            (2 * 2 ^ (r - 7)) := by
          rw [mul_assoc, mul_comm (Fintype.card _) ((2 ^ 3) ^ (2 * 2 ^ (r - 7))), ← mul_assoc,
            ← mul_pow, mul_comm _ (Fintype.card _),
            mul_comm (Fintype.card (XorDagVertex r) * (DeadRed D u).card) (2 ^ 3)]
      _ ≤ Fintype.card (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) *
            (2 ^ stoneBits r - Fintype.card (XorDagVertex r)) ^ (2 * 2 ^ (r - 7)) :=
          Nat.mul_le_mul_left _ hpow_le
  exact Nat.le_of_mul_le_mul_right hfin (Nat.pow_pos (Nat.sub_pos_of_lt hN_lt_m))

private theorem case2_slice_card_le {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce) (u : Fin D.size) :
    (case2Slice D u).card * 2 ^ (6 * 2 ^ (r - 7)) ≤
      Fintype.card
        ((XorDagVertex r ↪ Fin (2 ^ stoneBits r)) ×
          XorPath r × (Fin (2 ^ stoneBits r) → Bool)) := by
  classical
  let Ω := (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool)
  by_cases hdead : (DeadRed D u).card < 2 * Fintype.card (XorDagVertex r)
  · let e : Ω →
        (XorPath r × (Fin (2 ^ stoneBits r) → Bool)) × (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) :=
      fun ⟨π, P, ρ⟩ => ((P, ρ), π)
    have he : Function.Injective e := by
      rintro ⟨π₁, P₁, ρ₁⟩ ⟨π₂, P₂, ρ₂⟩ h
      injection h with h1 h2
      injection h1 with hP hρ
      subst hP hρ h2
      rfl
    let sl : (XorPath r × (Fin (2 ^ stoneBits r) → Bool)) →
        Finset (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) :=
      fun _ => embHittingSet (α := XorDagVertex r) (DeadRed D u) (2 * 2 ^ (r - 7))
    have h1 := card_le_card_prod_of_slices (case2Slice D u) e he sl
      (fun ⟨π, P, ρ⟩ hω => by
        rw [mem_case2Slice] at hω
        rw [mem_embHittingSet]
        obtain ⟨_, _, hu_eq, hrv_card⟩ := hω
        rw [← hrv_card]
        refine Finset.card_le_card fun v hv => ?_
        simp only [queriedRedVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        obtain ⟨suff, hres, hp, _, _⟩ :=
          tracePrefix_spec D (stopPred D π) (stoneAssign π P ρ) D.start []
        have hsuff : .inr (π v) ∈ suff := by
          rw [hres, List.append_nil, List.mem_reverse] at hv
          exact hv
        rw [hu_eq] at hp
        exact (mem_deadRed_iff D u (π v)).2 (PrefixPath.not_isLiveVar hro hp hsuff))
      (2 ^ (6 * 2 ^ (r - 7))) (Fintype.card (XorDagVertex r ↪ Fin (2 ^ stoneBits r)))
      fun _ => case2_emb_bound hr10 hdead
    rw [Fintype.card_prod] at h1
    calc (case2Slice D u).card * 2 ^ (6 * 2 ^ (r - 7))
        ≤ Fintype.card (XorPath r) * Fintype.card (Fin (2 ^ stoneBits r) → Bool) *
            Fintype.card (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) := h1
      _ = Fintype.card Ω := by
          simp only [Ω, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          ring
  · have hempty : case2Slice D u = ∅ := by
      ext ω
      rw [mem_case2Slice]
      simp only [Finset.notMem_empty, iff_false, not_and]
      intro _ h _ _
      exact hdead h
    rw [hempty, Finset.card_empty, zero_mul]
    exact Nat.zero_le _

private theorem case2_card_bound {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (hD_le : D.size ≤ 2 ^ (2 ^ (r - 7))) :
    (omegaCase2 D).card * 2 ^ (5 * 2 ^ (r - 7)) ≤
      Fintype.card
        ((XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool)) :=
  card_bound_of_node_slices (c := 5) (slice := case2Slice D)
    (fun ω hω => by
      simp only [omegaCase2, Finset.mem_filter, Finset.mem_univ, true_and] at hω
      exact Finset.mem_biUnion.2
        ⟨_, Finset.mem_univ _, (mem_case2Slice D _ ω).2 ⟨hω.1, hω.2.1, rfl, hω.2.2⟩⟩)
    (fun u => case2_slice_card_le hr10 hro u) hD_le

private noncomputable def case1MidSet {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size) (P : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool) :
    Finset (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) :=
  haveI : DecidablePred fun π : XorDagVertex r ↪ Fin (2 ^ stoneBits r) =>
    firstJumpTrace D π P ρ D.start [] = none ∧
    (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).1 = u ∧
    (touchedLayer1 (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2).card =
      32 * 2 ^ (r - 7) := Classical.decPred _
  Finset.univ.filter fun π : XorDagVertex r ↪ Fin (2 ^ stoneBits r) =>
    firstJumpTrace D π P ρ D.start [] = none ∧
    (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).1 = u ∧
    (touchedLayer1 (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2).card =
      32 * 2 ^ (r - 7)

private theorem mem_case1MidSet {r : ℕ}
    (D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r))))
    (u : Fin D.size) (P : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool)
    (π : XorDagVertex r ↪ Fin (2 ^ stoneBits r)) :
    π ∈ case1MidSet D u P ρ ↔
      firstJumpTrace D π P ρ D.start [] = none ∧
      (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).1 = u ∧
      (touchedLayer1 (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).2).card =
        32 * 2 ^ (r - 7) := by
  simp only [case1MidSet, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem case1_mid_card_le {r : ℕ} (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause
      (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r)))
    (u : Fin D.size) (P : XorPath r) (ρ : Fin (2 ^ stoneBits r) → Bool) :
    (case1MidSet D u P ρ).card * 2 ^ (4 * 2 ^ (r - 7)) ≤
      2 * Fintype.card (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) := by
  let N := Fintype.card (XorDagVertex r)
  let m := 2 ^ stoneBits r
  let e' : (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) →
      (NonLayer1 r hl1 ↪ Fin (2 ^ stoneBits r)) × (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) :=
    fun π => (nonLayer1Embed hl1 π, π)
  have he' : Function.Injective e' := fun _ _ h => (Prod.mk.inj h).2
  let fib : (NonLayer1 r hl1 ↪ Fin (2 ^ stoneBits r)) →
      Finset (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) := fun π₀ =>
    case1FiberSet hl1 D u π₀ P ρ
  have hsum_fib := card_le_card_prod_of_slices (case1MidSet D u P ρ) e' he' fib
    (fun π hπ => by
      rw [mem_case1MidSet] at hπ
      exact (mem_case1FiberSet hl1 D u _ P ρ π).2 ⟨rfl, hπ⟩)
    (2 ^ (4 * 2 ^ (r - 7))) (m ^ (2 ^ r)) fun π₀ =>
      case1_fiber_card_le hr10 hl1 hro hfind u π₀ P ρ
  have hm_pow := (numeric_r10_bounds r hr10).2.1
  have hcnl := card_nonLayer1 r hl1
  have h32 := (numeric_r10_bounds r hr10).1
  have hNm : N ≤ m := by
    have hN1 : 1 ≤ N := (Nat.one_le_two_pow).trans (card_xorDagVertex_ge r hr10)
    have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
    exact (hNN.trans (by omega : N ^ 2 ≤ 32 * N ^ 2)).trans h32
  have hdesc_w : (m - N) ^ (2 ^ r) ≤
      (m - Fintype.card (NonLayer1 r hl1)).descFactorial (2 ^ r) :=
    (Nat.pow_le_pow_left (by omega) (2 ^ r)).trans
      (Nat.pow_sub_le_descFactorial (m - Fintype.card (NonLayer1 r hl1)) (2 ^ r))
  calc (case1MidSet D u P ρ).card * 2 ^ (4 * 2 ^ (r - 7))
      ≤ Fintype.card (NonLayer1 r hl1 ↪ Fin (2 ^ stoneBits r)) * m ^ (2 ^ r) := hsum_fib
    _ ≤ m.descFactorial (Fintype.card (NonLayer1 r hl1)) * (2 * (m - N) ^ (2 ^ r)) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin]
        exact Nat.mul_le_mul_left _ hm_pow
    _ ≤ 2 * (m.descFactorial (Fintype.card (NonLayer1 r hl1)) *
          (m - Fintype.card (NonLayer1 r hl1)).descFactorial (2 ^ r)) := by
        have hmul := Nat.mul_le_mul_left (m.descFactorial (Fintype.card (NonLayer1 r hl1))) hdesc_w
        linarith only [hmul]
    _ = 2 * m.descFactorial N := by rw [← descFactorial_add_right, hcnl]
    _ = 2 * Fintype.card (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin]

private theorem case1_card_bound {r : ℕ} (hr10 : 10 ≤ r) (hl1 : 1 < 2 ^ (r - 2) * r + 1)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause
      (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r)))
    (hD_le : D.size ≤ 2 ^ (2 ^ (r - 7))) :
    (omegaCase1 D).card * 2 ^ (3 * 2 ^ (r - 7)) ≤
      2 * Fintype.card
        ((XorDagVertex r ↪ Fin (2 ^ stoneBits r)) ×
          XorPath r × (Fin (2 ^ stoneBits r) → Bool)) := by
  classical
  let t := 2 ^ (r - 7)
  let Ω := (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool)
  let slice : Fin D.size → Finset Ω := fun u => Finset.univ.filter fun ω =>
    firstJumpTrace D ω.1 ω.2.1 ω.2.2 D.start [] = none ∧
    (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).1 = u ∧
    (touchedLayer1
      (tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).2).card =
      32 * 2 ^ (r - 7)
  have hsub1 : omegaCase1 D ⊆ Finset.univ.biUnion slice := by
    intro ω hω
    simp only [omegaCase1, Finset.mem_filter, Finset.mem_univ, true_and] at hω
    refine Finset.mem_biUnion.2
      ⟨(tracePrefix D (stopPred D ω.1) (stoneAssign ω.1 ω.2.1 ω.2.2) D.start []).1,
        Finset.mem_univ _, ?_⟩
    simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hω
  have hslice_le : ∀ u : Fin D.size, (slice u).card * 2 ^ (4 * t) ≤ 2 * Fintype.card Ω := by
    intro u
    let e : Ω →
        (XorPath r × (Fin (2 ^ stoneBits r) → Bool)) × (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) :=
      fun ⟨π, P, ρ⟩ => ((P, ρ), π)
    have he : Function.Injective e := by
      rintro ⟨π₁, P₁, ρ₁⟩ ⟨π₂, P₂, ρ₂⟩ h
      injection h with h1 h2
      injection h1 with hP hρ
      subst hP hρ h2
      rfl
    let sl : (XorPath r × (Fin (2 ^ stoneBits r) → Bool)) →
        Finset (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) := fun ⟨P, ρ⟩ => case1MidSet D u P ρ
    have h1 := card_le_card_prod_of_slices (slice u) e he sl
      (fun ⟨π, P, ρ⟩ hω => by
        simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and] at hω
        exact (mem_case1MidSet D u P ρ π).2 hω)
      (2 ^ (4 * t)) (2 * Fintype.card (XorDagVertex r ↪ Fin (2 ^ stoneBits r))) fun ⟨P, ρ⟩ =>
        case1_mid_card_le hr10 hl1 hro hfind u P ρ
    rw [Fintype.card_prod] at h1
    calc (slice u).card * 2 ^ (4 * t)
        ≤ Fintype.card (XorPath r) * Fintype.card (Fin (2 ^ stoneBits r) → Bool) *
            (2 * Fintype.card (XorDagVertex r ↪ Fin (2 ^ stoneBits r))) := h1
      _ = 2 * Fintype.card Ω := by
          simp only [Ω, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          ring
  exact card_bound_of_node_slices (c := 3) (slice := slice) hsub1 hslice_le hD_le

private theorem card_stoneEmb_pos {r : ℕ} (hr10 : 10 ≤ r) :
    0 < Fintype.card (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) := by
  let N := Fintype.card (XorDagVertex r)
  have h32 := (numeric_r10_bounds r hr10).1
  have hN1 : 1 ≤ N := (Nat.one_le_two_pow).trans (card_xorDagVertex_ge r hr10)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have hNm : N ≤ 2 ^ stoneBits r := (hNN.trans (by omega : N ^ 2 ≤ 32 * N ^ 2)).trans h32
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.mul_pos (Nat.factorial_pos N) (Nat.choose_pos hNm)

/-- **Read-once `DecisionDAG` exponential lower bound on XOR-DAG binary stone formulas**: for every
`r ≥ 10`, any read-once search `DecisionDAG` solving `Search(binaryStoneCNF ...)` on
`XorDagVertex r` has size at least `2 ^ (2 ^ (r - 7))`. -/
theorem two_pow_le_size_decisionDAG_binaryStoneCNF {r : ℕ} (hr10 : 10 ≤ r)
    {D : DecisionDAG (StoneVar (XorDagVertex r) (stoneBits r))
      (Clause (StoneVar (XorDagVertex r) (stoneBits r)))}
    (hro : D.IsReadOnce)
    (hfind : D.FindsFalsifiedClause
      (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r))) :
    2 ^ (2 ^ (r - 7)) ≤ D.size := by
  classical
  have hr : 0 < r := by omega
  have hl1 : 1 < 2 ^ (r - 2) * r + 1 := by
    have : 1 ≤ 2 ^ (r - 2) * r := Nat.mul_pos Nat.one_le_two_pow hr
    omega
  by_contra hlt
  have hD_le : D.size ≤ 2 ^ (2 ^ (r - 7)) := by omega
  let t := 2 ^ (r - 7)
  let N := Fintype.card (XorDagVertex r)
  let Ω := (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) × XorPath r × (Fin (2 ^ stoneBits r) → Bool)
  let S_jump := omegaJump D
  let S_dead := omegaDead D
  let S_case2 := omegaCase2 D
  let S_case1 := omegaCase1 D
  have hcover : (Finset.univ : Finset Ω) ⊆ S_jump ∪ S_dead ∪ S_case2 ∪ S_case1 := by
    intro ⟨π, P, ρ⟩ _
    by_cases hj : (firstJumpTrace D π P ρ D.start []).isSome = true
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
      simp only [S_jump, omegaJump, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
    · have hnone : firstJumpTrace D π P ρ D.start [] = none :=
        Option.not_isSome_iff_eq_none.1 hj
      have hstop := no_leaf_of_not_jump hr10 hro hfind hnone
      simp only [stopPred, decide_eq_true_eq] at hstop
      rcases hstop with htb | hrv
      · refine Finset.mem_union_right _ ?_
        simp only [S_case1, omegaCase1, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hnone, htb⟩
      · by_cases hd : 2 * N ≤
            (DeadRed D (tracePrefix D (stopPred D π) (stoneAssign π P ρ) D.start []).1).card
        · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))
          simp only [S_dead, omegaDead, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hnone, hd⟩
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
          simp only [S_case2, omegaCase2, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hnone, Nat.lt_of_not_le hd, hrv⟩
  have hjump_bound : S_jump.card * 63 ≤ Fintype.card Ω := jump_card_bound hr10 hro
  have hdead_bound : S_dead.card * 2 ^ (7 * t) ≤ Fintype.card Ω :=
    deadRed_card_bound hr10 hro hfind hD_le
  have hcase2_bound : S_case2.card * 2 ^ (5 * t) ≤ Fintype.card Ω :=
    case2_card_bound hr10 hro hD_le
  have hcase1_bound : S_case1.card * 2 ^ (3 * t) ≤ 2 * Fintype.card Ω :=
    case1_card_bound hr10 hl1 hro hfind hD_le
  have ht8 : 8 ≤ t := Nat.pow_le_pow_right two_pos (by omega : 3 ≤ r - 7)
  have h63_7 : 63 ≤ 2 ^ (7 * t) := by nat_log
  have h63_5 : 63 ≤ 2 ^ (5 * t) := by nat_log
  have h126_3 : 126 ≤ 2 ^ (3 * t) := by nat_log
  have hS_dead63 : S_dead.card * 63 ≤ Fintype.card Ω :=
    (Nat.mul_le_mul_left S_dead.card h63_7).trans hdead_bound
  have hS_case263 : S_case2.card * 63 ≤ Fintype.card Ω :=
    (Nat.mul_le_mul_left S_case2.card h63_5).trans hcase2_bound
  have hS_case163 : S_case1.card * 63 ≤ Fintype.card Ω := by
    have h126 : S_case1.card * 126 ≤ 2 * Fintype.card Ω :=
      (Nat.mul_le_mul_left S_case1.card h126_3).trans hcase1_bound
    omega
  have htot_cov : Fintype.card Ω ≤ S_jump.card + S_dead.card + S_case2.card + S_case1.card := by
    rw [← Finset.card_univ]
    finset_card
  have hbad_ineq : Fintype.card Ω * 63 ≤ 4 * Fintype.card Ω := by
    calc Fintype.card Ω * 63
        ≤ (S_jump.card + S_dead.card + S_case2.card + S_case1.card) * 63 :=
          Nat.mul_le_mul_right 63 htot_cov
      _ = S_jump.card * 63 + S_dead.card * 63 + S_case2.card * 63 + S_case1.card * 63 := by ring
      _ ≤ Fintype.card Ω + Fintype.card Ω + Fintype.card Ω + Fintype.card Ω := by omega
      _ = 4 * Fintype.card Ω := by ring
  have hΩ_pos : 0 < Fintype.card Ω := by
    have h1 : 0 < Fintype.card (XorDagVertex r ↪ Fin (2 ^ stoneBits r)) := card_stoneEmb_pos hr10
    have h2 : 0 < Fintype.card (XorPath r) :=
      Fintype.card_pos_iff.2 ⟨⟨⟨0, Nat.two_pow_pos r⟩, fun _ => false⟩⟩
    have h3 : 0 < 2 ^ (2 ^ stoneBits r) := Nat.two_pow_pos (2 ^ stoneBits r)
    simp only [Ω, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.mul_pos h1 (Nat.mul_pos h2 h3)
  omega

/-- **Regular Resolution exponential lower bound on XOR-DAG binary stone formulas**: for every
`r ≥ 10`, any Regular Resolution refutation of `binaryStoneCNF` on `XorDagVertex r` has size at
least `2 ^ 2 ^ (r - 7)`. -/
theorem two_pow_le_regularRefutableInSize_binaryStoneCNF {r s : ℕ} (hr10 : 10 ≤ r)
    (h : (binaryStoneCNF (xorPreds r) (xorSink r (by omega)) (stoneBits r)).RegularRefutableInSize
      s) :
    2 ^ (2 ^ (r - 7)) ≤ s := by
  obtain ⟨D, hro, hfind, hle⟩ :=
    (CNF.regularRefutableInSize_iff_exists_readOnce_decisionDAG _ _).1 h
  exact (two_pow_le_size_decisionDAG_binaryStoneCNF hr10 hro hfind).trans hle

/-- **`Regular ⊊ General`** (following the stone-formula paradigm of
Alekhnovich–Johannsen–Pitassi–Urquhart [AlekhnovichJohannsenPitassiUrquhart2007]): the
variant `binaryStoneCNF` on `XorDagVertex` has `8 * V ^ 4`-size General Resolution refutations
(`PolynomiallyBounded` in the number of variables `V`), while every polynomial bound on `V` is
eventually strictly violated by every Regular Resolution refutation. Unlike the source's unary
`P_{v,j}` Stone encoding on pebbling-hard graphs, this formalization uses binary stone variables
`StoneVar` on the bespoke XOR-grid-tree `xorPreds` with `2 ^ stoneBits r` stones
(`≥ 256 * (N + 2) ^ 4`) and an original regular lower bound `2 ^ (2 ^ (r - 7))`
(`2 ^ Θ̃(V ^ (1 / 8))`). -/
theorem regular_ssubset_general :
    (∀ r, (binaryStoneCNF (xorPreds (r + 1)) (xorSink (r + 1) (Nat.succ_pos r))
        (stoneBits (r + 1))).RefutableInSize
      (8 * Fintype.card (StoneVar (XorDagVertex (r + 1)) (stoneBits (r + 1))) ^ 4)) ∧
    PolynomiallyBounded (fun n => 8 * n ^ 4) ∧
    ∀ {p : ℕ → ℕ}, PolynomiallyBounded p →
      ∀ᶠ r in Filter.atTop,
        ∀ P : CNF.ResolutionDAG
            (binaryStoneCNF (xorPreds (r + 1)) (xorSink (r + 1) (Nat.succ_pos r))
              (stoneBits (r + 1))),
          P.IsRegular →
            p (Fintype.card (StoneVar (XorDagVertex (r + 1)) (stoneBits (r + 1)))) < P.size := by
  refine ⟨fun r => refutableInSize_binaryStoneCNF_xorDag (r + 1) (Nat.succ_pos r),
    by fun_prop, ?_⟩
  intro p hp
  obtain ⟨c, d, hpb⟩ := polynomiallyBounded_iff_le.1 hp
  let cLog := Nat.clog 2 (c + 1)
  have hc_le : c ≤ 2 ^ cLog :=
    (Nat.le_succ c).trans (Nat.le_pow_clog one_lt_two (c + 1))
  have hdom : PolynomiallyBounded fun k => cLog + d * (12 * (k + 7) + 10) + 1 := by fun_prop
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hdom.eventually_lt_two_pow
  refine Filter.eventually_atTop.2 ⟨K + 9, fun r hr P hreg => ?_⟩
  have hr10 : 10 ≤ r + 1 := by omega
  let r' := r + 1
  let k := r' - 7
  have hk_ge : K ≤ k := by simp only [k, r']; omega
  have hlt := hK k hk_ge
  let N := Fintype.card (XorDagVertex r')
  let q := stoneBits r'
  let V := Fintype.card (StoneVar (XorDagVertex r') q)
  have hN_le : N ≤ 2 ^ (3 * r') := by
    have := card_xorDagVertex_le r' hr10
    omega
  have hq_le : q ≤ 12 * r' + 8 := stoneBits_le r' hr10
  have hq_pow : q ≤ 2 ^ (r' + 2) := by
    have hlin : ∀ m, 10 ≤ m → 12 * m + 8 ≤ 2 ^ (m + 2) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm _ =>
        rw [show m + 1 + 2 = (m + 2) + 1 by omega, pow_succ']
        have : 2 ^ 12 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right two_pos (by omega)
        omega
    exact hq_le.trans (hlin r' hr10)
  have hV_le : V ≤ 2 ^ (12 * r' + 9) := by
    have hV_eq : V = N * q + 2 ^ q := by
      dsimp only [V, N, q]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [hV_eq]
    nat_log
  have hV1 : V + 1 ≤ 2 ^ (12 * r' + 10) := by nat_log
  have hp_lt : p V < 2 ^ (2 ^ k) := by
    have hr'_eq : r' = k + 7 := by simp only [k]; omega
    have := hpb V
    rw [hr'_eq] at hV1
    nat_log
  have hlb : 2 ^ (2 ^ k) ≤ P.size :=
    two_pow_le_regularRefutableInSize_binaryStoneCNF hr10 ⟨P, hreg, le_rfl⟩
  exact hp_lt.trans_le hlb

open Cslib.Pebbling CNF.PebblingSpace in
/-- **The strict Resolution proof complexity hierarchy**:
`Tree-Like ⊆ Regular ⊆ General`, with strict superpolynomial separations `Tree-Like ⊊ Regular`
(originally [Urquhart1995], proved here on `xorPebbling (pyramid h) (.top h)` via
[Nordstrom2013], [Klawe1985], [EstebanToran2001], [Toran2004]) and `Regular ⊊ General`
(adapted from [AlekhnovichJohannsenPitassiUrquhart2007] via the `binaryStoneCNF` variant
on `xorPreds` with binary `StoneVar` variables and `2 ^ (2 ^ (r - 7))` lower bound). -/
theorem resolution_hierarchy :
    (∀ {V : Type*} [DecidableEq V] {φ : CNF V} (d : φ.Derivation []),
      φ.RegularRefutableInSize d.size) ∧
    ((∀ h, (xorPebbling (pyramid h) (PyramidVertex.top h)).RegularRefutableInSize
        (13 * Fintype.card (PyramidVertex h × Bool) + 5)) ∧
      PolynomiallyBounded (fun n => 13 * n + 5) ∧
      ∀ {p : ℕ → ℕ}, PolynomiallyBounded p →
        ∀ᶠ h in Filter.atTop,
          ∀ d : (xorPebbling (pyramid h) (PyramidVertex.top h)).Derivation [],
            p (Fintype.card (PyramidVertex h × Bool)) < d.size) ∧
    (∀ {V : Type*} [DecidableEq V] {φ : CNF V} {s : ℕ},
      φ.RegularRefutableInSize s → φ.RefutableInSize s) ∧
    ((∀ r, (binaryStoneCNF (xorPreds (r + 1)) (xorSink (r + 1) (Nat.succ_pos r))
          (stoneBits (r + 1))).RefutableInSize
        (8 * Fintype.card (StoneVar (XorDagVertex (r + 1)) (stoneBits (r + 1))) ^ 4)) ∧
      PolynomiallyBounded (fun n => 8 * n ^ 4) ∧
      ∀ {p : ℕ → ℕ}, PolynomiallyBounded p →
        ∀ᶠ r in Filter.atTop,
          ∀ P : CNF.ResolutionDAG
              (binaryStoneCNF (xorPreds (r + 1)) (xorSink (r + 1) (Nat.succ_pos r))
                (stoneBits (r + 1))),
            P.IsRegular →
              p (Fintype.card (StoneVar (XorDagVertex (r + 1)) (stoneBits (r + 1)))) < P.size) :=
  ⟨fun d => d.exists_regularRefutableInSize, treeLike_ssubset_regular,
    fun h => h.refutableInSize, regular_ssubset_general⟩

end RegularVsGeneral

end Cslib.Logic.PL
