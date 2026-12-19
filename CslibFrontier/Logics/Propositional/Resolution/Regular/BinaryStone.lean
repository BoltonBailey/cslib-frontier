/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.Nat.BigOperators
import CslibFrontier.Logics.Propositional.CNF.Eval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# XOR-DAG binary Stone CNF formulas and General Resolution upper bound

Defines the XOR-grid-tree DAG family (`XorDagVertex`, `xorSink`, `xorPreds`), the binary Stone
CNF formula `binaryStoneCNF` with `2 ^ stoneBits r` stones, its clause-membership, width, and
clause-count characterizations, and the polynomial-size General Resolution refutation upper bound
`refutableInSize_binaryStoneCNF_of_height` and `refutableInSize_binaryStoneCNF_xorDag`.

## Main definitions

* `Cslib.Logic.PL.XorDagVertex`, `Cslib.Logic.PL.xorSink`, `Cslib.Logic.PL.xorPreds`:
  the XOR-grid-tree DAG of parameter `r`.
* `Cslib.Logic.PL.stoneBits`, `Cslib.Logic.PL.StoneVar`, `Cslib.Logic.PL.stoneNeq`,
  `Cslib.Logic.PL.stoneSourceClause`, `Cslib.Logic.PL.stoneInternalClause`,
  `Cslib.Logic.PL.stoneSinkClause`, `Cslib.Logic.PL.binaryStoneCNF`: the binary Stone CNF family.

## Main results

* `Cslib.Logic.PL.card_xorDagVertex`: exact vertex count of `XorDagVertex r`.
* `Cslib.Logic.PL.mem_binaryStoneCNF_iff`, `Cslib.Logic.PL.length_le_of_mem_binaryStoneCNF`,
  `Cslib.Logic.PL.binaryStoneCNF_length_le`: clause membership, width `≤ 3 * q + 3`, and
  polynomial clause-count upper bound.
* `Cslib.Logic.PL.refutableInSize_binaryStoneCNF_of_height`,
  `Cslib.Logic.PL.refutableInSize_binaryStoneCNF_xorDag`: polynomial-size General Resolution
  refutations of `binaryStoneCNF`.
-/

public section

namespace Cslib.Logic.PL

open scoped Finset

/-! ### 1. XOR-grid-tree DAG and binary Stone CNF definitions -/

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

/-- Exact vertex count of `XorDagVertex r`: `(2 ^ (r - 2) * r + 1) * 2 ^ r + (2 ^ r - 1)`. -/
theorem card_xorDagVertex (r : ℕ) :
    Fintype.card (XorDagVertex r) = (2 ^ (r - 2) * r + 1) * 2 ^ r + (2 ^ r - 1) := by
  change (Finset.univ.map _).card = _
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_sigma, Fintype.card_fin, Nat.sum_fin_two_pow]

/-- Unique sink of `XorDagVertex r` (`tree 0 0`) for `r > 0`. -/
@[expose] def xorSink (r : ℕ) (hr : 0 < r) : XorDagVertex r :=
  .tree ⟨0, hr⟩ ⟨0, by simp only [pow_zero, Nat.zero_lt_one]⟩

/-- Predecessor pair in the XOR-grid-tree DAG (`none` at grid layer `0` sources). -/
@[expose] def xorPreds (r : ℕ) : XorDagVertex r → Option (XorDagVertex r × XorDagVertex r)
  | .grid ⟨0, _⟩ _ => none
  | .grid ⟨k + 1, hk⟩ x =>
      have hr : 0 < r := by
        cases r
        · simp only [mul_zero, Nat.zero_add] at hk
          omega
        · exact Nat.succ_pos _
      have hbit_lt : 2 ^ (k % r) < 2 ^ r := Nat.pow_lt_pow_right Nat.one_lt_two (Nat.mod_lt k hr)
      some (.grid ⟨k, by omega⟩ x,
        .grid ⟨k, by omega⟩ ⟨x.val ^^^ 2 ^ (k % r), Nat.xor_lt_two_pow x.isLt hbit_lt⟩)
  | .tree ⟨d, hd⟩ ⟨i, hi⟩ =>
      have hi' : i < 2 ^ d := hi
      if hd1 : d + 1 < r then
        have hlt : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ, mul_comm]
        some (.tree ⟨d + 1, hd1⟩ ⟨2 * i, by dsimp only; rw [hlt]; omega⟩,
              .tree ⟨d + 1, hd1⟩ ⟨2 * i + 1, by dsimp only; rw [hlt]; omega⟩)
      else
        have hpow : 2 ^ r = 2 * 2 ^ d := by
          rw [show r = d + 1 by omega, pow_succ, mul_comm]
        some (.grid ⟨2 ^ (r - 2) * r, Nat.lt_succ_self _⟩ ⟨2 * i, by rw [hpow]; omega⟩,
              .grid ⟨2 ^ (r - 2) * r, Nat.lt_succ_self _⟩ ⟨2 * i + 1, by rw [hpow]; omega⟩)

private def xorHeight {r : ℕ} : XorDagVertex r → ℕ
  | .grid l _ => l.val
  | .tree d _ => 2 ^ (r - 2) * r + (r - d.val)

private theorem xorPreds_height {r : ℕ} {v u₁ u₂ : XorDagVertex r}
    (h : xorPreds r v = some (u₁, u₂)) :
    xorHeight u₁ < xorHeight v ∧ xorHeight u₂ < xorHeight v := by
  rcases v with ⟨⟨_ | k, hk⟩, x⟩ | ⟨⟨d, hd⟩, ⟨i, hi⟩⟩
  · simp only [xorPreds, reduceCtorEq] at h
  · simp only [xorPreds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [xorHeight]
    omega
  · rw [xorPreds] at h
    split_ifs at h <;>
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [xorHeight]
      omega

/-- Stone-bit width `q = 4 * ⌈log₂ (N + 2)⌉ + 8`, ensuring `2 ^ q ≥ 256 * (N + 2) ^ 4`. -/
@[expose] def stoneBits (r : ℕ) : ℕ :=
  4 * Nat.clog 2 (Fintype.card (XorDagVertex r) + 2) + 8

/-- `stoneBits r` is always at least `8` (hence positive). -/
theorem eight_le_stoneBits (r : ℕ) : 8 ≤ stoneBits r := by
  simp only [stoneBits]
  omega

scoped grind_pattern eight_le_stoneBits => stoneBits r

/-- Variables of the binary Stone principle over vertex type `V` with `2 ^ q` stones:
`.inl (v, j)` encodes bit `j` of the stone on vertex `v`; `.inr s` says stone `s` is red. -/
abbrev StoneVar (V : Type*) (q : ℕ) : Type _ := (V × Fin q) ⊕ Fin (2 ^ q)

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

/-- Length of a `stoneNeq` disjunction equals `q`. -/
@[simp]
theorem stoneNeq_length {V : Type*} (q : ℕ) (v : V) (s : Fin (2 ^ q)) :
    (stoneNeq q v s).length = q := by
  simp only [stoneNeq, List.length_ofFn]

/-- Length of a source clause equals `q + 1`. -/
@[simp, scoped grind =]
theorem stoneSourceClause_length {V : Type*} (q : ℕ) (v : V) (s : Fin (2 ^ q)) :
    (stoneSourceClause q v s).length = q + 1 := by
  simp only [stoneSourceClause, List.length_append, stoneNeq_length, List.length_singleton]

/-- Length of an internal propagation clause equals `3 * q + 3`. -/
@[simp, scoped grind =]
theorem stoneInternalClause_length {V : Type*} (q : ℕ) (v u₁ u₂ : V) (s₃ s₁ s₂ : Fin (2 ^ q)) :
    (stoneInternalClause q v u₁ u₂ s₃ s₁ s₂).length = 3 * q + 3 := by
  simp only [stoneInternalClause, List.length_append, stoneNeq_length, List.length_cons,
    List.length_nil]
  omega

/-- Length of a sink clause equals `q + 1`. -/
@[simp, scoped grind =]
theorem stoneSinkClause_length {V : Type*} (q : ℕ) (t : V) (s : Fin (2 ^ q)) :
    (stoneSinkClause q t s).length = q + 1 := by
  simp only [stoneSinkClause, List.length_append, stoneNeq_length, List.length_singleton]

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

/-- Every source vertex yields `stoneSourceClause q v s` in `binaryStoneCNF`. -/
theorem stoneSourceClause_mem_binaryStoneCNF {V : Type*} [Fintype V]
    {preds : V → Option (V × V)} {sink : V} {q : ℕ} {v : V} (hv : preds v = none)
    (s : Fin (2 ^ q)) : stoneSourceClause q v s ∈ binaryStoneCNF preds sink q :=
  mem_binaryStoneCNF_iff.2 (Or.inl ⟨v, hv, s, rfl⟩)

/-- Every internal vertex yields `stoneInternalClause q v u₁ u₂ s₃ s₁ s₂` in `binaryStoneCNF`. -/
theorem stoneInternalClause_mem_binaryStoneCNF {V : Type*} [Fintype V]
    {preds : V → Option (V × V)} {sink : V} {q : ℕ} {v u₁ u₂ : V}
    (hv : preds v = some (u₁, u₂)) (s₃ s₁ s₂ : Fin (2 ^ q)) :
    stoneInternalClause q v u₁ u₂ s₃ s₁ s₂ ∈ binaryStoneCNF preds sink q :=
  mem_binaryStoneCNF_iff.2 (Or.inr (Or.inl ⟨v, u₁, u₂, hv, s₃, s₁, s₂, rfl⟩))

/-- Every stone yields `stoneSinkClause q sink s` in `binaryStoneCNF`. -/
theorem stoneSinkClause_mem_binaryStoneCNF {V : Type*} [Fintype V]
    (preds : V → Option (V × V)) (sink : V) (q : ℕ) (s : Fin (2 ^ q)) :
    stoneSinkClause q sink s ∈ binaryStoneCNF preds sink q :=
  mem_binaryStoneCNF_iff.2 (Or.inr (Or.inr ⟨s, rfl⟩))

/-- Every clause of `binaryStoneCNF preds sink q` has length (and hence width) at most
`3 * q + 3`. -/
theorem length_le_of_mem_binaryStoneCNF {V : Type*} [Fintype V]
    {preds : V → Option (V × V)} {sink : V} {q : ℕ} {c : Clause (StoneVar V q)}
    (hc : c ∈ binaryStoneCNF preds sink q) : c.length ≤ 3 * q + 3 := by
  rcases mem_binaryStoneCNF_iff.1 hc with
    ⟨v, _, s, rfl⟩ | ⟨v, u₁, u₂, _, s₃, s₁, s₂, rfl⟩ | ⟨s, rfl⟩ <;> grind

/-- Polynomial clause-count upper bound on `binaryStoneCNF`: at most
`#V * 2 ^ q + #V * (2 ^ q) ^ 3 + 2 ^ q` clauses. -/
theorem binaryStoneCNF_length_le {V : Type*} [Fintype V]
    (preds : V → Option (V × V)) (sink : V) (q : ℕ) :
    (binaryStoneCNF preds sink q).length ≤
      Fintype.card V * 2 ^ q + Fintype.card V * (2 ^ q) ^ 3 + 2 ^ q := by
  unfold binaryStoneCNF
  simp only [List.length_append]
  have hverts : ((Finset.univ : Finset V).toList).length = Fintype.card V := Finset.length_toList _
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) (by simp)
  · exact (List.length_flatMap_le (k := 2 ^ q) fun _ _ => by simp).trans
      ((Nat.mul_le_mul_right _ (List.length_filter_le _ _)).trans_eq (by rw [hverts]))
  · refine (List.length_flatMap_le (k := (2 ^ q) ^ 3) fun v _ => ?_).trans (by rw [hverts])
    cases preds v with
    | none => simp
    | some p =>
      refine (List.length_flatMap_le (k := (2 ^ q) ^ 2) fun _ _ =>
        (List.length_flatMap_le (k := 2 ^ q) fun _ _ => by simp).trans (by simp [sq])).trans ?_
      simp only [List.length_finRange]
      ring_nf
      exact le_rfl

/-- The stone-assignment negation clause `stoneNeq q v s` is falsified iff `v` carries stone `s`
in binary. -/
theorem stoneNeq_eval_false_iff {V : Type*} {q : ℕ} {v : V} {s : Fin (2 ^ q)}
    {σ : StoneVar V q → Bool} :
    (stoneNeq q v s).eval σ = false ↔ ∀ j : Fin q, σ (.inl (v, j)) = s.val.testBit j.val := by
  rw [Clause.eval_eq_false_iff]
  simp only [stoneNeq, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, Bool.not_not]

/-- Falsification characterization for `stoneSourceClause`. -/
theorem stoneSourceClause_eval_false_iff {V : Type*} {q : ℕ} {v : V} {s : Fin (2 ^ q)}
    {σ : StoneVar V q → Bool} :
    (stoneSourceClause q v s).eval σ = false ↔
      (stoneNeq q v s).eval σ = false ∧ σ (.inr s) = false := by
  simp only [stoneSourceClause, Clause.eval_append, Clause.eval_cons, Clause.eval_nil,
    Bool.or_false, Bool.or_eq_false_iff, Literal.eval_mk, beq_eq_false_iff_ne, ne_eq,
    Bool.not_eq_true]

/-- Falsification characterization for `stoneInternalClause`. -/
theorem stoneInternalClause_eval_false_iff {V : Type*} {q : ℕ} {v u₁ u₂ : V}
    {s₃ s₁ s₂ : Fin (2 ^ q)} {σ : StoneVar V q → Bool} :
    (stoneInternalClause q v u₁ u₂ s₃ s₁ s₂).eval σ = false ↔
      (stoneNeq q v s₃).eval σ = false ∧ (stoneNeq q u₁ s₁).eval σ = false ∧
      (stoneNeq q u₂ s₂).eval σ = false ∧ σ (.inr s₁) = true ∧ σ (.inr s₂) = true ∧
      σ (.inr s₃) = false := by
  simp only [stoneInternalClause, Clause.eval_append, Clause.eval_cons, Clause.eval_nil,
    Bool.or_false, Bool.or_eq_false_iff, Literal.eval_mk, beq_eq_false_iff_ne, ne_eq,
    Bool.not_eq_true, Bool.not_eq_false, and_assoc]

/-- Falsification characterization for `stoneSinkClause`. -/
theorem stoneSinkClause_eval_false_iff {V : Type*} {q : ℕ} {t : V} {s : Fin (2 ^ q)}
    {σ : StoneVar V q → Bool} :
    (stoneSinkClause q t s).eval σ = false ↔
      (stoneNeq q t s).eval σ = false ∧ σ (.inr s) = true := by
  simp only [stoneSinkClause, Clause.eval_append, Clause.eval_cons, Clause.eval_nil,
    Bool.or_false, Bool.or_eq_false_iff, Literal.eval_mk, beq_eq_false_iff_ne, ne_eq,
    Bool.not_eq_false]

/-! ### 2. Polynomial-size General Resolution refutations of `binaryStoneCNF` -/

section GeneralUB

private theorem isProof_resolve_both {W : Type*} [DecidableEq W] {φ : CNF W}
    {ls : List (Clause W)} (hls : φ.IsProof ls) {c₁ c₂ : Clause W} {v : W}
    (hc₁ : c₁ ∈ ls) (hc₂ : c₂ ∈ ls) {P : Literal W → Prop}
    (hp₁ : ∀ l ∈ c₁, P l ∨ l = (v, true)) (hp₂ : ∀ l ∈ c₂, P l ∨ l = (v, false)) :
    ∃ ls', φ.IsProof (ls' ++ ls) ∧ ls'.length ≤ 1 ∧ ∃ c ∈ ls' ++ ls, ∀ l ∈ c, P l := by
  by_cases h1 : (v, true) ∈ c₁
  · by_cases h2 : (v, false) ∈ c₂
    · refine ⟨[c₁.resolvent c₂ v], hls.resolvent v hc₁ hc₂ h1 h2, le_rfl,
        c₁.resolvent c₂ v, List.mem_cons_self, fun l hl => ?_⟩
      rcases Clause.mem_resolvent.1 hl with ⟨hl₁, hne⟩ | ⟨hl₂, hne⟩
      · exact (hp₁ l hl₁).elim id (absurd · hne)
      · exact (hp₂ l hl₂).elim id (absurd · hne)
    · exact ⟨[], hls, Nat.zero_le 1, c₂, hc₂,
        fun l hl => (hp₂ l hl).elim id fun h => absurd (h ▸ hl) h2⟩
  · exact ⟨[], hls, Nat.zero_le 1, c₁, hc₁,
      fun l hl => (hp₁ l hl).elim id fun h => absurd (h ▸ hl) h1⟩

private theorem hypercube_collapse_step {W : Type*} {k : ℕ} {base : Clause W} {var : ℕ → W}
    {ls : List (Clause W)}
    (hcov : ∀ s : Fin (2 ^ (k + 1)), ∃ c ∈ ls, ∀ l ∈ c,
      l ∈ base ∨ ∃ j : Fin (k + 1), l = (var j.val, !(s.val.testBit j.val))) (b : Bool)
    (s : Fin (2 ^ k)) :
    ∃ c ∈ ls, ∀ l ∈ c,
      l ∈ (var k, !b) :: base ∨ ∃ j : Fin k, l = (var j.val, !(s.val.testBit j.val)) := by
  have hkpow : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k)
  let s' : Fin (2 ^ (k + 1)) :=
    if b then ⟨s.val ^^^ 2 ^ k, Nat.xor_lt_two_pow (s.isLt.trans hkpow) hkpow⟩
    else ⟨s.val, s.isLt.trans hkpow⟩
  obtain ⟨c, hc, hcb⟩ := hcov s'
  refine ⟨c, hc, fun l hl => (hcb l hl).elim (fun hb => Or.inl (List.mem_cons_of_mem _ hb)) ?_⟩
  rintro ⟨⟨j, hj⟩, rfl⟩
  by_cases hjk : j = k
  · subst hjk
    refine Or.inl (List.mem_cons.2 (Or.inl ?_))
    cases b <;> simp [s', Nat.testBit_eq_false_of_lt s.isLt]
  · exact Or.inr ⟨⟨j, by omega⟩, by cases b <;> simp [s', Ne.symm hjk]⟩

private theorem hypercube_collapse_isProof {W : Type*} [DecidableEq W] {φ : CNF W}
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
    exact ⟨[], hls, by simp, c, hc, fun l hl => (hcb l hl).elim id fun ⟨j, _⟩ => Fin.elim0 j⟩
  | succ k ih =>
    intro ls hls hcov
    obtain ⟨ls₀, hls₀, hlen₀, c₀, hc₀, hc₀b⟩ :=
      ih ((var k, true) :: base) ls hls (hypercube_collapse_step hcov false)
    obtain ⟨ls₁, hls₁, hlen₁, c₁, hc₁, hc₁b⟩ :=
      ih ((var k, false) :: base) (ls₀ ++ ls) hls₀ fun s =>
        let ⟨c, hc, hb⟩ := hypercube_collapse_step hcov true s
        ⟨c, List.mem_append_right _ hc, hb⟩
    obtain ⟨ls₂, hls₂, hlen₂, c, hc, hcb⟩ := isProof_resolve_both hls₁
      (List.mem_append_right _ hc₀) hc₁
      (fun l hl => (List.mem_cons.1 (hc₀b l hl)).elim Or.inr Or.inl)
      (fun l hl => (List.mem_cons.1 (hc₁b l hl)).elim Or.inr Or.inl)
    refine ⟨ls₂ ++ ls₁ ++ ls₀, by simpa only [List.append_assoc] using hls₂, ?_,
      c, by simpa only [List.append_assoc] using hc, hcb⟩
    simp only [List.length_append, pow_succ, mul_two]
    omega

private theorem collapse_stoneNeq {V : Type*} [DecidableEq V] {q : ℕ} {φ : CNF (StoneVar V q)}
    {ls : List (Clause (StoneVar V q))} (hls : φ.IsProof ls) (base : Clause (StoneVar V q)) (u : V)
    (hcov : ∀ s : Fin (2 ^ q), ∃ c ∈ ls, ∀ l ∈ c, l ∈ base ++ stoneNeq q u s) :
    ∃ ls', φ.IsProof (ls' ++ ls) ∧ ls'.length ≤ 2 ^ q ∧ ∃ c ∈ ls' ++ ls, ∀ l ∈ c, l ∈ base := by
  let varU : ℕ → StoneVar V q := fun j =>
    if hj : j < q then .inl (u, ⟨j, hj⟩) else .inr ⟨0, Nat.one_le_two_pow⟩
  obtain ⟨ls', hls', hlen', c, hc, hcb⟩ := hypercube_collapse_isProof base varU q ls hls fun s => by
    obtain ⟨c, hc, hcb⟩ := hcov s
    refine ⟨c, hc, fun l hl => (List.mem_append.1 (hcb l hl)).elim Or.inl fun h => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 h
    exact Or.inr ⟨j, by simp [varU, j.isLt]⟩
  exact ⟨ls', hls', by omega, c, hc, hcb⟩

private theorem isProof_extend_forall {W α : Type*} [DecidableEq W] {φ : CNF W}
    (P : α → Clause W → Prop) (k : ℕ) {ls₀ : List (Clause W)} (hls₀ : φ.IsProof ls₀)
    (hstep : ∀ (a : α) (ls' : List (Clause W)), φ.IsProof (ls' ++ ls₀) →
      ∃ ls'', φ.IsProof (ls'' ++ (ls' ++ ls₀)) ∧ ls''.length ≤ k ∧
        ∃ c ∈ ls'' ++ (ls' ++ ls₀), P a c)
    (xs : List α) :
    ∃ ls', φ.IsProof (ls' ++ ls₀) ∧ ls'.length ≤ xs.length * k ∧
      ∀ a ∈ xs, ∃ c ∈ ls' ++ ls₀, P a c := by
  induction xs with
  | nil => exact ⟨[], hls₀, by simp, fun _ h => absurd h List.not_mem_nil⟩
  | cons a rest ih =>
    obtain ⟨ls_r, hls_r, hlen_r, hcov_r⟩ := ih
    obtain ⟨ls_s, hls_s, hlen_s, c, hc, hcb⟩ := hstep a ls_r hls_r
    refine ⟨ls_s ++ ls_r, by simpa only [List.append_assoc] using hls_s, ?_, fun a' ha' => ?_⟩
    · simp only [List.length_append, List.length_cons]
      nlinarith
    · rcases List.mem_cons.1 ha' with rfl | ha'
      · exact ⟨c, by simpa only [List.append_assoc] using hc, hcb⟩
      · obtain ⟨c', hc', hcb'⟩ := hcov_r a' ha'
        exact ⟨c', by simpa only [List.append_assoc] using List.mem_append_right _ hc', hcb'⟩

private def CoversVertex {V : Type*} (q : ℕ) (ls : List (Clause (StoneVar V q))) (v : V) : Prop :=
  ∀ s : Fin (2 ^ q), ∃ c ∈ ls, ∀ l ∈ c, l ∈ stoneNeq q v s ∨ l = (.inr s, true)

private theorem CoversVertex.append_left {V : Type*} {q : ℕ}
    {ls₁ ls₂ : List (Clause (StoneVar V q))} {v : V}
    (h : CoversVertex q ls₂ v) : CoversVertex q (ls₁ ++ ls₂) v := fun s =>
  let ⟨c, hc, hb⟩ := h s
  ⟨c, List.mem_append_right _ hc, hb⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem derive_internal_one_stone (preds : V → Option (V × V)) (sink : V) (q : ℕ)
    {v u₁ u₂ : V} (hv : preds v = some (u₁, u₂)) (s₃ : Fin (2 ^ q))
    {ls : List (Clause (StoneVar V q))} (hls : (binaryStoneCNF preds sink q).IsProof ls)
    (hu₁ : CoversVertex q ls u₁) (hu₂ : CoversVertex q ls u₂) :
    ∃ ls', (binaryStoneCNF preds sink q).IsProof (ls' ++ ls) ∧
      ls'.length ≤ 5 * (2 ^ q) ^ 2 ∧
      ∃ c ∈ ls' ++ ls, ∀ l ∈ c, l ∈ stoneNeq q v s₃ ∨ l = (.inr s₃, true) := by
  let allS := List.finRange (2 ^ q)
  let pairs := allS.flatMap fun s₁ => allS.map fun s₂ => (s₁, s₂)
  let baseOf : Fin (2 ^ q) → Fin (2 ^ q) → Clause (StoneVar V q) := fun s₁ s₂ =>
    stoneNeq q v s₃ ++ [(.inr s₃, true)] ++ stoneNeq q u₁ s₁ ++ stoneNeq q u₂ s₂
  obtain ⟨ls₀, hls₀, hlen₀, hcov₀⟩ := isProof_extend_forall
    (fun (p : Fin (2 ^ q) × Fin (2 ^ q)) c => ∀ l ∈ c, l ∈ baseOf p.1 p.2) 3 hls
    (fun ⟨s₁, s₂⟩ ls_r hls_r => by
      obtain ⟨c₁, hc₁, hc₁b⟩ := hu₁ s₁
      obtain ⟨c₂, hc₂, hc₂b⟩ := hu₂ s₂
      let ax := stoneInternalClause q v u₁ u₂ s₃ s₁ s₂
      have hax := hls_r.mem (stoneInternalClause_mem_binaryStoneCNF hv s₃ s₁ s₂)
      obtain ⟨r₁, hr₁, hl₁, d₁, hd₁, hd₁b⟩ := isProof_resolve_both hax
        (List.mem_cons_of_mem _ (List.mem_append_right _ hc₂)) List.mem_cons_self
        (P := fun l => l ∈ baseOf s₁ s₂ ∨ l = (.inr s₁, false))
        (fun l hl => (hc₂b l hl).elim (fun h => Or.inl (Or.inl (by simp [baseOf, h]))) Or.inr)
        (fun l hl => by
          simp only [stoneInternalClause, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hl
          rcases hl with ((h | h) | h) | (h | h | h) <;> simp [baseOf, h])
      obtain ⟨r₂, hr₂, hl₂, d₂, hd₂, hd₂b⟩ := isProof_resolve_both hr₁
        (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _ hc₁))) hd₁
        (fun l hl => (hc₁b l hl).elim (fun h => Or.inl (by simp [baseOf, h])) Or.inr) hd₁b
      refine ⟨r₂ ++ r₁ ++ [ax], by simpa only [List.append_assoc, List.singleton_append] using hr₂,
        ?_, d₂, by simpa only [List.append_assoc, List.singleton_append] using hd₂, hd₂b⟩
      simp only [List.length_append, List.length_singleton]
      omega) pairs
  rw [show pairs.length = (2 ^ q) ^ 2 by simp [pairs, List.length_flatMap, allS, sq]] at hlen₀
  obtain ⟨ls₁, hls₁, hlen₁, hcov₁⟩ := isProof_extend_forall
    (fun s₁ c => ∀ l ∈ c, l ∈ stoneNeq q v s₃ ++ [(.inr s₃, true)] ++ stoneNeq q u₁ s₁)
    (2 ^ q) hls₀ (fun s₁ ls_r hls_r =>
      collapse_stoneNeq hls_r _ u₂ fun s₂ =>
        let ⟨c, hc, hcb⟩ := hcov₀ (s₁, s₂) (List.mem_flatMap.2
          ⟨s₁, List.mem_finRange _, List.mem_map.2 ⟨s₂, List.mem_finRange _, rfl⟩⟩)
        ⟨c, List.mem_append_right _ hc, hcb⟩) allS
  rw [List.length_finRange, ← sq] at hlen₁
  obtain ⟨ls₂, hls₂, hlen₂, c, hc, hcb⟩ :=
    collapse_stoneNeq hls₁ (stoneNeq q v s₃ ++ [(.inr s₃, true)]) u₁ fun s₁ =>
      hcov₁ s₁ (List.mem_finRange s₁)
  have hm1 : 2 ^ q ≤ (2 ^ q) ^ 2 := Nat.le_self_pow (by decide) _
  refine ⟨ls₂ ++ ls₁ ++ ls₀, by simpa only [List.append_assoc] using hls₂, ?_,
    c, by simpa only [List.append_assoc] using hc,
    fun l hl => by simpa only [List.mem_append, List.mem_singleton] using hcb l hl⟩
  simp only [List.length_append]
  omega

private theorem derive_vertex_all_stones (preds : V → Option (V × V)) (sink : V) (q : ℕ) (v : V)
    {ls : List (Clause (StoneVar V q))} (hls : (binaryStoneCNF preds sink q).IsProof ls)
    (hpred : ∀ u₁ u₂, preds v = some (u₁, u₂) → CoversVertex q ls u₁ ∧ CoversVertex q ls u₂) :
    ∃ ls', (binaryStoneCNF preds sink q).IsProof (ls' ++ ls) ∧ ls'.length ≤ 5 * (2 ^ q) ^ 3 ∧
      CoversVertex q (ls' ++ ls) v := by
  cases hv : preds v with
  | none =>
    obtain ⟨ls', hls', hlen', hcov'⟩ := isProof_extend_forall
      (fun s c => ∀ l ∈ c, l ∈ stoneNeq q v s ∨ l = (.inr s, true)) 1 hls
      (fun s _ hls_r => ⟨[stoneSourceClause q v s],
        hls_r.mem (stoneSourceClause_mem_binaryStoneCNF hv s), le_rfl,
        stoneSourceClause q v s, List.mem_cons_self, fun l hl => by
          simpa only [stoneSourceClause, List.mem_append, List.mem_singleton] using hl⟩)
      (List.finRange (2 ^ q))
    have hpow1 : 2 ^ q ≤ 5 * (2 ^ q) ^ 3 :=
      (Nat.le_self_pow (by decide : 3 ≠ 0) (2 ^ q)).trans (by omega)
    exact ⟨ls', hls', (hlen'.trans (by simp)).trans hpow1, fun s => hcov' s (List.mem_finRange s)⟩
  | some p =>
    rcases p with ⟨u₁, u₂⟩
    obtain ⟨hu₁, hu₂⟩ := hpred u₁ u₂ hv
    obtain ⟨ls', hls', hlen', hcov'⟩ := isProof_extend_forall
      (fun s c => ∀ l ∈ c, l ∈ stoneNeq q v s ∨ l = (.inr s, true)) (5 * (2 ^ q) ^ 2) hls
      (fun s₃ _ hls_r =>
        derive_internal_one_stone preds sink q hv s₃ hls_r hu₁.append_left hu₂.append_left)
      (List.finRange (2 ^ q))
    rw [List.length_finRange] at hlen'
    exact ⟨ls', hls', hlen'.trans (by nlinarith), fun s => hcov' s (List.mem_finRange s)⟩

private theorem derive_all_vertices_stone (preds : V → Option (V × V)) (height : V → ℕ)
    (sink : V) (q : ℕ)
    (hheight : ∀ {v u₁ u₂}, preds v = some (u₁, u₂) →
      height u₁ < height v ∧ height u₂ < height v) :
    ∀ k : ℕ, k ≤ Fintype.card V →
      ∃ (S : Finset V) (ls : List (Clause (StoneVar V q))),
        S.card = k ∧ (binaryStoneCNF preds sink q).IsProof ls ∧
        ls.length ≤ k * (5 * (2 ^ q) ^ 3) ∧ ∀ v ∈ S, CoversVertex q ls v := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨∅, [], rfl, .nil, by simp, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, ls, hcard, hls, hlen, hcov⟩ := ih (Nat.le_of_succ_le hk)
    have hne : (Finset.univ \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega
    obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image (Finset.univ \ S) height hne
    have hmemS : ∀ u, height u < height v → u ∈ S := fun u hu => by_contra fun hun =>
      absurd (hv_min u (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hun⟩)) (by omega)
    obtain ⟨ls_v, hls_v, hlen_v, hcov_v⟩ := derive_vertex_all_stones preds sink q v hls
      fun u₁ u₂ hv =>
        let ⟨h1, h2⟩ := hheight hv
        ⟨hcov u₁ (hmemS u₁ h1), hcov u₂ (hmemS u₂ h2)⟩
    refine ⟨insert v S, ls_v ++ ls,
      by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hv_mem).2, hcard], hls_v,
      ?_, fun w hw => (Finset.mem_insert.1 hw).elim (· ▸ hcov_v) fun h => (hcov w h).append_left⟩
    simp only [List.length_append]
    nlinarith

private theorem strip_sink_stones (preds : V → Option (V × V)) (sink : V) (q : ℕ)
    {ls : List (Clause (StoneVar V q))} (hls : (binaryStoneCNF preds sink q).IsProof ls)
    (hcov_sink : CoversVertex q ls sink) :
    ∃ ls₁, (binaryStoneCNF preds sink q).IsProof (ls₁ ++ ls) ∧ ls₁.length ≤ 2 * 2 ^ q ∧
      ∀ s : Fin (2 ^ q), ∃ c ∈ ls₁ ++ ls, ∀ l ∈ c, l ∈ stoneNeq q sink s := by
  obtain ⟨ls₁, hls₁, hlen₁, hcov₁⟩ := isProof_extend_forall
    (fun s c => ∀ l ∈ c, l ∈ stoneNeq q sink s) 2 hls
    (fun s ls_r hls_r => by
      obtain ⟨c, hc, hcb⟩ := hcov_sink s
      let ax := stoneSinkClause q sink s
      obtain ⟨r₁, hr₁, hl₁, d, hd, hdb⟩ := isProof_resolve_both
        (hls_r.mem (stoneSinkClause_mem_binaryStoneCNF preds sink q s))
        (List.mem_cons_of_mem _ (List.mem_append_right _ hc)) List.mem_cons_self hcb
        (fun l hl => by
          simpa only [ax, stoneSinkClause, List.mem_append, List.mem_singleton] using hl)
      refine ⟨r₁ ++ [ax], by simpa only [List.append_assoc, List.singleton_append] using hr₁,
        ?_, d, by simpa only [List.append_assoc, List.singleton_append] using hd, hdb⟩
      simp only [List.length_append, List.length_singleton]
      omega) (List.finRange (2 ^ q))
  rw [List.length_finRange, Nat.mul_comm] at hlen₁
  exact ⟨ls₁, hls₁, hlen₁, fun s => hcov₁ s (List.mem_finRange s)⟩

end GeneralUB

/-- A DAG of height-bounded predecessors has a polynomial-size General Resolution refutation
of `binaryStoneCNF preds sink q` of size at most `8 * #V * (2 ^ q) ^ 3`. -/
theorem refutableInSize_binaryStoneCNF_of_height {V : Type*} [Fintype V] [DecidableEq V]
    (preds : V → Option (V × V)) (height : V → ℕ) (sink : V) (q : ℕ)
    (hheight : ∀ {v u₁ u₂}, preds v = some (u₁, u₂) →
      height u₁ < height v ∧ height u₂ < height v) :
    (binaryStoneCNF preds sink q).RefutableInSize
      (8 * Fintype.card V * (2 ^ q) ^ 3) := by
  obtain ⟨S, ls, hcard, hls, hlen, hcov⟩ :=
    derive_all_vertices_stone preds height sink q hheight (Fintype.card V) le_rfl
  obtain ⟨ls₁, hls₁, hlen₁, hcov₁⟩ := strip_sink_stones preds sink q hls fun s =>
    hcov sink (Finset.eq_univ_of_card S hcard ▸ Finset.mem_univ sink) s
  obtain ⟨ls₂, hls₂, hlen₂, c, hc, hcb⟩ := collapse_stoneNeq hls₁ [] sink fun s => by
    simpa only [List.nil_append] using hcov₁ s
  have hnil : c = [] := List.eq_nil_iff_forall_not_mem.2 fun l hl => by simpa using hcb l hl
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
  refine (refutableInSize_binaryStoneCNF_of_height
    (xorPreds r) xorHeight (xorSink r hr) (stoneBits r) xorPreds_height).mono ?_
  have hV : Fintype.card (XorDagVertex r) ≤
      Fintype.card (StoneVar (XorDagVertex r) (stoneBits r)) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hq : 1 ≤ stoneBits r := by grind
    nlinarith
  have hm : 2 ^ stoneBits r ≤ Fintype.card (StoneVar (XorDagVertex r) (stoneBits r)) := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact Nat.le_add_left _ _
  calc 8 * Fintype.card (XorDagVertex r) * (2 ^ stoneBits r) ^ 3
      ≤ 8 * Fintype.card (StoneVar (XorDagVertex r) (stoneBits r)) *
          Fintype.card (StoneVar (XorDagVertex r) (stoneBits r)) ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 hV) (Nat.pow_le_pow_left hm 3)
    _ = 8 * Fintype.card (StoneVar (XorDagVertex r) (stoneBits r)) ^ 4 := by ring

end Cslib.Logic.PL
