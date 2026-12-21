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
  simp [Nat.sum_fin_two_pow]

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
  · cases h
  · cases h
    exact ⟨Nat.lt_succ_self _, Nat.lt_succ_self _⟩
  · rw [xorPreds] at h
    split_ifs at h <;> cases h <;> grind [xorHeight]

/-- Stone-bit width `q = 4 * ⌈log₂ (N + 2)⌉ + 8`, ensuring `2 ^ q ≥ 256 * (N + 2) ^ 4`. -/
@[expose] def stoneBits (r : ℕ) : ℕ :=
  4 * Nat.clog 2 (Fintype.card (XorDagVertex r) + 2) + 8

/-- `stoneBits r` is always at least `8` (hence positive). -/
theorem eight_le_stoneBits (r : ℕ) : 8 ≤ stoneBits r :=
  Nat.le_add_left 8 _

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
  simp [stoneInternalClause]; omega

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
    Finset.mem_toList, Finset.mem_univ, List.mem_finRange, true_and, Option.isNone_iff_eq_none,
    or_assoc, eq_comm (a := c)]
  refine or_congr_right (or_congr_left
    ⟨fun ⟨v, hv⟩ => ?_, fun ⟨v, _, _, hp, h⟩ => ⟨v, by simpa [hp]⟩⟩)
  rcases hp : preds v with _ | ⟨u₁, u₂⟩
  · simp [hp] at hv
  · exact ⟨v, u₁, u₂, hp, by simpa [hp] using hv⟩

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
  simp only [List.length_append, List.length_map, List.length_finRange]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) le_rfl
  · exact (List.length_flatMap_le fun _ _ => by simp).trans
      (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans_eq (Finset.length_toList _)))
  · refine (List.length_flatMap_le (k := (2 ^ q) ^ 3) fun v _ => ?_).trans_eq
      (by rw [Finset.length_toList, Finset.card_univ])
    cases preds v <;> simp [List.length_flatMap, pow_succ, mul_assoc]

/-- The stone-assignment negation clause `stoneNeq q v s` is falsified iff `v` carries stone `s`
in binary. -/
theorem stoneNeq_eval_false_iff {V : Type*} {q : ℕ} {v : V} {s : Fin (2 ^ q)}
    {σ : StoneVar V q → Bool} :
    (stoneNeq q v s).eval σ = false ↔ ∀ j : Fin q, σ (.inl (v, j)) = s.val.testBit j.val := by
  simp [Clause.eval_eq_false_iff, stoneNeq]

/-- Falsification characterization for `stoneSourceClause`. -/
theorem stoneSourceClause_eval_false_iff {V : Type*} {q : ℕ} {v : V} {s : Fin (2 ^ q)}
    {σ : StoneVar V q → Bool} :
    (stoneSourceClause q v s).eval σ = false ↔
      (stoneNeq q v s).eval σ = false ∧ σ (.inr s) = false := by
  simp [stoneSourceClause, Clause.eval_append, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]

/-- Falsification characterization for `stoneInternalClause`. -/
theorem stoneInternalClause_eval_false_iff {V : Type*} {q : ℕ} {v u₁ u₂ : V}
    {s₃ s₁ s₂ : Fin (2 ^ q)} {σ : StoneVar V q → Bool} :
    (stoneInternalClause q v u₁ u₂ s₃ s₁ s₂).eval σ = false ↔
      (stoneNeq q v s₃).eval σ = false ∧ (stoneNeq q u₁ s₁).eval σ = false ∧
      (stoneNeq q u₂ s₂).eval σ = false ∧ σ (.inr s₁) = true ∧ σ (.inr s₂) = true ∧
      σ (.inr s₃) = false := by
  simp [stoneInternalClause, Clause.eval_append, Clause.eval_cons, Clause.eval_nil,
    Literal.eval_mk]

/-- Falsification characterization for `stoneSinkClause`. -/
theorem stoneSinkClause_eval_false_iff {V : Type*} {q : ℕ} {t : V} {s : Fin (2 ^ q)}
    {σ : StoneVar V q → Bool} :
    (stoneSinkClause q t s).eval σ = false ↔
      (stoneNeq q t s).eval σ = false ∧ σ (.inr s) = true := by
  simp [stoneSinkClause, Clause.eval_append, Clause.eval_cons, Clause.eval_nil, Literal.eval_mk]

/-! ### 2. Polynomial-size General Resolution refutations of `binaryStoneCNF` -/

section GeneralUB

private def HasClause {W : Type*} (ls : List (Clause W)) (P : Literal W → Prop) : Prop :=
  ∃ c ∈ ls, ∀ l ∈ c, P l

private theorem HasClause.mono {W : Type*} {ls₁ ls₂ : List (Clause W)} {P Q : Literal W → Prop}
    (h : HasClause ls₁ P) (hs : ls₁ ⊆ ls₂) (hp : ∀ l, P l → Q l) : HasClause ls₂ Q :=
  let ⟨c, hc, hcp⟩ := h
  ⟨c, hs hc, fun l hl => hp l (hcp l hl)⟩

private def Extends {W : Type*} [DecidableEq W] (φ : CNF W) (ls : List (Clause W)) (k : ℕ)
    (Q : List (Clause W) → Prop) : Prop :=
  ∃ ls', φ.IsProof (ls' ++ ls) ∧ ls'.length ≤ k ∧ Q (ls' ++ ls)

private theorem Extends.mono {W : Type*} [DecidableEq W] {φ : CNF W} {ls : List (Clause W)}
    {k₁ k₂ : ℕ} {Q₁ Q₂ : List (Clause W) → Prop} (h : Extends φ ls k₁ Q₁) (hk : k₁ ≤ k₂)
    (hq : ∀ ls', ls ⊆ ls' → Q₁ ls' → Q₂ ls') : Extends φ ls k₂ Q₂ :=
  let ⟨ls', hp, hl, h1⟩ := h
  ⟨ls', hp, hl.trans hk, hq _ (List.subset_append_right _ _) h1⟩

private theorem Extends.bind {W : Type*} [DecidableEq W] {φ : CNF W} {ls : List (Clause W)}
    {k₁ k₂ : ℕ} {Q₁ Q₂ : List (Clause W) → Prop} (h₁ : Extends φ ls k₁ Q₁)
    (h₂ : ∀ ls', φ.IsProof ls' → ls ⊆ ls' → Q₁ ls' → Extends φ ls' k₂ Q₂) :
    Extends φ ls (k₁ + k₂) Q₂ := by
  obtain ⟨a, ha, hla, hq₁⟩ := h₁
  obtain ⟨b, hb, hlb, hq₂⟩ := h₂ (a ++ ls) ha (List.subset_append_right _ _) hq₁
  exact ⟨b ++ a, by simpa only [List.append_assoc] using hb,
    (List.length_append ▸ Nat.add_le_add hlb hla).trans_eq (Nat.add_comm _ _),
    by simpa only [List.append_assoc] using hq₂⟩

private theorem Extends.ax {W : Type*} [DecidableEq W] {φ : CNF W} {ls : List (Clause W)}
    (hls : φ.IsProof ls) {c : Clause W} (hc : c ∈ φ) {P : Literal W → Prop}
    (hp : ∀ l ∈ c, P l) : Extends φ ls 1 (HasClause · P) :=
  ⟨[c], hls.mem hc, le_rfl, c, List.mem_cons_self, hp⟩

private theorem isProof_resolve_both {W : Type*} [DecidableEq W] {φ : CNF W}
    {ls : List (Clause W)} (hls : φ.IsProof ls) {v : W} {P : Literal W → Prop}
    (h₁ : HasClause ls fun l => P l ∨ l = (v, true))
    (h₂ : HasClause ls fun l => P l ∨ l = (v, false)) :
    Extends φ ls 1 (HasClause · P) := by
  obtain ⟨c₁, hc₁, hp₁⟩ := h₁
  obtain ⟨c₂, hc₂, hp₂⟩ := h₂
  by_cases h1 : (v, true) ∈ c₁
  · by_cases h2 : (v, false) ∈ c₂
    · exact ⟨[c₁.resolvent c₂ v], hls.resolvent v hc₁ hc₂ h1 h2, le_rfl, c₁.resolvent c₂ v,
        List.mem_cons_self, fun l hl => (Clause.mem_resolvent.1 hl).elim
          (fun ⟨h, hne⟩ => (hp₁ l h).resolve_right hne)
          (fun ⟨h, hne⟩ => (hp₂ l h).resolve_right hne)⟩
    · exact ⟨[], hls, Nat.zero_le 1, c₂, hc₂,
        fun l hl => (hp₂ l hl).resolve_right (fun h => h2 (h ▸ hl))⟩
  · exact ⟨[], hls, Nat.zero_le 1, c₁, hc₁,
      fun l hl => (hp₁ l hl).resolve_right (fun h => h1 (h ▸ hl))⟩

private theorem Extends.resolve {W : Type*} [DecidableEq W] {φ : CNF W} {ls : List (Clause W)}
    {k : ℕ} {v : W} {P : Literal W → Prop}
    (h₂ : Extends φ ls k (HasClause · fun l => P l ∨ l = (v, false)))
    (h₁ : HasClause ls fun l => P l ∨ l = (v, true)) :
    Extends φ ls (k + 1) (HasClause · P) :=
  h₂.bind fun _ hls hs hc₂ => isProof_resolve_both hls (h₁.mono hs fun _ => id) hc₂

private theorem hypercube_collapse_step {W : Type*} {k : ℕ} {base : Clause W} {var : ℕ → W}
    {ls : List (Clause W)}
    (hcov : ∀ s : Fin (2 ^ (k + 1)), HasClause ls fun l =>
      l ∈ base ∨ ∃ j : Fin (k + 1), l = (var j.val, !(s.val.testBit j.val))) (b : Bool)
    (s : Fin (2 ^ k)) :
    HasClause ls fun l =>
      l ∈ (var k, !b) :: base ∨ ∃ j : Fin k, l = (var j.val, !(s.val.testBit j.val)) := by
  have hkpow : 2 ^ k < 2 ^ (k + 1) := Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self k)
  let s' : Fin (2 ^ (k + 1)) :=
    if b then ⟨s.val ^^^ 2 ^ k, Nat.xor_lt_two_pow (s.isLt.trans hkpow) hkpow⟩
    else ⟨s.val, s.isLt.trans hkpow⟩
  refine (hcov s').mono (List.Subset.refl _) fun l hl =>
    hl.elim (Or.inl ∘ List.mem_cons_of_mem _) fun ⟨⟨j, hj⟩, h⟩ => ?_
  by_cases hjk : j = k
  · subst hjk
    exact Or.inl (List.mem_cons.2 (Or.inl
      (by cases b <;> simp [h, s', Nat.testBit_eq_false_of_lt s.isLt])))
  · exact Or.inr ⟨⟨j, by omega⟩, by cases b <;> simp [h, s', Ne.symm hjk]⟩

private theorem hypercube_collapse_isProof {W : Type*} [DecidableEq W] {φ : CNF W}
    (base : Clause W) (var : ℕ → W) (k : ℕ) :
    ∀ (ls : List (Clause W)), φ.IsProof ls →
      (∀ s : Fin (2 ^ k), HasClause ls fun l =>
        l ∈ base ∨ ∃ j : Fin k, l = (var j.val, !(s.val.testBit j.val))) →
      Extends φ ls (2 ^ k - 1) (HasClause · (· ∈ base)) := by
  induction k generalizing base with
  | zero => exact fun ls hls hcov =>
      ⟨[], hls, le_rfl, (hcov ⟨0, Nat.one_pos⟩).mono (List.Subset.refl _)
        fun _ h => h.elim id fun ⟨j, _⟩ => Fin.elim0 j⟩
  | succ k ih =>
    intro ls hls hcov
    refine ((ih _ ls hls (hypercube_collapse_step hcov false)).bind fun ls₁ hls₁ hs₁ hc₀ =>
      ((ih _ ls₁ hls₁ fun s => (hypercube_collapse_step hcov true s).mono hs₁ fun _ => id).mono
        le_rfl fun _ _ hc₁ => hc₁.mono (List.Subset.refl _)
          fun _ h => (List.mem_cons.1 h).elim Or.inr Or.inl).resolve
        (hc₀.mono (List.Subset.refl _) fun _ h => (List.mem_cons.1 h).elim Or.inr Or.inl)).mono ?_
      fun _ _ => id
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ, mul_two]
    omega

private theorem collapse_stoneNeq {V : Type*} [DecidableEq V] {q : ℕ} {φ : CNF (StoneVar V q)}
    {ls : List (Clause (StoneVar V q))} (hls : φ.IsProof ls) (base : Clause (StoneVar V q)) (u : V)
    (hcov : ∀ s : Fin (2 ^ q), HasClause ls (· ∈ base ++ stoneNeq q u s)) :
    Extends φ ls (2 ^ q) (HasClause · (· ∈ base)) :=
  (hypercube_collapse_isProof base
    (fun j => if hj : j < q then .inl (u, ⟨j, hj⟩) else .inr ⟨0, Nat.one_le_two_pow⟩) q ls hls
    fun s => (hcov s).mono (List.Subset.refl _) fun _ hl => (List.mem_append.1 hl).elim Or.inl
      fun h => (List.mem_ofFn.1 h).elim fun j hj => Or.inr ⟨j, by simp [j.isLt, hj]⟩).mono
    (Nat.sub_le _ 1) fun _ _ => id

private theorem extend_fin {W : Type*} [DecidableEq W] {φ : CNF W} {n k : ℕ}
    (Q : Fin n → Literal W → Prop) {ls₀ : List (Clause W)} (hls₀ : φ.IsProof ls₀)
    (hstep : ∀ (a : Fin n) (ls' : List (Clause W)), φ.IsProof ls' → ls₀ ⊆ ls' →
      Extends φ ls' k (HasClause · (Q a))) :
    Extends φ ls₀ (n * k) (fun ls' => ∀ a, HasClause ls' (Q a)) := by
  suffices ∀ xs : List (Fin n),
      Extends φ ls₀ (xs.length * k) (fun ls' => ∀ a ∈ xs, HasClause ls' (Q a)) from
    (this (List.finRange n)).mono (by simp) fun _ _ h a => h a (List.mem_finRange a)
  intro xs
  induction xs with
  | nil => exact ⟨[], hls₀, by simp, fun _ h => absurd h List.not_mem_nil⟩
  | cons a rest ih =>
    exact (ih.bind fun ls₁ hls₁ hs₁ hr => (hstep a ls₁ hls₁ hs₁).mono le_rfl
      fun _ hs₂ hp a' ha' => (List.mem_cons.1 ha').elim (· ▸ hp) fun h =>
        (hr a' h).mono hs₂ fun _ => id).mono (by simp [Nat.succ_mul, Nat.add_comm]) fun _ _ => id

private theorem collapse_fin {V : Type*} [DecidableEq V] {q k : ℕ} {φ : CNF (StoneVar V q)}
    {ls : List (Clause (StoneVar V q))} (hls : φ.IsProof ls) (base : Clause (StoneVar V q)) (u : V)
    (hstep : ∀ (s : Fin (2 ^ q)) (ls' : List (Clause (StoneVar V q))),
      φ.IsProof ls' → ls ⊆ ls' → Extends φ ls' k (HasClause · (· ∈ base ++ stoneNeq q u s))) :
    Extends φ ls (2 ^ q * k + 2 ^ q) (HasClause · (· ∈ base)) :=
  (extend_fin (fun s => (· ∈ base ++ stoneNeq q u s)) hls hstep).bind fun _ hls₁ _ =>
    collapse_stoneNeq hls₁ base u

private def CoversVertex {V : Type*} (q : ℕ) (ls : List (Clause (StoneVar V q))) (v : V) : Prop :=
  ∀ s : Fin (2 ^ q), HasClause ls fun l => l ∈ stoneNeq q v s ∨ l = (.inr s, true)

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem derive_internal_one_stone (preds : V → Option (V × V)) (sink : V) (q : ℕ)
    {v u₁ u₂ : V} (hv : preds v = some (u₁, u₂)) (s₃ : Fin (2 ^ q))
    {ls : List (Clause (StoneVar V q))} (hls : (binaryStoneCNF preds sink q).IsProof ls)
    (hu₁ : CoversVertex q ls u₁) (hu₂ : CoversVertex q ls u₂) :
    Extends (binaryStoneCNF preds sink q) ls (5 * (2 ^ q) ^ 2)
      (HasClause · fun l => l ∈ stoneNeq q v s₃ ∨ l = (.inr s₃, true)) := by
  let base₁ : Fin (2 ^ q) → Clause (StoneVar V q) := fun s₁ =>
    stoneNeq q v s₃ ++ [(.inr s₃, true)] ++ stoneNeq q u₁ s₁
  refine (collapse_fin hls (stoneNeq q v s₃ ++ [(.inr s₃, true)]) u₁ fun s₁ _ hls₁ hs₁ =>
    collapse_fin hls₁ (base₁ s₁) u₂ fun s₂ _ hls₂ hs₂ =>
      ((Extends.ax hls₂ (stoneInternalClause_mem_binaryStoneCNF hv s₃ s₁ s₂) fun l hl => by
          simp only [stoneInternalClause, List.mem_append, List.mem_cons,
            List.not_mem_nil, or_false] at hl
          rcases hl with ((h | h) | h) | (h | h | h) <;> simp [base₁, h]).resolve
        ((hu₂ s₂).mono (hs₁.trans hs₂) fun _ h =>
          h.elim (fun h => Or.inl (Or.inl (by simp [h]))) Or.inr)).resolve
        ((hu₁ s₁).mono (hs₁.trans hs₂) fun _ h =>
          h.elim (fun h => Or.inl (by simp [base₁, h])) Or.inr)).mono ?_
    fun _ _ h => h.mono (List.Subset.refl _) fun _ hl =>
      by simpa only [List.mem_append, List.mem_singleton] using hl
  have : 2 ^ q ≤ (2 ^ q) ^ 2 := Nat.le_self_pow (by decide) _
  nlinarith

private theorem derive_vertex_all_stones (preds : V → Option (V × V)) (sink : V) (q : ℕ) (v : V)
    {ls : List (Clause (StoneVar V q))} (hls : (binaryStoneCNF preds sink q).IsProof ls)
    (hpred : ∀ u₁ u₂, preds v = some (u₁, u₂) → CoversVertex q ls u₁ ∧ CoversVertex q ls u₂) :
    Extends (binaryStoneCNF preds sink q) ls (5 * (2 ^ q) ^ 3) (CoversVertex q · v) :=
  (extend_fin (k := 5 * (2 ^ q) ^ 2) (fun s l => l ∈ stoneNeq q v s ∨ l = (.inr s, true)) hls
    fun s _ hls_r hs_r => match hv : preds v with
      | none => (Extends.ax hls_r (stoneSourceClause_mem_binaryStoneCNF hv s) fun _ hl => by
          simpa only [stoneSourceClause, List.mem_append, List.mem_singleton] using hl).mono
          (by nlinarith [Nat.one_le_two_pow (n := q)]) fun _ _ => id
      | some (u₁, u₂) => derive_internal_one_stone preds sink q hv s hls_r
          (fun s' => ((hpred u₁ u₂ hv).1 s').mono hs_r fun _ => id)
          (fun s' => ((hpred u₁ u₂ hv).2 s').mono hs_r fun _ => id)).mono
    (by nlinarith) fun _ _ => id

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
    obtain ⟨v, hv_mem, hv_min⟩ := Finset.exists_min_image (Finset.univ \ S) height (by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
      omega)
    have hmemS : ∀ u, height u < height v → u ∈ S := fun u hu => by_contra fun hun =>
      absurd (hv_min u (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hun⟩)) (by omega)
    obtain ⟨ls_v, hls_v, hlen_v, hcov_v⟩ := derive_vertex_all_stones preds sink q v hls
      fun u₁ u₂ hv => ⟨hcov u₁ (hmemS u₁ (hheight hv).1), hcov u₂ (hmemS u₂ (hheight hv).2)⟩
    exact ⟨insert v S, ls_v ++ ls,
      by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.1 hv_mem).2, hcard], hls_v,
      by simp only [List.length_append]; nlinarith,
      fun w hw => (Finset.mem_insert.1 hw).elim (· ▸ hcov_v) fun h s =>
        (hcov w h s).mono (List.subset_append_right _ _) fun _ => id⟩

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
  obtain ⟨ls', hls', hlen', c, hc, hcb⟩ := collapse_fin hls [] sink fun s _ hls_r hs_r =>
    (Extends.ax hls_r (stoneSinkClause_mem_binaryStoneCNF preds sink q s) fun _ hl => by
      simpa only [stoneSinkClause, List.mem_append, List.mem_singleton, List.not_mem_nil, false_or]
        using hl).resolve
      ((hcov sink (Finset.eq_univ_of_card S hcard ▸ Finset.mem_univ sink) s).mono hs_r fun _ => id)
  refine ⟨ls' ++ ls, hls',
    (List.eq_nil_iff_forall_not_mem.2 fun l hl => by simpa using hcb l hl) ▸ hc, ?_⟩
  have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.2 ⟨sink⟩
  have : 2 ^ q ≤ (2 ^ q) ^ 3 := Nat.le_self_pow (by decide) _
  simp only [List.length_append]
  nlinarith

/-- The XOR-DAG binary Stone formula has a General Resolution refutation of polynomial size
(bounded by `8 * N * m ^ 3 ≤ 8 * (numVars) ^ 4`). -/
theorem refutableInSize_binaryStoneCNF_xorDag (r : ℕ) (hr : 0 < r) :
    (binaryStoneCNF (xorPreds r) (xorSink r hr) (stoneBits r)).RefutableInSize
      (8 * Fintype.card (StoneVar (XorDagVertex r) (stoneBits r)) ^ 4) := by
  let n := Fintype.card (StoneVar (XorDagVertex r) (stoneBits r))
  have hc : n = Fintype.card (XorDagVertex r) * stoneBits r + 2 ^ stoneBits r := by
    simp [n, Fintype.card_sum]
  refine (refutableInSize_binaryStoneCNF_of_height
    (xorPreds r) xorHeight (xorSink r hr) (stoneBits r) xorPreds_height).mono ?_
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 8
    (hc ▸ Nat.le_add_right_of_le (Nat.le_mul_of_pos_right _ (by grind))))
    (Nat.pow_le_pow_left (by omega : 2 ^ stoneBits r ≤ n) 3)).trans_eq (by ring)

end Cslib.Logic.PL
