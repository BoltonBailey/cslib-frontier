/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.List.FinRange
import CslibFrontier.Foundations.Data.Finset.Involution
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Data.Fintype.Card

/-!
# Odd-set `MOD₂` Counting Principle (`Count₂`)

This module formalizes the propositional **odd-set `MOD₂` Counting Principle** `Count₂(m)`
(`Cslib.Logic.PL.CNF.countTwo m`) [Ajtai1990], [BeameEtAl1996]: the CNF asserting that a set of
`m` vertices (`Fin m`) can be partitioned into disjoint unordered pairs (a perfect matching on the
complete graph `K_m`).

Undirected edges are represented concretely without `Quotient`/`Sym2` overhead as ordered pairs
`CountEdge m := {e : Fin m × Fin m // e.1 < e.2}`, with symmetric edge lookup `countEdgeOfNe`.
For every vertex `u : Fin m`, `CNF.atLeastOneClause u` asserts that `u` is matched to at least one
distinct vertex `v ≠ u`, and for distinct `v < w` (both `≠ u`), `CNF.atMostOneClause u v w` asserts
that `u` is not matched to both `v` and `w`.

`CNF.countTwo m` is satisfiable if and only if `Even m` (`CNF.satisfiable_countTwo_iff`):
* For odd `m = 2 * n + 1`, any satisfying assignment induces a fixed-point-free involution on
  `Fin (2 * n + 1)`, which is impossible (`CNF.not_satisfiable_countTwo`).
* For even `m = 2 * k`, pairing `2 * i` with `2 * i + 1` satisfies every clause
  (`CNF.satisfiable_countTwo_two_mul`).

## Main definitions

* `Cslib.Logic.PL.CountEdge`: undirected edges `{e : Fin m × Fin m // e.1 < e.2}` on `m` vertices.
* `Cslib.Logic.PL.countEdgeOfNe`: symmetric edge lookup for distinct vertices `u ≠ v`.
* `Cslib.Logic.PL.CNF.atLeastOneClause`, `Cslib.Logic.PL.CNF.atMostOneClause`: the matching
  clauses of `Count₂(m)`.
* `Cslib.Logic.PL.CNF.countTwo`: the `Count₂(m)` CNF formula.

## Main results

* `Cslib.Logic.PL.countEdgeOfNe_comm`, `Cslib.Logic.PL.countEdgeOfNe_eq_iff`: symmetry and
  characterization of undirected edge lookup.
* `Cslib.Logic.PL.CNF.mem_countTwo`, `Cslib.Logic.PL.CNF.eval_countTwo_eq_true_iff`: clause
  membership and semantic characterization of `CNF.countTwo m`.
* `Cslib.Logic.PL.CNF.not_satisfiable_countTwo`: unsatisfiability of `Count₂(2n + 1)`.
* `Cslib.Logic.PL.CNF.satisfiable_countTwo_two_mul`,
  `Cslib.Logic.PL.CNF.satisfiable_countTwo_iff`: satisfiability of `Count₂(m)` iff `Even m`.

## References

* [M. Ajtai, *Parity and the Pigeonhole Principle*][Ajtai1990]
* [P. Beame, R. Impagliazzo, J. Krajíček, T. Pitassi, P. Pudlák, *Lower Bounds on Hilbert's
  Nullstellensatz and Propositional Proofs*][BeameEtAl1996]
-/

public section

namespace Cslib.Logic.PL

/-- Canonical undirected edge variable on `m` vertices (`Fin m`): ordered pairs
`{e : Fin m × Fin m // e.1 < e.2}`. -/
abbrev CountEdge (m : ℕ) : Type :=
  {e : Fin m × Fin m // e.1 < e.2}

/-- Smaller endpoint of an undirected edge `e : CountEdge m`. -/
abbrev CountEdge.fst {m : ℕ} (e : CountEdge m) : Fin m := e.val.1

/-- Larger endpoint of an undirected edge `e : CountEdge m`. -/
abbrev CountEdge.snd {m : ℕ} (e : CountEdge m) : Fin m := e.val.2

/-- Symmetric undirected edge lookup for distinct vertices `u ≠ v`. -/
@[expose] def countEdgeOfNe {m : ℕ} (u v : Fin m) (h : u ≠ v) : CountEdge m :=
  if hlt : u < v then ⟨(u, v), hlt⟩
  else ⟨(v, u), lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

/-- `countEdgeOfNe` is symmetric in its two distinct endpoints. -/
theorem countEdgeOfNe_comm {m : ℕ} {u v : Fin m} (h : u ≠ v) :
    countEdgeOfNe u v h = countEdgeOfNe v u h.symm := by
  unfold countEdgeOfNe
  rcases lt_or_gt_of_ne h with h | h <;> simp [h, not_lt.mpr h.le]

/-- Equality of `countEdgeOfNe` values means the two unordered vertex pairs coincide. -/
theorem countEdgeOfNe_eq_iff {m : ℕ} {u₁ v₁ u₂ v₂ : Fin m} (h₁ : u₁ ≠ v₁) (h₂ : u₂ ≠ v₂) :
    countEdgeOfNe u₁ v₁ h₁ = countEdgeOfNe u₂ v₂ h₂ ↔
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  simp only [countEdgeOfNe]
  split_ifs <;> simp only [Subtype.mk.injEq, Prod.mk.injEq] <;> grind

/-- `countEdgeOfNe u v h` equals an edge `e` iff `{u, v} = {e.fst, e.snd}`. -/
theorem countEdgeOfNe_eq_edge_iff {m : ℕ} {u v : Fin m} (h : u ≠ v) (e : CountEdge m) :
    countEdgeOfNe u v h = e ↔ (u = e.fst ∧ v = e.snd) ∨ (u = e.snd ∧ v = e.fst) := by
  conv_lhs => rw [← show countEdgeOfNe e.fst e.snd e.property.ne = e by
    simp [countEdgeOfNe, e.property]]
  exact countEdgeOfNe_eq_iff h e.property.ne

/-- Rewriting `countEdgeOfNe` on the canonical endpoints of an edge `e` recovers `e`. -/
@[simp] theorem countEdgeOfNe_edge {m : ℕ} (e : CountEdge m) :
    countEdgeOfNe e.fst e.snd e.property.ne = e := by
  simp [countEdgeOfNe, e.property]

namespace CNF

variable {m : ℕ}

/-- The **at-least-one clause** for vertex `u : Fin m`: `u` is matched to some distinct `v ≠ u`. -/
@[expose] def atLeastOneClause (u : Fin m) : Clause (CountEdge m) :=
  (List.finRange m).filterMap fun v =>
    if h : u ≠ v then some (countEdgeOfNe u v h, true) else none

/-- The **at-most-one clause** for vertex `u` and distinct partners `v`, `w` (`u ≠ v`, `u ≠ w`):
`u` is not simultaneously matched to both `v` and `w`. -/
@[expose] def atMostOneClause (u v w : Fin m) (huv : u ≠ v) (huw : u ≠ w) : Clause (CountEdge m) :=
  [(countEdgeOfNe u v huv, false), (countEdgeOfNe u w huw, false)]

/-- **The odd-set `MOD₂` Counting Principle `Count₂(m)`** [Ajtai1990], [BeameEtAl1996]: every
vertex `u : Fin m` is matched to at least one distinct partner, and no vertex is matched to two
distinct partners `v < w`. -/
@[expose] def countTwo (m : ℕ) : CNF (CountEdge m) :=
  (List.finRange m).map atLeastOneClause ++
    (List.finRange m).flatMap fun u =>
      (List.finRange m).flatMap fun v =>
        (List.finRange m).filterMap fun w =>
          if h : v < w ∧ u ≠ v ∧ u ≠ w then
            let ⟨_, huv, huw⟩ := h
            some (atMostOneClause u v w huv huw)
          else none

/-- The clauses of `CNF.countTwo m` are the vertex at-least-one clauses and the pairwise
at-most-one clauses. -/
theorem mem_countTwo {c : Clause (CountEdge m)} :
    c ∈ countTwo m ↔
      (∃ u : Fin m, c = atLeastOneClause u) ∨
      ∃ (u v w : Fin m) (_ : v < w) (huv : u ≠ v) (huw : u ≠ w),
        c = atMostOneClause u v w huv huw := by
  simp only [countTwo, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    List.mem_flatMap, List.mem_filterMap, Option.dite_none_right_eq_some, Option.some.injEq,
    eq_comm (a := c)]
  exact or_congr_right
    ⟨fun ⟨u, v, w, ⟨hvw, huv, huw⟩, h⟩ => ⟨u, v, w, hvw, huv, huw, h⟩,
     fun ⟨u, v, w, hvw, huv, huw, h⟩ => ⟨u, v, w, ⟨hvw, huv, huw⟩, h⟩⟩

/-- `atLeastOneClause u` evaluates to `true` under `σ` iff some edge incident to `u` is `true`. -/
@[simp] theorem eval_atLeastOneClause (σ : CountEdge m → Bool) (u : Fin m) :
    (atLeastOneClause u).eval σ = true ↔
      ∃ (v : Fin m) (h : u ≠ v), σ (countEdgeOfNe u v h) = true := by
  simp only [atLeastOneClause, Clause.eval_eq_true_iff, List.mem_filterMap, List.mem_finRange,
    true_and, Option.dite_none_right_eq_some, Option.some.injEq]
  exact ⟨fun ⟨_, ⟨v, h, rfl⟩, hσ⟩ => ⟨v, h, hσ⟩, fun ⟨v, h, hσ⟩ => ⟨_, ⟨v, h, rfl⟩, hσ⟩⟩

/-- `atMostOneClause u v w huv huw` evaluates to `true` under `σ` iff at least one of the two edges
incident to `u` is `false`. -/
@[simp] theorem eval_atMostOneClause (σ : CountEdge m → Bool) {u v w : Fin m}
    (huv : u ≠ v) (huw : u ≠ w) :
    (atMostOneClause u v w huv huw).eval σ = true ↔
      σ (countEdgeOfNe u v huv) = false ∨ σ (countEdgeOfNe u w huw) = false := by
  simp [atMostOneClause]

/-- **Semantics of `Count₂(m)`**: an assignment satisfies `CNF.countTwo m` iff every vertex `u`
has a unique matched partner `v ≠ u` with `σ (countEdgeOfNe u v _) = true`. -/
theorem eval_countTwo_eq_true_iff (σ : CountEdge m → Bool) :
    (countTwo m).eval σ = true ↔
      (∀ u : Fin m, ∃ (v : Fin m) (h : u ≠ v), σ (countEdgeOfNe u v h) = true) ∧
      (∀ (u v w : Fin m) (huv : u ≠ v) (huw : u ≠ w),
        σ (countEdgeOfNe u v huv) = true → σ (countEdgeOfNe u w huw) = true → v = w) := by
  rw [eval_eq_true_iff]
  refine ⟨fun h => ⟨fun u => (eval_atLeastOneClause σ u).1 (h _ (mem_countTwo.2 (.inl ⟨u, rfl⟩))),
    fun u v w huv huw hv hw => by_contra fun hvw => (lt_or_gt_of_ne hvw).elim
      (fun hlt => by simpa [hv, hw] using h _ (mem_countTwo.2 (.inr ⟨u, v, w, hlt, huv, huw, rfl⟩)))
      fun hgt => by
        simpa [hv, hw] using h _ (mem_countTwo.2 (.inr ⟨u, w, v, hgt, huw, huv, rfl⟩))⟩,
    fun ⟨hlo, hhi⟩ _ hc => (mem_countTwo.1 hc).elim
      (fun ⟨u, hu⟩ => hu ▸ (eval_atLeastOneClause σ u).2 (hlo u))
      fun ⟨u, v, w, _, huv, huw, he⟩ => he ▸ (eval_atMostOneClause σ huv huw).2 (by grind)⟩

/-- **Unsatisfiability of `Count₂(2n + 1)`**: no Boolean assignment satisfies
`CNF.countTwo (2 * n + 1)`. -/
theorem not_satisfiable_countTwo (n : ℕ) : ¬ (countTwo (2 * n + 1)).Satisfiable := by
  rintro ⟨σ, hσ⟩
  obtain ⟨hlo, hhi⟩ := (eval_countTwo_eq_true_iff σ).mp hσ
  choose partner hne hmatch using hlo
  obtain ⟨k, hk⟩ := Finset.even_card_of_involution (T := (Finset.univ : Finset (Fin (2 * n + 1))))
    partner (fun _ _ => Finset.mem_univ _)
    (fun u _ => hhi _ _ u (hne _) (hne u).symm (hmatch _)
      (by rw [countEdgeOfNe_comm]; exact hmatch u))
    (fun u _ => (hne u).symm)
  simp only [Finset.card_univ, Fintype.card_fin] at hk
  omega

/-- **Satisfiability witness for even `m = 2 * k`**: pairing consecutive vertices `2 * i` and
`2 * i + 1` satisfies `CNF.countTwo (2 * k)`. -/
theorem satisfiable_countTwo_two_mul (k : ℕ) : (countTwo (2 * k)).Satisfiable := by
  let σ : CountEdge (2 * k) → Bool := fun e =>
    decide (e.val.1.val % 2 = 0 ∧ e.val.2.val = e.val.1.val + 1)
  refine ⟨σ, (eval_countTwo_eq_true_iff σ).mpr ⟨fun u => ?_, fun u v w _ _ hv hw => ?_⟩⟩
  · by_cases hpar : u.val % 2 = 0
    · refine ⟨⟨u.val + 1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
      simp [σ, countEdgeOfNe, Fin.lt_def, hpar]
    · refine ⟨⟨u.val - 1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), ?_⟩
      have hnot : ¬ u < ⟨u.val - 1, by omega⟩ := by simp only [Fin.lt_def]; omega
      simp only [σ, countEdgeOfNe, hnot, ↓reduceDIte, decide_eq_true_eq]
      omega
  · simp only [σ, countEdgeOfNe, decide_eq_true_eq] at hv hw
    split_ifs at hv <;> split_ifs at hw <;> dsimp only at hv hw <;> exact Fin.ext (by omega)

/-- **`Count₂(m)` is satisfiable if and only if `m` is even.** -/
theorem satisfiable_countTwo_iff (m : ℕ) : (countTwo m).Satisfiable ↔ Even m := by
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨n, rfl⟩
  · rw [← two_mul]
    exact iff_of_true (satisfiable_countTwo_two_mul k) ⟨k, two_mul k⟩
  · exact iff_of_false (not_satisfiable_countTwo n) fun ⟨_, hk⟩ => by omega

/-- Every clause of `CNF.countTwo m` has at most `m` literals. -/
theorem length_le_of_mem_countTwo {c : Clause (CountEdge m)} (hc : c ∈ countTwo m) :
    c.length ≤ m := by
  rcases mem_countTwo.mp hc with ⟨u, rfl⟩ | ⟨u, v, w, hvw, huv, huw, rfl⟩
  · exact (List.length_filterMap_le _ _).trans (by simp)
  · simp only [atMostOneClause, List.length_cons, List.length_nil]
    grind

/-- `CNF.countTwo m` has at most `m + m ^ 3` clauses. -/
theorem length_countTwo_le (m : ℕ) : (countTwo m).length ≤ m + m ^ 3 := by
  rw [countTwo, List.length_append, List.length_map, List.length_finRange]
  refine Nat.add_le_add_left ((List.length_flatMap_le (k := m ^ 2) fun _ _ => ?_).trans_eq
    (by rw [List.length_finRange, ← pow_succ'])) m
  exact (List.length_flatMap_le (k := m) fun _ _ =>
    (List.length_filterMap_le _ _).trans_eq List.length_finRange).trans_eq
    (by rw [List.length_finRange, sq])

end CNF

end Cslib.Logic.PL
