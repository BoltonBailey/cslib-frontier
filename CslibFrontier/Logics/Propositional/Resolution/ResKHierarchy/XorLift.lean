/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import Mathlib.Tactic.Ring

/-!
# `(k + 1)`-ary XOR gadget substitution on clauses and CNFs

Defines the `(k + 1)`-ary XOR gadget substitution `xorLiftClause` / `xorLiftCNF` replacing each
variable `v : V` by the parity of a `(k + 1)`-variable block over `V × Fin (k + 1)`, together with
evaluation, unsatisfiability, clause-length/width, clause-count, and variable-count bounds.

## Main definitions

* `Cslib.Logic.PL.ResKHierarchy.xorVecs`, `Cslib.Logic.PL.ResKHierarchy.forbidBlock`: parity
  bit-vectors and block-forbidding clauses.
* `Cslib.Logic.PL.ResKHierarchy.xorLiftClause`, `Cslib.Logic.PL.ResKHierarchy.xorLiftCNF`:
  `(k + 1)`-ary XOR gadget substitution on clauses and CNFs.

## Main results

* `Cslib.Logic.PL.ResKHierarchy.eval_xorLiftClause`,
  `Cslib.Logic.PL.ResKHierarchy.eval_xorLiftCNF`,
  `Cslib.Logic.PL.ResKHierarchy.not_satisfiable_xorLiftCNF`: semantics and unsatisfiability.
* `Cslib.Logic.PL.ResKHierarchy.length_xorLiftClause`,
  `Cslib.Logic.PL.ResKHierarchy.width_le_of_mem_xorLiftCNF`,
  `Cslib.Logic.PL.ResKHierarchy.length_xorLiftCNF_le`,
  `Cslib.Logic.PL.ResKHierarchy.card_vars_xorLiftCNF_le`: size, width, and variable bounds.
-/

public section

namespace Cslib.Logic.PL

namespace ResKHierarchy

open Cslib.BitString Finset

/-- All `(k + 1)`-bit vectors with parity `b`. -/
@[expose] def xorVecs (k : ℕ) (b : Bool) : List (Fin (k + 1) → Bool) :=
  (BitString.enum (k + 1)).filter fun a => parity (k + 1) a == b

theorem mem_xorVecs {k : ℕ} {b : Bool} {a : Fin (k + 1) → Bool} :
    a ∈ xorVecs k b ↔ parity (k + 1) a = b := by
  simp [xorVecs, BitString.mem_enum]

theorem nodup_xorVecs (k : ℕ) (b : Bool) : (xorVecs k b).Nodup :=
  (BitString.nodup_enum (k + 1)).filter _

theorem length_xorVecs (k : ℕ) (b : Bool) : (xorVecs k b).length = 2 ^ k := by
  rw [← List.toFinset_card_of_nodup (nodup_xorVecs k b)]
  have hset : (xorVecs k b).toFinset =
      Finset.univ.filter fun a : Fin (k + 1) → Bool => parity (k + 1) a = b := by
    ext a
    simp [mem_xorVecs]
  rw [hset, parity, card_filter_parityOn_eq ⟨0, Finset.mem_univ _⟩ b, Fintype.card_fin]
  simp

/-- The clause forbidding block `v` from taking bit-pattern `a`: false iff `∀ r, σ (v, r) = a r`. -/
@[expose] def forbidBlock {V : Type*} {k : ℕ} (v : V) (a : Fin (k + 1) → Bool) :
    Clause (V × Fin (k + 1)) :=
  (List.finRange (k + 1)).map fun r => ((v, r), !a r)

private theorem length_forbidBlock {V : Type*} {k : ℕ} (v : V)
    (a : Fin (k + 1) → Bool) : (forbidBlock v a).length = k + 1 := by
  simp [forbidBlock]

private theorem eval_forbidBlock_eq_false_iff {V : Type*} {k : ℕ} (σ : V × Fin (k + 1) → Bool)
    (v : V) (a : Fin (k + 1) → Bool) :
    (forbidBlock v a).eval σ = false ↔ ∀ r, σ (v, r) = a r := by
  simp only [forbidBlock, Clause.eval, List.any_map, List.any_eq_false, List.mem_finRange,
    true_implies, Function.comp_apply, Literal.eval]
  refine forall_congr' fun r => ?_
  cases σ (v, r) <;> cases a r <;> simp

/-- `(k + 1)`-ary XOR lift of a single clause `c` to a CNF over `V × Fin (k + 1)`. -/
@[expose] def xorLiftClause {V : Type*} (k : ℕ) : Clause V → CNF (V × Fin (k + 1))
  | [] => [[]]
  | (v, pol) :: rest =>
    (xorVecs k (!pol)).flatMap fun a =>
      (xorLiftClause k rest).map fun d => forbidBlock v a ++ d

/-- `(k + 1)`-ary XOR lift of a CNF formula `φ` over `V` to `V × Fin (k + 1)`. -/
@[expose] def xorLiftCNF {V : Type*} (k : ℕ) (φ : CNF V) : CNF (V × Fin (k + 1)) :=
  φ.flatMap (xorLiftClause k)

theorem eval_xorLiftClause {V : Type*} (k : ℕ) (σ : V × Fin (k + 1) → Bool) :
    ∀ c : Clause V, (xorLiftClause k c).eval σ = c.eval (fun v => parity (k + 1) fun r => σ (v, r))
  | [] => rfl
  | (v, pol) :: rest => by
    rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff]
    simp only [xorLiftClause, List.mem_flatMap, List.mem_map, mem_xorVecs, Clause.eval_cons,
      Bool.or_eq_true, Literal.eval, beq_iff_eq]
    constructor
    · intro h
      by_cases hv : parity (k + 1) (fun r => σ (v, r)) = pol
      · exact Or.inl hv
      · right
        rw [← eval_xorLiftClause k σ rest, CNF.eval_eq_true_iff]
        intro d hd
        have hfv : parity (k + 1) (fun r => σ (v, r)) = !pol := by
          cases h1 : parity (k + 1) (fun r => σ (v, r)) <;> cases pol <;> simp_all
        have hcd := h _ ⟨fun r => σ (v, r), hfv, d, hd, rfl⟩
        simp only [Clause.eval, List.any_append] at hcd
        change ((forbidBlock v fun r => σ (v, r)).eval σ || d.eval σ) = true at hcd
        simpa [(eval_forbidBlock_eq_false_iff σ v _).2 fun _ => rfl] using hcd
    · rintro (hv | hrest) _ ⟨a, ha, d, hd, rfl⟩
      · simp only [Clause.eval, List.any_append, Bool.or_eq_true]
        left
        by_contra hfb
        have heq : (fun r => σ (v, r)) = a :=
          funext ((eval_forbidBlock_eq_false_iff σ v a).1 (Bool.eq_false_iff.2 hfb))
        cases pol <;> simp_all
      · rw [← eval_xorLiftClause k σ rest, CNF.eval_eq_true_iff] at hrest
        simp only [Clause.eval, List.any_append, Bool.or_eq_true]
        exact Or.inr (hrest d hd)

theorem eval_xorLiftCNF {V : Type*} (k : ℕ) (σ : V × Fin (k + 1) → Bool) (φ : CNF V) :
    (xorLiftCNF k φ).eval σ = φ.eval (fun v => parity (k + 1) fun r => σ (v, r)) := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [xorLiftCNF, List.mem_flatMap]
  constructor
  · intro h c hc
    rw [← eval_xorLiftClause k σ c, CNF.eval_eq_true_iff]
    exact fun d hd => h d ⟨c, hc, hd⟩
  · rintro h d ⟨c, hc, hd⟩
    exact (CNF.eval_eq_true_iff σ _).1 ((eval_xorLiftClause k σ c).symm ▸ h c hc) d hd

/-- `(k + 1)`-ary XOR lifting preserves unsatisfiability. -/
theorem not_satisfiable_xorLiftCNF {V : Type*} (k : ℕ) {φ : CNF V} (h : ¬ φ.Satisfiable) :
    ¬ (xorLiftCNF k φ).Satisfiable := by
  rintro ⟨σ, hσ⟩
  rw [eval_xorLiftCNF] at hσ
  exact h ⟨fun v => parity (k + 1) fun r => σ (v, r), hσ⟩

/-- Every clause generated by `xorLiftClause k c` has length `c.length * (k + 1)`. -/
theorem length_of_mem_xorLiftClause {V : Type*} (k : ℕ) :
    ∀ {c : Clause V} {d : Clause (V × Fin (k + 1))},
      d ∈ xorLiftClause k c → d.length = c.length * (k + 1)
  | [], d, hd => by
    simp only [xorLiftClause, List.mem_singleton] at hd
    subst hd
    simp
  | (v, pol) :: rest, d, hd => by
    simp only [xorLiftClause, List.mem_flatMap, List.mem_map] at hd
    obtain ⟨a, -, d', hd', rfl⟩ := hd
    rw [List.length_append, length_forbidBlock, length_of_mem_xorLiftClause k hd', List.length_cons]
    ring

/-- The number of clauses in `xorLiftClause k c` is `(2 ^ k) ^ c.length`. -/
theorem length_xorLiftClause {V : Type*} (k : ℕ) :
    ∀ c : Clause V, (xorLiftClause k c).length = (2 ^ k) ^ c.length
  | [] => rfl
  | (v, pol) :: rest => by
    simp only [xorLiftClause, List.length_flatMap, List.length_map, List.map_const',
      List.sum_replicate, smul_eq_mul, length_xorVecs, length_xorLiftClause k rest,
      List.length_cons, pow_succ']

/-- Upper bound on the lengths of clauses in `xorLiftCNF k φ` when clauses in `φ` have length
at most `w`. -/
theorem length_le_of_mem_xorLiftCNF {V : Type*} {k w : ℕ} {φ : CNF V}
    (hw : ∀ c ∈ φ, c.length ≤ w) {d : Clause (V × Fin (k + 1))} (hd : d ∈ xorLiftCNF k φ) :
    d.length ≤ w * (k + 1) := by
  obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.1 hd
  rw [length_of_mem_xorLiftClause k hd']
  exact Nat.mul_le_mul_right (k + 1) (hw c hc)

theorem width_le_of_mem_xorLiftCNF {V : Type*} [DecidableEq V] {k w : ℕ} {φ : CNF V}
    (hw : ∀ c ∈ φ, c.length ≤ w) {d : Clause (V × Fin (k + 1))} (hd : d ∈ xorLiftCNF k φ) :
    d.width ≤ w * (k + 1) :=
  (List.toFinset_card_le d).trans (length_le_of_mem_xorLiftCNF hw hd)

theorem length_xorLiftCNF_le {V : Type*} {k w : ℕ} {φ : CNF V}
    (hw : ∀ c ∈ φ, c.length ≤ w) :
    (xorLiftCNF k φ).length ≤ 2 ^ (w * k) * φ.length := by
  induction φ with
  | nil => simp [xorLiftCNF]
  | cons c rest ih =>
    simp only [xorLiftCNF, List.flatMap_cons, List.length_append, List.length_cons]
    have hc : (xorLiftClause k c).length ≤ 2 ^ (w * k) := by
      rw [length_xorLiftClause, ← pow_mul, mul_comm k c.length]
      exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right k (hw c List.mem_cons_self))
    have hrest := ih fun c' hc' => hw c' (List.mem_cons_of_mem c hc')
    calc (xorLiftClause k c).length + (xorLiftCNF k rest).length
        ≤ 2 ^ (w * k) + 2 ^ (w * k) * rest.length := Nat.add_le_add hc hrest
      _ = 2 ^ (w * k) * (rest.length + 1) := by ring

/-- Every variable `(v, r)` occurring in `xorLiftCNF k φ` comes from a variable `v` of `φ`. -/
theorem card_vars_xorLiftCNF_le {V : Type*} [DecidableEq V] (k : ℕ) (φ : CNF V) :
    (xorLiftCNF k φ).vars.toFinset.card ≤ (k + 1) * φ.vars.toFinset.card := by
  have hmem_clause : ∀ {c : Clause V} {d : Clause (V × Fin (k + 1))}
      {l : Literal (V × Fin (k + 1))},
      d ∈ xorLiftClause k c → l ∈ d → ∃ l' ∈ c, l'.1 = l.1.1 := by
    intro c
    induction c with
    | nil =>
      intro d l hd hl
      rw [List.mem_singleton.1 hd] at hl
      exact absurd hl List.not_mem_nil
    | cons l₀ rest ih =>
      intro d l hd hl
      obtain ⟨a, -, d', hd', rfl⟩ := by
        simpa only [xorLiftClause, List.mem_flatMap, List.mem_map] using hd
      rcases List.mem_append.1 hl with hfb | hd'l
      · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hfb
        exact ⟨l₀, List.mem_cons_self, rfl⟩
      · obtain ⟨l', hl', heq⟩ := ih hd' hd'l
        exact ⟨l', List.mem_cons_of_mem l₀ hl', heq⟩
  have hsub : (xorLiftCNF k φ).vars.toFinset ⊆
      φ.vars.toFinset ×ˢ (Finset.univ : Finset (Fin (k + 1))) := by
    intro p hp
    simp only [List.mem_toFinset, CNF.vars, List.mem_map, List.mem_flatten] at hp
    obtain ⟨l, ⟨d, hd, hld⟩, rfl⟩ := hp
    obtain ⟨c, hc, hd'⟩ := List.mem_flatMap.1 hd
    obtain ⟨l', hl', heq⟩ := hmem_clause hd' hld
    refine Finset.mem_product.2 ⟨?_, Finset.mem_univ _⟩
    simp only [List.mem_toFinset, CNF.vars, List.mem_map, List.mem_flatten]
    exact ⟨l', ⟨c, hc, hl'⟩, heq⟩
  calc (xorLiftCNF k φ).vars.toFinset.card
      ≤ (φ.vars.toFinset ×ˢ (Finset.univ : Finset (Fin (k + 1)))).card := Finset.card_le_card hsub
    _ = (k + 1) * φ.vars.toFinset.card := by simp [Nat.mul_comm]

end ResKHierarchy

end Cslib.Logic.PL
