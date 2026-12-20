/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Group.Nat

/-!
# Splitting clauses into width three with the same number of models

`Cslib.Logic.PL.CNF.to3CNF` splits a long clause with auxiliary variables that a satisfying
assignment may choose freely, so it preserves satisfiability but not the number of satisfying
assignments. Here a clause `l₁ ∨ l₂ ∨ ⋯ ∨ lₘ` with `m > 3` is instead computed by a chain of
binary OR gates. The gate `z ↔ u ∨ v` is imposed by the three clauses

`(¬u ∨ z) ∧ (¬v ∨ z) ∧ (u ∨ v ∨ ¬z)`,

with `z₀ ↔ l₁ ∨ l₂` and `zⱼ ↔ zⱼ₋₁ ∨ lⱼ₊₂`, and the chain ends in the clause
`zₘ₋₄ ∨ lₘ₋₁ ∨ lₘ` [OpenAI2026ETH, §2.8]. Every gate is the disjunction of a prefix of the clause,
so a satisfying assignment of the original variables has exactly one satisfying extension, and the
number of satisfying assignments is unchanged (`Cslib.Logic.PL.CNF.modelCount_toExact3CNF`).
Clauses of width at most three are kept, and the empty clause stays empty.

Together with the count-preserving occurrence splitting
`Cslib.Logic.PL.CNF.modelCount_toThreeOccurrence`, this reduces counting the models of a CNF
formula to counting those of a formula of width three in which every variable occurs at most three
times.

## Main definitions

* `Cslib.Logic.PL.Clause.orChainAux`, `Cslib.Logic.PL.Clause.orSplit3`: the OR-gate chain for one
  clause.
* `Cslib.Logic.PL.CNF.toExact3CNF`: every clause split, over the variables `V ⊕ (ℕ × ℕ)`.

## Main results

* `Cslib.Logic.PL.Clause.eval_orSplit3_iff`: an assignment satisfies the chain exactly when it
  satisfies the clause and gives every gate the value of its prefix.
* `Cslib.Logic.PL.CNF.eval_toExact3CNF_iff`: the same for a whole formula, with gate `(i, k)`
  belonging to clause `i`.
* `Cslib.Logic.PL.CNF.length_le_three_of_mem_toExact3CNF`: every clause has at most three literals.
* `Cslib.Logic.PL.CNF.modelCount_toExact3CNF`: splitting preserves the number of satisfying
  assignments.
* `Cslib.Logic.PL.CNF.satisfiable_toExact3CNF`: hence it preserves satisfiability.
* `Cslib.Logic.PL.CNF.length_toExact3CNF`, `Cslib.Logic.PL.CNF.length_vars_toExact3CNF`,
  `Cslib.Logic.PL.CNF.length_vars_toExact3CNF_le`,
  `Cslib.Logic.PL.CNF.length_vars_le_length_vars_toExact3CNF`: the size, between one and seven
  times the number of literal occurrences.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH]
-/

@[expose] public section

namespace Cslib.Logic.PL

variable {V W : Type*}

/-! ### One clause -/

/-- The OR-gate chain for the clause `carry :: rest`, with gate variables `fresh j,
fresh (j + 1), …`: the gate `fresh j` is constrained to equal `carry ∨ b`, where `b` is the head of
`rest`, and then carries the remaining disjunction. Once at most two literals remain, the chain
ends in the clause `carry :: rest`. -/
def Clause.orChainAux (fresh : ℕ → W) : ℕ → Literal W → Clause W → CNF W
  | j, carry, b :: c :: d :: rest =>
    [(carry.1, !carry.2), (fresh j, true)] :: [(b.1, !b.2), (fresh j, true)] ::
      [carry, b, (fresh j, false)] ::
        Clause.orChainAux fresh (j + 1) (fresh j, true) (c :: d :: rest)
  | _, carry, rest => [carry :: rest]

/-- The OR-gate chain for a clause, with gate variables `fresh j, fresh (j + 1), …`. A clause with
at most three literals is kept as it is. -/
def Clause.orSplit3 (fresh : ℕ → W) (j : ℕ) : Clause W → CNF W
  | [] => [[]]
  | carry :: rest => Clause.orChainAux fresh j carry rest

/-- In the fall-through case of `Clause.orChainAux`, at most two literals follow `carry`. -/
private theorem Clause.length_le_two_of_short {rest : Clause W}
    (hrest : ∀ (b c d : Literal W) (rest' : Clause W), ¬rest = b :: c :: d :: rest') :
    rest.length ≤ 2 := by
  rcases rest with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> first | exact absurd rfl (hrest _ _ _ _) | simp

/-- The chain for `carry :: rest` holds exactly when the clause holds and gate `fresh (j + i)` has
the value of the first `i + 2` literals. -/
private theorem Clause.eval_orChainAux_iff (fresh : ℕ → W) (σ : W → Bool) (j : ℕ)
    (carry : Literal W) (rest : Clause W) :
    (Clause.orChainAux fresh j carry rest).eval σ = true ↔
      Clause.eval σ (carry :: rest) = true ∧
        ∀ i < rest.length - 2, σ (fresh (j + i)) = Clause.eval σ (carry :: rest.take (i + 1)) := by
  fun_induction Clause.orChainAux fresh j carry rest with
  | case1 j carry b c d rest ih =>
    rcases carry, b with ⟨⟨_, _ | _⟩, ⟨_, _ | _⟩⟩ <;>
      simp [ih, Literal.eval, Nat.succ_sub_succ, Nat.forall_lt_succ_left] <;>
      grind
  | case2 j carry rest hrest =>
    simp [Nat.sub_eq_zero_of_le (Clause.length_le_two_of_short hrest)]

/-- **The OR-gate chain of a clause**: an assignment satisfies `Clause.orSplit3 fresh j c` exactly
when it satisfies `c` and gives the gate `fresh (j + i)` the value of the first `i + 2` literals of
`c`, for every gate `i < c.length - 3`. -/
theorem Clause.eval_orSplit3_iff (fresh : ℕ → W) (σ : W → Bool) (j : ℕ) (c : Clause W) :
    (Clause.orSplit3 fresh j c).eval σ = true ↔
      c.eval σ = true ∧ ∀ i < c.length - 3, σ (fresh (j + i)) = Clause.eval σ (c.take (i + 2)) := by
  cases c with
  | nil => simp [Clause.orSplit3]
  | cons carry rest => exact Clause.eval_orChainAux_iff fresh σ j carry rest

private theorem Clause.length_le_three_of_mem_orChainAux (fresh : ℕ → W) (j : ℕ)
    (carry : Literal W) (rest : Clause W) :
    ∀ d ∈ Clause.orChainAux fresh j carry rest, d.length ≤ 3 := by
  fun_induction Clause.orChainAux fresh j carry rest with
  | case1 _ _ _ _ _ _ ih => grind
  | case2 _ _ _ h => grind [Clause.length_le_two_of_short h]

/-- Every clause in `Clause.orSplit3 fresh j c` has at most three literals. -/
theorem Clause.length_le_three_of_mem_orSplit3 (fresh : ℕ → W) (j : ℕ) (c : Clause W) :
    ∀ d ∈ Clause.orSplit3 fresh j c, d.length ≤ 3 := by
  cases c with
  | nil => simp [Clause.orSplit3]
  | cons carry rest => exact Clause.length_le_three_of_mem_orChainAux fresh j carry rest

/-- The variables of the chain for `carry :: rest`: those of the clause, and gate variables of
index from `j` on. -/
private theorem Clause.mem_vars_orChainAux (fresh : ℕ → W) (j : ℕ) (carry : Literal W)
    (rest : Clause W) (x : W) :
    x ∈ (Clause.orChainAux fresh j carry rest).vars →
      (∃ b, (x, b) ∈ carry :: rest) ∨ ∃ i < rest.length - 2, x = fresh (j + i) := by
  fun_induction Clause.orChainAux fresh j carry rest with
  | case1 j carry b c d rest ih =>
    rcases carry, b with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    simp [CNF.vars, Nat.succ_sub_succ, Nat.exists_lt_succ_left] at ih ⊢
    grind
  | case2 => exact fun hx => .inl (by simpa [CNF.mem_vars] using hx)

/-- The variables of the chain of a clause: those of the clause, and the gate variables
`fresh (j + i)` for `i < c.length - 3`. -/
theorem Clause.mem_vars_orSplit3 (fresh : ℕ → W) (j : ℕ) (c : Clause W) {x : W}
    (hx : x ∈ (Clause.orSplit3 fresh j c).vars) :
    (∃ b, (x, b) ∈ c) ∨ ∃ i < c.length - 3, x = fresh (j + i) := by
  cases c with
  | nil => simp [Clause.orSplit3, CNF.vars] at hx
  | cons carry rest => exact Clause.mem_vars_orChainAux fresh j carry rest x hx

private theorem Clause.vars_subset_orChainAux (fresh : ℕ → W) (j : ℕ) (carry : Literal W)
    (rest : Clause W) {x : W} {b : Bool} (h : (x, b) ∈ carry :: rest) :
    x ∈ (Clause.orChainAux fresh j carry rest).vars := by
  fun_induction Clause.orChainAux fresh j carry rest with
  | case1 _ _ _ _ _ _ ih =>
    simp [CNF.vars] at ih ⊢
    grind
  | case2 => exact CNF.mem_vars.2 ⟨_, .head _, b, h⟩

/-- Every variable of a clause is a variable of its chain. -/
theorem Clause.mem_vars_orSplit3_of_mem (fresh : ℕ → W) (j : ℕ) {c : Clause W} {x : W} {b : Bool}
    (h : (x, b) ∈ c) : x ∈ (Clause.orSplit3 fresh j c).vars := by
  cases c with
  | nil => cases h
  | cons carry rest => exact Clause.vars_subset_orChainAux fresh j carry rest h

private theorem Clause.length_orChainAux (fresh : ℕ → W) (j : ℕ) (carry : Literal W)
    (rest : Clause W) :
    (Clause.orChainAux fresh j carry rest).length = 3 * (rest.length - 2) + 1 := by
  induction j, carry, rest using Clause.orChainAux.induct fresh with
  | case1 _ _ _ _ _ _ ih => grind [Clause.orChainAux]
  | case2 _ _ _ h => grind [Clause.orChainAux, Clause.length_le_two_of_short h]

/-- The chain of a clause of width `w` has `3 (w - 3) + 1` clauses: three per gate and one more.
-/
theorem Clause.length_orSplit3 (fresh : ℕ → W) (j : ℕ) (c : Clause W) :
    (Clause.orSplit3 fresh j c).length = 3 * (c.length - 3) + 1 := by
  cases c with
  | nil => rfl
  | cons carry rest => exact Clause.length_orChainAux fresh j carry rest

private theorem Clause.length_vars_orChainAux (fresh : ℕ → W) (j : ℕ) (carry : Literal W)
    (rest : Clause W) :
    (Clause.orChainAux fresh j carry rest).vars.length =
      (rest.length + 1) + 6 * (rest.length - 2) := by
  fun_induction Clause.orChainAux fresh j carry rest with
  | case1 _ _ _ _ _ _ ih => grind [CNF.length_vars]
  | case2 _ _ _ h => grind [CNF.length_vars, Clause.length_le_two_of_short h]

/-- The chain of a clause of width `w` has `w + 6 (w - 3)` literal occurrences: seven per gate,
and the three of the last clause. -/
theorem Clause.length_vars_orSplit3 (fresh : ℕ → W) (j : ℕ) (c : Clause W) :
    (Clause.orSplit3 fresh j c).vars.length = c.length + 6 * (c.length - 3) := by
  cases c with
  | nil => rfl
  | cons carry rest => exact Clause.length_vars_orChainAux fresh j carry rest

/-! ### Formulas -/

/-- Split every clause of a formula into OR gates, renaming its variables into the left summand and
naming the gate variables of clause `i` by `(i, j)`. -/
def CNF.toExact3CNF (φ : CNF V) : CNF (V ⊕ (ℕ × ℕ)) :=
  φ.zipIdx.flatMap fun x =>
    Clause.orSplit3 (fun j => Sum.inr (x.2, j)) 0 (x.1.relabel Sum.inl)

/-- Every clause of `CNF.toExact3CNF φ` has at most three literals. -/
theorem CNF.length_le_three_of_mem_toExact3CNF {φ : CNF V} {c : Clause (V ⊕ (ℕ × ℕ))}
    (hc : c ∈ φ.toExact3CNF) : c.length ≤ 3 :=
  (List.mem_flatMap.1 hc).elim fun _ h => Clause.length_le_three_of_mem_orSplit3 _ _ _ _ h.2

private theorem CNF.mem_zipIdx_iff_mem {φ : CNF V} {c : Clause V} :
    (∃ i, (c, i) ∈ φ.zipIdx) ↔ c ∈ φ := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 φ]
  simp only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right]

private theorem Clause.eval_take_relabel_inl (τ : V ⊕ (ℕ × ℕ) → Bool) (c : Clause V) (n : ℕ) :
    Clause.eval τ ((c.relabel Sum.inl).take n) = Clause.eval (τ ∘ Sum.inl) (c.take n) := by
  rw [Clause.relabel, ← List.map_take, ← Clause.relabel, Clause.eval_relabel]

/-- An assignment satisfies `CNF.toExact3CNF φ` exactly when its restriction satisfies `φ` and
every gate `(i, k)` of clause `c = φ[i]` has the value of the first `k + 2` literals of `c`. -/
theorem CNF.eval_toExact3CNF_iff (φ : CNF V) (τ : V ⊕ (ℕ × ℕ) → Bool) :
    φ.toExact3CNF.eval τ = true ↔
      φ.eval (τ ∘ Sum.inl) = true ∧
        ∀ c i, (c, i) ∈ φ.zipIdx → ∀ k < c.length - 3,
          τ (.inr (i, k)) = Clause.eval (τ ∘ Sum.inl) (c.take (k + 2)) := by
  rw [CNF.toExact3CNF, CNF.eval_flatMap_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [Clause.eval_orSplit3_iff, Clause.eval_relabel, Clause.length_relabel,
    Clause.eval_take_relabel_inl, Nat.zero_add, Prod.forall, ← CNF.mem_zipIdx_iff_mem]
  grind

/-- The variables of `CNF.toExact3CNF φ`: the variables of `φ`, and gate variables `(i, k)` with
`k < c.length - 3` for the clause `c = φ[i]`. -/
theorem CNF.mem_vars_toExact3CNF {φ : CNF V} {x : V ⊕ (ℕ × ℕ)} (hx : x ∈ φ.toExact3CNF.vars) :
    (∃ v ∈ φ.vars, x = .inl v) ∨
      ∃ c i k, (c, i) ∈ φ.zipIdx ∧ k < c.length - 3 ∧ x = .inr (i, k) := by
  obtain ⟨e, he, b, hb⟩ := CNF.mem_vars.1 hx
  obtain ⟨⟨c, i⟩, hci, he⟩ := List.mem_flatMap.1 he
  rcases Clause.mem_vars_orSplit3 _ _ _ (CNF.mem_vars.2 ⟨e, he, b, hb⟩) with ⟨_, hb'⟩ | ⟨k, hk, rfl⟩
  · obtain ⟨⟨v, b''⟩, hv, hvx⟩ := List.mem_map.1 hb'
    exact .inl ⟨v, CNF.mem_vars.2 ⟨c, List.fst_mem_of_mem_zipIdx hci, b'', hv⟩,
      (Prod.mk.inj hvx).1.symm⟩
  · exact .inr ⟨c, i, k, hci, Clause.length_relabel .. ▸ hk, by simp⟩

/-- Every variable of `φ` is a variable of `CNF.toExact3CNF φ`. -/
theorem CNF.inl_mem_vars_toExact3CNF {φ : CNF V} {v : V} (hv : v ∈ φ.vars) :
    (Sum.inl v : V ⊕ (ℕ × ℕ)) ∈ φ.toExact3CNF.vars := by
  obtain ⟨c, hc, b, hb⟩ := CNF.mem_vars.1 hv
  obtain ⟨i, hci⟩ := CNF.mem_zipIdx_iff_mem.2 hc
  obtain ⟨e, he, s, hs⟩ := CNF.mem_vars.1 <| Clause.mem_vars_orSplit3_of_mem
    (fun j => Sum.inr (i, j)) 0 (c := c.relabel Sum.inl) (List.mem_map.2 ⟨(v, b), hb, rfl⟩)
  exact CNF.mem_vars.2 ⟨e, List.mem_flatMap.2 ⟨(c, i), hci, he⟩, s, hs⟩

/-- **Splitting into OR gates preserves the number of satisfying assignments**
[OpenAI2026ETH, §2.8]: every satisfying assignment of `φ` has exactly one extension to the gate
variables satisfying `CNF.toExact3CNF φ`. This holds for every formula, including empty formulas,
empty clauses and repeated literals. -/
theorem CNF.modelCount_toExact3CNF [DecidableEq V] (φ : CNF V) :
    φ.toExact3CNF.modelCount = φ.modelCount := by
  refine (CNF.modelCount_eq_card_filter (fun (τ : V ⊕ (ℕ × ℕ) → Bool) (v : φ.vars.toFinset) =>
      τ (.inl v)) (fun ρ => φ.eval (φ.extendAssignment ρ) = true)
    (fun σ τ hσ hτ => ?_) fun ρ => ?_).trans rfl
  · rw [CNF.eval_toExact3CNF_iff] at hσ hτ
    refine ⟨fun he x hx => ?_, fun he => funext fun v =>
      he _ (CNF.inl_mem_vars_toExact3CNF (List.mem_toFinset.1 v.property))⟩
    rcases CNF.mem_vars_toExact3CNF hx with ⟨v, hv, rfl⟩ | ⟨c, i, k, hci, hk, rfl⟩
    · exact congrFun he ⟨v, List.mem_toFinset.2 hv⟩
    · rw [hσ.2 c i hci k hk, hτ.2 c i hci k hk]
      simpa using CNF.eval_congr (φ := [c.take (k + 2)]) fun v hv =>
        (CNF.mem_vars.1 hv).elim fun _ ⟨he', b, hb⟩ => congrFun he ⟨v, List.mem_toFinset.2 <|
          CNF.mem_vars.2 ⟨c, List.fst_mem_of_mem_zipIdx hci, b,
            List.mem_of_mem_take (List.mem_singleton.1 he' ▸ hb)⟩⟩
  · refine ⟨fun hρ => ⟨Sum.elim (φ.extendAssignment ρ)
        fun x => Clause.eval (φ.extendAssignment ρ) ((φ.getD x.1 []).take (x.2 + 2)),
        (CNF.eval_toExact3CNF_iff ..).2 ⟨hρ, fun c i hci k _ => by
          simp [List.getD_eq_getElem?_getD, List.mem_zipIdx_iff_getElem?.1 hci]⟩,
        funext fun v => CNF.extendAssignment_of_mem _ (List.mem_toFinset.1 v.property)⟩, ?_⟩
    rintro ⟨σ, hσ, rfl⟩
    exact (CNF.eval_extendAssignment_restrict φ _).trans ((CNF.eval_toExact3CNF_iff ..).1 hσ).1

/-- Splitting into OR gates preserves satisfiability. -/
theorem CNF.satisfiable_toExact3CNF (φ : CNF V) :
    φ.toExact3CNF.Satisfiable ↔ φ.Satisfiable := by
  classical
  rw [← CNF.modelCount_pos_iff, ← CNF.modelCount_pos_iff, CNF.modelCount_toExact3CNF]

/-- The number of clauses after splitting: `3 (w - 3) + 1` for a clause of width `w`. -/
theorem CNF.length_toExact3CNF (φ : CNF V) :
    φ.toExact3CNF.length = (φ.map fun c => 3 * (c.length - 3) + 1).sum := by
  rw [CNF.toExact3CNF, List.length_flatMap]
  conv_rhs => rw [← List.zipIdx_map_fst 0 φ, List.map_map]
  simp only [Function.comp_def, Clause.length_orSplit3, Clause.length_relabel]

private theorem CNF.length_vars_flatMap {ι : Type*} (l : List ι) (g : ι → CNF W) :
    (CNF.vars (l.flatMap g)).length = (l.map fun a => (g a).vars.length).sum := by
  simp [CNF.length_vars, List.flatMap_def, List.sum_flatten, Function.comp_def]

/-- The number of literal occurrences after splitting: `w + 6 (w - 3)` for a clause of width
`w`. -/
theorem CNF.length_vars_toExact3CNF (φ : CNF V) :
    φ.toExact3CNF.vars.length = (φ.map fun c => c.length + 6 * (c.length - 3)).sum := by
  rw [CNF.toExact3CNF, CNF.length_vars_flatMap]
  conv_rhs => rw [← List.zipIdx_map_fst 0 φ, List.map_map]
  simp only [Function.comp_def, Clause.length_vars_orSplit3, Clause.length_relabel]

/-- Splitting at most multiplies the number of literal occurrences by seven. -/
theorem CNF.length_vars_toExact3CNF_le (φ : CNF V) :
    φ.toExact3CNF.vars.length ≤ 7 * φ.vars.length := by
  rw [CNF.length_vars_toExact3CNF, CNF.length_vars, ← List.sum_map_mul_left]
  exact List.sum_le_sum fun c _ => by omega

/-- Splitting keeps every literal occurrence. -/
theorem CNF.length_vars_le_length_vars_toExact3CNF (φ : CNF V) :
    φ.vars.length ≤ φ.toExact3CNF.vars.length := by
  rw [CNF.length_vars_toExact3CNF, CNF.length_vars]
  exact List.sum_le_sum fun c _ => by omega

end Cslib.Logic.PL
