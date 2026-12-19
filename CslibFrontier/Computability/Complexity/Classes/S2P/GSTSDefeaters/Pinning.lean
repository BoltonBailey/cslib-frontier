/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.CNF.ModelCount

import CslibFrontier.Computability.Complexity.Problems.SAT.Units

/-!
# Prefix-SAT (`PSAT`) and Unit-Clause Prefix Pinning (`pinCNF`)

Defines prefix satisfiability (`PSAT`), its canonical encoding (`encPSAT`), and the
unit-clause-prefix self-reduction `pinCNF` used by the Gutfreund–Shaltiel–Ta-Shma deterministic and
randomized `SAT` / `PSAT` defeaters.

## Main definitions

* `Cslib.Complexity.PSAT`: prefix satisfiability, pairing a CNF formula with an assignment prefix
  for variables `0, 1, …, α.length - 1`.
* `Cslib.Complexity.encPSAT`: canonical encoding `encProd encCNF encBits` for `PSAT` instances.
* `Cslib.Complexity.pinCNF`: unit-clause-prefix self-reduction along `ψ.distinctVars`.

## Main results

* `Cslib.Complexity.length_encCNF_pinCNF_bounds`: two-sided length monotonicity of `pinCNF`.
* `Cslib.Complexity.pinCNF_mem_SAT_iff_or`: downward self-reducibility of `pinCNF`.
-/

public section

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

/-- Prefix satisfiability: pairs `(ψ, α)` admitting a satisfying assignment `σ` for `ψ` that
agrees with `α[i]` on each variable `i < α.length`. -/
@[expose] def PSAT : Set (CNF ℕ × List Bool) :=
  {p | ∃ σ : ℕ → Bool, (∀ i (hi : i < p.snd.length), σ i = p.snd[i]) ∧ p.fst.eval σ = true}

/-- Canonical encoding of a `PSAT` instance `(ψ, α)` as a framed formula encoding followed by the
raw Boolean prefix bits. -/
abbrev encPSAT : CNF ℕ × List Bool ↪ List Bool := encProd encCNF Turing.MultiTapeTM.encBits

/-- Unit-clause-prefix pinning: prepend unit clauses fixing the first
`min ψ.distinctVars.length α.length` distinct variables of `ψ` to the Boolean values in `α`. -/
@[expose] def pinCNF (ψ : CNF ℕ) (α : List Bool) : CNF ℕ :=
  (List.zip ψ.distinctVars α).map (fun l => [l]) ++ ψ

/-- Length monotonicity and quadratic upper bound for unit-clause-prefix pinning `pinCNF`:
every pinned formula has encoded length at least `(encCNF ψ).length` and at most
`L + L * (8 * L + 11)` where `L = (encCNF ψ).length`. -/
theorem length_encCNF_pinCNF_bounds (ψ : CNF ℕ) (α : List Bool) :
    (encCNF ψ).length ≤ (encCNF (pinCNF ψ α)).length ∧
      (encCNF (pinCNF ψ α)).length ≤
        (encCNF ψ).length + (encCNF ψ).length * (8 * (encCNF ψ).length + 11) := by
  have hmem : ∀ l ∈ List.zip ψ.distinctVars α, l.1 ∈ ψ.vars := fun l hl =>
    CNF.mem_distinctVars.mp (List.of_mem_zip hl).1
  have hunits : (encCNF (SAT.units (List.zip ψ.distinctVars α))).length ≤
      (List.zip ψ.distinctVars α).length * (8 * (encCNF ψ).length + 11) :=
    SAT.length_encCNF_units_le hmem
  have hdv : ψ.distinctVars.length ≤ (encCNF ψ).length :=
    CNF.length_distinctVars ψ ▸ ψ.numVars_le_length_vars.trans (SAT.length_vars_le ψ)
  have hzip_le : (List.zip ψ.distinctVars α).length ≤ (encCNF ψ).length := by
    rw [List.length_zip]
    exact (Nat.min_le_left _ _).trans hdv
  have happ : (encCNF (pinCNF ψ α)).length =
      (encCNF (SAT.units (List.zip ψ.distinctVars α))).length + (encCNF ψ).length :=
    SAT.length_encCNF_append (SAT.units (List.zip ψ.distinctVars α)) ψ
  have hmul : (List.zip ψ.distinctVars α).length * (8 * (encCNF ψ).length + 11) ≤
      (encCNF ψ).length * (8 * (encCNF ψ).length + 11) :=
    Nat.mul_le_mul_right _ hzip_le
  omega

private theorem zip_append_singleton {α β : Type*} (xs : List α) (ys : List β) (b : β) :
    List.zip xs (ys ++ [b]) =
      if h : ys.length < xs.length then List.zip xs ys ++ [(xs[ys.length], b)]
      else List.zip xs ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.cons_append, List.zip_cons_cons, List.length_cons, Nat.add_lt_add_iff_right]
      rw [ih ys]
      split_ifs with h <;> simp

private theorem eval_pinCNF_iff (σ : ℕ → Bool) (ψ : CNF ℕ) (α : List Bool) :
    (pinCNF ψ α).eval σ = true ↔
      (∀ l ∈ List.zip ψ.distinctVars α, σ l.1 = l.2) ∧ ψ.eval σ = true :=
  SAT.eval_units_append σ (List.zip ψ.distinctVars α) ψ

private theorem eval_pinCNF_append_bit {σ : ℕ → Bool} {ψ : CNF ℕ} {α : List Bool} {b : Bool}
    (hσ : (pinCNF ψ α).eval σ = true)
    (hb : ∀ hlt : α.length < ψ.distinctVars.length, σ ψ.distinctVars[α.length] = b) :
    (pinCNF ψ (α ++ [b])).eval σ = true := by
  rw [eval_pinCNF_iff] at hσ ⊢
  refine ⟨?_, hσ.2⟩
  rw [zip_append_singleton]
  split_ifs with hlt
  · intro l hl
    rcases List.mem_append.1 hl with hl | hl
    · exact hσ.1 l hl
    · rw [List.mem_singleton.1 hl]
      exact hb hlt
  · exact hσ.1

/-- Downward self-reducibility of `pinCNF`: pinning `α` is satisfiable if and only if extending
`α` by `false` or by `true` yields a satisfiable pinned formula. -/
theorem pinCNF_mem_SAT_iff_or (ψ : CNF ℕ) (α : List Bool) :
    pinCNF ψ α ∈ SAT ↔ pinCNF ψ (α ++ [false]) ∈ SAT ∨ pinCNF ψ (α ++ [true]) ∈ SAT := by
  constructor
  · rintro ⟨σ, hσ⟩
    by_cases hlt : α.length < ψ.distinctVars.length
    · cases hb : σ ψ.distinctVars[α.length]
      · exact Or.inl ⟨σ, eval_pinCNF_append_bit hσ (fun _ => hb)⟩
      · exact Or.inr ⟨σ, eval_pinCNF_append_bit hσ (fun _ => hb)⟩
    · exact Or.inl ⟨σ, eval_pinCNF_append_bit hσ (fun h => absurd h hlt)⟩
  · have hback : ∀ b : Bool, pinCNF ψ (α ++ [b]) ∈ SAT → pinCNF ψ α ∈ SAT := by
      rintro b ⟨σ, hσ⟩
      rw [eval_pinCNF_iff, zip_append_singleton] at hσ
      refine ⟨σ, (eval_pinCNF_iff σ ψ α).2 ⟨?_, hσ.2⟩⟩
      split_ifs at hσ with hlt
      · exact fun l hl => hσ.1 l (List.mem_append_left _ hl)
      · exact hσ.1
    exact fun h => h.elim (hback false) (hback true)

end Cslib.Complexity

end
