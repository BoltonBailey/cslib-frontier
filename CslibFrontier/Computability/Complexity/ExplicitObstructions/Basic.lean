/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
public import CslibFrontier.Computability.Circuit.Boolean.Synthesis
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Explicit Obstructions: Core Definitions

Core table validity, partial-function agreement, formula/circuit obstruction predicates, and
infinitely-often / almost-everywhere polynomial-time explicit obstruction classes following
[ChenJinWilliams2020].

## Main definitions

* `Cslib.Complexity.encObstruction`: canonical encoding of obstruction tables.
* `Cslib.Complexity.IsValidObstructionTable`, `Cslib.Complexity.AgreesWithTable`: partial-function
  validity and agreement predicates.
* `Cslib.Complexity.IsFormulaObstruction`, `Cslib.Complexity.IsCircuitObstruction`: refutation of
  all formulas / circuits within a size bound.
* `Cslib.Complexity.HasExplicitFormulaObstructionIO`,
  `Cslib.Complexity.HasExplicitFormulaObstructionAE`,
  `Cslib.Complexity.HasExplicitCircuitObstructionIO`,
  `Cslib.Complexity.HasExplicitCircuitObstructionAE`: polynomial-time explicit obstructions.

## References

* [L. Chen, C. Jin, R. R. Williams, *Sharp Threshold Results for Computational
  Complexity*][ChenJinWilliams2020]
-/

public section

namespace Cslib.Complexity

open BitString Circuits Circuits.Boolean Filter Turing.MultiTapeTM

/-- Canonical bit encoding of an obstruction table `List (List Bool × Bool)`: a concatenation of
framed (`delimit`) entries, each encoded as a framed raw input bitstring (`encBits`) followed by
its 1-bit output (`encBool`). -/
abbrev encObstruction : List (List Bool × Bool) ↪ List Bool :=
  encList (encProd encBits encBool)

/-- A table `T : List (List Bool × Bool)` is a valid partial-function table on `n`-bit inputs when
every entry has input width `n` and all listed inputs are pairwise distinct. -/
@[expose] def IsValidObstructionTable (n : ℕ) (T : List (List Bool × Bool)) : Prop :=
  (∀ p ∈ T, p.1.length = n) ∧ (T.map Prod.fst).Nodup

/-- Every valid obstruction table is consistent as a partial function. -/
theorem IsValidObstructionTable.consistent {n : ℕ} {T : List (List Bool × Bool)}
    (hT : IsValidObstructionTable n T) {x : List Bool} {b₁ b₂ : Bool}
    (h₁ : (x, b₁) ∈ T) (h₂ : (x, b₂) ∈ T) : b₁ = b₂ :=
  congrArg Prod.snd ((List.nodup_map_iff_inj_on (hT.2.of_map _)).mp hT.2 _ h₁ _ h₂ rfl)

/-- A Boolean function `f : BooleanFunction n` agrees with a table `T` if `f x = b` for every entry
`(List.ofFn x, b) ∈ T`. -/
@[expose] def AgreesWithTable {n : ℕ} (f : BooleanFunction n)
    (T : List (List Bool × Bool)) : Prop :=
  ∀ (x : BitString n) (b : Bool), (List.ofFn x, b) ∈ T → f x = b

/-- `T` is a De Morgan formula obstruction at input width `n` and leaf-size bound `S` when `T` is
a valid partial-function table and no `n`-bit Boolean function of formula leaf size `≤ S` agrees
with `T`. -/
@[expose] def IsFormulaObstruction (n S : ℕ) (T : List (List Bool × Bool)) : Prop :=
  IsValidObstructionTable n T ∧ ∀ f : BooleanFunction n, formulaSize f ≤ S → ¬ AgreesWithTable f T

/-- `T` is a Boolean circuit obstruction at input width `n` and gate-count bound `S` when `T` is
a valid partial-function table and no `n`-bit Boolean function of circuit complexity `≤ S` agrees
with `T`. -/
@[expose] def IsCircuitObstruction (n S : ℕ) (T : List (List Bool × Bool)) : Prop :=
  IsValidObstructionTable n T ∧
    ∀ f : BooleanFunction n, complexity interpretation (single f) ≤ S → ¬ AgreesWithTable f T

/-- Monotonicity of `IsFormulaObstruction` in the size bound. -/
theorem IsFormulaObstruction.mono {n S₁ S₂ : ℕ} {T : List (List Bool × Bool)}
    (h : IsFormulaObstruction n S₂ T) (hS : S₁ ≤ S₂) : IsFormulaObstruction n S₁ T :=
  ⟨h.1, fun f hf => h.2 f (hf.trans hS)⟩

/-- Monotonicity of `IsCircuitObstruction` in the size bound. -/
theorem IsCircuitObstruction.mono {n S₁ S₂ : ℕ} {T : List (List Bool × Bool)}
    (h : IsCircuitObstruction n S₂ T) (hS : S₁ ≤ S₂) : IsCircuitObstruction n S₁ T :=
  ⟨h.1, fun f hf => h.2 f (hf.trans hS)⟩

/-- An infinitely-often polynomial-time explicit obstruction against De Morgan formulas of leaf size
`S n` [ChenJinWilliams2020]. -/
@[expose] def HasExplicitFormulaObstructionIO (S : ℕ → ℕ) : Prop :=
  ∃ A : ℕ → List (List Bool × Bool),
    ComputableInPolyTime A encUnary encObstruction ∧
    ∃ᶠ n in atTop, IsFormulaObstruction n (S n) (A n)

/-- An almost-everywhere polynomial-time explicit obstruction against De Morgan formulas of leaf
size `S n` [ChenJinWilliams2020]. -/
@[expose] def HasExplicitFormulaObstructionAE (S : ℕ → ℕ) : Prop :=
  ∃ A : ℕ → List (List Bool × Bool),
    ComputableInPolyTime A encUnary encObstruction ∧
    ∀ᶠ n in atTop, IsFormulaObstruction n (S n) (A n)

/-- An infinitely-often polynomial-time explicit obstruction against Boolean circuits of gate count
`S n` [ChenJinWilliams2020]. -/
@[expose] def HasExplicitCircuitObstructionIO (S : ℕ → ℕ) : Prop :=
  ∃ A : ℕ → List (List Bool × Bool),
    ComputableInPolyTime A encUnary encObstruction ∧
    ∃ᶠ n in atTop, IsCircuitObstruction n (S n) (A n)

/-- An almost-everywhere polynomial-time explicit obstruction against Boolean circuits of gate count
`S n` [ChenJinWilliams2020]. -/
@[expose] def HasExplicitCircuitObstructionAE (S : ℕ → ℕ) : Prop :=
  ∃ A : ℕ → List (List Bool × Bool),
    ComputableInPolyTime A encUnary encObstruction ∧
    ∀ᶠ n in atTop, IsCircuitObstruction n (S n) (A n)

end Cslib.Complexity
