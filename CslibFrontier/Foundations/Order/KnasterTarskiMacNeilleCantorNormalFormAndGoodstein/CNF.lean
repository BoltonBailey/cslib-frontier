/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init

/-!
# Computable Syntactic Cantor Normal Form Trees below `ε_0`

Core syntactic ordinal trees `CNFOrd` in `Type`, their computable lexicographic order `cnfLt`,
decidable Cantor normal form predicate `IsCantorNormal`, subtype `NormalCNF`, ordinal arithmetic
operations (`omegaPow`, `cnfOfNat`, `cnfOmega`, `cnfAdd`, `cnfMul`), Hessenberg natural sum
`cnfNatAdd`, and the restricted strict order `CNFOrdLt`.

## Main definitions

* `Cslib.Order.KnasterTarskiAndGoodstein.CNFOrd`, `cnfDecEq`, `instDecidableEqCNFOrd`
* `Cslib.Order.KnasterTarskiAndGoodstein.cnfLt`, `isCantorNormalBool`, `IsCantorNormal`,
  `instDecidableIsCantorNormal`, `NormalCNF`
* `Cslib.Order.KnasterTarskiAndGoodstein.omegaPow`, `cnfOfNat`, `cnfOmega`, `cnfAdd`, `cnfMul`,
  `cnfNatAdd`, `CNFOrdLt`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Order.KnasterTarskiAndGoodstein

/-- Syntactic ordinal trees below `ε_0`: `zero` denotes `0` and `oadd e r` denotes `ω ^ e + r`. -/
inductive CNFOrd : Type
  | zero : CNFOrd
  | oadd : CNFOrd → CNFOrd → CNFOrd
  deriving Repr

/-- Computable exposed structural decidable equality on `CNFOrd`. -/
@[expose] def cnfDecEq : (a b : CNFOrd) → Decidable (a = b)
  | .zero, .zero => isTrue rfl
  | .zero, .oadd _ _ => isFalse (by intro h; cases h)
  | .oadd _ _, .zero => isFalse (by intro h; cases h)
  | .oadd e₁ r₁, .oadd e₂ r₂ =>
    match cnfDecEq e₁ e₂, cnfDecEq r₁ r₂ with
    | isTrue he, isTrue hr => isTrue (by subst he; subst hr; rfl)
    | isFalse he, _ => isFalse (by intro h; cases h; exact he rfl)
    | _, isFalse hr => isFalse (by intro h; cases h; exact hr rfl)

instance instDecidableEqCNFOrd : DecidableEq CNFOrd :=
  cnfDecEq

/-- Computable strict lexicographic order on `CNFOrd`. -/
@[expose] def cnfLt : CNFOrd → CNFOrd → Bool
  | _, .zero => false
  | .zero, .oadd _ _ => true
  | .oadd e₁ r₁, .oadd e₂ r₂ => if e₁ = e₂ then cnfLt r₁ r₂ else cnfLt e₁ e₂

/-- Computable Boolean Cantor normal form predicate (`ω^{e_1} + ⋯ + ω^{e_k}` with
`e_1 ≥ ⋯ ≥ e_k` and each `e_i` recursively normal). -/
@[expose] def isCantorNormalBool : CNFOrd → Bool
  | .zero => true
  | .oadd e .zero => isCantorNormalBool e
  | .oadd e₁ (.oadd e₂ r) =>
    !(cnfLt e₁ e₂) && isCantorNormalBool e₁ && isCantorNormalBool (.oadd e₂ r)

/-- Cantor normal form predicate `isCantorNormalBool x = true`. -/
@[expose] def IsCantorNormal (x : CNFOrd) : Prop :=
  isCantorNormalBool x = true

/-- Computable decidability of `IsCantorNormal`. -/
instance instDecidableIsCantorNormal (x : CNFOrd) : Decidable (IsCantorNormal x) :=
  inferInstanceAs (Decidable (isCantorNormalBool x = true))

/-- Subtype structure of Cantor normal form ordinals below `ε_0`. -/
@[ext]
structure NormalCNF : Type where
  /-- Underlying syntactic tree. -/
  val : CNFOrd
  /-- Cantor normal form certificate. -/
  normal : IsCantorNormal val
  deriving DecidableEq

/-- Base-`ω` exponentiation `ω ^ e = oadd e zero`. -/
@[expose] def omegaPow (e : CNFOrd) : CNFOrd :=
  .oadd e .zero

/-- Finite ordinal embedding `n ↦ ω ^ 0 + ⋯ + ω ^ 0` (`n` summands). -/
@[expose] def cnfOfNat : ℕ → CNFOrd
  | 0 => .zero
  | n + 1 => .oadd .zero (cnfOfNat n)

/-- First infinite ordinal `ω = ω ^ 1`. -/
@[expose] def cnfOmega : CNFOrd :=
  omegaPow (cnfOfNat 1)

/-- Computable non-commutative ordinal addition preserving `IsCantorNormal`. -/
@[expose] def cnfAdd : CNFOrd → CNFOrd → CNFOrd
  | .zero, b => b
  | a, .zero => a
  | .oadd e₁ r₁, .oadd e₂ r₂ =>
    if cnfLt e₁ e₂ then .oadd e₂ r₂ else .oadd e₁ (cnfAdd r₁ (.oadd e₂ r₂))

/-- Computable non-commutative ordinal multiplication preserving `IsCantorNormal`. -/
@[expose] def cnfMul : CNFOrd → CNFOrd → CNFOrd
  | .zero, _ => .zero
  | _, .zero => .zero
  | .oadd e₁ r₁, .oadd e₂ r₂ =>
    let head := if e₂ = .zero then .oadd e₁ r₁ else omegaPow (cnfAdd e₁ e₂)
    cnfAdd head (cnfMul (.oadd e₁ r₁) r₂)

/-- Computable Hessenberg (1906) commutative natural sum preserving `IsCantorNormal`. -/
@[expose] def cnfNatAdd : CNFOrd → CNFOrd → CNFOrd
  | .zero, b => b
  | .oadd e₁ r₁, b => merge e₁ r₁ (cnfNatAdd r₁) b
where
  /-- Structural merge helper for `cnfNatAdd`. -/
  merge (e₁ r₁ : CNFOrd) (addR₁ : CNFOrd → CNFOrd) : CNFOrd → CNFOrd
    | .zero => .oadd e₁ r₁
    | .oadd e₂ r₂ =>
      if cnfLt e₁ e₂ then .oadd e₂ (merge e₁ r₁ addR₁ r₂)
      else .oadd e₁ (addR₁ (.oadd e₂ r₂))

/-- Strict order relation restricted to Cantor normal form ordinals below `ε_0`. -/
@[expose] def CNFOrdLt (x y : CNFOrd) : Prop :=
  IsCantorNormal x ∧ IsCantorNormal y ∧ cnfLt x y = true

end Cslib.Order.KnasterTarskiAndGoodstein
