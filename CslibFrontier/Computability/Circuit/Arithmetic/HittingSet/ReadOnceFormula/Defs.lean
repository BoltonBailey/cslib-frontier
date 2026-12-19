/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.Formula

/-!
# Core definitions for read-once arithmetic formulas

Defines the read-once predicate `Formula.IsReadOnce`, Horton–Strahler rank `Formula.svRank`,
syntactic partial derivative `Formula.deriv`, syntactic `0`-justification
`Formula.IsZeroJustified`, and bottom-up structural zero test `Formula.simplifyConst` /
`Formula.isZero` on `Formula (arithSignature F) n`, with constructor unfolding equations.

## Main definitions

* `Cslib.Circuits.Formula.IsReadOnce`: read-once decomposability predicate on arithmetic formulas.
* `Cslib.Circuits.Formula.svRank`: Horton–Strahler rank ignoring variable-free constant branches.
* `Cslib.Circuits.Formula.deriv`: syntactic partial derivative on arithmetic formulas.
* `Cslib.Circuits.Formula.IsZeroJustified`: syntactic `0`-justification predicate.
* `Cslib.Circuits.Formula.simplifyConst`, `Cslib.Circuits.Formula.isZero`: bottom-up structural
  constant evaluator and decidable zero test.
-/

open Finset MvPolynomial

public section

namespace Cslib.Circuits

/-! ### Read-once predicate -/

/-- A read-once arithmetic formula: an arithmetic formula whose addition and multiplication gates
both have pairwise disjoint variable supports
(`Formula.DecomposesOver (fun _ => True) fun i => {i}`). -/
abbrev Formula.IsReadOnce {F : Type*} {n : ℕ} (Φ : Formula (arithSignature F) n) : Prop :=
  Φ.DecomposesOver (fun _ => True) fun i => {i}

/-- Unfolding lemma for `Formula.IsReadOnce` on constant gates. -/
theorem Formula.isReadOnce_const {F : Type*} {n : ℕ} (c : F)
    (args : Fin 0 → Formula (arithSignature F) n) :
    (Formula.gate (ArithOp.const c) args).IsReadOnce :=
  ⟨fun _ a b hab => absurd (Subsingleton.elim a b) hab, fun a => a.elim0⟩

private theorem Formula.isReadOnce_gate₂_iff {F : Type*} {n : ℕ}
    (op : ArithOp F) (hop : (arithSignature F).Arity op = 2)
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) op hop Φ₁ Φ₂).IsReadOnce ↔
      Disjoint Φ₁.varSupport Φ₂.varSupport ∧ Φ₁.IsReadOnce ∧ Φ₂.IsReadOnce := by
  cases op with
  | const _ => cases hop
  | add | mul =>
    simp [Formula.gate₂, Formula.IsReadOnce, Formula.varSupport, Pairwise,
      Fin.forall_fin_two, disjoint_comm]

/-- Unfolding lemma for `Formula.IsReadOnce` on addition gates. -/
theorem Formula.isReadOnce_add_iff {F : Type*} {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .add rfl Φ₁ Φ₂).IsReadOnce ↔
      Disjoint Φ₁.varSupport Φ₂.varSupport ∧ Φ₁.IsReadOnce ∧ Φ₂.IsReadOnce :=
  Formula.isReadOnce_gate₂_iff .add rfl Φ₁ Φ₂

/-- Unfolding lemma for `Formula.IsReadOnce` on multiplication gates. -/
theorem Formula.isReadOnce_mul_iff {F : Type*} {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ Φ₂).IsReadOnce ↔
      Disjoint Φ₁.varSupport Φ₂.varSupport ∧ Φ₁.IsReadOnce ∧ Φ₂.IsReadOnce :=
  Formula.isReadOnce_gate₂_iff .mul rfl Φ₁ Φ₂

/-- Every read-once arithmetic formula is syntactically multilinear. -/
theorem Formula.IsReadOnce.isSyntacticallyMultilinear {F : Type*} {n : ℕ}
    {Φ : Formula (arithSignature F) n} (h : Φ.IsReadOnce) :
    Φ.IsSyntacticallyMultilinear := by
  induction Φ with
  | input _ => trivial
  | gate op args ih =>
    rcases h with ⟨hdisj, hargs⟩
    exact ⟨fun _ => hdisj trivial, fun a => ih a (hargs a)⟩

/-! ### Horton–Strahler rank -/

/-- Horton–Strahler rank on `Formula (arithSignature F) n`, ignoring variable-free constant
subtrees. -/
def Formula.svRank {F : Type*} {n : ℕ} : Formula (arithSignature F) n → ℕ
  | .input _ => 1
  | .gate (.const _) _ => 0
  | .gate .add args | .gate .mul args =>
    let Φ₁ := args 0
    let Φ₂ := args 1
    if Φ₁.varSupport = ∅ then Φ₂.svRank
    else if Φ₂.varSupport = ∅ then Φ₁.svRank
    else if Φ₁.svRank = Φ₂.svRank then Φ₁.svRank + 1
    else max Φ₁.svRank Φ₂.svRank

/-- Unfolding lemma for `Formula.svRank` on input leaves. -/
theorem Formula.svRank_input {F : Type*} {n : ℕ} (i : Fin n) :
    (Formula.input i : Formula (arithSignature F) n).svRank = 1 := by rfl

/-- Unfolding lemma for `Formula.svRank` on constant gates. -/
theorem Formula.svRank_const {F : Type*} {n : ℕ} (c : F)
    (args : Fin 0 → Formula (arithSignature F) n) :
    (Formula.gate (ArithOp.const c) args).svRank = 0 := by rfl

/-- Unfolding lemma for `Formula.svRank` on addition gates. -/
theorem Formula.svRank_add {F : Type*} {n : ℕ} (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .add rfl Φ₁ Φ₂).svRank =
      if Φ₁.varSupport = ∅ then Φ₂.svRank
      else if Φ₂.varSupport = ∅ then Φ₁.svRank
      else if Φ₁.svRank = Φ₂.svRank then Φ₁.svRank + 1
      else max Φ₁.svRank Φ₂.svRank := by rfl

/-- Unfolding lemma for `Formula.svRank` on multiplication gates. -/
theorem Formula.svRank_mul {F : Type*} {n : ℕ} (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ Φ₂).svRank =
      if Φ₁.varSupport = ∅ then Φ₂.svRank
      else if Φ₂.varSupport = ∅ then Φ₁.svRank
      else if Φ₁.svRank = Φ₂.svRank then Φ₁.svRank + 1
      else max Φ₁.svRank Φ₂.svRank := by rfl

/-! ### Syntactic partial derivative -/

/-- Syntactic partial derivative on `Formula (arithSignature F) n`. At binary gates, `IsReadOnce`
ensures `j` appears in at most one child's input support. -/
def Formula.deriv {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n) :
    Formula (arithSignature F) n → Formula (arithSignature F) n
  | .input i => Formula.gate (ArithOp.const (if j = i then 1 else 0)) Fin.elim0
  | .gate (.const _) _ => Formula.gate (ArithOp.const 0) Fin.elim0
  | .gate .add args =>
    if j ∈ (args 0).varSupport then (args 0).deriv j else (args 1).deriv j
  | .gate .mul args =>
    if j ∈ (args 0).varSupport then
      Formula.gate₂ (σ := arithSignature F) .mul rfl ((args 0).deriv j) (args 1)
    else if j ∈ (args 1).varSupport then
      Formula.gate₂ (σ := arithSignature F) .mul rfl (args 0) ((args 1).deriv j)
    else Formula.gate (ArithOp.const 0) Fin.elim0

/-- Unfolding lemma for `Formula.deriv` on input leaves. -/
theorem Formula.deriv_input {F : Type*} [Zero F] [One F] {n : ℕ} (j i : Fin n) :
    (Formula.input i : Formula (arithSignature F) n).deriv j =
      Formula.gate (ArithOp.const (if j = i then 1 else 0)) Fin.elim0 := by rfl

/-- Unfolding lemma for `Formula.deriv` on constant gates. -/
theorem Formula.deriv_const {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n) (c : F)
    (args : Fin 0 → Formula (arithSignature F) n) :
    (Formula.gate (ArithOp.const c) args).deriv j =
      Formula.gate (ArithOp.const 0) Fin.elim0 := by rfl

/-- Unfolding lemma for `Formula.deriv` on addition gates. -/
theorem Formula.deriv_add {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n)
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .add rfl Φ₁ Φ₂).deriv j =
      if j ∈ Φ₁.varSupport then Φ₁.deriv j else Φ₂.deriv j := by rfl

/-- Unfolding lemma for `Formula.deriv` on multiplication gates. -/
theorem Formula.deriv_mul {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n)
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ Φ₂).deriv j =
      if j ∈ Φ₁.varSupport then Formula.gate₂ (σ := arithSignature F) .mul rfl (Φ₁.deriv j) Φ₂
      else if j ∈ Φ₂.varSupport then Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ (Φ₂.deriv j)
      else Formula.gate (ArithOp.const 0) Fin.elim0 := by rfl

/-! ### Syntactic `0`-justification and structural constant evaluation -/

/-- Syntactic `0`-justification of an arithmetic formula: every multiplication gate has both
children evaluating to nonzero scalars at `0`. On formulas, this is strictly stronger than
semantic `0`-justification (e.g., `(const 2).mkMul (.input 0)` fails `IsZeroJustified`). -/
def Formula.IsZeroJustified {F : Type*} [CommSemiring F] {n : ℕ} :
    Formula (arithSignature F) n → Prop
  | .input _ => True
  | .gate (.const _) _ => True
  | .gate .add args => (args 0).IsZeroJustified ∧ (args 1).IsZeroJustified
  | .gate .mul args =>
    (args 0).arithPoly.eval 0 ≠ 0 ∧ (args 1).arithPoly.eval 0 ≠ 0 ∧
      (args 0).IsZeroJustified ∧ (args 1).IsZeroJustified

/-- Unfolding lemma for `Formula.IsZeroJustified` on input leaves. -/
theorem Formula.isZeroJustified_input {F : Type*} [CommSemiring F] {n : ℕ} (i : Fin n) :
    (Formula.input i : Formula (arithSignature F) n).IsZeroJustified := by trivial

/-- Unfolding lemma for `Formula.IsZeroJustified` on constant gates. -/
theorem Formula.isZeroJustified_const {F : Type*} [CommSemiring F] {n : ℕ} (c : F)
    (args : Fin 0 → Formula (arithSignature F) n) :
    (Formula.gate (ArithOp.const c) args).IsZeroJustified := by trivial

/-- Unfolding lemma for `Formula.IsZeroJustified` on addition gates. -/
theorem Formula.isZeroJustified_add_iff {F : Type*} [CommSemiring F] {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .add rfl Φ₁ Φ₂).IsZeroJustified ↔
      Φ₁.IsZeroJustified ∧ Φ₂.IsZeroJustified := by rfl

/-- Unfolding lemma for `Formula.IsZeroJustified` on multiplication gates. -/
theorem Formula.isZeroJustified_mul_iff {F : Type*} [CommSemiring F] {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ Φ₂).IsZeroJustified ↔
      Φ₁.arithPoly.eval 0 ≠ 0 ∧ Φ₂.arithPoly.eval 0 ≠ 0 ∧
        Φ₁.IsZeroJustified ∧ Φ₂.IsZeroJustified := by rfl

/-- Bottom-up structural constant evaluator on `Formula (arithSignature F) n`. -/
def Formula.simplifyConst {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ} :
    Formula (arithSignature F) n → Option F
  | .input _ => none
  | .gate (.const c) _ => some c
  | .gate .add args =>
    match (args 0).simplifyConst, (args 1).simplifyConst with
    | some c₁, some c₂ => some (c₁ + c₂)
    | _, _ => none
  | .gate .mul args =>
    let o₁ := (args 0).simplifyConst
    let o₂ := (args 1).simplifyConst
    if o₁ = some 0 ∨ o₂ = some 0 then some 0
    else match o₁, o₂ with
      | some c₁, some c₂ => some (c₁ * c₂)
      | _, _ => none

/-- Unfolding lemma for `Formula.simplifyConst` on input leaves. -/
theorem Formula.simplifyConst_input {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (i : Fin n) :
    (Formula.input i : Formula (arithSignature F) n).simplifyConst = none := by rfl

/-- Unfolding lemma for `Formula.simplifyConst` on constant gates. -/
theorem Formula.simplifyConst_const {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (c : F) (args : Fin 0 → Formula (arithSignature F) n) :
    (Formula.gate (ArithOp.const c) args).simplifyConst = some c := by rfl

/-- Unfolding lemma for `Formula.simplifyConst` on addition gates. -/
theorem Formula.simplifyConst_add {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .add rfl Φ₁ Φ₂).simplifyConst =
      match Φ₁.simplifyConst, Φ₂.simplifyConst with
      | some c₁, some c₂ => some (c₁ + c₂)
      | _, _ => none := by rfl

/-- Unfolding lemma for `Formula.simplifyConst` on multiplication gates. -/
theorem Formula.simplifyConst_mul {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ Φ₂).simplifyConst =
      if Φ₁.simplifyConst = some 0 ∨ Φ₂.simplifyConst = some 0 then some 0
      else match Φ₁.simplifyConst, Φ₂.simplifyConst with
        | some c₁, some c₂ => some (c₁ * c₂)
        | _, _ => none := by rfl

/-- Bottom-up decidable white-box identity test for read-once arithmetic formulas. -/
def Formula.isZero {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (Φ : Formula (arithSignature F) n) : Bool :=
  Φ.simplifyConst == some 0

/-- Unfolding lemma for `Formula.isZero`. -/
theorem Formula.isZero_eq {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (Φ : Formula (arithSignature F) n) :
    Φ.isZero = (Φ.simplifyConst == some 0) := by rfl

end Cslib.Circuits
