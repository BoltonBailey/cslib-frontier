/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Computability.Primrec.Basic

/-!
# Syntax and Denumerable Encoding of the Imperative Language IMP

This module defines the abstract syntax of the minimal imperative programming language `IMP`
(arithmetic expressions `AExp`, Boolean expressions `BExp`, and statements `Stmt` with assignment,
sequential composition, conditional, and `while` loops), equips each syntactic sort with a
canonical bijective Gödel numbering (`Denumerable`), and proves primitive recursiveness of all
syntax constructors.

## Main definitions

* `Cslib.Languages.Imp.AExp`, `BExp`, `Stmt`: abstract syntax of `IMP`.
* `Cslib.Languages.Imp.Stmt.noop`: no-op statement (`x₀ := x₀`).
* `Cslib.Languages.Imp.encodeAExp`, `encodeBExp`, `encodeStmt` and their inverses
  `decodeAExp`, `decodeBExp`, `decodeStmt`, yielding `Denumerable` instances.

## Main results

* `Cslib.Languages.Imp.decodeStmt_encodeStmt`, `encodeStmt_decodeStmt`: exact bijection.
* `Cslib.Languages.Imp.primrec_aexp_*`, `primrec_bexp_*`, `primrec_stmt_*`: primitive
  recursiveness of all syntactic constructors.
-/

public section

open Encodable Denumerable

namespace Cslib.Languages.Imp

/-! ### Syntax of the target language IMP -/

/-- Arithmetic expressions of `IMP`: `0`, `1`, variables, and binary `+`, `-`, `*`,
`/`. -/
inductive AExp : Type
  /-- The integer literal `0`. -/
  | zero
  /-- Variable `x_v`. -/
  | var (v : ℕ)
  /-- The integer literal `1`. -/
  | one
  /-- Addition `e₁ + e₂`. -/
  | add (e₁ e₂ : AExp)
  /-- Subtraction `e₁ - e₂`. -/
  | sub (e₁ e₂ : AExp)
  /-- Multiplication `e₁ * e₂`. -/
  | mul (e₁ e₂ : AExp)
  /-- Integer division `e₁ / e₂`. -/
  | div (e₁ e₂ : AExp)
  deriving DecidableEq, Repr

/-- Boolean expressions of `IMP`: `true`, `false`, `!b`, `b₁ ∧ b₂`, `e₁ < e₂`,
`e₁ = e₂`. -/
inductive BExp : Type
  /-- Boolean literal `true`. -/
  | tt
  /-- Boolean literal `false`. -/
  | ff
  /-- Logical negation `!b`. -/
  | not (b : BExp)
  /-- Logical conjunction `b₁ ∧ b₂`. -/
  | and (b₁ b₂ : BExp)
  /-- Strict integer comparison `e₁ < e₂`. -/
  | lt (e₁ e₂ : AExp)
  /-- Integer equality `e₁ = e₂`. -/
  | eq (e₁ e₂ : AExp)
  deriving DecidableEq, Repr

/-- Imperative statements of `IMP`: assignment, sequential composition, one-branch
conditional `if b then s`, and `while b do s`. Every operator has arity at most `2`. -/
inductive Stmt : Type
  /-- Variable assignment `v := e`. -/
  | assign (v : ℕ) (e : AExp)
  /-- Sequential composition `s₁; s₂`. -/
  | seq (s₁ s₂ : Stmt)
  /-- Conditional `if b then s`. -/
  | ifThen (b : BExp) (s : Stmt)
  /-- Loop `while b do s`. -/
  | whileDo (b : BExp) (s : Stmt)
  deriving DecidableEq, Repr

/-- A no-op statement in `IMP` (`x₀ := x₀`). -/
@[expose]
def Stmt.noop : Stmt :=
  .assign 0 (.var 0)

/-! ### Exact denumerable encodings of IMP syntax -/

/-- Canonical bijection `AExp → ℕ`. -/
@[expose]
def encodeAExp : AExp → ℕ
  | .zero => 0
  | .one => 1
  | .var v => 5 * v + 2
  | .add e₁ e₂ => 5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 3
  | .sub e₁ e₂ => 5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 4
  | .mul e₁ e₂ => 5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 5
  | .div e₁ e₂ => 5 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 6

/-- Inverse of `encodeAExp`. -/
@[expose]
def decodeAExp : ℕ → AExp
  | 0 => .zero
  | 1 => .one
  | n + 2 =>
    let q := n / 5
    have hq : q < n + 2 := by omega
    have _h1 : q.unpair.1 < n + 2 := lt_of_le_of_lt q.unpair_left_le hq
    have _h2 : q.unpair.2 < n + 2 := lt_of_le_of_lt q.unpair_right_le hq
    match n % 5 with
    | 0 => .var q
    | 1 => .add (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)
    | 2 => .sub (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)
    | 3 => .mul (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)
    | _ => .div (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)

/-- `decodeAExp` is a left inverse of `encodeAExp`. -/
theorem decodeAExp_encodeAExp (e : AExp) : decodeAExp (encodeAExp e) = e := by
  induction e with
  | zero | one => simp [encodeAExp, decodeAExp]
  | var v =>
    change decodeAExp (5 * v + 2) = .var v
    simp [decodeAExp, Nat.mul_div_right _ (by decide : 0 < 5), Nat.mul_mod_right]
  | add _ _ ih₁ ih₂ =>
    change decodeAExp ((5 * _ + 1) + 2) = _
    simp [decodeAExp, Nat.mul_add_div, ih₁, ih₂]
  | sub _ _ ih₁ ih₂ =>
    change decodeAExp ((5 * _ + 2) + 2) = _
    simp [decodeAExp, Nat.mul_add_div, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ =>
    change decodeAExp ((5 * _ + 3) + 2) = _
    simp [decodeAExp, Nat.mul_add_div, ih₁, ih₂]
  | div _ _ ih₁ ih₂ =>
    change decodeAExp ((5 * _ + 4) + 2) = _
    simp [decodeAExp, Nat.mul_add_div, ih₁, ih₂]

/-- `decodeAExp` is a right inverse of `encodeAExp`. -/
theorem encodeAExp_decodeAExp (n : ℕ) : encodeAExp (decodeAExp n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [decodeAExp, encodeAExp]
    | m + 2 =>
      let q := m / 5
      have hq : q < m + 2 := by omega
      have ih1 := ih q.unpair.1 (lt_of_le_of_lt q.unpair_left_le hq)
      have ih2 := ih q.unpair.2 (lt_of_le_of_lt q.unpair_right_le hq)
      unfold decodeAExp
      have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
      have hdiv : 5 * q + m % 5 = m := by omega
      generalize m % 5 = r at hlt hdiv
      match r with
      | 0 => simp [encodeAExp]; omega
      | 1 | 2 | 3 | 4 => simp [encodeAExp, ih1, ih2, q]; omega
      | _ + 5 => omega

/-- Denumerable (and hence primitive-codable) instance for `AExp`. -/
instance instDenumerableAExp : Denumerable AExp :=
  Denumerable.mk'
    { toFun := encodeAExp
      invFun := decodeAExp
      left_inv := decodeAExp_encodeAExp
      right_inv := encodeAExp_decodeAExp }

/-- Canonical bijection `BExp → ℕ`. -/
@[expose]
def encodeBExp : BExp → ℕ
  | .tt => 0
  | .ff => 1
  | .not b => 4 * encodeBExp b + 2
  | .and b₁ b₂ => 4 * Nat.pair (encodeBExp b₁) (encodeBExp b₂) + 3
  | .lt e₁ e₂ => 4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 4
  | .eq e₁ e₂ => 4 * Nat.pair (encodeAExp e₁) (encodeAExp e₂) + 5

/-- Inverse of `encodeBExp`. -/
@[expose]
def decodeBExp : ℕ → BExp
  | 0 => .tt
  | 1 => .ff
  | n + 2 =>
    let q := n / 4
    have hq : q < n + 2 := by omega
    have _h1 : q.unpair.1 < n + 2 := lt_of_le_of_lt q.unpair_left_le hq
    have _h2 : q.unpair.2 < n + 2 := lt_of_le_of_lt q.unpair_right_le hq
    match n % 4 with
    | 0 => .not (decodeBExp q)
    | 1 => .and (decodeBExp q.unpair.1) (decodeBExp q.unpair.2)
    | 2 => .lt (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)
    | _ => .eq (decodeAExp q.unpair.1) (decodeAExp q.unpair.2)

/-- `decodeBExp` is a left inverse of `encodeBExp`. -/
theorem decodeBExp_encodeBExp (b : BExp) : decodeBExp (encodeBExp b) = b := by
  induction b with
  | tt | ff => simp [encodeBExp, decodeBExp]
  | not _ ih =>
    change decodeBExp (4 * _ + 2) = _
    simp [decodeBExp, Nat.mul_div_right _ (by decide : 0 < 4), Nat.mul_mod_right, ih]
  | and _ _ ih₁ ih₂ =>
    change decodeBExp ((4 * _ + 1) + 2) = _
    simp [decodeBExp, Nat.mul_add_div, ih₁, ih₂]
  | lt _ _ =>
    change decodeBExp ((4 * _ + 2) + 2) = _
    simp [decodeBExp, Nat.mul_add_div, decodeAExp_encodeAExp]
  | eq _ _ =>
    change decodeBExp ((4 * _ + 3) + 2) = _
    simp [decodeBExp, Nat.mul_add_div, decodeAExp_encodeAExp]

/-- `decodeBExp` is a right inverse of `encodeBExp`. -/
theorem encodeBExp_decodeBExp (n : ℕ) : encodeBExp (decodeBExp n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [decodeBExp, encodeBExp]
    | m + 2 =>
      let q := m / 4
      have hq : q < m + 2 := by omega
      have ihq := ih q hq
      have ih1 := ih q.unpair.1 (lt_of_le_of_lt q.unpair_left_le hq)
      have ih2 := ih q.unpair.2 (lt_of_le_of_lt q.unpair_right_le hq)
      unfold decodeBExp
      have hlt : m % 4 < 4 := Nat.mod_lt m (by decide)
      have hdiv : 4 * q + m % 4 = m := by omega
      generalize m % 4 = r at hlt hdiv
      match r with
      | 0 => simp [encodeBExp, ihq, q]; omega
      | 1 => simp [encodeBExp, ih1, ih2, q]; omega
      | 2 | 3 => simp [encodeBExp, encodeAExp_decodeAExp]; omega
      | _ + 4 => omega

/-- Denumerable (and hence primitive-codable) instance for `BExp`. -/
instance instDenumerableBExp : Denumerable BExp :=
  Denumerable.mk'
    { toFun := encodeBExp
      invFun := decodeBExp
      left_inv := decodeBExp_encodeBExp
      right_inv := encodeBExp_decodeBExp }

/-- Canonical bijection `Stmt → ℕ`. -/
@[expose]
def encodeStmt : Stmt → ℕ
  | .assign v e => 4 * Nat.pair v (encodeAExp e)
  | .seq s₁ s₂ => 4 * Nat.pair (encodeStmt s₁) (encodeStmt s₂) + 1
  | .ifThen b s => 4 * Nat.pair (encodeBExp b) (encodeStmt s) + 2
  | .whileDo b s => 4 * Nat.pair (encodeBExp b) (encodeStmt s) + 3

/-- Inverse of `encodeStmt`. -/
@[expose]
def decodeStmt (n : ℕ) : Stmt :=
  let q := n / 4
  match h : n % 4 with
  | 0 => .assign q.unpair.1 (decodeAExp q.unpair.2)
  | 1 =>
    have hq : q < n := by omega
    have _h1 : q.unpair.1 < n := lt_of_le_of_lt q.unpair_left_le hq
    have _h2 : q.unpair.2 < n := lt_of_le_of_lt q.unpair_right_le hq
    .seq (decodeStmt q.unpair.1) (decodeStmt q.unpair.2)
  | 2 =>
    have hq : q < n := by omega
    have _h2 : q.unpair.2 < n := lt_of_le_of_lt q.unpair_right_le hq
    .ifThen (decodeBExp q.unpair.1) (decodeStmt q.unpair.2)
  | _ + 3 =>
    have hq : q < n := by omega
    have _h2 : q.unpair.2 < n := lt_of_le_of_lt q.unpair_right_le hq
    .whileDo (decodeBExp q.unpair.1) (decodeStmt q.unpair.2)

/-- `decodeStmt` is a left inverse of `encodeStmt`. -/
theorem decodeStmt_encodeStmt (s : Stmt) : decodeStmt (encodeStmt s) = s := by
  induction s with
  | assign _ _ =>
    rw [encodeStmt, decodeStmt]
    split <;> first
      | (simp [Nat.mul_div_right _ (by decide : 0 < 4), decodeAExp_encodeAExp]; done)
      | omega
  | seq _ _ ih₁ ih₂ =>
    rw [encodeStmt, decodeStmt]
    split <;> first | (simp [Nat.mul_add_div, ih₁, ih₂]; done) | omega
  | ifThen _ _ ih =>
    rw [encodeStmt, decodeStmt]
    split <;> first | (simp [Nat.mul_add_div, decodeBExp_encodeBExp, ih]; done) | omega
  | whileDo _ _ ih =>
    rw [encodeStmt, decodeStmt]
    split <;> first | (simp [Nat.mul_add_div, decodeBExp_encodeBExp, ih]; done) | omega

/-- `decodeStmt` is a right inverse of `encodeStmt`. -/
theorem encodeStmt_decodeStmt (n : ℕ) : encodeStmt (decodeStmt n) = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
    unfold decodeStmt
    split
    · simp only [encodeStmt, encodeAExp_decodeAExp, Nat.pair_unpair]; omega
    · have hq : n / 4 < n := by omega
      have ih1 := ih (n / 4).unpair.1 (lt_of_le_of_lt (n / 4).unpair_left_le hq)
      have ih2 := ih (n / 4).unpair.2 (lt_of_le_of_lt (n / 4).unpair_right_le hq)
      simp only [encodeStmt, ih1, ih2, Nat.pair_unpair]; omega
    · have hq : n / 4 < n := by omega
      have ih2 := ih (n / 4).unpair.2 (lt_of_le_of_lt (n / 4).unpair_right_le hq)
      simp only [encodeStmt, encodeBExp_decodeBExp, ih2, Nat.pair_unpair]; omega
    · have hq : n / 4 < n := by omega
      have ih2 := ih (n / 4).unpair.2 (lt_of_le_of_lt (n / 4).unpair_right_le hq)
      simp only [encodeStmt, encodeBExp_decodeBExp, ih2, Nat.pair_unpair]; omega

/-- Denumerable (and hence primitive-codable) instance for `Stmt`. -/
instance instDenumerableStmt : Denumerable Stmt :=
  Denumerable.mk'
    { toFun := encodeStmt
      invFun := decodeStmt
      left_inv := decodeStmt_encodeStmt
      right_inv := encodeStmt_decodeStmt }

private theorem primrec₂_of_encode {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Denumerable γ] (f : α → β → γ) (m r : ℕ)
    (h : ∀ a b, encode (f a b) = m * Nat.pair (encode a) (encode b) + r) :
    Primrec₂ f := by
  refine ((Primrec.ofNat (α := γ)).comp
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.const m)
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
          (Primrec.encode.comp Primrec.snd)))
      (Primrec.const r))).of_eq fun p ↦ ?_
  rw [← h p.1 p.2, Denumerable.ofNat_encode]

/-- Primitive recursiveness of `AExp.var`. -/
theorem primrec_aexp_var : Primrec AExp.var := by
  refine (Primrec.ofNat (α := AExp)).comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 5) Primrec.id)
      (Primrec.const 2)) |>.of_eq fun v ↦ ?_
  exact decodeAExp_encodeAExp (.var v)

/-- Primitive recursiveness of `AExp.add`. -/
theorem primrec_aexp_add : Primrec₂ AExp.add :=
  primrec₂_of_encode _ 5 3 fun _ _ ↦ rfl

/-- Primitive recursiveness of `AExp.sub`. -/
theorem primrec_aexp_sub : Primrec₂ AExp.sub :=
  primrec₂_of_encode _ 5 4 fun _ _ ↦ rfl

/-- Primitive recursiveness of `AExp.mul`. -/
theorem primrec_aexp_mul : Primrec₂ AExp.mul :=
  primrec₂_of_encode _ 5 5 fun _ _ ↦ rfl

/-- Primitive recursiveness of `AExp.div`. -/
theorem primrec_aexp_div : Primrec₂ AExp.div :=
  primrec₂_of_encode _ 5 6 fun _ _ ↦ rfl

/-- Primitive recursiveness of `BExp.not`. -/
theorem primrec_bexp_not : Primrec BExp.not := by
  refine ((Primrec.ofNat (α := BExp)).comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)
      (Primrec.const 2))).of_eq fun b ↦ ?_
  exact decodeBExp_encodeBExp (.not b)

/-- Primitive recursiveness of `BExp.and`. -/
theorem primrec_bexp_and : Primrec₂ BExp.and :=
  primrec₂_of_encode _ 4 3 fun _ _ ↦ rfl

/-- Primitive recursiveness of `BExp.lt`. -/
theorem primrec_bexp_lt : Primrec₂ BExp.lt :=
  primrec₂_of_encode _ 4 4 fun _ _ ↦ rfl

/-- Primitive recursiveness of `BExp.eq`. -/
theorem primrec_bexp_eq : Primrec₂ BExp.eq :=
  primrec₂_of_encode _ 4 5 fun _ _ ↦ rfl

/-- Primitive recursiveness of `Stmt.assign`. -/
theorem primrec_stmt_assign : Primrec₂ Stmt.assign :=
  primrec₂_of_encode _ 4 0 fun _ _ ↦ (Nat.add_zero _).symm

/-- Primitive recursiveness of `Stmt.seq`. -/
theorem primrec_stmt_seq : Primrec₂ Stmt.seq :=
  primrec₂_of_encode _ 4 1 fun _ _ ↦ rfl

/-- Primitive recursiveness of `Stmt.ifThen`. -/
theorem primrec_stmt_ifThen : Primrec₂ Stmt.ifThen :=
  primrec₂_of_encode _ 4 2 fun _ _ ↦ rfl

/-- Primitive recursiveness of `Stmt.whileDo`. -/
theorem primrec_stmt_whileDo : Primrec₂ Stmt.whileDo :=
  primrec₂_of_encode _ 4 3 fun _ _ ↦ rfl

end Cslib.Languages.Imp
