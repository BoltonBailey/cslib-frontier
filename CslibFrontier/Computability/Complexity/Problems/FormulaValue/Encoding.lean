/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Encoding.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Syntax.PrefixParser
import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import CslibFrontier.Tactic.EncLen

/-!
# Prefix-order encoding and specification of the Boolean formula value problem

This module defines monotone De Morgan Boolean formulas (`Cslib.Circuits.Formula.IsMonotone`,
`Cslib.Circuits.Formula.isMonotone`), prefix-order (Polish) tokenization and injective bit
encodings (`Cslib.Complexity.FormulaToken`, `Cslib.Circuits.Formula.tokens`,
`Cslib.Complexity.encFormulaToken`, `Cslib.Complexity.encFormula`,
`Cslib.Circuits.Boolean.encDeMorganFormula`), and the general and monotone Boolean formula value
problems (`Cslib.Complexity.FormulaValueInstance`, `Cslib.Complexity.encFormulaValue`,
`Cslib.Complexity.FormulaValue`, `Cslib.Complexity.MonotoneFormulaValue`), together with basic
token-stream length bounds (`Cslib.Complexity.FormulaValue.five_mul_length_le_encList`,
`Cslib.Complexity.FormulaValue.formula_tokens_pos`).

## Main definitions

* `Cslib.Circuits.Formula.IsMonotone`, `Cslib.Circuits.Formula.isMonotone`: negation-free De
  Morgan formulas.
* `Cslib.Complexity.FormulaToken`, `Cslib.Circuits.Formula.tokens`: prefix-order tokenization of
  De Morgan formulas.
* `Cslib.Complexity.encFormulaToken`, `Cslib.Complexity.encFormula`: injective prefix-token
  encoding of De Morgan formulas.
* `Cslib.Circuits.Boolean.encDeMorganFormula`: arity-prefixed encoding of De Morgan formulas
  pairing unary input width with `Cslib.Complexity.encFormula`.
* `Cslib.Complexity.FormulaValueInstance`, `Cslib.Complexity.encFormulaValue`: instances and
  general encoding of the formula value problem.
* `Cslib.Complexity.FormulaValue`: De Morgan formulas evaluating to `true`.
* `Cslib.Complexity.MonotoneFormulaValue`: negation-free De Morgan formulas evaluating to `true`.

## Main results

* `Cslib.Complexity.parseFuel_formula_tokens`, `Cslib.Complexity.formula_tokens_append_inj`,
  `Cslib.Complexity.formula_tokens_injective`: prefix-parser round-trip and injectivity.
* `Cslib.Complexity.FormulaValue.five_mul_length_le_encList`: lower bound on framed token-stream
  bit length.
* `Cslib.Complexity.FormulaValue.formula_tokens_pos`: every De Morgan formula has a nonempty
  prefix token stream.
-/

public section

open Cslib.Circuits Cslib.Circuits.Boolean

namespace Cslib.Circuits.Formula

/-! ### Monotone De Morgan formulas -/

/-- A De Morgan formula is *monotone* when it contains no negation (`.not`) gates. -/
@[expose] def IsMonotone {n : ℕ} : Formula Boolean.signature n → Prop
  | .input _ => True
  | .gate (.const _) _ => True
  | .gate .not _ => False
  | .gate .and args => (args 0).IsMonotone ∧ (args 1).IsMonotone
  | .gate .or args => (args 0).IsMonotone ∧ (args 1).IsMonotone

/-- Boolean decision procedure for `Formula.IsMonotone`. -/
@[expose] def isMonotone {n : ℕ} : Formula Boolean.signature n → Bool
  | .input _ => true
  | .gate (.const _) _ => true
  | .gate .not _ => false
  | .gate .and args => (args 0).isMonotone && (args 1).isMonotone
  | .gate .or args => (args 0).isMonotone && (args 1).isMonotone

@[simp] theorem isMonotone_input {n : ℕ} (i : Fin n) :
    (Formula.input i : Formula Boolean.signature n).isMonotone = true := rfl

@[simp] theorem isMonotone_const {n : ℕ} (b : Bool) :
    (Formula.const b : Formula Boolean.signature n).isMonotone = true := rfl

@[simp] theorem isMonotone_not {n : ℕ} (F : Formula Boolean.signature n) :
    F.not.isMonotone = false := rfl

@[simp] theorem isMonotone_and {n : ℕ} (F G : Formula Boolean.signature n) :
    (F.and G).isMonotone = (F.isMonotone && G.isMonotone) := rfl

@[simp] theorem isMonotone_or {n : ℕ} (F G : Formula Boolean.signature n) :
    (F.or G).isMonotone = (F.isMonotone && G.isMonotone) := rfl

@[simp] theorem IsMonotone_input {n : ℕ} (i : Fin n) :
    (Formula.input i : Formula Boolean.signature n).IsMonotone := trivial

@[simp] theorem IsMonotone_const {n : ℕ} (b : Bool) :
    (Formula.const b : Formula Boolean.signature n).IsMonotone := trivial

@[simp] theorem not_isMonotone_not {n : ℕ} (F : Formula Boolean.signature n) :
    ¬ F.not.IsMonotone := id

@[simp] theorem isMonotone_and_iff {n : ℕ} (F G : Formula Boolean.signature n) :
    (F.and G).IsMonotone ↔ F.IsMonotone ∧ G.IsMonotone := Iff.rfl

@[simp] theorem isMonotone_or_iff {n : ℕ} (F G : Formula Boolean.signature n) :
    (F.or G).IsMonotone ↔ F.IsMonotone ∧ G.IsMonotone := Iff.rfl

/-- `Formula.isMonotone` decides `Formula.IsMonotone`. -/
theorem isMonotone_eq_true_iff {n : ℕ} (F : Formula Boolean.signature n) :
    F.isMonotone = true ↔ F.IsMonotone := by
  induction F with
  | input _ => simp [IsMonotone, isMonotone]
  | gate op args ih => cases op <;> simp [IsMonotone, isMonotone, ih]

instance instDecidableIsMonotone {n : ℕ} (F : Formula Boolean.signature n) :
    Decidable F.IsMonotone :=
  decidable_of_iff (F.isMonotone = true) (isMonotone_eq_true_iff F)

end Cslib.Circuits.Formula

namespace Cslib.Complexity

open Cslib.Encoding Turing Turing.MultiTapeTM

/-! ### Prefix-order tokenization and encoding -/

/-- A token in the prefix (Polish) serialization of a De Morgan Boolean formula. -/
inductive FormulaToken where
  /-- An input variable leaf with its natural-number variable index. -/
  | input (index : ℕ)
  /-- A Boolean constant leaf. -/
  | const (value : Bool)
  /-- A unary negation gate. -/
  | not
  /-- A binary conjunction gate. -/
  | and
  /-- A binary disjunction gate. -/
  | or
  deriving DecidableEq, Inhabited

/-- The prefix-order token stream of a De Morgan Boolean formula. -/
@[expose] def _root_.Cslib.Circuits.Formula.tokens {n : ℕ} :
    Formula Boolean.signature n → List FormulaToken
  | .input i => [.input i.val]
  | .gate (.const b) _ => [.const b]
  | .gate .not args => .not :: (args 0).tokens
  | .gate .and args => .and :: ((args 0).tokens ++ (args 1).tokens)
  | .gate .or args => .or :: ((args 0).tokens ++ (args 1).tokens)

/-- Interpret a `FormulaToken` as a `Cslib.PrefixParser.Step` for `Formula Boolean.signature n`,
rejecting out-of-range variable indices. -/
@[expose] def FormulaToken.readToken (n : ℕ) :
    FormulaToken → Option (Cslib.PrefixParser.Step (Formula Boolean.signature n))
  | .input i => if h : i < n then some (.atom (.input ⟨i, h⟩)) else none
  | .const b => some (.atom (Formula.const b))
  | .not => some (.unary Formula.not)
  | .and => some (.binary Formula.and)
  | .or => some (.binary Formula.or)

/-- Every De Morgan Boolean formula has a nonempty prefix token stream. -/
theorem FormulaValue.formula_tokens_pos {n : ℕ} (F : Formula Boolean.signature n) :
    0 < F.tokens.length := by
  cases F with
  | input _ => simp [Formula.tokens]
  | gate op args => cases op <;> simp [Formula.tokens]

/-- Parsing a De Morgan formula's prefix tokens recovers the formula and leaves the suffix
untouched. -/
theorem parseFuel_formula_tokens {n : ℕ} (F : Formula Boolean.signature n)
    (rest : List FormulaToken) (fuel : ℕ) (hf : F.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel (FormulaToken.readToken n) fuel (F.tokens ++ rest) =
      some (F, rest) := by
  induction F generalizing fuel rest with
  | input i =>
    cases fuel with
    | zero => exact absurd hf (by simp [Formula.tokens])
    | succ fuel =>
      simp [Formula.tokens, Cslib.PrefixParser.parseFuel, FormulaToken.readToken, i.isLt]
  | gate op args ih =>
    cases fuel with
    | zero =>
      have := FormulaValue.formula_tokens_pos (.gate op args)
      omega
    | succ fuel =>
      cases op with
      | const b =>
        have hconst : Formula.const b =
            Formula.gate (σ := Boolean.signature) (Boolean.Op.const b) args :=
          congrArg (Formula.gate _) (funext fun j => Fin.elim0 j)
        simp [Formula.tokens, Cslib.PrefixParser.parseFuel, FormulaToken.readToken, hconst]
      | not =>
        simp only [Formula.tokens, List.length_cons] at hf
        simp only [Formula.tokens, List.cons_append, Cslib.PrefixParser.parseFuel,
          FormulaToken.readToken, ih 0 rest fuel (by omega), Bind.bind, Option.bind,
          Option.pure_def, (Formula.gate_not_eq args).symm]
      | and =>
        simp only [Formula.tokens, List.length_cons, List.length_append] at hf
        simp only [Formula.tokens, List.cons_append, List.append_assoc,
          Cslib.PrefixParser.parseFuel, FormulaToken.readToken,
          ih 0 ((args 1).tokens ++ rest) fuel (by omega), Bind.bind, Option.bind,
          ih 1 rest fuel (by omega), Option.pure_def, (Formula.gate_and_eq args).symm]
      | or =>
        simp only [Formula.tokens, List.length_cons, List.length_append] at hf
        simp only [Formula.tokens, List.cons_append, List.append_assoc,
          Cslib.PrefixParser.parseFuel, FormulaToken.readToken,
          ih 0 ((args 1).tokens ++ rest) fuel (by omega), Bind.bind, Option.bind,
          ih 1 rest fuel (by omega), Option.pure_def, (Formula.gate_or_eq args).symm]

/-- Prefix-order tokens uniquely determine the formula and any trailing suffix. -/
theorem formula_tokens_append_inj {n : ℕ} {F G : Formula Boolean.signature n}
    {r r' : List FormulaToken} (h : F.tokens ++ r = G.tokens ++ r') : F = G ∧ r = r' :=
  Cslib.PrefixParser.append_injective parseFuel_formula_tokens h

/-- Prefix-order tokenization of De Morgan formulas is injective. -/
theorem formula_tokens_injective {n : ℕ} :
    Function.Injective (Formula.tokens (n := n)) := fun _ _ h =>
  (formula_tokens_append_inj (r := []) (r' := []) (by simpa using h)).1

/-- Injective bit encoding of a single `FormulaToken`, carrying its arity in the first two bits
and variable indices in little-endian binary (`encNat`):
* bit 0 is `false` for arity-0 leaves (`.const b ↦ [false, false, b]`,
  `.input i ↦ false :: true :: encNat i`),
* bit 0 is `true` for internal gates (`.not ↦ [true, false]` of arity 1,
  `.and ↦ [true, true, false]` and `.or ↦ [true, true, true]` of arity 2). -/
@[expose] def encFormulaToken : FormulaToken ↪ List Bool :=
  ⟨fun
    | .const b => [false, false, b]
    | .input i => false :: true :: encNat i
    | .not => [true, false]
    | .and => [true, true, false]
    | .or => [true, true, true], by
    intro a b h
    cases a <;> cases b <;>
      simp only [List.cons.injEq, reduceCtorEq, Bool.false_eq_true,
        Bool.true_eq_false, false_and, and_false, true_and, and_true] at h <;>
      first | rfl | exact congrArg _ (encNat.injective h) | exact congrArg _ h⟩

/-- Prefix-token encoding of a De Morgan Boolean formula `F : Formula Boolean.signature n`:
the framed list (`encList encFormulaToken`) of its prefix-order tokens `F.tokens`. -/
@[expose] def encFormula {n : ℕ} : Formula Boolean.signature n ↪ List Bool :=
  ⟨fun F => encList encFormulaToken F.tokens,
    fun _ _ h => formula_tokens_injective ((encList encFormulaToken).injective h)⟩

theorem encFormula_apply {n : ℕ} (F : Formula Boolean.signature n) :
    encFormula F = encList encFormulaToken F.tokens := rfl

/-- Binary encoding of a De Morgan Boolean formula paired with its input width: `n` in unary
followed by the canonical prefix-token encoding `Cslib.Complexity.encFormula`. -/
abbrev _root_.Cslib.Circuits.Boolean.encDeMorganFormula :
    (Σ n, Formula Boolean.signature n) ↪ List Bool :=
  encSigma encUnary fun n => encFormula (n := n)

/-- Every framed `FormulaToken` occupies at least 5 bits, so
`5 * toks.length ≤ (encList encFormulaToken toks).length`. -/
theorem FormulaValue.five_mul_length_le_encList (toks : List FormulaToken) :
    5 * toks.length ≤ (encList encFormulaToken toks).length := by
  induction toks with
  | nil => simp
  | cons t ts ih =>
    have hfive : 5 ≤ (delimit (encFormulaToken t)).length := by
      cases t <;> simp [encFormulaToken, length_delimit]
    enc_len at hfive ⊢

/-! ### Problem definitions and shared encoding -/

/-- An instance of the Boolean formula value problem: an input arity, a De Morgan Boolean formula
of that arity, and a Boolean input assignment. -/
@[ext]
structure FormulaValueInstance where
  /-- The number of input variables. -/
  arity : ℕ
  /-- The De Morgan Boolean formula on `arity` variables. -/
  formula : Formula Boolean.signature arity
  /-- The input bit-string of length `arity`. -/
  input : BitString arity

/-- General encoding of `FormulaValueInstance`: the framed prefix-token encoding of the formula
(`encFormula`) followed by the raw input bits (`encBits`). Because the raw input word has length
`x.arity`, it determines the arity without an extra unary prefix. Both `FormulaValue` and
`MonotoneFormulaValue` use this encoding. -/
@[expose] def encFormulaValue : FormulaValueInstance ↪ List Bool :=
  ⟨fun x => encProd encFormula encBits (x.formula, List.ofFn x.input), by
    rintro ⟨n, F, v⟩ ⟨n', F', v'⟩ h
    simp only [Cslib.Encoding.encProd_apply, Cslib.Encoding.encBits_apply, id_eq] at h
    obtain ⟨hF, hv⟩ := delimit_append_inj h
    have hn : n = n' := by
      have hlen := congrArg List.length hv
      simpa only [List.length_ofFn] using hlen
    subst hn
    obtain rfl := List.ofFn_injective hv
    obtain rfl := encFormula.injective hF
    rfl⟩

theorem encFormulaValue_apply (x : FormulaValueInstance) :
    encFormulaValue x = delimit (encFormula x.formula) ++ List.ofFn x.input := rfl

/-- **The Boolean formula value problem**: De Morgan Boolean formulas paired with an input
assignment on which the formula evaluates to `true` [Lynch1977]. -/
@[expose] def FormulaValue : Set FormulaValueInstance :=
  {x | x.formula.eval Boolean.interpretation x.input = true}

/-- **The monotone Boolean formula value problem**, stated on the general `FormulaValueInstance`
type and `encFormulaValue` encoding: negation-free De Morgan formulas evaluating to `true`. -/
@[expose] def MonotoneFormulaValue : Set FormulaValueInstance :=
  {x ∈ FormulaValue | x.formula.IsMonotone}

theorem mem_FormulaValue {x : FormulaValueInstance} :
    x ∈ FormulaValue ↔ x.formula.eval Boolean.interpretation x.input = true := Iff.rfl

theorem mem_MonotoneFormulaValue {x : FormulaValueInstance} :
    x ∈ MonotoneFormulaValue ↔ x ∈ FormulaValue ∧ x.formula.IsMonotone := Iff.rfl

end Cslib.Complexity
