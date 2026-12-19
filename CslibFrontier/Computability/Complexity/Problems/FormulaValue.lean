/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue
public import CslibFrontier.Foundations.Syntax.PrefixParser
import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Step
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.Words
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Split
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Foundations.Data.Nat.Doubling
import CslibFrontier.Tactic.EncLen
import Mathlib.Data.Nat.Size

/-!
# The Boolean formula value problem in logarithmic space

The *Boolean formula value problem* (`Cslib.Complexity.FormulaValue`) asks whether an arbitrary
(possibly deeply unbalanced, linear-depth) De Morgan Boolean formula evaluates to `true` on a
given Boolean input assignment. In stark contrast to `Cslib.Complexity.CircuitValue`, which is
`P`-complete under logarithmic-space reductions [Ladner1975], Nancy Lynch proved that evaluating
arbitrary unbalanced Boolean formulas lies in deterministic logarithmic space `L` [Lynch1977].

## Representation

A formula `F : Formula Boolean.signature n` is serialized in prefix (Polish) order as a list of
tokens (`Cslib.Complexity.FormulaToken`) via `Cslib.Circuits.Formula.tokens`. Each token carries
an explicit prefix tag encoding its arity (`0` for constants and input variables, `1` for
negation, `2` for conjunction and disjunction) and, for input leaves, the variable index in
little-endian binary (`Cslib.Complexity.encFormulaToken`). The formula encoding
`Cslib.Complexity.encFormula` frames each token in sequence (`encList encFormulaToken`), proved
injective via `Cslib.PrefixParser.append_injective`.

An instance `x : Cslib.Complexity.FormulaValueInstance` bundles the input arity `x.arity`, the
De Morgan formula `x.formula`, and the input assignment `x.input : BitString x.arity`, encoded by
`Cslib.Complexity.encFormulaValue` as `encProd encFormula encBits (x.formula, List.ofFn x.input)`.
The monotone subproblem `Cslib.Complexity.MonotoneFormulaValue` uses the exact same general
encoding `encFormulaValue` and restricts to negation-free formulas
(`Cslib.Circuits.Formula.IsMonotone`).

## Stackless `O(log N)`-space evaluation

Evaluating a linear-depth formula by recursion would require `Θ(N)` stack space. Following
[Lynch1977], our deterministic counter program (`Turing.CounterProgram`) maintains only `O(1)`
counters bounded by `O(N²)` (hence `O(log N)` bits total):

* Subtree boundaries `endPos(p)` are computed on the fly by scanning prefix tokens from `p` with a
  single arity-balance counter `bal` (decremented on arity `0`, unchanged on arity `1`,
  incremented on arity `2`).
* The immediate parent of any non-root node at offset `pos` is found on the fly as the largest
  token offset `q < pos` satisfying `pos < endPos(q)`.
* **Short-circuiting eliminates the value stack:** when ascending from the left child of an `and`
  (resp. `or`) gate with value `false` (resp. `true`), the parent's value is determined
  immediately without visiting the right child. When descending into the right child of `and`
  (resp. `or`), the left child's value is uniquely forced to be `true` (resp. `false`), so upon
  ascending from the right child the parent's value unconditionally equals the right child's value.

Monotonicity (`Formula.IsMonotone`) is additionally recognized by a 7-state finite-state
transducer over the framed prefix token stream
(`Turing.MultiTapeTM.ComputableInLogSpace.of_foldl_bool`), giving
`MonotoneFormulaValue ∈ L encFormulaValue` without changing the encoding.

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

* `Cslib.Complexity.computableInLogSpace_evalFormula`: evaluating an arbitrary De Morgan formula
  is computable in deterministic logarithmic space.
* `Cslib.Complexity.formulaValue_mem_L`: `FormulaValue ∈ L encFormulaValue` [Lynch1977].
* `Cslib.Complexity.monotoneFormulaValue_mem_L`: `MonotoneFormulaValue ∈ L encFormulaValue`.
* `Cslib.Complexity.formulaValue_mem_P`: `FormulaValue ∈ P encFormulaValue`.
* `Cslib.Complexity.formulaValue_logSpaceReducible_circuitValue`: `FormulaValue` reduces in
  logarithmic space to `CircuitValue`.

## References

* [N. Lynch, *Log space recognition and translation of parenthesis languages*][Lynch1977]
* [R. E. Ladner, *The circuit value problem is log space complete for P*][Ladner1975]
-/

open Cslib.ForMathlib.List (getD_set_self getD_set_ne)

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
  | gate op args ih =>
    cases op with
    | const _ => simp [IsMonotone, isMonotone]
    | not => simp [IsMonotone, isMonotone]
    | and => simp [IsMonotone, isMonotone, ih 0, ih 1]
    | or => simp [IsMonotone, isMonotone, ih 0, ih 1]

instance instDecidableIsMonotone {n : ℕ} (F : Formula Boolean.signature n) :
    Decidable F.IsMonotone :=
  decidable_of_iff (F.isMonotone = true) (isMonotone_eq_true_iff F)

end Cslib.Circuits.Formula

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM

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

private theorem parseFuel_binary {n : ℕ} {t : FormulaToken}
    {mk : Formula Boolean.signature n → Formula Boolean.signature n → Formula Boolean.signature n}
    {F0 F1 H : Formula Boolean.signature n} {rest : List FormulaToken} {fuel : ℕ}
    (htok : H.tokens = t :: (F0.tokens ++ F1.tokens))
    (hread : FormulaToken.readToken n t = some (.binary mk))
    (hmk : mk F0 F1 = H)
    (hf : H.tokens.length ≤ fuel)
    (ih0 : ∀ (r : List FormulaToken) (f : ℕ), F0.tokens.length ≤ f →
      Cslib.PrefixParser.parseFuel (FormulaToken.readToken n) f (F0.tokens ++ r) = some (F0, r))
    (ih1 : ∀ (r : List FormulaToken) (f : ℕ), F1.tokens.length ≤ f →
      Cslib.PrefixParser.parseFuel (FormulaToken.readToken n) f (F1.tokens ++ r) = some (F1, r)) :
    Cslib.PrefixParser.parseFuel (FormulaToken.readToken n) fuel (H.tokens ++ rest) =
      some (H, rest) := by
  rw [htok] at hf ⊢
  cases fuel with
  | zero => simp at hf
  | succ fuel =>
    simp only [List.length_cons, List.length_append] at hf
    simp only [List.cons_append, List.append_assoc, Cslib.PrefixParser.parseFuel, hread]
    rw [ih0 (F1.tokens ++ rest) fuel (by omega)]
    dsimp only [Bind.bind, Option.bind]
    rw [ih1 rest fuel (by omega)]
    dsimp only [Bind.bind, Option.bind]
    simp only [Option.pure_def, hmk]

/-- Parsing a De Morgan formula's prefix tokens recovers the formula and leaves the suffix
untouched. -/
theorem parseFuel_formula_tokens {n : ℕ} (F : Formula Boolean.signature n)
    (rest : List FormulaToken) (fuel : ℕ) (hf : F.tokens.length ≤ fuel) :
    Cslib.PrefixParser.parseFuel (FormulaToken.readToken n) fuel (F.tokens ++ rest) =
      some (F, rest) := by
  induction F generalizing fuel rest with
  | input i =>
    cases fuel with
    | zero => simp [Formula.tokens] at hf
    | succ fuel =>
      simp only [Formula.tokens, List.singleton_append, Cslib.PrefixParser.parseFuel,
        FormulaToken.readToken, i.isLt, ↓reduceDIte]
  | gate op args ih =>
    cases op with
    | const b =>
      cases fuel with
      | zero => simp [Formula.tokens] at hf
      | succ fuel =>
        have hconst : Formula.const b =
            Formula.gate (σ := Boolean.signature) (Boolean.Op.const b) args :=
          congrArg (Formula.gate _) (funext fun j => Fin.elim0 j)
        simp only [Formula.tokens, List.singleton_append, Cslib.PrefixParser.parseFuel,
          FormulaToken.readToken, hconst]
    | not =>
      cases fuel with
      | zero => simp [Formula.tokens] at hf
      | succ fuel =>
        simp only [Formula.tokens, List.length_cons] at hf
        simp only [Formula.tokens, List.cons_append, Cslib.PrefixParser.parseFuel,
          FormulaToken.readToken]
        rw [ih 0 rest fuel (Nat.le_of_succ_le_succ hf)]
        dsimp only [Bind.bind, Option.bind]
        simp only [Option.pure_def, (Formula.gate_not_eq args).symm]
    | and => exact parseFuel_binary rfl rfl (Formula.gate_and_eq args).symm hf (ih 0) (ih 1)
    | or => exact parseFuel_binary rfl rfl (Formula.gate_or_eq args).symm hf (ih 0) (ih 1)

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
    simp only [encProd_apply, encBits_apply] at h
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

/-! ### Stackless `O(log N)`-space Lynch (1977) evaluator -/

namespace FormulaValue

open CounterProgram CounterProgram.Instr CounterProgram.Expr

/-! #### Counter-program building blocks -/

/-- Advance register `ptrReg` past one framed token in `T` (whose bit `T[k]` sits at input
position `2 * k + 1`), then jump to `retLabel`. -/
private def skipTokCode (b ptrReg retLabel : ℕ) : List Instr :=
  [read (add (mul (const 2) (reg ptrReg)) (const 1)) (b + 1) (b + 2) (b + 2),
   assign ptrReg (add (reg ptrReg) (const 2)) b,
   assign ptrReg (add (reg ptrReg) (const 1)) retLabel]

/-- Compute `endPos(curReg)` in place into `curReg`, using `balReg` as the arity-balance counter
(leaving `balReg = 0`), then jump to `retLabel`. -/
private def endPosCode (b curReg balReg retLabel : ℕ) : List Instr :=
  [assign balReg (const 1) (b + 1),
   lt (const 0) (reg balReg) (b + 2) retLabel,
   read (add (mul (const 2) (add (reg curReg) (const 1))) (const 1)) (b + 4) (b + 3) (b + 3),
   assign balReg (sub (reg balReg) (const 1)) (b + 6),
   read (add (mul (const 2) (add (reg curReg) (const 3))) (const 1)) (b + 5) (b + 6) (b + 6),
   assign balReg (add (reg balReg) (const 1)) (b + 6)] ++
  skipTokCode (b + 6) curReg (b + 1)

/-- Decode the little-endian binary variable index `i` from the `.input i` token at `rPos`, read
input bit `i` past the framed formula (of length `rTlen`), store its Boolean value in `rVal`, and
jump to `retLabel`. Uses `rIdx`, `rPow`, and `rCur` as scratch registers. -/
private def readInputCode (b rTlen rPos rVal rIdx rPow rCur retLabel : ℕ) : List Instr :=
  [assign rIdx (const 0) (b + 1),
   assign rPow (const 1) (b + 2),
   assign rCur (add (reg rPos) (const 4)) (b + 3),
   read (add (mul (const 2) (reg rCur)) (const 1)) (b + 4) (b + 8) (b + 8),
   read (add (mul (const 2) (add (reg rCur) (const 1))) (const 1)) (b + 5) (b + 6) (b + 6),
   assign rIdx (add (reg rIdx) (reg rPow)) (b + 6),
   assign rPow (mul (const 2) (reg rPow)) (b + 7),
   assign rCur (add (reg rCur) (const 2)) (b + 3),
   read (add (add (mul (const 2) (reg rTlen)) (const 1)) (reg rIdx)) (b + 9) (b + 10) (b + 10),
   assign rVal (const 1) retLabel,
   assign rVal (const 0) retLabel]

/-- Find the bit offset of the immediate parent of the non-root node at `rPos` by scanning token
offsets `rScan < rPos` and recording the largest `rScan` with `rPos < endPos(rScan)` in `rPar`,
then jump to `retLabel`. -/
private def findParentCode (b rPos rPar rScan rCur rBal retLabel : ℕ) : List Instr :=
  [assign rPar (const 0) (b + 1),
   assign rScan (const 0) (b + 2),
   lt (reg rScan) (reg rPos) (b + 3) retLabel,
   assign rCur (reg rScan) (b + 4)] ++
  endPosCode (b + 4) rCur rBal (b + 13) ++
  [lt (reg rPos) (reg rCur) (b + 14) (b + 15),
   assign rPar (reg rScan) (b + 15)] ++
  skipTokCode (b + 15) rScan (b + 2)

/-- **Lynch (1977) stackless deterministic logspace formula evaluator** [Lynch1977].

Registers (7 total, all bounded by `(|w| + 1) ^ 2`):
* `0`: `Tlen` — bit length of `encFormula x.formula`,
* `1`: `pos` — bit offset of the active node in `encFormula x.formula`,
* `2`: `val` — Boolean value (`0` or `1`) of the just-completed subtree,
* `3`: `par` (or `idx` during leaf lookup),
* `4`: `scan` (or `pow` during leaf lookup),
* `5`: `cur` — inner cursor for `endPos` / leaf lookup,
* `6`: `bal` — arity-balance counter for `endPos`.

Labels: `0..1` count `Tlen`, `2..9` enter node `pos`, `10..20` evaluate `.input i`, `21..24`
ascend or halt at root, `25..42` locate the parent of `pos`, `43..50` apply negation or
short-circuiting binary dispatch, and `51..59` advance from left to right child via `endPos`. -/
private def evalProgram : CounterProgram where
  code := List.flatten [
    -- 0..1: compute r0 = Tlen
    [read (mul (const 2) (reg 0)) 1 2 2,
     assign 0 (add (reg 0) (const 1)) 0],
    -- 2..9: ENTER node at r1 = pos
    [read (add (mul (const 2) (add (reg 1) (const 1))) (const 1)) 7 3 3,
     read (add (mul (const 2) (add (reg 1) (const 3))) (const 1)) 10 4 4,
     read (add (mul (const 2) (add (reg 1) (const 5))) (const 1)) 5 6 6,
     assign 2 (const 1) 21,
     assign 2 (const 0) 21,
     read (add (mul (const 2) (add (reg 1) (const 3))) (const 1)) 9 8 8,
     assign 1 (add (reg 1) (const 5)) 2,
     assign 1 (add (reg 1) (const 7)) 2],
    -- 10..20: read `.input i` leaf
    readInputCode 10 0 1 2 3 4 5 21,
    -- 21..24: ASCEND from r1 = pos with r2 = val
    [lt (const 0) (reg 1) 25 22,
     lt (const 0) (reg 2) 23 24,
     accept,
     reject],
    -- 25..42: find parent of r1 into r3
    findParentCode 25 1 3 4 5 6 43,
    -- 43..50: parent dispatch (`.not`, right child, or short-circuiting left child)
    [read (add (mul (const 2) (add (reg 3) (const 3))) (const 1)) 46 44 44,
     assign 1 (reg 3) 45,
     assign 2 (sub (const 1) (reg 2)) 21,
     lt (add (reg 3) (const 7)) (reg 1) 47 48,
     assign 1 (reg 3) 21,
     read (add (mul (const 2) (add (reg 3) (const 5))) (const 1)) 50 49 49,
     lt (const 0) (reg 2) 51 47,
     lt (const 0) (reg 2) 47 51],
    -- 51..59: advance r1 from left child to right child via endPos, then ENTER at 2
    endPosCode 51 1 6 2]
  registers := 7

/-! #### Structural token-offset geometry -/

/-- The bit offset in `encList encFormulaToken toks` where token `k` begins. -/
private def tokOff (toks : List FormulaToken) (k : ℕ) : ℕ :=
  (encList encFormulaToken (toks.take k)).length

private theorem length_encFormulaValue (x : FormulaValueInstance) :
    (encFormulaValue x).length = 2 * (encFormula x.formula).length + 1 + x.arity := by
  rw [encFormulaValue_apply, List.length_append, length_delimit, List.length_ofFn]

private theorem length_frame_encFormulaToken_ge_five (t : FormulaToken) :
    5 ≤ (delimit (encFormulaToken t)).length := by
  cases t with
  | const b => simp [encFormulaToken]
  | input i => simp [encFormulaToken, length_delimit]
  | not => simp [encFormulaToken]
  | and => simp [encFormulaToken]
  | or => simp [encFormulaToken]

private theorem tokOff_zero (toks : List FormulaToken) : tokOff toks 0 = 0 := rfl

private theorem tokOff_succ (toks : List FormulaToken) {k : ℕ} (hk : k < toks.length) :
    tokOff toks (k + 1) = tokOff toks k + (delimit (encFormulaToken toks[k])).length := by
  simp only [tokOff, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    encList_append, encList_cons, encList_nil, List.append_nil, List.length_append]

private theorem tokOff_le (toks : List FormulaToken) (k : ℕ) :
    tokOff toks k ≤ (encList encFormulaToken toks).length := by
  simp only [tokOff]
  conv_rhs => rw [← List.take_append_drop k toks]
  rw [encList_append, List.length_append]
  omega

private theorem tokOff_strictMono (toks : List FormulaToken) {i j : ℕ} (hij : i < j)
    (hj : j ≤ toks.length) : tokOff toks i < tokOff toks j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hstep := tokOff_succ toks (by omega : j < toks.length)
    have hfive := length_frame_encFormulaToken_ge_five toks[j]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hij) with hlt | rfl
    · have := ih hlt (by omega)
      omega
    · omega

private theorem tokOff_lt_iff (toks : List FormulaToken) {i j : ℕ}
    (hi : i ≤ toks.length) (hj : j ≤ toks.length) :
    tokOff toks i < tokOff toks j ↔ i < j := by
  constructor
  · intro hlt
    rcases lt_or_ge i j with h1 | h2
    · exact h1
    · rcases lt_or_eq_of_le h2 with hgt | rfl
      · have := tokOff_strictMono toks hgt hi
        omega
      · exact absurd hlt (lt_irrefl _)
  · intro hlt
    exact tokOff_strictMono toks hlt hj

private theorem five_mul_length_le_encList (toks : List FormulaToken) :
    5 * toks.length ≤ (encList encFormulaToken toks).length := by
  induction toks with
  | nil => simp
  | cons t ts ih =>
    have := length_frame_encFormulaToken_ge_five t
    enc_len at this ⊢

private theorem formula_tokens_pos {n : ℕ} (F : Formula Boolean.signature n) :
    0 < F.tokens.length := by
  cases F with
  | input _ => simp [Formula.tokens]
  | gate op args => cases op <;> simp [Formula.tokens]

private theorem exists_subtree_at_binary {n : ℕ} {t : FormulaToken}
    {F G H : Formula Boolean.signature n}
    (htok : H.tokens = t :: (F.tokens ++ G.tokens))
    (ihF : ∀ j < F.tokens.length, ∃ (S : Formula Boolean.signature n) (suf : List FormulaToken),
      F.tokens.drop j = S.tokens ++ suf)
    (ihG : ∀ j < G.tokens.length, ∃ (S : Formula Boolean.signature n) (suf : List FormulaToken),
      G.tokens.drop j = S.tokens ++ suf)
    {j : ℕ} (hj : j < H.tokens.length) :
    ∃ (S : Formula Boolean.signature n) (suf : List FormulaToken),
      H.tokens.drop j = S.tokens ++ suf := by
  rcases j with _ | j
  · exact ⟨H, [], by simp⟩
  · rw [htok] at hj ⊢
    simp only [List.length_cons, List.length_append, List.drop_succ_cons] at hj ⊢
    by_cases hj0 : j < F.tokens.length
    · obtain ⟨S, suf, hS⟩ := ihF j hj0
      refine ⟨S, suf ++ G.tokens, ?_⟩
      rw [List.drop_append_of_le_length hj0.le, hS, List.append_assoc]
    · have hj1 : j - F.tokens.length < G.tokens.length := by omega
      obtain ⟨S, suf, hS⟩ := ihG (j - F.tokens.length) hj1
      refine ⟨S, suf, ?_⟩
      rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_of_not_lt hj0), List.nil_append, hS]

private theorem exists_subtree_at {n : ℕ} (H : Formula Boolean.signature n) :
    ∀ j < H.tokens.length, ∃ (S : Formula Boolean.signature n) (suf : List FormulaToken),
      H.tokens.drop j = S.tokens ++ suf := by
  induction H with
  | input i =>
    intro j hj
    simp only [Formula.tokens, List.length_singleton, Nat.lt_one_iff] at hj
    subst hj
    exact ⟨.input i, [], by simp [Formula.tokens]⟩
  | gate op args ih =>
    cases op with
    | const b =>
      intro j hj
      simp only [Formula.tokens, List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      exact ⟨.gate (.const b) args, [], by simp [Formula.tokens]⟩
    | not =>
      intro j hj
      rcases j with _ | j
      · exact ⟨.gate .not args, [], by simp⟩
      · simp only [Formula.tokens, List.length_cons, List.drop_succ_cons] at hj ⊢
        exact ih 0 j (Nat.lt_of_succ_lt_succ hj)
    | and => exact fun _ hj => exists_subtree_at_binary rfl (ih 0) (ih 1) hj
    | or => exact fun _ hj => exists_subtree_at_binary rfl (ih 0) (ih 1) hj

private theorem tokens_drop_cons {toks rest suf : List FormulaToken} {t : FormulaToken} {k : ℕ}
    (hk : k < toks.length) (hdrop : toks.drop k = (t :: rest) ++ suf) :
    toks[k] = t ∧ toks.drop (k + 1) = rest ++ suf := by
  have hcons := List.drop_eq_getElem_cons hk
  rw [hdrop, List.cons_append] at hcons
  exact ⟨(List.cons.inj hcons.symm).1, (List.cons.inj hcons).2.symm⟩

private theorem getElem?_encList_tok (toks : List FormulaToken) {k j : ℕ} (hk : k < toks.length)
    (hj : j < (delimit (encFormulaToken toks[k])).length) :
    (encList encFormulaToken toks)[tokOff toks k + j]? =
      (delimit (encFormulaToken toks[k]))[j]? := by
  have hge : (encList encFormulaToken (toks.take k)).length ≤ tokOff toks k + j := by
    simp only [tokOff]
    omega
  have hsub : tokOff toks k + j - (encList encFormulaToken (toks.take k)).length = j := by
    simp only [tokOff]
    omega
  rw [encList_split_at encFormulaToken toks hk, List.append_assoc,
    List.getElem?_append_right hge, hsub, List.getElem?_append_left hj]

private theorem w_tok_bit (x : FormulaValueInstance) {k j : ℕ}
    (hk : k < x.formula.tokens.length)
    (hj : j < (delimit (encFormulaToken x.formula.tokens[k])).length) :
    (encFormulaValue x)[2 * (tokOff x.formula.tokens k + j) + 1]? =
      (delimit (encFormulaToken x.formula.tokens[k]))[j]? := by
  rw [encFormulaValue_apply, encFormula_apply]
  have hlt : tokOff x.formula.tokens k + j < (encList encFormulaToken x.formula.tokens).length := by
    have hs := tokOff_succ x.formula.tokens hk
    have hle := tokOff_le x.formula.tokens (k + 1)
    omega
  rw [(getElem?_delimit_append _ _ hlt).2, ← List.getElem?_eq_getElem hlt]
  exact getElem?_encList_tok x.formula.tokens hk hj

private theorem w_tok_bit_input (x : FormulaValueInstance) {k idx : ℕ}
    (hk : k < x.formula.tokens.length) (htk : x.formula.tokens[k] = .input idx) :
    (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 1) + 1]? = some false ∧
    (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 3) + 1]? = some true := by
  have hlen : 4 < (delimit (encFormulaToken x.formula.tokens[k])).length := by
    enc_len [htk, encFormulaToken, Function.Embedding.coeFn_mk]
  constructor
  · rw [w_tok_bit x hk (by omega), htk]
    simp [encFormulaToken, delimit]
  · rw [w_tok_bit x hk (by omega), htk]
    simp [encFormulaToken, delimit]

private theorem w_tok_bit_three (x : FormulaValueInstance) {k : ℕ} {b0 b1 b2 : Bool}
    (hk : k < x.formula.tokens.length)
    (hbits : encFormulaToken x.formula.tokens[k] = [b0, b1, b2]) :
    (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 1) + 1]? = some b0 ∧
    (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 3) + 1]? = some b1 ∧
    (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 5) + 1]? = some b2 := by
  have hdel : delimit (encFormulaToken x.formula.tokens[k]) =
      [true, b0, true, b1, true, b2, false] := by
    rw [hbits]
    rfl
  have hlen : (delimit (encFormulaToken x.formula.tokens[k])).length = 7 := by
    rw [hdel]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [w_tok_bit x hk (by omega), hdel]
    rfl
  · rw [w_tok_bit x hk (by omega), hdel]
    rfl
  · rw [w_tok_bit x hk (by omega), hdel]
    rfl

private theorem w_tok_bit_const (x : FormulaValueInstance) {k : ℕ} {c : Bool}
    (hk : k < x.formula.tokens.length) (htk : x.formula.tokens[k] = .const c) :
    (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 1) + 1]? = some false ∧
    (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 3) + 1]? = some false ∧
    (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 5) + 1]? = some c :=
  w_tok_bit_three x hk (by rw [htk]; rfl)

private theorem w_tok_bit_not (x : FormulaValueInstance) {k : ℕ}
    (hk : k < x.formula.tokens.length) (htk : x.formula.tokens[k] = .not) :
    (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 1) + 1]? = some true ∧
    (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 3) + 1]? = some false := by
  have hlen : (delimit (encFormulaToken x.formula.tokens[k])).length = 5 := by
    rw [htk]
    decide
  constructor
  · rw [w_tok_bit x hk (by omega), htk]
    decide
  · rw [w_tok_bit x hk (by omega), htk]
    decide

private theorem w_tok_bit_binary (x : FormulaValueInstance) {k : ℕ} {isOr : Bool}
    (hk : k < x.formula.tokens.length)
    (htk : x.formula.tokens[k] = if isOr then .or else .and) :
    (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 1) + 1]? = some true ∧
    (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 3) + 1]? = some true ∧
    (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 5) + 1]? = some isOr := by
  refine w_tok_bit_three x hk ?_
  rw [htk]
  cases isOr <;> rfl

/-! #### Little-endian binary decoding helpers (reusing `Turing.MultiTapeTM.ofBits`) -/

private theorem ofBits_take_succ :
    ∀ (bs : List Bool) (j : ℕ) (hj : j < bs.length),
      ofBits (bs.take (j + 1)) = ofBits (bs.take j) + (if bs[j] then 2 ^ j else 0)
  | [], _, hj => absurd hj (by simp)
  | b :: bs, 0, _ => by
    simp only [List.take_succ_cons, List.take_zero, ofBits, List.foldr_cons, List.foldr_nil,
      List.getElem_cons_zero, Nat.bit_val, Nat.mul_zero, Nat.zero_add, pow_zero]
    cases b <;> simp
  | b :: bs, j + 1, hj => by
    have hj' : j < bs.length := Nat.lt_of_succ_lt_succ hj
    have ih := ofBits_take_succ bs j hj'
    simp only [List.take_succ_cons, ofBits, List.foldr_cons, List.getElem_cons_succ,
      Nat.bit_val, pow_succ] at ih ⊢
    rw [ih]
    cases bs[j] with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      omega

private theorem ofBits_take_le (bs : List Bool) (j : ℕ) :
    ofBits (bs.take j) ≤ ofBits bs := by
  induction bs generalizing j with
  | nil => simp [ofBits]
  | cons b bs ih =>
    cases j with
    | zero => simp [ofBits]
    | succ j =>
      have h := ih j
      simp only [List.take_succ_cons, ofBits, List.foldr_cons, Nat.bit_val] at h ⊢
      omega

/-! #### Reachability proofs for the building blocks -/

private theorem bounded7 {B a₀ a₁ a₂ a₃ a₄ a₅ a₆ : ℕ}
    (h₀ : a₀ ≤ B) (h₁ : a₁ ≤ B) (h₂ : a₂ ≤ B) (h₃ : a₃ ≤ B)
    (h₄ : a₄ ≤ B) (h₅ : a₅ ≤ B) (h₆ : a₆ ≤ B) :
    ∀ r ∈ [a₀, a₁, a₂, a₃, a₄, a₅, a₆], r ≤ B := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

private theorem reaches_skipTokCode_loop {P : CounterProgram} (x : FormulaValueInstance)
    {B b ptrReg retLabel k : ℕ} {regs : List ℕ}
    (hcode : P.CodeAt b (skipTokCode b ptrReg retLabel))
    (hptr : ptrReg < regs.length)
    (hk : k < x.formula.tokens.length)
    (hB : (encFormula x.formula).length ≤ B)
    (hregs : ∀ r ∈ regs, r ≤ B) :
    ∀ j ≤ (encFormulaToken x.formula.tokens[k]).length,
      P.Reaches (encFormulaValue x) (P.Running B)
        ⟨b, regs.set ptrReg (tokOff x.formula.tokens k + 2 * j)⟩
        ⟨retLabel, regs.set ptrReg (tokOff x.formula.tokens (k + 1))⟩ := by
  set u := encFormulaToken x.formula.tokens[k]
  have h0 : P.instr b = read (add (mul (const 2) (reg ptrReg)) (const 1)) (b + 1) (b + 2) (b + 2) :=
    hcode 0 (by simp [skipTokCode])
  have h1 : P.instr (b + 1) = assign ptrReg (add (reg ptrReg) (const 2)) b :=
    hcode 1 (by simp [skipTokCode])
  have h2 : P.instr (b + 2) = assign ptrReg (add (reg ptrReg) (const 1)) retLabel :=
    hcode 2 (by simp [skipTokCode])
  have hlen_u : (delimit (encFormulaToken x.formula.tokens[k])).length = 2 * u.length + 1 :=
    length_delimit u
  have hsucc : tokOff x.formula.tokens (k + 1) =
      tokOff x.formula.tokens k + (2 * u.length + 1) := by
    rw [tokOff_succ x.formula.tokens hk, length_delimit]
  have hle : tokOff x.formula.tokens (k + 1) ≤ B := (tokOff_le x.formula.tokens (k + 1)).trans hB
  intro j hj
  induction h : u.length - j generalizing j with
  | zero =>
    obtain rfl : j = u.length := by omega
    have hsetB : ∀ r ∈ regs.set ptrReg (tokOff x.formula.tokens k + 2 * u.length), r ≤ B :=
      List.forall_mem_set_of_forall_mem hregs (by omega)
    have hbit : (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 2 * u.length) + 1]? =
        some false := by
      rw [w_tok_bit x hk (by omega), getElem?_delimit_two_mul_length]
    have hgd : (regs.set ptrReg (tokOff x.formula.tokens k + 2 * u.length)).getD ptrReg 0 =
        tokOff x.formula.tokens k + 2 * u.length := getD_set_self hptr
    cp_step [h0, hgd, hbit]
    cp_step [h2, hgd, List.set_set,
      show tokOff x.formula.tokens k + 2 * u.length + 1 =
        tokOff x.formula.tokens (k + 1) by omega]
  | succ _ ih =>
    have hjlt : j < u.length := by omega
    have hsetB : ∀ r ∈ regs.set ptrReg (tokOff x.formula.tokens k + 2 * j), r ≤ B :=
      List.forall_mem_set_of_forall_mem hregs (by omega)
    have hbit : (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 2 * j) + 1]? =
        some true := by
      rw [w_tok_bit x hk (by omega), getElem?_delimit_two_mul hjlt]
    have hgd : (regs.set ptrReg (tokOff x.formula.tokens k + 2 * j)).getD ptrReg 0 =
        tokOff x.formula.tokens k + 2 * j := getD_set_self hptr
    cp_step [h0, hgd, hbit]
    cp_step [h1, hgd, List.set_set,
      show tokOff x.formula.tokens k + 2 * j + 2 =
        tokOff x.formula.tokens k + 2 * (j + 1) by omega]
    exact ih (j + 1) (by omega) (by omega)

/-- Running `skipTokCode` from the start offset of token `k` advances `ptrReg` to the start offset
of token `k + 1` and leaves all other registers unchanged. -/
private theorem reaches_skipTokCode {P : CounterProgram} (x : FormulaValueInstance)
    {B b ptrReg retLabel k : ℕ} {regs : List ℕ}
    (hcode : P.CodeAt b (skipTokCode b ptrReg retLabel))
    (hptr : ptrReg < regs.length)
    (hk : k < x.formula.tokens.length)
    (hreg : regs.getD ptrReg 0 = tokOff x.formula.tokens k)
    (hB : (encFormula x.formula).length ≤ B)
    (hregs : ∀ r ∈ regs, r ≤ B) :
    P.Reaches (encFormulaValue x) (P.Running B)
      ⟨b, regs⟩ ⟨retLabel, regs.set ptrReg (tokOff x.formula.tokens (k + 1))⟩ := by
  have hinit : regs.set ptrReg (tokOff x.formula.tokens k + 2 * 0) = regs := by
    simp only [Nat.mul_zero, Nat.add_zero, ← hreg, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hptr, Option.getD_some, List.set_getElem_self]
  simpa only [hinit] using
    reaches_skipTokCode_loop x hcode hptr hk hB hregs 0 (Nat.zero_le _)

private theorem set_cur_bal_collapse {α : Type*} (regs : List α) {curReg balReg : ℕ}
    (a b c d e f : α) :
    (((((regs.set balReg a).set curReg b).set curReg c).set balReg d).set curReg e).set balReg f =
      (regs.set curReg e).set balReg f := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.getElem_set]
  split_ifs <;> rfl

private theorem endPosCode_instr {P : CounterProgram} {b curReg balReg retLabel : ℕ}
    (hcode : P.CodeAt b (endPosCode b curReg balReg retLabel)) :
    P.instr (b + 1) = lt (const 0) (reg balReg) (b + 2) retLabel ∧
    P.instr (b + 2) =
      read (add (mul (const 2) (add (reg curReg) (const 1))) (const 1)) (b + 4) (b + 3) (b + 3) ∧
    P.instr (b + 3) = assign balReg (sub (reg balReg) (const 1)) (b + 6) ∧
    P.instr (b + 4) =
      read (add (mul (const 2) (add (reg curReg) (const 3))) (const 1)) (b + 5) (b + 6) (b + 6) ∧
    P.instr (b + 5) = assign balReg (add (reg balReg) (const 1)) (b + 6) ∧
    P.CodeAt (b + 6) (skipTokCode (b + 6) curReg (b + 1)) := by
  refine ⟨hcode 1 (by simp [endPosCode]), hcode 2 (by simp [endPosCode]),
    hcode 3 (by simp [endPosCode]), hcode 4 (by simp [endPosCode]),
    hcode 5 (by simp [endPosCode]), ?_⟩
  have hsplit := (codeAt_append.mp hcode).2
  simpa [List.length_cons, List.length_nil] using hsplit

private theorem reaches_endPosCode_leaf {P : CounterProgram} (x : FormulaValueInstance)
    {B b curReg balReg retLabel k bal₀ : ℕ} {G : Formula Boolean.signature x.arity}
    {t : FormulaToken} {regs : List ℕ}
    (hcode : P.CodeAt b (endPosCode b curReg balReg retLabel))
    (hne : curReg ≠ balReg) (hB : (encFormula x.formula).length ≤ B)
    (htok : G.tokens = [t])
    (hcur : curReg < regs.length) (hbal : balReg < regs.length)
    (hk : k + G.tokens.length ≤ x.formula.tokens.length)
    (hrc : regs.getD curReg 0 = tokOff x.formula.tokens k)
    (hrb : regs.getD balReg 0 = bal₀ + 1)
    (hregs : ∀ r ∈ regs, r ≤ B)
    (hbit1 : (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 1) + 1]? = some false) :
    P.Reaches (encFormulaValue x) (P.Running B) ⟨b + 1, regs⟩
      ⟨b + 1,
        (regs.set curReg (tokOff x.formula.tokens (k + G.tokens.length))).set balReg bal₀⟩ := by
  obtain ⟨h1, h2, h3, -, -, hskip⟩ := endPosCode_instr hcode
  have hlen1 : G.tokens.length = 1 := by rw [htok, List.length_singleton]
  have hklt : k < x.formula.tokens.length := by omega
  have hbal0_le : bal₀ ≤ B := by
    have hmem : regs.getD balReg 0 ∈ regs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbal, Option.getD_some]
      exact List.getElem_mem hbal
    have := hregs _ hmem
    omega
  cp_step [h1, hrb]
  cp_step [h2, hrc, hbit1]
  cp_step [h3, hrb, Nat.add_sub_cancel]
  have hskip_run := reaches_skipTokCode x (regs := regs.set balReg bal₀) hskip
    (by simp [hcur]) hklt (by rw [getD_set_ne hne.symm]; exact hrc) hB
    (List.forall_mem_set_of_forall_mem hregs hbal0_le)
  simpa only [hlen1, List.set_comm _ _ hne.symm] using hskip_run

private theorem reaches_endPosCode_not {P : CounterProgram} (x : FormulaValueInstance)
    {B b curReg balReg retLabel k bal₀ : ℕ}
    {args : Fin (Boolean.signature.Arity Boolean.Op.not) → Formula Boolean.signature x.arity}
    {suf : List FormulaToken} {regs : List ℕ}
    (hcode : P.CodeAt b (endPosCode b curReg balReg retLabel))
    (hne : curReg ≠ balReg) (hB : (encFormula x.formula).length ≤ B)
    (hcur : curReg < regs.length) (hbal : balReg < regs.length)
    (hdrop : x.formula.tokens.drop k =
      (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).tokens ++ suf)
    (hk : k + (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).tokens.length ≤
      x.formula.tokens.length)
    (hbalB : bal₀ + (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).tokens.length + 1 ≤
      B)
    (hrc : regs.getD curReg 0 = tokOff x.formula.tokens k)
    (hrb : regs.getD balReg 0 = bal₀ + 1)
    (hregs : ∀ r ∈ regs, r ≤ B)
    (ih : ∀ {k' bal₀' : ℕ} {suf' : List FormulaToken} {regs' : List ℕ},
      curReg < regs'.length → balReg < regs'.length →
      x.formula.tokens.drop k' = (args 0).tokens ++ suf' →
      k' + (args 0).tokens.length ≤ x.formula.tokens.length →
      bal₀' + (args 0).tokens.length + 1 ≤ B →
      regs'.getD curReg 0 = tokOff x.formula.tokens k' →
      regs'.getD balReg 0 = bal₀' + 1 → (∀ r ∈ regs', r ≤ B) →
      P.Reaches (encFormulaValue x) (P.Running B) ⟨b + 1, regs'⟩
        ⟨b + 1,
          (regs'.set curReg (tokOff x.formula.tokens (k' + (args 0).tokens.length))).set
            balReg bal₀'⟩) :
    P.Reaches (encFormulaValue x) (P.Running B) ⟨b + 1, regs⟩
      ⟨b + 1, (regs.set curReg
        (tokOff x.formula.tokens
          (k + (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).tokens.length))).set
          balReg bal₀⟩ := by
  obtain ⟨h1, h2, -, h4, -, hskip⟩ := endPosCode_instr hcode
  simp only [Formula.tokens, List.length_cons] at hk hbalB
  have hklt : k < x.formula.tokens.length := by omega
  obtain ⟨htk, hdrop1⟩ := tokens_drop_cons hklt (by simpa only [Formula.tokens] using hdrop)
  obtain ⟨hbit1, hbit3⟩ := w_tok_bit_not x hklt htk
  cp_step [h1, hrb]
  cp_step [h2, hrc, hbit1]
  cp_step [h4, hrc, hbit3]
  have hskip_run := reaches_skipTokCode x hskip hcur hklt hrc hB hregs
  have hnext := ih (bal₀' := bal₀) (by simp [hcur]) (by simp [hbal]) hdrop1 (by omega) (by omega)
    (getD_set_self hcur) (by rw [getD_set_ne hne]; exact hrb)
    (List.forall_mem_set_of_forall_mem hregs ((tokOff_le _ _).trans hB))
  refine hskip_run.trans ?_
  simpa only [Formula.tokens, List.length_cons, List.set_set,
    show k + 1 + (args 0).tokens.length = k + ((args 0).tokens.length + 1) by omega] using hnext

private theorem reaches_endPosCode_binary {P : CounterProgram} (x : FormulaValueInstance)
    {B b curReg balReg retLabel k bal₀ : ℕ} {isOr : Bool}
    {F0 F1 H : Formula Boolean.signature x.arity}
    {suf : List FormulaToken} {regs : List ℕ}
    (hcode : P.CodeAt b (endPosCode b curReg balReg retLabel))
    (hne : curReg ≠ balReg) (hB : (encFormula x.formula).length ≤ B)
    (htok : H.tokens = (if isOr then FormulaToken.or else FormulaToken.and) ::
      (F0.tokens ++ F1.tokens))
    (hcur : curReg < regs.length) (hbal : balReg < regs.length)
    (hdrop : x.formula.tokens.drop k = H.tokens ++ suf)
    (hk : k + H.tokens.length ≤ x.formula.tokens.length)
    (hbalB : bal₀ + H.tokens.length + 1 ≤ B)
    (hrc : regs.getD curReg 0 = tokOff x.formula.tokens k)
    (hrb : regs.getD balReg 0 = bal₀ + 1)
    (hregs : ∀ r ∈ regs, r ≤ B)
    (ih0 : ∀ {k' bal₀' : ℕ} {suf' : List FormulaToken} {regs' : List ℕ},
      curReg < regs'.length → balReg < regs'.length →
      x.formula.tokens.drop k' = F0.tokens ++ suf' →
      k' + F0.tokens.length ≤ x.formula.tokens.length →
      bal₀' + F0.tokens.length + 1 ≤ B →
      regs'.getD curReg 0 = tokOff x.formula.tokens k' →
      regs'.getD balReg 0 = bal₀' + 1 → (∀ r ∈ regs', r ≤ B) →
      P.Reaches (encFormulaValue x) (P.Running B) ⟨b + 1, regs'⟩
        ⟨b + 1,
          (regs'.set curReg (tokOff x.formula.tokens (k' + F0.tokens.length))).set balReg bal₀'⟩)
    (ih1 : ∀ {k' bal₀' : ℕ} {suf' : List FormulaToken} {regs' : List ℕ},
      curReg < regs'.length → balReg < regs'.length →
      x.formula.tokens.drop k' = F1.tokens ++ suf' →
      k' + F1.tokens.length ≤ x.formula.tokens.length →
      bal₀' + F1.tokens.length + 1 ≤ B →
      regs'.getD curReg 0 = tokOff x.formula.tokens k' →
      regs'.getD balReg 0 = bal₀' + 1 → (∀ r ∈ regs', r ≤ B) →
      P.Reaches (encFormulaValue x) (P.Running B) ⟨b + 1, regs'⟩
        ⟨b + 1,
          (regs'.set curReg (tokOff x.formula.tokens (k' + F1.tokens.length))).set balReg bal₀'⟩) :
    P.Reaches (encFormulaValue x) (P.Running B) ⟨b + 1, regs⟩
      ⟨b + 1,
        (regs.set curReg (tokOff x.formula.tokens (k + H.tokens.length))).set balReg bal₀⟩ := by
  obtain ⟨h1, h2, -, h4, h5, hskip⟩ := endPosCode_instr hcode
  rw [htok] at hdrop hk hbalB ⊢
  simp only [List.length_cons, List.length_append] at hk hbalB ⊢
  have hklt : k < x.formula.tokens.length := by omega
  obtain ⟨htk, hdrop1⟩ := tokens_drop_cons hklt hdrop
  rw [List.append_assoc] at hdrop1
  have hdrop2 : x.formula.tokens.drop (k + 1 + F0.tokens.length) = F1.tokens ++ suf := by
    rw [← List.drop_drop, hdrop1, List.drop_left]
  obtain ⟨hbit1, hbit3, -⟩ := w_tok_bit_binary x hklt htk
  have hpos1 := formula_tokens_pos F1
  cp_step [h1, hrb]
  cp_step [h2, hrc, hbit1]
  cp_step [h4, hrc, hbit3]
  cp_step [h5, hrb]
  have hskip_run := reaches_skipTokCode x (regs := regs.set balReg (bal₀ + 1 + 1)) hskip
    (by simp [hcur]) hklt (by rw [getD_set_ne hne.symm]; exact hrc) hB
    (List.forall_mem_set_of_forall_mem hregs (by omega))
  set regs1 := (regs.set balReg (bal₀ + 1 + 1)).set curReg (tokOff x.formula.tokens (k + 1))
  have hregs1B : ∀ r ∈ regs1, r ≤ B :=
    List.forall_mem_set_of_forall_mem
      (List.forall_mem_set_of_forall_mem hregs (by omega)) ((tokOff_le _ _).trans hB)
  have hrun0 := ih0 (k' := k + 1) (bal₀' := bal₀ + 1) (suf' := F1.tokens ++ suf) (regs' := regs1)
    (by simp [regs1, hcur]) (by simp [regs1, hbal]) hdrop1 (by omega) (by omega)
    (getD_set_self (by simp [hcur]))
    (by rw [getD_set_ne hne, getD_set_self hbal]) hregs1B
  set regs2 := (regs1.set curReg
    (tokOff x.formula.tokens (k + 1 + F0.tokens.length))).set balReg (bal₀ + 1)
  have hregs2B : ∀ r ∈ regs2, r ≤ B :=
    List.forall_mem_set_of_forall_mem
      (List.forall_mem_set_of_forall_mem hregs1B ((tokOff_le _ _).trans hB)) (by omega)
  have hrun1 := ih1 (k' := k + 1 + F0.tokens.length) (bal₀' := bal₀) (suf' := suf) (regs' := regs2)
    (by simp [regs2, regs1, hcur]) (by simp [regs2, regs1, hbal]) hdrop2 (by omega) (by omega)
    (by rw [getD_set_ne hne.symm, getD_set_self (by simp [regs1, hcur])])
    (getD_set_self (by simp [regs1, hbal])) hregs2B
  refine (hskip_run.trans hrun0).trans ?_
  have hset_eq : (regs2.set curReg
      (tokOff x.formula.tokens (k + 1 + F0.tokens.length + F1.tokens.length))).set balReg bal₀ =
      (regs.set curReg
        (tokOff x.formula.tokens (k + (F0.tokens.length + F1.tokens.length + 1)))).set
        balReg bal₀ := by
    rw [show k + 1 + F0.tokens.length + F1.tokens.length =
        k + (F0.tokens.length + F1.tokens.length + 1) by omega]
    exact set_cur_bal_collapse regs _ _ _ _ _ _
  rwa [hset_eq] at hrun1

/-- Inner loop of `endPosCode`: starting at label `b + 1` with `curReg = tokOff toks k` (the root
of a subformula `G` in `x.formula.tokens`) and `balReg = bal₀ + 1`, the loop scans the entire
subformula `G` and returns to `b + 1` with `curReg = tokOff toks (k + G.tokens.length)` and
`balReg = bal₀`. -/
private theorem reaches_endPosCode_loop {P : CounterProgram} (x : FormulaValueInstance)
    {B b curReg balReg retLabel : ℕ}
    (hcode : P.CodeAt b (endPosCode b curReg balReg retLabel))
    (hne : curReg ≠ balReg)
    (hB : (encFormula x.formula).length ≤ B)
    (G : Formula Boolean.signature x.arity) :
    ∀ {k bal₀ : ℕ} {suf : List FormulaToken} {regs : List ℕ},
      curReg < regs.length → balReg < regs.length →
      x.formula.tokens.drop k = G.tokens ++ suf →
      k + G.tokens.length ≤ x.formula.tokens.length →
      bal₀ + G.tokens.length + 1 ≤ B →
      regs.getD curReg 0 = tokOff x.formula.tokens k →
      regs.getD balReg 0 = bal₀ + 1 →
      (∀ r ∈ regs, r ≤ B) →
      P.Reaches (encFormulaValue x) (P.Running B) ⟨b + 1, regs⟩
        ⟨b + 1,
          (regs.set curReg (tokOff x.formula.tokens (k + G.tokens.length))).set balReg bal₀⟩ := by
  induction G with
  | input i =>
    intro k bal₀ suf regs hcur hbal hdrop hk hbalB hrc hrb hregs
    have hklt : k < x.formula.tokens.length := by
      simp only [Formula.tokens, List.length_singleton] at hk
      omega
    have hcons := List.drop_eq_getElem_cons hklt
    rw [hdrop] at hcons
    have htk : x.formula.tokens[k] = .input i.val := (List.cons.inj hcons.symm).1
    exact reaches_endPosCode_leaf x hcode hne hB rfl hcur hbal hk hrc hrb hregs
      (w_tok_bit_input x hklt htk).1
  | gate op args ih =>
    cases op with
    | const c =>
      intro k bal₀ suf regs hcur hbal hdrop hk hbalB hrc hrb hregs
      have hklt : k < x.formula.tokens.length := by
        simp only [Formula.tokens, List.length_singleton] at hk
        omega
      have hcons := List.drop_eq_getElem_cons hklt
      rw [hdrop] at hcons
      have htk : x.formula.tokens[k] = .const c := (List.cons.inj hcons.symm).1
      exact reaches_endPosCode_leaf x hcode hne hB rfl hcur hbal hk hrc hrb hregs
        (w_tok_bit_const x hklt htk).1
    | not =>
      intro k bal₀ suf regs hcur hbal hdrop hk hbalB hrc hrb hregs
      exact reaches_endPosCode_not x hcode hne hB hcur hbal hdrop hk hbalB hrc hrb hregs (ih 0)
    | and =>
      intro k bal₀ suf regs hcur hbal hdrop hk hbalB hrc hrb hregs
      exact reaches_endPosCode_binary x (isOr := false) hcode hne hB rfl hcur hbal hdrop hk hbalB
        hrc hrb hregs (ih 0) (ih 1)
    | or =>
      intro k bal₀ suf regs hcur hbal hdrop hk hbalB hrc hrb hregs
      exact reaches_endPosCode_binary x (isOr := true) hcode hne hB rfl hcur hbal hdrop hk hbalB
        hrc hrb hregs (ih 0) (ih 1)

/-- Full execution of `endPosCode` on a subformula `G` starting at token index `k`: advances
`curReg` to `tokOff toks (k + G.tokens.length)`, resets `balReg` to `0`, and jumps to `retLabel`. -/
private theorem reaches_endPosCode {P : CounterProgram} (x : FormulaValueInstance)
    {B b curReg balReg retLabel k : ℕ} {G : Formula Boolean.signature x.arity}
    {suf : List FormulaToken} {regs : List ℕ}
    (hcode : P.CodeAt b (endPosCode b curReg balReg retLabel))
    (hne : curReg ≠ balReg)
    (hcur : curReg < regs.length) (hbal : balReg < regs.length)
    (hdrop : x.formula.tokens.drop k = G.tokens ++ suf)
    (hk : k + G.tokens.length ≤ x.formula.tokens.length)
    (hB : (encFormula x.formula).length ≤ B)
    (hregs : ∀ r ∈ regs, r ≤ B)
    (hrc : regs.getD curReg 0 = tokOff x.formula.tokens k) :
    P.Reaches (encFormulaValue x) (P.Running B) ⟨b, regs⟩
      ⟨retLabel,
        (regs.set curReg (tokOff x.formula.tokens (k + G.tokens.length))).set balReg 0⟩ := by
  have h0 : P.instr b = assign balReg (const 1) (b + 1) := hcode 0 (by simp [endPosCode])
  have h1 : P.instr (b + 1) = lt (const 0) (reg balReg) (b + 2) retLabel :=
    hcode 1 (by simp [endPosCode])
  have hfive := five_mul_length_le_encList x.formula.tokens
  have hpos := formula_tokens_pos x.formula
  have hbalB : 0 + G.tokens.length + 1 ≤ B := by
    rw [encFormula_apply] at hB
    omega
  cp_step [h0]
  have hrc' : (regs.set balReg 1).getD curReg 0 = tokOff x.formula.tokens k := by
    rw [getD_set_ne hne.symm]
    exact hrc
  have hloop := reaches_endPosCode_loop x hcode hne hB G (k := k) (bal₀ := 0) (suf := suf)
    (regs := regs.set balReg 1) (by simp [hcur]) (by simp [hbal]) hdrop hk hbalB
    hrc' (getD_set_self hbal) (List.forall_mem_set_of_forall_mem hregs (by omega))
  refine hloop.trans ?_
  have hregs'B : ∀ r ∈ ((regs.set balReg 1).set curReg
      (tokOff x.formula.tokens (k + G.tokens.length))).set balReg 0, r ≤ B :=
    List.forall_mem_set_of_forall_mem
      (List.forall_mem_set_of_forall_mem
        (List.forall_mem_set_of_forall_mem hregs (by omega)) ((tokOff_le _ _).trans hB))
      (Nat.zero_le _)
  have hgd0 : (((regs.set balReg 1).set curReg
      (tokOff x.formula.tokens (k + G.tokens.length))).set balReg 0).getD balReg 0 = 0 :=
    getD_set_self (by simp [hbal])
  cp_step [h1, hgd0]
  have heq : ((regs.set balReg 1).set curReg
      (tokOff x.formula.tokens (k + G.tokens.length))).set balReg 0 =
      (regs.set curReg (tokOff x.formula.tokens (k + G.tokens.length))).set balReg 0 := by
    rw [List.set_comm _ _ hne.symm, List.set_set]
  rw [heq]
  exact Reaches.refl _

private theorem delimit_encFormulaToken_input {k idx : ℕ} {toks : List FormulaToken}
    (hk : k < toks.length) (htk : toks[k] = FormulaToken.input idx) :
    delimit (encFormulaToken toks[k]) = [true, false, true, true] ++ delimit idx.bits := by
  rw [htk]
  simp [encFormulaToken, encNat_apply, delimit]

private theorem length_delimit_encFormulaToken_input {k idx : ℕ} {toks : List FormulaToken}
    (hk : k < toks.length) (htk : toks[k] = FormulaToken.input idx) :
    (delimit (encFormulaToken toks[k])).length = 4 + (2 * idx.bits.length + 1) := by
  rw [delimit_encFormulaToken_input hk htk, List.length_append, length_delimit]
  rfl

private theorem reaches_readInput_step (x : FormulaValueInstance)
    {B k j : ℕ} {i : Fin x.arity} {r2 r6 : ℕ}
    (hk : k < x.formula.tokens.length)
    (htk : x.formula.tokens[k] = FormulaToken.input i.val)
    (hjlt : j < i.val.bits.length)
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B)
    (hTlenB : (encFormula x.formula).length ≤ B)
    (hpow_max : 2 ^ i.val.bits.length ≤ B)
    (hcur_max : tokOff x.formula.tokens k + 4 + 2 * i.val.bits.length ≤
      (encFormula x.formula).length)
    (hr2 : r2 ≤ B) (hr6 : r6 ≤ B) :
    evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨13, [(encFormula x.formula).length, tokOff x.formula.tokens k, r2,
            ofBits (i.val.bits.take j), 2 ^ j, tokOff x.formula.tokens k + 4 + 2 * j, r6]⟩
      ⟨13, [(encFormula x.formula).length, tokOff x.formula.tokens k, r2,
            ofBits (i.val.bits.take (j + 1)), 2 ^ (j + 1),
            tokOff x.formula.tokens k + 4 + 2 * (j + 1), r6]⟩ := by
  set Tlen := (encFormula x.formula).length
  set p := tokOff x.formula.tokens k
  have hlen_w := length_encFormulaValue x
  have hpB : p ≤ B := (tokOff_le _ k).trans hTlenB
  have hframe_eq := delimit_encFormulaToken_input hk htk
  have hframe_len := length_delimit_encFormulaToken_input hk htk
  have hpow_le : 2 ^ j ≤ B := (Nat.pow_le_pow_right (by decide) hjlt.le).trans hpow_max
  have hpow_next : 2 ^ (j + 1) ≤ B := (Nat.pow_le_pow_right (by decide) hjlt).trans hpow_max
  have hidx_le : ofBits (i.val.bits.take j) ≤ B := by
    have hle := (ofBits_take_le i.val.bits j).trans_eq (Nat.foldr_bit_bits i.val)
    have hi := i.isLt
    omega
  have hidx_next : ofBits (i.val.bits.take (j + 1)) ≤ B := by
    have hle := (ofBits_take_le i.val.bits (j + 1)).trans_eq (Nat.foldr_bit_bits i.val)
    have hi := i.isLt
    omega
  have hcur_le : p + 4 + 2 * j ≤ B := by omega
  have hmark : (encFormulaValue x)[2 * (p + 4 + 2 * j) + 1]? = some true := by
    rw [show p + 4 + 2 * j = p + (4 + 2 * j) by omega,
      w_tok_bit x hk (by omega), hframe_eq, List.getElem?_append_right (by simp)]
    simpa [show 4 + 2 * j - 4 = 2 * j by omega] using getElem?_delimit_two_mul hjlt
  have hdata : (encFormulaValue x)[2 * (p + 4 + 2 * j + 1) + 1]? = some i.val.bits[j] := by
    rw [show p + 4 + 2 * j + 1 = p + (4 + (2 * j + 1)) by omega,
      w_tok_bit x hk (by omega), hframe_eq, List.getElem?_append_right (by simp)]
    simpa [show 4 + (2 * j + 1) - 4 = 2 * j + 1 by omega, List.getElem?_eq_getElem hjlt] using
      getElem?_delimit_two_mul_add_one hjlt
  have hpow_succ : 2 * 2 ^ j = 2 ^ (j + 1) := by
    rw [pow_succ]
    ring
  have htail : evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨16, [Tlen, p, r2, ofBits (i.val.bits.take (j + 1)), 2 ^ j, p + 4 + 2 * j, r6]⟩
      ⟨13, [Tlen, p, r2, ofBits (i.val.bits.take (j + 1)), 2 ^ (j + 1),
            p + 4 + 2 * (j + 1), r6]⟩ := by
    have hb16 := bounded7 hTlenB hpB hr2 hidx_next hpow_le hcur_le hr6
    cp_step [hpow_succ]
    have hb17 := bounded7 hTlenB hpB hr2 hidx_next hpow_next hcur_le hr6
    cp_step [show p + 4 + 2 * j + 2 = p + 4 + 2 * (j + 1) by omega]
  have hb13 := bounded7 hTlenB hpB hr2 hidx_le hpow_le hcur_le hr6
  cp_step [hmark]
  have hstep := ofBits_take_succ i.val.bits j hjlt
  cases hbj : i.val.bits[j]
  · rw [hbj] at hdata hstep
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hstep
    cp_step [hdata]
    rwa [← hstep]
  · rw [hbj] at hdata hstep
    simp only [↓reduceIte] at hstep
    cp_step [hdata]
    cp_step [← hstep]

private theorem reaches_readInput_loop (x : FormulaValueInstance)
    {B k : ℕ} {i : Fin x.arity} {r2 r6 : ℕ}
    (hk : k < x.formula.tokens.length)
    (htk : x.formula.tokens[k] = FormulaToken.input i.val)
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B)
    (hTlenB : (encFormula x.formula).length ≤ B)
    (hpow_max : 2 ^ i.val.bits.length ≤ B)
    (hcur_max : tokOff x.formula.tokens k + 4 + 2 * i.val.bits.length ≤
      (encFormula x.formula).length)
    (hr2 : r2 ≤ B) (hr6 : r6 ≤ B) :
    ∀ j ≤ i.val.bits.length,
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨13, [(encFormula x.formula).length, tokOff x.formula.tokens k, r2,
              ofBits (i.val.bits.take j), 2 ^ j, tokOff x.formula.tokens k + 4 + 2 * j, r6]⟩
        ⟨18, [(encFormula x.formula).length, tokOff x.formula.tokens k, r2,
              i.val, 2 ^ i.val.bits.length,
              tokOff x.formula.tokens k + 4 + 2 * i.val.bits.length, r6]⟩ := by
  intro j hj
  induction h : i.val.bits.length - j generalizing j with
  | zero =>
    obtain rfl : j = i.val.bits.length := by omega
    have hvb : ofBits (i.val.bits.take i.val.bits.length) = i.val := by
      rw [List.take_length]
      exact Nat.foldr_bit_bits i.val
    rw [hvb]
    have hlen_w := length_encFormulaValue x
    have hi := i.isLt
    have hidxB : i.val ≤ B := by omega
    have hframe_len := length_delimit_encFormulaToken_input hk htk
    have hbit : (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 4 +
        2 * i.val.bits.length) + 1]? = some false := by
      rw [show tokOff x.formula.tokens k + 4 + 2 * i.val.bits.length =
          tokOff x.formula.tokens k + (4 + 2 * i.val.bits.length) by omega,
        w_tok_bit x hk (by omega), delimit_encFormulaToken_input hk htk,
        List.getElem?_append_right (by simp)]
      simpa [show 4 + 2 * i.val.bits.length - 4 = 2 * i.val.bits.length by omega] using
        getElem?_delimit_two_mul_length i.val.bits
    have hregB := bounded7 hTlenB ((tokOff_le _ k).trans hTlenB) hr2 hidxB hpow_max (by omega) hr6
    cp_step [hbit]
  | succ _ ih =>
    exact (reaches_readInput_step x hk htk (by omega) hB hTlenB hpow_max hcur_max hr2 hr6).trans
      (ih (j + 1) (by omega) (by omega))

/-- Execution of `readInputCode` inside `evalProgram` on an `.input i` leaf at token index `k`:
decodes `i.val` in binary, reads `x.input i` from the input tape, stores `(x.input i).toNat` in
register `2`, and jumps to `L_ASCEND = 21`. -/
private theorem reaches_readInput (x : FormulaValueInstance)
    {B k : ℕ} {i : Fin x.arity} {r2 r3 r4 r5 r6 : ℕ}
    (hk : k < x.formula.tokens.length)
    (htk : x.formula.tokens[k] = FormulaToken.input i.val)
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B)
    (hr2 : r2 ≤ B) (hr3 : r3 ≤ B) (hr4 : r4 ≤ B) (hr5 : r5 ≤ B) (hr6 : r6 ≤ B) :
    ∃ r3' r4' r5', r3' ≤ B ∧ r4' ≤ B ∧ r5' ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨10, [(encFormula x.formula).length, tokOff x.formula.tokens k, r2, r3, r4, r5, r6]⟩
        ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens k, (x.input i).toNat,
              r3', r4', r5', r6]⟩ := by
  set Tlen := (encFormula x.formula).length
  set p := tokOff x.formula.tokens k
  have hlen_w := length_encFormulaValue x
  have hTlenB : Tlen ≤ B := by omega
  have hpB : p ≤ B := (tokOff_le _ k).trans hTlenB
  have hframe_len := length_delimit_encFormulaToken_input hk htk
  have hpow_max : 2 ^ i.val.bits.length ≤ B := by
    have hs := Nat.two_pow_size_le i.val
    rw [← Nat.size_eq_bits_len] at hs
    have hi := i.isLt
    omega
  have hcur_max : p + 4 + 2 * i.val.bits.length ≤ Tlen := by
    have hsucc := tokOff_succ x.formula.tokens hk
    have hle : tokOff x.formula.tokens (k + 1) ≤ Tlen := tokOff_le _ (k + 1)
    omega
  have hsetup : evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨10, [Tlen, p, r2, r3, r4, r5, r6]⟩
      ⟨13, [Tlen, p, r2, ofBits (i.val.bits.take 0), 2 ^ 0, p + 4 + 2 * 0, r6]⟩ := by
    have hb10 := bounded7 hTlenB hpB hr2 hr3 hr4 hr5 hr6
    cp_step
    have hb11 := bounded7 hTlenB hpB hr2 (Nat.zero_le B) hr4 hr5 hr6
    cp_step
    have h1B : 1 ≤ B := by omega
    have hb12 := bounded7 hTlenB hpB hr2 (Nat.zero_le B) h1B hr5 hr6
    cp_step [List.take_zero, ofBits, List.foldr_nil, pow_zero, Nat.mul_zero, Nat.add_zero]
  have hi := i.isLt
  have hidxB : i.val ≤ B := by omega
  have hloop :=
    reaches_readInput_loop x hk htk hB hTlenB hpow_max hcur_max hr2 hr6 0 (Nat.zero_le _)
  refine ⟨i.val, 2 ^ i.val.bits.length, p + 4 + 2 * i.val.bits.length,
    hidxB, hpow_max, by omega, (hsetup.trans hloop).trans ?_⟩
  have hb18 := bounded7 hTlenB hpB hr2 hidxB hpow_max (by omega) hr6
  have hinp : (encFormulaValue x)[2 * (encFormula x.formula).length + 1 + i.val]? =
      some (x.input i) := by
    rw [encFormulaValue_apply]
    have h := getElem?_delimit_append_boundary (encFormula x.formula) (List.ofFn x.input) i.val
    simp only [List.getElem?_eq_getElem (show i.val < (List.ofFn x.input).length by simp),
      List.getElem_ofFn] at h ⊢
    exact h
  cases hval : x.input i
  · rw [hval] at hinp
    cp_step [hinp]
    cp_step [Bool.toNat_false]
  · rw [hval] at hinp
    cp_step [hinp]
    cp_step [Bool.toNat_true]

private theorem reaches_findParent_step (x : FormulaValueInstance)
    {B c v j par cur bal : ℕ}
    {S : Formula Boolean.signature x.arity} {suf : List FormulaToken}
    (hjc : j < c) (hc : c < x.formula.tokens.length)
    (hdropS : x.formula.tokens.drop j = S.tokens ++ suf)
    (hB : (encFormula x.formula).length ≤ B)
    (hv : v ≤ B) (hpar : par ≤ B) (hcur : cur ≤ B) (hbal : bal ≤ B) :
    ∃ cur', cur' ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨27, [(encFormula x.formula).length, tokOff x.formula.tokens c, v, par,
              tokOff x.formula.tokens j, cur, bal]⟩
        ⟨27, [(encFormula x.formula).length, tokOff x.formula.tokens c, v,
              if c < j + S.tokens.length then tokOff x.formula.tokens j else par,
              tokOff x.formula.tokens (j + 1), cur', 0]⟩ := by
  set toks := x.formula.tokens
  set Tlen := (encFormula x.formula).length
  have hendCode : evalProgram.CodeAt 29 (endPosCode 29 5 6 38) := codeAt_of_prefix ⟨_, rfl⟩
  have hskipCode : evalProgram.CodeAt 40 (skipTokCode 40 4 27) := codeAt_of_prefix ⟨_, rfl⟩
  have hj_lt : j < toks.length := Nat.lt_trans hjc hc
  have hSj_le : j + S.tokens.length ≤ toks.length := by
    have hlen := congrArg List.length hdropS
    simp only [List.length_drop, List.length_append] at hlen
    omega
  have hj_off_lt : tokOff toks j < tokOff toks c := tokOff_strictMono toks hjc hc.le
  have hj_off_le : tokOff toks j ≤ B := (tokOff_le toks j).trans hB
  have hSend_le : tokOff toks (j + S.tokens.length) ≤ B :=
    (tokOff_le toks (j + S.tokens.length)).trans hB
  have hposB : tokOff toks c ≤ B := (tokOff_le toks c).trans hB
  have hb27 := bounded7 hB hposB hv hpar hj_off_le hcur hbal
  have h27_29 : evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨27, [Tlen, tokOff toks c, v, par, tokOff toks j, cur, bal]⟩
      ⟨29, [Tlen, tokOff toks c, v, par, tokOff toks j, tokOff toks j, bal]⟩ := by
    cp_step [hj_off_lt]
    cp_step
  have hend := reaches_endPosCode x (regs := [Tlen, tokOff toks c, v, par, tokOff toks j,
      tokOff toks j, bal]) hendCode (by decide) (by simp) (by simp)
    hdropS hSj_le hB (bounded7 hB hposB hv hpar hj_off_le hj_off_le hbal) rfl
  simp only [List.set_cons_succ, List.set_cons_zero] at hend
  set par' := if c < j + S.tokens.length then tokOff toks j else par
  have hpar'B : par' ≤ B := by
    dsimp only [par']
    split_ifs
    · exact hj_off_le
    · exact hpar
  have h38_40 : evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨38, [Tlen, tokOff toks c, v, par, tokOff toks j, tokOff toks (j + S.tokens.length), 0]⟩
      ⟨40, [Tlen, tokOff toks c, v, par', tokOff toks j,
            tokOff toks (j + S.tokens.length), 0]⟩ := by
    have hb38 := bounded7 hB hposB hv hpar hj_off_le hSend_le (Nat.zero_le B)
    by_cases hlt : c < j + S.tokens.length
    · have hoff_lt : tokOff toks c < tokOff toks (j + S.tokens.length) :=
        (tokOff_lt_iff toks hc.le hSj_le).mpr hlt
      simp only [par', hlt, ↓reduceIte]
      cp_step [hoff_lt]
      cp_step
    · have hoff_ge : ¬ tokOff toks c < tokOff toks (j + S.tokens.length) :=
        mt (tokOff_lt_iff toks hc.le hSj_le).mp hlt
      simp only [par', hlt, ↓reduceIte]
      cp_step [hoff_ge]
  have hskip := reaches_skipTokCode x
    (regs := [Tlen, tokOff toks c, v, par', tokOff toks j, tokOff toks (j + S.tokens.length), 0])
    hskipCode (by simp) hj_lt rfl hB
    (bounded7 hB hposB hv hpar'B hj_off_le hSend_le (Nat.zero_le B))
  simp only [List.set_cons_succ, List.set_cons_zero] at hskip
  exact ⟨tokOff toks (j + S.tokens.length), hSend_le,
    ((h27_29.trans hend).trans h38_40).trans hskip⟩

private theorem reaches_findParent_phase1 (x : FormulaValueInstance)
    {B p c v : ℕ} (hpc : p < c) (hc : c < x.formula.tokens.length)
    (hB : (encFormula x.formula).length ≤ B) (hv : v ≤ B) :
    ∀ j ≤ p, ∀ par cur bal, par ≤ B → cur ≤ B → bal ≤ B →
      ∃ par' cur' bal', par' ≤ B ∧ cur' ≤ B ∧ bal' ≤ B ∧
        evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
          ⟨27, [(encFormula x.formula).length, tokOff x.formula.tokens c, v, par,
                tokOff x.formula.tokens j, cur, bal]⟩
          ⟨27, [(encFormula x.formula).length, tokOff x.formula.tokens c, v, par',
                tokOff x.formula.tokens p, cur', bal']⟩ := by
  intro j hjp
  induction h : p - j generalizing j with
  | zero =>
    obtain rfl : j = p := by omega
    intro par cur bal hpar hcur hbal
    exact ⟨par, cur, bal, hpar, hcur, hbal, Reaches.refl _⟩
  | succ _ ih =>
    intro par cur bal hpar hcur hbal
    obtain ⟨S, suf, hdropS⟩ := exists_subtree_at x.formula j (by omega)
    obtain ⟨cur₁, hcur₁, hst⟩ :=
      reaches_findParent_step x (by omega) hc hdropS hB hv hpar hcur hbal
    have hpar₁ : (if c < j + S.tokens.length then tokOff x.formula.tokens j else par) ≤ B := by
      split_ifs
      · exact (tokOff_le _ j).trans hB
      · exact hpar
    obtain ⟨par', cur', bal', hpar', hcur', hbal', hrest⟩ :=
      ih (j + 1) (by omega) (by omega) _ cur₁ 0 hpar₁ hcur₁ (Nat.zero_le B)
    exact ⟨par', cur', bal', hpar', hcur', hbal', hst.trans hrest⟩

private theorem reaches_findParent_phase2 (x : FormulaValueInstance)
    {B p c v : ℕ} (hc : c < x.formula.tokens.length)
    (hbetween : ∀ j, p < j → j < c →
      ∀ (S : Formula Boolean.signature x.arity) (suf : List FormulaToken),
        x.formula.tokens.drop j = S.tokens ++ suf → j + S.tokens.length ≤ c)
    (hB : (encFormula x.formula).length ≤ B) (hv : v ≤ B) :
    ∀ j, p < j → j ≤ c → ∀ cur bal, cur ≤ B → bal ≤ B →
      ∃ cur' bal', cur' ≤ B ∧ bal' ≤ B ∧
        evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
          ⟨27, [(encFormula x.formula).length, tokOff x.formula.tokens c, v,
                tokOff x.formula.tokens p, tokOff x.formula.tokens j, cur, bal]⟩
          ⟨43, [(encFormula x.formula).length, tokOff x.formula.tokens c, v,
                tokOff x.formula.tokens p, tokOff x.formula.tokens c, cur', bal']⟩ := by
  intro j hpj hjc
  induction h : c - j generalizing j with
  | zero =>
    obtain rfl : j = c := by omega
    intro cur bal hcur hbal
    refine ⟨cur, bal, hcur, hbal, ?_⟩
    have hposB : tokOff x.formula.tokens j ≤ B := (tokOff_le _ j).trans hB
    have hparB : tokOff x.formula.tokens p ≤ B := (tokOff_le _ p).trans hB
    have hb := bounded7 hB hposB hv hparB hposB hcur hbal
    cp_step
  | succ _ ih =>
    intro cur bal hcur hbal
    obtain ⟨S, suf, hdropS⟩ := exists_subtree_at x.formula j (by omega)
    have hle_c : j + S.tokens.length ≤ c := hbetween j hpj (by omega) S suf hdropS
    have hparB : tokOff x.formula.tokens p ≤ B := (tokOff_le _ p).trans hB
    obtain ⟨cur₁, hcur₁, hst⟩ :=
      reaches_findParent_step x (by omega) hc hdropS hB hv hparB hcur hbal
    simp only [show ¬ c < j + S.tokens.length by omega, ↓reduceIte] at hst
    obtain ⟨cur', bal', hcur', hbal', hrest⟩ :=
      ih (j + 1) (by omega) (by omega) (by omega) cur₁ 0 hcur₁ (Nat.zero_le B)
    exact ⟨cur', bal', hcur', hbal', hst.trans hrest⟩

/-- Execution of `findParentCode` inside `evalProgram` for a non-root node `c` whose immediate
parent is `p < c`: finds `r3 = tokOff toks p` while preserving `Tlen`, `pos`, and `val`. -/
private theorem reaches_findParent (x : FormulaValueInstance)
    {B p c v r3 r4 r5 r6 : ℕ}
    {Gp : Formula Boolean.signature x.arity} {restp : List FormulaToken}
    (hpc : p < c) (hc : c < x.formula.tokens.length)
    (hdrop_p : x.formula.tokens.drop p = Gp.tokens ++ restp)
    (hc_in_p : c < p + Gp.tokens.length)
    (hbetween : ∀ j, p < j → j < c →
      ∀ (S : Formula Boolean.signature x.arity) (suf : List FormulaToken),
        x.formula.tokens.drop j = S.tokens ++ suf → j + S.tokens.length ≤ c)
    (hB : (encFormula x.formula).length ≤ B)
    (hv : v ≤ B) (hr3 : r3 ≤ B) (hr4 : r4 ≤ B) (hr5 : r5 ≤ B) (hr6 : r6 ≤ B) :
    ∃ r5' r6', r5' ≤ B ∧ r6' ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨25, [(encFormula x.formula).length, tokOff x.formula.tokens c, v, r3, r4, r5, r6]⟩
        ⟨43, [(encFormula x.formula).length, tokOff x.formula.tokens c, v,
              tokOff x.formula.tokens p, tokOff x.formula.tokens c, r5', r6']⟩ := by
  have hposB : tokOff x.formula.tokens c ≤ B := (tokOff_le _ c).trans hB
  have hinit : evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨25, [(encFormula x.formula).length, tokOff x.formula.tokens c, v, r3, r4, r5, r6]⟩
      ⟨27, [(encFormula x.formula).length, tokOff x.formula.tokens c, v, 0,
            tokOff x.formula.tokens 0, r5, r6]⟩ := by
    have hb25 := bounded7 hB hposB hv hr3 hr4 hr5 hr6
    cp_step
    have hb26 := bounded7 hB hposB hv (Nat.zero_le B) hr4 hr5 hr6
    cp_step [tokOff_zero]
  obtain ⟨par₁, cur₁, bal₁, hpar₁, hcur₁, hbal₁, hph1⟩ :=
    reaches_findParent_phase1 x hpc hc hB hv 0 (Nat.zero_le _) 0 r5 r6 (Nat.zero_le B) hr5 hr6
  obtain ⟨cur₂, hcur₂, hstp⟩ :=
    reaches_findParent_step x hpc hc hdrop_p hB hv hpar₁ hcur₁ hbal₁
  simp only [hc_in_p, ↓reduceIte] at hstp
  obtain ⟨cur', bal', hcur', hbal', hph2⟩ :=
    reaches_findParent_phase2 x hc hbetween hB hv (p + 1) (Nat.lt_succ_self p) hpc cur₂ 0 hcur₂
      (Nat.zero_le B)
  exact ⟨cur', bal', hcur', hbal', ((hinit.trans hph1).trans hstp).trans hph2⟩

/-- Ascend from a non-root child `c > 0` at `L_ASCEND = 21` to label `43` after locating its
immediate parent `p < c`. -/
private theorem reaches_ascend_to_parent (x : FormulaValueInstance)
    {B p c r3 r4 r5 r6 : ℕ} {v : Bool}
    {Gp : Formula Boolean.signature x.arity} {restp : List FormulaToken}
    (hpc : p < c) (hc : c < x.formula.tokens.length)
    (hdrop_p : x.formula.tokens.drop p = Gp.tokens ++ restp)
    (hc_in_p : c < p + Gp.tokens.length)
    (hbetween : ∀ j, p < j → j < c →
      ∀ (S : Formula Boolean.signature x.arity) (suf : List FormulaToken),
        x.formula.tokens.drop j = S.tokens ++ suf → j + S.tokens.length ≤ c)
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B)
    (hTlenB : (encFormula x.formula).length ≤ B)
    (hr3 : r3 ≤ B) (hr4 : r4 ≤ B) (hr5 : r5 ≤ B) (hr6 : r6 ≤ B) :
    ∃ r5' r6', r5' ≤ B ∧ r6' ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens c, v.toNat, r3, r4, r5, r6]⟩
        ⟨43, [(encFormula x.formula).length, tokOff x.formula.tokens c, v.toNat,
              tokOff x.formula.tokens p, tokOff x.formula.tokens c, r5', r6']⟩ := by
  have hpos_gt : 0 < tokOff x.formula.tokens c := by
    have := tokOff_strictMono x.formula.tokens (by omega : 0 < c) hc.le
    simpa only [tokOff_zero] using this
  have hvB : v.toNat ≤ B := (Bool.toNat_le v).trans (by omega)
  have hpcB : tokOff x.formula.tokens c ≤ B := (tokOff_le _ c).trans hTlenB
  have h21_25 : evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens c, v.toNat, r3, r4, r5, r6]⟩
      ⟨25, [(encFormula x.formula).length, tokOff x.formula.tokens c, v.toNat,
            r3, r4, r5, r6]⟩ := by
    have hb := bounded7 hTlenB hpcB hvB hr3 hr4 hr5 hr6
    cp_step [hpos_gt]
  obtain ⟨r5', r6', hr5', hr6', hpar⟩ := reaches_findParent x hpc hc hdrop_p hc_in_p hbetween
    hTlenB hvB hr3 hr4 hr5 hr6
  exact ⟨r5', r6', hr5', hr6', h21_25.trans hpar⟩

/-! #### Main structural induction for stackless Lynch (1977) evaluation -/

private theorem subtree_end_le_of_mem_leftChild {n : ℕ}
    {toks : List FormulaToken} {F0 F1 : Formula Boolean.signature n} {suf : List FormulaToken}
    {k j : ℕ} (hdrop0 : toks.drop (k + 1) = F0.tokens ++ (F1.tokens ++ suf))
    (hkj : k < j) (hjc2 : j < k + 1 + F0.tokens.length)
    {S : Formula Boolean.signature n} {suf' : List FormulaToken}
    (hdropj : toks.drop j = S.tokens ++ suf') :
    j + S.tokens.length ≤ k + 1 + F0.tokens.length := by
  have hsub_j : j - (k + 1) < F0.tokens.length := by omega
  obtain ⟨S', suf0, hS'⟩ := exists_subtree_at F0 (j - (k + 1)) hsub_j
  have hdrop_eq : toks.drop j = S'.tokens ++ (suf0 ++ F1.tokens ++ suf) := by
    have hd : toks.drop j = (toks.drop (k + 1)).drop (j - (k + 1)) := by
      rw [List.drop_drop, show k + 1 + (j - (k + 1)) = j by omega]
    rw [hd, hdrop0, List.drop_append_of_le_length hsub_j.le, hS',
      List.append_assoc, List.append_assoc]
  have hSS' : S = S' := (formula_tokens_append_inj (hdropj.symm.trans hdrop_eq)).1
  subst hSS'
  have hlen := congrArg List.length hS'
  simp only [List.length_drop, List.length_append] at hlen
  omega

/-- Second-child evaluation phase for `reaches_eval_binary`: starting at label `51` with `r1`
pointing to the left child `F0` of a binary gate `H` at `k`, advances `r1` to the right child `F1`
via `endPosCode`, evaluates `F1`, finds parent `k`, and returns to `L_ASCEND = 21` at `k` with
`val = (F1.eval Boolean.interpretation x.input).toNat`. -/
private theorem reaches_eval_rightChild (x : FormulaValueInstance) {B : ℕ}
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B)
    {F0 F1 H : Formula Boolean.signature x.arity}
    {k v0Nat r5₂ r6₂ : ℕ} {suf : List FormulaToken}
    (hlenH : H.tokens.length = F0.tokens.length + F1.tokens.length + 1)
    (hdrop : x.formula.tokens.drop k = H.tokens ++ suf)
    (hdrop0 : x.formula.tokens.drop (k + 1) = F0.tokens ++ (F1.tokens ++ suf))
    (hdrop1 : x.formula.tokens.drop (k + 1 + F0.tokens.length) = F1.tokens ++ suf)
    (hk : k + H.tokens.length ≤ x.formula.tokens.length)
    (hoff1 : tokOff x.formula.tokens k + 7 = tokOff x.formula.tokens (k + 1))
    (hbit3 : (encFormulaValue x)[2 * (tokOff x.formula.tokens k + 3) + 1]? = some true)
    (hv0B : v0Nat ≤ B) (hr5₂ : r5₂ ≤ B) (hr6₂ : r6₂ ≤ B)
    (ih1 : ∀ {k' r2' r3' r4' r5' r6' : ℕ} {suf' : List FormulaToken},
      x.formula.tokens.drop k' = F1.tokens ++ suf' →
      k' + F1.tokens.length ≤ x.formula.tokens.length →
      r2' ≤ B → r3' ≤ B → r4' ≤ B → r5' ≤ B → r6' ≤ B →
      ∃ r3o r4o r5o r6o, r3o ≤ B ∧ r4o ≤ B ∧ r5o ≤ B ∧ r6o ≤ B ∧
        evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
          ⟨2, [(encFormula x.formula).length, tokOff x.formula.tokens k',
            r2', r3', r4', r5', r6']⟩
          ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens k',
            (F1.eval Boolean.interpretation x.input).toNat, r3o, r4o, r5o, r6o]⟩) :
    ∃ r3' r4' r5' r6', r3' ≤ B ∧ r4' ≤ B ∧ r5' ≤ B ∧ r6' ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨51, [(encFormula x.formula).length, tokOff x.formula.tokens (k + 1), v0Nat,
          tokOff x.formula.tokens k, tokOff x.formula.tokens (k + 1), r5₂, r6₂]⟩
        ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens k,
          (F1.eval Boolean.interpretation x.input).toNat, r3', r4', r5', r6']⟩ := by
  set Tlen := (encFormula x.formula).length
  have hlen_w := length_encFormulaValue x
  have hTlenB : Tlen ≤ B := by omega
  have hendCode51 : evalProgram.CodeAt 51 (endPosCode 51 1 6 2) := codeAt_of_prefix ⟨_, rfl⟩
  have hpos0 := formula_tokens_pos F0
  have hpos1 := formula_tokens_pos F1
  have hpB : tokOff x.formula.tokens k ≤ B := (tokOff_le _ k).trans hTlenB
  have hp1B : tokOff x.formula.tokens (k + 1) ≤ B := (tokOff_le _ (k + 1)).trans hTlenB
  have hc2_lt : k + 1 + F0.tokens.length < x.formula.tokens.length := by omega
  have hp2B : tokOff x.formula.tokens (k + 1 + F0.tokens.length) ≤ B :=
    (tokOff_le _ (k + 1 + F0.tokens.length)).trans hTlenB
  set v1 := F1.eval Boolean.interpretation x.input
  have h51_2 := reaches_endPosCode x
    (regs := [Tlen, tokOff x.formula.tokens (k + 1), v0Nat, tokOff x.formula.tokens k,
              tokOff x.formula.tokens (k + 1), r5₂, r6₂])
    hendCode51 (by decide) (by simp) (by simp)
    hdrop0 (by omega) hTlenB (bounded7 hTlenB hp1B hv0B hpB hp1B hr5₂ hr6₂) rfl
  simp only [List.set_cons_succ, List.set_cons_zero] at h51_2
  obtain ⟨r3₃, r4₃, r5₃, r6₃, hr3₃, hr4₃, hr5₃, hr6₃, hsub1⟩ :=
    ih1 (k' := k + 1 + F0.tokens.length) (r2' := v0Nat) (r3' := tokOff x.formula.tokens k)
      (r4' := tokOff x.formula.tokens (k + 1)) (r5' := r5₂) (r6' := 0) (suf' := suf)
      hdrop1 (by omega) hv0B hpB hp1B hr5₂ (Nat.zero_le B)
  have hv1B : v1.toNat ≤ B := (Bool.toNat_le v1).trans (by omega)
  obtain ⟨r5₄, r6₄, hr5₄, hr6₄, hasc2⟩ := reaches_ascend_to_parent x
    (p := k) (c := k + 1 + F0.tokens.length) (v := v1) (Gp := H) (restp := suf)
    (by omega) hc2_lt hdrop (by omega)
    (fun j hkj hjc2 _ _ hdropj => subtree_end_le_of_mem_leftChild hdrop0 hkj hjc2 hdropj)
    hB hTlenB hr3₃ hr4₃ hr5₃ hr6₃
  have hright_lt : tokOff x.formula.tokens k + 7 <
      tokOff x.formula.tokens (k + 1 + F0.tokens.length) := by
    rw [hoff1]
    exact tokOff_strictMono x.formula.tokens (by omega) hc2_lt.le
  have h43_21 : evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨43, [Tlen, tokOff x.formula.tokens (k + 1 + F0.tokens.length), v1.toNat,
            tokOff x.formula.tokens k, tokOff x.formula.tokens (k + 1 + F0.tokens.length),
            r5₄, r6₄]⟩
      ⟨21, [Tlen, tokOff x.formula.tokens k, v1.toNat, tokOff x.formula.tokens k,
            tokOff x.formula.tokens (k + 1 + F0.tokens.length), r5₄, r6₄]⟩ := by
    have hb := bounded7 hTlenB hp2B hv1B hpB hp2B hr5₄ hr6₄
    cp_step [hbit3]
    cp_step [hright_lt]
    cp_step
  exact ⟨tokOff x.formula.tokens k, tokOff x.formula.tokens (k + 1 + F0.tokens.length), r5₄, r6₄,
    hpB, hp2B, hr5₄, hr6₄, ((h51_2.trans hsub1).trans hasc2).trans h43_21⟩

private theorem reaches_eval_binary_prefix (x : FormulaValueInstance) {B : ℕ}
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B)
    (hTlenB : (encFormula x.formula).length ≤ B)
    {isOr : Bool} {F0 F1 H : Formula Boolean.signature x.arity}
    {k r2 r3 r4 r5 r6 : ℕ} {suf : List FormulaToken}
    (hlenH : H.tokens.length = F0.tokens.length + F1.tokens.length + 1)
    (hklt : k < x.formula.tokens.length)
    (htk : x.formula.tokens[k] = if isOr then FormulaToken.or else FormulaToken.and)
    (hdrop : x.formula.tokens.drop k = H.tokens ++ suf)
    (hdrop0 : x.formula.tokens.drop (k + 1) = F0.tokens ++ (F1.tokens ++ suf))
    (hk : k + H.tokens.length ≤ x.formula.tokens.length)
    (hoff1 : tokOff x.formula.tokens k + 7 = tokOff x.formula.tokens (k + 1))
    (hr2 : r2 ≤ B) (hr3 : r3 ≤ B) (hr4 : r4 ≤ B) (hr5 : r5 ≤ B) (hr6 : r6 ≤ B)
    (ih0 : ∀ {k' r2' r3' r4' r5' r6' : ℕ} {suf' : List FormulaToken},
      x.formula.tokens.drop k' = F0.tokens ++ suf' →
      k' + F0.tokens.length ≤ x.formula.tokens.length →
      r2' ≤ B → r3' ≤ B → r4' ≤ B → r5' ≤ B → r6' ≤ B →
      ∃ r3o r4o r5o r6o, r3o ≤ B ∧ r4o ≤ B ∧ r5o ≤ B ∧ r6o ≤ B ∧
        evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
          ⟨2, [(encFormula x.formula).length, tokOff x.formula.tokens k',
            r2', r3', r4', r5', r6']⟩
          ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens k',
            (F0.eval Boolean.interpretation x.input).toNat, r3o, r4o, r5o, r6o]⟩) :
    ∃ r5₂ r6₂, r5₂ ≤ B ∧ r6₂ ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨2, [(encFormula x.formula).length, tokOff x.formula.tokens k, r2, r3, r4, r5, r6]⟩
        ⟨if isOr then 50 else 49,
          [(encFormula x.formula).length, tokOff x.formula.tokens (k + 1),
           (F0.eval Boolean.interpretation x.input).toNat,
           tokOff x.formula.tokens k, tokOff x.formula.tokens (k + 1), r5₂, r6₂]⟩ := by
  set Tlen := (encFormula x.formula).length
  have hpos0 := formula_tokens_pos F0
  have hpos1 := formula_tokens_pos F1
  have hpB : tokOff x.formula.tokens k ≤ B := (tokOff_le _ k).trans hTlenB
  have hp1B : tokOff x.formula.tokens (k + 1) ≤ B := (tokOff_le _ (k + 1)).trans hTlenB
  obtain ⟨hbit1, hbit3, hbit5⟩ := w_tok_bit_binary x hklt htk
  have hdesc : evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨2, [Tlen, tokOff x.formula.tokens k, r2, r3, r4, r5, r6]⟩
      ⟨2, [Tlen, tokOff x.formula.tokens (k + 1), r2, r3, r4, r5, r6]⟩ := by
    have hb := bounded7 hTlenB hpB hr2 hr3 hr4 hr5 hr6
    cp_step [hbit1]
    cp_step [hbit3]
    cp_step [hoff1]
  set v0 := F0.eval Boolean.interpretation x.input
  obtain ⟨r3₁, r4₁, r5₁, r6₁, hr3₁, hr4₁, hr5₁, hr6₁, hsub0⟩ :=
    ih0 (k' := k + 1) (r2' := r2) (r3' := r3) (r4' := r4) (r5' := r5) (r6' := r6)
      (suf' := F1.tokens ++ suf) hdrop0 (by omega) hr2 hr3 hr4 hr5 hr6
  have hv0B : v0.toNat ≤ B := (Bool.toNat_le v0).trans (by omega)
  obtain ⟨r5₂, r6₂, hr5₂, hr6₂, hasc1⟩ := reaches_ascend_to_parent x
    (p := k) (c := k + 1) (v := v0) (Gp := H) (restp := suf)
    (Nat.lt_succ_self k) (by omega) hdrop (by omega)
    (fun j h1 h2 => by omega) hB hTlenB hr3₁ hr4₁ hr5₁ hr6₁
  have h43_disp : evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨43, [Tlen, tokOff x.formula.tokens (k + 1), v0.toNat, tokOff x.formula.tokens k,
            tokOff x.formula.tokens (k + 1), r5₂, r6₂]⟩
      ⟨if isOr then 50 else 49,
        [Tlen, tokOff x.formula.tokens (k + 1), v0.toNat, tokOff x.formula.tokens k,
         tokOff x.formula.tokens (k + 1), r5₂, r6₂]⟩ := by
    have hb := bounded7 hTlenB hp1B hv0B hpB hp1B hr5₂ hr6₂
    cp_step [hbit3]
    cp_step [hoff1]
    cases isOr
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cp_step [hbit5]
    · simp only [↓reduceIte]
      cp_step [hbit5]
  exact ⟨r5₂, r6₂, hr5₂, hr6₂, ((hdesc.trans hsub0).trans hasc1).trans h43_disp⟩

private theorem reaches_eval_binary_dispatch (x : FormulaValueInstance) {B : ℕ}
    {isOr v0 : Bool} {k r5₂ r6₂ : ℕ}
    (hb : ∀ r ∈ [(encFormula x.formula).length, tokOff x.formula.tokens (k + 1), v0.toNat,
        tokOff x.formula.tokens k, tokOff x.formula.tokens (k + 1), r5₂, r6₂], r ≤ B) :
    (v0 = isOr →
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨if isOr then 50 else 49,
          [(encFormula x.formula).length, tokOff x.formula.tokens (k + 1), v0.toNat,
           tokOff x.formula.tokens k, tokOff x.formula.tokens (k + 1), r5₂, r6₂]⟩
        ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens k, v0.toNat,
              tokOff x.formula.tokens k, tokOff x.formula.tokens (k + 1), r5₂, r6₂]⟩) ∧
    (v0 = !isOr →
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨if isOr then 50 else 49,
          [(encFormula x.formula).length, tokOff x.formula.tokens (k + 1), v0.toNat,
           tokOff x.formula.tokens k, tokOff x.formula.tokens (k + 1), r5₂, r6₂]⟩
        ⟨51, [(encFormula x.formula).length, tokOff x.formula.tokens (k + 1), v0.toNat,
              tokOff x.formula.tokens k, tokOff x.formula.tokens (k + 1), r5₂, r6₂]⟩) := by
  constructor
  · rintro rfl
    cases v0
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false] at hb ⊢
      cp_step
      cp_step
    · simp only [↓reduceIte, Bool.toNat_true] at hb ⊢
      cp_step
      cp_step
  · rintro rfl
    cases isOr
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.toNat_true] at hb ⊢
      cp_step
    · simp only [↓reduceIte, Bool.not_true, Bool.toNat_false] at hb ⊢
      cp_step

/-- Shared binary-gate evaluation step for `reaches_eval_subtree` (handles both `.and` with
`isOr = false` and `.or` with `isOr = true`, including Lynch short-circuiting on the left child). -/
private theorem reaches_eval_binary (x : FormulaValueInstance) {B : ℕ}
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B)
    {isOr : Bool} {F0 F1 H : Formula Boolean.signature x.arity}
    {k r2 r3 r4 r5 r6 : ℕ} {suf : List FormulaToken}
    (htok : H.tokens = (if isOr then FormulaToken.or else FormulaToken.and) ::
      (F0.tokens ++ F1.tokens))
    (heval_eq : H.eval Boolean.interpretation x.input =
      if isOr then (F0.eval Boolean.interpretation x.input ||
          F1.eval Boolean.interpretation x.input)
        else (F0.eval Boolean.interpretation x.input &&
          F1.eval Boolean.interpretation x.input))
    (hdrop : x.formula.tokens.drop k = H.tokens ++ suf)
    (hk : k + H.tokens.length ≤ x.formula.tokens.length)
    (hr2 : r2 ≤ B) (hr3 : r3 ≤ B) (hr4 : r4 ≤ B) (hr5 : r5 ≤ B) (hr6 : r6 ≤ B)
    (ih0 : ∀ {k' r2' r3' r4' r5' r6' : ℕ} {suf' : List FormulaToken},
      x.formula.tokens.drop k' = F0.tokens ++ suf' →
      k' + F0.tokens.length ≤ x.formula.tokens.length →
      r2' ≤ B → r3' ≤ B → r4' ≤ B → r5' ≤ B → r6' ≤ B →
      ∃ r3o r4o r5o r6o, r3o ≤ B ∧ r4o ≤ B ∧ r5o ≤ B ∧ r6o ≤ B ∧
        evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
          ⟨2, [(encFormula x.formula).length, tokOff x.formula.tokens k',
            r2', r3', r4', r5', r6']⟩
          ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens k',
            (F0.eval Boolean.interpretation x.input).toNat, r3o, r4o, r5o, r6o]⟩)
    (ih1 : ∀ {k' r2' r3' r4' r5' r6' : ℕ} {suf' : List FormulaToken},
      x.formula.tokens.drop k' = F1.tokens ++ suf' →
      k' + F1.tokens.length ≤ x.formula.tokens.length →
      r2' ≤ B → r3' ≤ B → r4' ≤ B → r5' ≤ B → r6' ≤ B →
      ∃ r3o r4o r5o r6o, r3o ≤ B ∧ r4o ≤ B ∧ r5o ≤ B ∧ r6o ≤ B ∧
        evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
          ⟨2, [(encFormula x.formula).length, tokOff x.formula.tokens k',
            r2', r3', r4', r5', r6']⟩
          ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens k',
            (F1.eval Boolean.interpretation x.input).toNat, r3o, r4o, r5o, r6o]⟩) :
    ∃ r3' r4' r5' r6', r3' ≤ B ∧ r4' ≤ B ∧ r5' ≤ B ∧ r6' ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨2, [(encFormula x.formula).length, tokOff x.formula.tokens k, r2, r3, r4, r5, r6]⟩
        ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens k,
          (H.eval Boolean.interpretation x.input).toNat, r3', r4', r5', r6']⟩ := by
  have hlen_w := length_encFormulaValue x
  have hTlenB : (encFormula x.formula).length ≤ B := by omega
  have hlenH : H.tokens.length = F0.tokens.length + F1.tokens.length + 1 := by
    rw [htok, List.length_cons, List.length_append]
  have hklt : k < x.formula.tokens.length := by omega
  obtain ⟨htk, hdrop0⟩ := tokens_drop_cons hklt (htok ▸ hdrop)
  rw [List.append_assoc] at hdrop0
  have hdrop1 : x.formula.tokens.drop (k + 1 + F0.tokens.length) = F1.tokens ++ suf := by
    rw [← List.drop_drop, hdrop0, List.drop_left]
  have hoff1 : tokOff x.formula.tokens k + 7 = tokOff x.formula.tokens (k + 1) := by
    rw [tokOff_succ _ hklt, htk]
    cases isOr <;> simp [encFormulaToken]
  have hpB : tokOff x.formula.tokens k ≤ B := (tokOff_le _ k).trans hTlenB
  have hp1B : tokOff x.formula.tokens (k + 1) ≤ B := (tokOff_le _ (k + 1)).trans hTlenB
  obtain ⟨-, hbit3, -⟩ := w_tok_bit_binary x hklt htk
  obtain ⟨r5₂, r6₂, hr5₂, hr6₂, hpref⟩ :=
    reaches_eval_binary_prefix x hB hTlenB hlenH hklt htk hdrop hdrop0 hk hoff1
      hr2 hr3 hr4 hr5 hr6 ih0
  set v0 := F0.eval Boolean.interpretation x.input
  set v1 := F1.eval Boolean.interpretation x.input
  have hv0B : v0.toNat ≤ B := (Bool.toNat_le v0).trans (by omega)
  have hbDisp := bounded7 hTlenB hp1B hv0B hpB hp1B hr5₂ hr6₂
  have hdisp := reaches_eval_binary_dispatch x (isOr := isOr) (v0 := v0) hbDisp
  by_cases hsc_cond : v0 = isOr
  · have hval_sc : H.eval Boolean.interpretation x.input = v0 := by
      rw [heval_eq]
      cases isOr <;> simp [v0, hsc_cond]
    exact ⟨tokOff x.formula.tokens k, tokOff x.formula.tokens (k + 1), r5₂, r6₂,
      hpB, hp1B, hr5₂, hr6₂, hval_sc ▸ hpref.trans (hdisp.1 hsc_cond)⟩
  · have hv0_ne : v0 = !isOr := by cases isOr <;> cases hv0 : v0 <;> simp_all
    obtain ⟨r3', r4', r5', r6', hr3', hr4', hr5', hr6', hright⟩ :=
      reaches_eval_rightChild x hB hlenH hdrop hdrop0 hdrop1 hk hoff1 hbit3 hv0B hr5₂ hr6₂ ih1
    have hval_r : H.eval Boolean.interpretation x.input = v1 := by
      rw [heval_eq]
      cases isOr <;> simp [v0, v1, hv0_ne]
    exact ⟨r3', r4', r5', r6', hr3', hr4', hr5', hr6',
      hval_r ▸ (hpref.trans (hdisp.2 hv0_ne)).trans hright⟩

private theorem reaches_eval_input (x : FormulaValueInstance) {B k r2 r3 r4 r5 r6 : ℕ}
    {i : Fin x.arity} {suf : List FormulaToken}
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B)
    (hTlenB : (encFormula x.formula).length ≤ B)
    (hdrop : x.formula.tokens.drop k =
      (Formula.input i : Formula Boolean.signature x.arity).tokens ++ suf)
    (hk : k + (Formula.input i : Formula Boolean.signature x.arity).tokens.length ≤
      x.formula.tokens.length)
    (hr2 : r2 ≤ B) (hr3 : r3 ≤ B) (hr4 : r4 ≤ B) (hr5 : r5 ≤ B) (hr6 : r6 ≤ B) :
    ∃ r3' r4' r5' r6', r3' ≤ B ∧ r4' ≤ B ∧ r5' ≤ B ∧ r6' ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨2, [(encFormula x.formula).length, tokOff x.formula.tokens k, r2, r3, r4, r5, r6]⟩
        ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens k,
              ((Formula.input i : Formula Boolean.signature x.arity).eval
                Boolean.interpretation x.input).toNat, r3', r4', r5', r6']⟩ := by
  have hklt : k < x.formula.tokens.length := by
    simp only [Formula.tokens, List.length_singleton] at hk
    omega
  obtain ⟨htk, -⟩ := tokens_drop_cons hklt (by simpa only [Formula.tokens] using hdrop)
  obtain ⟨hbit1, hbit3⟩ := w_tok_bit_input x hklt htk
  have hb := bounded7 hTlenB ((tokOff_le _ k).trans hTlenB) hr2 hr3 hr4 hr5 hr6
  have h2_10 : evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨2, [(encFormula x.formula).length, tokOff x.formula.tokens k, r2, r3, r4, r5, r6]⟩
      ⟨10, [(encFormula x.formula).length, tokOff x.formula.tokens k, r2, r3, r4, r5, r6]⟩ := by
    cp_step [hbit1]
    cp_step [hbit3]
  obtain ⟨r3', r4', r5', hr3', hr4', hr5', hread⟩ :=
    reaches_readInput x hklt htk hB hr2 hr3 hr4 hr5 hr6
  exact ⟨r3', r4', r5', r6, hr3', hr4', hr5', hr6, h2_10.trans hread⟩

private theorem reaches_eval_const (x : FormulaValueInstance) {B k r2 r3 r4 r5 r6 : ℕ}
    {c : Bool}
    {args : Fin (Boolean.signature.Arity (Boolean.Op.const c)) → Formula Boolean.signature x.arity}
    {suf : List FormulaToken}
    (hTlenB : (encFormula x.formula).length ≤ B)
    (hdrop : x.formula.tokens.drop k =
      (Formula.gate (σ := Boolean.signature) (Boolean.Op.const c) args).tokens ++ suf)
    (hk : k + (Formula.gate (σ := Boolean.signature) (Boolean.Op.const c) args).tokens.length ≤
      x.formula.tokens.length)
    (hr2 : r2 ≤ B) (hr3 : r3 ≤ B) (hr4 : r4 ≤ B) (hr5 : r5 ≤ B) (hr6 : r6 ≤ B) :
    ∃ r3' r4' r5' r6', r3' ≤ B ∧ r4' ≤ B ∧ r5' ≤ B ∧ r6' ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨2, [(encFormula x.formula).length, tokOff x.formula.tokens k, r2, r3, r4, r5, r6]⟩
        ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens k,
              ((Formula.gate (σ := Boolean.signature) (Boolean.Op.const c) args).eval
                Boolean.interpretation x.input).toNat, r3', r4', r5', r6']⟩ := by
  have hklt : k < x.formula.tokens.length := by
    simp only [Formula.tokens, List.length_singleton] at hk
    omega
  obtain ⟨htk, -⟩ := tokens_drop_cons hklt (by simpa only [Formula.tokens] using hdrop)
  obtain ⟨hbit1, hbit3, hbit5⟩ := w_tok_bit_const x hklt htk
  have hb := bounded7 hTlenB ((tokOff_le _ k).trans hTlenB) hr2 hr3 hr4 hr5 hr6
  refine ⟨r3, r4, r5, r6, hr3, hr4, hr5, hr6, ?_⟩
  cases c
  · cp_step [hbit1]
    cp_step [hbit3]
    cp_step [hbit5]
    cp_step [Formula.eval_gate, Boolean.interpretation, Bool.toNat_false]
  · cp_step [hbit1]
    cp_step [hbit3]
    cp_step [hbit5]
    cp_step [Formula.eval_gate, Boolean.interpretation, Bool.toNat_true]

private theorem reaches_eval_not (x : FormulaValueInstance) {B k r2 r3 r4 r5 r6 : ℕ}
    {args : Fin (Boolean.signature.Arity Boolean.Op.not) → Formula Boolean.signature x.arity}
    {suf : List FormulaToken}
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B)
    (hTlenB : (encFormula x.formula).length ≤ B)
    (hdrop : x.formula.tokens.drop k =
      (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).tokens ++ suf)
    (hk : k + (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).tokens.length ≤
      x.formula.tokens.length)
    (hr2 : r2 ≤ B) (hr3 : r3 ≤ B) (hr4 : r4 ≤ B) (hr5 : r5 ≤ B) (hr6 : r6 ≤ B)
    (ih : ∀ {k' r2' r3' r4' r5' r6' : ℕ} {suf' : List FormulaToken},
      x.formula.tokens.drop k' = (args 0).tokens ++ suf' →
      k' + (args 0).tokens.length ≤ x.formula.tokens.length →
      r2' ≤ B → r3' ≤ B → r4' ≤ B → r5' ≤ B → r6' ≤ B →
      ∃ r3o r4o r5o r6o, r3o ≤ B ∧ r4o ≤ B ∧ r5o ≤ B ∧ r6o ≤ B ∧
        evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
          ⟨2, [(encFormula x.formula).length, tokOff x.formula.tokens k',
            r2', r3', r4', r5', r6']⟩
          ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens k',
            ((args 0).eval Boolean.interpretation x.input).toNat, r3o, r4o, r5o, r6o]⟩) :
    ∃ r3' r4' r5' r6', r3' ≤ B ∧ r4' ≤ B ∧ r5' ≤ B ∧ r6' ≤ B ∧
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨2, [(encFormula x.formula).length, tokOff x.formula.tokens k, r2, r3, r4, r5, r6]⟩
        ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens k,
              ((Formula.gate (σ := Boolean.signature) Boolean.Op.not args).eval
                Boolean.interpretation x.input).toNat, r3', r4', r5', r6']⟩ := by
  set Tlen := (encFormula x.formula).length
  simp only [Formula.tokens, List.length_cons] at hk
  have hklt : k < x.formula.tokens.length := by omega
  obtain ⟨htk, hdrop0⟩ := tokens_drop_cons hklt (by simpa only [Formula.tokens] using hdrop)
  have hoff1 : tokOff x.formula.tokens k + 5 = tokOff x.formula.tokens (k + 1) := by
    rw [tokOff_succ x.formula.tokens hklt, htk]
    simp [encFormulaToken]
  have hpB : tokOff x.formula.tokens k ≤ B := (tokOff_le _ k).trans hTlenB
  have hp1B : tokOff x.formula.tokens (k + 1) ≤ B := (tokOff_le _ (k + 1)).trans hTlenB
  have hpos0 := formula_tokens_pos (args 0)
  obtain ⟨hbit1, hbit3⟩ := w_tok_bit_not x hklt htk
  have hdesc : evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨2, [Tlen, tokOff x.formula.tokens k, r2, r3, r4, r5, r6]⟩
      ⟨2, [Tlen, tokOff x.formula.tokens (k + 1), r2, r3, r4, r5, r6]⟩ := by
    have hb := bounded7 hTlenB hpB hr2 hr3 hr4 hr5 hr6
    cp_step [hbit1]
    cp_step [hbit3]
    cp_step [hoff1]
  set v0 := (args 0).eval Boolean.interpretation x.input
  obtain ⟨r3₁, r4₁, r5₁, r6₁, hr3₁, hr4₁, hr5₁, hr6₁, hsub⟩ :=
    ih (k' := k + 1) (r2' := r2) (r3' := r3) (r4' := r4) (r5' := r5) (r6' := r6) (suf' := suf)
      hdrop0 (by omega) hr2 hr3 hr4 hr5 hr6
  have hv0B : v0.toNat ≤ B := (Bool.toNat_le v0).trans (by omega)
  have hc_in_p : k + 1 <
      k + (Formula.gate (σ := Boolean.signature) Boolean.Op.not args).tokens.length := by
    simp only [Formula.tokens, List.length_cons]
    omega
  obtain ⟨r5₂, r6₂, hr5₂, hr6₂, hasc⟩ := reaches_ascend_to_parent x
    (p := k) (c := k + 1) (v := v0)
    (Gp := Formula.gate (σ := Boolean.signature) Boolean.Op.not args) (restp := suf)
    (Nat.lt_succ_self k) (by omega) hdrop hc_in_p
    (fun j h1 h2 => by omega) hB hTlenB hr3₁ hr4₁ hr5₁ hr6₁
  have hnot_eq : 1 - v0.toNat = (!v0).toNat := by cases v0 <;> rfl
  have h43_21 : evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      ⟨43, [Tlen, tokOff x.formula.tokens (k + 1), v0.toNat, tokOff x.formula.tokens k,
            tokOff x.formula.tokens (k + 1), r5₂, r6₂]⟩
      ⟨21, [Tlen, tokOff x.formula.tokens k, (!v0).toNat, tokOff x.formula.tokens k,
            tokOff x.formula.tokens (k + 1), r5₂, r6₂]⟩ := by
    have hb43 := bounded7 hTlenB hp1B hv0B hpB hp1B hr5₂ hr6₂
    cp_step [hbit3]
    cp_step
    have hb45 := bounded7 hTlenB hpB hv0B hpB hp1B hr5₂ hr6₂
    cp_step [hnot_eq]
  exact ⟨tokOff x.formula.tokens k, tokOff x.formula.tokens (k + 1), r5₂, r6₂, hpB, hp1B,
    hr5₂, hr6₂, ((hdesc.trans hsub).trans hasc).trans h43_21⟩

/-- **Core subtree evaluation invariant**: starting at `L_ENTER = 2` with `r1` pointing to the
prefix offset of any subformula `G` inside `x.formula`, `evalProgram` evaluates `G` without a
recursion stack and reaches `L_ASCEND = 21` with `r1` restored to the root of `G` and
`r2 = (G.eval Boolean.interpretation x.input).toNat`. -/
private theorem reaches_eval_subtree (x : FormulaValueInstance) {B : ℕ}
    (hB : 2 * (encFormulaValue x).length + 1 ≤ B)
    (G : Formula Boolean.signature x.arity) :
    ∀ {k r2 r3 r4 r5 r6 : ℕ} {suf : List FormulaToken},
      x.formula.tokens.drop k = G.tokens ++ suf →
      k + G.tokens.length ≤ x.formula.tokens.length →
      r2 ≤ B → r3 ≤ B → r4 ≤ B → r5 ≤ B → r6 ≤ B →
      ∃ r3' r4' r5' r6', r3' ≤ B ∧ r4' ≤ B ∧ r5' ≤ B ∧ r6' ≤ B ∧
        evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
          ⟨2, [(encFormula x.formula).length, tokOff x.formula.tokens k, r2, r3, r4, r5, r6]⟩
          ⟨21, [(encFormula x.formula).length, tokOff x.formula.tokens k,
                (G.eval Boolean.interpretation x.input).toNat, r3', r4', r5', r6']⟩ := by
  have hlen_w := length_encFormulaValue x
  have hTlenB : (encFormula x.formula).length ≤ B := by omega
  induction G with
  | input _ =>
    intro _ _ _ _ _ _ _ hdrop hk hr2 hr3 hr4 hr5 hr6
    exact reaches_eval_input x hB hTlenB hdrop hk hr2 hr3 hr4 hr5 hr6
  | gate op args ih =>
    cases op with
    | const _ =>
      intro _ _ _ _ _ _ _ hdrop hk hr2 hr3 hr4 hr5 hr6
      exact reaches_eval_const x hTlenB hdrop hk hr2 hr3 hr4 hr5 hr6
    | not =>
      intro _ _ _ _ _ _ _ hdrop hk hr2 hr3 hr4 hr5 hr6
      exact reaches_eval_not x hB hTlenB hdrop hk hr2 hr3 hr4 hr5 hr6 (ih 0)
    | and =>
      intro _ _ _ _ _ _ _ hdrop hk hr2 hr3 hr4 hr5 hr6
      exact reaches_eval_binary x hB (isOr := false) rfl rfl hdrop hk hr2 hr3 hr4 hr5 hr6
        (ih 0) (ih 1)
    | or =>
      intro _ _ _ _ _ _ _ hdrop hk hr2 hr3 hr4 hr5 hr6
      exact reaches_eval_binary x hB (isOr := true) rfl rfl hdrop hk hr2 hr3 hr4 hr5 hr6
        (ih 0) (ih 1)

private theorem reaches_evalProgram_scanTlen (x : FormulaValueInstance) {B : ℕ}
    (hTlenB : (encFormula x.formula).length ≤ B) :
    ∀ j ≤ (encFormula x.formula).length,
      evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
        ⟨0, [j, 0, 0, 0, 0, 0, 0]⟩ ⟨2, [(encFormula x.formula).length, 0, 0, 0, 0, 0, 0]⟩ := by
  set Tlen := (encFormula x.formula).length
  intro j hj
  induction h : Tlen - j generalizing j with
  | zero =>
    obtain rfl : j = Tlen := by omega
    have hend : (encFormulaValue x)[2 * Tlen]? = some false := by
      rw [encFormulaValue_apply]
      exact getElem?_delimit_append_length (encFormula x.formula) (List.ofFn x.input)
    have hb := bounded7 hTlenB (Nat.zero_le B) (Nat.zero_le B) (Nat.zero_le B)
      (Nat.zero_le B) (Nat.zero_le B) (Nat.zero_le B)
    cp_step [hend]
  | succ _ ih =>
    have hjlt : j < Tlen := by omega
    have hmark : (encFormulaValue x)[2 * j]? = some true := by
      rw [encFormulaValue_apply]
      exact (getElem?_delimit_append (encFormula x.formula) (List.ofFn x.input) hjlt).1
    have hb := bounded7 (by omega : j ≤ B) (Nat.zero_le B) (Nat.zero_le B) (Nat.zero_le B)
      (Nat.zero_le B) (Nat.zero_le B) (Nat.zero_le B)
    cp_step [hmark]
    cp_step
    exact ih (j + 1) (by omega) (by omega)

/-- Full run of `evalProgram` on `encFormulaValue x`: counts `Tlen`, evaluates the root formula
at offset `0`, and halts with `encBool (x.formula.eval Boolean.interpretation x.input)`. -/
private theorem reaches_evalProgram (x : FormulaValueInstance) :
    ∃ s, evalProgram.Reaches (encFormulaValue x)
        (evalProgram.Running (((encFormulaValue x).length + 1) ^ 2)) evalProgram.init s ∧
      evalProgram.instr s.label = .halt (encBool (x.formula.eval Boolean.interpretation x.input)) ∧
      ∀ r ∈ s.regs, r ≤ ((encFormulaValue x).length + 1) ^ 2 := by
  set B := ((encFormulaValue x).length + 1) ^ 2
  set Tlen := (encFormula x.formula).length
  have hB : 2 * (encFormulaValue x).length + 1 ≤ B := by
    dsimp only [B]
    nlinarith
  have hlen_w := length_encFormulaValue x
  have hTlenB : Tlen ≤ B := by omega
  obtain ⟨r3', r4', r5', r6', hr3', hr4', hr5', hr6', heval⟩ :=
    reaches_eval_subtree x hB x.formula (k := 0) (r2 := 0) (r3 := 0) (r4 := 0) (r5 := 0) (r6 := 0)
      (suf := []) (by simp) (by simp) (Nat.zero_le B) (Nat.zero_le B) (Nat.zero_le B)
      (Nat.zero_le B) (Nat.zero_le B)
  simp only [tokOff_zero] at heval
  set v := x.formula.eval Boolean.interpretation x.input
  have hvB : v.toNat ≤ B := (Bool.toNat_le v).trans (by omega)
  have hb21 := bounded7 hTlenB (Nat.zero_le B) hvB hr3' hr4' hr5' hr6'
  have hhead : evalProgram.Reaches (encFormulaValue x) (evalProgram.Running B)
      evalProgram.init ⟨21, [Tlen, 0, v.toNat, r3', r4', r5', r6']⟩ :=
    (reaches_evalProgram_scanTlen x hTlenB 0 (Nat.zero_le _)).trans heval
  cases hv : v
  · have hhalt24 : evalProgram.instr 24 = .halt [false] := rfl
    rw [hv, Bool.toNat_false] at hhead hb21
    refine ⟨⟨24, [Tlen, 0, 0, r3', r4', r5', r6']⟩, ?_, ?_, hb21⟩
    · refine hhead.trans ?_
      cp_step
      cp_step
    · simpa only [v, hv, encBool_apply] using hhalt24
  · have hhalt23 : evalProgram.instr 23 = .halt [true] := rfl
    rw [hv, Bool.toNat_true] at hhead hb21
    refine ⟨⟨23, [Tlen, 0, 1, r3', r4', r5', r6']⟩, ?_, ?_, hb21⟩
    · refine hhead.trans ?_
      cp_step
      cp_step
    · simpa only [v, hv, encBool_apply] using hhalt23

/-! #### Finite-state transducer for monotonicity (`Formula.IsMonotone`) -/

/-- States of the 7-state DFA checking whether a prefix-token-encoded formula contains no `.not`
token (`frame [true, false]`). -/
private inductive MonoState where
  | tokStart
  | bit0
  | afterOne
  | bit1
  | skipMark
  | skipData
  | bad
  deriving DecidableEq

private instance : Fintype MonoState :=
  ⟨{.tokStart, .bit0, .afterOne, .bit1, .skipMark, .skipData, .bad},
    fun s => by cases s <;> simp⟩

private def monoStep : MonoState → Bool → MonoState
  | .bad, _ => .bad
  | .tokStart, true => .bit0
  | .tokStart, false => .tokStart
  | .bit0, false => .skipMark
  | .bit0, true => .afterOne
  | .afterOne, true => .bit1
  | .afterOne, false => .tokStart
  | .bit1, false => .bad
  | .bit1, true => .skipMark
  | .skipMark, true => .skipData
  | .skipMark, false => .tokStart
  | .skipData, _ => .skipMark

private theorem foldl_monoStep_bad (w : List Bool) : w.foldl monoStep .bad = .bad := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [monoStep] using ih

private theorem foldl_monoStep_skipMark_frame (w : List Bool) :
    (delimit w).foldl monoStep .skipMark = .tokStart := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [delimit_cons, monoStep] using ih

private theorem foldl_monoStep_encFormula {n : ℕ} (F : Formula Boolean.signature n) :
    (encFormula F).foldl monoStep .tokStart = if F.isMonotone then .tokStart else .bad := by
  induction F with
  | input i =>
    simp only [encFormula_apply, Formula.tokens, encList_cons, encList_nil, List.append_nil,
      encFormulaToken, Function.Embedding.coeFn_mk, delimit_cons,
      List.foldl_cons, monoStep, foldl_monoStep_skipMark_frame, Formula.isMonotone, ↓reduceIte]
  | gate op args ih =>
    cases op with
    | const c =>
      cases c <;>
        simp [encFormula_apply, Formula.tokens, encFormulaToken,
          delimit_cons, delimit_nil, monoStep, Formula.isMonotone]
    | not =>
      simp only [encFormula_apply, Formula.tokens, encList_cons, List.foldl_append,
        encFormulaToken, Function.Embedding.coeFn_mk, delimit_cons,
        delimit_nil, List.foldl_cons, List.foldl_nil, monoStep, foldl_monoStep_bad,
        Formula.isMonotone, Bool.false_eq_true, ↓reduceIte]
    | and | or =>
      simp only [encFormula_apply, Formula.tokens, encList_cons, encList_append,
        List.foldl_append, Formula.isMonotone]
      rw [show (delimit (encFormulaToken _)).foldl monoStep .tokStart = .tokStart by decide,
        ← encFormula_apply, ih 0]
      rcases Bool.eq_false_or_eq_true (args 0).isMonotone with h0 | h0
      · simp [h0, ← encFormula_apply, ih 1]
      · simp [h0, foldl_monoStep_bad]

private theorem computableInLogSpace_isMonotone :
    ComputableInLogSpace (fun x : FormulaValueInstance => x.formula.isMonotone)
      encFormulaValue encBool := by
  have hproj : ComputableInLogSpace (fun x : FormulaValueInstance => encFormula x.formula)
      encFormulaValue encBits :=
    ComputableInLogSpace.of_undelimit fun x => by
      simp [encFormulaValue_apply, undelimit_delimit_append]
  have hdfa : ComputableInLogSpace (fun w : List Bool => decide (w.foldl monoStep .tokStart ≠ .bad))
      encBits encBool :=
    ComputableInLogSpace.of_foldl_bool .tokStart monoStep (fun s => decide (s ≠ .bad)) fun _ => rfl
  refine (hdfa.comp hproj).congr_fun fun x => ?_
  simp only [Function.comp_apply, foldl_monoStep_encFormula]
  cases x.formula.isMonotone <;> rfl

end FormulaValue

/-! ### Headline theorems -/

/-- **Evaluating an arbitrary De Morgan Boolean formula is computable in deterministic logarithmic
space** [Lynch1977]. Works on arbitrary unbalanced (linear-depth) formulas without a recursion
stack. -/
@[fun_prop]
theorem computableInLogSpace_evalFormula :
    ComputableInLogSpace
      (fun x : FormulaValueInstance => x.formula.eval Boolean.interpretation x.input)
      encFormulaValue encBool :=
  FormulaValue.evalProgram.computableInLogSpace_of_reaches 2 FormulaValue.reaches_evalProgram

/-- **Lynch (1977)**: Deterministic logarithmic-space evaluation of arbitrary (possibly deeply
unbalanced) De Morgan Boolean formulas (`FormulaValue ∈ L`) [Lynch1977]. -/
theorem formulaValue_mem_L : FormulaValue ∈ L encFormulaValue :=
  ⟨fun x => x.formula.eval Boolean.interpretation x.input,
    computableInLogSpace_evalFormula, fun _ => Iff.rfl⟩

/-- **Monotone formula evaluation is in `L`**, on the same general encoding `encFormulaValue`
[Lynch1977]. -/
theorem monotoneFormulaValue_mem_L : MonotoneFormulaValue ∈ L encFormulaValue := by
  refine ⟨fun x => x.formula.eval Boolean.interpretation x.input && x.formula.isMonotone,
    ComputableInLogSpace.bool_and computableInLogSpace_evalFormula
      FormulaValue.computableInLogSpace_isMonotone, fun x => ?_⟩
  simp only [mem_MonotoneFormulaValue, mem_FormulaValue, Bool.and_eq_true,
    Formula.isMonotone_eq_true_iff]

/-- **Boolean formula evaluation is in `P`**, directly from `FormulaValue ∈ L ⊆ P`. -/
theorem formulaValue_mem_P : FormulaValue ∈ P encFormulaValue :=
  L_subset_P formulaValue_mem_L

/-- **Boolean formula evaluation reduces in logarithmic space to the circuit value problem**,
combining `FormulaValue ∈ L ⊆ P` with Ladner's `P`-hardness of `CircuitValue` [Ladner1975]. -/
theorem formulaValue_logSpaceReducible_circuitValue :
    LogSpaceReducible encFormulaValue encCircuitValue FormulaValue CircuitValue :=
  CircuitValue.logSpaceHard encFormulaValue FormulaValue formulaValue_mem_P

end Cslib.Complexity
