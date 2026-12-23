/-
Copyright (c) 2026 Karn Seth, Sam Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Sam Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.GeneralPolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Deterministic PIT and polynomial-time deciders for non-commutative arithmetic formulas

This file extends Raz–Shpilka PIT and equivalence from general non-commutative ABPs to
non-commutative arithmetic formulas (`Cslib.Circuits.Formula (arithSignature K) n`), both
algebraically over arbitrary fields and via coefficient-parametric RPN serialization and
`ComputableInPolyTime` deciders over each fixed prime field `ZMod p` (reused over `ℚ` by
`RazShpilkaPIT.FormulaRatPolyTime`, backing the `Cslib.Complexity.P` membership headlines in
`RazShpilkaPIT.lean`):

* **Algebraic formula-to-ABP translation (`Formula.toGeneralNoncommABP`)**: translates an
  `n`-variable non-commutative formula over any commutative semiring `K` to a
  `GeneralNoncommABP K (Fin n)` with `inner ≤ F.size`, yielding deterministic PIT
  (`razShpilkaFormulaIsZero`) and equivalence (`razShpilkaFormulaEquiv`) over every field with
  decidable equality.
* **Coefficient-parametric Reverse-Polish (RPN) encoding (`NoncommFormulaToken`,
  `Formula.toRPN`)**: injects formulas over any `[Zero R]` into postfix token streams
  (`encNoncommFormulaWith`, `encNoncommFormulaPairWith`), specialized to `ZMod p`
  (`encNoncommFormula`, `encNoncommFormulaPair`) using unary structural fields (`encUnary`) and
  binary `ZMod p` scalars (`encZMod p`).
* **Parametric RPN stack machine and polynomial-time deciders**: evaluates RPN streams on a stack
  of `GeneralNoncommABPData R` values (`evalRPN`), preserving a quadratic stack-size invariant
  (`RPNStackInv`, `length_encABPListWith_le`), and reduces to any general-ABP PIT/equivalence
  decider (`razShpilkaFormulaDataIsZeroOf` / `razShpilkaFormulaDataEquivOf`), specialized over
  `ZMod p` to `razShpilkaFormulaIsZero_polyTime` and `razShpilkaFormulaEquiv_polyTime` (assembled
  into `Cslib.Complexity.P` membership theorems in `RazShpilkaPIT.lean`).

## Main definitions

* `Cslib.Circuits.Formula.toGeneralNoncommABP`: linear-size translation from non-commutative
  formulas to `GeneralNoncommABP`.
* `Cslib.Circuits.Arithmetic.razShpilkaFormulaIsZero`: deterministic PIT decider for
  non-commutative `Formula (arithSignature K) n`.
* `Cslib.Circuits.Arithmetic.razShpilkaFormulaEquiv`: deterministic equivalence decider for
  non-commutative `Formula (arithSignature K) n`.
* `Cslib.Circuits.Arithmetic.NoncommFormulaToken`, `Cslib.Circuits.Formula.toRPN`,
  `Cslib.Circuits.Arithmetic.encNoncommFormulaWith`,
  `Cslib.Circuits.Arithmetic.encNoncommFormulaPairWith`,
  `Cslib.Circuits.Arithmetic.encNoncommFormula`, `Cslib.Circuits.Arithmetic.encNoncommFormulaPair`:
  coefficient-parametric injective RPN serialization for non-commutative formulas and its `ZMod p`
  specializations.
* `Cslib.Circuits.Arithmetic.rpnDataStep`, `Cslib.Circuits.Arithmetic.evalRPN`,
  `Cslib.Circuits.Arithmetic.razShpilkaFormulaDataIsZeroOf`,
  `Cslib.Circuits.Arithmetic.razShpilkaFormulaDataEquivOf`: shared RPN-to-ABP stack machine and
  parametric formula PIT/equivalence wrappers.
* `Cslib.Circuits.Arithmetic.NoncommFormulaPIT`, `Cslib.Circuits.Arithmetic.NoncommFormulaEquiv`:
  non-commutative formula PIT and equivalence languages over `ZMod p`.

## Main results

* `Cslib.Circuits.Formula.polynomial_toGeneralNoncommABP`:
  `F.toGeneralNoncommABP.polynomial = F.noncommPolynomial`.
* `Cslib.Circuits.Arithmetic.razShpilkaFormulaDataIsZeroOf_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaFormulaDataEquivOf_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaFormulaIsZeroOf_polyTime`,
  `Cslib.Circuits.Arithmetic.razShpilkaFormulaEquivOf_polyTime`: shared correctness and
  polynomial-time reduction certificates for RPN formula PIT and equivalence.
* `Cslib.Circuits.Arithmetic.razShpilkaFormulaDataIsZero_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaFormulaIsZero_polyTime`: correctness and polynomial-time
  computability for RPN formula PIT over `ZMod p`.
* `Cslib.Circuits.Arithmetic.razShpilkaFormulaDataEquiv_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaFormulaEquiv_polyTime`: correctness and polynomial-time
  computability for RPN formula equivalence over `ZMod p`.

## Implementation notes

During RPN stack evaluation (`evalRPN`), each token increases `∑ G ∈ stk, (G.inner + 2)` by at most
`2`: pushes add a 2-vertex leaf (`inner = 0`), while `add` and `mul` combine two stack tops of
vertex counts `n₁ + 2` and `n₂ + 2` into a single ABP of at most `n₁ + n₂ + 3` vertices. Together
with `sum_sq_le_sq_sum`, this bounds the encoded stack length polynomially across all fold steps
for `foldlWith_spec`.
-/

public section

namespace Cslib.Circuits

open Cslib.Circuits.Arithmetic

/-! ### Algebraic formula-to-ABP translation -/

/-- Explicit computable translation from a non-commutative arithmetic formula
`Formula (arithSignature K) n` to a `GeneralNoncommABP K (Fin n)`. -/
@[expose] def Formula.toGeneralNoncommABP {K : Type*} [CommSemiring K] {n : ℕ} :
    Formula (arithSignature K) n → GeneralNoncommABP K (Fin n)
  | .input i => GeneralNoncommABP.ofVar i
  | .gate op args =>
    match op, args with
    | .const c, _ => GeneralNoncommABP.ofConst c
    | .add, args => (args 0).toGeneralNoncommABP.add (args 1).toGeneralNoncommABP
    | .mul, args => (args 0).toGeneralNoncommABP.mul (args 1).toGeneralNoncommABP

/-- Correctness of `Formula.toGeneralNoncommABP`: computes `F.noncommPolynomial`. -/
theorem Formula.polynomial_toGeneralNoncommABP {K : Type*} [CommSemiring K] {n : ℕ}
    (F : Formula (arithSignature K) n) :
    F.toGeneralNoncommABP.polynomial = F.noncommPolynomial := by
  induction F with
  | input i =>
    rw [Formula.toGeneralNoncommABP, GeneralNoncommABP.polynomial_ofVar,
      Formula.noncommPolynomial_input]
  | gate op args ih =>
    cases op with
    | const c =>
      rw [Formula.toGeneralNoncommABP, GeneralNoncommABP.polynomial_ofConst,
        Formula.noncommPolynomial_const]
    | add =>
      rw [Formula.toGeneralNoncommABP, GeneralNoncommABP.polynomial_add,
        Formula.noncommPolynomial_add, ih 0, ih 1]
    | mul =>
      rw [Formula.toGeneralNoncommABP, GeneralNoncommABP.polynomial_mul,
        Formula.noncommPolynomial_mul, ih 0, ih 1]

/-- Size bound for `Formula.toGeneralNoncommABP`: `inner ≤ F.size`. -/
theorem Formula.inner_toGeneralNoncommABP_le {K : Type*} [CommSemiring K] {n : ℕ}
    (F : Formula (arithSignature K) n) :
    F.toGeneralNoncommABP.inner ≤ F.size := by
  induction F with
  | input i => simp [Formula.toGeneralNoncommABP, GeneralNoncommABP.ofVar]
  | gate op args ih =>
    cases op with
    | const c => simp [Formula.toGeneralNoncommABP, GeneralNoncommABP.ofConst]
    | add =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [Formula.toGeneralNoncommABP, GeneralNoncommABP.add_inner, Formula.size_gate,
        Fin.sum_univ_two] at h0 h1 ⊢
      omega
    | mul =>
      have h0 := ih 0
      have h1 := ih 1
      simp only [Formula.toGeneralNoncommABP, GeneralNoncommABP.mul_inner, Formula.size_gate,
        Fin.sum_univ_two] at h0 h1 ⊢
      omega

end Cslib.Circuits

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits

/-! ### Arbitrary-field deterministic formula PIT and equivalence -/

/-- **Raz–Shpilka deterministic PIT** for non-commutative arithmetic formulas
`Formula (arithSignature K) n`. -/
@[expose] def razShpilkaFormulaIsZero {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (F : Formula (arithSignature K) n) : Bool :=
  razShpilkaGeneralIsZero F.toGeneralNoncommABP

/-- **Raz–Shpilka deterministic equivalence test** for non-commutative arithmetic formulas. -/
@[expose] def razShpilkaFormulaEquiv {K : Type*} [Field K] [DecidableEq K] {n : ℕ}
    (F G : Formula (arithSignature K) n) : Bool :=
  razShpilkaGeneralEquiv F.toGeneralNoncommABP G.toGeneralNoncommABP

/-! ### Coefficient-parametric Reverse-Polish encoding and languages -/

section NoncommFormulaPolyTime

open Turing.MultiTapeTM

/-- Reverse Polish notation (postfix) instruction token for `Formula (arithSignature R) n`.
`kind = 0` encodes `input varIdx`, `kind = 1` encodes `const coeff`, `kind = 2` encodes `add`,
and `kind = 3` encodes `mul`. -/
structure NoncommFormulaToken (R : Type*) where
  /-- Instruction tag (`0 = var`, `1 = const`, `2 = add`, `3 = mul`). -/
  kind : ℕ
  /-- Variable index when `kind = 0` (set to `0` otherwise). -/
  varIdx : ℕ
  /-- Scalar constant when `kind = 1` (set to `0` otherwise). -/
  coeff : R
  deriving Repr, DecidableEq

/-- Encoding of a postfix formula token `NoncommFormulaToken R` (`kind` and `varIdx` in unary via
`encUnary`; `coeff` via `encR`). -/
enc_structure encNoncommFormulaTokenWith (R : Type) (encR : R ↪ List Bool) :
    NoncommFormulaToken R where
  kind : encUnary,
  varIdx : encUnary,
  coeff : encR

/-- Encoding of a postfix formula token `NoncommFormulaToken (ZMod p)` (`kind` and `varIdx` in
unary via `encUnary`; `coeff` in binary via `encZMod p`). -/
abbrev encNoncommFormulaToken (p : ℕ) : NoncommFormulaToken (ZMod p) ↪ List Bool :=
  encNoncommFormulaTokenWith (ZMod p) (encZMod p)

/-- Encoding of a reverse-Polish-notation token sequence for formulas over `R` (`kind` and `varIdx`
in unary via `encUnary`; `coeff` via `encR`). -/
abbrev encNoncommFormulaRPNWith (R : Type) (encR : R ↪ List Bool) :
    List (NoncommFormulaToken R) ↪ List Bool :=
  encList (encNoncommFormulaTokenWith R encR)

/-- Encoding of a reverse-Polish-notation token sequence for formulas over `ZMod p`. -/
abbrev encNoncommFormulaRPN (p : ℕ) : List (NoncommFormulaToken (ZMod p)) ↪ List Bool :=
  encNoncommFormulaRPNWith (ZMod p) (encZMod p)

/-- Convert a non-commutative arithmetic formula over `R` into a reverse-Polish stream of
`NoncommFormulaToken R`. -/
@[expose] def _root_.Cslib.Circuits.Formula.toRPN {R : Type*} [Zero R] {n : ℕ} :
    Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n →
      List (NoncommFormulaToken R)
  | .input x => [⟨0, x.val, 0⟩]
  | .gate (.const c) _ => [⟨1, 0, c⟩]
  | .gate .add args => (args 0).toRPN ++ (args 1).toRPN ++ [⟨2, 0, 0⟩]
  | .gate .mul args => (args 0).toRPN ++ (args 1).toRPN ++ [⟨3, 0, 0⟩]

private def rpnParseStep {R : Type*} {n : ℕ}
    (stk : List (Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n))
    (tok : NoncommFormulaToken R) :
    List (Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n) :=
  if tok.kind = 0 then
    if h : tok.varIdx < n then Cslib.Circuits.Formula.input ⟨tok.varIdx, h⟩ :: stk else stk
  else if tok.kind = 1 then
    Cslib.Circuits.Formula.gate (Cslib.Circuits.ArithOp.const tok.coeff) Fin.elim0 :: stk
  else if tok.kind = 2 then
    match stk with
    | g :: f :: rest =>
      Cslib.Circuits.Formula.gate Cslib.Circuits.ArithOp.add ![f, g] :: rest
    | _ => stk
  else
    match stk with
    | g :: f :: rest =>
      Cslib.Circuits.Formula.gate Cslib.Circuits.ArithOp.mul ![f, g] :: rest
    | _ => stk

private theorem toRPN_foldl_parse {R : Type*} [Zero R] {n : ℕ}
    (f : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n)
    (stk : List (Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n)) :
    f.toRPN.foldl rpnParseStep stk = f :: stk := by
  induction f generalizing stk with
  | input x => simp [Cslib.Circuits.Formula.toRPN, rpnParseStep, x.isLt]
  | gate op args ih =>
    cases op with
    | const c =>
      have hargs : args = Fin.elim0 := funext fun k => Fin.elim0 k
      subst hargs
      simp [Cslib.Circuits.Formula.toRPN, rpnParseStep]
    | add | mul =>
      have hargs : ![args 0, args 1] = args := funext fun k => by fin_cases k <;> rfl
      simp [Cslib.Circuits.Formula.toRPN, List.foldl_append, ih, rpnParseStep, hargs]

/-- `Formula.toRPN` is injective: the reverse-Polish token stream uniquely determines the
formula. -/
theorem _root_.Cslib.Circuits.Formula.toRPN_injective {R : Type*} [Zero R] {n : ℕ} :
    Function.Injective (Cslib.Circuits.Formula.toRPN (R := R) (n := n)) := by
  intro f₁ f₂ h
  have h1 := toRPN_foldl_parse f₁ []
  have h2 := toRPN_foldl_parse f₂ []
  rw [h] at h1
  have h' := h1.symm.trans h2
  injection h'

/-- Framed encoding of a single `n`-variable non-commutative arithmetic formula over `R` via its
injective reverse-Polish token stream (`kind` and `varIdx` in unary via `encUnary`; `coeff` via
`encR`). -/
@[expose] def encNoncommFormulaAtWith (R : Type) [Zero R] (encR : R ↪ List Bool) (n : ℕ) :
    Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n ↪ List Bool :=
  ⟨fun f => encNoncommFormulaRPNWith R encR f.toRPN, fun _ _ h =>
    Cslib.Circuits.Formula.toRPN_injective ((encNoncommFormulaRPNWith R encR).injective h)⟩

/-- Framed encoding of a single `n`-variable non-commutative arithmetic formula over `ZMod p` via
its injective reverse-Polish token stream (`kind` and `varIdx` in unary via `encUnary`; `coeff` in
binary via `encZMod p`). -/
abbrev encNoncommFormulaAt (p n : ℕ) :
    Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n ↪ List Bool :=
  encNoncommFormulaAtWith (ZMod p) (encZMod p) n

/-- Framed encoding of a non-commutative arithmetic formula `(n, f)` over `R` (`n` and token
structural `ℕ` fields in unary via `encUnary`; `R` scalars via `encR`). -/
abbrev encNoncommFormulaWith (R : Type) [Zero R] (encR : R ↪ List Bool) :
    (Σ n : ℕ, Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n) ↪ List Bool :=
  encSigma encUnary (encNoncommFormulaAtWith R encR)

/-- Framed encoding of a non-commutative arithmetic formula `(n, f)` over `ZMod p` (`n` and token
structural `ℕ` fields in unary via `encUnary`; `ZMod p` scalars in binary via `encZMod p`). -/
abbrev encNoncommFormula (p : ℕ) :
    (Σ n : ℕ, Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) ↪ List Bool :=
  encNoncommFormulaWith (ZMod p) (encZMod p)

/-- Framed encoding of a pair `(n, (f, g))` of `n`-variable non-commutative arithmetic formulas
over `R` (`n` and token structural `ℕ` fields in unary via `encUnary`; `R` scalars via `encR`). -/
abbrev encNoncommFormulaPairWith (R : Type) [Zero R] (encR : R ↪ List Bool) :
    (Σ n : ℕ,
      Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n ×
      Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n) ↪ List Bool :=
  encSigma encUnary (fun n =>
    encProd (encNoncommFormulaAtWith R encR n) (encNoncommFormulaAtWith R encR n))

/-- Framed encoding of a pair `(n, (f, g))` of `n`-variable non-commutative arithmetic formulas
over `ZMod p` (`n` and token structural `ℕ` fields in unary; `ZMod p` scalars in binary). -/
abbrev encNoncommFormulaPair (p : ℕ) :
    (Σ n : ℕ,
      Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n ×
      Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) ↪ List Bool :=
  encNoncommFormulaPairWith (ZMod p) (encZMod p)

private example (p : ℕ) (x : Σ n : ℕ,
    Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) :
    encNoncommFormula p x =
      encProd encUnary (encList (encProd encUnary (encProd encUnary (encZMod p))))
        (x.1, x.2.toRPN.map fun t => (t.kind, t.varIdx, t.coeff)) := by
  have htoks : ∀ l : List (NoncommFormulaToken (ZMod p)),
      encNoncommFormulaRPN p l =
        encList (encProd encUnary (encProd encUnary (encZMod p)))
          (l.map fun t => (t.kind, t.varIdx, t.coeff)) := fun l => by
    induction l with
    | nil => rfl
    | cons t ts ih =>
      simp only [encNoncommFormulaRPN, encNoncommFormulaRPNWith, List.map_cons, encList_cons,
        encNoncommFormulaTokenWith_apply] at ih ⊢
      rw [ih]
  change delimit (encUnary x.1) ++ encNoncommFormulaRPN p x.2.toRPN =
    delimit (encUnary x.1) ++
      encList (encProd encUnary (encProd encUnary (encZMod p)))
        (x.2.toRPN.map fun t => (t.kind, t.varIdx, t.coeff))
  rw [htoks]

/-- Framed encoding of a unary variable bound paired with an RPN token list over `R` (`encUnary`
structural `ℕ` fields; `encR` scalars). -/
abbrev encFormulaRPNInputWith (R : Type) (encR : R ↪ List Bool) :
    (ℕ × List (NoncommFormulaToken R)) ↪ List Bool :=
  encProd encUnary (encNoncommFormulaRPNWith R encR)

/-- Framed encoding of a pair of RPN formula token lists over `R` (`encUnary` token `ℕ` fields;
`encR` scalars). -/
private abbrev encFormulaRPNPairWith (R : Type) (encR : R ↪ List Bool) :
    (List (NoncommFormulaToken R) × List (NoncommFormulaToken R)) ↪ List Bool :=
  encProd (encNoncommFormulaRPNWith R encR) (encNoncommFormulaRPNWith R encR)

/-- Framed encoding of a unary variable bound paired with two RPN formula token lists over `R`
(`encUnary` structural `ℕ` fields; `encR` scalars). -/
private abbrev encFormulaPairRPNInputWith (R : Type) (encR : R ↪ List Bool) :
    (ℕ × (List (NoncommFormulaToken R) × List (NoncommFormulaToken R))) ↪ List Bool :=
  encProd encUnary (encFormulaRPNPairWith R encR)

/-- Framed encoding of a stack of `GeneralNoncommABPData R` values (`encUnary` structural `ℕ`
fields; `encR` scalars). -/
abbrev encABPListWith (R : Type) (encR : R ↪ List Bool) :
    List (GeneralNoncommABPData R) ↪ List Bool :=
  encList (encGeneralNoncommABPDataWith R encR)

/-- Language of non-commutative arithmetic formulas `(n, f)` over `ZMod p` whose polynomial is
identically zero. -/
@[expose] def NoncommFormulaPIT (p : ℕ) :
    Set (Σ n : ℕ, Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) :=
  { x | x.2.noncommPolynomial = 0 }

/-- Language of pairs `(n, (f, g))` of `n`-variable non-commutative arithmetic formulas over
`ZMod p` computing the same non-commutative polynomial. -/
@[expose] def NoncommFormulaEquiv (p : ℕ) :
    Set (Σ n : ℕ,
      Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n ×
      Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) :=
  { x | match x with | ⟨_, f, g⟩ => f.noncommPolynomial = g.noncommPolynomial }

/-! ### RPN stack machine and correctness -/

/-- Two-vertex data ABP over `R` representing the constant polynomial `c`. -/
@[expose] def GeneralNoncommABPData.ofConst {R : Type*} [Zero R] (n : ℕ) (c : R) :
    GeneralNoncommABPData R where
  numVars := n
  inner := 0
  constRows := [[(0 : R), c], [(0 : R), (0 : R)]]
  varMats := List.replicate n [[(0 : R), (0 : R)], [(0 : R), (0 : R)]]

/-- Two-vertex data ABP over `R` representing variable `v` (or `0` when `v ≥ n`). -/
@[expose] def GeneralNoncommABPData.ofVar {R : Type*} [Zero R] [One R] (n v : ℕ) :
    GeneralNoncommABPData R where
  numVars := n
  inner := 0
  constRows := [[(0 : R), (0 : R)], [(0 : R), (0 : R)]]
  varMats := (List.range n).map fun x =>
    if x == v then [[(0 : R), (1 : R)], [(0 : R), (0 : R)]]
    else [[(0 : R), (0 : R)], [(0 : R), (0 : R)]]

/-- Entry `(i, j)` of the series-composition matrix for `GeneralNoncommABP.mul`. -/
@[expose] def GeneralNoncommABPData.mulMatEntry {R : Type*} [Zero R] (n1 : ℕ)
    (M₁ M₂ : List (List R)) (i j : ℕ) : R :=
  if i < j then
    if i < n1 + 2 then
      if j < n1 + 2 then (M₁.getD i []).getD j 0
      else if i == n1 + 1 then (M₂.getD 0 []).getD (j - (n1 + 1)) 0
      else 0
    else (M₂.getD (i - (n1 + 1)) []).getD (j - (n1 + 1)) 0
  else 0

/-- Series-composition matrix of size `n1 + n2 + 3` combining `M₁` and `M₂`. -/
@[expose] def GeneralNoncommABPData.mulMat {R : Type*} [Zero R] (n1 n2 : ℕ)
    (M₁ M₂ : List (List R)) : List (List R) :=
  (List.range (n1 + n2 + 3)).map fun i =>
    (List.range (n1 + n2 + 3)).map fun j =>
      GeneralNoncommABPData.mulMatEntry n1 M₁ M₂ i j

/-- Series multiplication of two `GeneralNoncommABPData R` values. -/
@[expose] def GeneralNoncommABPData.mul {R : Type*} [Zero R]
    (A B : GeneralNoncommABPData R) : GeneralNoncommABPData R where
  numVars := A.numVars
  inner := A.inner + B.inner + 1
  constRows := GeneralNoncommABPData.mulMat A.inner B.inner A.constRows B.constRows
  varMats := (List.range A.numVars).map fun x =>
    GeneralNoncommABPData.mulMat A.inner B.inner (A.varMats.getD x []) (B.varMats.getD x [])

/-- One RPN stack-machine step constructing `GeneralNoncommABPData R` over `n` variables. -/
@[expose] def rpnDataStep {R : Type*} [AddZeroClass R] [One R] (n : ℕ)
    (stk : List (GeneralNoncommABPData R)) (tok : NoncommFormulaToken R) :
    List (GeneralNoncommABPData R) :=
  let dummy := GeneralNoncommABPData.ofConst n (0 : R)
  if tok.kind == 0 then
    GeneralNoncommABPData.ofVar n tok.varIdx :: stk
  else if tok.kind == 1 then
    GeneralNoncommABPData.ofConst n tok.coeff :: stk
  else if tok.kind == 2 then
    if !stk.isEmpty then
      if !stk.tail.isEmpty then
        GeneralNoncommABPData.add (stk.tail.headD dummy) (stk.headD dummy) :: stk.tail.tail
      else stk
    else stk
  else
    if !stk.isEmpty then
      if !stk.tail.isEmpty then
        GeneralNoncommABPData.mul (stk.tail.headD dummy) (stk.headD dummy) :: stk.tail.tail
      else stk
    else stk

/-- Evaluate an RPN token list into a stack of `GeneralNoncommABPData R`. -/
@[expose] def evalRPN {R : Type*} [AddZeroClass R] [One R] (n : ℕ)
    (toks : List (NoncommFormulaToken R)) : List (GeneralNoncommABPData R) :=
  toks.foldl (rpnDataStep n) []

/-- Generic RPN formula PIT decider built from any general-ABP PIT decider `isZero`. -/
def razShpilkaFormulaDataIsZeroOf {R : Type*} [AddZeroClass R] [One R]
    (isZero : GeneralNoncommABPData R → Bool)
    (x : ℕ × List (NoncommFormulaToken R)) : Bool :=
  let dummy := GeneralNoncommABPData.ofConst x.1 (0 : R)
  isZero ((evalRPN x.1 x.2).headD dummy)

/-- Generic RPN formula equivalence decider built from any general-ABP equivalence decider
`isEquiv`. -/
def razShpilkaFormulaDataEquivOf {R : Type*} [AddZeroClass R] [One R]
    (isEquiv : GeneralNoncommABPPairData R → Bool) :
    ℕ × (List (NoncommFormulaToken R) × List (NoncommFormulaToken R)) → Bool
  | (n, (toks₁, toks₂)) =>
    let dummy := GeneralNoncommABPData.ofConst n (0 : R)
    let G₁ := (evalRPN n toks₁).headD dummy
    let G₂ := (evalRPN n toks₂).headD dummy
    isEquiv ⟨n, G₁.inner, G₁.constRows, G₁.varMats, G₂.inner, G₂.constRows, G₂.varMats⟩

/-- Polynomial-time decider for `NoncommFormulaPIT` on RPN token streams over `ZMod p`. -/
def razShpilkaFormulaDataIsZero {p : ℕ} [Fact p.Prime]
    (x : ℕ × List (NoncommFormulaToken (ZMod p))) : Bool :=
  razShpilkaFormulaDataIsZeroOf razShpilkaGeneralDataIsZero x

/-- Polynomial-time decider for `NoncommFormulaEquiv` on RPN token-stream pairs over `ZMod p`. -/
def razShpilkaFormulaDataEquiv {p : ℕ} [Fact p.Prime]
    (x : ℕ × (List (NoncommFormulaToken (ZMod p)) × List (NoncommFormulaToken (ZMod p)))) : Bool :=
  razShpilkaFormulaDataEquivOf razShpilkaGeneralDataEquiv x

section FormulaCorrectness

private theorem mat2_upperTri {R : Type*} [Zero R] {a b c d : R}
    (ha : a = 0) (hc : c = 0) (hd : d = 0) :
    UpperTriMat 2 [[a, b], [c, d]] := by
  refine ⟨rfl, fun r hr => ?_, fun i j hi hj => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl
  · match i, j with
    | 0, 0 => exact ha
    | 0, _ + 1 => omega
    | 1, 0 => exact hc
    | 1, 1 => exact hd
    | 1, _ + 2 => omega
    | _ + 2, _ => omega

private theorem ofConst_wellFormed {R : Type*} [Zero R] (n : ℕ) (c : R) :
    (GeneralNoncommABPData.ofConst n c).WellFormed :=
  ⟨mat2_upperTri rfl rfl rfl, by simp [GeneralNoncommABPData.ofConst], fun _ hM => by
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp hM
    exact mat2_upperTri rfl rfl rfl⟩

private theorem ofVar_wellFormed {R : Type*} [Zero R] [One R] (n v : ℕ) :
    (GeneralNoncommABPData.ofVar (R := R) n v).WellFormed :=
  wellFormed_of_upperTri (mat2_upperTri rfl rfl rfl) fun _ => by
    split_ifs <;> exact mat2_upperTri rfl rfl rfl

private theorem mulMat_upperTri {R : Type*} [Zero R] (n1 n2 : ℕ) (M₁ M₂ : List (List R)) :
    UpperTriMat (n1 + n2 + 1 + 2) (GeneralNoncommABPData.mulMat n1 n2 M₁ M₂) :=
  upperTriMat_of_ite_lt (n1 + n2 + 3) _ fun _ _ _ hji => by
    simp [GeneralNoncommABPData.mulMatEntry, not_lt.mpr hji]

private theorem mul_wellFormed {R : Type*} [Zero R] (A B : GeneralNoncommABPData R) :
    (GeneralNoncommABPData.mul A B).WellFormed :=
  wellFormed_of_upperTri (mulMat_upperTri _ _ _ _) fun _ => mulMat_upperTri _ _ _ _

private theorem mat2_entry_eq {R : Type*} [Zero R] (a : R) (i j : Fin 2) :
    (if i.val < j.val then ([[(0 : R), a], [0, 0]].getD i.val []).getD j.val 0 else 0) =
      if i = 0 ∧ j = 1 then a else 0 := by
  by_cases hij : i.val < j.val
  · obtain rfl : i = 0 := Fin.ext (by omega)
    obtain rfl : j = 1 := Fin.ext (by omega)
    rfl
  · have hne : ¬ (i = 0 ∧ j = 1) := fun ⟨h1, h2⟩ => hij (by simp [h1, h2])
    simp only [hij, hne, ↓reduceIte]

private theorem toGeneralNoncommABP_ofConst_eq {R : Type*} [CommSemiring R] (n : ℕ) (c : R) :
    (GeneralNoncommABPData.ofConst n c).toGeneralNoncommABP =
      GeneralNoncommABP.ofConst (X := Fin n) c := by
  refine GeneralNoncommABP.ext_fields rfl (fun i j => mat2_entry_eq c i j) fun x i j => ?_
  change Fin n at x
  change Fin 2 at i j
  dsimp only [GeneralNoncommABPData.toGeneralNoncommABP,
    GeneralNoncommABPData.toGeneralNoncommABPWith, id_eq, GeneralNoncommABPData.ofConst,
    GeneralNoncommABP.ofConst, Matrix.of_apply, Matrix.zero_apply]
  have hrep : (List.replicate n [[(0 : R), 0], [0, 0]]).getD x.val [] =
      [[(0 : R), 0], [0, 0]] := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, x.isLt, ↓reduceIte,
      Option.getD_some]
  rw [hrep, mat2_entry_eq, ite_self]

private theorem toGeneralNoncommABP_ofVar_eq {R : Type*} [CommSemiring R] (n : ℕ) (x : Fin n) :
    (GeneralNoncommABPData.ofVar (R := R) n x.val).toGeneralNoncommABP =
      GeneralNoncommABP.ofVar x := by
  refine GeneralNoncommABP.ext_fields rfl
    (fun i j => (mat2_entry_eq (R := R) 0 i j).trans (ite_self 0)) fun y i j => ?_
  change Fin n at y
  change Fin 2 at i j
  dsimp only [GeneralNoncommABPData.toGeneralNoncommABP,
    GeneralNoncommABPData.toGeneralNoncommABPWith, id_eq, GeneralNoncommABPData.ofVar,
    GeneralNoncommABP.ofVar, Matrix.of_apply]
  rw [getD_range_map_lt _ _ y.isLt]
  by_cases hyx : y = x
  · subst hyx
    simpa only [beq_self_eq_true, ↓reduceIte, true_and, Fin.eta] using mat2_entry_eq (R := R) 1 i j
  · have hne : (y.val == x.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hyx)
    simpa only [hne, Bool.false_eq_true, ↓reduceIte, hyx, false_and, ite_self] using
      mat2_entry_eq (R := R) 0 i j

private theorem mulMat_entry_eq {R : Type*} [CommSemiring R] {n1 n2 : ℕ}
    {M₁ M₂ : List (List R)} {W₁ : Matrix (Fin (n1 + 2)) (Fin (n1 + 2)) R}
    {W₂ : Matrix (Fin (n2 + 2)) (Fin (n2 + 2)) R}
    (h1 : ∀ i j : Fin (n1 + 2), W₁ i j = (M₁.getD i.val []).getD j.val 0)
    (h2 : ∀ i j : Fin (n2 + 2), W₂ i j = (M₂.getD i.val []).getD j.val 0)
    (i j : Fin (n1 + n2 + 1 + 2)) :
    (if i.val < j.val then
        ((GeneralNoncommABPData.mulMat n1 n2 M₁ M₂).getD i.val []).getD j.val 0
      else 0) = GeneralNoncommABP.mulEntry W₁ W₂ i j := by
  dsimp only [GeneralNoncommABP.mulEntry]
  by_cases hij : i.val < j.val
  · simp only [hij, ↓reduceIte]
    dsimp only [GeneralNoncommABPData.mulMat]
    rw [getD_range_map_lt _ _ (by omega : i.val < n1 + n2 + 3),
      getD_range_map_lt _ _ (by omega : j.val < n1 + n2 + 3)]
    simp only [GeneralNoncommABPData.mulMatEntry, hij, ↓reduceIte, beq_iff_eq, Nat.lt_succ_iff]
    split_ifs <;> simp [h1, h2]
  · simp only [hij, ↓reduceIte]

private theorem toGeneralNoncommABP_mul_eq {R : Type*} [CommSemiring R] (n iA iB : ℕ)
    (cA cB : List (List R)) (vA vB : List (List (List R)))
    (hA : (GeneralNoncommABPData.mk n iA cA vA).WellFormed)
    (hB : (GeneralNoncommABPData.mk n iB cB vB).WellFormed) :
    ((GeneralNoncommABPData.mk n iA cA vA).mul
        (GeneralNoncommABPData.mk n iB cB vB)).toGeneralNoncommABP =
      (GeneralNoncommABPData.mk n iA cA vA).toGeneralNoncommABP.mul
        (GeneralNoncommABPData.mk n iB cB vB).toGeneralNoncommABP := by
  let A := GeneralNoncommABPData.mk n iA cA vA
  let B := GeneralNoncommABPData.mk n iB cB vB
  exact toGeneralNoncommABP_binOp_eq (cA := cA) (cB := cB) (vA := vA) (vB := vB)
    (A.toGeneralNoncommABP.mul_inner B.toGeneralNoncommABP).symm
    (fun i j =>
      (mulMat_entry_eq (A.constWeight_eq hA) (B.constWeight_eq hB) i j).trans
        (A.toGeneralNoncommABP.mul_constWeight_apply B.toGeneralNoncommABP i j).symm)
    (fun x i j =>
      (mulMat_entry_eq (A.varWeight_eq hA x) (B.varWeight_eq hB x) i j).trans
        (A.toGeneralNoncommABP.mul_varWeight_apply B.toGeneralNoncommABP x i j).symm)

private theorem toRPN_foldl_rpnDataStep {R : Type*} [CommSemiring R] {n : ℕ}
    (f : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n)
    (stk : List (GeneralNoncommABPData R)) :
    ∃ (i : ℕ) (c : List (List R)) (v : List (List (List R))),
      f.toRPN.foldl (rpnDataStep n) stk = GeneralNoncommABPData.mk n i c v :: stk ∧
      (GeneralNoncommABPData.mk n i c v).WellFormed ∧
      (GeneralNoncommABPData.mk n i c v).toGeneralNoncommABP.polynomial = f.noncommPolynomial := by
  induction f generalizing stk with
  | input x =>
    refine ⟨(GeneralNoncommABPData.ofVar (R := R) n x.val).inner,
      (GeneralNoncommABPData.ofVar (R := R) n x.val).constRows,
      (GeneralNoncommABPData.ofVar (R := R) n x.val).varMats, rfl, ofVar_wellFormed n x.val, ?_⟩
    rw [GeneralNoncommABPData.polynomial_mk_eq n rfl (toGeneralNoncommABP_ofVar_eq n x),
      GeneralNoncommABP.polynomial_ofVar, Cslib.Circuits.Formula.noncommPolynomial_input]
  | gate op args ih =>
    cases op with
    | const c =>
      have hargs : args = Fin.elim0 := funext fun k => Fin.elim0 k
      subst hargs
      refine ⟨(GeneralNoncommABPData.ofConst n c).inner,
        (GeneralNoncommABPData.ofConst n c).constRows,
        (GeneralNoncommABPData.ofConst n c).varMats, rfl, ofConst_wellFormed n c, ?_⟩
      rw [GeneralNoncommABPData.polynomial_mk_eq n rfl (toGeneralNoncommABP_ofConst_eq n c),
        GeneralNoncommABP.polynomial_ofConst, Cslib.Circuits.Formula.noncommPolynomial_const]
    | add =>
      obtain ⟨i1, c1, v1, h1, hok1, hp1⟩ := ih 0 stk
      obtain ⟨i2, c2, v2, h2, hok2, hp2⟩ := ih 1 (GeneralNoncommABPData.mk n i1 c1 v1 :: stk)
      let A := GeneralNoncommABPData.mk n i1 c1 v1
      let B := GeneralNoncommABPData.mk n i2 c2 v2
      let G := A.add B
      refine ⟨G.inner, G.constRows, G.varMats, ?_, GeneralNoncommABPData.add_wellFormed A B, ?_⟩
      · simp only [Cslib.Circuits.Formula.toRPN, List.foldl_append, h1, h2]
        rfl
      · rw [GeneralNoncommABPData.polynomial_mk_eq n rfl
            (toGeneralNoncommABP_add_eq n i1 i2 c1 c2 v1 v2 hok1 hok2),
          GeneralNoncommABP.polynomial_add, hp1, hp2, Cslib.Circuits.Formula.noncommPolynomial_add]
    | mul =>
      obtain ⟨i1, c1, v1, h1, hok1, hp1⟩ := ih 0 stk
      obtain ⟨i2, c2, v2, h2, hok2, hp2⟩ := ih 1 (GeneralNoncommABPData.mk n i1 c1 v1 :: stk)
      let A := GeneralNoncommABPData.mk n i1 c1 v1
      let B := GeneralNoncommABPData.mk n i2 c2 v2
      let G := A.mul B
      refine ⟨G.inner, G.constRows, G.varMats, ?_, mul_wellFormed A B, ?_⟩
      · simp only [Cslib.Circuits.Formula.toRPN, List.foldl_append, h1, h2]
        rfl
      · rw [GeneralNoncommABPData.polynomial_mk_eq n rfl
            (toGeneralNoncommABP_mul_eq n i1 i2 c1 c2 v1 v2 hok1 hok2),
          GeneralNoncommABP.polynomial_mul, hp1, hp2, Cslib.Circuits.Formula.noncommPolynomial_mul]

/-- Correctness of `razShpilkaFormulaDataIsZeroOf isZero` whenever `isZero` decides general ABP PIT
on well-formed data over a commutative semiring `R` (the RPN fold only passes well-formed ABPs). -/
theorem razShpilkaFormulaDataIsZeroOf_eq_true_iff {R : Type*} [CommSemiring R]
    {isZero : GeneralNoncommABPData R → Bool}
    (his : ∀ G : GeneralNoncommABPData R, G.WellFormed →
      (isZero G = true ↔ G.toGeneralNoncommABP.polynomial = 0))
    (n : ℕ) (f : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n) :
    razShpilkaFormulaDataIsZeroOf isZero (n, f.toRPN) = true ↔ f.noncommPolynomial = 0 := by
  obtain ⟨i, c, v, hfold, hok, hpoly⟩ := toRPN_foldl_rpnDataStep f []
  dsimp only [razShpilkaFormulaDataIsZeroOf, evalRPN]
  rw [hfold]
  dsimp only [List.headD_cons]
  rw [his _ hok, hpoly]

/-- Correctness of `razShpilkaFormulaDataEquivOf isEquiv` whenever `isEquiv` decides general ABP
equivalence on well-formed pairs over a commutative semiring `R` (the RPN fold only passes
well-formed ABPs). -/
theorem razShpilkaFormulaDataEquivOf_eq_true_iff {R : Type*} [CommSemiring R]
    {isEquiv : GeneralNoncommABPPairData R → Bool}
    (heq : ∀ P : GeneralNoncommABPPairData R, P.lhs.WellFormed → P.rhs.WellFormed →
      (isEquiv P = true ↔
        P.lhs.toGeneralNoncommABP.polynomial = P.rhs.toGeneralNoncommABP.polynomial))
    (n : ℕ) (f g : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n) :
    razShpilkaFormulaDataEquivOf isEquiv (n, (f.toRPN, g.toRPN)) = true ↔
      f.noncommPolynomial = g.noncommPolynomial := by
  obtain ⟨i1, c1, v1, hfold1, hok1, hp1⟩ := toRPN_foldl_rpnDataStep f []
  obtain ⟨i2, c2, v2, hfold2, hok2, hp2⟩ := toRPN_foldl_rpnDataStep g []
  dsimp only [razShpilkaFormulaDataEquivOf, evalRPN]
  rw [hfold1, hfold2]
  dsimp only [List.headD_cons]
  rw [heq _ hok1 hok2]
  dsimp only [GeneralNoncommABPPairData.lhs, GeneralNoncommABPPairData.rhs]
  rw [hp1, hp2]

/-- Correctness of the RPN formula PIT decider `razShpilkaFormulaDataIsZero` over `ZMod p`. -/
theorem razShpilkaFormulaDataIsZero_eq_true_iff {p : ℕ} [Fact p.Prime] (n : ℕ)
    (f : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) :
    razShpilkaFormulaDataIsZero (p := p) (n, f.toRPN) = true ↔
      (⟨n, f⟩ : Sigma fun m =>
        Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) m) ∈
          NoncommFormulaPIT p :=
  razShpilkaFormulaDataIsZeroOf_eq_true_iff
    (fun G hG => (razShpilkaGeneralDataIsZero_eq_true_iff G).trans (and_iff_right hG)) n f

/-- Correctness of the RPN formula equivalence decider `razShpilkaFormulaDataEquiv` over
`ZMod p`. -/
theorem razShpilkaFormulaDataEquiv_eq_true_iff {p : ℕ} [Fact p.Prime] (n : ℕ)
    (f g : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) n) :
    razShpilkaFormulaDataEquiv (p := p) (n, (f.toRPN, g.toRPN)) = true ↔
      (⟨n, (f, g)⟩ : Sigma fun m =>
        Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) m ×
        Cslib.Circuits.Formula (Cslib.Circuits.arithSignature (ZMod p)) m) ∈
          NoncommFormulaEquiv p :=
  razShpilkaFormulaDataEquivOf_eq_true_iff (fun P h1 h2 =>
    (razShpilkaGeneralDataEquiv_eq_true_iff P).trans ((and_iff_right h1).trans (and_iff_right h2)))
    n f g

end FormulaCorrectness

/-! ### Polynomial-time bounds and decider certificates for formulas -/

section FormulaPolyTime

open ComputableInPolyTime

attribute [local fun_prop] polytime_getElem?_getD polytime_list_decide_eq_nil
  razShpilkaGeneralDataIsZero_polyTime razShpilkaGeneralDataEquiv_polyTime

attribute [local aesop safe apply (rule_sets := [PolyTime])]
  encGeneralNoncommABPDataWith_mk_polyTime encGeneralNoncommABPPairDataWith_mk_polyTime

@[local fun_prop]
private theorem ofConst_polyTimeOf {R α : Type} [Zero R] {encR : R ↪ List Bool}
    {encIn : α ↪ List Bool} {n : α → ℕ} {c : α → R}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hc : ComputableInPolyTime c encIn encR) :
    ComputableInPolyTime (fun x => GeneralNoncommABPData.ofConst (n x) (c x))
      encIn (encGeneralNoncommABPDataWith R encR) := by
  unfold GeneralNoncommABPData.ofConst
  exact encGeneralNoncommABPDataWith_mk_polyTime R encR hn (by polytime) (by polytime) (by polytime)

@[local fun_prop]
private theorem ofVar_polyTimeOf {R α : Type} [Zero R] [One R] {encR : R ↪ List Bool}
    {encIn : α ↪ List Bool} {n v : α → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => GeneralNoncommABPData.ofVar (R := R) (n x) (v x))
      encIn (encGeneralNoncommABPDataWith R encR) := by
  unfold GeneralNoncommABPData.ofVar
  exact encGeneralNoncommABPDataWith_mk_polyTime R encR hn (by polytime) (by polytime)
    (ComputableInPolyTime.mapWithInput (by polytime) (by polytime))

@[local fun_prop]
private theorem generalMul_polyTimeOf {R α : Type} [Zero R] {encR : R ↪ List Bool}
    {encIn : α ↪ List Bool} {A B : α → GeneralNoncommABPData R}
    (hA : ComputableInPolyTime A encIn (encGeneralNoncommABPDataWith R encR))
    (hB : ComputableInPolyTime B encIn (encGeneralNoncommABPDataWith R encR)) :
    ComputableInPolyTime (fun x => GeneralNoncommABPData.mul (A x) (B x))
      encIn (encGeneralNoncommABPDataWith R encR) := by
  have hmulMat : ∀ {β : Type} {e : β ↪ List Bool} {n1 n2 : β → ℕ} {M₁ M₂ : β → List (List R)},
      ComputableInPolyTime n1 e encUnary → ComputableInPolyTime n2 e encUnary →
      ComputableInPolyTime M₁ e (encList (encList encR)) →
      ComputableInPolyTime M₂ e (encList (encList encR)) →
      ComputableInPolyTime (fun b => GeneralNoncommABPData.mulMat (n1 b) (n2 b) (M₁ b) (M₂ b))
        e (encList (encList encR)) := fun hn1 hn2 hM1 hM2 => by
    unfold GeneralNoncommABPData.mulMat GeneralNoncommABPData.mulMatEntry
    exact ComputableInPolyTime.mapWithInput (by polytime)
      (ComputableInPolyTime.mapWithInput (by polytime) (by polytime))
  unfold GeneralNoncommABPData.mul
  exact encGeneralNoncommABPDataWith_mk_polyTime R encR (by polytime) (by polytime)
    (hmulMat (by polytime) (by polytime) (by polytime) (by polytime))
    (ComputableInPolyTime.mapWithInput (by polytime)
      (hmulMat (by polytime) (by polytime) (by polytime) (by polytime)))

/-- Polynomial-time computability of one RPN stack-machine step `rpnDataStep` for any coefficient
encoding with polynomial-time addition. -/
theorem rpnDataStep_polyTimeOf {R : Type} [AddZeroClass R] [One R] {encR : R ↪ List Bool}
    (hadd : ComputableInPolyTime (fun q : R × R => q.1 + q.2) (encProd encR encR) encR) :
    ComputableInPolyTime
      (fun ⟨⟨n, stk⟩, tok⟩ => rpnDataStep n stk tok)
      (encProd (encProd encUnary (encABPListWith R encR)) (encNoncommFormulaTokenWith R encR))
      (encABPListWith R encR) := by
  have hadd_abp : ComputableInPolyTime
      (fun q : (ℕ × List (GeneralNoncommABPData R)) × NoncommFormulaToken R =>
        GeneralNoncommABPData.add
          (q.1.2.tail.headD (GeneralNoncommABPData.ofConst q.1.1 (0 : R)))
          (q.1.2.headD (GeneralNoncommABPData.ofConst q.1.1 (0 : R))))
      (encProd (encProd encUnary (encABPListWith R encR)) (encNoncommFormulaTokenWith R encR))
      (encGeneralNoncommABPDataWith R encR) :=
    generalAdd_polyTimeOf hadd (by polytime) (by polytime)
  polytime [rpnDataStep]

private theorem sum_sq_le_sq_sum (l : List ℕ) : (l.map (fun k => k ^ 2)).sum ≤ l.sum ^ 2 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    calc a ^ 2 + (t.map (fun k => k ^ 2)).sum
        ≤ a ^ 2 + t.sum ^ 2 := Nat.add_le_add_left ih _
      _ ≤ (a + t.sum) ^ 2 := by
        rw [add_sq]
        omega

/-- Stack invariant preserved across `rpnDataStep`: every ABP on the stack is well-formed over
`n` variables, and the total vertex count grows by at most `2` per token. -/
structure RPNStackInv {R : Type*} [Zero R] (n m : ℕ)
    (stk : List (GeneralNoncommABPData R)) : Prop where
  /-- Every ABP currently on the stack is well-formed. -/
  wellFormed : ∀ G ∈ stk, G.WellFormed
  /-- Every ABP currently on the stack has `numVars = n`. -/
  numVars_eq : ∀ G ∈ stk, G.numVars = n
  /-- Total vertex count across the stack grows by at most `2` per consumed token. -/
  vertexSum_le : (stk.map fun G => G.inner + 2).sum ≤ 2 * m

/-- Each `rpnDataStep` preserves `RPNStackInv` while increasing the token count by `1`. -/
theorem rpnDataStep_invariant_step {R : Type*} [AddZeroClass R] [One R] {m n : ℕ}
    {stk : List (GeneralNoncommABPData R)} {tok : NoncommFormulaToken R}
    (hstk : RPNStackInv n m stk) :
    RPNStackInv n (m + 1) (rpnDataStep n stk tok) := by
  have hsum := hstk.vertexSum_le
  have hleaf : ∀ (G : GeneralNoncommABPData R),
      G.WellFormed → G.numVars = n → G.inner = 0 → RPNStackInv n (m + 1) (G :: stk) :=
    fun G hwf hnv hin =>
      ⟨fun H hH => (List.mem_cons.mp hH).elim (fun h => h ▸ hwf) (hstk.wellFormed H),
        fun H hH => (List.mem_cons.mp hH).elim (fun h => h ▸ hnv) (hstk.numVars_eq H),
        by simp only [List.map_cons, List.sum_cons, hin]; omega⟩
  have hbin : ∀ (op : GeneralNoncommABPData R → GeneralNoncommABPData R →
        GeneralNoncommABPData R),
      (∀ A B, (op A B).WellFormed) → (∀ A B, (op A B).numVars = A.numVars) →
      (∀ A B, (op A B).inner ≤ A.inner + B.inner + 1) →
      !stk.isEmpty = true → !stk.tail.isEmpty = true →
      RPNStackInv n (m + 1)
        (op (stk.tail.headD (GeneralNoncommABPData.ofConst n 0))
            (stk.headD (GeneralNoncommABPData.ofConst n 0)) :: stk.tail.tail) := by
    intro op hop_wf hop_nv hop_in hne1 hne2
    match stk with
    | [] => simp at hne1
    | [_] => simp at hne2
    | b :: a :: rest' =>
      dsimp only [List.tail_cons, List.headD_cons]
      refine ⟨fun G hG => (List.mem_cons.mp hG).elim
          (fun h => h ▸ hop_wf a b) (fun h => hstk.wellFormed G (by simp [h])),
        fun G hG => (List.mem_cons.mp hG).elim
          (fun h => h ▸ (hop_nv a b).trans (hstk.numVars_eq a (by simp)))
          (fun h => hstk.numVars_eq G (by simp [h])), ?_⟩
      simp only [List.map_cons, List.sum_cons] at hsum ⊢
      have := hop_in a b
      omega
  dsimp only [rpnDataStep]
  split_ifs
  · exact hleaf _ (ofVar_wellFormed n tok.varIdx) rfl rfl
  · exact hleaf _ (ofConst_wellFormed n tok.coeff) rfl rfl
  · exact hbin GeneralNoncommABPData.add GeneralNoncommABPData.add_wellFormed
      (fun _ _ => rfl) (fun A B => by dsimp only [GeneralNoncommABPData.add]; omega)
      (by assumption) (by assumption)
  · exact ⟨hstk.wellFormed, hstk.numVars_eq, by omega⟩
  · exact ⟨hstk.wellFormed, hstk.numVars_eq, by omega⟩
  · exact hbin GeneralNoncommABPData.mul mul_wellFormed
      (fun _ _ => rfl) (fun A B => by dsimp only [GeneralNoncommABPData.mul]; omega)
      (by assumption) (by assumption)
  · exact ⟨hstk.wellFormed, hstk.numVars_eq, by omega⟩
  · exact ⟨hstk.wellFormed, hstk.numVars_eq, by omega⟩

private theorem length_encMatWith_le {R : Type} [Zero R] (encR : R ↪ List Bool) {m B : ℕ}
    {M : List (List R)} (hM : UpperTriMat m M) (hB : ∀ r ∈ M, ∀ x ∈ r, (encR x).length ≤ B) :
    (encList (encList encR) M).length ≤ (4 * B + 3) * m ^ 2 := by
  have hrow : ∀ r ∈ M, (encList encR r).length ≤ m * (2 * B + 1) := fun r hr => by
    have hs := List.sum_le_sum (f := fun x => (encR x).length) (g := fun _ => B) (hB r hr)
    rw [List.map_const', List.sum_replicate, smul_eq_mul, hM.row_length_eq r hr] at hs
    rw [Cslib.Encoding.length_encList, hM.row_length_eq r hr]
    linarith
  have hmat := List.sum_le_sum (f := fun r => (encList encR r).length)
    (g := fun _ => m * (2 * B + 1)) hrow
  rw [List.map_const', List.sum_replicate, smul_eq_mul, hM.length_eq] at hmat
  rw [Cslib.Encoding.length_encList, hM.length_eq]
  have h1 : m ≤ m ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) m
  nlinarith

private theorem length_encGeneralNoncommABPDataWith_le {R : Type} [Zero R] (encR : R ↪ List Bool)
    {n B : ℕ} {G : GeneralNoncommABPData R} (hG : G.WellFormed) (hn : G.numVars = n)
    (hcB : ∀ r ∈ G.constRows, ∀ x ∈ r, (encR x).length ≤ B)
    (hvB : ∀ M ∈ G.varMats, ∀ r ∈ M, ∀ x ∈ r, (encR x).length ≤ B) :
    (encGeneralNoncommABPDataWith R encR G).length ≤
      (8 * B + 9) * (n + 1) * (G.inner + 2) ^ 2 + 2 * (n + 1) + 4 := by
  set cm := 4 * B + 3
  set m := G.inner + 2
  have hcLen : (encList (encList encR) G.constRows).length ≤ cm * m ^ 2 :=
    length_encMatWith_le encR hG.constRows_upperTri hcB
  have hvLen : (encList (encList (encList encR)) G.varMats).length ≤
      n * ((2 * cm + 1) * m ^ 2) := by
    have hvsum := List.sum_le_sum (f := fun M => (encList (encList encR) M).length)
      (g := fun _ => cm * m ^ 2) fun M hM =>
        length_encMatWith_le encR (hG.varMats_upperTri M hM) (hvB M hM)
    rw [List.map_const', List.sum_replicate, smul_eq_mul, hG.varMats_length, hn] at hvsum
    rw [Cslib.Encoding.length_encList, hG.varMats_length, hn]
    have hm1 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (by omega)
    nlinarith
  rw [encGeneralNoncommABPDataWith_apply]
  simp only [length_encProd, encUnary_apply, List.length_replicate, hn]
  have hm_ge : G.inner ≤ m := by omega
  have hm_sq : m ≤ m ^ 2 := Nat.le_self_pow (by omega : 2 ≠ 0) m
  have hquad : 8 * B + 9 = 2 * cm + 3 := by omega
  rw [hquad]
  nlinarith

/-- Bound the encoded length of an RPN ABP stack satisfying `RPNStackInv n M stk` when every
matrix entry across the stack encodes in at most `B` bits. -/
theorem length_encABPListWith_le {R : Type} [Zero R] (encR : R ↪ List Bool)
    {n M B : ℕ} {stk : List (GeneralNoncommABPData R)} (hstk : RPNStackInv n M stk)
    (hB : ∀ G ∈ stk,
      (∀ r ∈ G.constRows, ∀ x ∈ r, (encR x).length ≤ B) ∧
      (∀ mat ∈ G.varMats, ∀ r ∈ mat, ∀ x ∈ r, (encR x).length ≤ B)) :
    (encABPListWith R encR stk).length ≤
      8 * (8 * B + 9) * (n + 1) * M ^ 2 + 8 * (n + 1) * M + 18 * M := by
  set K := 8 * B + 9
  have hsum := hstk.vertexSum_le
  have hstkLen : stk.length ≤ 2 * M := by
    have hs : stk.length ≤ (stk.map fun G => G.inner + 2).sum := by
      clear hsum hstk hB
      induction stk with
      | nil => simp
      | cons G t ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega
    exact hs.trans hsum
  have hsqSum : (stk.map fun G => (G.inner + 2) ^ 2).sum ≤ 4 * M ^ 2 := by
    have h1 := sum_sq_le_sq_sum (stk.map fun G => G.inner + 2)
    simp only [List.map_map, Function.comp_def] at h1
    have h2 : (stk.map fun G => G.inner + 2).sum ^ 2 ≤ (2 * M) ^ 2 :=
      Nat.pow_le_pow_left hsum 2
    nlinarith
  have hbound := List.sum_le_sum (f := fun G => (encGeneralNoncommABPDataWith R encR G).length)
    (g := fun G => K * (n + 1) * (G.inner + 2) ^ 2 + (2 * (n + 1) + 4)) fun G hG => by
      have hGL : (encGeneralNoncommABPDataWith R encR G).length ≤
          K * (n + 1) * (G.inner + 2) ^ 2 + 2 * (n + 1) + 4 :=
        length_encGeneralNoncommABPDataWith_le encR
          (hstk.wellFormed G hG) (hstk.numVars_eq G hG) (hB G hG).1 (hB G hG).2
      omega
  rw [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate,
    smul_eq_mul] at hbound
  rw [Cslib.Encoding.length_encList]
  have hmul1 := Nat.mul_le_mul_left (2 * K * (n + 1)) hsqSum
  have hmul2 := Nat.mul_le_mul_left (4 * (n + 1) + 9) hstkLen
  nlinarith

/-- Polynomial-time computability of the RPN formula PIT decider `razShpilkaFormulaDataIsZeroOf`
under `encNoncommFormulaWith R encR`, given polynomial-time `evalRPN` and `isZero`. -/
theorem razShpilkaFormulaIsZeroOf_polyTime {R : Type} [AddZeroClass R] [One R]
    (encR : R ↪ List Bool) {isZero : GeneralNoncommABPData R → Bool}
    (heval : ComputableInPolyTime (fun x : ℕ × List (NoncommFormulaToken R) => evalRPN x.1 x.2)
      (encFormulaRPNInputWith R encR) (encABPListWith R encR))
    (his : ComputableInPolyTime isZero (encGeneralNoncommABPDataWith R encR) encBool) :
    ComputableInPolyTime
      (fun ⟨n, f⟩ => razShpilkaFormulaDataIsZeroOf isZero (n, f.toRPN))
      (encNoncommFormulaWith R encR) encBool := by
  have hdata : ComputableInPolyTime (razShpilkaFormulaDataIsZeroOf isZero)
      (encFormulaRPNInputWith R encR) encBool := by
    unfold razShpilkaFormulaDataIsZeroOf
    exact his.comp (by polytime)
  have hview :
      ComputableInPolyTime
        (fun (⟨n, f⟩ : Σ m : ℕ,
            Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) m) =>
          (n, f.toRPN))
        (encNoncommFormulaWith R encR) (encFormulaRPNInputWith R encR) :=
    ComputableInPolyTime.sigmaView encUnary (encNoncommFormulaRPNWith R encR)
      (fun n (f : Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n) => f.toRPN)
      (fun _ _ => rfl)
  exact hdata.comp' hview

/-- Polynomial-time computability of the RPN formula equivalence decider
`razShpilkaFormulaDataEquivOf` under `encNoncommFormulaPairWith R encR`, given polynomial-time
`evalRPN` and `isEquiv`. -/
theorem razShpilkaFormulaEquivOf_polyTime {R : Type} [AddZeroClass R] [One R]
    (encR : R ↪ List Bool) {isEquiv : GeneralNoncommABPPairData R → Bool}
    (heval : ComputableInPolyTime (fun x : ℕ × List (NoncommFormulaToken R) => evalRPN x.1 x.2)
      (encFormulaRPNInputWith R encR) (encABPListWith R encR))
    (heq : ComputableInPolyTime isEquiv (encGeneralNoncommABPPairDataWith R encR) encBool) :
    ComputableInPolyTime
      (fun ⟨n, f, g⟩ => razShpilkaFormulaDataEquivOf isEquiv (n, (f.toRPN, g.toRPN)))
      (encNoncommFormulaPairWith R encR) encBool := by
  have hdata : ComputableInPolyTime (razShpilkaFormulaDataEquivOf isEquiv)
      (encFormulaPairRPNInputWith R encR) encBool := by
    have hfun : razShpilkaFormulaDataEquivOf isEquiv =
        fun x =>
          let dummy := GeneralNoncommABPData.ofConst x.1 (0 : R)
          let G₁ := (evalRPN x.1 x.2.1).headD dummy
          let G₂ := (evalRPN x.1 x.2.2).headD dummy
          isEquiv ⟨x.1, G₁.inner, G₁.constRows, G₁.varMats,
            G₂.inner, G₂.constRows, G₂.varMats⟩ := by
      funext ⟨_, _, _⟩
      rfl
    rw [hfun]
    have hG : ∀ (sel : List (NoncommFormulaToken R) × List (NoncommFormulaToken R) →
          List (NoncommFormulaToken R)),
        ComputableInPolyTime sel (encFormulaRPNPairWith R encR)
          (encNoncommFormulaRPNWith R encR) →
        ComputableInPolyTime
          (fun x : ℕ × (List (NoncommFormulaToken R) × List (NoncommFormulaToken R)) =>
            (evalRPN x.1 (sel x.2)).headD (GeneralNoncommABPData.ofConst x.1 (0 : R)))
          (encFormulaPairRPNInputWith R encR) (encGeneralNoncommABPDataWith R encR) := by
      intro sel hsel
      have hE : ComputableInPolyTime
          (fun x : ℕ × (List (NoncommFormulaToken R) × List (NoncommFormulaToken R)) =>
            evalRPN x.1 (sel x.2))
          (encFormulaPairRPNInputWith R encR) (encABPListWith R encR) :=
        heval.comp ((ComputableInPolyTime.fst _ _).prod (hsel.comp (ComputableInPolyTime.snd _ _)))
      polytime
    have hG1 := hG Prod.fst (ComputableInPolyTime.fst _ _)
    have hG2 := hG Prod.snd (ComputableInPolyTime.snd _ _)
    exact heq.comp (encGeneralNoncommABPPairDataWith_mk_polyTime R encR (by polytime)
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime))
  have hview :
      ComputableInPolyTime
        (fun (⟨n, f, g⟩ : Σ m : ℕ,
            Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) m ×
            Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) m) =>
          (n, (f.toRPN, g.toRPN)))
        (encNoncommFormulaPairWith R encR) (encFormulaPairRPNInputWith R encR) :=
    ComputableInPolyTime.sigmaView encUnary (encFormulaRPNPairWith R encR)
      (fun n (fg :
          Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n ×
          Cslib.Circuits.Formula (Cslib.Circuits.arithSignature R) n) =>
        (fg.1.toRPN, fg.2.toRPN))
      (fun _ _ => rfl)
  exact hdata.comp' hview

private theorem evalRPN_zmod_polyTime (p : ℕ) [Fact p.Prime] :
    ComputableInPolyTime (fun x : ℕ × List (NoncommFormulaToken (ZMod p)) => evalRPN x.1 x.2)
      (encFormulaRPNInputWith (ZMod p) (encZMod p))
      (encABPListWith (ZMod p) (encZMod p)) := by
  let encPair := encFormulaRPNInputWith (ZMod p) (encZMod p)
  let K := 8 * zmodMaxLen p + 9
  exact (foldlWith_spec
    (encIn := encPair) (encP := encUnary) (encA := encNoncommFormulaToken p)
    (encB := encABPListWith (ZMod p) (encZMod p)) (encL := encNoncommFormulaRPN p)
    (par := fun x => x.1) (list := fun x => x.2) (init := fun _ => [])
    (by polytime) (by polytime) (by polytime) (rpnDataStep_polyTimeOf (by polytime))
    (fun x consumed stk => RPNStackInv x.1 consumed.length stk)
    (fun _ => ⟨fun _ h => by simp at h, fun _ h => by simp at h, by simp⟩)
    (fun _ _ _ tok _ hinv => by
      simpa only [List.length_append, List.length_singleton] using
        rpnDataStep_invariant_step (tok := tok) hinv)
    (PolyBounded.of_forall_le (16 * K + 40) 4 fun _ => le_rfl)
    (fun x consumed stk hpref hinv => by
      have hn_le : x.1 ≤ (encPair x).length := by enc_len [encPair, encFormulaRPNInputWith]
      have htoks_le : x.2.length ≤ (encPair x).length :=
        (length_le_length_encList _ x.2).trans
          (length_le_encProd_right encUnary (encNoncommFormulaRPN p) x)
      have hstkLen := length_encABPListWith_le (encZMod p) (B := zmodMaxLen p)
        ⟨hinv.wellFormed, hinv.numVars_eq,
          hinv.vertexSum_le.trans (Nat.mul_le_mul_left 2 (hpref.length_le.trans htoks_le))⟩
        (fun _ _ => ⟨fun _ _ z _ => length_encZMod_le z, fun _ _ _ _ z _ => length_encZMod_le z⟩)
      set M := (encPair x).length
      have h_xM : (x.1 + 1) * M ^ 2 ≤ (M + 1) ^ 4 := by
        have h1 := Nat.mul_le_mul (show x.1 + 1 ≤ M + 1 by omega)
          (Nat.pow_le_pow_left (show M ≤ M + 1 by omega) 2)
        nlinarith
      have h_xM1 : (x.1 + 1) * M ≤ (M + 1) ^ 4 := by
        have h1 := Nat.mul_le_mul (show x.1 + 1 ≤ M + 1 by omega) (show M ≤ M + 1 by omega)
        nlinarith
      have h_M : M ≤ (M + 1) ^ 4 := by nlinarith
      have h_t1 : 8 * K * (x.1 + 1) * M ^ 2 ≤ 8 * K * (M + 1) ^ 4 := by
        rw [Nat.mul_assoc (8 * K)]
        exact Nat.mul_le_mul_left _ h_xM
      dsimp only [K] at h_t1 ⊢
      nlinarith)).1

end FormulaPolyTime

section FormulaAlgorithms

/-- Polynomial-time computability of the RPN formula PIT decider under `encNoncommFormula p`. -/
theorem razShpilkaFormulaIsZero_polyTime (p : ℕ) [Fact p.Prime] :
    ComputableInPolyTime
      (fun ⟨n, f⟩ => razShpilkaFormulaDataIsZero (p := p) (n, f.toRPN))
      (encNoncommFormula p) encBool :=
  razShpilkaFormulaIsZeroOf_polyTime (encZMod p) (evalRPN_zmod_polyTime p)
    razShpilkaGeneralDataIsZero_polyTime

/-- Polynomial-time computability of the RPN formula equivalence decider under
`encNoncommFormulaPair p`. -/
theorem razShpilkaFormulaEquiv_polyTime (p : ℕ) [Fact p.Prime] :
    ComputableInPolyTime
      (fun ⟨n, f, g⟩ => razShpilkaFormulaDataEquiv (p := p) (n, (f.toRPN, g.toRPN)))
      (encNoncommFormulaPair p) encBool :=
  razShpilkaFormulaEquivOf_polyTime (encZMod p) (evalRPN_zmod_polyTime p)
    razShpilkaGeneralDataEquiv_polyTime

end FormulaAlgorithms

end NoncommFormulaPolyTime

end Cslib.Circuits.Arithmetic
