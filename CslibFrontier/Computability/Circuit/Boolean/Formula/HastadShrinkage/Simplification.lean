/-
Copyright (c) 2026 Uladzislau Artsemyeu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction

/-!
# Håstad's formula simplification and restriction commutativity

To analyze Håstad's `p²` shrinkage for De Morgan formulas [Hastad1998], we represent formulas
in negation normal form over `{const, lit, and, or}` (`DMFormula`) and implement Håstad's
bottom-up restriction-simplification operator (`simplifyRestrict`), which propagates constants and
applies the one-variable simplification rules (`x_i ∧ ψ(x_i) ↦ x_i ∧ ψ(true)` and
`x_i ∨ ψ(x_i) ↦ x_i ∨ ψ(false)`).

Separating `DMFormula` from `Formula Boolean.signature n` (whose `gate` children live in
`Fin (signature.Arity op) → Formula`) allows direct structural pattern matching on literals and
binary connectives during bottom-up simplification and syntactic De Morgan duality.

We prove all structural invariants of `simplifyRestrict`: semantic correctness
(`eval_simplifyRestrict`), leaf-size monotonicity (`leafSize_simplifyRestrict_le`), composition
by left-biased union (`simplifyRestrict_simplifyRestrict`), duality
(`simplifyRestrict_dual`), and the bridge from native `Formula Boolean.signature n` to `DMFormula`
(`formulaSize_comp_fill_le_simplifyRestrict`).

## Main definitions

* `Cslib.Circuits.Formula.Hastad.DMFormula`: De Morgan formulas with negations at the leaves.
* `Cslib.Circuits.Formula.Hastad.DMContext`: one-hole monotone contexts over `DMFormula`.
* `Cslib.Circuits.Formula.Hastad.Compatible`, `Cslib.Circuits.Formula.Hastad.union`,
  `Cslib.Circuits.Formula.Hastad.single`: compatibility and combination of partial assignments.
* `Cslib.Circuits.Formula.Hastad.simplifyRestrict`: Håstad's bottom-up simplification with
  one-variable rules.

## Main results

* `Cslib.Circuits.Formula.Hastad.eval_simplifyRestrict`: simplification preserves the restricted
  Boolean function.
* `Cslib.Circuits.Formula.Hastad.simplifyRestrict_simplifyRestrict`: composition by left-biased
  union for arbitrary partial assignments. Compatible restrictions commute since their left-biased
  unions coincide [Hastad1998, Lemma 3.1].
* `Cslib.Circuits.Formula.Hastad.formulaSize_comp_fill_le_simplifyRestrict`: native formula size
  of `f ∘ ρ.fill` is at most `(simplifyRestrict ρ φ).leafSize`.

## References

* [J. Håstad, *The Shrinkage Exponent of de Morgan Formulas is 2*][Hastad1998]
-/

public section

namespace Cslib.Circuits.Formula.Hastad

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.BitString Finset Function
open scoped BigOperators

variable {n : ℕ}

/-! ### De Morgan formulas with literals at the leaves -/

/-- A De Morgan formula in negation normal form on `n` Boolean inputs, with literals `lit i neg`
(`x_i` when `neg = false`, `¬ x_i` when `neg = true`), constants, binary conjunctions, and binary
disjunctions. -/
inductive DMFormula (n : ℕ) : Type
  | const (b : Bool) : DMFormula n
  | lit (i : Fin n) (neg : Bool) : DMFormula n
  | and (φ₁ φ₂ : DMFormula n) : DMFormula n
  | or (φ₁ φ₂ : DMFormula n) : DMFormula n
  deriving DecidableEq, Repr

namespace DMFormula

/-- Evaluating a `DMFormula` on an input string `x`. -/
@[expose] def eval : DMFormula n → BitString n → Bool
  | const b, _ => b
  | lit i neg, x => x i != neg
  | and φ₁ φ₂, x => φ₁.eval x && φ₂.eval x
  | or φ₁ φ₂, x => φ₁.eval x || φ₂.eval x

@[simp, scoped grind =] theorem eval_const (b : Bool) (x : BitString n) :
    (const b : DMFormula n).eval x = b := rfl
@[simp] theorem eval_lit (i : Fin n) (neg : Bool) (x : BitString n) :
    (lit i neg : DMFormula n).eval x = (x i != neg) := rfl
@[simp, scoped grind =] theorem eval_and (φ₁ φ₂ : DMFormula n) (x : BitString n) :
    (and φ₁ φ₂).eval x = (φ₁.eval x && φ₂.eval x) := rfl
@[simp, scoped grind =] theorem eval_or (φ₁ φ₂ : DMFormula n) (x : BitString n) :
    (or φ₁ φ₂).eval x = (φ₁.eval x || φ₂.eval x) := rfl

/-- Number of literal leaves of a `DMFormula` (`L(φ)`). -/
@[expose] def leafSize : DMFormula n → ℕ
  | const _ => 0
  | lit _ _ => 1
  | and φ₁ φ₂ => φ₁.leafSize + φ₂.leafSize
  | or φ₁ φ₂ => φ₁.leafSize + φ₂.leafSize

@[simp] theorem leafSize_const (b : Bool) : (const b : DMFormula n).leafSize = 0 := rfl
@[simp] theorem leafSize_lit (i : Fin n) (neg : Bool) :
    (lit i neg : DMFormula n).leafSize = 1 := rfl
@[simp, scoped grind =] theorem leafSize_and (φ₁ φ₂ : DMFormula n) :
    (and φ₁ φ₂).leafSize = φ₁.leafSize + φ₂.leafSize := rfl
@[simp, scoped grind =] theorem leafSize_or (φ₁ φ₂ : DMFormula n) :
    (or φ₁ φ₂).leafSize = φ₁.leafSize + φ₂.leafSize := rfl

/-- Number of literal leaves of `φ` labelled by variable `v`. -/
@[expose] def occ (v : Fin n) : DMFormula n → ℕ
  | const _ => 0
  | lit i _ => if i = v then 1 else 0
  | and φ₁ φ₂ => occ v φ₁ + occ v φ₂
  | or φ₁ φ₂ => occ v φ₁ + occ v φ₂

@[simp] theorem occ_const (v : Fin n) (c : Bool) : (const c : DMFormula n).occ v = 0 := rfl

@[simp] theorem occ_lit (v i : Fin n) (pos : Bool) :
    (lit i pos).occ v = if i = v then 1 else 0 := rfl

@[simp] theorem occ_and (v : Fin n) (φ₁ φ₂ : DMFormula n) :
    (and φ₁ φ₂).occ v = φ₁.occ v + φ₂.occ v := rfl

@[simp] theorem occ_or (v : Fin n) (φ₁ φ₂ : DMFormula n) :
    (or φ₁ φ₂).occ v = φ₁.occ v + φ₂.occ v := rfl

/-- The sum of variable occurrence counts across all variables equals `leafSize`. -/
theorem sum_occ_eq_leafSize (φ : DMFormula n) : ∑ v : Fin n, φ.occ v = φ.leafSize := by
  induction φ <;> simp [sum_add_distrib, *]

/-- Total tree node count, strictly positive and strictly decreasing on proper subformulas. -/
private def nodeSize : DMFormula n → ℕ
  | const _ => 1
  | lit _ _ => 1
  | and φ₁ φ₂ => 1 + φ₁.nodeSize + φ₂.nodeSize
  | or φ₁ φ₂ => 1 + φ₁.nodeSize + φ₂.nodeSize

@[simp] private theorem nodeSize_const (b : Bool) : (const b : DMFormula n).nodeSize = 1 := rfl
@[simp] private theorem nodeSize_lit (i : Fin n) (neg : Bool) :
    (lit i neg : DMFormula n).nodeSize = 1 := rfl
@[simp] private theorem nodeSize_and (φ₁ φ₂ : DMFormula n) :
    (and φ₁ φ₂).nodeSize = 1 + φ₁.nodeSize + φ₂.nodeSize := rfl
@[simp] private theorem nodeSize_or (φ₁ φ₂ : DMFormula n) :
    (or φ₁ φ₂).nodeSize = 1 + φ₁.nodeSize + φ₂.nodeSize := rfl

private theorem one_le_nodeSize (φ : DMFormula n) : 1 ≤ φ.nodeSize := by
  cases φ <;> simp <;> omega

/-- Variables appearing at leaves of `φ`. -/
@[expose] def vars : DMFormula n → Finset (Fin n)
  | const _ => ∅
  | lit i _ => {i}
  | and φ₁ φ₂ => φ₁.vars ∪ φ₂.vars
  | or φ₁ φ₂ => φ₁.vars ∪ φ₂.vars

@[simp] theorem vars_const (b : Bool) : (const b : DMFormula n).vars = ∅ := rfl
@[simp] theorem vars_lit (i : Fin n) (neg : Bool) :
    (lit i neg : DMFormula n).vars = {i} := rfl
@[simp] theorem vars_and (φ₁ φ₂ : DMFormula n) :
    (and φ₁ φ₂).vars = φ₁.vars ∪ φ₂.vars := rfl
@[simp] theorem vars_or (φ₁ φ₂ : DMFormula n) :
    (or φ₁ φ₂).vars = φ₁.vars ∪ φ₂.vars := rfl

theorem card_vars_le_leafSize (φ : DMFormula n) : φ.vars.card ≤ φ.leafSize := by
  induction φ with
  | const _ | lit _ _ => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => exact (card_union_le _ _).trans (Nat.add_le_add ih₁ ih₂)

/-- `NoConst φ` means `φ` contains no constant nodes. -/
@[expose] def NoConst : DMFormula n → Prop
  | const _ => False
  | lit _ _ => True
  | and φ₁ φ₂ => φ₁.NoConst ∧ φ₂.NoConst
  | or φ₁ φ₂ => φ₁.NoConst ∧ φ₂.NoConst

@[simp] theorem noConst_const (b : Bool) : (const b : DMFormula n).NoConst ↔ False := Iff.rfl
@[simp] theorem noConst_lit (i : Fin n) (neg : Bool) :
    (lit i neg : DMFormula n).NoConst := trivial
@[simp] theorem noConst_and {φ₁ φ₂ : DMFormula n} :
    (and φ₁ φ₂).NoConst ↔ φ₁.NoConst ∧ φ₂.NoConst := Iff.rfl
@[simp] theorem noConst_or {φ₁ φ₂ : DMFormula n} :
    (or φ₁ φ₂).NoConst ↔ φ₁.NoConst ∧ φ₂.NoConst := Iff.rfl

theorem NoConst.one_le_leafSize {φ : DMFormula n} (hφ : φ.NoConst) : 1 ≤ φ.leafSize := by
  induction φ with
  | const _ => exact hφ.elim
  | lit _ _ => simp
  | and _ _ ih₁ _ | or _ _ ih₁ _ => exact Nat.le_add_right_of_le (ih₁ hφ.1)

private theorem NoConst.eq_lit_of_leafSize_eq_one {φ : DMFormula n} (hφ : φ.NoConst)
    (h1 : φ.leafSize = 1) : ∃ i neg, φ = lit i neg := by
  cases φ with
  | const _ => exact hφ.elim
  | lit i neg => exact ⟨i, neg, rfl⟩
  | and _ _ | or _ _ =>
    have := hφ.1.one_le_leafSize
    have := hφ.2.one_le_leafSize
    grind

/-- A formula is either a constant or contains no constants. -/
@[expose] def IsConstOrNoConst (φ : DMFormula n) : Prop :=
  (∃ b, φ = const b) ∨ φ.NoConst

theorem IsConstOrNoConst.leafSize_eq_zero_iff {φ : DMFormula n} (hφ : φ.IsConstOrNoConst) :
    φ.leafSize = 0 ↔ ∃ b, φ = const b :=
  ⟨fun h0 => hφ.elim id fun h => absurd h.one_le_leafSize (by omega), fun ⟨_, hb⟩ => hb ▸ rfl⟩

theorem IsConstOrNoConst.eq_lit_of_leafSize_eq_one {φ : DMFormula n} (hφ : φ.IsConstOrNoConst)
    (h1 : φ.leafSize = 1) : ∃ i neg, φ = lit i neg :=
  hφ.elim (fun ⟨_, hb⟩ => by simp [hb] at h1) (·.eq_lit_of_leafSize_eq_one h1)

theorem IsConstOrNoConst.noConst_of_one_le_leafSize {φ : DMFormula n} (hφ : φ.IsConstOrNoConst)
    (h1 : 1 ≤ φ.leafSize) : φ.NoConst :=
  hφ.elim (fun ⟨_, hb⟩ => by simp [hb] at h1) id

private theorem IsConstOrNoConst.noConst_of_ne_const {φ : DMFormula n} (hφ : φ.IsConstOrNoConst)
    (hne : ∀ b, φ ≠ const b) : φ.NoConst :=
  hφ.elim (fun ⟨b, hb⟩ => absurd hb (hne b)) id

/-- Normal form for outputs of `simplifyRestrict`: no interior constants and no active
one-variable rule at any gate. -/
private def IsReduced : DMFormula n → Prop
  | const _ => True
  | lit _ _ => True
  | and φ₁ φ₂ =>
    φ₁.NoConst ∧ φ₂.NoConst ∧ φ₁.IsReduced ∧ φ₂.IsReduced ∧
    (∀ i neg, φ₁ = lit i neg → i ∉ φ₂.vars) ∧
    (∀ j neg, φ₂ = lit j neg → j ∉ φ₁.vars)
  | or φ₁ φ₂ =>
    φ₁.NoConst ∧ φ₂.NoConst ∧ φ₁.IsReduced ∧ φ₂.IsReduced ∧
    (∀ i neg, φ₁ = lit i neg → i ∉ φ₂.vars) ∧
    (∀ j neg, φ₂ = lit j neg → j ∉ φ₁.vars)

/-- Syntactic De Morgan dual `¬ φ`. -/
@[expose] def dual : DMFormula n → DMFormula n
  | const b => const (!b)
  | lit i neg => lit i (!neg)
  | and φ₁ φ₂ => or φ₁.dual φ₂.dual
  | or φ₁ φ₂ => and φ₁.dual φ₂.dual

@[simp] theorem dual_const (b : Bool) : (const b : DMFormula n).dual = const (!b) := rfl
@[simp] theorem dual_lit (i : Fin n) (neg : Bool) :
    (lit i neg : DMFormula n).dual = lit i (!neg) := rfl
@[simp] theorem dual_and (φ₁ φ₂ : DMFormula n) :
    (and φ₁ φ₂).dual = or φ₁.dual φ₂.dual := rfl
@[simp] theorem dual_or (φ₁ φ₂ : DMFormula n) :
    (or φ₁ φ₂).dual = and φ₁.dual φ₂.dual := rfl

@[simp] theorem dual_dual (φ : DMFormula n) : φ.dual.dual = φ := by
  induction φ <;> simp [*]

@[simp] theorem leafSize_dual (φ : DMFormula n) : φ.dual.leafSize = φ.leafSize := by
  induction φ <;> simp [*]

@[simp] private theorem nodeSize_dual (φ : DMFormula n) : φ.dual.nodeSize = φ.nodeSize := by
  induction φ <;> simp [*]

/-- Helper indicator for `.or` nodes, used to strictly decrease induction rank on De Morgan dual. -/
private def isOrNat : DMFormula n → ℕ
  | or _ _ => 1
  | _ => 0

private theorem isOrNat_le (φ : DMFormula n) : φ.isOrNat ≤ 1 := by
  cases φ <;> simp [isOrNat]

/-- Auxiliary induction measure that decreases both for proper subformulas and from `.or φ₁ φ₂`
to `.and φ₁.dual φ₂.dual`. -/
private def rank (φ : DMFormula n) : ℕ :=
  2 * (φ.leafSize + φ.nodeSize) + φ.isOrNat

private theorem rank_and_dual_lt_or (φ₁ φ₂ : DMFormula n) :
    (and φ₁.dual φ₂.dual).rank < (or φ₁ φ₂).rank := by
  simp [rank, isOrNat]

private theorem rank_lt_of_size_lt {ψ φ : DMFormula n}
    (h : ψ.leafSize + ψ.nodeSize < φ.leafSize + φ.nodeSize) : ψ.rank < φ.rank := by
  have h1 := ψ.isOrNat_le
  have h2 := φ.isOrNat_le
  unfold rank
  omega

@[local simp] private theorem occ_dual (v : Fin n) (φ : DMFormula n) :
    φ.dual.occ v = φ.occ v := by
  induction φ <;> simp [*]

@[simp] theorem vars_dual (φ : DMFormula n) : φ.dual.vars = φ.vars := by
  induction φ <;> simp [*]

@[simp] theorem noConst_dual {φ : DMFormula n} : φ.dual.NoConst ↔ φ.NoConst := by
  induction φ <;> simp [*]

private theorem IsConstOrNoConst.dual {φ : DMFormula n} (hφ : φ.IsConstOrNoConst) :
    φ.dual.IsConstOrNoConst :=
  hφ.elim (fun ⟨b, hb⟩ => Or.inl ⟨!b, by simp [hb]⟩) (fun h => Or.inr (noConst_dual.mpr h))

@[simp] theorem eval_dual (φ : DMFormula n) (x : BitString n) : φ.dual.eval x = !φ.eval x := by
  induction φ with
  | lit i neg => cases hx : x i <;> cases neg <;> simp [hx]
  | _ => simp [Bool.not_and, Bool.not_or, *]

private theorem IsReduced.dual {φ : DMFormula n} (hφ : φ.IsReduced) : φ.dual.IsReduced := by
  induction φ with
  | const _ | lit _ _ => trivial
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    rcases hφ with ⟨hc₁, hc₂, hr₁, hr₂, hl₁, hl₂⟩
    exact ⟨noConst_dual.mpr hc₁, noConst_dual.mpr hc₂, ih₁ hr₁, ih₂ hr₂,
      fun i neg h => by simpa using hl₁ i (!neg) (by simpa using congrArg DMFormula.dual h),
      fun j neg h => by simpa using hl₂ j (!neg) (by simpa using congrArg DMFormula.dual h)⟩

/-! ### Bridge to native `Formula Boolean.signature n` -/

/-- Translate a `DMFormula` to a native `Formula Boolean.signature n`. -/
@[expose] def toFormula : DMFormula n → Formula signature n
  | const b => Formula.const b
  | lit i false => Formula.input i
  | lit i true => (Formula.input i).not
  | and φ₁ φ₂ => φ₁.toFormula.and φ₂.toFormula
  | or φ₁ φ₂ => φ₁.toFormula.or φ₂.toFormula

theorem eval_toFormula (φ : DMFormula n) (x : BitString n) :
    φ.toFormula.eval interpretation x = φ.eval x := by
  induction φ with
  | lit _ neg => cases neg <;> simp [toFormula]
  | _ => simp [toFormula, *]

theorem leafSize_toFormula (φ : DMFormula n) : φ.toFormula.leafSize = φ.leafSize := by
  induction φ with
  | lit _ neg => cases neg <;> simp [toFormula]
  | _ => simp [toFormula, *]

/-- Constant-propagating conjunction helper. -/
@[expose] def mkAndConst (φ ψ : DMFormula n) : DMFormula n :=
  match φ with
  | const false => const false
  | const true => ψ
  | _ =>
    match ψ with
    | const false => const false
    | const true => φ
    | _ => and φ ψ

/-- Constant-propagating disjunction helper. -/
@[expose] def mkOrConst (φ ψ : DMFormula n) : DMFormula n :=
  match φ with
  | const true => const true
  | const false => ψ
  | _ =>
    match ψ with
    | const true => const true
    | const false => φ
    | _ => or φ ψ

private theorem mkOrConst_eq_dual_mkAndConst (φ ψ : DMFormula n) :
    mkOrConst φ ψ = (mkAndConst φ.dual ψ.dual).dual := by
  cases φ with
  | const b => cases b <;> simp [mkOrConst, mkAndConst]
  | lit _ _ | and _ _ | or _ _ =>
    cases ψ with
    | const b => cases b <;> simp [mkOrConst, mkAndConst]
    | lit _ _ | and _ _ | or _ _ => simp [mkOrConst, mkAndConst]

theorem eval_mkAndConst (φ ψ : DMFormula n) (x : BitString n) :
    (mkAndConst φ ψ).eval x = (φ.eval x && ψ.eval x) := by
  fun_cases mkAndConst φ ψ <;> simp

theorem eval_mkOrConst (φ ψ : DMFormula n) (x : BitString n) :
    (mkOrConst φ ψ).eval x = (φ.eval x || ψ.eval x) := by
  simp [mkOrConst_eq_dual_mkAndConst, eval_mkAndConst, Bool.not_and]

theorem leafSize_mkAndConst_le (φ ψ : DMFormula n) :
    (mkAndConst φ ψ).leafSize ≤ φ.leafSize + ψ.leafSize := by
  fun_cases mkAndConst φ ψ <;> simp

theorem leafSize_mkOrConst_le (φ ψ : DMFormula n) :
    (mkOrConst φ ψ).leafSize ≤ φ.leafSize + ψ.leafSize := by
  simpa [mkOrConst_eq_dual_mkAndConst] using leafSize_mkAndConst_le φ.dual ψ.dual

theorem occ_mkAndConst_le (v : Fin n) (φ ψ : DMFormula n) :
    (mkAndConst φ ψ).occ v ≤ φ.occ v + ψ.occ v := by
  fun_cases mkAndConst φ ψ <;> simp

theorem occ_mkOrConst_le (v : Fin n) (φ ψ : DMFormula n) :
    (mkOrConst φ ψ).occ v ≤ φ.occ v + ψ.occ v := by
  simpa [mkOrConst_eq_dual_mkAndConst] using occ_mkAndConst_le v φ.dual ψ.dual

theorem IsConstOrNoConst.mkAndConst {φ ψ : DMFormula n}
    (hφ : φ.IsConstOrNoConst) (hψ : ψ.IsConstOrNoConst) :
    (DMFormula.mkAndConst φ ψ).IsConstOrNoConst := by
  fun_cases DMFormula.mkAndConst φ ψ
  · exact Or.inl ⟨false, rfl⟩
  · exact hψ
  · exact Or.inl ⟨false, rfl⟩
  · exact hφ
  · exact Or.inr ⟨hφ.noConst_of_ne_const fun b => by cases b <;> assumption,
      hψ.noConst_of_ne_const fun b => by cases b <;> assumption⟩

theorem IsConstOrNoConst.mkOrConst {φ ψ : DMFormula n}
    (hφ : φ.IsConstOrNoConst) (hψ : ψ.IsConstOrNoConst) :
    (DMFormula.mkOrConst φ ψ).IsConstOrNoConst := by
  rw [mkOrConst_eq_dual_mkAndConst]
  exact (hφ.dual.mkAndConst hψ.dual).dual

/-- Convert a native `Formula Boolean.signature n` into a `DMFormula n`. -/
def ofFormula (F : Formula signature n) : DMFormula n :=
  match F with
  | Formula.input i => lit i false
  | Formula.gate (.const c) _ => const c
  | Formula.gate .not args => (ofFormula (args 0)).dual
  | Formula.gate .and args => mkAndConst (ofFormula (args 0)) (ofFormula (args 1))
  | Formula.gate .or args => mkOrConst (ofFormula (args 0)) (ofFormula (args 1))

theorem eval_ofFormula (F : Formula signature n) (x : BitString n) :
    (ofFormula F).eval x = F.eval interpretation x := by
  induction F with
  | input i => simp [ofFormula]
  | gate op args ih =>
    cases op <;> simp [ofFormula, eval_mkAndConst, eval_mkOrConst, interpretation, ih]

theorem leafSize_ofFormula_le (F : Formula signature n) :
    (ofFormula F).leafSize ≤ F.leafSize := by
  induction F with
  | input _ => simp [ofFormula]
  | gate op _ ih =>
    cases op with
    | const _ => simp [ofFormula]
    | not => simpa [ofFormula, Formula.leafSize, Fin.sum_univ_one] using ih 0
    | and | or =>
      simp only [ofFormula, Formula.leafSize, Fin.sum_univ_two]
      first
      | exact (leafSize_mkAndConst_le _ _).trans (Nat.add_le_add (ih 0) (ih 1))
      | exact (leafSize_mkOrConst_le _ _).trans (Nat.add_le_add (ih 0) (ih 1))

theorem isConstOrNoConst_ofFormula (F : Formula signature n) :
    (ofFormula F).IsConstOrNoConst := by
  induction F with
  | input _ => exact Or.inr trivial
  | gate op _ ih =>
    cases op with
    | const c => exact Or.inl ⟨c, rfl⟩
    | not => exact (ih 0).dual
    | and => exact (ih 0).mkAndConst (ih 1)
    | or => exact (ih 0).mkOrConst (ih 1)

end DMFormula

/-! ### Compatibility and union of partial assignments -/

/-- Partial assignment fixing a single variable `i` to `b`. -/
@[expose] def single (i : Fin n) (b : Bool) : PartialAssignment (Fin n) :=
  update PartialAssignment.empty i (some b)

@[simp] theorem single_self (i : Fin n) (b : Bool) : single i b i = some b := by
  simp [single]

@[simp] theorem single_of_ne {i j : Fin n} (h : j ≠ i) (b : Bool) : single i b j = none := by
  simp [single, h]

/-- Two partial assignments are compatible if they never assign opposite constants to the same
variable [Hastad1998, Section 3]. -/
@[expose] def Compatible (ρ₁ ρ₂ : PartialAssignment (Fin n)) : Prop :=
  ∀ i b₁ b₂, ρ₁ i = some b₁ → ρ₂ i = some b₂ → b₁ = b₂

/-- Combined partial assignment `ρ₁ ∘ ρ₂` fixing every variable fixed by either `ρ₁` or `ρ₂`. -/
@[expose] def union (ρ₁ ρ₂ : PartialAssignment (Fin n)) : PartialAssignment (Fin n) :=
  fun i => (ρ₁ i).or (ρ₂ i)

@[simp] theorem union_apply (ρ₁ ρ₂ : PartialAssignment (Fin n)) (i : Fin n) :
    union ρ₁ ρ₂ i = (ρ₁ i).or (ρ₂ i) :=
  rfl

theorem Compatible.symm {ρ₁ ρ₂ : PartialAssignment (Fin n)} (h : Compatible ρ₁ ρ₂) :
    Compatible ρ₂ ρ₁ :=
  fun i b₂ b₁ h₂ h₁ => (h i b₁ b₂ h₁ h₂).symm

theorem compatible_single_of_eq_none {i : Fin n} {b : Bool} {ρ : PartialAssignment (Fin n)}
    (h : ρ i = none) : Compatible (single i b) ρ := by
  intro j _ _ h₁ h₂
  by_cases hji : j = i <;> simp_all [single]

theorem Compatible.union_comm {ρ₁ ρ₂ : PartialAssignment (Fin n)} (h : Compatible ρ₁ ρ₂) :
    union ρ₁ ρ₂ = union ρ₂ ρ₁ := by
  funext i
  cases h₁ : ρ₁ i <;> cases h₂ : ρ₂ i <;> simp only [union_apply, h₁, h₂, Option.or_none,
    Option.none_or, Option.some_or]
  exact congrArg some (h i _ _ h₁ h₂)

private theorem union_single_of_eq_some {ρ : PartialAssignment (Fin n)} {i : Fin n} {b : Bool}
    (h : ρ i = some b) : union (single i b) ρ = ρ := by
  funext j
  by_cases hji : j = i <;> simp [hji, h]

theorem union_single_eq_update {ρ : PartialAssignment (Fin n)} {i : Fin n} {b : Bool}
    (h : ρ i = none) : union ρ (single i b) = update ρ i (some b) := by
  funext j
  by_cases hji : j = i <;> simp [hji, h]

/-- Filling with a left-biased union is composition of the two fill maps. -/
theorem fill_union (ρ₁ ρ₂ : PartialAssignment (Fin n))
    (x : BitString n) :
    (union ρ₁ ρ₂).fill x = ρ₁.fill (ρ₂.fill x) := by
  funext i
  cases h1 : ρ₁ i <;> simp [PartialAssignment.fill, h1]

/-! ### Håstad's simplification with one-variable rules -/

private def wrapLit (isLeft : Bool) (i : Fin n) (neg : Bool) (ψ : DMFormula n) : DMFormula n :=
  match ψ with
  | .const false => .const false
  | .const true => .lit i neg
  | ψ' => if isLeft then .and (.lit i neg) ψ' else .and ψ' (.lit i neg)

private theorem wrapLit_bounds (isLeft : Bool) (i : Fin n) (neg : Bool) (ψ : DMFormula n) :
    (wrapLit isLeft i neg ψ).leafSize ≤ 1 + ψ.leafSize ∧
    (wrapLit isLeft i neg ψ).nodeSize ≤ 2 + ψ.nodeSize := by
  fun_cases wrapLit isLeft i neg ψ <;> simp

private theorem wrapLit_and_bounds (isLeft : Bool) (i : Fin n) (neg : Bool)
    {φ₁ φ₂ ψ : DMFormula n}
    (h1 : 1 ≤ (if isLeft then φ₁ else φ₂).leafSize)
    (hl : ψ.leafSize ≤ (if isLeft then φ₂ else φ₁).leafSize)
    (hn : ψ.nodeSize ≤ (if isLeft then φ₂ else φ₁).nodeSize) :
    (wrapLit isLeft i neg ψ).leafSize ≤ (φ₁.and φ₂).leafSize ∧
    (wrapLit isLeft i neg ψ).nodeSize ≤ (φ₁.and φ₂).nodeSize := by
  have := wrapLit_bounds isLeft i neg ψ
  have := φ₁.one_le_nodeSize
  have := φ₂.one_le_nodeSize
  cases isLeft <;>
    simp only [↓reduceIte, Bool.false_eq_true, DMFormula.leafSize_and,
      DMFormula.nodeSize_and] at h1 hl hn ⊢ <;> omega

private theorem rank_lt_and {ψ φ₁ φ₂ : DMFormula n}
    (h : (ψ.leafSize ≤ φ₁.leafSize ∧ ψ.nodeSize ≤ φ₁.nodeSize) ∨
      (ψ.leafSize ≤ φ₂.leafSize ∧ ψ.nodeSize ≤ φ₂.nodeSize)) :
    ψ.rank < (DMFormula.and φ₁ φ₂).rank := by
  have := φ₁.one_le_nodeSize
  have := φ₂.one_le_nodeSize
  refine DMFormula.rank_lt_of_size_lt ?_
  simp only [DMFormula.leafSize_and, DMFormula.nodeSize_and]; omega

/-- Håstad's restriction-simplification returning the simplified formula bundled with its size
bounds so well-founded recursion on `DMFormula.rank` is unconditional. Disjunction reduces to
conjunction by syntactic De Morgan duality. -/
private def simplifyRestrictAux (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    { ψ : DMFormula n // ψ.leafSize ≤ φ.leafSize ∧ ψ.nodeSize ≤ φ.nodeSize } :=
  match φ with
  | .const b => ⟨.const b, by simp⟩
  | .lit i neg =>
    match ρ i with
    | none => ⟨.lit i neg, by simp⟩
    | some b => ⟨.const (b != neg), by simp⟩
  | .or φ₁ φ₂ =>
    let r := simplifyRestrictAux ρ (.and φ₁.dual φ₂.dual)
    ⟨r.val.dual, by simpa using r.property.1, by simpa using r.property.2⟩
  | .and φ₁ φ₂ =>
    let r₁ := simplifyRestrictAux ρ φ₁
    let r₂ := simplifyRestrictAux ρ φ₂
    match hr₁ : r₁.val with
    | .const false =>
      ⟨.const false, by simp,
        by have := φ₁.one_le_nodeSize; have := φ₂.one_le_nodeSize; simp; omega⟩
    | .const true =>
      ⟨r₂.val, by have := r₂.property.1; simp; omega,
        by have := r₂.property.2; have := φ₁.one_le_nodeSize; simp; omega⟩
    | .lit i neg =>
      let r₂' := simplifyRestrictAux (single i (!neg)) r₂.val
      ⟨wrapLit true i neg r₂'.val,
        wrapLit_and_bounds true i neg (by simpa [hr₁] using r₁.property.1)
          (r₂'.property.1.trans r₂.property.1) (r₂'.property.2.trans r₂.property.2)⟩
    | _ =>
      match hr₂ : r₂.val with
      | .const false =>
        ⟨.const false, by simp,
          by have := φ₁.one_le_nodeSize; have := φ₂.one_le_nodeSize; simp; omega⟩
      | .const true =>
        ⟨r₁.val, by have := r₁.property.1; simp; omega,
          by have := r₁.property.2; have := φ₂.one_le_nodeSize; simp; omega⟩
      | .lit j neg =>
        let r₁' := simplifyRestrictAux (single j (!neg)) r₁.val
        ⟨wrapLit false j neg r₁'.val,
          wrapLit_and_bounds false j neg (by simpa [hr₂] using r₂.property.1)
            (r₁'.property.1.trans r₁.property.1) (r₁'.property.2.trans r₁.property.2)⟩
      | _ =>
        ⟨.and r₁.val r₂.val,
          by have := r₁.property.1; have := r₂.property.1; simp; omega,
          by have := r₁.property.2; have := r₂.property.2; simp; omega⟩
termination_by φ.rank
decreasing_by
  · exact DMFormula.rank_and_dual_lt_or φ₁ φ₂
  · exact rank_lt_and (Or.inl ⟨le_rfl, le_rfl⟩)
  · exact rank_lt_and (Or.inr ⟨le_rfl, le_rfl⟩)
  · exact rank_lt_and (Or.inr r₂.property)
  · exact rank_lt_and (Or.inl r₁.property)

/-- Håstad's restriction and bottom-up simplification with one-variable rules (`φ ⌈ ρ`). -/
def simplifyRestrict (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) : DMFormula n :=
  (simplifyRestrictAux ρ φ).val

theorem leafSize_simplifyRestrict_le (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    (simplifyRestrict ρ φ).leafSize ≤ φ.leafSize :=
  (simplifyRestrictAux ρ φ).property.1

@[simp] theorem simplifyRestrict_const (ρ : PartialAssignment (Fin n)) (b : Bool) :
    simplifyRestrict ρ (.const b) = .const b := by
  simp [simplifyRestrict, simplifyRestrictAux]

@[simp] theorem simplifyRestrict_lit (ρ : PartialAssignment (Fin n)) (i : Fin n) (neg : Bool) :
    simplifyRestrict ρ (.lit i neg) =
      match ρ i with
      | none => .lit i neg
      | some b => .const (b != neg) := by
  rw [simplifyRestrict, simplifyRestrictAux]
  cases ρ i <;> rfl

private theorem simplifyRestrict_or_eq_dual (ρ : PartialAssignment (Fin n)) (φ₁ φ₂ : DMFormula n) :
    simplifyRestrict ρ (.or φ₁ φ₂) = (simplifyRestrict ρ (.and φ₁.dual φ₂.dual)).dual := by
  unfold simplifyRestrict
  rw [simplifyRestrictAux]

@[simp] theorem simplifyRestrict_dual (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    simplifyRestrict ρ φ.dual = (simplifyRestrict ρ φ).dual := by
  cases φ with
  | const _ => simp
  | lit i neg =>
    cases hρ : ρ i with
    | none => simp [hρ]
    | some b => cases b <;> cases neg <;> simp [hρ]
  | and _ _ | or _ _ => simp [simplifyRestrict_or_eq_dual]

private theorem simplifyRestrict_and_wrapLit (ρ : PartialAssignment (Fin n)) (φ₁ φ₂ : DMFormula n) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      match simplifyRestrict ρ φ₁ with
      | .const false => .const false
      | .const true => simplifyRestrict ρ φ₂
      | .lit i neg =>
        wrapLit true i neg (simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂))
      | ψ₁ =>
        match simplifyRestrict ρ φ₂ with
        | .const false => .const false
        | .const true => ψ₁
        | .lit j neg => wrapLit false j neg (simplifyRestrict (single j (!neg)) ψ₁)
        | ψ₂ => .and ψ₁ ψ₂ := by
  unfold simplifyRestrict
  rw [simplifyRestrictAux]
  dsimp only
  split
  · next h₁ => rw [h₁]
  · next h₁ => rw [h₁]
  · next i neg h₁ => conv_rhs => rw [h₁]
  · split <;> next h₂ => simp only [h₂]

theorem simplifyRestrict_and (ρ : PartialAssignment (Fin n)) (φ₁ φ₂ : DMFormula n) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      match simplifyRestrict ρ φ₁ with
      | .const false => .const false
      | .const true => simplifyRestrict ρ φ₂
      | .lit i neg =>
        match simplifyRestrict ρ φ₂ with
        | .const false => .const false
        | .const true => .lit i neg
        | ψ₂ =>
          match simplifyRestrict (single i (!neg)) ψ₂ with
          | .const false => .const false
          | .const true => .lit i neg
          | ψ₂' => .and (.lit i neg) ψ₂'
      | ψ₁ =>
        match simplifyRestrict ρ φ₂ with
        | .const false => .const false
        | .const true => ψ₁
        | .lit j neg =>
          match simplifyRestrict (single j (!neg)) ψ₁ with
          | .const false => .const false
          | .const true => .lit j neg
          | ψ₁' => .and ψ₁' (.lit j neg)
        | ψ₂ => .and ψ₁ ψ₂ := by
  rw [simplifyRestrict_and_wrapLit]
  cases simplifyRestrict ρ φ₁ with
  | const b => cases b <;> rfl
  | lit i neg =>
    cases simplifyRestrict ρ φ₂ with
    | const b => cases b <;> simp [wrapLit]
    | _ =>
      dsimp only
      cases simplifyRestrict (single i (!neg)) _ with
      | const c => cases c <;> rfl
      | _ => rfl
  | and _ _ | or _ _ =>
    cases simplifyRestrict ρ φ₂ with
    | const b => cases b <;> rfl
    | lit j neg =>
      dsimp only
      cases simplifyRestrict (single j (!neg)) _ with
      | const c => cases c <;> rfl
      | _ => rfl
    | _ => rfl

theorem simplifyRestrict_and_of_right_eq_false {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} (h2 : simplifyRestrict ρ φ₂ = .const false) :
    simplifyRestrict ρ (.and φ₁ φ₂) = .const false := by
  rw [simplifyRestrict_and_wrapLit, h2]
  split <;> simp [wrapLit]

theorem simplifyRestrict_and_of_right_eq_true {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} (h2 : simplifyRestrict ρ φ₂ = .const true) :
    simplifyRestrict ρ (.and φ₁ φ₂) = simplifyRestrict ρ φ₁ := by
  rw [simplifyRestrict_and_wrapLit, h2]
  split <;> simp [wrapLit, *]

theorem simplifyRestrict_and_lit_nonconst {ρ : PartialAssignment (Fin n)} {φ₁ φ₂ : DMFormula n}
    {i : Fin n} {neg : Bool} (h1 : simplifyRestrict ρ φ₁ = .lit i neg)
    (hne : ∀ b, simplifyRestrict ρ φ₂ ≠ .const b) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      match simplifyRestrict (single i (!neg)) (simplifyRestrict ρ φ₂) with
      | .const false => .const false
      | .const true => .lit i neg
      | ψ₂' => .and (.lit i neg) ψ₂' := by
  rw [simplifyRestrict_and, h1]
  cases h2 : simplifyRestrict ρ φ₂ with
  | const b => exact absurd h2 (hne b)
  | lit _ _ | and _ _ | or _ _ => rfl

theorem simplifyRestrict_and_nonconst_lit {ρ : PartialAssignment (Fin n)} {φ₁ φ₂ : DMFormula n}
    {j : Fin n} {neg : Bool} (hne : ∀ b, simplifyRestrict ρ φ₁ ≠ .const b)
    (hnl : ∀ i neg₁, simplifyRestrict ρ φ₁ ≠ .lit i neg₁)
    (h2 : simplifyRestrict ρ φ₂ = .lit j neg) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      match simplifyRestrict (single j (!neg)) (simplifyRestrict ρ φ₁) with
      | .const false => .const false
      | .const true => .lit j neg
      | ψ₁' => .and ψ₁' (.lit j neg) := by
  rw [simplifyRestrict_and, h2]
  cases h1 : simplifyRestrict ρ φ₁ with
  | const b => exact absurd h1 (hne b)
  | lit i neg₁ => exact absurd h1 (hnl i neg₁)
  | and _ _ | or _ _ => rfl

private theorem simplifyRestrict_and_of_const (isLeft : Bool) {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} {b : Bool}
    (hc : simplifyRestrict ρ (if isLeft then φ₁ else φ₂) = .const b) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      if b then simplifyRestrict ρ (if isLeft then φ₂ else φ₁) else .const false := by
  cases isLeft <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢
  · exact simplifyRestrict_and_of_right_eq_false hc
  · exact simplifyRestrict_and_of_right_eq_true hc
  · rw [simplifyRestrict_and_wrapLit, hc]
  · rw [simplifyRestrict_and_wrapLit, hc]

private theorem simplifyRestrict_and_of_lit (isLeft : Bool) {ρ : PartialAssignment (Fin n)}
    {φ₁ φ₂ : DMFormula n} {i : Fin n} {neg : Bool}
    (hlit : simplifyRestrict ρ (if isLeft then φ₁ else φ₂) = .lit i neg) :
    simplifyRestrict ρ (.and φ₁ φ₂) =
      wrapLit isLeft i neg (simplifyRestrict (single i (!neg))
        (simplifyRestrict ρ (if isLeft then φ₂ else φ₁))) := by
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at hlit ⊢
    rw [simplifyRestrict_and_wrapLit, hlit]
    cases simplifyRestrict ρ φ₁ with
    | const b => cases b <;> simp [wrapLit]
    | lit k neg₁ =>
      by_cases hki : k = i
      · subst hki; cases neg₁ <;> cases neg <;> simp [wrapLit]
      · simp [wrapLit, single_of_ne hki, single_of_ne (Ne.symm hki)]
    | and _ _ | or _ _ => rfl
  · simp only [↓reduceIte] at hlit ⊢
    rw [simplifyRestrict_and_wrapLit, hlit]

private theorem isConstOrNoConst_wrapLit (isLeft : Bool) (i : Fin n) (neg : Bool)
    {ψ : DMFormula n} (hψ : ψ.IsConstOrNoConst) :
    (wrapLit isLeft i neg ψ).IsConstOrNoConst := by
  fun_cases wrapLit isLeft i neg ψ
  · exact Or.inl ⟨false, rfl⟩
  · exact Or.inr trivial
  · exact Or.inr ⟨trivial, hψ.noConst_of_ne_const fun b => by cases b <;> assumption⟩
  · exact Or.inr ⟨hψ.noConst_of_ne_const fun b => by cases b <;> assumption, trivial⟩

theorem isConstOrNoConst_simplifyRestrict (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    (simplifyRestrict ρ φ).IsConstOrNoConst := by
  unfold simplifyRestrict
  fun_induction simplifyRestrictAux ρ φ with
  | case1 | case3 | case5 | case8 => exact Or.inl ⟨_, rfl⟩
  | case2 => exact Or.inr trivial
  | case4 _ _ _ _ ih => exact ih.dual
  | case6 _ _ _ _ _ _ _ ih₂ | case9 _ _ _ _ _ _ _ _ _ ih₂ _ => exact ih₂
  | case7 _ _ _ _ _ i neg _ _ _ _ ih₂' => exact isConstOrNoConst_wrapLit true i neg ih₂'
  | case10 _ _ _ _ _ j neg _ _ _ _ _ _ _ ih₁' => exact isConstOrNoConst_wrapLit false j neg ih₁'
  | case11 _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    exact Or.inr ⟨ih₁.noConst_of_ne_const fun b => by cases b <;> assumption,
      ih₂.noConst_of_ne_const fun b => by cases b <;> assumption⟩

private theorem eval_wrapLit (isLeft : Bool) (i : Fin n) (neg : Bool) (ψ ψ' : DMFormula n)
    (x : BitString n) (hupd : ψ'.eval x = ψ.eval (update x i (!neg))) :
    (wrapLit isLeft i neg ψ').eval x =
      if isLeft then (x i != neg) && ψ.eval x else ψ.eval x && (x i != neg) := by
  have hw : (wrapLit isLeft i neg ψ').eval x = ((x i != neg) && ψ'.eval x) := by
    fun_cases wrapLit isLeft i neg ψ' <;> simp [Bool.and_comm]
  by_cases hxi : x i = !neg
  · rw [Function.update_eq_self_iff.mpr hxi.symm] at hupd
    cases isLeft <;> simp [hw, hupd, Bool.and_comm]
  · cases neg <;> cases hx : x i <;> cases isLeft <;> simp_all

/-- Semantically, `simplifyRestrict ρ φ` evaluates to `φ.eval (ρ.fill x)`. -/
theorem eval_simplifyRestrict (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) (x : BitString n) :
    (simplifyRestrict ρ φ).eval x = φ.eval (ρ.fill x) := by
  unfold simplifyRestrict
  fun_induction simplifyRestrictAux ρ φ with
  | case1 => rfl
  | case2 ρ i neg hρ => simp [PartialAssignment.fill_of_eq_none hρ]
  | case3 ρ i neg b hρ => simp [PartialAssignment.fill_of_eq_some hρ]
  | case4 ρ φ₁ φ₂ r ih => simp [r, ih, Bool.not_and]
  | case5 _ _ _ r₁ h₁ ih₁ _ => simp [← ih₁, r₁, h₁]
  | case6 _ _ _ r₁ r₂ h₁ ih₁ ih₂ => simp [← ih₁, ← ih₂, r₁, r₂, h₁]
  | case7 _ _ _ r₁ r₂ i neg h₁ r₂' ih₁ ih₂ ih₂' =>
    rw [single, PartialAssignment.fill_update_empty] at ih₂'
    simpa [← ih₁, ← ih₂, r₁, r₂, r₂', h₁] using eval_wrapLit true i neg r₂.val r₂'.val x ih₂'
  | case8 _ _ _ _ r₂ h₂ _ _ _ _ ih₂ => simp [← ih₂, r₂, h₂]
  | case9 _ _ _ r₁ r₂ h₂ _ _ _ ih₁ ih₂ => simp [← ih₁, ← ih₂, r₁, r₂, h₂]
  | case10 _ _ _ r₁ r₂ j neg h₂ r₁' _ _ _ ih₁ ih₂ ih₁' =>
    rw [single, PartialAssignment.fill_update_empty] at ih₁'
    simpa [← ih₁, ← ih₂, r₁, r₂, r₁', h₂] using eval_wrapLit false j neg r₁.val r₁'.val x ih₁'
  | case11 _ _ _ r₁ r₂ _ _ _ _ _ _ ih₁ ih₂ => simp [← ih₁, ← ih₂, r₁, r₂]

private theorem vars_wrapLit_subset (isLeft : Bool) (i : Fin n) (neg : Bool)
    {ψ' : DMFormula n} {V : Finset (Fin n)} (hsub : ψ'.vars ⊆ V) (hi : i ∈ V) :
    (wrapLit isLeft i neg ψ').vars ⊆ V := by
  fun_cases wrapLit isLeft i neg ψ' <;> simp [Finset.insert_subset_iff, hi, hsub]

/-- Simplification keeps only original variables that are free under the restriction. -/
theorem vars_simplifyRestrict_subset_free (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    (simplifyRestrict ρ φ).vars ⊆ φ.vars ∩ ρ.free := by
  unfold simplifyRestrict
  fun_induction simplifyRestrictAux ρ φ with
  | case1 | case3 | case5 | case8 => simp
  | case2 ρ i neg hρ => simp [hρ]
  | case4 _ _ _ r ih => simpa [r] using ih
  | case6 _ _ _ _ _ _ _ ih₂ =>
    exact ih₂.trans (Finset.inter_subset_inter Finset.subset_union_right le_rfl)
  | case7 _ _ _ r₁ _ i neg h₁ _ ih₁ ih₂ ih₂' =>
    simp only [DMFormula.vars_and, Finset.union_inter_distrib_right]
    exact vars_wrapLit_subset true i neg
      ((ih₂'.trans Finset.inter_subset_left).trans (ih₂.trans Finset.subset_union_right))
      (Finset.subset_union_left (ih₁ (by simp [r₁, h₁])))
  | case9 _ _ _ _ _ _ _ _ _ ih₁ _ =>
    exact ih₁.trans (Finset.inter_subset_inter Finset.subset_union_left le_rfl)
  | case10 _ _ _ _ r₂ j neg h₂ _ _ _ _ ih₁ ih₂ ih₁' =>
    simp only [DMFormula.vars_and, Finset.union_inter_distrib_right]
    exact vars_wrapLit_subset false j neg
      ((ih₁'.trans Finset.inter_subset_left).trans (ih₁.trans Finset.subset_union_left))
      (Finset.subset_union_right (ih₂ (by simp [r₂, h₂])))
  | case11 _ _ _ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    simp only [DMFormula.vars_and, Finset.union_inter_distrib_right]
    exact union_subset (ih₁.trans Finset.subset_union_left) (ih₂.trans Finset.subset_union_right)

theorem vars_simplifyRestrict_subset (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    (simplifyRestrict ρ φ).vars ⊆ φ.vars :=
  (vars_simplifyRestrict_subset_free ρ φ).trans Finset.inter_subset_left

theorem not_mem_vars_simplifyRestrict_of_eq_some
    {ρ : PartialAssignment (Fin n)} {i : Fin n} {b : Bool} (hρ : ρ i = some b)
    (φ : DMFormula n) : i ∉ (simplifyRestrict ρ φ).vars := fun hi => by
  have := (Finset.mem_inter.mp (vars_simplifyRestrict_subset_free ρ φ hi)).2
  simp [hρ] at this

private theorem isReduced_wrapLit (isLeft : Bool) {i : Fin n} (neg : Bool) {ψ' : DMFormula n}
    (hr' : ψ'.IsReduced) (hnc' : ψ'.IsConstOrNoConst) (hnotin : i ∉ ψ'.vars) :
    (wrapLit isLeft i neg ψ').IsReduced := by
  fun_cases wrapLit isLeft i neg ψ'
  · trivial
  · trivial
  · exact ⟨trivial, hnc'.noConst_of_ne_const fun b => by cases b <;> assumption, trivial, hr',
      fun _ _ h => by cases h; exact hnotin,
      fun j _ h hj => hnotin (by simp [h, show j = i by simpa using hj])⟩
  · exact ⟨hnc'.noConst_of_ne_const fun b => by cases b <;> assumption, trivial, hr', trivial,
      fun j _ h hj => hnotin (by simp [h, show j = i by simpa using hj]),
      fun _ _ h => by cases h; exact hnotin⟩

private theorem isReduced_simplifyRestrict (ρ : PartialAssignment (Fin n)) (φ : DMFormula n) :
    (simplifyRestrict ρ φ).IsReduced := by
  unfold simplifyRestrict
  fun_induction simplifyRestrictAux ρ φ with
  | case1 | case2 | case3 | case5 | case8 => trivial
  | case4 _ _ _ _ ih => exact ih.dual
  | case6 _ _ _ _ _ _ _ ih₂ | case9 _ _ _ _ _ _ _ _ _ ih₂ _ => exact ih₂
  | case7 _ _ _ _ r₂ i neg _ _ _ _ ih₂' =>
    exact isReduced_wrapLit true neg ih₂' (isConstOrNoConst_simplifyRestrict _ r₂.val)
      (not_mem_vars_simplifyRestrict_of_eq_some (single_self i (!neg)) r₂.val)
  | case10 _ _ _ r₁ _ j neg _ _ _ _ _ _ _ ih₁' =>
    exact isReduced_wrapLit false neg ih₁' (isConstOrNoConst_simplifyRestrict _ r₁.val)
      (not_mem_vars_simplifyRestrict_of_eq_some (single_self j (!neg)) r₁.val)
  | case11 ρ φ₁ φ₂ _ _ h₁ h₂ h₃ h₄ h₅ h₆ ih₁ ih₂ =>
    exact ⟨(isConstOrNoConst_simplifyRestrict ρ φ₁).noConst_of_ne_const
        (fun b => by cases b <;> assumption),
      (isConstOrNoConst_simplifyRestrict ρ φ₂).noConst_of_ne_const
        (fun b => by cases b <;> assumption),
      ih₁, ih₂, fun i neg h => (h₃ i neg h).elim, fun j neg h => (h₆ j neg h).elim⟩

private theorem DMFormula.IsReduced.simplifyRestrict_eq_self {φ : DMFormula n} (hφ : φ.IsReduced)
    {ρ : PartialAssignment (Fin n)} (hdisj : ∀ i ∈ φ.vars, ρ i = none) :
    simplifyRestrict ρ φ = φ := by
  induction hN : φ.rank using Nat.strong_induction_on generalizing ρ φ with
  | _ N ih =>
    subst hN
    cases φ with
    | const _ => simp
    | lit i neg => simp [hdisj i (by simp)]
    | or φ₁ φ₂ =>
      have hand := ih _ (DMFormula.rank_and_dual_lt_or φ₁ φ₂) (by simpa using hφ.dual)
        (by simpa using hdisj) rfl
      simp [simplifyRestrict_or_eq_dual, hand]
    | and φ₁ φ₂ =>
      rcases hφ with ⟨hc₁, hc₂, hr₁, hr₂, hl₁, hl₂⟩
      have ih₁ (σ : PartialAssignment (Fin n)) (hs : ∀ i ∈ φ₁.vars, σ i = none) :=
        ih _ (rank_lt_and (Or.inl ⟨le_rfl, le_rfl⟩)) hr₁ hs rfl
      have ih₂ (σ : PartialAssignment (Fin n)) (hs : ∀ i ∈ φ₂.vars, σ i = none) :=
        ih _ (rank_lt_and (Or.inr ⟨le_rfl, le_rfl⟩)) hr₂ hs rfl
      rw [simplifyRestrict_and_wrapLit, ih₁ ρ (fun i hi => hdisj i (by simp [hi])),
        ih₂ ρ (fun i hi => hdisj i (by simp [hi]))]
      cases φ₁ with
      | const _ => exact hc₁.elim
      | lit i neg =>
        dsimp only
        rw [ih₂ (single i (!neg)) fun k hk =>
          single_of_ne (fun (h : k = i) => hl₁ i neg rfl (h ▸ hk)) (!neg)]
        cases φ₂ <;> first | exact hc₂.elim | rfl
      | and _ _ | or _ _ => cases φ₂ with
        | const _ => exact hc₂.elim
        | lit j neg =>
          dsimp only
          rw [ih₁ (single j (!neg)) fun k hk =>
            single_of_ne (fun (h : k = j) => hl₂ j neg rfl (h ▸ hk)) (!neg)]
          rfl
        | and _ _ | or _ _ => rfl

theorem simplifyRestrict_single_of_not_mem_vars {ρ : PartialAssignment (Fin n)} {φ : DMFormula n}
    {i : Fin n} (b : Bool) (hnotin : i ∉ (simplifyRestrict ρ φ).vars) :
    simplifyRestrict (single i b) (simplifyRestrict ρ φ) = simplifyRestrict ρ φ :=
  (isReduced_simplifyRestrict ρ φ).simplifyRestrict_eq_self fun k hk =>
    single_of_ne (by rintro rfl; exact hnotin hk) b

private theorem leafSize_wrapLit_comm (i : Fin n) (neg : Bool) (ψ : DMFormula n) :
    (wrapLit true i neg ψ).leafSize = (wrapLit false i neg ψ).leafSize := by
  fun_cases wrapLit true i neg ψ <;> simp [wrapLit, Nat.add_comm]

/-- Swapping the two conjuncts preserves the leaf count after simplification. -/
theorem simplifyRestrict_and_comm_leafSize (ρ : PartialAssignment (Fin n)) (φ₁ φ₂ : DMFormula n) :
    (simplifyRestrict ρ (.and φ₁ φ₂)).leafSize = (simplifyRestrict ρ (.and φ₂ φ₁)).leafSize := by
  cases h1 : simplifyRestrict ρ φ₁ with
  | const _ => simp [simplifyRestrict_and_of_const true h1, simplifyRestrict_and_of_const false h1]
  | lit i neg₁ =>
    rw [simplifyRestrict_and_of_lit true h1, simplifyRestrict_and_of_lit false h1]
    exact leafSize_wrapLit_comm i neg₁ _
  | and _ _ | or _ _ =>
    cases h2 : simplifyRestrict ρ φ₂ with
    | const _ =>
      simp [simplifyRestrict_and_of_const false h2, simplifyRestrict_and_of_const true h2]
    | lit j neg₂ =>
      rw [simplifyRestrict_and_of_lit false h2, simplifyRestrict_and_of_lit true h2]
      exact (leafSize_wrapLit_comm j neg₂ _).symm
    | and _ _ | or _ _ =>
      rw [simplifyRestrict_and_wrapLit, simplifyRestrict_and_wrapLit, h1, h2]
      simp [Nat.add_comm]

private theorem simplifyRestrict_wrapLit_some (isLeft : Bool)
    {ρ₂ : PartialAssignment (Fin n)} (X : DMFormula n) {i : Fin n} {neg b₂ : Bool}
    (hρ₂ : ρ₂ i = some b₂) :
    simplifyRestrict ρ₂ (wrapLit isLeft i neg X) =
      if b₂ == neg then .const false else simplifyRestrict ρ₂ X := by
  fun_cases wrapLit isLeft i neg X
  · split_ifs <;> simp
  · cases b₂ <;> cases neg <;> simp [hρ₂]
  · simpa [bne] using simplifyRestrict_and_of_const true (ρ := ρ₂) (φ₁ := .lit i neg) (φ₂ := X)
      (b := b₂ != neg) (by simp [hρ₂])
  · simpa [bne] using simplifyRestrict_and_of_const false (ρ := ρ₂) (φ₁ := X) (φ₂ := .lit i neg)
      (b := b₂ != neg) (by simp [hρ₂])

private theorem simplifyRestrict_wrapLit_free (isLeft : Bool) {ρ : PartialAssignment (Fin n)}
    (X : DMFormula n) {i : Fin n} {neg : Bool} (hρ : ρ i = none)
    (hnot : i ∉ (simplifyRestrict ρ X).vars) :
    simplifyRestrict ρ (wrapLit isLeft i neg X) = wrapLit isLeft i neg (simplifyRestrict ρ X) := by
  fun_cases wrapLit isLeft i neg X
  · simp [wrapLit]
  · simp [hρ, wrapLit]
  · simpa [simplifyRestrict_single_of_not_mem_vars (!neg) hnot, *] using
      simplifyRestrict_and_of_lit true (ρ := ρ) (φ₁ := .lit i neg) (φ₂ := X)
        (i := i) (neg := neg) (by simp [hρ])
  · next h _ _ =>
    simpa [Bool.eq_false_iff.mpr h, simplifyRestrict_single_of_not_mem_vars (!neg) hnot] using
      simplifyRestrict_and_of_lit false (ρ := ρ) (φ₁ := X) (φ₂ := .lit i neg)
        (i := i) (neg := neg) (by simp [hρ])

private theorem simplifyRestrict_simplifyRestrict_lit_branch (isLeft : Bool)
    {ρ₁ ρ₂ : PartialAssignment (Fin n)} {φ₁ φ₂ ψ : DMFormula n} {i : Fin n} {neg : Bool}
    (hlit₁ : simplifyRestrict ρ₁ (if isLeft then φ₁ else φ₂) = .lit i neg)
    (hψ : ψ = simplifyRestrict ρ₁ (if isLeft then φ₂ else φ₁))
    (ihs : simplifyRestrict ρ₂ (simplifyRestrict ρ₁ (if isLeft then φ₂ else φ₁)) =
      simplifyRestrict (union ρ₁ ρ₂) (if isLeft then φ₂ else φ₁))
    (ihother : simplifyRestrict ρ₂ (simplifyRestrict ρ₁ (if isLeft then φ₁ else φ₂)) =
      simplifyRestrict (union ρ₁ ρ₂) (if isLeft then φ₁ else φ₂))
    (ihrec : ∀ σ, simplifyRestrict ρ₂ (simplifyRestrict σ ψ) =
      simplifyRestrict (union σ ρ₂) ψ)
    (ihrec' : ∀ σ, simplifyRestrict σ (simplifyRestrict ρ₂ ψ) =
      simplifyRestrict (union ρ₂ σ) ψ) :
    simplifyRestrict ρ₂ (simplifyRestrict ρ₁ (.and φ₁ φ₂)) =
      simplifyRestrict (union ρ₁ ρ₂) (.and φ₁ φ₂) := by
  rw [simplifyRestrict_and_of_lit isLeft hlit₁, ← hψ]
  cases hρ₂i : ρ₂ i with
  | some b₂ =>
    have hc : simplifyRestrict (union ρ₁ ρ₂) (if isLeft then φ₁ else φ₂) = .const (b₂ != neg) := by
      rw [← ihother, hlit₁, simplifyRestrict_lit, hρ₂i]
    rw [simplifyRestrict_wrapLit_some isLeft _ hρ₂i, simplifyRestrict_and_of_const isLeft hc]
    cases hb : b₂ == neg
    · have hne : b₂ = !neg := by cases b₂ <;> cases neg <;> simp_all
      subst hne
      simp only [hb, Bool.false_eq_true, ↓reduceIte, bne, Bool.not_false]
      rw [ihrec (single i (!neg)), union_single_of_eq_some hρ₂i, hψ, ihs]
    · simp [bne, hb]
  | none =>
    have heq := ihrec (single i (!neg))
    have hnotin : i ∉ (simplifyRestrict ρ₂ (simplifyRestrict (single i (!neg)) ψ)).vars :=
      heq.symm ▸ not_mem_vars_simplifyRestrict_of_eq_some (b := !neg) (by simp) _
    rw [simplifyRestrict_wrapLit_free isLeft _ hρ₂i hnotin,
      simplifyRestrict_and_of_lit isLeft (by rw [← ihother, hlit₁, simplifyRestrict_lit, hρ₂i]),
      heq, (compatible_single_of_eq_none hρ₂i).union_comm, ← ihrec' (single i (!neg)), hψ, ihs]

/-- Sequential simplification composes using the left-biased union of the restrictions. -/
theorem simplifyRestrict_simplifyRestrict {ρ₁ ρ₂ : PartialAssignment (Fin n)}
    (φ : DMFormula n) :
    simplifyRestrict ρ₂ (simplifyRestrict ρ₁ φ) = simplifyRestrict (union ρ₁ ρ₂) φ := by
  induction hN : φ.rank using Nat.strong_induction_on generalizing ρ₁ ρ₂ φ with
  | _ N ih =>
    subst hN
    cases φ with
    | const _ => simp
    | lit i neg =>
      cases h1 : ρ₁ i with
      | none => cases h2 : ρ₂ i <;> simp [h1, h2]
      | some _ => simp [h1]
    | or φ₁ φ₂ =>
      have hand := ih _ (DMFormula.rank_and_dual_lt_or φ₁ φ₂)
        (ρ₁ := ρ₁) (ρ₂ := ρ₂) (.and φ₁.dual φ₂.dual) rfl
      rw [simplifyRestrict_or_eq_dual, simplifyRestrict_dual, hand, simplifyRestrict_or_eq_dual]
    | and φ₁ φ₂ =>
      have ih₁ := ih _ (rank_lt_and (Or.inl ⟨le_rfl, le_rfl⟩)) (ρ₁ := ρ₁) (ρ₂ := ρ₂) φ₁ rfl
      have ih₂ := ih _ (rank_lt_and (Or.inr ⟨le_rfl, le_rfl⟩)) (ρ₁ := ρ₁) (ρ₂ := ρ₂) φ₂ rfl
      have hih_pair (ψ : DMFormula n) (hlt : ψ.rank < (DMFormula.and φ₁ φ₂).rank) :
          (∀ σ, simplifyRestrict ρ₂ (simplifyRestrict σ ψ) = simplifyRestrict (union σ ρ₂) ψ) ∧
          (∀ σ, simplifyRestrict σ (simplifyRestrict ρ₂ ψ) = simplifyRestrict (union ρ₂ σ) ψ) :=
        ⟨fun σ => ih _ hlt (ρ₁ := σ) (ρ₂ := ρ₂) _ rfl,
         fun σ => ih _ hlt (ρ₁ := ρ₂) (ρ₂ := σ) _ rfl⟩
      cases hψ₁ : simplifyRestrict ρ₁ φ₁ with
      | const b₁ =>
        rw [simplifyRestrict_and_of_const true hψ₁,
          simplifyRestrict_and_of_const true (ih₁.symm.trans (by rw [hψ₁, simplifyRestrict_const]))]
        cases b₁ <;> simp [ih₂]
      | lit i neg₁ =>
        have ⟨hL, hR⟩ := hih_pair _ (rank_lt_and (Or.inr (simplifyRestrictAux ρ₁ φ₂).property))
        exact simplifyRestrict_simplifyRestrict_lit_branch true hψ₁ rfl ih₂ ih₁ hL hR
      | and _ _ | or _ _ => cases hψ₂ : simplifyRestrict ρ₁ φ₂ with
        | const b₂ =>
          rw [simplifyRestrict_and_of_const false hψ₂,
            simplifyRestrict_and_of_const false
              (ih₂.symm.trans (by rw [hψ₂, simplifyRestrict_const]))]
          cases b₂ <;> simp [ih₁]
        | lit j neg₂ =>
          have ⟨hL, hR⟩ := hih_pair _ (rank_lt_and (Or.inl (simplifyRestrictAux ρ₁ φ₁).property))
          exact simplifyRestrict_simplifyRestrict_lit_branch false hψ₂ rfl ih₁ ih₂ hL hR
        | and _ _ | or _ _ =>
          rw [simplifyRestrict_and_wrapLit, hψ₁, hψ₂, simplifyRestrict_and_wrapLit]
          conv_rhs => rw [simplifyRestrict_and_wrapLit, ← ih₁, ← ih₂, hψ₁, hψ₂]

/-- Leaf-size subadditivity for conjunction under `simplifyRestrict`. -/
theorem leafSize_simplifyRestrict_and_le (ρ : PartialAssignment (Fin n)) (φ₁ φ₂ : DMFormula n) :
    (simplifyRestrict ρ (.and φ₁ φ₂)).leafSize ≤
      (simplifyRestrict ρ φ₁).leafSize + (simplifyRestrict ρ φ₂).leafSize := by
  have hlit (isLeft : Bool) i neg (ψ : DMFormula n) :
      (wrapLit isLeft i neg (simplifyRestrict (single i (!neg)) ψ)).leafSize ≤ 1 + ψ.leafSize :=
    (wrapLit_bounds isLeft i neg _).1.trans
      (Nat.add_le_add_left (leafSize_simplifyRestrict_le _ _) 1)
  rw [simplifyRestrict_and_wrapLit]
  split
  · simp
  · simp
  · next h1 => simpa [h1] using hlit true _ _ (simplifyRestrict ρ φ₂)
  · split
    · simp
    · simp
    · next h2 => simpa [h2, Nat.add_comm] using hlit false _ _ (simplifyRestrict ρ φ₁)
    · simp

/-- Bridge from `simplifyRestrict` back to native `Boolean.formulaSize`. -/
theorem formulaSize_comp_fill_le_simplifyRestrict {f : BooleanFunction n} {φ : DMFormula n}
    (hφ : ∀ x, φ.eval x = f x) (ρ : PartialAssignment (Fin n)) :
    formulaSize (f ∘ ρ.fill) ≤ (simplifyRestrict ρ φ).leafSize := by
  have hcomp : (simplifyRestrict ρ φ).toFormula.Computes interpretation (f ∘ ρ.fill) := fun x => by
    simp [DMFormula.eval_toFormula, eval_simplifyRestrict, hφ]
  simpa [DMFormula.leafSize_toFormula] using formulaSize_le hcomp

/-- Restricting a formula on one of its occurring variables strictly decreases its
leaf size. -/
theorem leafSize_simplifyRestrict_single_lt_of_mem_vars {φ : DMFormula n}
    {i : Fin n} (hi : i ∈ φ.vars) (b : Bool) :
    (simplifyRestrict (single i b) φ).leafSize < φ.leafSize := by
  induction φ with
  | const _ => simp at hi
  | lit k neg => simp [show k = i by simpa [eq_comm] using hi]
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    have := leafSize_simplifyRestrict_le (single i b) φ₁
    have := leafSize_simplifyRestrict_le (single i b) φ₂
    refine lt_of_le_of_lt ?_ (show (simplifyRestrict (single i b) φ₁).leafSize +
        (simplifyRestrict (single i b) φ₂).leafSize < _ by
      rcases Finset.mem_union.mp hi with hi₁ | hi₂ <;> [have := ih₁ hi₁; have := ih₂ hi₂]
      all_goals simp only [DMFormula.leafSize]; omega)
    first
    | exact leafSize_simplifyRestrict_and_le _ _ _
    | simpa [simplifyRestrict_or_eq_dual, simplifyRestrict_dual] using
        leafSize_simplifyRestrict_and_le (single i b) φ₁.dual φ₂.dual

private theorem simplifyRestrict_eq_of_vars_eq {ρ₁ ρ₂ : PartialAssignment (Fin n)} {φ : DMFormula n}
    (h : ∀ i ∈ φ.vars, ρ₁ i = ρ₂ i) :
    simplifyRestrict ρ₁ φ = simplifyRestrict ρ₂ φ := by
  induction φ with
  | const _ => simp
  | lit i neg => simp [h i (by simp)]
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    have e₁ := ih₁ fun i hi => h i (by simp [hi])
    have e₂ := ih₂ fun i hi => h i (by simp [hi])
    simp [simplifyRestrict_or_eq_dual, simplifyRestrict_and_wrapLit, e₁, e₂]

/-- Updating a coordinate outside `φ.vars` does not change `simplifyRestrict ρ φ`. -/
theorem simplifyRestrict_update_of_not_mem_vars (ρ : PartialAssignment (Fin n))
    {φ : DMFormula n} {i : Fin n} (hi : i ∉ φ.vars) (x : Option Bool) :
    simplifyRestrict (update ρ i x) φ = simplifyRestrict ρ φ :=
  simplifyRestrict_eq_of_vars_eq fun k hk => by
    simp [Function.update, show k ≠ i from fun hki => hi (hki ▸ hk)]

/-! ### One-hole `DMFormula` contexts -/

/-- A one-hole context over `DMFormula n`. Since every internal gate of `DMFormula` is monotone
(`and` or `or`), every context is monotone in its hole. -/
inductive DMContext (n : ℕ) : Type where
  | hole : DMContext n
  | andLeft (C : DMContext n) (G : DMFormula n) : DMContext n
  | andRight (F : DMFormula n) (C : DMContext n) : DMContext n
  | orLeft (C : DMContext n) (G : DMFormula n) : DMContext n
  | orRight (F : DMFormula n) (C : DMContext n) : DMContext n

namespace DMContext

open scoped DMFormula

/-- Fill the hole of a `DMContext` with a `DMFormula`. -/
@[expose] def plug : DMContext n → DMFormula n → DMFormula n
  | .hole, H => H
  | .andLeft C G, H => .and (C.plug H) G
  | .andRight F C, H => .and F (C.plug H)
  | .orLeft C G, H => .or (C.plug H) G
  | .orRight F C, H => .or F (C.plug H)

/-- Compose two one-hole contexts so `(C₁.comp C₂).plug H = C₁.plug (C₂.plug H)`. -/
@[expose] def comp : DMContext n → DMContext n → DMContext n
  | .hole, C₂ => C₂
  | .andLeft C₁ G, C₂ => .andLeft (C₁.comp C₂) G
  | .andRight F C₁, C₂ => .andRight F (C₁.comp C₂)
  | .orLeft C₁ G, C₂ => .orLeft (C₁.comp C₂) G
  | .orRight F C₁, C₂ => .orRight F (C₁.comp C₂)

/-- Number of literal leaves in a one-hole context outside its hole. -/
@[expose] def leafSize : DMContext n → ℕ
  | .hole => 0
  | .andLeft C G => C.leafSize + G.leafSize
  | .andRight F C => F.leafSize + C.leafSize
  | .orLeft C G => C.leafSize + G.leafSize
  | .orRight F C => F.leafSize + C.leafSize

@[simp] theorem plug_hole (H : DMFormula n) : (hole : DMContext n).plug H = H := rfl

@[simp] theorem leafSize_hole : (hole : DMContext n).leafSize = 0 := rfl

@[simp] theorem plug_comp (C₁ C₂ : DMContext n) (H : DMFormula n) :
    (C₁.comp C₂).plug H = C₁.plug (C₂.plug H) := by
  induction C₁ <;> simp [comp, plug, *]

@[simp] theorem leafSize_comp (C₁ C₂ : DMContext n) :
    (C₁.comp C₂).leafSize = C₁.leafSize + C₂.leafSize := by
  induction C₁ <;> simp [comp, leafSize, *] <;> omega

@[simp] theorem leafSize_plug (C : DMContext n) (H : DMFormula n) :
    (C.plug H).leafSize = C.leafSize + H.leafSize := by
  induction C <;> simp [plug, leafSize, *] <;> omega

theorem eval_plug_congr (C : DMContext n) {H₁ H₂ : DMFormula n}
    {x : BitString n} (h : H₁.eval x = H₂.eval x) :
    (C.plug H₁).eval x = (C.plug H₂).eval x := by
  induction C <;> simp [plug, *]

theorem eval_plug_mono (C : DMContext n) (x : BitString n) :
    (C.plug (.const false)).eval x = true → (C.plug (.const true)).eval x = true := by
  induction C <;> simp only [plug] <;> grind

theorem eval_plug_eq_or_and (C : DMContext n) (H : DMFormula n) (x : BitString n) :
    (C.plug H).eval x =
      ((H.eval x && (C.plug (.const true)).eval x) || (C.plug (.const false)).eval x) := by
  cases hH : H.eval x
  · rw [C.eval_plug_congr (H₂ := .const false) hH]; simp
  · rw [C.eval_plug_congr (H₂ := .const true) hH]
    cases h0 : (C.plug (.const false)).eval x <;> [simp; simp [C.eval_plug_mono x h0]]

end DMContext

end Cslib.Circuits.Formula.Hastad
