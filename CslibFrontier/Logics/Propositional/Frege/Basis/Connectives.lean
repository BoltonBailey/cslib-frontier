/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Semantics
public import CslibFrontier.Logics.Propositional.TseitinCNF
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Finite Propositional Connective Bases, Functional Completeness, and Naive Translation

This module defines arbitrary finite propositional connective bases
(`Cslib.Logic.PL.Frege.ConnectiveBasis`) and formulas over a basis
(`Cslib.Logic.PL.Frege.BasisFormula`), proves functional completeness for the standard basis
`{⊥, ∧, ∨, →}` (`stdBasis`) and Sheffer-stroke bases (`nandBasis` at positive arities and
`nandBotBasis` at all arities), and defines connective-by-connective translation
(`BasisTranslation`, `BasisFormula.translateNaive`, `BasisFormula.translateProp`).

## Main definitions

* `Cslib.Logic.PL.Frege.ConnectiveBasis`: a finite set of Boolean connectives with finite arities
  and truth tables.
* `Cslib.Logic.PL.Frege.BasisFormula`: propositional formulas over a `ConnectiveBasis` and atom
  type `V`, with `eval`, `size`, `depth`, `vars`, and uniform substitution `subst`.
* `Cslib.Logic.PL.Frege.ConnectiveBasis.IsFunctionallyComplete`: expressibility of every finite
  Boolean function over the basis (at all arities `k ≥ 0`).
* `Cslib.Logic.PL.Frege.stdBasis`, `Cslib.Logic.PL.Frege.nandBasis`,
  `Cslib.Logic.PL.Frege.nandBotBasis`: the standard basis `{⊥, ∧, ∨, →}`, the single-connective
  Sheffer-stroke basis `{nand}`, and `{⊥, nand}`.
* `Cslib.Logic.PL.Frege.BasisTranslation`, `Cslib.Logic.PL.Frege.BasisFormula.translateNaive`,
  `Cslib.Logic.PL.Frege.BasisFormula.translateProp`: connective dictionaries and direct
  connective-by-connective translation.

## Main results

* `Cslib.Logic.PL.Frege.stdBasis_isFunctionallyComplete`,
  `Cslib.Logic.PL.Frege.nandBasis_expresses_pos`,
  `Cslib.Logic.PL.Frege.nandBotBasis_isFunctionallyComplete`: functional completeness of the
  standard and Sheffer-stroke bases.
-/

public section

namespace Cslib.Logic.PL.Frege

open Finset

/-! ### 1. Finite propositional connective bases and formulas -/

/-- A finite propositional connective basis: a finite type `Conn` of connectives, each with a
finite arity and a Boolean truth table. -/
structure ConnectiveBasis where
  /-- The finite type of connectives in the basis. -/
  Conn : Type
  /-- Finiteness of the connective set. -/
  [fintypeConn : Fintype Conn]
  /-- Decidable equality on connectives. -/
  [decEqConn : DecidableEq Conn]
  /-- Arity of each connective. -/
  arity : Conn → ℕ
  /-- Boolean semantics (truth table) of each connective. -/
  evalConn : ∀ c : Conn, (Fin (arity c) → Bool) → Bool

attribute [instance] ConnectiveBasis.fintypeConn ConnectiveBasis.decEqConn

/-- Propositional formulas over a finite connective basis `B` and atom type `V`. -/
inductive BasisFormula (B : ConnectiveBasis) (V : Type*) where
  /-- A propositional variable. -/
  | atom (v : V) : BasisFormula B V
  /-- Application of a basis connective `c` to `B.arity c` subformulas. -/
  | app (c : B.Conn) (args : Fin (B.arity c) → BasisFormula B V) : BasisFormula B V

namespace BasisFormula

variable {B : ConnectiveBasis} {U V W : Type*}

/-- Boolean evaluation of a `BasisFormula` under a truth assignment `σ : V → Bool`. -/
@[expose] def eval (σ : V → Bool) : BasisFormula B V → Bool
  | .atom v => σ v
  | .app c args => B.evalConn c fun i => (args i).eval σ

@[simp] theorem eval_atom (σ : V → Bool) (v : V) : (atom v : BasisFormula B V).eval σ = σ v := rfl

@[simp] theorem eval_app (σ : V → Bool) (c : B.Conn)
    (args : Fin (B.arity c) → BasisFormula B V) :
    (app c args).eval σ = B.evalConn c (fun i => (args i).eval σ) := rfl

/-- Tree symbol size (node count) of a `BasisFormula`. -/
@[expose] def size : BasisFormula B V → ℕ
  | .atom _ => 1
  | .app _ args => 1 + ∑ i, (args i).size

@[simp] theorem size_atom (v : V) : (atom v : BasisFormula B V).size = 1 := rfl

@[simp] theorem size_app (c : B.Conn) (args : Fin (B.arity c) → BasisFormula B V) :
    (app c args).size = 1 + ∑ i, (args i).size := rfl

/-- Every `BasisFormula` has positive size (`1 ≤ φ.size`). -/
theorem size_pos (φ : BasisFormula B V) : 1 ≤ φ.size := by
  cases φ <;> simp

/-- Every argument of `app c args` is strictly smaller than `app c args`. -/
theorem size_arg_lt (c : B.Conn) (args : Fin (B.arity c) → BasisFormula B V)
    (i : Fin (B.arity c)) : (args i).size < (app c args).size := by
  have hle : (args i).size ≤ ∑ j, (args j).size :=
    Finset.single_le_sum (f := fun j => (args j).size)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  simp only [size_app]
  omega

/-- Depth of a `BasisFormula` (atoms have depth `0`). -/
@[expose] def depth : BasisFormula B V → ℕ
  | .atom _ => 0
  | .app _ args => 1 + Finset.univ.sup fun i => (args i).depth

@[simp] theorem depth_atom (v : V) : (atom v : BasisFormula B V).depth = 0 := rfl

@[simp] theorem depth_app (c : B.Conn) (args : Fin (B.arity c) → BasisFormula B V) :
    (app c args).depth = 1 + Finset.univ.sup (fun i => (args i).depth) := rfl

/-- Atom occurrences in a `BasisFormula`, listed from left to right. -/
@[expose] def vars : BasisFormula B V → List V
  | .atom v => [v]
  | .app c args => (List.finRange (B.arity c)).flatMap fun i => (args i).vars

@[simp] theorem vars_atom (v : V) : (atom v : BasisFormula B V).vars = [v] := rfl

@[simp] theorem mem_vars_app {c : B.Conn} {args : Fin (B.arity c) → BasisFormula B V} {v : V} :
    v ∈ (app c args).vars ↔ ∃ i, v ∈ (args i).vars := by
  simp [vars]

/-- Evaluation depends only on the values assigned to atoms in `vars`. -/
theorem eval_congr {σ τ : V → Bool} {φ : BasisFormula B V}
    (h : ∀ v ∈ φ.vars, σ v = τ v) : φ.eval σ = φ.eval τ := by
  induction φ with
  | atom v => exact h v List.mem_cons_self
  | app c args ih =>
    exact congrArg (B.evalConn c) (funext fun i => ih i fun v hv => h v (mem_vars_app.2 ⟨i, hv⟩))

/-- Uniform formula substitution `f : U → BasisFormula B V`. -/
@[expose] def subst (f : U → BasisFormula B V) : BasisFormula B U → BasisFormula B V
  | .atom u => f u
  | .app c args => .app c fun i => (args i).subst f

@[simp] theorem subst_atom (f : U → BasisFormula B V) (u : U) :
    (atom u : BasisFormula B U).subst f = f u := rfl

@[simp] theorem subst_app (f : U → BasisFormula B V) (c : B.Conn)
    (args : Fin (B.arity c) → BasisFormula B U) :
    (app c args).subst f = app c (fun i => (args i).subst f) := rfl

/-- Semantic substitution lemma. -/
theorem eval_subst (f : U → BasisFormula B V) (σ : V → Bool) (φ : BasisFormula B U) :
    (φ.subst f).eval σ = φ.eval fun u => (f u).eval σ := by
  induction φ with
  | atom u => rfl
  | app c args ih => exact congrArg (B.evalConn c) (funext ih)

/-- Substitution depends only on the values of `f` on `φ.vars`. -/
theorem subst_congr {f g : U → BasisFormula B V} {φ : BasisFormula B U}
    (h : ∀ u ∈ φ.vars, f u = g u) : φ.subst f = φ.subst g := by
  induction φ with
  | atom u => exact h u List.mem_cons_self
  | app c args ih =>
    exact congrArg (app c) (funext fun i => ih i fun u hu => h u (mem_vars_app.2 ⟨i, hu⟩))

/-- Composition of substitutions. -/
theorem subst_comp (g : V → BasisFormula B W) (f : U → BasisFormula B V) (φ : BasisFormula B U) :
    (φ.subst f).subst g = φ.subst fun u => (f u).subst g := by
  induction φ with
  | atom u => rfl
  | app c args ih => exact congrArg (app c) (funext ih)

/-- Identity substitution. -/
@[simp] theorem subst_atom_id (φ : BasisFormula B V) : φ.subst atom = φ := by
  induction φ with
  | atom v => rfl
  | app c args ih => exact congrArg (app c) (funext ih)

/-- Substituting formulas of size at most `M` multiplies `BasisFormula.size` by at most
`max 1 M`. -/
theorem size_subst_le {f : U → BasisFormula B V} {M : ℕ} (hf : ∀ u, (f u).size ≤ M)
    (φ : BasisFormula B U) : (φ.subst f).size ≤ φ.size * max 1 M := by
  induction φ with
  | atom u => simpa using (hf u).trans (le_max_right 1 M)
  | app c args ih =>
    calc 1 + ∑ i, ((args i).subst f).size
        ≤ max 1 M + ∑ i, (args i).size * max 1 M :=
          Nat.add_le_add (le_max_left 1 M) (Finset.sum_le_sum fun i _ => ih i)
      _ = (1 + ∑ i, (args i).size) * max 1 M := by rw [← Finset.sum_mul, add_mul, one_mul]

/-- Substituting formulas of depth at most `D` increases `BasisFormula.depth` by at most `D`. -/
theorem depth_subst_le {f : U → BasisFormula B V} {D : ℕ} (hf : ∀ u, (f u).depth ≤ D)
    (φ : BasisFormula B U) : (φ.subst f).depth ≤ φ.depth + D := by
  induction φ with
  | atom u => simp [hf u]
  | app c args ih =>
    have hsup : (Finset.univ.sup fun i => ((args i).subst f).depth) ≤
        (Finset.univ.sup fun i => (args i).depth) + D :=
      Finset.sup_le fun i _ => (ih i).trans (Nat.add_le_add_right
        (Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ i)) D)
    simp only [subst_app, depth_app]
    omega

end BasisFormula

/-! ### 2. Functional completeness, standard basis, and Sheffer-stroke (`nand`) basis -/

/-- A connective basis `B` is **functionally complete** (at all arities `k ≥ 0`) if every finite
Boolean function `(Fin k → Bool) → Bool` is represented by a `BasisFormula B (Fin k)`.

Because `k = 0` has no atoms (`BasisFormula B (Fin 0)` consists purely of closed constant terms),
this strong convention requires `B` to express both `0`-ary Boolean constants (`true` and `false`)
as closed formulas — e.g. `stdBasis` and `nandBotBasis`, whereas variable-only `nandBasis` is
complete for all `k ≥ 1` (`nandBasis_expresses_pos`). -/
@[expose] def ConnectiveBasis.IsFunctionallyComplete (B : ConnectiveBasis) : Prop :=
  ∀ (k : ℕ) (f : (Fin k → Bool) → Bool), ∃ φ : BasisFormula B (Fin k), ∀ σ, φ.eval σ = f σ

/-- The four connectives of `Cslib.Logic.PL.Proposition`: `⊥`, `∧`, `∨`, `→`. -/
inductive StdConn where
  | falsum
  | and
  | or
  | imp
  deriving DecidableEq

instance : Fintype StdConn where
  elems := {.falsum, .and, .or, .imp}
  complete c := by cases c <;> simp

/-- The standard connective basis `{⊥, ∧, ∨, →}` matching `Cslib.Logic.PL.Proposition`. -/
@[expose] def stdBasis : ConnectiveBasis where
  Conn := StdConn
  arity
    | .falsum => 0
    | .and => 2
    | .or => 2
    | .imp => 2
  evalConn
    | .falsum, _ => false
    | .and, v => v 0 && v 1
    | .or, v => v 0 || v 1
    | .imp, v => !(v 0) || v 1

/-- Convert a `Cslib.Logic.PL.Proposition V` to `BasisFormula stdBasis V`. -/
@[expose] def BasisFormula.ofProposition {V : Type*} : Proposition V → BasisFormula stdBasis V
  | .atom v => .atom v
  | .falsum => .app .falsum Fin.elim0
  | .and A B => .app .and fun i => if i.val = 0 then ofProposition A else ofProposition B
  | .or A B => .app .or fun i => if i.val = 0 then ofProposition A else ofProposition B
  | .imp A B => .app .imp fun i => if i.val = 0 then ofProposition A else ofProposition B

/-- Convert a `BasisFormula stdBasis V` back to `Cslib.Logic.PL.Proposition V`. -/
@[expose] def BasisFormula.toProposition {V : Type*} : BasisFormula stdBasis V → Proposition V
  | .atom v => .atom v
  | .app .falsum _ => .falsum
  | .app .and args =>
    .and (toProposition (args ⟨0, by decide⟩)) (toProposition (args ⟨1, by decide⟩))
  | .app .or args =>
    .or (toProposition (args ⟨0, by decide⟩)) (toProposition (args ⟨1, by decide⟩))
  | .app .imp args =>
    .imp (toProposition (args ⟨0, by decide⟩)) (toProposition (args ⟨1, by decide⟩))

@[simp] theorem BasisFormula.toProposition_ofProposition {V : Type*} (φ : Proposition V) :
    (ofProposition φ).toProposition = φ := by
  induction φ with
  | atom _ | falsum => rfl
  | and _ _ ihA ihB | or _ _ ihA ihB | imp _ _ ihA ihB =>
    simp [ofProposition, toProposition, ihA, ihB]

@[simp] theorem BasisFormula.ofProposition_toProposition {V : Type*}
    (φ : BasisFormula stdBasis V) : ofProposition φ.toProposition = φ := by
  induction φ with
  | atom _ => rfl
  | app c args ih =>
    cases c with
    | falsum => exact congrArg (app (B := stdBasis) .falsum) (funext fun i => i.elim0)
    | and | or | imp =>
      refine congrArg (app _) (funext fun i => ?_)
      fin_cases i <;> exact ih _

@[simp] theorem BasisFormula.eval_ofProposition {V : Type*} (σ : V → Bool) (φ : Proposition V) :
    (ofProposition φ).eval σ = φ.eval σ := by
  induction φ with
  | atom _ | falsum => rfl
  | and _ _ ihA ihB | or _ _ ihA ihB | imp _ _ ihA ihB =>
    simp only [Proposition.eval_and_bool, Proposition.eval_or_bool, Proposition.eval_imp_bool,
      ← ihA, ← ihB]
    rfl

@[simp] theorem BasisFormula.eval_toProposition {V : Type*} (σ : V → Bool)
    (φ : BasisFormula stdBasis V) : φ.toProposition.eval σ = φ.eval σ := by
  rw [← eval_ofProposition, ofProposition_toProposition]

@[simp] theorem BasisFormula.size_ofProposition {V : Type*} (φ : Proposition V) :
    (ofProposition φ).size = φ.size := by
  induction φ with
  | atom _ => rfl
  | falsum => simp [ofProposition, Proposition.size, stdBasis]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    change 1 + ∑ i : Fin 2,
      (if i.val = 0 then ofProposition A else ofProposition B).size = A.size + B.size + 1
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
    omega

@[simp] theorem BasisFormula.size_toProposition {V : Type*} (φ : BasisFormula stdBasis V) :
    φ.toProposition.size = φ.size := by
  rw [← size_ofProposition, ofProposition_toProposition]

theorem BasisFormula.ofProposition_subst {U V : Type*} (f : U → Proposition V)
    (φ : Proposition U) :
    ofProposition (φ.subst f) = (ofProposition φ).subst (fun u => ofProposition (f u)) := by
  induction φ with
  | atom _ => rfl
  | falsum => exact congrArg (app (B := stdBasis) .falsum) (funext fun i => i.elim0)
  | and _ _ ihA ihB | or _ _ ihA ihB | imp _ _ ihA ihB =>
    refine congrArg (app _) (funext fun i => ?_)
    fin_cases i <;> assumption

/-- Depth of a `Proposition V` (atoms and `⊥` have depth `0`; binary connectives add `1`). -/
@[expose] def propDepth {V : Type*} : Proposition V → ℕ
  | .atom _ => 0
  | .falsum => 0
  | .and A B | .or A B | .imp A B => 1 + max (propDepth A) (propDepth B)

/-- Depth of a substituted `Proposition`. -/
theorem propDepth_subst_le {U V : Type*} {f : U → Proposition V} {D : ℕ}
    (hf : ∀ u, propDepth (f u) ≤ D) (φ : Proposition U) :
    propDepth (φ.subst f) ≤ propDepth φ + D := by
  induction φ with
  | atom u => simpa [Proposition.subst, propDepth] using hf u
  | falsum => simp [Proposition.subst, propDepth]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    dsimp only [Proposition.subst, HasAnd.and, HasOr.or, HasImp.imp, propDepth]
    omega

/-- Disjunctive-normal-form synthesis over `Proposition (Fin k)` showing every Boolean function is
expressible in `stdBasis`. -/
private theorem exists_proposition_eval_eq :
    ∀ (k : ℕ) (f : (Fin k → Bool) → Bool), ∃ φ : Proposition (Fin k), ∀ σ, φ.eval σ = f σ
  | 0, f => by
    refine ⟨if f Fin.elim0 then ⊤ else ⊥, fun σ => ?_⟩
    rw [Subsingleton.elim σ Fin.elim0]
    cases f Fin.elim0 <;> simp [Top.top, Proposition.verum]
  | k + 1, f => by
    obtain ⟨φ₀, h₀⟩ := exists_proposition_eval_eq k fun τ => f (Fin.cons false τ)
    obtain ⟨φ₁, h₁⟩ := exists_proposition_eval_eq k fun τ => f (Fin.cons true τ)
    let lift : Proposition (Fin k) → Proposition (Fin (k + 1)) :=
      Proposition.subst fun i => .atom i.succ
    have hlift (ψ : Proposition (Fin k)) (σ : Fin (k + 1) → Bool) :
        (lift ψ).eval σ = ψ.eval (Fin.tail σ) := by
      rw [← BasisFormula.eval_ofProposition, BasisFormula.ofProposition_subst,
        BasisFormula.eval_subst, BasisFormula.eval_ofProposition]
      rfl
    refine ⟨.or (.and (.atom 0) (lift φ₁)) (.and (Proposition.neg (.atom 0)) (lift φ₀)),
      fun σ => ?_⟩
    conv_rhs => rw [← Fin.cons_self_tail σ]
    simp only [Proposition.eval, hlift, h₀, h₁]
    cases σ 0 <;> simp

/-- `stdBasis` (`{⊥, ∧, ∨, →}`) is functionally complete. -/
theorem stdBasis_isFunctionallyComplete : stdBasis.IsFunctionallyComplete := fun k f => by
  obtain ⟨φ, hφ⟩ := exists_proposition_eval_eq k f
  exact ⟨BasisFormula.ofProposition φ, fun σ => by rw [BasisFormula.eval_ofProposition, hφ]⟩

private theorem exists_basisFormula_of_prop_of_ops {B : ConnectiveBasis} {V : Type*}
    (botF : BasisFormula B V) (hbot : ∀ σ, botF.eval σ = false)
    (andF orF impF : BasisFormula B V → BasisFormula B V → BasisFormula B V)
    (hand : ∀ σ A B, (andF A B).eval σ = (A.eval σ && B.eval σ))
    (hor : ∀ σ A B, (orF A B).eval σ = (A.eval σ || B.eval σ))
    (himp : ∀ σ A B, (impF A B).eval σ = (!A.eval σ || B.eval σ))
    (φ : Proposition V) : ∃ ψ : BasisFormula B V, ∀ σ, ψ.eval σ = φ.eval σ := by
  induction φ with
  | atom v => exact ⟨.atom v, fun _ => rfl⟩
  | falsum => exact ⟨botF, hbot⟩
  | and _ _ ihA ihB =>
    rcases ihA with ⟨ψA, hA⟩
    rcases ihB with ⟨ψB, hB⟩
    exact ⟨andF ψA ψB, fun σ => by rw [hand, hA, hB, Proposition.eval_and_bool]⟩
  | or _ _ ihA ihB =>
    rcases ihA with ⟨ψA, hA⟩
    rcases ihB with ⟨ψB, hB⟩
    exact ⟨orF ψA ψB, fun σ => by rw [hor, hA, hB, Proposition.eval_or_bool]⟩
  | imp _ _ ihA ihB =>
    rcases ihA with ⟨ψA, hA⟩
    rcases ihB with ⟨ψB, hB⟩
    exact ⟨impF ψA ψB, fun σ => by rw [himp, hA, hB, Proposition.eval_imp_bool]⟩

private theorem exists_basisFormula_of_nand_ops {B : ConnectiveBasis} {V : Type*}
    (nd : BasisFormula B V → BasisFormula B V → BasisFormula B V)
    (hnd : ∀ σ A B, (nd A B).eval σ = !(A.eval σ && B.eval σ))
    (botF : BasisFormula B V) (hbot : ∀ σ, botF.eval σ = false)
    (φ : Proposition V) : ∃ ψ : BasisFormula B V, ∀ σ, ψ.eval σ = φ.eval σ := by
  let ng (A : BasisFormula B V) := nd A A
  refine exists_basisFormula_of_prop_of_ops botF hbot
    (fun A B => ng (nd A B)) (fun A B => nd (ng A) (ng B)) (fun A B => nd A (ng B)) ?_ ?_ ?_ φ
  all_goals
    intro σ A B
    simp only [ng, hnd]
    cases A.eval σ <;> cases B.eval σ <;> rfl

/-- The single-connective Sheffer-stroke (`nand`) basis: arity `2`, truth table `!(a && b)`. -/
@[expose] def nandBasis : ConnectiveBasis where
  Conn := Unit
  arity _ := 2
  evalConn _ v := !(v 0 && v 1)

/-- Helper constructor for `nand` in `nandBasis`. -/
@[expose] def nandFormula {V : Type*} (A B : BasisFormula nandBasis V) : BasisFormula nandBasis V :=
  .app () fun i => if i.val = 0 then A else B

@[simp] theorem eval_nandFormula {V : Type*} (σ : V → Bool) (A B : BasisFormula nandBasis V) :
    (nandFormula A B).eval σ = !(A.eval σ && B.eval σ) := by
  simp [nandFormula, nandBasis]

/-- Functional completeness of `nandBasis` for every positive arity `k ≥ 1` (the `k = 0` constant
functions require a 0-ary constant or at least one variable). -/
theorem nandBasis_expresses_pos {k : ℕ} (hk : 0 < k) (f : (Fin k → Bool) → Bool) :
    ∃ φ : BasisFormula nandBasis (Fin k), ∀ σ, φ.eval σ = f σ := by
  obtain ⟨p, hp⟩ := exists_proposition_eval_eq k f
  let x₀ : BasisFormula nandBasis (Fin k) := .atom ⟨0, hk⟩
  obtain ⟨ψ, hψ⟩ := exists_basisFormula_of_nand_ops nandFormula eval_nandFormula
    (nandFormula (nandFormula x₀ (nandFormula x₀ x₀)) (nandFormula x₀ (nandFormula x₀ x₀)))
    (fun σ => by
      simp only [eval_nandFormula]
      cases x₀.eval σ <;> rfl)
    p
  exact ⟨ψ, fun σ => (hψ σ).trans (hp σ)⟩

/-- Connective basis with `nand` and constant `⊥` (fully functionally complete at all arities
`k ≥ 0`, including `k = 0`). -/
inductive NandBotConn where
  | bot
  | nand
  deriving DecidableEq

instance : Fintype NandBotConn where
  elems := {.bot, .nand}
  complete c := by cases c <;> simp

/-- The Sheffer-stroke basis augmented with `⊥` (`{⊥, nand}`), functionally complete at all
arities `k ≥ 0`. -/
@[expose] def nandBotBasis : ConnectiveBasis where
  Conn := NandBotConn
  arity
    | .bot => 0
    | .nand => 2
  evalConn
    | .bot, _ => false
    | .nand, v => !(v 0 && v 1)

/-- `{⊥, nand}` (`nandBotBasis`) is functionally complete at all arities `k ≥ 0`. -/
theorem nandBotBasis_isFunctionallyComplete : nandBotBasis.IsFunctionallyComplete := fun k f => by
  obtain ⟨p, hp⟩ := exists_proposition_eval_eq k f
  let nd (A B : BasisFormula nandBotBasis (Fin k)) : BasisFormula nandBotBasis (Fin k) :=
    .app .nand fun i => if i.val = 0 then A else B
  obtain ⟨ψ, hψ⟩ := exists_basisFormula_of_nand_ops nd
    (fun σ A B => by simp [nd, nandBotBasis])
    (BasisFormula.app (B := nandBotBasis) .bot Fin.elim0) (fun _ => rfl) p
  exact ⟨ψ, fun σ => (hψ σ).trans (hp σ)⟩

/-! ### 3. Naive connective-by-connective translation -/

/-- A connective dictionary mapping each connective `c : B₁.Conn` to a semantically equivalent
`BasisFormula B₂ (Fin (B₁.arity c))`. -/
structure BasisTranslation (B₁ B₂ : ConnectiveBasis) where
  /-- Defining `B₂`-formula for each connective of `B₁`. -/
  tr : ∀ c : B₁.Conn, BasisFormula B₂ (Fin (B₁.arity c))
  /-- Semantic faithfulness of each connective definition. -/
  eval_tr : ∀ (c : B₁.Conn) (v : Fin (B₁.arity c) → Bool), (tr c).eval v = B₁.evalConn c v

/-- Every functionally complete basis `B₂` admits a faithful `BasisTranslation` from any `B₁`. -/
noncomputable def BasisTranslation.ofComplete (B₁ : ConnectiveBasis) {B₂ : ConnectiveBasis}
    (hB₂ : B₂.IsFunctionallyComplete) : BasisTranslation B₁ B₂ where
  tr c := (hB₂ (B₁.arity c) (B₁.evalConn c)).choose
  eval_tr c := (hB₂ (B₁.arity c) (B₁.evalConn c)).choose_spec

/-- Maximum formula size of a connective definition in `T`. -/
@[expose] def BasisTranslation.maxSize {B₁ B₂ : ConnectiveBasis} (T : BasisTranslation B₁ B₂) : ℕ :=
  max 2 (Finset.univ.sup fun c => (T.tr c).size)

/-- Maximum formula depth of a connective definition in `T`. -/
@[expose] def BasisTranslation.maxDepth {B₁ B₂ : ConnectiveBasis} (T : BasisTranslation B₁ B₂) :
    ℕ :=
  max 1 (Finset.univ.sup fun c => (T.tr c).depth)

namespace BasisFormula

/-- Direct connective-by-connective translation along a `BasisTranslation B₁ B₂`. -/
@[expose] def translateNaive {B₁ B₂ : ConnectiveBasis} {V : Type*} (T : BasisTranslation B₁ B₂) :
    BasisFormula B₁ V → BasisFormula B₂ V
  | .atom v => .atom v
  | .app c args => (T.tr c).subst fun i => translateNaive T (args i)

@[simp] theorem translateNaive_atom {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B₁ B₂) (v : V) :
    translateNaive T (.atom v) = .atom v := rfl

@[simp] theorem translateNaive_app {B₁ B₂ : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation B₁ B₂) (c : B₁.Conn) (args : Fin (B₁.arity c) → BasisFormula B₁ V) :
    translateNaive T (.app c args) = (T.tr c).subst fun i => translateNaive T (args i) := rfl

/-- `translateNaive` preserves Boolean semantics. -/
theorem eval_translateNaive {B₁ B₂ : ConnectiveBasis} {V : Type*} (T : BasisTranslation B₁ B₂)
    (σ : V → Bool) (φ : BasisFormula B₁ V) :
    (translateNaive T φ).eval σ = φ.eval σ := by
  induction φ with
  | atom _ => rfl
  | app c args ih =>
    rw [translateNaive_app, eval_subst, eval_app, T.eval_tr]
    exact congrArg (B₁.evalConn c) (funext ih)

/-- Depth bound for `translateNaive`: linear in `φ.depth`. -/
theorem depth_translateNaive_le {B₁ B₂ : ConnectiveBasis} {V : Type*} (T : BasisTranslation B₁ B₂)
    (φ : BasisFormula B₁ V) : (translateNaive T φ).depth ≤ T.maxDepth * φ.depth := by
  induction φ with
  | atom _ => simp
  | app c args ih =>
    rw [translateNaive_app, depth_app]
    let d := Finset.univ.sup fun i => (args i).depth
    have hD : ∀ i, (translateNaive T (args i)).depth ≤ T.maxDepth * d := fun i =>
      (ih i).trans (Nat.mul_le_mul_left _
        (Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ i)))
    have htr : (T.tr c).depth ≤ T.maxDepth :=
      (Finset.le_sup (f := fun c' => (T.tr c').depth) (Finset.mem_univ c)).trans (le_max_right _ _)
    calc ((T.tr c).subst fun i => translateNaive T (args i)).depth
        ≤ (T.tr c).depth + T.maxDepth * d := depth_subst_le hD (T.tr c)
      _ ≤ T.maxDepth + T.maxDepth * d := Nat.add_le_add_right htr _
      _ = T.maxDepth * (1 + d) := by rw [mul_add, mul_one]

/-- Size bound for `translateNaive`: exponential only in `φ.depth` (so polynomial on balanced
formulas). -/
theorem size_translateNaive_le {B₁ B₂ : ConnectiveBasis} {V : Type*} (T : BasisTranslation B₁ B₂)
    (φ : BasisFormula B₁ V) : (translateNaive T φ).size ≤ T.maxSize ^ (φ.depth + 1) := by
  have h1S : 1 ≤ T.maxSize := le_trans (by decide) (le_max_left 2 _)
  induction φ with
  | atom _ => simpa using h1S
  | app c args ih =>
    rw [translateNaive_app, depth_app]
    let d := Finset.univ.sup fun i => (args i).depth
    have hM : ∀ i, (translateNaive T (args i)).size ≤ T.maxSize ^ (d + 1) := fun i =>
      (ih i).trans (Nat.pow_le_pow_right h1S (Nat.add_le_add_right
        (Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ i)) 1))
    have htr : (T.tr c).size ≤ T.maxSize :=
      (Finset.le_sup (f := fun c' => (T.tr c').size) (Finset.mem_univ c)).trans (le_max_right _ _)
    calc ((T.tr c).subst fun i => translateNaive T (args i)).size
        ≤ (T.tr c).size * max 1 (T.maxSize ^ (d + 1)) := size_subst_le hM (T.tr c)
      _ = (T.tr c).size * T.maxSize ^ (d + 1) := by rw [Nat.max_eq_right (Nat.one_le_pow _ _ h1S)]
      _ ≤ T.maxSize * T.maxSize ^ (d + 1) := Nat.mul_le_mul_right _ htr
      _ = T.maxSize ^ (1 + d + 1) := by rw [← pow_succ', add_comm 1 d]

/-- Translating a `Proposition V` directly into any basis `B₂` along `T : stdBasis → B₂`. -/
@[expose] def translateProp {B₂ : ConnectiveBasis} {V : Type*} (T : BasisTranslation stdBasis B₂)
    (φ : Proposition V) : BasisFormula B₂ V :=
  translateNaive T (ofProposition φ)

theorem eval_translateProp {B₂ : ConnectiveBasis} {V : Type*} (T : BasisTranslation stdBasis B₂)
    (σ : V → Bool) (φ : Proposition V) : (translateProp T φ).eval σ = φ.eval σ := by
  rw [translateProp, eval_translateNaive, eval_ofProposition]

theorem depth_ofProposition_le {V : Type*} (φ : Proposition V) :
    (ofProposition φ).depth ≤ propDepth φ + 1 := by
  induction φ with
  | atom _ => simp [ofProposition, propDepth]
  | falsum => simp [ofProposition, propDepth, stdBasis]
  | and A B ihA ihB | or A B ihA ihB | imp A B ihA ihB =>
    simp only [ofProposition, depth_app, propDepth, stdBasis]
    have hsup : (Finset.univ.sup fun i : Fin 2 =>
        (if i.val = 0 then ofProposition A else ofProposition B).depth) ≤
        max (propDepth A) (propDepth B) + 1 :=
      Finset.sup_le fun i _ => by fin_cases i <;> simp <;> omega
    exact Nat.add_le_add_left hsup 1

theorem size_translateProp_le {B₂ : ConnectiveBasis} {V : Type*} (T : BasisTranslation stdBasis B₂)
    (φ : Proposition V) : (translateProp T φ).size ≤ T.maxSize ^ (propDepth φ + 2) := by
  have h1S : 1 ≤ T.maxSize := le_trans (by decide) (le_max_left 2 _)
  exact (size_translateNaive_le T (ofProposition φ)).trans
    (Nat.pow_le_pow_right h1S (Nat.add_le_add_right (depth_ofProposition_le φ) 1))

theorem depth_translateProp_le {B₂ : ConnectiveBasis} {V : Type*}
    (T : BasisTranslation stdBasis B₂) (φ : Proposition V) :
    (translateProp T φ).depth ≤ T.maxDepth * (propDepth φ + 1) :=
  (depth_translateNaive_le T (ofProposition φ)).trans
    (Nat.mul_le_mul_left _ (depth_ofProposition_le φ))

end BasisFormula

end Cslib.Logic.PL.Frege
