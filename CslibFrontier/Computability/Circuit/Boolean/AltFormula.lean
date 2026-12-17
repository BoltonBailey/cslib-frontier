/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Formula
public import CslibFrontier.Computability.Circuit.Pi
public import CslibFrontier.Logics.Propositional.DNF
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Computability.Circuit.CompositionDepth
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Computability.Circuit.Boolean.Simps

/-!
# Alternating formulas

An *alternating formula* of depth `d` over `n` variables is a formula in negation normal form
whose unbounded fan-in AND and OR gates alternate along every path from the root, with `d` gates on
each path and literals at the bottom (`AltFormula n d`): a literal `(i, b)` holds when bit `i` is
`b`, as in `Logic.PL.Literal`. Its root operation is given when it is evaluated
(`AltFormula.eval`), and its size counts the AND and OR gates; literals are free
(`AltFormula.size`). This is the model of constant-depth circuits in which negations are free and
only at the inputs. At depth two, alternating formulas are formulas in conjunctive or disjunctive
normal form (`AltFormula.eval_and_eq_cnf_eval`, `AltFormula.eval_or_eq_dnf_eval`); at depth three,
they are disjunctions of CNFs or conjunctions of DNFs (`AltFormula.eval_or_three_eq_any_cnf`,
`AltFormula.eval_and_three_eq_all_dnf`), with maximum bottom-gate fan-in `AltFormula.bottomFanIn`.

Substituting literals for the inputs costs nothing (`AltFormula.mapInputs`), and negating every
input computes the negation with the dual root operation (`AltFormula.eval_neg`). Every function
has alternating formulas of depth two of size `2 ^ n + 1` (`AltFormula.exists_depth_two`).
An alternating formula of depth `d` is a circuit over the unbounded fan-in basis of AND/OR depth
at most `d`, and of depth at most `d + 1` counting negations, with at most `n` more gates, computing
the negated inputs first (`AltFormula.exists_circuit`).

## Main definitions

* `Cslib.Circuits.Boolean.AltOp`, `Cslib.Circuits.Boolean.AltOp.dual`: root operations (conjunction
  and disjunction) and De Morgan duality.
* `Cslib.Circuits.Boolean.AltFormula`: alternating formulas of a given depth.
* `Cslib.Circuits.Boolean.AltFormula.eval`, `Cslib.Circuits.Boolean.AltFormula.size`,
  `Cslib.Circuits.Boolean.AltFormula.bottomFanIn`: their meaning, for a root operation, their
  number of gates, and their maximum bottom-gate fan-in.
* `Cslib.Circuits.Boolean.AltFormula.mapInputs`, `Cslib.Circuits.Boolean.AltFormula.neg`:
  literal substitution and simultaneous input negation.
* `Cslib.Circuits.Boolean.AltFormula.gate`, `Cslib.Circuits.Boolean.AltFormula.merge`,
  `Cslib.Circuits.Boolean.AltFormula.constant`,
  `Cslib.Circuits.Boolean.AltFormula.excludingClause`, `Cslib.Circuits.Boolean.AltFormula.cnf`:
  combinators for building alternating formulas and normal forms.
* `Cslib.Circuits.Boolean.AltFormula.toFormula`, `Cslib.Circuits.Boolean.AltFormula.literals`,
  `Cslib.Circuits.Boolean.AltFormula.literalsCircuit`,
  `Cslib.Circuits.Boolean.AltFormula.deMorganLiteralsCircuit`: translation of alternating formulas
  to unbounded fan-in formulas and literal-layer circuits.

## Main results

* `Cslib.Circuits.Boolean.AltFormula.eval_and_eq_cnf_eval`,
  `Cslib.Circuits.Boolean.AltFormula.eval_or_eq_dnf_eval`: depth two is conjunctive and disjunctive
  normal form.
* `Cslib.Circuits.Boolean.AltFormula.eval_or_three_eq_any_cnf`,
  `Cslib.Circuits.Boolean.AltFormula.eval_and_three_eq_all_dnf`: depth three is a disjunction of
  CNFs or a conjunction of DNFs.
* `Cslib.Circuits.Boolean.AltFormula.bottomFanIn_le_iff`,
  `Cslib.Circuits.Boolean.AltFormula.bottomFanIn_three_le_iff`,
  `Cslib.Circuits.Boolean.AltFormula.length_lt_size`: bottom fan-in characterizations and top fan-in
  size bound.
* `Cslib.Circuits.Boolean.AltFormula.exists_depth_two`: normal forms as alternating formulas.
* `Cslib.Circuits.Boolean.AltFormula.exists_circuit`: alternating formulas as circuits over the
  unbounded fan-in basis.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Finset Logic.PL

/-- The operation at the root of an alternating formula. -/
inductive AltOp where
  /-- Conjunction. -/
  | and
  /-- Disjunction. -/
  | or
  deriving DecidableEq

/-- De Morgan duality swaps conjunction and disjunction. -/
def AltOp.dual : AltOp → AltOp
  | .and => .or
  | .or => .and

/-- Alternating formulas of depth `d` over `n` variables: literals at depth zero, and a list of
alternating formulas of depth `d` below each gate of depth `d + 1`. It is reducible, so that an
alternating formula of depth two is a formula in conjunctive or disjunctive normal form. -/
abbrev AltFormula (n : ℕ) : ℕ → Type
  | 0 => Literal (Fin n)
  | d + 1 => List (AltFormula n d)

namespace AltFormula

variable {n : ℕ}

/-- The number of AND and OR gates; literals are free. -/
def size : {d : ℕ} → AltFormula n d → ℕ
  | 0, _ => 0
  | _ + 1, fs => 1 + (fs.map size).sum

/-- The maximum fan-in of the bottom (depth-one) gates of an alternating formula, or `0` when the
formula has no depth-one gates (e.g. a depth-zero literal or an empty formula). -/
def bottomFanIn : {d : ℕ} → AltFormula n d → ℕ
  | 0, _ => 0
  | 1, ls => ls.length
  | _ + 2, fs => fs.foldr (fun g m => max (bottomFanIn g) m) 0

/-- A depth-zero literal has no bottom gates, so its bottom fan-in is `0`. -/
@[simp, scoped grind =] theorem bottomFanIn_zero (l : AltFormula n 0) :
    bottomFanIn l = 0 :=
  rfl

/-- A depth-one alternating formula is a single bottom gate whose fan-in is its literal count. -/
@[simp, scoped grind =] theorem bottomFanIn_one (ls : AltFormula n 1) :
    bottomFanIn ls = ls.length :=
  rfl

/-- At depth at least two, the bottom fan-in is the maximum of the children's bottom fan-ins. -/
@[simp, scoped grind =] theorem bottomFanIn_add_two {d : ℕ} (fs : AltFormula n (d + 2)) :
    bottomFanIn fs = fs.foldr (fun g m => max (bottomFanIn g) m) 0 :=
  rfl

/-- An alternating formula of depth at least two has bottom fan-in at most `k` iff every child
does. -/
theorem bottomFanIn_le_iff {d k : ℕ} (fs : AltFormula n (d + 2)) :
    bottomFanIn fs ≤ k ↔ ∀ g ∈ fs, bottomFanIn g ≤ k := by
  induction fs with
  | nil => simp
  | cons g gs ih =>
    simp only [bottomFanIn_add_two, List.foldr_cons, max_le_iff, List.mem_cons,
      forall_eq_or_imp] at ih ⊢
    exact and_congr_right fun _ => ih

/-- A depth-three alternating formula has bottom fan-in at most `k` iff every bottom clause or term
has length at most `k`. -/
theorem bottomFanIn_three_le_iff {k : ℕ} (Fs : AltFormula n 3) :
    bottomFanIn Fs ≤ k ↔ ∀ F ∈ Fs, ∀ c ∈ F, c.length ≤ k := by
  simp only [bottomFanIn_le_iff, bottomFanIn_one]

/-- Every alternating formula of depth at least two has strictly more gates than its top fan-in
(one root gate plus at least one gate per child). -/
theorem length_lt_size {d : ℕ} (fs : AltFormula n (d + 2)) :
    fs.length < size fs := by
  have h : ∀ l : List (AltFormula n (d + 1)), l.length ≤ (l.map size).sum := by
    intro l
    induction l with
    | nil => simp
    | cons g gs ih =>
      have hg : 1 ≤ size g := by simp [size]
      rw [List.length_cons, List.map_cons, List.sum_cons]
      omega
  have hfs := h fs
  change fs.length < 1 + (fs.map size).sum
  omega

/-- Evaluate an alternating formula with `op` at the root. -/
def eval : {d : ℕ} → AltOp → AltFormula n d → BitString n → Bool
  | 0, _, l, x => Literal.eval x l
  | _ + 1, .and, fs, x => fs.all fun f => eval .or f x
  | _ + 1, .or, fs, x => fs.any fun f => eval .and f x

/-- Substitute literals for the inputs. This changes no gates. -/
def mapInputs {m : ℕ} (ρ : Fin n → Literal (Fin m)) : {d : ℕ} → AltFormula n d → AltFormula m d
  | 0, l => ((ρ l.1).1, (ρ l.1).2 == l.2)
  | _ + 1, fs => fs.map (mapInputs ρ)

/-- Negate every input; with the dual root operation, this computes the negation
(`AltFormula.eval_neg`). -/
def neg {d : ℕ} (f : AltFormula n d) : AltFormula n d :=
  mapInputs (fun i => (i, false)) f

/-- Substituting literals for the inputs preserves the number of gates. -/
@[simp] theorem size_mapInputs {m d : ℕ} (ρ : Fin n → Literal (Fin m)) (f : AltFormula n d) :
    size (mapInputs ρ f) = size f := by
  induction d with
  | zero => rfl
  | succ d ih => simp [size, mapInputs, List.map_map, Function.comp_def, ih]

/-- Substituting literals for the inputs preserves the bottom fan-in. -/
@[simp, scoped grind =] theorem bottomFanIn_mapInputs {m d : ℕ} (ρ : Fin n → Literal (Fin m))
    (f : AltFormula n d) :
    bottomFanIn (mapInputs ρ f) = bottomFanIn f := by
  match d with
  | 0 => rfl
  | 1 => simp [mapInputs]
  | d + 2 =>
    induction f with
    | nil => rfl
    | cons g gs ih =>
      have hcons : mapInputs (d := d + 2) ρ (g :: gs) =
          mapInputs ρ g :: mapInputs (d := d + 2) ρ gs := rfl
      rw [hcons, bottomFanIn_add_two, bottomFanIn_add_two, List.foldr_cons, List.foldr_cons,
        bottomFanIn_mapInputs ρ g]
      exact congrArg (max _) ih

/-- Evaluating an alternating formula after substituting literals is equivalent to evaluating the
original formula on the evaluated literals. -/
theorem eval_mapInputs {m d : ℕ} (ρ : Fin n → Literal (Fin m)) (f : AltFormula n d) (op : AltOp)
    (x : BitString m) :
    eval op (mapInputs ρ f) x = eval op f fun i => Literal.eval x (ρ i) := by
  induction d generalizing op with
  | zero =>
    simp only [eval, mapInputs, Literal.eval]
    cases x (ρ f.1).1 <;> cases (ρ f.1).2 <;> cases f.2 <;> rfl
  | succ d ih =>
    cases op <;> simp [eval, mapInputs, List.all_map, List.any_map, Function.comp_def, ih]

/-- Negating every input of an alternating formula preserves its size. -/
@[simp] theorem size_neg {d : ℕ} (f : AltFormula n d) : size (neg f) = size f :=
  size_mapInputs _ f

/-- Negating every input of an alternating formula preserves its bottom fan-in. -/
@[simp, scoped grind =] theorem bottomFanIn_neg {d : ℕ} (f : AltFormula n d) :
    bottomFanIn (neg f) = bottomFanIn f :=
  bottomFanIn_mapInputs _ f

/-- **De Morgan's law**: negating every input and dualizing the root operation negates the
value. -/
theorem eval_neg {d : ℕ} (f : AltFormula n d) (op : AltOp) (x : BitString n) :
    eval op.dual (neg f) x = !eval op f x := by
  induction d generalizing op with
  | zero =>
    simp only [neg, mapInputs, eval, Literal.eval]
    cases x f.1 <;> cases f.2 <;> rfl
  | succ d ih =>
    have hn : neg f = f.map neg := rfl
    have ha (g : AltFormula n d) : eval .and (neg g) x = !eval .or g x := ih g .or
    have ho (g : AltFormula n d) : eval .or (neg g) x = !eval .and g x := ih g .and
    cases op <;> simp [hn, AltOp.dual, eval, List.all_map, List.any_map, Function.comp_def,
      List.not_all_eq_any_not, List.not_any_eq_all_not, ha, ho]

/-- An alternating formula of depth two with a conjunction at the root is a formula in conjunctive
normal form. -/
theorem eval_and_eq_cnf_eval (f : AltFormula n 2) (x : BitString n) :
    eval .and f x = CNF.eval x f :=
  rfl

/-- An alternating formula of depth two with a disjunction at the root is a formula in disjunctive
normal form. -/
theorem eval_or_eq_dnf_eval (f : AltFormula n 2) (x : BitString n) :
    eval .or f x = DNF.eval x f :=
  rfl

/-- An alternating formula of depth three with a disjunction at the root is a disjunction of
formulas in conjunctive normal form (`Σ₃`). -/
theorem eval_or_three_eq_any_cnf (Fs : AltFormula n 3) (x : BitString n) :
    eval .or Fs x = Fs.any fun F => CNF.eval x F :=
  rfl

/-- An alternating formula of depth three with a conjunction at the root is a conjunction of
formulas in disjunctive normal form (`Π₃`). -/
theorem eval_and_three_eq_all_dnf (Gs : AltFormula n 3) (x : BitString n) :
    eval .and Gs x = Gs.all fun G => DNF.eval x G :=
  rfl

/-! ### Building alternating formulas -/

/-- One gate over a finite family of alternating formulas. -/
noncomputable def gate {d : ℕ} {ι : Type*} [Fintype ι] (fs : ι → AltFormula n d) :
    AltFormula n (d + 1) :=
  univ.toList.map fs

/-- The size of a single gate over a family of alternating formulas is one plus the sum of the
child sizes. -/
theorem size_gate {d : ℕ} {ι : Type*} [Fintype ι] (fs : ι → AltFormula n d) :
    size (gate fs) = 1 + ∑ i, size (fs i) := by
  simp [gate, size, List.map_map, Finset.sum_map_toList, Function.comp_def]

/-- Evaluating `gate fs` with `.and` at the root holds iff every child evaluates to `true` with
`.or` at its root. -/
theorem eval_gate_and {d : ℕ} {ι : Type*} [Fintype ι] (fs : ι → AltFormula n d)
    (x : BitString n) : eval .and (gate fs) x = true ↔ ∀ i, eval .or (fs i) x = true := by
  simp [gate, eval, List.all_map, List.all_eq_true, Function.comp_def]

/-- Evaluating `gate fs` with `.or` at the root holds iff some child evaluates to `true` with
`.and` at its root. -/
theorem eval_gate_or {d : ℕ} {ι : Type*} [Fintype ι] (fs : ι → AltFormula n d)
    (x : BitString n) : eval .or (gate fs) x = true ↔ ∃ i, eval .and (fs i) x = true := by
  simp [gate, eval, List.any_map, List.any_eq_true, Function.comp_def]

/-- Merge the roots of a finite family of alternating formulas into one, without adding a gate
layer. -/
noncomputable def merge {d : ℕ} {ι : Type*} [Fintype ι] (fs : ι → AltFormula n (d + 1)) :
    AltFormula n (d + 1) :=
  (univ.toList.map fs).flatten

/-- Evaluating `merge fs` with `.and` at the root holds iff every formula in the family evaluates
to `true` with `.and` at its root. -/
theorem eval_merge_and {d : ℕ} {ι : Type*} [Fintype ι] (fs : ι → AltFormula n (d + 1))
    (x : BitString n) : eval .and (merge fs) x = true ↔ ∀ i, eval .and (fs i) x = true := by
  simp [merge, eval, List.all_flatten, List.all_map, List.all_eq_true, Function.comp_def]

/-- Evaluating `merge fs` with `.or` at the root holds iff some formula in the family evaluates to
`true` with `.or` at its root. -/
theorem eval_merge_or {d : ℕ} {ι : Type*} [Fintype ι] (fs : ι → AltFormula n (d + 1))
    (x : BitString n) : eval .or (merge fs) x = true ↔ ∃ i, eval .or (fs i) x = true := by
  simp [merge, eval, List.any_flatten, List.any_map, List.any_eq_true, Function.comp_def]

/-- Merging a finite family of alternating formulas uses at most one plus the sum of their sizes. -/
theorem size_merge_le {d : ℕ} {ι : Type*} [Fintype ι] (fs : ι → AltFormula n (d + 1)) :
    size (merge fs) ≤ 1 + ∑ i, size (fs i) := by
  have h (ls : List (AltFormula n (d + 1))) :
      size (d := d + 1) ls.flatten ≤ 1 + (ls.map size).sum := by
    induction ls with
    | nil => simp [size]
    | cons f ls ih =>
      simp only [List.flatten_cons, size, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons] at *
      omega
  simpa [merge, List.map_map, Function.comp_def, Finset.sum_map_toList] using
    h (univ.toList.map fs)

/-- A constant, as an alternating formula of any depth at least two. -/
def constant (n d : ℕ) (op : AltOp) (b : Bool) : AltFormula n (d + 2) :=
  if b = decide (op = .and) then [] else [[]]

/-- `constant n d op b` evaluates to `b` on every input when evaluated with root operation `op`. -/
theorem eval_constant (n d : ℕ) (op : AltOp) (b : Bool) (x : BitString n) :
    eval op (constant n d op b) x = b := by
  cases op <;> cases b <;> simp [constant, eval]

/-- A constant alternating formula has size at most `2`. -/
theorem size_constant_le (n d : ℕ) (op : AltOp) (b : Bool) : size (constant n d op b) ≤ 2 := by
  cases op <;> cases b <;> simp [constant, size]

/-- The clause excluding exactly the input `y`. -/
noncomputable def excludingClause (y : BitString n) : AltFormula n 1 :=
  gate fun i : Fin n => (i, !y i)

/-- The clause `excludingClause y` evaluates to `true` on `x` with root `.or` iff `x ≠ y`. -/
theorem eval_excludingClause (y x : BitString n) :
    eval .or (excludingClause y) x = true ↔ x ≠ y := by
  rw [excludingClause, eval_gate_or]
  simp only [eval, Literal.eval, beq_iff_eq, Bool.eq_not_iff, ne_eq]
  exact ⟨fun ⟨i, hi⟩ h => hi (congrFun h i), fun h => not_forall.1 fun h' => h (funext h')⟩

/-- `excludingClause y` has size `1`. -/
theorem size_excludingClause (y : BitString n) : size (excludingClause y) = 1 := by
  simp [excludingClause, size]

/-- The formula in conjunctive normal form excluding every false input of `f`. -/
noncomputable def cnf (f : BitString n → Bool) : AltFormula n 2 :=
  gate fun y : {y : BitString n // f y = false} => excludingClause y.val

/-- `cnf f` evaluates to `f x` on every input `x` with root operation `.and`. -/
theorem eval_cnf (f : BitString n → Bool) (x : BitString n) : eval .and (cnf f) x = f x := by
  rw [Bool.eq_iff_iff, cnf, eval_gate_and]
  simp only [eval_excludingClause]
  refine ⟨fun h => ?_, fun h y he => Bool.noConfusion (h.symm.trans (he ▸ y.property))⟩
  cases hf : f x with
  | false => exact (h ⟨x, hf⟩ rfl).elim
  | true => rfl

/-- The canonical CNF formula `cnf f` has size at most `2 ^ n + 1`. -/
theorem size_cnf_le (f : BitString n → Bool) : size (cnf f) ≤ 2 ^ n + 1 := by
  have : Fintype.card {y : BitString n // f y = false} ≤ 2 ^ n := by
    simpa using Fintype.card_subtype_le fun y : BitString n => f y = false
  rw [cnf, size_gate]
  simp only [size_excludingClause, sum_const, card_univ, smul_eq_mul, mul_one]; omega

/-- **Normal forms**: every Boolean function has alternating formulas of depth two, with either
root operation, of size at most `2 ^ n + 1`. -/
theorem exists_depth_two (f : BitString n → Bool) (op : AltOp) :
    ∃ g : AltFormula n 2, size g ≤ 2 ^ n + 1 ∧ ∀ x, eval op g x = f x := by
  cases op with
  | and => exact ⟨cnf f, size_cnf_le f, eval_cnf f⟩
  | or =>
    exact ⟨neg (cnf fun x => !f x), by simpa only [size_neg] using size_cnf_le fun x => !f x,
      fun x => (eval_neg _ .and x).trans (by simp [eval_cnf])⟩

/-! ### Alternating formulas as circuits -/

/-- An alternating formula as a formula over the unbounded fan-in basis, on the positive inputs
`0, …, n - 1` followed by the negated inputs `n, …, 2 n - 1`. -/
def toFormula : {d : ℕ} → AltOp → AltFormula n d → Formula Unbounded.signature (n + n)
  | 0, _, l => .input (if l.2 then Fin.castAdd n l.1 else Fin.natAdd n l.1)
  | _ + 1, .and, fs => .gate (.and fs.length) fun j => toFormula .or (fs.get j)
  | _ + 1, .or, fs => .gate (.or fs.length) fun j => toFormula .and (fs.get j)

/-- The positive inputs followed by the negated inputs. -/
def literals (x : BitString n) : BitString (n + n) :=
  Fin.append x fun i => !x i

private theorem decide_forall_get {α : Type*} (l : List α) (p : α → Bool) :
    decide (∀ j : Fin l.length, p (l.get j) = true) = l.all p := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.all_eq_true]
  exact ⟨fun h a ha => by obtain ⟨j, rfl⟩ := List.get_of_mem ha; exact h j,
    fun h j => h _ (List.get_mem l j)⟩

private theorem decide_exists_get {α : Type*} (l : List α) (p : α → Bool) :
    decide (∃ j : Fin l.length, p (l.get j) = true) = l.any p := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, List.any_eq_true]
  exact ⟨fun ⟨j, hj⟩ => ⟨_, List.get_mem l j, hj⟩,
    fun ⟨a, ha, hpa⟩ => by obtain ⟨j, rfl⟩ := List.get_of_mem ha; exact ⟨j, hpa⟩⟩

/-- Evaluating `toFormula op f` on the literal vector `literals x` agrees with `eval op f x`. -/
theorem eval_toFormula {d : ℕ} (op : AltOp) (f : AltFormula n d) (x : BitString n) :
    (toFormula op f).eval Unbounded.interpretation (literals x) = eval op f x := by
  induction d generalizing op with
  | zero =>
    obtain ⟨i, s⟩ := f
    cases s <;> simp only [toFormula, Bool.false_eq_true, ↓reduceIte, Formula.eval_input, literals,
      Fin.append_left, Fin.append_right, eval, Literal.eval] <;> cases x i <;> rfl
  | succ d ih =>
    cases op <;> simp only [toFormula, Formula.eval_gate, Unbounded.interpretation_and,
      Unbounded.interpretation_or, ih, eval]
    · exact decide_forall_get f fun g => eval .or g x
    · exact decide_exists_get f fun g => eval .and g x

/-- Translating an alternating formula to an unbounded fan-in formula preserves its gate count. -/
theorem size_toFormula {d : ℕ} (op : AltOp) (f : AltFormula n d) :
    (toFormula op f).size = size f := by
  induction d generalizing op with
  | zero => rfl
  | succ d ih =>
    cases op <;> simp only [toFormula, Formula.size_gate, ih, size] <;>
      rw [← List.sum_ofFn, List.ofFn_comp', List.ofFn_get] <;> omega

/-- An alternating formula of depth `d` translates to a formula of depth at most `d`. -/
@[circuit_bound]
theorem depth_toFormula_le {d : ℕ} (op : AltOp) (f : AltFormula n d) :
    (toFormula op f).depth ≤ d := by
  induction d generalizing op with
  | zero => exact Nat.zero_le _
  | succ d ih => cases op <;> circuit_bound [toFormula]

/-- An alternating formula of depth `d` translates to a formula of AND/OR depth at most `d`. -/
@[circuit_bound]
theorem depthWith_toFormula_le {d : ℕ} (op : AltOp) (f : AltFormula n d) :
    (toFormula op f).depthWith Unbounded.andOrCost ≤ d := by
  induction d generalizing op with
  | zero => exact Nat.zero_le _
  | succ d ih => cases op <;> circuit_bound [toFormula, Unbounded.andOrCost]

/-- The circuit computing the positive and the negated inputs, with one negation gate per
input. -/
def literalsCircuit (n : ℕ) : Circuit Unbounded.signature n (n + n) :=
  (Circuit.wiring _ id).append (Circuit.pi fun i => Circuit.oneGate .not fun _ => i)

/-- `literalsCircuit n` evaluates to the vector `literals x` of positive and negated inputs. -/
theorem eval_literalsCircuit (x : BitString n) :
    (literalsCircuit n).eval Unbounded.interpretation x = literals x := by
  rw [literalsCircuit, Circuit.eval_append, Circuit.eval_pi]
  rfl

/-- `literalsCircuit n` uses `n` gates (one negation per input). -/
theorem size_literalsCircuit (n : ℕ) : (literalsCircuit n).size = n := by
  simp [literalsCircuit]

/-- The circuit computing the positive and the negated inputs over the De Morgan basis, with one
negation gate per input. -/
def deMorganLiteralsCircuit (n : ℕ) : Circuit Boolean.signature n (n + n) :=
  (Circuit.wiring _ id).append (Circuit.pi fun i => Circuit.oneGate .not fun _ => i)

/-- `deMorganLiteralsCircuit n` evaluates to the vector `literals x` of positive and negated
inputs. -/
theorem eval_deMorganLiteralsCircuit (x : BitString n) :
    (deMorganLiteralsCircuit n).eval Boolean.interpretation x = literals x := by
  rw [deMorganLiteralsCircuit, Circuit.eval_append, Circuit.eval_pi]
  rfl

/-- `deMorganLiteralsCircuit n` uses `n` gates (one negation per input). -/
theorem size_deMorganLiteralsCircuit (n : ℕ) : (deMorganLiteralsCircuit n).size = n := by
  simp [deMorganLiteralsCircuit]

/-- `literalsCircuit n` has depth at most `1`. -/
@[circuit_bound]
theorem depth_literalsCircuit_le (n : ℕ) : (literalsCircuit n).depth ≤ 1 := by
  circuit_bound [literalsCircuit]

/-- Negations are free in the AND/OR depth, so the literals have AND/OR depth zero. -/
@[circuit_bound]
theorem depthWith_literalsCircuit (n : ℕ) :
    (literalsCircuit n).depthWith Unbounded.andOrCost = 0 :=
  Nat.eq_zero_of_le_zero (by circuit_bound [literalsCircuit, Unbounded.andOrCost])

/-- **Alternating formulas are circuits**: an alternating formula of depth `d` computing `f`
with root `op` is a circuit over the unbounded fan-in basis of AND/OR depth at most `d`, and of
depth at most `d + 1` counting negations, with at most `n` more gates, negating every input
first. -/
theorem exists_circuit {d : ℕ} (op : AltOp) (f : AltFormula n d) :
    ∃ c : Circuit Unbounded.signature n 1,
      c.Computes Unbounded.interpretation (single (eval op f)) ∧
        c.depthWith Unbounded.andOrCost ≤ d ∧ c.depth ≤ d + 1 ∧ c.size = size f + n := by
  refine ⟨(toFormula op f).toCircuit.comp (literalsCircuit n), fun x => funext fun _ => ?_,
    ?_, ?_, ?_⟩
  · rw [Circuit.eval_comp, eval_literalsCircuit, Formula.eval_toCircuit, eval_toFormula]; rfl
  · circuit_bound
  · circuit_bound
  · rw [Circuit.size_comp, size_literalsCircuit, Formula.size_toCircuit, size_toFormula,
      Nat.add_comm]

end AltFormula

end Cslib.Circuits.Boolean
