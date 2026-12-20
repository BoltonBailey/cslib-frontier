/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula

/-!
# Clean NNF De Morgan formulas for weighted-twig shrinkage

Internal constant-free negation-normal-form tree representation (`NnfFormula`, `ExtFormula`),
sibling-variable cleanliness (`IsClean`, `SibOK`), single-pass structural cleaner (`cleanExt`,
`cleanRestrict1`), and exact semantic/leaf-size conversions (`ofFormula`, `toFormula`) with
canonical `Cslib.Circuits.Formula signature n`, supporting the clean-room rational two-weight twig
potential `μ(F) = 7 * L(F) + 2 * tw(F)` (`Γ = 25 / 16`), after
[Paterson and Zwick, Section 2][PatersonZwick1993].

## Main definitions

* `Cslib.Circuits.Boolean.PatersonZwick.NnfFormula`,
  `Cslib.Circuits.Boolean.PatersonZwick.ExtFormula`: internal constant-free NNF trees and
  constant-extended trees.
* `Cslib.Circuits.Boolean.PatersonZwick.nnfDual`,
  `Cslib.Circuits.Boolean.PatersonZwick.extDual`: De Morgan duality involutions on NNF and
  extended formulas.
* `Cslib.Circuits.Boolean.PatersonZwick.SibOK`,
  `Cslib.Circuits.Boolean.PatersonZwick.IsClean`,
  `Cslib.Circuits.Boolean.PatersonZwick.IsCleanExt`: sibling-variable cleanliness predicates.
* `Cslib.Circuits.Boolean.PatersonZwick.CleanSpec`: soundness, size/support monotonicity, and
  cleanliness specification for formula cleaning.
* `Cslib.Circuits.Boolean.PatersonZwick.cleanExt`,
  `Cslib.Circuits.Boolean.PatersonZwick.cleanRestrict1`: single-pass structural cleaner and
  clean single-variable restriction.
* `Cslib.Circuits.Boolean.PatersonZwick.ofFormula`,
  `Cslib.Circuits.Boolean.PatersonZwick.toFormula`: conversions between canonical De Morgan
  formulas and `ExtFormula`.

## Main results

* `Cslib.Circuits.Boolean.PatersonZwick.cleanExt_spec`: soundness and cleanliness of `cleanExt`.
* `Cslib.Circuits.Boolean.PatersonZwick.cleanRestrict1_eval`,
  `Cslib.Circuits.Boolean.PatersonZwick.cleanRestrict1_clean`,
  `Cslib.Circuits.Boolean.PatersonZwick.cleanRestrict1_occurs`: semantics, cleanliness, and
  variable-occurrence monotonicity of `cleanRestrict1`.
* `Cslib.Circuits.Boolean.PatersonZwick.eval_ofFormula`,
  `Cslib.Circuits.Boolean.PatersonZwick.leafCount_ofFormula_le`,
  `Cslib.Circuits.Boolean.PatersonZwick.eval_toFormula`,
  `Cslib.Circuits.Boolean.PatersonZwick.leafSize_toFormula`: exact correspondence with canonical
  `Cslib.Circuits.Formula`.

## Implementation notes

Unlike the predicate `Cslib.Circuits.Formula.IsNNF`
(`CslibFrontier.Computability.Circuit.Boolean.NegationNormalForm`), `PatersonZwick` keeps a
two-layer syntax separating strictly constant-free `NnfFormula` (no constant constructor) from
top-level constants in `ExtFormula`. This guarantees `1 ≤ F.leafCount` (`nnfFormula_leafCount_pos`)
at every internal subtree by type structure throughout the single-pass sibling-variable cleaner and
the 2-, 3-, and 4-leaf weighted-twig case split without threading `IsConstFree` proof obligations.

Disjunction operations (`mkOr`, `fixOrCore`, `fixOr`) are proved sound by De Morgan duality
conjugation (`nnfDual`, `extDual`, `dualCl`) against the conjunction versions, avoiding duplicated
case analyses. Cleanliness (`IsClean`) is defined inductively with named sibling conditions
(`SibOK`), and cleaner soundness is packaged in the `Prop`-valued structure `CleanSpec`.

## References

* [M. S. Paterson and U. Zwick, *Shrinkage of de Morgan Formulae under
  Restriction*][PatersonZwick1993]
-/

public section

namespace Cslib.Circuits.Boolean.PatersonZwick

variable {n : Nat}

/-- Constant-free De Morgan formula in negation normal form (signed literals at leaves). -/
inductive NnfFormula (n : Nat) : Type where
  | var (i : Fin n) : NnfFormula n
  | nvar (i : Fin n) : NnfFormula n
  | and (l r : NnfFormula n) : NnfFormula n
  | or (l r : NnfFormula n) : NnfFormula n

/-- Evaluate a constant-free NNF De Morgan formula on `x : BitString n`. -/
@[expose] def NnfFormula.eval : NnfFormula n → BitString n → Bool
  | .var i, x => x i
  | .nvar i, x => !(x i)
  | .and l r, x => l.eval x && r.eval x
  | .or l r, x => l.eval x || r.eval x

/-- Number of literal leaves of a constant-free NNF De Morgan formula. -/
@[expose] def NnfFormula.leafCount : NnfFormula n → Nat
  | .var _ => 1
  | .nvar _ => 1
  | .and l r => l.leafCount + r.leafCount
  | .or l r => l.leafCount + r.leafCount

/-- Every `NnfFormula` has at least `1` syntactic leaf. -/
theorem nnfFormula_leafCount_pos : ∀ F : NnfFormula n, 1 ≤ F.leafCount
  | .var _ | .nvar _ => Nat.le_refl 1
  | .and l _ | .or l _ => Nat.le_trans (nnfFormula_leafCount_pos l) (Nat.le_add_right ..)

/-! ## Extended formulas, smart constructors and literal substitution -/

/-- A De Morgan formula possibly collapsed to a fixed Boolean value (which has `0` leaves). -/
inductive ExtFormula (n : Nat) : Type where
  | const (b : Bool) : ExtFormula n
  | core (F : NnfFormula n) : ExtFormula n

/-- Evaluate an extended formula at `x : BitString n`. -/
def ExtFormula.eval : ExtFormula n → BitString n → Bool
  | .const b, _ => b
  | .core F, x => F.eval x

@[simp] theorem ExtFormula.eval_const (b : Bool) (x : BitString n) :
    (ExtFormula.const b).eval x = b := by rfl

@[simp] theorem ExtFormula.eval_core_var (i : Fin n) (x : BitString n) :
    (ExtFormula.core (.var i)).eval x = x i := by rfl

@[simp] theorem ExtFormula.eval_core_nvar (i : Fin n) (x : BitString n) :
    (ExtFormula.core (.nvar i)).eval x = !(x i) := by rfl

@[simp] theorem ExtFormula.eval_core_and (l r : NnfFormula n) (x : BitString n) :
    (ExtFormula.core (.and l r)).eval x =
      ((ExtFormula.core l).eval x && (ExtFormula.core r).eval x) := by rfl

@[simp] theorem ExtFormula.eval_core_or (l r : NnfFormula n) (x : BitString n) :
    (ExtFormula.core (.or l r)).eval x =
      ((ExtFormula.core l).eval x || (ExtFormula.core r).eval x) := by rfl

/-- Leaf count of an extended formula (`0` on constants). -/
@[expose] def ExtFormula.leafCount : ExtFormula n → Nat
  | .const _ => 0
  | .core F => F.leafCount

/-- Does variable `i` occur (as a positive or negated literal) in `F`? -/
@[expose] def occurs (i : Fin n) : NnfFormula n → Bool
  | .var j => decide (j = i)
  | .nvar j => decide (j = i)
  | .and l r => occurs i l || occurs i r
  | .or l r => occurs i l || occurs i r

/-- Boolean check whether variable `i` occurs in `ExtFormula n`. -/
@[expose] def extOccurs (i : Fin n) : ExtFormula n → Bool
  | .const _ => false
  | .core F => occurs i F

/-- Variable support: every variable occurring in `E` lies in `V`. -/
@[expose] def SupportedOn (V : List (Fin n)) (E : ExtFormula n) : Prop :=
  ∀ u, extOccurs u E = true → u ∈ V

/-- Value-propagating conjunction (absorbs fixed bits). -/
@[expose] def mkAnd : ExtFormula n → ExtFormula n → ExtFormula n
  | .const false, _ => .const false
  | .const true, e => e
  | .core _, .const false => .const false
  | .core l, .const true => .core l
  | .core l, .core r => .core (.and l r)

/-- Value-propagating disjunction (absorbs fixed bits). -/
@[expose] def mkOr : ExtFormula n → ExtFormula n → ExtFormula n
  | .const true, _ => .const true
  | .const false, e => e
  | .core _, .const true => .const true
  | .core l, .const false => .core l
  | .core l, .core r => .core (.or l r)

/-- De Morgan dual of an NNF formula: swaps `.var ↔ .nvar` and `.and ↔ .or`. -/
@[expose] def nnfDual : NnfFormula n → NnfFormula n
  | .var i => .nvar i
  | .nvar i => .var i
  | .and l r => .or (nnfDual l) (nnfDual r)
  | .or l r => .and (nnfDual l) (nnfDual r)

/-- De Morgan dual of an extended formula: negates constants and dualizes cores. -/
@[expose] def extDual : ExtFormula n → ExtFormula n
  | .const b => .const (!b)
  | .core F => .core (nnfDual F)

@[scoped simp] theorem nnfDual_involutive (F : NnfFormula n) : nnfDual (nnfDual F) = F := by
  fun_induction nnfDual F <;> simp_all [nnfDual]

theorem extDual_involutive (E : ExtFormula n) : extDual (extDual E) = E := by
  cases E <;> simp [extDual]

private theorem eval_nnfDual (F : NnfFormula n) (x : BitString n) :
    (nnfDual F).eval x = !(F.eval x) := by
  fun_induction nnfDual F <;> simp_all [NnfFormula.eval]

private theorem eval_extDual (E : ExtFormula n) (x : BitString n) :
    (extDual E).eval x = !(E.eval x) := by
  cases E <;> simp [extDual, ExtFormula.eval, eval_nnfDual]

theorem leafCount_nnfDual (F : NnfFormula n) :
    (nnfDual F).leafCount = F.leafCount := by
  fun_induction nnfDual F <;> simp_all [NnfFormula.leafCount]

theorem leafCount_extDual (E : ExtFormula n) :
    (extDual E).leafCount = E.leafCount := by
  cases E <;> simp only [extDual, ExtFormula.leafCount, leafCount_nnfDual]

theorem occurs_nnfDual (i : Fin n) (F : NnfFormula n) :
    occurs i (nnfDual F) = occurs i F := by
  fun_induction nnfDual F <;> simp_all [occurs]

private theorem extOccurs_extDual (i : Fin n) (E : ExtFormula n) :
    extOccurs i (extDual E) = extOccurs i E := by
  cases E <;> simp only [extDual, extOccurs, occurs_nnfDual]

theorem mkOr_extDual (El Er : ExtFormula n) :
    mkOr (extDual El) (extDual Er) = extDual (mkAnd El Er) := by
  rcases El with (_ | _) | l <;> rcases Er with (_ | _) | r <;> rfl

private theorem mkAnd_extDual (El Er : ExtFormula n) :
    mkAnd (extDual El) (extDual Er) = extDual (mkOr El Er) := by
  rw [← extDual_involutive (mkAnd ..), ← mkOr_extDual, extDual_involutive, extDual_involutive]

private theorem mkAnd_eval (a b : ExtFormula n) (x : BitString n) :
    (mkAnd a b).eval x = (a.eval x && b.eval x) := by
  cases a with
  | const ca => cases ca <;> simp [mkAnd, ExtFormula.eval]
  | core _ => cases b with
    | const cb => cases cb <;> simp [mkAnd, ExtFormula.eval]
    | core _ => rfl

private theorem mkOr_eval (a b : ExtFormula n) (x : BitString n) :
    (mkOr a b).eval x = (a.eval x || b.eval x) := by
  simpa only [mkAnd_extDual, eval_extDual, Bool.not_not, Bool.not_and] using
    congrArg Bool.not (mkAnd_eval (extDual a) (extDual b) x)

theorem mkAnd_leafCount_le (a b : ExtFormula n) :
    (mkAnd a b).leafCount ≤ a.leafCount + b.leafCount := by
  cases a with
  | const ca => cases ca <;> simp [mkAnd, ExtFormula.leafCount]
  | core _ => cases b with
    | const cb => cases cb <;> simp [mkAnd, ExtFormula.leafCount]
    | core _ => exact Nat.le_refl _

theorem mkOr_leafCount_le (a b : ExtFormula n) :
    (mkOr a b).leafCount ≤ a.leafCount + b.leafCount := by
  rw [← extDual_involutive a, ← extDual_involutive b, mkOr_extDual]
  simpa only [leafCount_extDual] using mkAnd_leafCount_le (extDual a) (extDual b)

private theorem mkAnd_occurs (a b : ExtFormula n) (j : Fin n) :
    extOccurs j (mkAnd a b) = true → extOccurs j a = true ∨ extOccurs j b = true := by
  cases a with
  | const ca => cases ca <;> simp [mkAnd, extOccurs]
  | core _ => cases b with
    | const cb => cases cb <;> simp [mkAnd, extOccurs]
    | core _ => simp [mkAnd, extOccurs, occurs]

private theorem mkOr_occurs (a b : ExtFormula n) (j : Fin n) :
    extOccurs j (mkOr a b) = true → extOccurs j a = true ∨ extOccurs j b = true := by
  rw [← extDual_involutive a, ← extDual_involutive b, mkOr_extDual]
  simpa only [extOccurs_extDual] using mkAnd_occurs (extDual a) (extDual b) j

section Substitution

variable {m : Nat}

/-- A substitution target for one variable: a fixed bit or a (possibly negated) variable. -/
private inductive Lit (m : Nat) : Type where
  | const (b : Bool) : Lit m
  | pos (j : Fin m) : Lit m
  | neg (j : Fin m) : Lit m

/-- Evaluate a substitution literal `Lit m` at `w : BitString m`. -/
private def Lit.eval : Lit m → BitString m → Bool
  | .const b, _ => b
  | .pos j, w => w j
  | .neg j, w => !(w j)

/-- Complement a substitution literal `Lit m`. -/
private def Lit.negate : Lit m → Lit m
  | .const b => .const (!b)
  | .pos j => .neg j
  | .neg j => .pos j

/-- Embed a substitution literal into `ExtFormula m`. -/
private def Lit.toExt : Lit m → ExtFormula m
  | .const b => .const b
  | .pos j => .core (.var j)
  | .neg j => .core (.nvar j)

/-- Variable index of a substitution literal `Lit m`, or `none` on constants. -/
private def Lit.var? : Lit m → Option (Fin m)
  | .const _ => none
  | .pos j => some j
  | .neg j => some j

private theorem Lit.negate_eval (L : Lit m) (w : BitString m) :
    L.negate.eval w = !(L.eval w) := by
  cases L <;> simp [Lit.negate, Lit.eval]

private theorem Lit.toExt_eval (L : Lit m) (w : BitString m) :
    L.toExt.eval w = L.eval w := by
  cases L <;> simp [Lit.toExt, Lit.eval, ExtFormula.eval, NnfFormula.eval]

private theorem Lit.toExt_leafCount_le (L : Lit m) : L.toExt.leafCount ≤ 1 := by
  cases L <;> simp [Lit.toExt, ExtFormula.leafCount, NnfFormula.leafCount]

private theorem Lit.negate_var? (L : Lit m) : L.negate.var? = L.var? := by
  cases L <;> rfl

private theorem Lit.toExt_occurs (L : Lit m) (j : Fin m) :
    extOccurs j L.toExt = true → L.var? = some j := by
  cases L <;> simp [Lit.toExt, extOccurs, occurs, Lit.var?]

/-- Simultaneous literal substitution `x_u ↦ σ u` with fixed-value propagation. -/
private def substF (σ : Fin n → Lit m) : NnfFormula n → ExtFormula m
  | .var u => (σ u).toExt
  | .nvar u => (σ u).negate.toExt
  | .and l r => mkAnd (substF σ l) (substF σ r)
  | .or l r => mkOr (substF σ l) (substF σ r)

private theorem substF_eval (σ : Fin n → Lit m) (F : NnfFormula n) (w : BitString m) :
    (substF σ F).eval w = F.eval (fun u => (σ u).eval w) := by
  fun_induction substF σ F <;>
    simp_all [NnfFormula.eval, Lit.toExt_eval, Lit.negate_eval, mkAnd_eval, mkOr_eval]

private theorem substF_leafCount_le (σ : Fin n → Lit m) (F : NnfFormula n) :
    (substF σ F).leafCount ≤ F.leafCount := by
  fun_induction substF σ F with
  | case1 | case2 => exact Lit.toExt_leafCount_le _
  | case3 _ _ ihl ihr => exact (mkAnd_leafCount_le _ _).trans (Nat.add_le_add ihl ihr)
  | case4 _ _ ihl ihr => exact (mkOr_leafCount_le _ _).trans (Nat.add_le_add ihl ihr)

private theorem substF_occurs (σ : Fin n → Lit m) (F : NnfFormula n) (j : Fin m) :
    extOccurs j (substF σ F) = true → ∃ u, occurs u F = true ∧ (σ u).var? = some j := by
  fun_induction substF σ F with
  | case1 u => exact fun h => ⟨u, by simp [occurs], Lit.toExt_occurs _ _ h⟩
  | case2 u => exact fun h => ⟨u, by simp [occurs], Lit.negate_var? _ ▸ Lit.toExt_occurs _ _ h⟩
  | case3 l r ihl ihr | case4 l r ihl ihr =>
    intro h
    rcases (by first | exact mkAnd_occurs _ _ _ h | exact mkOr_occurs _ _ _ h) with hl | hr
    · exact (ihl hl).imp fun u ⟨hu, hv⟩ => ⟨by simp [occurs, hu], hv⟩
    · exact (ihr hr).imp fun u ⟨hu, hv⟩ => ⟨by simp [occurs, hu], hv⟩

end Substitution

/-! ## Single-variable restrictions `x_i := b` -/

/-- Single-variable restriction substitution fixing `u = i` to `b`. -/
private def restrictLit (i : Fin n) (b : Bool) (u : Fin n) : Lit n :=
  if u = i then .const b else .pos u

/-- Restriction `F|_{x_i = b}` with fixed-value propagation. -/
def restrict1 (i : Fin n) (b : Bool) (F : NnfFormula n) : ExtFormula n :=
  substF (restrictLit i b) F

private theorem restrictLit_eval (i : Fin n) (b : Bool) (x : BitString n) :
    (fun u => (restrictLit i b u).eval x) = Function.update x i b := by
  funext u
  by_cases hu : u = i <;> simp [restrictLit, Lit.eval, hu]

private theorem restrict1_eval (i : Fin n) (b : Bool) (F : NnfFormula n) (x : BitString n) :
    (restrict1 i b F).eval x = F.eval (Function.update x i b) := by
  simp [restrict1, substF_eval, restrictLit_eval]

theorem restrict1_leafCount_le (i : Fin n) (b : Bool) (F : NnfFormula n) :
    (restrict1 i b F).leafCount ≤ F.leafCount :=
  substF_leafCount_le _ F

private theorem restrict1_occurs (i : Fin n) (b : Bool) (F : NnfFormula n) (j : Fin n) :
    extOccurs j (restrict1 i b F) = true → j ≠ i ∧ occurs j F = true := by
  intro h
  obtain ⟨u, hu, hv⟩ := substF_occurs _ F j h
  by_cases hui : u = i <;> simp_all [restrictLit, Lit.var?]

theorem restrict1_and (i : Fin n) (b : Bool) (l r : NnfFormula n) :
    restrict1 i b (.and l r) = mkAnd (restrict1 i b l) (restrict1 i b r) := by rfl

theorem restrict1_or (i : Fin n) (b : Bool) (l r : NnfFormula n) :
    restrict1 i b (.or l r) = mkOr (restrict1 i b l) (restrict1 i b r) := by rfl

theorem restrict1_of_not_occurs (i : Fin n) (b : Bool) :
    ∀ F : NnfFormula n, occurs i F = false → restrict1 i b F = .core F := by
  intro F
  fun_induction occurs i F with
  | case1 u | case2 u =>
    intro h
    simp [restrict1, substF, restrictLit, of_decide_eq_false h, Lit.toExt, Lit.negate]
  | case3 l r ihl ihr | case4 l r ihl ihr =>
    intro h
    simp only [Bool.or_eq_false_iff] at h
    simp [restrict1_and, restrict1_or, ihl h.1, ihr h.2, mkAnd, mkOr]

@[scoped simp] theorem restrict1_var_self (i : Fin n) (b : Bool) :
    restrict1 i b (.var i : NnfFormula n) = .const b := by
  simp [restrict1, substF, restrictLit, Lit.toExt]

@[scoped simp] theorem restrict1_nvar_self (i : Fin n) (b : Bool) :
    restrict1 i b (.nvar i : NnfFormula n) = .const (!b) := by
  simp [restrict1, substF, restrictLit, Lit.toExt, Lit.negate]

private theorem restrict1_nnfDual (i : Fin n) (b : Bool) (F : NnfFormula n) :
    restrict1 i b (nnfDual F) = extDual (restrict1 i b F) := by
  fun_induction nnfDual F with
  | case1 j | case2 j =>
    by_cases h : j = i
    · subst h
      simp [extDual]
    · rw [restrict1_of_not_occurs _ _ _ (by simp [occurs, h]),
        restrict1_of_not_occurs _ _ _ (by simp [occurs, h])]
      rfl
  | case3 _ _ ihl ihr | case4 _ _ ihl ihr =>
    simp [restrict1_and, restrict1_or, mkOr_extDual, mkAnd_extDual, ihl, ihr]

/-! ## Sibling-variable cleanliness and the single-pass structural-fuel cleaner -/

/-- `leafSat? F = some (a, v)` iff `F` is a literal on variable `a` that is true exactly when
`x a = v`. -/
@[expose] def leafSat? : NnfFormula n → Option (Fin n × Bool)
  | .var a => some (a, true)
  | .nvar a => some (a, false)
  | .and _ _ => none
  | .or _ _ => none

/-- The variable of a literal leaf (or `none` for gates). -/
@[expose] def leafVar? : NnfFormula n → Option (Fin n)
  | .var a => some a
  | .nvar a => some a
  | .and _ _ => none
  | .or _ _ => none

theorem leafSat?_some {F : NnfFormula n} {a : Fin n} {v : Bool}
    (h : leafSat? F = some (a, v)) : (F = .var a ∧ v = true) ∨ (F = .nvar a ∧ v = false) := by
  cases F <;> simp_all [leafSat?]

theorem leafVar?_some {F : NnfFormula n} {a : Fin n}
    (h : leafVar? F = some a) : F = .var a ∨ F = .nvar a := by
  cases F <;> simp_all [leafVar?]

theorem leafVar?_of_leafSat? {F : NnfFormula n} {a : Fin n} {v : Bool}
    (h : leafSat? F = some (a, v)) : leafVar? F = some a := by
  rcases leafSat?_some h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

/-- Every literal leaf with variable `a` has a unique satisfying polarity. -/
theorem exists_leafSat?_of_leafVar? {F : NnfFormula n} {a : Fin n} (h : leafVar? F = some a) :
    ∃ v, leafSat? F = some (a, v) := by
  rcases leafVar?_some h with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

private theorem leafSat?_eval {F : NnfFormula n} {a : Fin n} {v : Bool}
    (h : leafSat? F = some (a, v)) (x : BitString n) : F.eval x = true ↔ x a = v := by
  rcases leafSat?_some h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [NnfFormula.eval]

theorem leafVar?_occurs {F : NnfFormula n} {a : Fin n} (h : leafVar? F = some a)
    (c : Fin n) : occurs c F = decide (a = c) := by
  rcases leafVar?_some h with rfl | rfl <;> simp [occurs]

theorem leafVar?_nnfDual (F : NnfFormula n) :
    leafVar? (nnfDual F) = leafVar? F := by
  cases F <;> rfl

theorem leafSat?_nnfDual (F : NnfFormula n) :
    leafSat? (nnfDual F) = (leafSat? F).map fun p => (p.1, !p.2) := by
  cases F <;> rfl

/-- Sibling condition: a literal child's variable never occurs in its sibling subtree. -/
structure SibOK (l r : NnfFormula n) : Prop where
  /-- If `l` is a literal on variable `a`, then `a` does not occur in `r`. -/
  left_not_occurs : ∀ a, leafVar? l = some a → occurs a r = false
  /-- If `r` is a literal on variable `a`, then `a` does not occur in `l`. -/
  right_not_occurs : ∀ a, leafVar? r = some a → occurs a l = false

private theorem SibOK.symm {l r : NnfFormula n} (h : SibOK l r) : SibOK r l :=
  ⟨h.right_not_occurs, h.left_not_occurs⟩

theorem SibOK.nnfDual {l r : NnfFormula n} (h : SibOK l r) : SibOK (nnfDual l) (nnfDual r) where
  left_not_occurs a ha := by
    simpa only [occurs_nnfDual] using h.left_not_occurs a (by rwa [leafVar?_nnfDual] at ha)
  right_not_occurs a ha := by
    simpa only [occurs_nnfDual] using h.right_not_occurs a (by rwa [leafVar?_nnfDual] at ha)

/-- Recursive sibling-variable cleanliness: at every binary gate, a literal child's variable does
not occur in its sibling subtree. -/
inductive IsClean : NnfFormula n → Prop where
  | var (i : Fin n) : IsClean (.var i)
  | nvar (i : Fin n) : IsClean (.nvar i)
  | and {l r : NnfFormula n} (left : IsClean l) (right : IsClean r) (sibOK : SibOK l r) :
      IsClean (.and l r)
  | or {l r : NnfFormula n} (left : IsClean l) (right : IsClean r) (sibOK : SibOK l r) :
      IsClean (.or l r)

/-- Cleanliness predicate lifted to `ExtFormula n` (`True` on constants). -/
@[expose] def IsCleanExt : ExtFormula n → Prop
  | .const _ => True
  | .core F => IsClean F

theorem isClean_of_leafVar? {F : NnfFormula n} {a : Fin n} (h : leafVar? F = some a) :
    IsClean F := by
  rcases leafVar?_some h with rfl | rfl <;> constructor

private theorem IsClean.nnfDual {F : NnfFormula n} (h : IsClean F) : IsClean (nnfDual F) := by
  induction h with
  | var i => exact .nvar i
  | nvar i => exact .var i
  | and _ _ hsib ihl ihr => exact .or ihl ihr hsib.nnfDual
  | or _ _ hsib ihl ihr => exact .and ihl ihr hsib.nnfDual

theorem isClean_nnfDual (F : NnfFormula n) : IsClean (nnfDual F) ↔ IsClean F :=
  ⟨fun h => nnfDual_involutive F ▸ h.nnfDual, IsClean.nnfDual⟩

private theorem isCleanExt_extDual (E : ExtFormula n) :
    IsCleanExt (extDual E) ↔ IsCleanExt E := by
  cases E <;> simp only [extDual, IsCleanExt, isClean_nnfDual]

/-- `E'` is a semantically equivalent, no larger, variable-monotone refinement of `E`. -/
private structure Refines (E E' : ExtFormula n) : Prop where
  /-- `E'` evaluates identically to `E` on all inputs. -/
  eval_eq : ∀ x, E'.eval x = E.eval x
  /-- `E'` has no more leaves than `E`. -/
  leafCount_le : E'.leafCount ≤ E.leafCount
  /-- Every variable occurring in `E'` already occurred in `E`. -/
  occurs_subset : ∀ j, extOccurs j E' = true → extOccurs j E = true

/-- `E'` is a clean, semantically equivalent, non-expanding, support-monotone refinement of `E`. -/
structure CleanSpec (E E' : ExtFormula n) : Prop where
  /-- `E'` evaluates identically to `E` on all inputs. -/
  eval_eq : ∀ x, E'.eval x = E.eval x
  /-- `E'` has no more leaves than `E`. -/
  leafCount_le : E'.leafCount ≤ E.leafCount
  /-- Every variable occurring in `E'` already occurred in `E`. -/
  occurs_subset : ∀ j, extOccurs j E' = true → extOccurs j E = true
  /-- `E'` satisfies `IsCleanExt`. -/
  clean : IsCleanExt E'

private theorem Refines.refl (E : ExtFormula n) : Refines E E :=
  ⟨fun _ => rfl, Nat.le_refl _, fun _ h => h⟩

private theorem Refines.trans {A B C : ExtFormula n}
    (h1 : Refines A B) (h2 : Refines B C) : Refines A C where
  eval_eq x := (h2.eval_eq x).trans (h1.eval_eq x)
  leafCount_le := h2.leafCount_le.trans h1.leafCount_le
  occurs_subset j hj := h1.occurs_subset j (h2.occurs_subset j hj)

private theorem Refines.extDual {E E' : ExtFormula n} (h : Refines E E') :
    Refines (extDual E) (extDual E') where
  eval_eq x := by rw [eval_extDual, eval_extDual, h.eval_eq x]
  leafCount_le := by simpa only [leafCount_extDual] using h.leafCount_le
  occurs_subset j hj := by
    simpa only [extOccurs_extDual] using h.occurs_subset j (by rwa [extOccurs_extDual] at hj)

private theorem CleanSpec.toRefines {E E' : ExtFormula n} (h : CleanSpec E E') :
    Refines E E' :=
  ⟨h.eval_eq, h.leafCount_le, h.occurs_subset⟩

private theorem CleanSpec.ofRefines {E E' : ExtFormula n} (h : Refines E E')
    (hclean : IsCleanExt E') : CleanSpec E E' :=
  ⟨h.eval_eq, h.leafCount_le, h.occurs_subset, hclean⟩

private theorem CleanSpec.extDual {E E' : ExtFormula n} (h : CleanSpec E E') :
    CleanSpec (extDual E) (extDual E') :=
  CleanSpec.ofRefines h.toRefines.extDual ((isCleanExt_extDual E').2 h.clean)

/-- Apply a cleaner to the core part of an extended formula. -/
@[expose] def extApply (cl : NnfFormula n → ExtFormula n) : ExtFormula n → ExtFormula n
  | .const b => .const b
  | .core G => cl G

private theorem extApply_spec (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → CleanSpec (.core G) (cl G))
    (E : ExtFormula n) (hE : E.leafCount ≤ f) : CleanSpec E (extApply cl E) := by
  cases E with
  | const b => exact CleanSpec.ofRefines (Refines.refl _) trivial
  | core G => exact hcl G hE

/-- Fix a conjunction of two cleaned children (restricting a literal's variable in its sibling). -/
@[expose] def fixAndCore (cl : NnfFormula n → ExtFormula n)
    (l r : NnfFormula n) : ExtFormula n :=
  match leafSat? l with
  | some (a, v) =>
    if occurs a r then mkAnd (.core l) (extApply cl (restrict1 a v r)) else .core (.and l r)
  | none =>
    match leafSat? r with
    | some (a, v) =>
      if occurs a l then mkAnd (extApply cl (restrict1 a v l)) (.core r) else .core (.and l r)
    | none => .core (.and l r)

/-- Fix a disjunction of two cleaned children. -/
@[expose] def fixOrCore (cl : NnfFormula n → ExtFormula n)
    (l r : NnfFormula n) : ExtFormula n :=
  match leafSat? l with
  | some (a, v) =>
    if occurs a r then mkOr (.core l) (extApply cl (restrict1 a (!v) r)) else .core (.or l r)
  | none =>
    match leafSat? r with
    | some (a, v) =>
      if occurs a l then mkOr (extApply cl (restrict1 a (!v) l)) (.core r) else .core (.or l r)
    | none => .core (.or l r)

/-- Clean conjunction combiner on `ExtFormula n`. -/
@[expose] def fixAnd (cl : NnfFormula n → ExtFormula n) :
    ExtFormula n → ExtFormula n → ExtFormula n
  | .core l, .core r => fixAndCore cl l r
  | .const b, er => mkAnd (.const b) er
  | .core l, .const b => mkAnd (.core l) (.const b)

/-- Clean disjunction combiner on `ExtFormula n`. -/
@[expose] def fixOr (cl : NnfFormula n → ExtFormula n) :
    ExtFormula n → ExtFormula n → ExtFormula n
  | .core l, .core r => fixOrCore cl l r
  | .const b, er => mkOr (.const b) er
  | .core l, .const b => mkOr (.core l) (.const b)

/-- Single-pass structural-fuel cleaner (fuel `≥ leafCount` suffices). -/
@[expose] def cleanFuel : Nat → NnfFormula n → ExtFormula n
  | 0, F => .core F
  | _ + 1, .var i => .core (.var i)
  | _ + 1, .nvar i => .core (.nvar i)
  | f + 1, .and l r => fixAnd (cleanFuel f) (cleanFuel f l) (cleanFuel f r)
  | f + 1, .or l r => fixOr (cleanFuel f) (cleanFuel f l) (cleanFuel f r)

/-- Conjugate a core cleaner by De Morgan duality. -/
@[expose] def dualCl (cl : NnfFormula n → ExtFormula n) (G : NnfFormula n) :
    ExtFormula n :=
  extDual (cl (nnfDual G))

private theorem extApply_dualCl (cl : NnfFormula n → ExtFormula n) (E : ExtFormula n) :
    extApply (dualCl cl) (extDual E) = extDual (extApply cl E) := by
  cases E <;> simp [extApply, dualCl, extDual]

theorem fixOrCore_eq_extDual_fixAndCore (cl : NnfFormula n → ExtFormula n)
    (l r : NnfFormula n) :
    fixOrCore cl l r = extDual (fixAndCore (dualCl cl) (nnfDual l) (nnfDual r)) := by
  have hmk (a b : ExtFormula n) : mkOr a b = extDual (mkAnd (extDual a) (extDual b)) := by
    rw [mkAnd_extDual, extDual_involutive]
  simp only [fixOrCore, fixAndCore, leafSat?_nnfDual, occurs_nnfDual]
  cases leafSat? l <;> [cases leafSat? r; skip] <;>
    simp only [Option.map_some, Option.map_none] <;>
    try split
  all_goals first
    | (rw [restrict1_nnfDual, extApply_dualCl, hmk]
       rfl)
    | simp [extDual, nnfDual]

theorem fixOr_eq_extDual_fixAnd (cl : NnfFormula n → ExtFormula n)
    (el er : ExtFormula n) :
    fixOr cl el er = extDual (fixAnd (dualCl cl) (extDual el) (extDual er)) := by
  rcases el with (_ | _) | l <;> rcases er with (_ | _) | r
  all_goals first
    | exact fixOrCore_eq_extDual_fixAndCore cl l r
    | simp [fixOr, fixAnd, mkOr, mkAnd, extDual]

private theorem dualCl_eq_of_comm {cl : NnfFormula n → ExtFormula n}
    (hcl : ∀ G, cl (nnfDual G) = extDual (cl G)) : dualCl cl = cl := by
  funext G
  rw [dualCl, hcl, extDual_involutive]

private theorem fixOr_extDual {cl : NnfFormula n → ExtFormula n}
    (hcl : ∀ G, cl (nnfDual G) = extDual (cl G)) (el er : ExtFormula n) :
    fixOr cl (extDual el) (extDual er) = extDual (fixAnd cl el er) := by
  rw [fixOr_eq_extDual_fixAnd, dualCl_eq_of_comm hcl, extDual_involutive, extDual_involutive]

private theorem fixAnd_extDual {cl : NnfFormula n → ExtFormula n}
    (hcl : ∀ G, cl (nnfDual G) = extDual (cl G)) (el er : ExtFormula n) :
    fixAnd cl (extDual el) (extDual er) = extDual (fixOr cl el er) := by
  rw [← extDual_involutive (fixAnd cl ..), ← fixOr_extDual hcl,
    extDual_involutive, extDual_involutive]

private theorem cleanFuel_nnfDual (f : Nat) (F : NnfFormula n) :
    cleanFuel f (nnfDual F) = extDual (cleanFuel f F) := by
  induction f generalizing F with
  | zero => rfl
  | succ f ih =>
    cases F with
    | var _ | nvar _ => rfl
    | and l r | or l r =>
      simp only [nnfDual, cleanFuel, ih]
      first | exact fixOr_extDual ih _ _ | exact fixAnd_extDual ih _ _

private theorem and_lit_update {l : NnfFormula n} {a : Fin n} {v : Bool}
    (hl : leafSat? l = some (a, v)) (g : BitString n → Bool) (x : BitString n) :
    (l.eval x && g (Function.update x a v)) = (l.eval x && g x) := by
  cases hx : l.eval x with
  | false => rfl
  | true => rw [← (leafSat?_eval hl x).mp hx, Function.update_eq_self]

/-- If the left literal's variable is absent from `r`, the conjunction/disjunction is clean. -/
theorem sibOK_of_litL_not_occurs {l r : NnfFormula n} {a : Fin n}
    (hl : leafVar? l = some a) (hocc : occurs a r = false) : SibOK l r where
  left_not_occurs a' ha' := by
    cases hl.symm.trans ha'
    exact hocc
  right_not_occurs c hc := by
    have hca : a ≠ c := fun h => by
      have := leafVar?_occurs hc c
      simp_all
    simp [leafVar?_occurs hl, hca]

theorem sibOK_of_litR_not_occurs {l r : NnfFormula n} {a : Fin n}
    (hlnone : leafVar? l = none) (hr : leafVar? r = some a) (hocc : occurs a l = false) :
    SibOK l r where
  left_not_occurs _ ha := by simp [hlnone] at ha
  right_not_occurs _ ha := by
    cases hr.symm.trans ha
    exact hocc

private theorem sibOK_of_none {l r : NnfFormula n}
    (hl : leafVar? l = none) (hr : leafVar? r = none) : SibOK l r :=
  ⟨fun _ ha => by simp [hl] at ha, fun _ ha => by simp [hr] at ha⟩

private theorem isCleanExt_mkAnd_lit (isLeft : Bool) {lit : NnfFormula n} {a : Fin n}
    (hlit : leafVar? lit = some a)
    (S : ExtFormula n) (hS : IsCleanExt S) (hno : ∀ j, extOccurs j S = true → j ≠ a) :
    IsCleanExt (if isLeft then mkAnd (.core lit) S else mkAnd S (.core lit)) := by
  cases S with
  | const c => cases isLeft <;> cases c <;> simp [mkAnd, IsCleanExt, isClean_of_leafVar? hlit]
  | core G =>
    have hsib := sibOK_of_litL_not_occurs hlit (Bool.eq_false_iff.mpr fun h => hno a h rfl)
    cases isLeft
    · exact .and hS (isClean_of_leafVar? hlit) hsib.symm
    · exact .and (isClean_of_leafVar? hlit) hS hsib

theorem leafVar?_eq_none_of_leafSat? {F : NnfFormula n} (h : leafSat? F = none) :
    leafVar? F = none := by
  cases F <;> simp_all [leafSat?, leafVar?]

private theorem cleanSpec_mkAnd_lit_restrict (isLeft : Bool)
    (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → CleanSpec (.core G) (cl G))
    {lit sib : NnfFormula n} {a : Fin n} {v : Bool}
    (hsl : leafSat? lit = some (a, v)) (hsibf : sib.leafCount ≤ f) :
    CleanSpec (.core (if isLeft then .and lit sib else .and sib lit))
      (if isLeft then mkAnd (.core lit) (extApply cl (restrict1 a v sib))
       else mkAnd (extApply cl (restrict1 a v sib)) (.core lit)) := by
  have hR := extApply_spec cl f hcl (restrict1 a v sib)
    ((restrict1_leafCount_le a v sib).trans hsibf)
  refine ⟨fun x => ?_, ?_, fun j hj => ?_,
    isCleanExt_mkAnd_lit isLeft (leafVar?_of_leafSat? hsl) _ hR.clean
      fun j hj => (restrict1_occurs a v sib j (hR.occurs_subset j hj)).1⟩
  · cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [mkAnd_eval, hR.eval_eq, restrict1_eval]
    · simp only [ExtFormula.eval, NnfFormula.eval]
      rw [Bool.and_comm, and_lit_update hsl sib.eval x, Bool.and_comm]
    · exact and_lit_update hsl sib.eval x
  · have hRl := hR.leafCount_le.trans (restrict1_leafCount_le a v sib)
    cases isLeft
    · exact (mkAnd_leafCount_le _ _).trans (Nat.add_le_add_right hRl _)
    · exact (mkAnd_leafCount_le _ _).trans (Nat.add_le_add_left hRl _)
  · cases isLeft <;>
      simp only [Bool.false_eq_true, ↓reduceIte, extOccurs, occurs, Bool.or_eq_true] at hj ⊢
    · exact (mkAnd_occurs _ _ _ hj).imp
        (fun h => (restrict1_occurs a v sib j (hR.occurs_subset j h)).2) id
    · exact (mkAnd_occurs _ _ _ hj).imp
        id (fun h => (restrict1_occurs a v sib j (hR.occurs_subset j h)).2)

private theorem fixAndCore_spec (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → CleanSpec (.core G) (cl G))
    (l r : NnfFormula n) (hlc : IsClean l) (hrc : IsClean r)
    (hlf : l.leafCount ≤ f) (hrf : r.leafCount ≤ f) :
    CleanSpec (.core (.and l r)) (fixAndCore cl l r) := by
  have hrefl (hsib : SibOK l r) : CleanSpec (.core (.and l r)) (.core (.and l r)) :=
    CleanSpec.ofRefines (Refines.refl _) (.and hlc hrc hsib)
  unfold fixAndCore
  split
  · rename_i a v hsl
    cases hocc : occurs a r with
    | true => simpa only [↓reduceIte] using cleanSpec_mkAnd_lit_restrict true cl f hcl hsl hrf
    | false => exact hrefl (sibOK_of_litL_not_occurs (leafVar?_of_leafSat? hsl) hocc)
  · rename_i hsl
    have hlnone := leafVar?_eq_none_of_leafSat? hsl
    split
    · rename_i a v hsr
      cases hocc : occurs a l with
      | true =>
        simpa only [Bool.false_eq_true, ↓reduceIte] using
          cleanSpec_mkAnd_lit_restrict false cl f hcl hsr hlf
      | false => exact hrefl (sibOK_of_litR_not_occurs hlnone (leafVar?_of_leafSat? hsr) hocc)
    · rename_i hsr
      exact hrefl (sibOK_of_none hlnone (leafVar?_eq_none_of_leafSat? hsr))

private theorem refines_mkAnd {l r : NnfFormula n} {el er : ExtFormula n}
    (hl : Refines (.core l) el) (hr : Refines (.core r) er) :
    Refines (.core (.and l r)) (mkAnd el er) where
  eval_eq x := by
    rw [mkAnd_eval, hl.eval_eq x, hr.eval_eq x]
    rfl
  leafCount_le := (mkAnd_leafCount_le el er).trans (Nat.add_le_add hl.leafCount_le hr.leafCount_le)
  occurs_subset j hj := by
    simpa only [extOccurs, occurs, Bool.or_eq_true] using
      (mkAnd_occurs _ _ _ hj).imp (hl.occurs_subset j) (hr.occurs_subset j)

private theorem fixAnd_spec (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → CleanSpec (.core G) (cl G))
    (l r : NnfFormula n) (hlf : l.leafCount ≤ f) (hrf : r.leafCount ≤ f)
    (el er : ExtFormula n) (hel : CleanSpec (.core l) el) (her : CleanSpec (.core r) er) :
    CleanSpec (.core (.and l r)) (fixAnd cl el er) := by
  have hm := refines_mkAnd hel.toRefines her.toRefines
  cases el with
  | const b => cases b <;> exact CleanSpec.ofRefines hm (by first | trivial | exact her.clean)
  | core l' =>
    cases er with
    | const b => cases b <;> exact CleanSpec.ofRefines hm (by first | trivial | exact hel.clean)
    | core r' =>
      have hspec := fixAndCore_spec cl f hcl l' r' hel.clean her.clean
        (hel.leafCount_le.trans hlf) (her.leafCount_le.trans hrf)
      exact CleanSpec.ofRefines (hm.trans hspec.toRefines) hspec.clean

private theorem fixOr_spec (cl : NnfFormula n → ExtFormula n) (f : Nat)
    (hcl : ∀ G : NnfFormula n, G.leafCount ≤ f → CleanSpec (.core G) (cl G))
    (l r : NnfFormula n) (hlf : l.leafCount ≤ f) (hrf : r.leafCount ≤ f)
    (el er : ExtFormula n) (hel : CleanSpec (.core l) el) (her : CleanSpec (.core r) er) :
    CleanSpec (.core (.or l r)) (fixOr cl el er) := by
  have hcl' : ∀ G : NnfFormula n, G.leafCount ≤ f → CleanSpec (.core G) (dualCl cl G) :=
    fun G hG => by
      have h1 := (hcl (nnfDual G) (by rwa [leafCount_nnfDual])).extDual
      rwa [show extDual (.core (nnfDual G)) = .core G by simp [extDual]] at h1
  have h := (fixAnd_spec (dualCl cl) f hcl' (nnfDual l) (nnfDual r)
    (by rwa [leafCount_nnfDual]) (by rwa [leafCount_nnfDual]) (extDual el) (extDual er)
    hel.extDual her.extDual).extDual
  rw [fixOr_eq_extDual_fixAnd]
  rwa [show extDual (.core (.and (nnfDual l) (nnfDual r))) = .core (.or l r) by
    simp [extDual, nnfDual]] at h

/-- The single-pass cleaner is sound: same semantics, no more leaves, no new variables, clean. -/
private theorem cleanFuel_spec :
    ∀ (f : Nat) (G : NnfFormula n), G.leafCount ≤ f → CleanSpec (.core G) (cleanFuel f G)
  | 0, G, hG => absurd (nnfFormula_leafCount_pos G) (by omega)
  | _ + 1, .var i, _ => CleanSpec.ofRefines (Refines.refl _) (.var i)
  | _ + 1, .nvar i, _ => CleanSpec.ofRefines (Refines.refl _) (.nvar i)
  | f + 1, .and l r, hG | f + 1, .or l r, hG => by
    have := nnfFormula_leafCount_pos l
    have := nnfFormula_leafCount_pos r
    simp only [NnfFormula.leafCount] at hG
    first
    | exact fixAnd_spec (cleanFuel f) f (cleanFuel_spec f) l r (by omega) (by omega) _ _
        (cleanFuel_spec f l (by omega)) (cleanFuel_spec f r (by omega))
    | exact fixOr_spec (cleanFuel f) f (cleanFuel_spec f) l r (by omega) (by omega) _ _
        (cleanFuel_spec f l (by omega)) (cleanFuel_spec f r (by omega))

/-- Cleaning with sufficient structural fuel does not increase leaf count. -/
theorem cleanFuel_leafCount_le (f : Nat) (G : NnfFormula n) (hf : G.leafCount ≤ f) :
    (cleanFuel f G).leafCount ≤ G.leafCount :=
  (cleanFuel_spec f G hf).leafCount_le

/-- Clean an extended formula (fuel = its own leaf count). -/
@[expose] def cleanExt : ExtFormula n → ExtFormula n
  | .const b => .const b
  | .core G => cleanFuel G.leafCount G

theorem cleanExt_extDual (E : ExtFormula n) :
    cleanExt (extDual E) = extDual (cleanExt E) := by
  cases E <;> simp only [extDual, cleanExt, leafCount_nnfDual, cleanFuel_nnfDual]

/-- Soundness of `cleanExt`: equivalence, non-increasing leaves/support, and cleanliness. -/
theorem cleanExt_spec (E : ExtFormula n) : CleanSpec E (cleanExt E) := by
  cases E with
  | const b => exact CleanSpec.ofRefines (Refines.refl _) trivial
  | core G => exact cleanFuel_spec G.leafCount G (Nat.le_refl _)

/-- Restriction lifted to extended formulas. -/
@[expose] def restrictExt (i : Fin n) (b : Bool) : ExtFormula n → ExtFormula n
  | .const c => .const c
  | .core G => restrict1 i b G

/-- Restrict `x_i := b`, then clean (the Subbotovskaya restriction step). -/
@[expose] def cleanRestrict1 (i : Fin n) (b : Bool) (E : ExtFormula n) : ExtFormula n :=
  cleanExt (restrictExt i b E)

theorem cleanRestrict1_extDual (i : Fin n) (b : Bool) (E : ExtFormula n) :
    cleanRestrict1 i b (extDual E) = extDual (cleanRestrict1 i b E) := by
  cases E with
  | const _ => rfl
  | core G =>
    change cleanExt (restrict1 i b (nnfDual G)) = extDual (cleanExt (restrict1 i b G))
    rw [restrict1_nnfDual, cleanExt_extDual]

private theorem restrictExt_eval (i : Fin n) (b : Bool) (E : ExtFormula n) (x : BitString n) :
    (restrictExt i b E).eval x = E.eval (Function.update x i b) := by
  cases E with
  | const _ => rfl
  | core G => exact restrict1_eval i b G x

theorem restrictExt_leafCount_le (i : Fin n) (b : Bool) (E : ExtFormula n) :
    (restrictExt i b E).leafCount ≤ E.leafCount := by
  cases E with
  | const _ => exact Nat.le_refl 0
  | core G => exact restrict1_leafCount_le i b G

private theorem restrictExt_occurs (i : Fin n) (b : Bool) (E : ExtFormula n) (j : Fin n) :
    extOccurs j (restrictExt i b E) = true → j ≠ i ∧ extOccurs j E = true := by
  cases E with
  | const _ => simp [restrictExt, extOccurs]
  | core G => exact restrict1_occurs i b G j

/-- Semantics of `cleanRestrict1`: matches updating bit `i` of the input to `b`. -/
theorem cleanRestrict1_eval (i : Fin n) (b : Bool) (E : ExtFormula n) (x : BitString n) :
    (cleanRestrict1 i b E).eval x = E.eval (Function.update x i b) := by
  unfold cleanRestrict1
  rw [(cleanExt_spec _).eval_eq x, restrictExt_eval]

/-- Variables occurring after `cleanRestrict1 i b` differ from `i` and occurred before. -/
theorem cleanRestrict1_occurs (i : Fin n) (b : Bool) (E : ExtFormula n) (j : Fin n) :
    extOccurs j (cleanRestrict1 i b E) = true → j ≠ i ∧ extOccurs j E = true := fun h =>
  restrictExt_occurs i b E j ((cleanExt_spec _).occurs_subset j h)

/-- Output of `cleanRestrict1` always satisfies `IsCleanExt`. -/
theorem cleanRestrict1_clean (i : Fin n) (b : Bool) (E : ExtFormula n) :
    IsCleanExt (cleanRestrict1 i b E) :=
  (cleanExt_spec _).clean

/-! ### Bridge to canonical `Cslib.Circuits.Formula` -/

/-- Convert a canonical De Morgan `Formula signature n` (negated when `neg = true`) into an
`ExtFormula n` by pushing negations to leaves and propagating constants. -/
def ofFormula : Formula signature n → Bool → ExtFormula n
  | .input i, false => .core (.var i)
  | .input i, true => .core (.nvar i)
  | .gate (.const c) _, neg => .const (c ^^ neg)
  | .gate .not args, neg => ofFormula (args 0) (!neg)
  | .gate .and args, false => mkAnd (ofFormula (args 0) false) (ofFormula (args 1) false)
  | .gate .and args, true => mkOr (ofFormula (args 0) true) (ofFormula (args 1) true)
  | .gate .or args, false => mkOr (ofFormula (args 0) false) (ofFormula (args 1) false)
  | .gate .or args, true => mkAnd (ofFormula (args 0) true) (ofFormula (args 1) true)

/-- `ofFormula F neg` evaluates to `F.eval interpretation x ^^ neg`. -/
theorem eval_ofFormula (F : Formula signature n) (neg : Bool) (x : BitString n) :
    (ofFormula F neg).eval x = (F.eval interpretation x ^^ neg) := by
  fun_induction ofFormula F neg with
  | case1 | case2 => simp [ExtFormula.eval, NnfFormula.eval]
  | case3 => rfl
  | case4 args neg ih =>
    simp only [Formula.eval_gate, interpretation, ih]
    cases (args 0).eval interpretation x <;> cases neg <;> rfl
  | case5 _ ih0 ih1 | case6 _ ih0 ih1 | case7 _ ih0 ih1 | case8 _ ih0 ih1 =>
    simp [mkAnd_eval, mkOr_eval, ih0, ih1, Formula.eval_gate, interpretation,
      Bool.not_and, Bool.not_or]

/-- Converting a canonical De Morgan formula via `ofFormula` does not increase leaf count. -/
theorem leafCount_ofFormula_le (F : Formula signature n) (neg : Bool) :
    (ofFormula F neg).leafCount ≤ F.leafSize := by
  fun_induction ofFormula F neg with
  | case1 | case2 | case3 => simp [ExtFormula.leafCount, NnfFormula.leafCount]
  | case4 _ _ ih => simpa only [Formula.leafSize_gate, Fin.sum_univ_one] using ih
  | case5 _ ih0 ih1 | case8 _ ih0 ih1 =>
    simpa only [Formula.leafSize_gate, Fin.sum_univ_two] using
      (mkAnd_leafCount_le _ _).trans (Nat.add_le_add ih0 ih1)
  | case6 _ ih0 ih1 | case7 _ ih0 ih1 =>
    simpa only [Formula.leafSize_gate, Fin.sum_univ_two] using
      (mkOr_leafCount_le _ _).trans (Nat.add_le_add ih0 ih1)

/-- Convert a constant-free NNF formula back to a canonical De Morgan `Formula signature n`. -/
private def toFormulaCore : NnfFormula n → Formula signature n
  | .var i => Formula.input i
  | .nvar i => (Formula.input i).not
  | .and l r => (toFormulaCore l).and (toFormulaCore r)
  | .or l r => (toFormulaCore l).or (toFormulaCore r)

/-- Convert an `ExtFormula n` back to a canonical De Morgan `Formula signature n`. -/
def toFormula : ExtFormula n → Formula signature n
  | .const b => .const b
  | .core F => toFormulaCore F

private theorem eval_toFormulaCore (F : NnfFormula n) (x : BitString n) :
    (toFormulaCore F).eval interpretation x = F.eval x := by
  fun_induction toFormulaCore F <;> simp [Formula.eval_and, Formula.eval_or, NnfFormula.eval, *]

/-- `toFormula E` computes the same Boolean function as `E`. -/
theorem eval_toFormula (E : ExtFormula n) (x : BitString n) :
    (toFormula E).eval interpretation x = E.eval x := by
  cases E with
  | const _ => rfl
  | core F => exact eval_toFormulaCore F x

private theorem leafSize_toFormulaCore (F : NnfFormula n) :
    (toFormulaCore F).leafSize = F.leafCount := by
  fun_induction toFormulaCore F <;>
    simp [Formula.leafSize_not, Formula.leafSize_and, Formula.leafSize_or, NnfFormula.leafCount, *]

/-- `toFormula E` has leaf size equal to `E.leafCount`. -/
theorem leafSize_toFormula (E : ExtFormula n) :
    (toFormula E).leafSize = E.leafCount := by
  cases E with
  | const _ => rfl
  | core F => exact leafSize_toFormulaCore F

end Cslib.Circuits.Boolean.PatersonZwick
