/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.VeriPB
public import CslibFrontier.Logics.Propositional.CuttingPlanes
import CslibFrontier.Logics.Propositional.CuttingPlanes.Completeness
import CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm

/-!
# VeriPB `pol` proofs are cutting planes proofs

A pseudo-Boolean constraint `∑ aᵢ ℓᵢ ≥ d` is the integer linear inequality
`∑ aᵢ ℓᵢ ≥ d` with `ℓᵢ` read as `xᵥ` or `1 - xᵥ` (`Cslib.Logic.PL.PBConstr.toIneq`): the sum of the
literal axioms `aᵢ • ℓᵢ ≥ 0` of `Cslib.Logic.PL.Literal.toIneq` and `0 ≥ d`. It has the same
solutions (`Cslib.Logic.PL.PBConstr.holds_toIneq_iff`), and a clause's constraint is its cutting
planes inequality (`Cslib.Logic.PL.Clause.toIneq_toPB`). By refutation completeness of cutting
planes, the inequalities of a list of constraints are refutable iff the constraints have no common
0/1 solution (`Cslib.Logic.PL.PBConstr.exists_refutableInSize_toIneq_iff`), and by implicational
completeness the inequality of a constraint is derivable from them iff it holds at all their
common 0/1 solutions (`Cslib.Logic.PL.PBConstr.exists_derivableInSize_toIneq_iff`).

A VeriPB proof whose steps are `pol` steps without saturation, and deletions, translates into a
cutting planes proof (`Cslib.Logic.PL.CuttingPlanes.IsProof`) of the same contradiction: if the
checker accepts it, the inequalities of the formula have a cutting planes refutation
(`Cslib.Logic.PL.VeriPB.exists_isProof_contra_of_check`). Each step is a cutting planes
derivation:

* addition and multiplication are the rules of the same name;
* normalization cancels `aᵢ xᵥ` against `aⱼ (1 - xᵥ)`, which changes the inequality not at all, or
  produces a constraint of degree `0`, the sum of literal axioms;
* VeriPB's division rounds every coefficient up: adding the literal axioms
  `(k ⌈aᵢ / k⌉ - aᵢ) • ℓᵢ ≥ 0` makes every coefficient a multiple of `k`, and rounded division
  then gives the result;
* weakening on `xᵥ` adds `aᵢ • ¬ℓᵢ ≥ 0` to the terms on `xᵥ`;
* a contradiction `∑ aᵢ ℓᵢ ≥ d` with `∑ aᵢ < d` plus `∑ aᵢ • ¬ℓᵢ ≥ 0` is `0 ≥ d - ∑ aᵢ`, and
  `0 ≥ 1` follows by lowering the bound with `xᵥ ≥ 0` plus `-xᵥ ≥ -1`.

Saturation is not a rule of cutting planes, so proofs using it are excluded.

**Sizes.** The translation derives each constraint of the database once, as a line that later
steps reference again: a cutting planes proof is a list of lines whose premises are any earlier
lines (`Cslib.Logic.PL.CuttingPlanes.IsProof`). A proof with `m` operations on the constraints `F`
gives a refutation with at most `16 (|S| + 1) (|F| + m + 1)` lines, when the variables of `F` and
of the literal axioms of the proof are in `S` (`Cslib.Logic.PL.VeriPB.refutableInSize_of_check`).
The factor `|S| + 1` bounds the number of terms of a normalized constraint: rounding-up division,
weakening, a normalization that clamps the degree at `0`, and the final contradiction each add a
literal axiom per term. It cannot be dropped: no bound in `|F|`, the number of steps and the number
of operations alone exists (`Cslib.Logic.PL.VeriPB.not_exists_refutableInSize_of_check`). The
kernel refutes `x₀ + ⋯ + x_{w-1} ≥ w + 1` with no steps, since the constraint is a contradiction,
while every cutting planes refutation of it uses each axiom `-xᵥ ≥ -1` for `v < w`
(`Cslib.Logic.PL.VeriPB.le_of_refutableInSize_wideContra`). Coefficient sizes are not measured.

## Main definitions

* `Cslib.Logic.PL.PBConstr.toIneq`: a constraint as an inequality.
* `Cslib.Logic.PL.VeriPB.Step.IsCP`: a `pol` step without saturation, or a deletion.
* `Cslib.Logic.PL.VeriPB.Step.opCount`, `Cslib.Logic.PL.VeriPB.opCount`: the number of `pol`
  operations of a step and of a list of steps.
* `Cslib.Logic.PL.VeriPB.wideContra`: the constraint `x₀ + ⋯ + x_{w-1} ≥ w + 1`.

## Main results

* `Cslib.Logic.PL.PBConstr.holds_toIneq_iff`: the translation is faithful.
* `Cslib.Logic.PL.PBConstr.exists_refutableInSize_toIneq_iff`: cutting planes refute a list of
  constraints iff it has no 0/1 solution.
* `Cslib.Logic.PL.PBConstr.exists_derivableInSize_toIneq_iff`: cutting planes derive a
  constraint from a list iff the list implies it over 0/1 assignments.
* `Cslib.Logic.PL.VeriPB.refutableInSize_of_check`,
  `Cslib.Logic.PL.VeriPB.exists_isProof_contra_of_check`: a checked proof of `UNSAT` made of
  such steps gives a cutting planes refutation, with at most `16 (|S| + 1) (|F| + m + 1)` lines.
* `Cslib.Logic.PL.VeriPB.check_wideContra`,
  `Cslib.Logic.PL.VeriPB.le_of_refutableInSize_wideContra`: the kernel refutes `wideContra w` with
  no steps, cutting planes need at least `w` lines.
* `Cslib.Logic.PL.VeriPB.not_exists_refutableInSize_of_check`: no line count in the number of
  constraints, steps and operations alone.
* `Cslib.Logic.PL.VeriPB.exists_isProof_contra_of_check_cnf`: the same for the clauses of a CNF.
-/

public section

namespace Cslib.Logic.PL

open Ineq PBConstr

/-! ### Operation counts -/

namespace VeriPB

mutual

/-- The number of operations of a step: those of a `pol` step, and those of the steps of a `pbc`
subproof. -/
@[expose] def Step.opCount : Step → ℕ
  | .pol ops => ops.length
  | .pbc _ sub _ => VeriPB.opCount sub
  | _ => 0

/-- The number of `pol` operations of a list of steps, including those of `pbc` subproofs
(`Cslib.Logic.PL.VeriPB.Step.opCount`). -/
@[expose] def opCount : List Step → ℕ
  | [] => 0
  | s :: ss => s.opCount + VeriPB.opCount ss

end

@[simp] theorem opCount_nil : opCount [] = 0 := rfl

@[simp] theorem opCount_cons (s : Step) (ss : List Step) :
    opCount (s :: ss) = s.opCount + opCount ss := rfl

end VeriPB

noncomputable section

/-! ### Constraints as inequalities -/

/-- The inequality of a term `a ℓ`: `a` times the literal axiom `ℓ ≥ 0`. -/
def PBConstr.termIneq (t : ℕ × Literal ℕ) : Ineq ℕ := t.1 • t.2.toIneq

/-- A constraint `∑ aᵢ ℓᵢ ≥ d` as the inequality `∑ aᵢ ℓᵢ ≥ d`, with `ℓᵢ` read as `xᵥ` or
`1 - xᵥ`. -/
def PBConstr.toIneq (c : PBConstr) : Ineq ℕ := (c.terms.map termIneq).sum + ⟨0, c.degree⟩

theorem PBConstr.coeff_termIneq (t : ℕ × Literal ℕ) :
    (termIneq t).coeff = Finsupp.single (termVar t) (termCoeff t) := by
  rcases t with ⟨a, v, _ | _⟩ <;> simp [termIneq, Literal.toIneq, termCoeff]

theorem PBConstr.bound_termIneq (t : ℕ × Literal ℕ) :
    (termIneq t).bound = -(if termPos t then 0 else (t.1 : ℤ)) := by
  rcases t with ⟨a, v, _ | _⟩ <;> simp [termIneq, Literal.toIneq]

theorem PBConstr.coeff_sum_termIneq (ts : List (ℕ × Literal ℕ)) :
    (ts.map termIneq).sum.coeff =
      (ts.map fun t => Finsupp.single (termVar t) (termCoeff t)).sum := by
  induction ts <;> simp [coeff_termIneq, *]

theorem PBConstr.bound_sum_termIneq (ts : List (ℕ × Literal ℕ)) :
    (ts.map termIneq).sum.bound = -(negSum ts : ℤ) := by
  induction ts with
  | nil => simp [negSum]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, bound_add, ih, bound_termIneq, negSum]
    split <;> omega

theorem PBConstr.coeff_toIneq (c : PBConstr) :
    c.toIneq.coeff = (c.terms.map fun t => Finsupp.single (termVar t) (termCoeff t)).sum := by
  simp only [toIneq, coeff_add, coeff_sum_termIneq, add_zero]

theorem PBConstr.bound_toIneq (c : PBConstr) :
    c.toIneq.bound = (c.degree : ℤ) - negSum c.terms := by
  rw [toIneq, bound_add, bound_sum_termIneq, sub_eq_add_neg, add_comm]

theorem Literal.lhs_sub_bound_toIneq (σ : ℕ → Bool) (l : Literal ℕ) :
    l.toIneq.lhs σ - l.toIneq.bound = ((Literal.eval σ l).toNat : ℤ) := by
  rcases l with ⟨v, _ | _⟩ <;> cases h : σ v <;> simp [Literal.toIneq, Literal.eval, h]

theorem PBConstr.lhs_sub_bound_sum (σ : ℕ → Bool) (ts : List (ℕ × Literal ℕ)) :
    (ts.map termIneq).sum.lhs σ - (ts.map termIneq).sum.bound = (PBConstr.lhs σ ts : ℤ) := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    have h := Literal.lhs_sub_bound_toIneq σ t.2
    simp only [List.map_cons, List.sum_cons, lhs_add, bound_add, PBConstr.lhs_cons,
      termIneq, lhs_nsmul, bound_nsmul, nsmul_eq_mul, termVal, Nat.cast_add, Nat.cast_mul,
      ← h, mul_sub] at ih ⊢
    omega

private theorem PBConstr.lhs_sub_bound_toIneq (σ : ℕ → Bool) (c : PBConstr) :
    c.toIneq.lhs σ - c.toIneq.bound = (PBConstr.lhs σ c.terms : ℤ) - c.degree := by
  have := lhs_sub_bound_sum σ c.terms
  have h0 : (⟨0, c.degree⟩ : Ineq ℕ).lhs σ = 0 := by simp [lhs_eq_finsuppSum]
  simp only [toIneq, lhs_add, h0, add_zero, bound_add]
  omega

/-- **The translation is faithful.** -/
theorem PBConstr.holds_toIneq_iff (σ : ℕ → Bool) (c : PBConstr) :
    c.toIneq.Holds σ ↔ c.Holds σ := by
  have := lhs_sub_bound_toIneq σ c
  simp only [Ineq.Holds, PBConstr.Holds]
  omega

/-- A clause's constraint is its cutting planes inequality. -/
theorem Clause.toIneq_toPB (c : Clause ℕ) : c.toPB.toIneq = c.toIneq := by
  rw [show c.toIneq = Clause.toIneq c.dedup by simp [Clause.toIneq],
    Clause.toIneq_of_nodup (List.nodup_dedup c)]
  simp [Clause.toPB, PBConstr.toIneq, Function.comp_def, termIneq, add_comm, contra]

/-- The inequalities of the constraints of the clauses of `φ` are its clause inequalities. -/
theorem CNF.toIneqs_eq_toPB (φ : CNF ℕ) :
    {I | ∃ c ∈ φ.map Clause.toPB, c.toIneq = I} = φ.toIneqs := by
  ext I
  simp [CNF.toIneqs, Clause.toIneq_toPB]

/-- **Refutation completeness of cutting planes for pseudo-Boolean constraints**: the
inequalities of a list of constraints have a cutting planes refutation iff the constraints have no
common 0/1 solution. This is
`Cslib.Logic.PL.CuttingPlanes.exists_refutableInSize_iff_not_exists_holds` read through the
faithful translation `Cslib.Logic.PL.PBConstr.holds_toIneq_iff`. -/
theorem PBConstr.exists_refutableInSize_toIneq_iff {F : List PBConstr} :
    (∃ s, CuttingPlanes.RefutableInSize {I | ∃ c ∈ F, c.toIneq = I} s) ↔
      ¬ ∃ σ : ℕ → Bool, ∀ c ∈ F, c.Holds σ := by
  simp only [CuttingPlanes.exists_refutableInSize_iff_not_exists_holds, Set.mem_ofPred_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, holds_toIneq_iff]

/-- **Implicational completeness of cutting planes for pseudo-Boolean constraints**: the
inequality of a constraint `d` is derivable from the inequalities of a list of constraints iff
every common 0/1 solution of the list satisfies `d`. This is
`Cslib.Logic.PL.CuttingPlanes.exists_derivableInSize_iff_forall_holds` read through the faithful
translation `Cslib.Logic.PL.PBConstr.holds_toIneq_iff`. -/
theorem PBConstr.exists_derivableInSize_toIneq_iff {F : List PBConstr} {d : PBConstr} :
    (∃ s, CuttingPlanes.DerivableInSize {I | ∃ c ∈ F, c.toIneq = I} d.toIneq s) ↔
      ∀ σ : ℕ → Bool, (∀ c ∈ F, c.Holds σ) → d.Holds σ := by
  simp only [CuttingPlanes.exists_derivableInSize_iff_forall_holds, Set.mem_ofPred_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, holds_toIneq_iff]

/-! ### Coefficients and bounds of term lists -/

namespace PBConstr

/-- The coefficients of a list of terms. -/
def cf (ts : List (ℕ × Literal ℕ)) : ℕ →₀ ℤ :=
  (ts.map fun t => Finsupp.single (termVar t) (termCoeff t)).sum

@[simp] theorem cf_nil : cf [] = 0 := by simp [cf]

@[simp] theorem cf_cons (t : ℕ × Literal ℕ) (ts : List (ℕ × Literal ℕ)) :
    cf (t :: ts) = Finsupp.single (termVar t) (termCoeff t) + cf ts := by
  simp only [cf, List.map_cons, List.sum_cons]

@[simp] theorem cf_append (ts us : List (ℕ × Literal ℕ)) : cf (ts ++ us) = cf ts + cf us := by
  simp only [cf, List.map_append, List.sum_append]

@[simp] theorem negSum_nil : negSum [] = 0 := rfl

@[simp] theorem negSum_cons (t : ℕ × Literal ℕ) (ts : List (ℕ × Literal ℕ)) :
    negSum (t :: ts) = (if termPos t then 0 else t.1) + negSum ts := by
  simp only [negSum, List.map_cons, List.sum_cons]

@[simp] theorem negSum_append (ts us : List (ℕ × Literal ℕ)) :
    negSum (ts ++ us) = negSum ts + negSum us := by
  simp only [negSum, List.map_append, List.sum_append]

theorem termCoeff_negate (a : ℕ) (l : Literal ℕ) :
    termCoeff (a, Std.Internal.Sat.Literal.negate l) = -termCoeff (a, l) := by
  rcases l with ⟨v, _ | _⟩ <;> simp [termCoeff, Std.Internal.Sat.Literal.negate]

theorem cf_map_negate : ∀ ts : List (ℕ × Literal ℕ),
    cf (ts.map fun t => (t.1, Std.Internal.Sat.Literal.negate t.2)) = -cf ts
  | [] => by simp
  | (a, v, b) :: ts => by
    rw [List.map_cons, cf_cons, cf_cons, cf_map_negate ts, termCoeff_negate, Finsupp.single_neg,
      neg_add]
    rfl

theorem negSum_add_negSum_negate : ∀ ts : List (ℕ × Literal ℕ),
    negSum ts + negSum (ts.map fun t => (t.1, Std.Internal.Sat.Literal.negate t.2)) = coeffSum ts
  | [] => by simp
  | (a, v, b) :: ts => by
    have := negSum_add_negSum_negate ts
    have : (if termPos (a, v, b) then 0 else a) +
        (if termPos (a, Std.Internal.Sat.Literal.negate (v, b)) then 0 else a) = a := by
      cases b <;> simp [Std.Internal.Sat.Literal.negate]
    rw [List.map_cons, negSum_cons, negSum_cons, coeffSum_cons]
    dsimp only
    omega

theorem cf_filter_add (p : ℕ × Literal ℕ → Bool) : ∀ ts : List (ℕ × Literal ℕ),
    cf (ts.filter p) + cf (ts.filter fun t => !p t) = cf ts
  | [] => by simp
  | t :: ts => by
    have ih := cf_filter_add p ts
    cases h : p t <;> simp [h, ← ih] <;> ac_rfl

theorem negSum_filter_add (p : ℕ × Literal ℕ → Bool) : ∀ ts : List (ℕ × Literal ℕ),
    negSum (ts.filter p) + negSum (ts.filter fun t => !p t) = negSum ts
  | [] => by simp
  | t :: ts => by
    have := negSum_filter_add p ts
    cases h : p t <;> simp [h] <;> omega

theorem toIneq_eq (c : PBConstr) :
    c.toIneq = ⟨cf c.terms, (c.degree : ℤ) - negSum c.terms⟩ :=
  Ineq.ext (coeff_toIneq c) (bound_toIneq c)

theorem cf_eq_lin : ∀ ts : List (ℕ × Literal ℕ),
    cf ts = ((toLinear ts).map fun e => Finsupp.single e.1 e.2).sum
  | [] => by simp [toLinear]
  | t :: ts => by
    rw [cf_cons, cf_eq_lin ts]
    change _ = ((insertCoeff (termVar t) (termCoeff t) (toLinear ts)).map _).sum
    symm
    fun_induction insertCoeff (termVar t) (termCoeff t) (toLinear ts) <;>
      simp [Finsupp.single_add, *] <;> ac_rfl

theorem entryTerm_cases (v : ℕ) (c : ℤ) :
    (0 < c ∧ entryTerm (v, c) = some (c.toNat, (v, true))) ∨
      (c < 0 ∧ entryTerm (v, c) = some ((-c).toNat, (v, false))) ∨
      (c = 0 ∧ entryTerm (v, c) = none) := by
  unfold entryTerm
  split_ifs <;> simp_all
  omega

theorem cf_fromLinear (L : List (ℕ × ℤ)) (D : ℤ) :
    cf (fromLinear L D).terms = (L.map fun e => Finsupp.single e.1 e.2).sum := by
  simp only [fromLinear]
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]
    rcases entryTerm_cases e.1 e.2 with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ <;>
      simp [he, termCoeff, h, -Finsupp.single_neg] <;> congr 1 <;> omega

theorem negSum_fromLinear (L : List (ℕ × ℤ)) (D : ℤ) :
    negSum (fromLinear L D).terms = negMass L := by
  simp only [fromLinear]
  induction L with
  | nil => simp [negMass]
  | cons e L ih =>
    simp only [List.filterMap_cons, negMass, List.map_cons, List.sum_cons] at ih ⊢
    rcases entryTerm_cases e.1 e.2 with ⟨h, he⟩ | ⟨h, he⟩ | ⟨h, he⟩ <;>
      simp [he, ih, h]
    omega

/-- Normalization keeps the coefficients. -/
theorem cf_normalize (c : PBConstr) : cf c.normalize.terms = cf c.terms := by
  rw [PBConstr.normalize, cf_fromLinear, cf_eq_lin]

/-- Normalization keeps the coefficients of the inequality. -/
theorem coeff_toIneq_normalize (c : PBConstr) : c.normalize.toIneq.coeff = c.toIneq.coeff := by
  simp only [toIneq_eq, cf_normalize]

/-- Normalization can only raise the bound of the inequality: it clamps the degree at `0`. -/
theorem bound_toIneq_le_normalize (c : PBConstr) : c.toIneq.bound ≤ c.normalize.toIneq.bound := by
  rw [toIneq_eq, toIneq_eq, PBConstr.normalize, negSum_fromLinear]
  simp only [fromLinear]
  omega

/-- The inequality of the sum of two constraints, before normalization, is the sum of their
inequalities. -/
theorem toIneq_append (c d : PBConstr) :
    (⟨c.terms ++ d.terms, c.degree + d.degree⟩ : PBConstr).toIneq = c.toIneq + d.toIneq := by
  ext
  · simp [toIneq_eq]
  · simp only [toIneq_eq, bound_add, Nat.cast_add, negSum_append]
    omega

/-! ### Coefficients of terms on distinct variables -/

/-- A variable without terms has coefficient `0`. -/
theorem cf_apply_of_notMem {ts : List (ℕ × Literal ℕ)} {v : ℕ} (h : v ∉ ts.map termVar) :
    cf ts v = 0 := by
  induction ts <;> simp_all

/-- On distinct variables, the coefficient of a term's variable is the term's signed
coefficient. -/
theorem cf_apply_of_nodup {ts : List (ℕ × Literal ℕ)} (h : (ts.map termVar).Nodup)
    {t : ℕ × Literal ℕ} (ht : t ∈ ts) : cf ts (termVar t) = termCoeff t := by
  induction ts with
  | nil => cases ht
  | cons t' ts ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at h ht
    rcases ht with rfl | ht
    · simp [cf_apply_of_notMem h.1]
    · simp [show termVar t' ≠ termVar t from fun he => h.1 (he ▸ List.mem_map_of_mem ht), ih h.2 ht]

/-! ### Multiplying the terms of a constraint -/

theorem cf_map_mul (k : ℕ) : ∀ ts : List (ℕ × Literal ℕ),
    cf (ts.map fun t => (k * t.1, t.2)) = (k : ℤ) • cf ts
  | [] => by simp
  | (a, v, b) :: ts => by
    cases b <;> simp [cf_map_mul k ts, termCoeff, smul_add]

theorem negSum_map_mul (k : ℕ) : ∀ ts : List (ℕ × Literal ℕ),
    negSum (ts.map fun t => (k * t.1, t.2)) = k * negSum ts
  | [] => by simp
  | (a, v, b) :: ts => by
    cases b <;> simp [negSum_map_mul k ts, Nat.mul_add]

/-- The inequality of a constraint multiplied by `k`, before normalization, is `k` times its
inequality. -/
theorem toIneq_map_mul (k : ℕ) (c : PBConstr) :
    (⟨c.terms.map fun t => (k * t.1, t.2), k * c.degree⟩ : PBConstr).toIneq = k • c.toIneq := by
  ext
  · simp only [toIneq_eq, cf_map_mul, coeff_nsmul]
    rfl
  · simp [toIneq_eq, negSum_map_mul, mul_sub]

end PBConstr

/-! ### Derivations with a line count -/

namespace VeriPB

open CuttingPlanes

/-- **At most `k` more lines** extend the cutting planes proof `ls` from `Γ` to a proof `ls'` with
the property `p`: `ls` is a suffix of `ls'`. The lines of `ls` stay lines of `ls'`, so a line is
derived once and referenced again at no cost, as the premises of
`Cslib.Logic.PL.CuttingPlanes.IsProof` are any earlier lines. -/
private def Reach (Γ : Set (Ineq ℕ)) (ls : List (Ineq ℕ)) (k : ℕ)
    (p : List (Ineq ℕ) → Prop) : Prop :=
  ∃ ls', IsProof Γ ls' ∧ ls <:+ ls' ∧ ls'.length ≤ ls.length + k ∧ p ls'

variable {Γ : Set (Ineq ℕ)} {ls : List (Ineq ℕ)} {I J : Ineq ℕ} {k k' : ℕ}
  {p q : List (Ineq ℕ) → Prop}

theorem ceilDiv_zero_right (a : ℕ) : ceilDiv a 0 = 0 := by
  simp only [ceilDiv, add_zero, Nat.div_zero]

theorem mul_ceilDiv_lt (a : ℕ) {k : ℕ} (hk : 0 < k) : k * ceilDiv a k < a + k := by
  have := Nat.div_mul_le_self (a + k - 1) k
  rw [ceilDiv, Nat.mul_comm]
  omega

theorem cf_add_cf_round (k : ℕ) (hk : 0 < k) : ∀ ts : List (ℕ × Literal ℕ),
    cf ts + cf (ts.map fun t => (k * ceilDiv t.1 k - t.1, t.2)) =
      (k : ℤ) • cf (ts.map fun t => (ceilDiv t.1 k, t.2))
  | [] => by simp
  | (a, v, b) :: ts => by
    have hle := le_mul_ceilDiv a hk
    simp only [List.map_cons, cf_cons, smul_add, termVar_mk, ← cf_add_cf_round k hk ts,
      Finsupp.smul_single]
    rw [add_add_add_comm, ← Finsupp.single_add]
    congr 2
    cases b <;> simp [termCoeff, hle]
    omega

theorem negSum_add_negSum_round (k : ℕ) (hk : 0 < k) : ∀ ts : List (ℕ × Literal ℕ),
    negSum ts + negSum (ts.map fun t => (k * ceilDiv t.1 k - t.1, t.2)) =
      k * negSum (ts.map fun t => (ceilDiv t.1 k, t.2))
  | [] => by simp
  | (a, v, b) :: ts => by
    have := le_mul_ceilDiv a hk
    have := negSum_add_negSum_round k hk ts
    cases b <;> simp [Nat.mul_add] <;> omega

theorem filter_not_bne (v : ℕ) (ts : List (ℕ × Literal ℕ)) :
    (ts.filter fun t => !(termVar t != v)) = ts.filter (termVar · == v) := by
  simp [bne]

namespace Reach

private theorem refl (h : IsProof Γ ls) (hp : p ls) : Reach Γ ls k p :=
  ⟨ls, h, List.suffix_refl ls, Nat.le_add_right _ _, hp⟩

private theorem le (h : Reach Γ ls k p) (hk : k ≤ k') : Reach Γ ls k' p :=
  let ⟨ls', h', hs, hl, hp⟩ := h
  ⟨ls', h', hs, hl.trans (Nat.add_le_add_left hk _), hp⟩

private theorem bind (h : Reach Γ ls k p)
    (f : ∀ ls', IsProof Γ ls' → ls <:+ ls' → p ls' → Reach Γ ls' k' q) :
    Reach Γ ls (k + k') q := by
  obtain ⟨ls₁, h₁, hs₁, hl₁, hp₁⟩ := h
  obtain ⟨ls₂, h₂, hs₂, hl₂, hq₂⟩ := f ls₁ h₁ hs₁ hp₁
  exact ⟨ls₂, h₂, hs₁.trans hs₂, by omega, hq₂⟩

/-- New lines on top of `ls`. -/
private theorem append (new : List (Ineq ℕ)) (h : IsProof Γ (new ++ ls)) (hk : new.length ≤ k)
    (hp : p (new ++ ls)) : Reach Γ ls k p :=
  ⟨_, h, List.suffix_append new ls,
    by simpa [Nat.add_comm] using Nat.add_le_add_right hk ls.length, hp⟩

private theorem of_eq (h : Reach Γ ls k (I ∈ ·)) (hIJ : I = J) : Reach Γ ls k (J ∈ ·) := hIJ ▸ h

/-! #### The rules of cutting planes -/

private theorem hyp (h : IsProof Γ ls) (hI : I ∈ Γ) : Reach Γ ls 1 (I ∈ ·) :=
  append [I] (h.hyp hI) le_rfl List.mem_cons_self

private theorem add (h : IsProof Γ ls) (hI : I ∈ ls) (hJ : J ∈ ls) : Reach Γ ls 1 (I + J ∈ ·) :=
  append [_] (h.add hI hJ) le_rfl List.mem_cons_self

private theorem smul (h : IsProof Γ ls) {c : ℕ} (hc : 0 < c) (hI : I ∈ ls) :
    Reach Γ ls 1 (c • I ∈ ·) :=
  append [_] (h.smul c hc hI) le_rfl List.mem_cons_self

private theorem div (h : IsProof Γ ls) {c : ℕ} (hc : 0 < c) (hdvd : ∀ v, (c : ℤ) ∣ I.coeff v)
    (hI : I ∈ ls) : Reach Γ ls 1 (I.div c ∈ ·) :=
  append [_] (h.div c hc hdvd hI) le_rfl List.mem_cons_self

/-- `0 ≥ -1`, in three lines. -/
private theorem negContra (h : IsProof Γ ls) : Reach Γ ls 3 (-Ineq.contra ∈ ·) := by
  have h' := ((h.nonneg 0).leOne 0).add (I := Ineq.nonneg 0) (J := Ineq.leOne 0)
    (by simp) (by simp)
  rw [Ineq.nonneg_add_leOne] at h'
  exact append [_, _, _] h' le_rfl List.mem_cons_self

/-- `0 ≥ 0`, in four lines. -/
private theorem zero (h : IsProof Γ ls) : Reach Γ ls 4 ((0 : Ineq ℕ) ∈ ·) :=
  (negContra h).bind fun _ h₁ _ hn =>
    (div h₁ Nat.zero_lt_two (fun _ => by simp) hn).of_eq
      (Ineq.div_eq_of (by simp) (by decide) (by decide))

/-- **Lowering the bound**, in five lines. -/
private theorem lower (h : IsProof Γ ls) (hI : I ∈ ls) (hc : J.coeff = I.coeff)
    (hb : J.bound ≤ I.bound) :
    Reach Γ ls 5 (J ∈ ·) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, I.bound = J.bound + k := ⟨(I.bound - J.bound).toNat, by omega⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact refl h (Ineq.ext hc.symm (by simpa using hk) ▸ hI)
  · refine ((negContra h).bind fun _ h₁ hs₁ hn => (smul h₁ hk0 hn).bind
      fun _ h₂ hs₂ hm => (add h₂ ((hs₁.trans hs₂).subset hI) hm).of_eq ?_).le le_rfl
    ext <;> simp [hc, hk]

/-! #### Constraints -/

/-- The inequality of a term, in at most four lines. -/
private theorem term (h : IsProof Γ ls) : ∀ t : ℕ × Literal ℕ, Reach Γ ls 4 (termIneq t ∈ ·)
  | (0, _) => (zero h).of_eq (by simp [PBConstr.termIneq])
  | (a + 1, v, false) =>
    append [_, _] ((h.leOne v).smul (a + 1) (Nat.succ_pos a) List.mem_cons_self) (by simp)
      List.mem_cons_self
  | (a + 1, v, true) =>
    append [_, _] ((h.nonneg v).smul (a + 1) (Nat.succ_pos a) List.mem_cons_self) (by simp)
      List.mem_cons_self

/-- **A constraint of degree `0` is a sum of literal axioms**: at most five lines per term. -/
private theorem degreeZero (h : IsProof Γ ls) :
    ∀ ts : List (ℕ × Literal ℕ), Reach Γ ls (5 * ts.length + 4) ((⟨ts, 0⟩ : PBConstr).toIneq ∈ ·)
  | [] => (zero h).of_eq (by ext <;> simp [PBConstr.toIneq])
  | t :: ts =>
    ((degreeZero h ts).bind fun _ h₁ _ hd => (term h₁ t).bind fun _ h₂ hs₂ ht =>
      (add h₂ ht (hs₂.subset hd)).of_eq (by simp [PBConstr.toIneq, add_assoc])).le (by
        simp only [List.length_cons]
        omega)

/-- **Normalization**, in at most five lines per term of the normal form, plus five. -/
private theorem normalize (h : IsProof Γ ls) {c : PBConstr} (hc : c.toIneq ∈ ls) :
    Reach Γ ls (5 * c.normalize.terms.length + 5) (c.normalize.toIneq ∈ ·) := by
  by_cases hd : c.normalize.degree = 0
  · exact ((degreeZero h c.normalize.terms).of_eq (by rw [← hd])).le (by omega)
  · refine (lower h hc (coeff_toIneq_normalize c) (le_of_eq ?_)).le (by omega)
    rw [toIneq_eq, toIneq_eq, PBConstr.normalize, negSum_fromLinear]
    simp only [PBConstr.normalize, fromLinear] at hd ⊢
    omega

/-- Addition, then normalization. -/
private theorem pbAdd (h : IsProof Γ ls) {c d : PBConstr} (hc : c.toIneq ∈ ls)
    (hd : d.toIneq ∈ ls) :
    Reach Γ ls (5 * (c.add d).terms.length + 6) ((c.add d).toIneq ∈ ·) :=
  ((add h hc hd).bind fun _ h₁ _ hs =>
    normalize h₁ (c := ⟨c.terms ++ d.terms, c.degree + d.degree⟩) (by rwa [toIneq_append])).le
    (by simp [PBConstr.add, Nat.add_comm, ← Nat.add_assoc])

/-- Multiplication by a positive `k`, then normalization. -/
private theorem pbMul (h : IsProof Γ ls) {c : PBConstr} (hc : c.toIneq ∈ ls) {k : ℕ} (hk : 0 < k) :
    Reach Γ ls (5 * (c.mul k).terms.length + 6) ((c.mul k).toIneq ∈ ·) :=
  ((smul h hk hc).bind fun _ h₁ _ hs =>
    normalize h₁ (c := ⟨c.terms.map fun t => (k * t.1, t.2), k * c.degree⟩)
      (by rwa [toIneq_map_mul])).le (by simp [PBConstr.mul, Nat.add_comm, ← Nat.add_assoc])

/-- Rounding-up division by a positive `k`: normalize, add the literal axioms
`(k ⌈aᵢ / k⌉ - aᵢ) • ℓᵢ ≥ 0`, divide, and normalize. -/
private theorem pbDiv (h : IsProof Γ ls) {c : PBConstr} (hc : c.toIneq ∈ ls) {k : ℕ} (hk : 0 < k) :
    Reach Γ ls (10 * c.normalize.terms.length + 5 * (c.div k).terms.length + 16)
      ((c.div k).toIneq ∈ ·) := by
  let ts := c.normalize.terms
  let d := c.normalize.degree
  let E := ts.map fun t => (k * ceilDiv t.1 k - t.1, t.2)
  let u := ts.map fun t => (ceilDiv t.1 k, t.2)
  have hcoeff : (c.normalize.toIneq + (⟨E, 0⟩ : PBConstr).toIneq).coeff =
      (k : ℤ) • (⟨u, ceilDiv d k⟩ : PBConstr).toIneq.coeff := by
    simp [toIneq_eq, cf_add_cf_round k hk ts, E, u, ts]
  have hdiv : (c.normalize.toIneq + (⟨E, 0⟩ : PBConstr).toIneq).div k =
      (⟨u, ceilDiv d k⟩ : PBConstr).toIneq := by
    have hns : ((negSum c.normalize.terms : ℕ) : ℤ) + negSum E = k * negSum u := by
      exact_mod_cast negSum_add_negSum_round k hk ts
    have h1 : (c.normalize.degree : ℤ) ≤ k * ceilDiv d k := by exact_mod_cast le_mul_ceilDiv d hk
    have h2 : (k : ℤ) * ceilDiv d k < c.normalize.degree + k := by
      exact_mod_cast mul_ceilDiv_lt d hk
    refine Ineq.div_eq_of hcoeff ?_ ?_ <;>
      simp only [toIneq_eq, bound_add, mul_sub, mul_one] <;> omega
  exact ((normalize h hc).bind fun _ h₁ _ hn => (degreeZero h₁ E).bind fun _ h₂ hs₂ hE =>
    (add h₂ (hs₂.subset hn) hE).bind fun _ h₃ _ hsum =>
      (div h₃ hk (fun _ => hcoeff ▸ dvd_mul_right _ _) hsum).bind fun _ h₄ _ hq =>
        normalize h₄ (hdiv ▸ hq)).le (by
          simp only [E, PBConstr.div, ts, List.length_map]
          omega)

/-- Weakening on `v`: normalize, add `aᵢ • ¬ℓᵢ ≥ 0` for the terms on `v`, and normalize. -/
private theorem pbWeaken (h : IsProof Γ ls) {c : PBConstr} (hc : c.toIneq ∈ ls) (v : ℕ) :
    Reach Γ ls (10 * c.normalize.terms.length + 5 * (c.weaken v).terms.length + 15)
      ((c.weaken v).toIneq ∈ ·) := by
  let ts := c.normalize.terms
  let rem := ts.filter (termVar · == v)
  let rest := ts.filter (termVar · != v)
  have hcf : cf rest + cf rem = cf c.normalize.terms := by
    simpa only [filter_not_bne] using cf_filter_add (fun t => termVar t != v) ts
  have hns : negSum rest + negSum rem = negSum c.normalize.terms := by
    simpa only [filter_not_bne] using negSum_filter_add (fun t => termVar t != v) ts
  have := negSum_add_negSum_negate rem
  have : rem.length ≤ ts.length := List.length_filter_le _ _
  have : rest.length ≤ ts.length := List.length_filter_le _ _
  refine ((normalize h hc).bind fun _ h₁ _ hn =>
    (Reach.bind (k := 5 * ts.length + 5) ?_ fun _ h₂ _ hX =>
      normalize (c := ⟨rest, c.normalize.degree - coeffSum rem⟩) h₂ hX)).le (by
        dsimp only [PBConstr.weaken, ts, rem, rest]
        omega)
  by_cases hd : coeffSum rem ≤ c.normalize.degree
  · refine ((degreeZero h₁ (rem.map fun t => (t.1, Std.Internal.Sat.Literal.negate t.2))).bind
      fun _ h₂ hs₂ hE => (add h₂ (hs₂.subset hn) hE).of_eq ?_).le (by
        simp only [List.length_map]
        omega)
    ext
    · simp only [toIneq_eq, coeff_add, cf_map_negate, ← hcf, add_neg_cancel_right]
    · simp only [toIneq_eq, bound_add]
      omega
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hd)]
    exact (degreeZero h₁ _).le (by omega)

/-- **A contradiction gives `0 ≥ 1`**, in at most five lines per term, plus ten. -/
private theorem contra (h : IsProof Γ ls) {c : PBConstr} (hc : c.toIneq ∈ ls)
    (hcon : c.IsContradiction) :
    Reach Γ ls (5 * c.terms.length + 10) (Ineq.contra ∈ ·) := by
  have := negSum_add_negSum_negate c.terms
  refine ((degreeZero h (c.terms.map fun t => (t.1, Std.Internal.Sat.Literal.negate t.2))).bind
    fun _ h₁ hs₁ hE => (add h₁ (hs₁.subset hc) hE).bind fun _ h₂ _ hs =>
      lower h₂ hs (by simp [toIneq_eq, cf_map_negate]) ?_).le (by simp [Nat.add_assoc])
  simp only [toIneq_eq, bound_add, bound_contra, IsContradiction] at hcon ⊢
  omega

/-- A literal axiom, in nine lines. -/
private theorem litAxiom (h : IsProof Γ ls) (l : Literal ℕ) :
    Reach Γ ls 9 ((litAxiom l).toIneq ∈ ·) :=
  degreeZero h [(1, l)]

end Reach

/-! #### Widths -/

/-- The terms of `c` are on variables of `S`, and there are at most `|S|` of them. -/
private def Fits (S : Finset ℕ) (c : PBConstr) : Prop :=
  (∀ t ∈ c.terms, termVar t ∈ S) ∧ c.terms.length ≤ S.card

/-- **A normal form on the variables of `S` has at most `|S|` terms**: its variables are those of
the constraint with a nonzero coefficient, each once. -/
private theorem fits_normalize {S : Finset ℕ} {c : PBConstr} (h : ∀ t ∈ c.terms, termVar t ∈ S) :
    Fits S c.normalize := by
  have hvar : ∀ t ∈ c.normalize.terms, termVar t ∈ S := fun _ ht => by
    obtain ⟨t', ht', he⟩ := List.mem_map.1 (mem_vars_of_mem_vars_normalize (List.mem_map_of_mem ht))
    exact he ▸ h t' ht'
  refine ⟨hvar, ?_⟩
  rw [← List.length_map (f := termVar), ← List.toFinset_card_of_nodup (nodup_termVar_normalize c)]
  exact Finset.card_le_card fun _ hv => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hv)
    exact hvar t ht

/-! ### Proofs made of cutting-planes steps -/

/-- A `pol` operation other than saturation. -/
@[expose] def PolOp.IsCP : PolOp → Bool
  | .sat => false
  | _ => true

/-- A `pol` step without saturation, or a deletion. -/
@[expose] def Step.IsCP : Step → Bool
  | .pol ops => ops.all PolOp.IsCP
  | .del _ => true
  | _ => false

/-- Advance one operation in `polEval_reach` at cost at most `16 (|S| + 1)`. -/
private theorem polStep {S : Finset ℕ} {db : List (ℕ × PBConstr)} {op : PolOp} {ops : List PolOp}
    {c : PBConstr} {st₁ st' : List PBConstr} {ls : List (Ineq ℕ)} {K : ℕ}
    (hK : c.terms.length ≤ S.card → K ≤ 16 * (S.card + 1)) (hc : Reach Γ ls K (c.toIneq ∈ ·))
    (hfc : Fits S c) (hops : (op :: ops).all PolOp.IsCP)
    (hlit : ∀ l, PolOp.lit l ∈ op :: ops → l.1 ∈ S)
    (hdb : ∀ e ∈ db, e.2.toIneq ∈ ls ∧ Fits S e.2)
    (hst₁ : ∀ d ∈ st₁, d.toIneq ∈ ls ∧ Fits S d)
    (h : polEval db ops (c :: st₁) = some st')
    (ih : ∀ ls₁, IsProof Γ ls₁ → ops.all PolOp.IsCP → (∀ l, PolOp.lit l ∈ ops → l.1 ∈ S) →
      (∀ e ∈ db, e.2.toIneq ∈ ls₁ ∧ Fits S e.2) → (∀ d ∈ c :: st₁, d.toIneq ∈ ls₁ ∧ Fits S d) →
      polEval db ops (c :: st₁) = some st' →
      Reach Γ ls₁ (16 * (S.card + 1) * ops.length)
        fun ls' => ∀ d ∈ st', d.toIneq ∈ ls' ∧ Fits S d) :
    Reach Γ ls (16 * (S.card + 1) * (op :: ops).length)
      fun ls' => ∀ d ∈ st', d.toIneq ∈ ls' ∧ Fits S d :=
  (hc.bind fun _ h₁ hs₁ hc₁ => ih _ h₁ (by simp_all)
    (fun _ hl => hlit _ (List.mem_cons_of_mem _ hl))
    (fun e he => ⟨hs₁.subset (hdb e he).1, (hdb e he).2⟩)
    (List.forall_mem_cons.2 ⟨⟨hc₁, hfc⟩,
      fun d hd => ⟨hs₁.subset (hst₁ d hd).1, (hst₁ d hd).2⟩⟩) h).le (by
    have := hK hfc.2
    rw [List.length_cons, Nat.mul_add_one (16 * (S.card + 1))]
    omega)

/-- **The operations of a `pol` step derive their constraints** in at most `16 (|S| + 1)` lines
each, when the literal axioms are on variables of `S` and the constraints of the database and of
the stack fit `S`. -/
private theorem polEval_reach {S : Finset ℕ} {db : List (ℕ × PBConstr)}
    (ops : List PolOp) (st st' : List PBConstr) (ls : List (Ineq ℕ)) (hls : IsProof Γ ls)
    (hops : ops.all PolOp.IsCP) (hlit : ∀ l, PolOp.lit l ∈ ops → l.1 ∈ S)
    (hdb : ∀ e ∈ db, e.2.toIneq ∈ ls ∧ Fits S e.2)
    (hst : ∀ c ∈ st, c.toIneq ∈ ls ∧ Fits S c) (h : polEval db ops st = some st') :
    Reach Γ ls (16 * (S.card + 1) * ops.length)
      fun ls' => ∀ c ∈ st', c.toIneq ∈ ls' ∧ Fits S c := by
  fun_induction polEval db ops st generalizing ls with
  | case1 => exact Reach.refl hls (Option.some.inj h ▸ hst)
  | case2 n ops st ih =>
    obtain ⟨c, hc, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 hc
    have he' := hdb e (List.mem_of_find?_eq_some he)
    exact polStep (fun _ => Nat.zero_le _) (Reach.refl hls he'.1) he'.2 hops hlit hdb hst h (ih e.2)
  | case3 l ops st ih =>
    have hl := hlit l List.mem_cons_self
    exact polStep (fun _ => by omega) (Reach.litAxiom hls l)
      ⟨by simpa [PBConstr.litAxiom, termVar] using hl,
        by simpa [PBConstr.litAxiom] using Finset.card_pos.2 ⟨_, hl⟩⟩ hops hlit hdb hst h ih
  | case4 ops c₂ c₁ st ih =>
    simp only [List.forall_mem_cons] at hst
    exact polStep (fun _ => by omega) (Reach.pbAdd hls hst.2.1.1 hst.1.1)
      (fits_normalize fun t ht => (List.mem_append.1 ht).elim (hst.2.1.2.1 t) (hst.1.2.1 t))
      hops hlit hdb hst.2.2 h ih
  | case5 k ops c st ih =>
    simp only [List.forall_mem_cons] at hst
    exact polStep (fun _ => by omega) (Reach.pbMul hls hst.1.1 (Nat.succ_pos k))
      (fits_normalize fun _ ht => by
        obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
        exact hst.1.2.1 t' ht') hops hlit hdb hst.2 h ih
  | case6 k ops c st ih =>
    simp only [List.forall_mem_cons] at hst
    have hn := fits_normalize hst.1.2.1
    have := hn.2
    exact polStep (fun _ => by omega) (Reach.pbDiv hls hst.1.1 (Nat.succ_pos k))
      (fits_normalize fun _ ht => by
        obtain ⟨t', ht', rfl⟩ := List.mem_map.1 ht
        exact hn.1 t' ht') hops hlit hdb hst.2 h ih
  | case7 => simp [PolOp.IsCP] at hops
  | case8 v ops c st ih =>
    simp only [List.forall_mem_cons] at hst
    have hn := fits_normalize hst.1.2.1
    have := hn.2
    exact polStep (fun _ => by omega) (Reach.pbWeaken hls hst.1.1 v)
      (fits_normalize fun t ht => hn.1 t (List.mem_of_mem_filter ht)) hops hlit hdb hst.2 h ih
  | case9 => cases h

/-- **The steps derive the database**, in at most `16 (|S| + 1)` lines per operation. -/
private theorem runSteps_reach {S : Finset ℕ} :
    ∀ (db : List (ℕ × PBConstr)) (n : ℕ) (ss : List Step) (db' : List (ℕ × PBConstr)) (n' : ℕ)
    (ls : List (Ineq ℕ)), IsProof Γ ls →
    ss.all Step.IsCP → (∀ ops, Step.pol ops ∈ ss → ∀ l, PolOp.lit l ∈ ops → l.1 ∈ S) →
    (∀ e ∈ db, e.2.toIneq ∈ ls ∧ Fits S e.2) → runSteps db n ss = some (db', n') →
    Reach Γ ls (16 * (S.card + 1) * opCount ss) fun ls' => ∀ e ∈ db', e.2.toIneq ∈ ls' ∧ Fits S e.2
  | _, _, [], _, _, _, hls, _, _, hdb, h =>
    Reach.refl hls ((Prod.mk.inj (Option.some.inj h)).1 ▸ hdb)
  | db, n, .pol ops :: ss, db', n', ls, hls, hss, hlit, hdb, h => by
    simp only [List.all_cons, Bool.and_eq_true, runSteps, runStep, Step.IsCP] at hss h
    cases hc : polEval db ops [] with
    | none => simp [hc] at h
    | some st =>
      rcases st with _ | ⟨c, _ | ⟨_, _⟩⟩ <;> simp only [hc, reduceCtorEq] at h
      rw [opCount_cons, Nat.mul_add]
      exact (polEval_reach ops [] [c] ls hls hss.1 (hlit ops List.mem_cons_self) hdb (by simp)
        hc).bind fun _ h₁ hs₁ hc₁ => runSteps_reach _ _ ss db' n' _ h₁ hss.2
          (fun ops hops => hlit ops (List.mem_cons_of_mem _ hops))
          (List.forall_mem_cons.2 ⟨hc₁ c List.mem_cons_self,
            fun e he => ⟨hs₁.subset (hdb e he).1, (hdb e he).2⟩⟩) h
  | db, n, .del ids :: ss, db', n', ls, hls, hss, hlit, hdb, h => by
    simp only [List.all_cons, Bool.and_eq_true, runSteps, runStep] at hss h
    split at h
    · rename_i db₁ n₁ h₁
      obtain ⟨-, rfl, rfl⟩ := by simpa using h₁
      exact (runSteps_reach _ _ ss db' n' ls hls hss.2
        (fun ops hops => hlit ops (List.mem_cons_of_mem _ hops))
        (fun e he => hdb e (List.mem_of_mem_filter he)) h).le (by simp [Step.opCount])
    · cases h
  | _, _, .rup _ _ :: _, _, _, _, _, hss, _, _, _
  | _, _, .rupSearch _ :: _, _, _, _, _, hss, _, _, _
  | _, _, .pbc _ _ _ :: _, _, _, _, _, hss, _, _, _ => by simp [Step.IsCP] at hss

/-- The hypotheses `F`, normalized, in at most `5 |S| + 6` lines each. -/
private theorem reach_normalize_hyps {S : Finset ℕ} :
    ∀ (F : List PBConstr), (∀ c ∈ F, c.toIneq ∈ Γ) → (∀ c ∈ F, ∀ t ∈ c.terms, termVar t ∈ S) →
    ∀ {ls : List (Ineq ℕ)}, IsProof Γ ls →
      Reach Γ ls ((5 * S.card + 6) * F.length)
        fun ls' => ∀ c ∈ F, c.normalize.toIneq ∈ ls' ∧ Fits S c.normalize
  | [], _, _, _, hls => Reach.refl hls (by simp)
  | c :: F, hΓ, hS, _, hls => by
    have hf := fits_normalize (hS c List.mem_cons_self)
    refine ((Reach.hyp hls (hΓ c List.mem_cons_self)).bind fun _ h₁ _ hc₁ =>
      (Reach.normalize h₁ hc₁).bind fun _ h₂ _ hc₂ =>
        (reach_normalize_hyps F (fun d hd => hΓ d (List.mem_cons_of_mem _ hd))
          (fun d hd => hS d (List.mem_cons_of_mem _ hd)) h₂).bind (k' := 0)
          fun _ h₃ hs₃ hF₃ =>
            Reach.refl h₃ (List.forall_mem_cons.2 ⟨⟨hs₃.subset hc₂, hf⟩, hF₃⟩)).le ?_
    have := hf.2
    rw [List.length_cons, Nat.mul_succ]
    omega

/-- **Cutting-planes proofs with a line count**: a checked VeriPB proof of `UNSAT` on `F` made of
`pol` steps without saturation and of deletions, whose literal axioms are on variables of `S`
when the constraints of `F` are, gives a cutting planes refutation of the inequalities of `F` with
at most `16 (|S| + 1) (|F| + m + 1)` lines, where `m` is the number of `pol` operations. A line
derived once is referenced again for free; the factor `|S| + 1` pays for the operations whose
translation adds a literal axiom per term: rounding-up division, weakening, a normalization that
clamps the degree at `0`, and the final contradiction. -/
theorem refutableInSize_of_check {F : List PBConstr} {P : Proof} {S : Finset ℕ}
    (h : check F P = true) (hP : P.steps.all Step.IsCP)
    (hF : ∀ c ∈ F, ∀ t ∈ c.terms, termVar t ∈ S)
    (hS : ∀ ops, Step.pol ops ∈ P.steps → ∀ l, PolOp.lit l ∈ ops → l.1 ∈ S) :
    RefutableInSize {I | ∃ c ∈ F, c.toIneq = I}
      (16 * (S.card + 1) * (F.length + opCount P.steps + 1)) := by
  rcases hrun : runSteps (initDb F) (F.length + 1) P.steps with _ | ⟨db, n⟩
  · simp [check, hrun] at h
  · simp only [check, hrun, namesContra, lookup, Option.any_eq_true, Option.map_eq_some_iff,
      decide_eq_true_eq] at h
    obtain ⟨_, ⟨e, he, rfl⟩, hcon⟩ := h
    have he' := List.mem_of_find?_eq_some he
    obtain ⟨ls, hls, -, hlen, hcontra⟩ :=
      (reach_normalize_hyps (Γ := {I | ∃ c ∈ F, c.toIneq = I}) F (fun c hc => ⟨c, hc, rfl⟩) hF
        IsProof.nil).bind fun _ h₁ _ hF₁ =>
        (runSteps_reach _ _ _ db n _ h₁ hP hS (fun _ he => by
          obtain ⟨⟨c, _⟩, hci, rfl⟩ := List.mem_map.1 he
          exact hF₁ c (List.fst_mem_of_mem_zipIdx hci)) hrun).bind (k' := 5 * S.card + 10)
          fun _ h₂ _ hdb =>
            (Reach.contra h₂ (hdb e he').1 hcon).le (by
              have := (hdb e he').2.2
              omega)
    refine ⟨ls, hls, hcontra, hlen.trans ?_⟩
    generalize hB : 16 * (S.card + 1) = B at *
    have : (5 * S.card + 6) * F.length ≤ B * F.length := Nat.mul_le_mul_right _ (by omega)
    rw [List.length_nil, Nat.zero_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

/-- The variables of the literal axioms of a step. -/
private def Step.litVars : Step → List ℕ
  | .pol ops => ops.filterMap fun
    | .lit l => some l.1
    | _ => none
  | _ => []

/-- **Cutting-planes proofs**: a checked VeriPB proof of `UNSAT` made of `pol` steps without
saturation and of deletions gives a cutting planes refutation of the inequalities of the
formula, with the line count of `Cslib.Logic.PL.VeriPB.refutableInSize_of_check` for the variables
of the formula and of the literal axioms of the proof. -/
theorem exists_isProof_contra_of_check {F : List PBConstr} {P : Proof} (h : check F P = true)
    (hP : P.steps.all Step.IsCP) :
    ∃ s, RefutableInSize {I | ∃ c ∈ F, c.toIneq = I} s :=
  ⟨_, refutableInSize_of_check (S := (F.flatMap fun c => c.terms.map termVar).toFinset ∪
      (P.steps.flatMap Step.litVars).toFinset) h hP
    (fun c hc _ ht => Finset.mem_union_left _ (List.mem_toFinset.2
      (List.mem_flatMap.2 ⟨c, hc, List.mem_map_of_mem ht⟩)))
    (fun _ hops _ hl => Finset.mem_union_right _ (List.mem_toFinset.2
      (List.mem_flatMap.2 ⟨_, hops, List.mem_filterMap.2 ⟨_, hl, rfl⟩⟩)))⟩

/-- **Cutting-planes proofs of CNFs**: for the clauses of a CNF, the refutation is one of
`φ.toIneqs`. -/
theorem exists_isProof_contra_of_check_cnf {φ : CNF ℕ} {P : Proof}
    (h : check (φ.map Clause.toPB) P = true) (hP : P.steps.all Step.IsCP) :
    ∃ s, RefutableInSize φ.toIneqs s :=
  CNF.toIneqs_eq_toPB φ ▸ exists_isProof_contra_of_check h hP

/-! ### No bound in steps and operations alone -/

/-- The constraint `x₀ + ⋯ + x_{w-1} ≥ w + 1`, a contradiction on `w` variables. -/
@[expose] def wideContra (w : ℕ) : PBConstr := ⟨(List.range w).map fun j => (1, (j, true)), w + 1⟩

private theorem nodup_termVar_wideContra (w : ℕ) : ((wideContra w).terms.map termVar).Nodup := by
  simpa [wideContra, List.map_map, Function.comp_def] using List.nodup_range

/-- **The kernel checker refutes `x₀ + ⋯ + x_{w-1} ≥ w + 1` with no steps**: the conclusion names
the constraint itself, a contradiction. -/
theorem check_wideContra (w : ℕ) : check [wideContra w] ⟨[], 1⟩ = true := by
  have hcon : (wideContra w).normalize.IsContradiction := by
    rw [normalize_of_nodup (nodup_termVar_wideContra w) (by simp [wideContra])]
    simp [IsContradiction, coeffSum, wideContra, Function.comp_def]
  simp [check, runSteps, initDb, namesContra, lookup, hcon]

/-- Without the axiom `-x_v ≥ -1`, every line of a cutting planes proof from
`x₀ + ⋯ + x_{w-1} ≥ w + 1` holds at the integer point with `x_v = 2` and every other variable
`1`, whose value is the value at the all-ones point plus the coefficient of `x_v`. -/
private theorem bound_le_of_isProof {w v : ℕ} (hv : v < w) {ls : List (Ineq ℕ)}
    (h : IsProof {I | ∃ c ∈ [wideContra w], c.toIneq = I} ls) :
    Ineq.leOne v ∉ ls → ∀ I ∈ ls, I.bound ≤ I.lhs (fun _ => true) + I.coeff v := by
  induction h
  · simp
  all_goals
    intro hnot
    simp only [List.mem_cons, not_or, forall_eq_or_imp] at hnot ⊢
    refine ⟨?_, ‹Ineq.leOne v ∉ _ → _› hnot.2⟩
  · rename_i hI _
    obtain ⟨_, rfl, rfl⟩ := by simpa using hI
    have hsub := lhs_sub_bound_toIneq (fun _ => true) (wideContra w)
    have hL : PBConstr.lhs (fun _ => true) (wideContra w).terms = w := by
      simp [PBConstr.lhs, termVal, Literal.eval, wideContra, Function.comp_def]
    have hcf : (wideContra w).toIneq.coeff v = 1 := by
      simpa [toIneq_eq, termCoeff] using cf_apply_of_nodup (nodup_termVar_wideContra w)
        (t := (1, (v, true))) (List.mem_map.2 ⟨v, List.mem_range.2 hv, rfl⟩)
    have hdeg : (wideContra w).degree = w + 1 := rfl
    rw [hL, hdeg] at hsub
    omega
  · simp only [bound_nonneg, lhs_nonneg, coeff_nonneg, Finsupp.single_apply]
    split_ifs <;> decide
  · rename_i u _
    simp [show u ≠ v from fun h => hnot.1 (h ▸ rfl)]
  · rename_i hI hJ ih
    have := ih hnot.2 _ hI
    have := ih hnot.2 _ hJ
    simp only [bound_add, lhs_add, coeff_add, add_apply]
    omega
  · rename_i c _ hI ih
    simpa only [bound_nsmul, lhs_nsmul, coeff_nsmul, smul_apply, nsmul_eq_mul, ← mul_add] using
      Int.mul_le_mul_of_nonneg_left (ih hnot.2 _ hI) (Int.natCast_nonneg c)
  · rename_i c hc hdvd hI ih
    rw [bound_div_le_iff hc, mul_add, ← lhs_of_coeff_eq_smul _ (smul_coeff_div hdvd).symm,
      coeff_div, Int.mul_ediv_cancel' (hdvd v)]
    exact ih hnot.2 _ hI

/-- **Every cutting planes refutation of `x₀ + ⋯ + x_{w-1} ≥ w + 1` has at least `w` lines**: it
uses the axiom `-x_v ≥ -1` for every `v < w`, since otherwise every line holds at the integer
point with `x_v = 2` and every other variable `1`, which satisfies the constraint and the other
axioms, and `0 ≥ 1` does not. -/
theorem le_of_refutableInSize_wideContra {w s : ℕ}
    (h : RefutableInSize {I | ∃ c ∈ [wideContra w], c.toIneq = I} s) : w ≤ s := by
  obtain ⟨ls, hls, hc, hlen⟩ := h
  have hsub : (List.range w).map Ineq.leOne ⊆ ls := fun _ hI => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hI
    by_contra hnot
    have := bound_le_of_isProof (List.mem_range.1 hv) hls hnot _ hc
    simp at this
  have hnd : ((List.range w).map (Ineq.leOne (V := ℕ))).Nodup :=
    List.nodup_range.map fun _ _ huv =>
      (Finsupp.single_left_inj (by decide : (-1 : ℤ) ≠ 0)).1 (congrArg Ineq.coeff huv)
  simpa only [List.length_map, List.length_range] using (hnd.subperm hsub).length_le.trans hlen

/-- **No size bound in steps and operations alone**: no function `g` bounds the number of lines of
a cutting planes refutation by `g (|F| + s + m)`, for every checked VeriPB proof of `UNSAT` on `F`
with `s` steps and `m` operations made of `pol` steps without saturation and of deletions. The
proof with no steps refuting `x₀ + ⋯ + x_{w-1} ≥ w + 1` needs `w` lines. So the line count of
`Cslib.Logic.PL.VeriPB.refutableInSize_of_check` must grow with the variables; on this family,
with `S = {0, …, w - 1}`, it is `32 (w + 1)` against the lower bound `w`. -/
theorem not_exists_refutableInSize_of_check :
    ¬ ∃ g : ℕ → ℕ, ∀ (F : List PBConstr) (P : Proof), check F P = true →
      P.steps.all Step.IsCP →
      RefutableInSize {I | ∃ c ∈ F, c.toIneq = I} (g (F.length + P.steps.length + opCount P.steps))
  := by
  rintro ⟨g, hg⟩
  have := le_of_refutableInSize_wideContra
    (hg [wideContra (g 1 + 1)] ⟨[], 1⟩ (check_wideContra _) rfl)
  simp only [List.length_singleton, List.length_nil, opCount_nil, Nat.add_zero] at this
  omega

end VeriPB

end

end Cslib.Logic.PL

end
