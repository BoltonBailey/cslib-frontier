/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege.Completeness
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Right-associated list connectives and sized `Frege` combinators

Provides shared right-associated `andList` (`[] ↦ ⊤`) and `orList` (`[] ↦ ⊥`) connectives on
`Cslib.Logic.PL.Frege.Formula V`, their evaluation, atom-occurrence, substitution, and sharp
symbol-size lemmas, and `Frege.DerivableInSymbolSize` combinators for `andList` introduction,
`orList` injection / `andList` elimination, and negated-disjunction projection.

## Main definitions

* `Cslib.Logic.PL.Frege.andList`: right-associated conjunction of a list of formulas (`[] ↦ ⊤`).
* `Cslib.Logic.PL.Frege.orList`: right-associated disjunction of a list of formulas (`[] ↦ ⊥`).

## Main results

* `Cslib.Logic.PL.Frege.eval_andList`, `Cslib.Logic.PL.Frege.eval_orList`: Boolean evaluation as
  `List.all` / `List.any`.
* `Cslib.Logic.PL.Frege.mem_atoms_andList_iff`, `Cslib.Logic.PL.Frege.mem_atoms_orList_iff`:
  atom membership characterizations.
* `Cslib.Logic.PL.Frege.subst_andList`, `Cslib.Logic.PL.Frege.subst_orList`: substitution
  distributes over `andList` and `orList`.
* `Cslib.Logic.PL.Frege.size_andList`, `Cslib.Logic.PL.Frege.size_orList`,
  `Cslib.Logic.PL.Frege.size_le_andList`, `Cslib.Logic.PL.Frege.size_le_orList`,
  `Cslib.Logic.PL.Frege.size_andList_le`, `Cslib.Logic.PL.Frege.size_orList_le`: exact formula
  sizes and lower/upper bounds.
* `Cslib.Logic.PL.Frege.derivableInSymbolSize_andList_of_forall`,
  `Cslib.Logic.PL.Frege.derivableInSymbolSize_listConnective_mem`,
  `Cslib.Logic.PL.Frege.derivableInSymbolSize_orList_elim_of_forall`,
  `Cslib.Logic.PL.Frege.derivableInSymbolSize_not_orList_imp_not_mem`: `DerivableInSymbolSize`
  combinators.
-/

public section

namespace Cslib.Logic.PL.Frege

open Formula

/-! ### List conjunction and list disjunction -/

/-- Right-associated conjunction of a list of formulas (`[] ↦ ⊤`). -/
@[expose] def andList {V : Type*} : List (Formula V) → Formula V
  | [] => ⊤
  | φ :: fs => .and φ (andList fs)

/-- Right-associated disjunction of a list of formulas (`[] ↦ ⊥`). -/
@[expose] def orList {V : Type*} : List (Formula V) → Formula V
  | [] => ⊥
  | φ :: fs => .or φ (orList fs)

/-- Boolean evaluation of `andList fs` equals `fs.all` of each formula's evaluation. -/
@[simp] theorem eval_andList {V : Type*} (σ : V → Bool) (fs : List (Formula V)) :
    (andList fs).eval σ = fs.all (fun φ => φ.eval σ) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih => simp only [andList, Proposition.eval_and_bool, List.all_cons, ih]

/-- Boolean evaluation of `orList fs` equals `fs.any` of each formula's evaluation. -/
@[simp] theorem eval_orList {V : Type*} (σ : V → Bool) (fs : List (Formula V)) :
    (orList fs).eval σ = fs.any (fun φ => φ.eval σ) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih => simp only [orList, Proposition.eval_or_bool, List.any_cons, ih]

/-- An atom occurs in `andList fs` iff it occurs in some member formula `φ ∈ fs`. -/
theorem mem_atoms_andList_iff {V : Type*} {fs : List (Formula V)} {v : V} :
    v ∈ (andList fs).atoms ↔ ∃ φ ∈ fs, v ∈ φ.atoms := by
  induction fs with
  | nil => simp [andList, Top.top, Proposition.verum, Proposition.atoms]
  | cons φ fs ih =>
    simp only [andList, Proposition.atoms, List.mem_append, List.mem_cons, exists_eq_or_imp, ih]

/-- An atom occurs in `orList fs` iff it occurs in some member formula `φ ∈ fs`. -/
theorem mem_atoms_orList_iff {V : Type*} {fs : List (Formula V)} {v : V} :
    v ∈ (orList fs).atoms ↔ ∃ φ ∈ fs, v ∈ φ.atoms := by
  induction fs with
  | nil => simp [orList, Bot.bot, Proposition.atoms]
  | cons φ fs ih =>
    simp only [orList, Proposition.atoms, List.mem_append, List.mem_cons, exists_eq_or_imp, ih]

/-- Substitution distributes over `andList`. -/
theorem subst_andList {α β : Type*} (f : α → Formula β) (fs : List (Formula α)) :
    (andList fs).subst f = andList (fs.map (Proposition.subst f)) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih => change Proposition.and _ _ = _; rw [ih]; rfl

/-- Substitution distributes over `orList`. -/
theorem subst_orList {α β : Type*} (f : α → Formula β) (fs : List (Formula α)) :
    (orList fs).subst f = orList (fs.map (Proposition.subst f)) := by
  induction fs with
  | nil => rfl
  | cons φ fs ih => change Proposition.or _ _ = _; rw [ih]; rfl

/-- Exact formula size of `andList fs`: `proofSize fs + fs.length + 3`. -/
theorem size_andList {V : Type*} (fs : List (Formula V)) :
    (andList fs).size = proofSize fs + fs.length + 3 := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    simp only [andList, Proposition.size, proofSize_cons, List.length_cons, ih]
    omega

/-- Exact formula size of `orList fs`: `proofSize fs + fs.length + 1`. -/
theorem size_orList {V : Type*} (fs : List (Formula V)) :
    (orList fs).size = proofSize fs + fs.length + 1 := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    simp only [orList, Proposition.size, proofSize_cons, List.length_cons, ih]
    omega

/-- Every member of `fs` has formula size at most `(andList fs).size`. -/
theorem size_le_andList {V : Type*} {fs : List (Formula V)} {a : Formula V} (ha : a ∈ fs) :
    a.size ≤ (andList fs).size := by
  induction fs with
  | nil => cases ha
  | cons φ fs ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · simp only [andList, Proposition.size]; omega
    · have := ih ha'; simp only [andList, Proposition.size]; omega

/-- Every member of `fs` has formula size at most `(orList fs).size`. -/
theorem size_le_orList {V : Type*} {fs : List (Formula V)} {a : Formula V} (ha : a ∈ fs) :
    a.size ≤ (orList fs).size := by
  induction fs with
  | nil => cases ha
  | cons φ fs ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · simp only [orList, Proposition.size]; omega
    · have := ih ha'; simp only [orList, Proposition.size]; omega

/-- Sharp linear formula-size upper bound for `orList xs` given a uniform per-element bound `M`. -/
theorem size_orList_le {V : Type*} {M : ℕ} {xs : List (Formula V)}
    (hxs : ∀ a ∈ xs, a.size ≤ M) :
    (orList xs).size ≤ xs.length * (M + 1) + 1 := by
  have h1 := size_orList xs
  have h2 := proofSize_le_mul hxs
  rw [Nat.mul_add, mul_one]
  omega

/-- Sharp linear formula-size upper bound for `andList xs` given a uniform per-element bound `M`. -/
theorem size_andList_le {V : Type*} {M : ℕ} {xs : List (Formula V)}
    (hxs : ∀ a ∈ xs, a.size ≤ M) :
    (andList xs).size ≤ xs.length * (M + 1) + 3 := by
  have h1 := size_andList xs
  have h2 := proofSize_le_mul hxs
  rw [Nat.mul_add, mul_one]
  omega

/-! ### `DerivableInSymbolSize` list-connective combinators -/

/-- Derive `⊥ → T` (ex falso quodlibet) in `Frege` of symbol size `≤ 20 * (T.size + 3)`. -/
private theorem derivableInSymbolSize_efq {V : Type*} (Γ : List (Formula V)) (T : Formula V) :
    DerivableInSymbolSize Γ (imp ⊥ T) (20 * (T.size + 3)) :=
  ((DerivableInSymbolSize.dAx (.k ⊥ (Proposition.neg T))).trans
    (DerivableInSymbolSize.dAx (.dne T))).mono
    (by simp only [Proposition.size]; omega)

/-- Disjunction elimination over `orList xs` in `Frege` with explicit symbol-size bound. -/
theorem derivableInSymbolSize_orList_elim_of_forall {V : Type*} {Γ : List (Formula V)}
    {T : Formula V} (xs : List (Formula V)) (M : ℕ)
    (h : ∀ x ∈ xs, DerivableInSymbolSize Γ (imp x T) M) :
    DerivableInSymbolSize Γ (imp (orList xs) T)
      (xs.length * (M + 10 * ((orList xs).size + T.size + 3)) + 20 * (T.size + 3)) := by
  induction xs with
  | nil =>
    exact (derivableInSymbolSize_efq Γ T).mono (by simp)
  | cons x ys ih =>
    have hstep := (DerivableInSymbolSize.dAx (Γ := Γ) (.orElim x (orList ys) T)).dMp2
      (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine hstep.mono ?_
    have hmono : ys.length * (M + 10 * ((orList ys).size + T.size + 3)) ≤
        ys.length * (M + 10 * ((orList (x :: ys)).size + T.size + 3)) :=
      Nat.mul_le_mul_left _ (by simp only [orList, Proposition.size]; omega)
    simp only [orList, Proposition.size, List.length_cons, Nat.add_mul, one_mul] at hmono ⊢
    omega

/-- Given `Frege` proofs of every `φ ∈ fs` of symbol size at most `M`, derive `andList fs` by
folding `Frege.IsAxiom.andIntro` in at most
`fs.length * (M + 10 * (proofSize fs + fs.length + 3)) + 85` symbols. -/
theorem derivableInSymbolSize_andList_of_forall {V : Type*} {Γ : List (Formula V)}
    (fs : List (Formula V)) (M : ℕ) (hfs : ∀ φ ∈ fs, DerivableInSymbolSize Γ φ M) :
    DerivableInSymbolSize Γ (andList fs)
      (fs.length * (M + 10 * (proofSize fs + fs.length + 3)) + 85) := by
  induction fs with
  | nil =>
    exact (DerivableInLinesAndFormulaSize.id (⊥ : Formula V)).derivableInSymbolSize.mono
      (by simp [Proposition.size])
  | cons φ fs ih =>
    have h := (DerivableInSymbolSize.dAx (Γ := Γ) (.andIntro φ (andList fs))).dMp2
      (hfs φ List.mem_cons_self) (ih fun ψ hψ => hfs ψ (List.mem_cons_of_mem _ hψ))
    refine h.mono ?_
    have hsz_tl := size_andList fs
    have hmono : fs.length * (M + 10 * (proofSize fs + fs.length + 3)) ≤
        fs.length * (M + 10 * (proofSize (φ :: fs) + (φ :: fs).length + 3)) :=
      Nat.mul_le_mul_left _ (by simp only [proofSize_cons, List.length_cons]; omega)
    simp only [Proposition.size, proofSize_cons, List.length_cons, Nat.add_mul, one_mul]
      at hmono ⊢
    omega

/-- Polarity-generic list-connective projection/injection in `Frege`: derives `andList xs → a`
(`isOr = false`) or `a → orList xs` (`isOr = true`) for any `a ∈ xs` in at most
`25 * (xs.length + 1) * ((fold xs).size + 1)` symbols. -/
theorem derivableInSymbolSize_listConnective_mem (isOr : Bool) {V : Type*} (Γ xs : List (Formula V))
    {a : Formula V} (ha : a ∈ xs) :
    let fold : List (Formula V) → Formula V := match isOr with | true => orList | false => andList
    let goal : Formula V := match isOr with | true => imp a (fold xs) | false => imp (fold xs) a
    DerivableInSymbolSize Γ goal (25 * (xs.length + 1) * ((fold xs).size + 1)) := by
  induction xs with
  | nil => cases ha
  | cons φ xs ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · cases isOr
      all_goals
        first
          | refine (DerivableInSymbolSize.dAx (.andElimL a (andList xs))).mono ?_
          | refine (DerivableInSymbolSize.dAx (.orIntroL a (orList xs))).mono ?_
        dsimp only [andList, orList]
        simp only [List.length_cons, Proposition.size]
        nlinarith
    · have hstep {A B : Formula V} {s : ℕ} (hBA : B.size ≤ A.size)
          (hs : s ≤ 25 * (xs.length + 1) * (B.size + 1) + 23 * A.size + 17) :
          s ≤ 25 * (xs.length + 1 + 1) * (A.size + 1) := by
        have h1 := Nat.mul_le_mul_left (25 * (xs.length + 1)) (Nat.add_le_add_right hBA 1)
        nlinarith
      cases isOr
      · dsimp only at ih ⊢
        have htl : (andList xs).size ≤ (andList (φ :: xs)).size := by
          simp only [andList, Proposition.size]; omega
        exact ((DerivableInSymbolSize.dAx (.andElimR φ (andList xs))).trans (ih ha')).mono
          (hstep htl (by
            have : (andList (φ :: xs)).size = φ.size + (andList xs).size + 1 := rfl
            have := size_le_andList ha'
            simp only [Proposition.size]; omega))
      · dsimp only at ih ⊢
        have htl : (orList xs).size ≤ (orList (φ :: xs)).size := by
          simp only [orList, Proposition.size]; omega
        exact ((ih ha').trans (DerivableInSymbolSize.dAx (.orIntroR φ (orList xs)))).mono
          (hstep htl (by
            have : (orList (φ :: xs)).size = φ.size + (orList xs).size + 1 := rfl
            have := size_le_orList ha'
            simp only [Proposition.size]; omega))

/-- From `¬(orList fs)`, derive `¬a` for any `a ∈ fs` in
`(tautBound 2 11 + 30) * (fs.length + 1) * ((orList fs).size + 1)` `Frege` symbols, via
`derivableInSymbolSize_listConnective_mem true` and `derivableInSymbolSize_tautSubst`. -/
theorem derivableInSymbolSize_not_orList_imp_not_mem {V : Type*} (Γ fs : List (Formula V))
    {a : Formula V} (ha : a ∈ fs) :
    DerivableInSymbolSize Γ (imp (Proposition.neg (orList fs)) (Proposition.neg a))
      ((tautBound 2 11 + 30) * (fs.length + 1) * ((orList fs).size + 1)) := by
  have h₁ : DerivableInSymbolSize Γ (imp a (orList fs))
      (25 * (fs.length + 1) * ((orList fs).size + 1)) :=
    derivableInSymbolSize_listConnective_mem true Γ fs ha
  have hcp : DerivableInSymbolSize Γ (imp (imp a (orList fs))
      (imp (Proposition.neg (orList fs)) (Proposition.neg a)))
      (tautBound 2 11 * ((orList fs).size + 1)) :=
    derivableInSymbolSize_tautSubst (Γ := Γ)
      (imp (imp (var 0) (var 1)) (imp (Proposition.neg (var 1)) (Proposition.neg (var 0))))
      (allBool_eq_true_iff.1 (by decide)) ![a, orList fs] (M := (orList fs).size)
      (fun i => by
        fin_cases i
        · exact size_le_orList ha
        · exact le_rfl)
  refine (hcp.dMp h₁).mono ?_
  have ha_sz := size_le_orList ha
  have h1 : tautBound 2 11 * ((orList fs).size + 1) ≤
      tautBound 2 11 * (fs.length + 1) * ((orList fs).size + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h2 : (imp (Proposition.neg (orList fs)) (Proposition.neg a)).size ≤
      5 * ((orList fs).size + 1) := by
    simp only [Proposition.size]; omega
  have h3 : 5 * ((orList fs).size + 1) ≤ 5 * (fs.length + 1) * ((orList fs).size + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  nlinarith

end Cslib.Logic.PL.Frege
