/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.ExtendedFrege
public import CslibFrontier.Logics.Propositional.Frege.ListConnectives
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit Propositional Reflection Principle for Resolution (`RFN(Res)`) in Extended Frege

Formulates the explicit propositional reflection principle `rfnResolution n m s hs` for `s`-line
Resolution refutations of `m`-clause CNFs over `n` variables, proves that `rfnResolution` is a
propositional tautology (`EF.eval_rfnResolution_eq_true`), and constructs explicit
polynomial-symbol-size `O((n + m + s + 1) ^ 8)` Extended Frege (`EF`) proofs of `rfnResolution`
(`EF.derivableInSize_rfnResolution`) using `2 + s` fresh extension atoms to keep the inductive
line-truth invariants of constant formula size.

## Scope and citation note

This module formalizes explicit non-uniform polynomial-symbol-size `EF` derivations of the
propositional reflection principle `RFN(Resolution)` following the reflection-based proof strategy
of [Cook1975], [CookReckhow1979], [Krajicek1995], and [Krajicek2019]. Instantiating the general
non-uniform reflection-implies-simulation theorem (`EF.proofSystem_simulates_of_hasPolyReflection`)
with these proofs yields non-uniform `EF.proofSystem.Simulates Resolution.proofSystem` in
`CslibFrontier.Computability.Complexity.ProofSystem.ResolutionReflection`; uniform polynomial-time
proof translation (`PSimulates`) via `PV`-provable soundness remains open. Paper citations identify
the classical sources of the reflection principle; specific theorem-level locators in those texts
were not directly consulted.

## Main definitions

* `Cslib.Logic.PL.EF.ResRFNVar`, `Cslib.Logic.PL.EF.ResRFNVar.toNat`: variable namespace for
  `rfnResolution` and its injective `ℕ` encoding.
* `Cslib.Logic.PL.EF.resClauseSatOf`, `Cslib.Logic.PL.EF.resCnfSatFormula`: bit-matrix clause and
  CNF satisfaction formulas.
* `Cslib.Logic.PL.EF.resSameClause`, `Cslib.Logic.PL.EF.resIsResolventOf`,
  `Cslib.Logic.PL.EF.resStepValidFormula`, `Cslib.Logic.PL.EF.resEmptyLineFormula`,
  `Cslib.Logic.PL.EF.resProofValidFormula`: propositional encoding of Resolution refutation
  validity.
* `Cslib.Logic.PL.EF.rfnResolution`: `resProofValidFormula n m s hs → resCnfSatFormula n m s → ⊥`.
* `Cslib.Logic.PL.EF.isResBitVar`, `Cslib.Logic.PL.EF.isResBaseVar`: atom classifiers separating
  literal-bit and assignment atoms from `EF` extension atoms.

## Main results

* `Cslib.Logic.PL.EF.eval_rfnResolution_eq_true`: `rfnResolution n m s hs` is a tautology.
* `Cslib.Logic.PL.EF.size_resProofValidFormula_le`: `O((n + m + s + 1) ^ 5)` formula-size bound.
* `Cslib.Logic.PL.EF.isResBitVar_of_mem_atoms_proofValid`,
  `Cslib.Logic.PL.EF.isResBaseVar_of_mem_atoms_proofValid`,
  `Cslib.Logic.PL.EF.isResBaseVar_of_mem_atoms_cnfSat`: atom classification for `rfnResolution`.
* `Cslib.Logic.PL.EF.derivableInSize_rfnResolution`: explicit `O((n + m + s + 1) ^ 8)`-symbol
  closed `EF` proofs of `rfnResolution n m s hs`.

## References

* [S. A. Cook, *Feasibly constructive proofs and the propositional calculus*][Cook1975]
* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
* [J. Krajíček, *Bounded arithmetic, propositional logic, and complexity theory*][Krajicek1995]
* [J. Krajíček, *The Cook-Reckhow definition*][Krajicek2019]
-/

public section

namespace Cslib.Logic.PL.EF

open Cslib.Logic.PL Frege Formula

/-! ### Variable namespace, Resolution reflection formulas, and semantic evaluation -/

/-- Variable namespace for the explicit propositional reflection principle `rfnResolution` on
`s`-line Resolution proofs of `m`-clause CNFs over `n` variables, with `2 + s` extension
atoms (`extValid`, `extSat`, `extLine t`). -/
inductive ResRFNVar (n m s : ℕ) : Type
  /-- Positive occurrence of variable `i` in initial clause `j`. -/
  | posInit (j : Fin m) (i : Fin n)
  /-- Negative occurrence of variable `i` in initial clause `j`. -/
  | negInit (j : Fin m) (i : Fin n)
  /-- Positive occurrence of variable `i` in proof line `t`. -/
  | posLine (t : Fin s) (i : Fin n)
  /-- Negative occurrence of variable `i` in proof line `t`. -/
  | negLine (t : Fin s) (i : Fin n)
  /-- Truth assignment bit `α(i)`. -/
  | val (i : Fin n)
  /-- Fresh extension atom abbreviating `resProofValidFormula`. -/
  | extValid
  /-- Fresh extension atom abbreviating `resCnfSatFormula`. -/
  | extSat
  /-- Fresh extension atom abbreviating clause satisfaction of proof line `t`. -/
  | extLine (t : Fin s)
  deriving DecidableEq

/-- Canonical injective embedding `ResRFNVar n m s → ℕ` sending `val i` to `i.val`. -/
def ResRFNVar.toNat {n m s : ℕ} : ResRFNVar n m s → ℕ
  | .val i => i.val
  | .posInit j i => n + Nat.pair 0 (Nat.pair j.val i.val)
  | .negInit j i => n + Nat.pair 1 (Nat.pair j.val i.val)
  | .posLine t i => n + Nat.pair 2 (Nat.pair t.val i.val)
  | .negLine t i => n + Nat.pair 3 (Nat.pair t.val i.val)
  | .extValid => n + Nat.pair 4 0
  | .extSat => n + Nat.pair 5 0
  | .extLine t => n + Nat.pair 6 t.val

/-- `ResRFNVar.toNat` is injective. -/
theorem ResRFNVar.toNat_injective {n m s : ℕ} :
    Function.Injective (ResRFNVar.toNat (n := n) (m := m) (s := s)) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [ResRFNVar.toNat, Nat.add_left_cancel_iff, Nat.pair_eq_pair] at h
  all_goals first
    | rfl
    | exact congrArg ResRFNVar.val (Fin.ext h)
    | exact congrArg₂ _ (Fin.ext h.2.1) (Fin.ext h.2.2)
    | exact congrArg _ (Fin.ext h.2)
    | exact absurd h.1 (by decide)
    | exact absurd h (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right _ _)))
    | exact absurd h.symm (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.le_add_right _ _)))

/-- Clause-satisfaction formula for a bit-encoded clause `(p, q)` under assignment `val`. -/
@[expose] def resClauseSatOf {n m s : ℕ} (p q : Fin n → ResRFNVar n m s) :
    Formula (ResRFNVar n m s) :=
  orList <| (List.finRange n).map fun i =>
    .or (.and (var (p i)) (var (.val i)))
      (.and (var (q i)) (Proposition.neg (var (.val i))))

/-- Conjunction asserting that `val` satisfies all `m` initial clauses. -/
@[expose] def resCnfSatFormula (n m s : ℕ) : Formula (ResRFNVar n m s) :=
  andList <| (List.finRange m).map fun j =>
    resClauseSatOf (.posInit j) (.negInit j)

/-- Propositional assertion that clause `(pC, qC)` subsumes (contains every literal of)
clause `(pA, qA)`. -/
@[expose] def resSameClause {n m s : ℕ} (pA qA pC qC : Fin n → ResRFNVar n m s) :
    Formula (ResRFNVar n m s) :=
  andList <| (List.finRange n).map fun i =>
    .and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i)))

/-- Propositional assertion that clause `(pC, qC)` is a weakening-sound resolvent of `(pA, qA)` and
`(pB, qB)` on pivot variable `v` (retaining `-v` from `A`, `+v` from `B`, and all non-pivot
literals from `A` and `B`, without requiring the pivot literals to occur in `A` or `B`). -/
@[expose] def resIsResolventOf {n m s : ℕ}
    (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v : Fin n) :
    Formula (ResRFNVar n m s) :=
  andList <| (List.finRange n).map fun i =>
    if i = v then
      .and (imp (var (qA i)) (var (qC i))) (imp (var (pB i)) (var (pC i)))
    else
      .and (.and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i))))
        (.and (imp (var (pB i)) (var (pC i))) (imp (var (qB i)) (var (qC i))))

/-- Propositional assertion that proof line `t` contains either a weakening of an initial clause
`j : Fin m` or a weakening-sound resolvent of two earlier lines `a, b < t` on some pivot
`v : Fin n`. -/
@[expose] def resStepValidFormula {n m s : ℕ} (t : Fin s) : Formula (ResRFNVar n m s) :=
  .or
    (orList <| (List.finRange m).map fun j =>
      resSameClause (.posInit j) (.negInit j) (.posLine t) (.negLine t))
    (orList <| (List.finRange t.val).flatMap fun a =>
      (List.finRange t.val).flatMap fun b =>
        (List.finRange n).map fun v =>
          resIsResolventOf
            (.posLine ⟨a.val, a.isLt.trans t.isLt⟩) (.negLine ⟨a.val, a.isLt.trans t.isLt⟩)
            (.posLine ⟨b.val, b.isLt.trans t.isLt⟩) (.negLine ⟨b.val, b.isLt.trans t.isLt⟩)
            (.posLine t) (.negLine t) v)

/-- Propositional assertion that proof line `t` is the empty clause (all literal bits `false`). -/
@[expose] def resEmptyLineFormula {n m s : ℕ} (t : Fin s) : Formula (ResRFNVar n m s) :=
  andList <| (List.finRange n).map fun i =>
    .and (Proposition.neg (var (.posLine t i))) (Proposition.neg (var (.negLine t i)))

/-- Propositional assertion that lines `0, …, s - 1` form a valid Resolution refutation of the
`m`-clause CNF encoded by `(posInit, negInit)` ending with the empty clause at line `s - 1`. -/
@[expose] def resProofValidFormula (n m s : ℕ) (hs : 0 < s) : Formula (ResRFNVar n m s) :=
  .and (andList <| (List.finRange s).map resStepValidFormula)
    (resEmptyLineFormula ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)

/-- **Explicit propositional reflection principle for Resolution (`RFN(Res)`)**: asserts that no
truth assignment makes `resProofValidFormula n m s hs` and `resCnfSatFormula n m s` simultaneously
`true`. -/
@[expose] def rfnResolution (n m s : ℕ) (hs : 0 < s) : Formula (ResRFNVar n m s) :=
  imp (resProofValidFormula n m s hs) (imp (resCnfSatFormula n m s) ⊥)

/-- Boolean evaluation characterization of `resClauseSatOf`. -/
theorem eval_resClauseSatOf {n m s : ℕ} (p q : Fin n → ResRFNVar n m s)
    (σ : ResRFNVar n m s → Bool) :
    (resClauseSatOf p q).eval σ = true ↔
      ∃ i : Fin n, (σ (p i) = true ∧ σ (.val i) = true) ∨
        (σ (q i) = true ∧ σ (.val i) = false) := by
  simp only [resClauseSatOf, eval_orList, List.any_eq_true, List.mem_map, List.mem_finRange,
    true_and, exists_exists_eq_and, Proposition.eval_or_bool, Proposition.eval_and_bool,
    Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_bot_bool,
    Proposition.eval_atom_bool, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true']

/-- Boolean evaluation characterization of `resSameClause`. -/
theorem eval_resSameClause {n m s : ℕ} (pA qA pC qC : Fin n → ResRFNVar n m s)
    (σ : ResRFNVar n m s → Bool) :
    (resSameClause pA qA pC qC).eval σ = true ↔
      ∀ i : Fin n, (σ (pA i) = true → σ (pC i) = true) ∧ (σ (qA i) = true → σ (qC i) = true) := by
  simp only [resSameClause, eval_andList, List.all_eq_true, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, Proposition.eval_and_bool,
    Proposition.eval_imp_bool, Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true']
  refine forall_congr' fun i => and_congr ?_ ?_ <;>
    (cases σ (pA i) <;> cases σ (pC i) <;> cases σ (qA i) <;> cases σ (qC i) <;> simp)

/-- Boolean evaluation characterization of `resIsResolventOf`. -/
theorem eval_resIsResolventOf {n m s : ℕ} (pA qA pB qB pC qC : Fin n → ResRFNVar n m s)
    (v : Fin n) (σ : ResRFNVar n m s → Bool) :
    (resIsResolventOf pA qA pB qB pC qC v).eval σ = true ↔
      (σ (qA v) = true → σ (qC v) = true) ∧ (σ (pB v) = true → σ (pC v) = true) ∧
      ∀ i : Fin n, i ≠ v →
        (σ (pA i) = true → σ (pC i) = true) ∧ (σ (qA i) = true → σ (qC i) = true) ∧
        (σ (pB i) = true → σ (pC i) = true) ∧ (σ (qB i) = true → σ (qC i) = true) := by
  have himp : ∀ a b : Bool, (a = false ∨ b = true) ↔ (a = true → b = true) := by
    intro a b; cases a <;> cases b <;> simp
  simp only [resIsResolventOf, eval_andList, List.all_eq_true, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff]
  constructor
  · intro h
    have hv := h v
    simp only [↓reduceIte, Proposition.eval_and_bool, Proposition.eval_imp_bool,
      Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', himp] at hv
    refine ⟨hv.1, hv.2, fun i hi => ?_⟩
    have hi' := h i
    simp only [hi, ↓reduceIte, Proposition.eval_and_bool, Proposition.eval_imp_bool,
      Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', himp] at hi'
    exact ⟨hi'.1.1, hi'.1.2, hi'.2.1, hi'.2.2⟩
  · rintro ⟨hqv, hpv, hne⟩ i
    by_cases hiv : i = v
    · subst hiv
      simp only [↓reduceIte, Proposition.eval_and_bool, Proposition.eval_imp_bool,
        Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', himp]
      exact ⟨hqv, hpv⟩
    · simp only [hiv, ↓reduceIte, Proposition.eval_and_bool, Proposition.eval_imp_bool,
        Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', himp]
      obtain ⟨h1, h2, h3, h4⟩ := hne i hiv
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩

/-- Boolean evaluation characterization of `resEmptyLineFormula`. -/
theorem eval_resEmptyLineFormula {n m s : ℕ} (t : Fin s) (σ : ResRFNVar n m s → Bool) :
    (resEmptyLineFormula t).eval σ = true ↔
      ∀ i : Fin n, σ (.posLine t i) = false ∧ σ (.negLine t i) = false := by
  simp only [resEmptyLineFormula, eval_andList, List.all_eq_true, List.mem_map, List.mem_finRange,
    true_and, forall_exists_index, forall_apply_eq_imp_iff, Proposition.eval_and_bool,
    Proposition.neg, Proposition.eval_imp_bool, Proposition.eval_bot_bool,
    Proposition.eval_atom_bool, Bool.and_eq_true, Bool.or_false, Bool.not_eq_true']

/-- `rfnResolution n m s hs` is a propositional tautology for all `n, m` and `s > 0`. -/
theorem eval_rfnResolution_eq_true {n m s : ℕ} (hs : 0 < s) (σ : ResRFNVar n m s → Bool) :
    (rfnResolution n m s hs).eval σ = true := by
  simp only [rfnResolution, Proposition.eval_imp_bool, Proposition.eval_bot_bool, Bool.or_eq_true,
    Bool.not_eq_true']
  by_cases hVal : (resProofValidFormula n m s hs).eval σ = true
  · right
    by_cases hSat : (resCnfSatFormula n m s).eval σ = true
    · exfalso
      simp only [resProofValidFormula, Proposition.eval_and_bool, Bool.and_eq_true,
        eval_andList, List.all_eq_true, List.mem_map, List.mem_finRange, true_and,
        forall_exists_index, forall_apply_eq_imp_iff] at hVal
      obtain ⟨hSteps, hEmpty⟩ := hVal
      rw [eval_resEmptyLineFormula] at hEmpty
      simp only [resCnfSatFormula, eval_andList, List.all_eq_true, List.mem_map,
        List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff] at hSat
      have hInd : ∀ t : ℕ, (ht : t < s) →
          (resClauseSatOf (.posLine ⟨t, ht⟩) (.negLine ⟨t, ht⟩)).eval σ = true := by
        intro t
        induction t using Nat.strong_induction_on with
        | ind t ih =>
          intro ht
          have hst := hSteps ⟨t, ht⟩
          simp only [resStepValidFormula, Proposition.eval_or_bool, Bool.or_eq_true, eval_orList,
            List.any_eq_true, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hst
          rcases hst with ⟨_, ⟨j, rfl⟩, hSame⟩ | ⟨_, ⟨a, b, v, rfl⟩, hRes⟩
          · rw [eval_resSameClause] at hSame
            obtain ⟨i, hi⟩ := (eval_resClauseSatOf _ _ σ).1 (hSat j)
            exact (eval_resClauseSatOf _ _ σ).2 ⟨i,
              hi.imp (fun h => ⟨(hSame i).1 h.1, h.2⟩) (fun h => ⟨(hSame i).2 h.1, h.2⟩)⟩
          · obtain ⟨hqv, hpv, hne⟩ := (eval_resIsResolventOf _ _ _ _ _ _ _ σ).1 hRes
            cases hv : σ (.val v)
            · obtain ⟨i, hi⟩ := (eval_resClauseSatOf _ _ σ).1 (ih a.val a.isLt (a.isLt.trans ht))
              refine (eval_resClauseSatOf _ _ σ).2 ⟨i, ?_⟩
              by_cases hiv : i = v
              · subst hiv; rcases hi with ⟨_, htrue⟩ | ⟨hq, hfalse⟩
                · exact absurd (hv.symm.trans htrue) (by decide)
                · exact Or.inr ⟨hqv hq, hfalse⟩
              · exact hi.imp (fun h => ⟨(hne i hiv).1 h.1, h.2⟩)
                  (fun h => ⟨(hne i hiv).2.1 h.1, h.2⟩)
            · obtain ⟨i, hi⟩ := (eval_resClauseSatOf _ _ σ).1 (ih b.val b.isLt (b.isLt.trans ht))
              refine (eval_resClauseSatOf _ _ σ).2 ⟨i, ?_⟩
              by_cases hiv : i = v
              · subst hiv; rcases hi with ⟨hp, htrue⟩ | ⟨_, hfalse⟩
                · exact Or.inl ⟨hpv hp, htrue⟩
                · exact absurd (hv.symm.trans hfalse) (by decide)
              · exact hi.imp (fun h => ⟨(hne i hiv).2.2.1 h.1, h.2⟩)
                  (fun h => ⟨(hne i hiv).2.2.2 h.1, h.2⟩)
      obtain ⟨i, ⟨hp, _⟩ | ⟨hq, _⟩⟩ :=
        (eval_resClauseSatOf _ _ σ).1 (hInd (s - 1) (Nat.sub_lt hs Nat.one_pos))
      · exact absurd ((hEmpty i).1.symm.trans hp) (by decide)
      · exact absurd ((hEmpty i).2.symm.trans hq) (by decide)
    · left; exact Bool.eq_false_iff.2 hSat
  · left; exact Bool.eq_false_iff.2 hVal

/-! ### Formula size bounds and atom classification -/

private theorem scale_mul_le {s C a c B : ℕ} (hs : s ≤ C * a) (ha : a ≤ c * B) :
    s ≤ c * C * B :=
  hs.trans ((Nat.mul_le_mul_left C ha).trans (by ring_nf; exact le_rfl))

private theorem scale_mul_sq_coef_le {s C a b c B : ℕ}
    (hs : s ≤ C * a * b) (ha : a ≤ B) (hb : b ≤ c * B) : s ≤ c * C * B ^ 2 :=
  scale_mul_le (by rw [← mul_assoc]; exact hs)
    ((Nat.mul_le_mul ha hb).trans (by ring_nf; exact le_rfl))

private theorem size_resClauseSatOf_le {n m s : ℕ} (p q : Fin n → ResRFNVar n m s) :
    (resClauseSatOf p q).size ≤ 12 * n + 1 := by
  unfold resClauseSatOf
  refine (Frege.size_orList_le (M := 11) fun φ hφ => ?_).trans (by simp; omega)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  simp only [Proposition.size]; omega

private theorem size_resCnfSatFormula_le (n m s : ℕ) :
    (resCnfSatFormula n m s).size ≤ 14 * (m + 1) * (n + 1) := by
  unfold resCnfSatFormula
  refine (Frege.size_andList_le (M := 12 * n + 1) fun φ hφ => ?_).trans ?_
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ; exact size_resClauseSatOf_le _ _
  · simp only [List.length_map, List.length_finRange]; nlinarith

private theorem size_resSameClause_le {n m s : ℕ} (pA qA pC qC : Fin n → ResRFNVar n m s) :
    (resSameClause pA qA pC qC).size ≤ 10 * n + 3 := by
  unfold resSameClause
  refine (Frege.size_andList_le (M := 9) fun φ hφ => ?_).trans (by simp; omega)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  simp only [Proposition.size]; omega

private theorem size_resIsResolventOf_le {n m s : ℕ}
    (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v : Fin n) :
    (resIsResolventOf pA qA pB qB pC qC v).size ≤ 18 * n + 3 := by
  unfold resIsResolventOf
  refine (Frege.size_andList_le (M := 17) fun φ hφ => ?_).trans (by simp; omega)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  split_ifs <;> simp only [Proposition.size] <;> omega

private theorem size_resEmptyLineFormula_le {n m s : ℕ} (t : Fin s) :
    (resEmptyLineFormula (n := n) (m := m) (s := s) t).size ≤ 10 * n + 3 := by
  unfold resEmptyLineFormula
  refine (Frege.size_andList_le (M := 9) fun φ hφ => ?_).trans (by simp; omega)
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hφ
  simp only [Proposition.size]; omega

private theorem length_resStep_right_le {n m s : ℕ} (t : Fin s) :
    ((List.finRange t.val).flatMap fun a =>
      (List.finRange t.val).flatMap fun b =>
        (List.finRange n).map fun v =>
          resIsResolventOf (n := n) (m := m) (s := s)
            (.posLine ⟨a.val, a.isLt.trans t.isLt⟩) (.negLine ⟨a.val, a.isLt.trans t.isLt⟩)
            (.posLine ⟨b.val, b.isLt.trans t.isLt⟩) (.negLine ⟨b.val, b.isLt.trans t.isLt⟩)
            (.posLine t) (.negLine t) v).length ≤ s * s * n := by
  refine (List.length_flatMap_le (k := t.val * n) fun a _ => ?_).trans ?_
  · refine (List.length_flatMap_le (k := n) fun b _ => ?_).trans (by simp)
    simp only [List.length_map, List.length_finRange]; exact le_rfl
  · rw [List.length_finRange]
    have ht : t.val ≤ s := Nat.le_of_lt t.isLt
    exact (Nat.mul_le_mul ht (Nat.mul_le_mul_right n ht)).trans (by ring_nf; exact le_rfl)

private theorem size_resStep_left_le {n m s : ℕ} (t : Fin s) :
    (orList ((List.finRange m).map fun j =>
      resSameClause (n := n) (m := m) (s := s) (.posInit j) (.negInit j)
        (.posLine t) (.negLine t))).size ≤ 15 * (n + m + s + 1) ^ 4 := by
  refine (Frege.size_orList_le (M := 10 * n + 3) fun φ hφ => ?_).trans ?_
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hφ; exact size_resSameClause_le _ _ _ _
  · simp only [List.length_map, List.length_finRange]
    let N := n + m + s + 1
    have h1 : m * (10 * n + 3 + 1) + 1 ≤ 15 * N ^ 2 := by
      have : m * n ≤ N * N := Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega)
      rw [sq]; dsimp only [N] at this ⊢; nlinarith
    have h2 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right (by dsimp only [N]; omega) (by omega)
    exact h1.trans (Nat.mul_le_mul_left 15 h2)

private theorem size_resStep_right_le {n m s : ℕ} (t : Fin s) :
    (orList ((List.finRange t.val).flatMap fun a =>
      (List.finRange t.val).flatMap fun b =>
        (List.finRange n).map fun v =>
          resIsResolventOf (n := n) (m := m) (s := s)
            (.posLine ⟨a.val, a.isLt.trans t.isLt⟩) (.negLine ⟨a.val, a.isLt.trans t.isLt⟩)
            (.posLine ⟨b.val, b.isLt.trans t.isLt⟩) (.negLine ⟨b.val, b.isLt.trans t.isLt⟩)
            (.posLine t) (.negLine t) v)).size ≤ 24 * (n + m + s + 1) ^ 4 := by
  refine (Frege.size_orList_le (M := 18 * n + 3) fun φ hφ => ?_).trans ?_
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hφ
    obtain ⟨a, b, v, rfl⟩ := hφ; exact size_resIsResolventOf_le _ _ _ _ _ _ _
  · have hlen := length_resStep_right_le (n := n) (m := m) (s := s) t
    let N := n + m + s + 1
    have h1N4 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ (by dsimp only [N]; omega)
    have h1 : s * s ≤ N ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega)
    have h2 : n * (18 * n + 4) ≤ 22 * N ^ 2 := by
      have hnn : n * n ≤ N * N :=
        Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega)
      rw [sq]; dsimp only [N] at hnn ⊢; nlinarith
    have h3 : (s * s * n) * (18 * n + 4) ≤ 22 * N ^ 4 := by
      calc (s * s * n) * (18 * n + 4) = (s * s) * (n * (18 * n + 4)) := by ring
        _ ≤ N ^ 2 * (22 * N ^ 2) := Nat.mul_le_mul h1 h2
        _ = 22 * N ^ 4 := by ring
    have hmul : _ * (18 * n + 3 + 1) ≤ (s * s * n) * (18 * n + 4) := Nat.mul_le_mul_right _ hlen
    change _ ≤ 24 * N ^ 4; omega

private theorem size_resStepValidFormula_le {n m s : ℕ} (t : Fin s) :
    (resStepValidFormula (n := n) (m := m) (s := s) t).size ≤ 40 * (n + m + s + 1) ^ 4 := by
  unfold resStepValidFormula
  simp only [Proposition.size]
  have hL := size_resStep_left_le (n := n) (m := m) (s := s) t
  have hR := size_resStep_right_le (n := n) (m := m) (s := s) t
  have h1N4 : 1 ≤ (n + m + s + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  omega

/-- Quintic size bound `≤ 60 * (n + m + s + 1) ^ 5` on `resProofValidFormula`. -/
theorem size_resProofValidFormula_le (n m s : ℕ) (hs : 0 < s) :
    (resProofValidFormula n m s hs).size ≤ 60 * (n + m + s + 1) ^ 5 := by
  let N := n + m + s + 1
  let xs := (List.finRange s).map (resStepValidFormula (n := n) (m := m) (s := s))
  have hsteps := Frege.size_andList xs
  have hss := Frege.proofSize_le_mul (L := xs) (w := 40 * N ^ 4) fun φ hφ => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hφ
    exact size_resStepValidFormula_le t
  have hlen : xs.length = s := by simp [xs]
  rw [hlen] at hsteps hss
  have hempty := size_resEmptyLineFormula_le (n := n) (m := m) (s := s)
    ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  have hmul : s * (40 * N ^ 4) ≤ 40 * N ^ 5 := by
    calc s * (40 * N ^ 4) = 40 * (s * N ^ 4) := by ring
      _ ≤ 40 * (N * N ^ 4) :=
          Nat.mul_le_mul_left 40 (Nat.mul_le_mul_right _ (by dsimp only [N]; omega))
      _ = 40 * N ^ 5 := by ring
  have hN5 : N ≤ N ^ 5 := Nat.le_self_pow (by decide) N
  change (Proposition.and (andList xs)
    (resEmptyLineFormula ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)).size ≤ 60 * N ^ 5
  simp only [Proposition.size]
  have : s + 3 + (10 * n + 3) + 1 ≤ 20 * N := by dsimp only [N]; omega
  omega

/-- Predicate distinguishing clause/proof-line literal-bit atoms from assignment and extension
atoms. -/
@[expose] def isResBitVar {n m s : ℕ} : ResRFNVar n m s → Bool
  | .posInit _ _ | .negInit _ _ | .posLine _ _ | .negLine _ _ => true
  | .val _ | .extValid | .extSat | .extLine _ => false

/-- Predicate distinguishing non-extension base atoms (literal bits and `val`) from `EF` extension
atoms (`extValid`, `extSat`, `extLine`). -/
@[expose] def isResBaseVar {n m s : ℕ} : ResRFNVar n m s → Bool
  | .val _ => true
  | v => isResBitVar v

/-- Every atom occurring in `resProofValidFormula n m s hs` is a clause/proof-line literal bit
(excluding `val` and all `EF` extension atoms). -/
theorem isResBitVar_of_mem_atoms_proofValid {n m s : ℕ} {hs : 0 < s}
    {v : ResRFNVar n m s} (hv : v ∈ (resProofValidFormula n m s hs).atoms) :
    isResBitVar v = true := by
  simp only [resProofValidFormula, Proposition.atoms, List.mem_append] at hv
  rcases hv with hSteps | hEmpty
  · simp only [mem_atoms_andList_iff, List.mem_map, List.mem_finRange, true_and] at hSteps
    obtain ⟨_, ⟨t, rfl⟩, hvt⟩ := hSteps
    simp only [resStepValidFormula, Proposition.atoms, List.mem_append, mem_atoms_orList_iff,
      List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at hvt
    rcases hvt with ⟨_, ⟨j, rfl⟩, hvs⟩ | ⟨_, ⟨a, b, w, rfl⟩, hvr⟩
    · simp only [resSameClause, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
        true_and] at hvs
      obtain ⟨_, ⟨i, rfl⟩, hvi⟩ := hvs
      simp only [Proposition.atoms, List.mem_append, List.mem_singleton] at hvi
      rcases hvi with (rfl | rfl) | (rfl | rfl) <;> rfl
    · simp only [resIsResolventOf, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
        true_and] at hvr
      obtain ⟨_, ⟨i, rfl⟩, hvi⟩ := hvr
      split_ifs at hvi
      · simp only [Proposition.atoms, List.mem_append, List.mem_singleton] at hvi
        rcases hvi with (rfl | rfl) | (rfl | rfl) <;> rfl
      · simp only [Proposition.atoms, List.mem_append, List.mem_singleton] at hvi
        rcases hvi with ((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl)) <;> rfl
  · simp only [resEmptyLineFormula, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
      true_and] at hEmpty
    obtain ⟨_, ⟨i, rfl⟩, hvi⟩ := hEmpty
    simp only [Proposition.atoms, List.append_nil, List.mem_append, List.mem_singleton] at hvi
    rcases hvi with rfl | rfl <;> rfl

/-- Every atom occurring in `resProofValidFormula n m s hs` is a non-extension base atom. -/
theorem isResBaseVar_of_mem_atoms_proofValid {n m s : ℕ} {hs : 0 < s}
    {v : ResRFNVar n m s} (hv : v ∈ (resProofValidFormula n m s hs).atoms) :
    isResBaseVar v = true := by
  have hb := isResBitVar_of_mem_atoms_proofValid hv
  cases v <;> simp_all [isResBitVar, isResBaseVar]

private theorem isResBaseVar_of_mem_atoms_clauseSat {n m s : ℕ} {p q : Fin n → ResRFNVar n m s}
    (hp : ∀ i, isResBaseVar (p i) = true) (hq : ∀ i, isResBaseVar (q i) = true)
    {v : ResRFNVar n m s} (hv : v ∈ (resClauseSatOf p q).atoms) : isResBaseVar v = true := by
  simp only [resClauseSatOf, mem_atoms_orList_iff, List.mem_map, List.mem_finRange, true_and] at hv
  obtain ⟨_, ⟨i, rfl⟩, hvi⟩ := hv
  simp only [Proposition.atoms, List.append_nil, List.mem_append, List.mem_singleton] at hvi
  rcases hvi with (rfl | rfl) | (rfl | rfl)
  · exact hp i
  · rfl
  · exact hq i
  · rfl

/-- Every atom of `resCnfSatFormula n m s` is a non-extension base atom. -/
theorem isResBaseVar_of_mem_atoms_cnfSat {n m s : ℕ} {v : ResRFNVar n m s}
    (hv : v ∈ (resCnfSatFormula n m s).atoms) : isResBaseVar v = true := by
  simp only [resCnfSatFormula, mem_atoms_andList_iff, List.mem_map, List.mem_finRange,
    true_and] at hv
  obtain ⟨_, ⟨j, rfl⟩, hvj⟩ := hv
  exact isResBaseVar_of_mem_atoms_clauseSat (fun _ => rfl) (fun _ => rfl) hvj

/-! ### Shared `Frege` schemas and polynomial-size transfer lemmas -/

private theorem frege_res_orList_elim_pow3 {V : Type*} {Γ xs : List (Formula V)} {T : Formula V}
    {C_br n k₁ k₂ : ℕ} (hlen : xs.length = n)
    (h10 : 10 * ((orList xs).size + T.size + 3) ≤ k₁ * (n + 1) ^ 2)
    (h20 : 20 * (T.size + 3) ≤ k₂ * (n + 1) ^ 3)
    (hbr : ∀ x ∈ xs, Frege.DerivableInSymbolSize Γ (imp x T) (C_br * (n + 1) ^ 2)) :
    Frege.DerivableInSymbolSize Γ (imp (orList xs) T) ((C_br + k₁ + k₂) * (n + 1) ^ 3) := by
  refine (Frege.derivableInSymbolSize_orList_elim_of_forall xs (C_br * (n + 1) ^ 2) hbr).mono ?_
  rw [hlen]
  have hmul : n * (C_br * (n + 1) ^ 2 + 10 * ((orList xs).size + T.size + 3)) ≤
      (C_br + k₁) * (n + 1) ^ 3 := by
    calc _ ≤ (n + 1) * (C_br * (n + 1) ^ 2 + k₁ * (n + 1) ^ 2) :=
          Nat.mul_le_mul (by omega) (Nat.add_le_add_left h10 _)
      _ = (C_br + k₁) * (n + 1) ^ 3 := by ring
  have hring : (C_br + k₁) * (n + 1) ^ 3 + k₂ * (n + 1) ^ 3 =
      (C_br + k₁ + k₂) * (n + 1) ^ 3 := by ring
  omega

private theorem frege_orList_elim_pow7 {V : Type*} {Γ xs : List (Formula V)} {T : Formula V}
    {C_b N : ℕ} (hN1 : 1 ≤ N) (hlen : xs.length ≤ N ^ 3)
    (hsz : (orList xs).size ≤ 40 * N ^ 4) (hT : T.size ≤ 5)
    (hbr : ∀ x ∈ xs, Frege.DerivableInSymbolSize Γ (imp x T) (C_b * N ^ 3)) :
    Frege.DerivableInSymbolSize Γ (imp (orList xs) T) ((C_b + 800) * N ^ 7) := by
  refine (Frege.derivableInSymbolSize_orList_elim_of_forall xs (C_b * N ^ 3) hbr).mono ?_
  have hN34 : N ^ 3 ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
  have h1N4 : 1 ≤ N ^ 4 := Nat.one_le_pow _ _ hN1
  have h1N7 : 1 ≤ N ^ 7 := Nat.one_le_pow _ _ hN1
  have h2 : C_b * N ^ 3 + 10 * ((orList xs).size + T.size + 3) ≤ (C_b + 500) * N ^ 4 := by
    have hca : C_b * N ^ 3 ≤ C_b * N ^ 4 := Nat.mul_le_mul_left C_b hN34
    have hring : C_b * N ^ 4 + 500 * N ^ 4 = (C_b + 500) * N ^ 4 := by ring
    omega
  have h3 : xs.length * (C_b * N ^ 3 + 10 * ((orList xs).size + T.size + 3)) ≤
      (C_b + 500) * N ^ 7 := by
    calc _ ≤ N ^ 3 * ((C_b + 500) * N ^ 4) := Nat.mul_le_mul hlen h2
      _ = (C_b + 500) * N ^ 7 := by ring
  have hring : (C_b + 500) * N ^ 7 + 200 * N ^ 7 ≤ (C_b + 800) * N ^ 7 := by
    calc _ = (C_b + 700) * N ^ 7 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem exists_frege_resClauseSat_intro :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (p q : Fin n → ResRFNVar n m s) (i : Fin n),
      Frege.DerivableInSymbolSize Γ
        (imp (Proposition.or (Proposition.and (var (p i)) (var (.val i)))
          (Proposition.and (var (q i)) (Proposition.neg (var (.val i)))))
          (resClauseSatOf p q))
        (C * (n + 1) ^ 2) := by
  refine ⟨14 * 25, fun {n m s} Γ p q i => ?_⟩
  have hszC := size_resClauseSatOf_le p q
  have h := Frege.derivableInSymbolSize_listConnective_mem true Γ
    ((List.finRange n).map fun i =>
      .or (.and (var (p i)) (var (.val i))) (.and (var (q i)) (Proposition.neg (var (.val i)))))
    (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  refine h.mono ?_
  simp only [List.length_map, List.length_finRange]
  exact scale_mul_sq_coef_le le_rfl le_rfl (by change (resClauseSatOf p q).size + 1 ≤ _; omega)

private theorem frege_res_orList_elim_flip_pow3 :
    ∃ C : ℕ, ∀ {V : Type*} {Γ xs : List (Formula V)} {H R : Formula V} {C_br n : ℕ},
      xs.length = n → (orList xs).size ≤ 12 * n + 1 → H.size ≤ 10 * n + 3 → R.size ≤ 12 * n + 1 →
      (∀ x ∈ xs, Frege.DerivableInSymbolSize Γ (imp x (imp H R)) (C_br * (n + 1) ^ 2)) →
      Frege.DerivableInSymbolSize Γ (imp H (imp (orList xs) R)) ((C_br + C) * (n + 1) ^ 3) := by
  let ψfl : Formula (Fin 3) :=
    imp (imp (var 0) (imp (var 1) (var 2))) (imp (var 1) (imp (var 0) (var 2)))
  let Cfl := Frege.tautBound 3 ψfl.size
  refine ⟨15 * Cfl + 1000, fun {V} {Γ xs H R C_br n} hlen hxs hH hR hbr => ?_⟩
  have hpow3 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) (n + 1)
  have hTsz : (imp H R).size ≤ 22 * n + 5 := by simp only [Proposition.size]; omega
  have hor := frege_res_orList_elim_pow3 (xs := xs) (n := n) (k₁ := 400) (k₂ := 500)
    hlen (by nlinarith) (by omega) hbr
  let Mf := 12 * n + 10
  have hfl : Frege.DerivableInSymbolSize Γ
      (imp (imp (orList xs) (imp H R)) (imp H (imp (orList xs) R))) (Cfl * (Mf + 1)) :=
    Frege.derivableInSymbolSize_tautSubst (Γ := Γ) ψfl (Frege.allBool_eq_true_iff.1 (by decide))
      ![orList xs, H, R] (M := Mf) (fun k => by fin_cases k <;> dsimp [Mf] <;> omega)
  refine (hfl.dMp hor).mono ?_
  have hFl1 : Cfl * (Mf + 1) ≤ 15 * Cfl * (n + 1) ^ 3 :=
    scale_mul_le le_rfl (by dsimp only [Mf]; omega)
  simp only [Proposition.size]
  have hring : (C_br + 400 + 500) * (n + 1) ^ 3 + 15 * Cfl * (n + 1) ^ 3 + 100 * (n + 1) ^ 3 =
      (C_br + (15 * Cfl + 1000)) * (n + 1) ^ 3 := by ring
  omega

private theorem exists_frege_resSameClause_transfer :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (pA qA pC qC : Fin n → ResRFNVar n m s),
      Frege.DerivableInSymbolSize Γ
        (imp (resSameClause pA qA pC qC) (imp (resClauseSatOf pA qA) (resClauseSatOf pC qC)))
        (C * (n + 1) ^ 3) := by
  obtain ⟨Coi, hCoi⟩ := exists_frege_resClauseSat_intro
  let ψs1 : Formula (Fin 5) :=
    imp (.and (imp (var 0) (var 2)) (imp (var 1) (var 3)))
      (imp (.or (.and (var 0) (var 4)) (.and (var 1) (Proposition.neg (var 4))))
        (.or (.and (var 2) (var 4)) (.and (var 3) (Proposition.neg (var 4)))))
  let Cs1 := Frege.tautBound 5 ψs1.size
  let prems : List (Formula (Fin 5)) :=
    [imp (var 0) (var 1), imp (var 1) (imp (var 2) (var 3)), imp (var 3) (var 4)]
  let concl : Formula (Fin 5) := imp (var 2) (imp (var 0) (var 4))
  let Cs2 := Frege.tautBound 5 (imps prems concl).size +
    (imps prems concl).size * (prems.length + 1)
  obtain ⟨Cfl, hCfl⟩ := frege_res_orList_elim_flip_pow3
  let C_br : ℕ := 12 * 25 + Coi + 2 * Cs1 + 16 * Cs2
  refine ⟨C_br + Cfl, fun {n m s} Γ pA qA pC qC => ?_⟩
  let H := resSameClause pA qA pC qC
  let satC := resClauseSatOf pC qC
  have hHsz : H.size ≤ 10 * n + 3 := size_resSameClause_le pA qA pC qC
  have hCsz : satC.size ≤ 12 * n + 1 := size_resClauseSatOf_le pC qC
  refine hCfl (by simp) (size_resClauseSatOf_le pA qA) hHsz hCsz fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  let cond_i := Proposition.and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i)))
  let itemA_i := Proposition.or (Proposition.and (var (pA i)) (var (.val i)))
    (Proposition.and (var (qA i)) (Proposition.neg (var (.val i))))
  let itemC_i := Proposition.or (Proposition.and (var (pC i)) (var (.val i)))
    (Proposition.and (var (qC i)) (Proposition.neg (var (.val i))))
  have h1 : Frege.DerivableInSymbolSize Γ (imp H cond_i) (25 * (n + 1) * (H.size + 1)) := by
    simpa only [H, resSameClause, List.length_map, List.length_finRange] using
      Frege.derivableInSymbolSize_listConnective_mem false Γ
        ((List.finRange n).map fun i =>
          Proposition.and (imp (var (pA i)) (var (pC i))) (imp (var (qA i)) (var (qC i))))
        (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  have h3 : Frege.DerivableInSymbolSize Γ (imp cond_i (imp itemA_i itemC_i)) (Cs1 * (1 + 1)) :=
    Frege.derivableInSymbolSize_tautSubst (Γ := Γ) ψs1 (Frege.allBool_eq_true_iff.1 (by decide))
      ![var (pA i), var (qA i), var (pC i), var (qC i), var (.val i)] (M := 1)
      (fun k => by fin_cases k <;> exact le_rfl)
  refine (Frege.DerivableInSymbolSize.of_taut [] prems concl
    (Frege.allBool_eq_true_iff.1 (by decide))
    ![H, cond_i, itemA_i, itemC_i, satC] (M := 12 * n + 15)
    (fun k => by fin_cases k <;> dsimp [cond_i, itemA_i, itemC_i, Proposition.size] <;> omega)
    (by simp) (.cons h1 (.cons h3 (.cons (hCoi Γ pC qC i) .nil)))).mono ?_
  have h1' : 25 * (n + 1) * (H.size + 1) ≤ 12 * 25 * (n + 1) ^ 2 :=
    scale_mul_sq_coef_le le_rfl le_rfl (by omega)
  have h3' : Cs1 * (1 + 1) ≤ 2 * Cs1 * (n + 1) ^ 2 := scale_mul_le le_rfl (by nlinarith)
  have h4' : Cs2 * (12 * n + 15 + 1) ≤ 16 * Cs2 * (n + 1) ^ 2 := scale_mul_le le_rfl (by nlinarith)
  simp only [List.sum_cons, List.sum_nil, add_zero, List.nil_append]
  dsimp only [C_br, Cs2] at h4' ⊢
  nlinarith

/-- Polarity-generic soundness of resolution in `Frege`: from satisfaction of the side clause
(`B` for `pol = true`, `A` for `pol = false`), the pivot literal (`+v` or `-v`), and
`resIsResolventOf`, derives satisfaction of the resolvent `C` in `O((n + 1) ^ 3)` symbols. -/
private theorem exists_frege_resIsResolventOf_pol (pol : Bool) :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v : Fin n),
      Frege.DerivableInSymbolSize Γ
        (imp (resClauseSatOf (match pol with | true => pB | false => pA)
              (match pol with | true => qB | false => qA))
          (imp (match pol with | true => var (.val v) | false => Proposition.neg (var (.val v)))
            (imp (resIsResolventOf pA qA pB qB pC qC v) (resClauseSatOf pC qC))))
        (C * (n + 1) ^ 3) := by
  obtain ⟨Coi, hCoi⟩ := exists_frege_resClauseSat_intro
  let body : Formula (Fin 5) :=
    imp (.or (.and (var 0) (var 4)) (.and (var 1) (Proposition.neg (var 4))))
      (.or (.and (var 2) (var 4)) (.and (var 3) (Proposition.neg (var 4))))
  let ψpiv : Formula (Fin 5) := if pol then imp (imp (var 0) (var 2)) (imp (var 4) body)
    else imp (imp (var 1) (var 3)) (imp (Proposition.neg (var 4)) body)
  let ψnp : Formula (Fin 6) :=
    imp (.and (imp (var 0) (var 2)) (imp (var 1) (var 3)))
      (imp (var 5)
        (imp (.or (.and (var 0) (var 4)) (.and (var 1) (Proposition.neg (var 4))))
          (.or (.and (var 2) (var 4)) (.and (var 3) (Proposition.neg (var 4))))))
  let premsComb : List (Formula (Fin 7)) :=
    [imp (var 0) (.and (var 1) (var 2)),
     imp (if pol then var 2 else var 1) (imp (var 3) (imp (var 4) (var 5))),
     imp (var 5) (var 6)]
  let conclComb : Formula (Fin 7) := imp (var 4) (imp (var 3) (imp (var 0) (var 6)))
  let Cpiv := Frege.tautBound 5 ψpiv.size
  let Cnp := Frege.tautBound 6 ψnp.size
  let Ccomb := Frege.tautBound 7 (imps premsComb conclComb).size +
    (imps premsComb conclComb).size * (premsComb.length + 1)
  let Cstep := max Cpiv Cnp
  let C_br := 20 * 25 + Coi + 4 * Cstep + 22 * Ccomb
  refine ⟨C_br + 1500, fun {n m s} Γ pA qA pB qB pC qC v => ?_⟩
  let pS := match pol with | true => pB | false => pA
  let qS := match pol with | true => qB | false => qA
  let pivLit : Formula (ResRFNVar n m s) :=
    match pol with | true => var (.val v) | false => Proposition.neg (var (.val v))
  let H := resIsResolventOf pA qA pB qB pC qC v
  let satC := resClauseSatOf pC qC
  have hHsz : H.size ≤ 18 * n + 3 := size_resIsResolventOf_le ..
  have hSsz := size_resClauseSatOf_le pS qS
  have hCsz : satC.size ≤ 12 * n + 1 := size_resClauseSatOf_le ..
  have hpiv_sz : pivLit.size ≤ 3 := by cases pol <;> simp [pivLit, Proposition.size]
  have hnsq : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by decide) (n + 1)
  have hpow3 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) (n + 1)
  have hψcomb : ∀ σ : Fin 7 → Bool, (imps ([] ++ premsComb) conclComb).eval σ = true := fun σ => by
    cases pol <;> simp only [premsComb, conclComb, List.nil_append, imps_cons, imps_nil,
      Proposition.eval_imp_bool, Proposition.eval_and_bool, Proposition.eval_atom_bool,
      Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.not_eq_true'] <;> grind
  have h := frege_res_orList_elim_pow3 (n := n) (C_br := C_br) (k₁ := 600) (k₂ := 900)
    (xs := (List.finRange n).map fun i => .or (.and (var (pS i)) (var (.val i)))
      (.and (var (qS i)) (Proposition.neg (var (.val i))))) (by simp)
    (by
      change 10 * ((resClauseSatOf pS qS).size + (imp pivLit (imp H satC)).size + 3) ≤ _
      simp only [Proposition.size]
      exact (by omega : _ ≤ 600 * (n + 1)).trans (Nat.mul_le_mul_left 600 hnsq))
    (by simp only [Proposition.size]; omega) fun x hx => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
      let itemS := Proposition.or (.and (var (pS i)) (var (.val i)))
        (.and (var (qS i)) (Proposition.neg (var (.val i))))
      let itemC := Proposition.or (.and (var (pC i)) (var (.val i)))
        (.and (var (qC i)) (Proposition.neg (var (.val i))))
      have h1raw := Frege.derivableInSymbolSize_listConnective_mem false Γ
        ((List.finRange n).map fun k =>
          if k = v then .and (imp (var (qA k)) (var (qC k))) (imp (var (pB k)) (var (pC k)))
          else .and (.and (imp (var (pA k)) (var (pC k))) (imp (var (qA k)) (var (qC k))))
            (.and (imp (var (pB k)) (var (pC k))) (imp (var (qB k)) (var (qC k)))))
        (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
      simp only [List.length_map, List.length_finRange] at h1raw
      have hcombine : ∀ {c₁ c₂ : Formula (ResRFNVar n m s)}, c₁.size ≤ 10 → c₂.size ≤ 10 →
          Frege.DerivableInSymbolSize Γ (imp H (.and c₁ c₂)) (25 * (n + 1) * (H.size + 1)) →
          Frege.DerivableInSymbolSize Γ (imp (if pol then c₂ else c₁)
            (imp pivLit (imp itemS itemC))) (Cstep * 4) →
          Frege.DerivableInSymbolSize Γ (imp itemS (imp pivLit (imp H satC)))
            (C_br * (n + 1) ^ 2) :=
        fun {c₁ c₂} hc₁ hc₂ h1 h3 => by
          let env : Fin 7 → Formula (ResRFNVar n m s) := ![H, c₁, c₂, pivLit, itemS, itemC, satC]
          have hprems : List.Forall₂
              (fun p s => Frege.DerivableInSymbolSize Γ (Proposition.subst env p) s)
              premsComb [25 * (n + 1) * (H.size + 1), Cstep * 4, Coi * (n + 1) ^ 2] := by
            cases pol <;> exact .cons h1 (.cons h3 (.cons (hCoi Γ pC qC i) .nil))
          refine (Frege.DerivableInSymbolSize.of_taut [] premsComb conclComb hψcomb env
            (M := 18 * n + 20)
            (fun k => by fin_cases k <;> dsimp [env, itemS, itemC, Proposition.size] <;> omega)
            (by simp) hprems).mono ?_
          rw [List.sum_cons, List.sum_cons, List.sum_cons, List.sum_nil, add_zero, List.nil_append]
          exact (Nat.add_le_add (Nat.add_le_add
            (scale_mul_sq_coef_le (C := 25) le_rfl le_rfl (by omega : H.size + 1 ≤ 20 * (n + 1)))
            (Nat.add_le_add (scale_mul_le (C := Cstep) le_rfl (by nlinarith : 4 ≤ 4 * (n + 1) ^ 2))
              le_rfl))
            (scale_mul_le (C := Ccomb) le_rfl
              (by nlinarith : 18 * n + 20 + 1 ≤ 22 * (n + 1) ^ 2))).trans_eq
            (by dsimp only [C_br]; ring)
      by_cases hiv : i = v
      · subst hiv
        simp only [↓reduceIte] at h1raw
        refine hcombine (by simp [Proposition.size]) (by simp [Proposition.size]) h1raw ?_
        have h := (Frege.derivableInSymbolSize_tautSubst (Γ := Γ) ψpiv
          (Frege.allBool_eq_true_iff.1 (by cases pol <;> decide))
          ![var (pS i), var (qS i), var (pC i), var (qC i), var (.val i)] (M := 1)
          (fun k => by fin_cases k <;> exact le_rfl)).mono
          (Nat.mul_le_mul (le_max_left Cpiv Cnp) (by decide : 1 + 1 ≤ 4))
        cases pol <;> exact h
      · simp only [hiv, ↓reduceIte] at h1raw
        refine hcombine (by simp [Proposition.size]) (by simp [Proposition.size]) h1raw ?_
        have h := (Frege.derivableInSymbolSize_tautSubst (Γ := Γ) ψnp
          (Frege.allBool_eq_true_iff.1 (by decide))
          ![var (pS i), var (qS i), var (pC i), var (qC i), var (.val i), pivLit] (M := 3)
          (fun k => by fin_cases k <;> dsimp [Proposition.size] <;> omega)).mono
          (Nat.mul_le_mul_right 4 (le_max_right Cpiv Cnp))
        cases pol <;> exact h
  cases pol <;> exact h

private theorem exists_frege_resIsResolventOf_transfer :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s)))
      (pA qA pB qB pC qC : Fin n → ResRFNVar n m s) (v : Fin n),
      Frege.DerivableInSymbolSize Γ
        (imp (resIsResolventOf pA qA pB qB pC qC v)
          (imp (resClauseSatOf pA qA) (imp (resClauseSatOf pB qB) (resClauseSatOf pC qC))))
        (C * (n + 1) ^ 3) := by
  obtain ⟨Cpos, hCpos⟩ := exists_frege_resIsResolventOf_pol true
  obtain ⟨Cneg, hCneg⟩ := exists_frege_resIsResolventOf_pol false
  let prems : List (Formula (Fin 5)) :=
    [imp (var 3) (imp (var 0) (imp (var 1) (var 4))),
     imp (var 2) (imp (Proposition.neg (var 0)) (imp (var 1) (var 4)))]
  let concl : Formula (Fin 5) := imp (var 1) (imp (var 2) (imp (var 3) (var 4)))
  let Cmerge := Frege.tautBound 5 (imps prems concl).size +
    (imps prems concl).size * (prems.length + 1)
  refine ⟨Cpos + Cneg + 25 * Cmerge, fun {n m s} Γ pA qA pB qB pC qC v => ?_⟩
  let H := resIsResolventOf pA qA pB qB pC qC v
  let satA := resClauseSatOf pA qA
  let satB := resClauseSatOf pB qB
  let satC := resClauseSatOf pC qC
  have hHsz : H.size ≤ 18 * n + 3 := size_resIsResolventOf_le pA qA pB qB pC qC v
  have hAsz : satA.size ≤ 12 * n + 1 := size_resClauseSatOf_le pA qA
  have hBsz : satB.size ≤ 12 * n + 1 := size_resClauseSatOf_le pB qB
  have hCsz : satC.size ≤ 12 * n + 1 := size_resClauseSatOf_le pC qC
  refine (Frege.DerivableInSymbolSize.of_taut [] prems concl
    (Frege.allBool_eq_true_iff.1 (by decide))
    ![var (.val v), H, satA, satB, satC] (M := 18 * n + 10)
    (fun k => by fin_cases k <;> dsimp [Proposition.size] <;> omega)
    (by simp)
    (.cons (hCpos Γ pA qA pB qB pC qC v) (.cons (hCneg Γ pA qA pB qB pC qC v) .nil))).mono ?_
  have hpow3 : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by decide) (n + 1)
  have hM_le : Cmerge * (18 * n + 10 + 1) ≤ 25 * Cmerge * (n + 1) ^ 3 :=
    scale_mul_le le_rfl (by omega)
  simp only [List.sum_cons, List.sum_nil, add_zero, List.nil_append]
  dsimp only [Cmerge] at hM_le ⊢
  nlinarith

private theorem exists_frege_resEmptyLine_contra :
    ∃ C : ℕ, ∀ {n m s : ℕ} (Γ : List (Formula (ResRFNVar n m s))) (t : Fin s),
      Frege.DerivableInSymbolSize Γ
        (imp (resEmptyLineFormula t) (imp (resClauseSatOf (.posLine t) (.negLine t)) ⊥))
        (C * (n + 1) ^ 3) := by
  let ψe1 : Formula (Fin 3) :=
    imp (.and (Proposition.neg (var 0)) (Proposition.neg (var 1)))
      (imp (.or (.and (var 0) (var 2)) (.and (var 1) (Proposition.neg (var 2)))) ⊥)
  let Ce1 := Frege.tautBound 3 ψe1.size
  let prems : List (Formula (Fin 3)) := [imp (var 0) (var 1), imp (var 1) (imp (var 2) ⊥)]
  let concl : Formula (Fin 3) := imp (var 2) (imp (var 0) ⊥)
  let Ce2 := Frege.tautBound 3 (imps prems concl).size +
    (imps prems concl).size * (prems.length + 1)
  obtain ⟨Cfl, hCfl⟩ := frege_res_orList_elim_flip_pow3
  let C_br : ℕ := 12 * 25 + 2 * Ce1 + 16 * Ce2
  refine ⟨C_br + Cfl, fun {n m s} Γ t => ?_⟩
  let E := resEmptyLineFormula (n := n) (m := m) (s := s) t
  have hEsz : E.size ≤ 10 * n + 3 := size_resEmptyLineFormula_le t
  refine hCfl (by simp) (size_resClauseSatOf_le _ _) hEsz
    (by simp [Proposition.size]) fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  let cond_i : Formula (ResRFNVar n m s) :=
    .and (Proposition.neg (var (.posLine t i))) (Proposition.neg (var (.negLine t i)))
  let item_i : Formula (ResRFNVar n m s) :=
    .or (.and (var (.posLine t i)) (var (.val i)))
      (.and (var (.negLine t i)) (Proposition.neg (var (.val i))))
  have h1 : Frege.DerivableInSymbolSize Γ (imp E cond_i) (25 * (n + 1) * (E.size + 1)) := by
    simpa only [E, resEmptyLineFormula, List.length_map, List.length_finRange] using
      Frege.derivableInSymbolSize_listConnective_mem false Γ
        ((List.finRange n).map fun i =>
          .and (Proposition.neg (var (.posLine t i))) (Proposition.neg (var (.negLine t i))))
        (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)
  have h2 : Frege.DerivableInSymbolSize Γ (imp cond_i (imp item_i ⊥)) (Ce1 * (1 + 1)) :=
    Frege.derivableInSymbolSize_tautSubst (Γ := Γ) ψe1 (Frege.allBool_eq_true_iff.1 (by decide))
      ![var (.posLine t i), var (.negLine t i), var (.val i)] (M := 1)
      (fun k => by fin_cases k <;> exact le_rfl)
  refine (Frege.DerivableInSymbolSize.of_taut [] prems concl
    (Frege.allBool_eq_true_iff.1 (by decide))
    ![E, cond_i, item_i] (M := 12 * n + 15)
    (fun k => by fin_cases k <;> dsimp [cond_i, item_i, Proposition.size] <;> omega)
    (by simp) (.cons h1 (.cons h2 .nil))).mono ?_
  have h1' : 25 * (n + 1) * (E.size + 1) ≤ 12 * 25 * (n + 1) ^ 2 :=
    scale_mul_sq_coef_le le_rfl le_rfl (by omega)
  have h2' : Ce1 * (1 + 1) + Ce2 * (12 * n + 15 + 1) ≤ (2 * Ce1 + 16 * Ce2) * (n + 1) ^ 2 := by
    have ha : Ce1 * (1 + 1) ≤ 2 * Ce1 * (n + 1) ^ 2 := scale_mul_le le_rfl (by nlinarith)
    have hb : Ce2 * (12 * n + 15 + 1) ≤ 16 * Ce2 * (n + 1) ^ 2 := scale_mul_le le_rfl (by nlinarith)
    nlinarith
  simp only [List.sum_cons, List.sum_nil, add_zero, List.nil_append]
  dsimp only [C_br, Ce2] at h2' ⊢
  nlinarith

/-! ### Fresh extension basis `resExtBase` and polynomial-size `EF` proof of `RFN(Res)` -/

private theorem ef_isProof_ext_list {V : Type*} {φ : Formula V}
    (xs : List (V × Formula V)) (hNodup : (xs.map Prod.fst).Nodup)
    (hFresh : ∀ p ∈ xs, p.1 ∉ φ.atoms ∧ ∀ q ∈ xs, p.1 ∉ q.2.atoms) :
    IsProof ([] : List (Formula V)) φ (xs.map fun p => Formula.iff (var p.1) p.2) := by
  induction xs with
  | nil => exact .nil
  | cons p xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup ⊢
    obtain ⟨hNotMem, hNodup'⟩ := hNodup
    have hp := hFresh p List.mem_cons_self
    have hprev := ih hNodup' fun q hq =>
      ⟨(hFresh q (List.mem_cons_of_mem _ hq)).1,
        fun r hr => (hFresh q (List.mem_cons_of_mem _ hq)).2 r (List.mem_cons_of_mem _ hr)⟩
    refine hprev.ext (hp.2 p List.mem_cons_self) (by simp) hp.1 fun χ hχ => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hχ
    intro hmem
    rcases Formula.mem_atoms_iff.1 hmem with hleft | hright
    · simp only [Proposition.atoms, List.mem_singleton] at hleft
      exact hNotMem (List.mem_map.2 ⟨q, hq, hleft.symm⟩)
    · exact hp.2 q (List.mem_cons_of_mem _ hq) hright

private def resExtPairs (n m s : ℕ) (hs : 0 < s) :
    List (ResRFNVar n m s × Formula (ResRFNVar n m s)) :=
  (.extValid, resProofValidFormula n m s hs) ::
  (.extSat, resCnfSatFormula n m s) ::
  ((List.finRange s).map fun t => (.extLine t, resClauseSatOf (.posLine t) (.negLine t)))

private def resExtBase (n m s : ℕ) (hs : 0 < s) : List (Formula (ResRFNVar n m s)) :=
  (resExtPairs n m s hs).map fun p => Formula.iff (var p.1) p.2

private theorem isProof_resExtBase (n m s : ℕ) (hs : 0 < s) :
    IsProof ([] : List (Formula (ResRFNVar n m s))) (rfnResolution n m s hs)
      (resExtBase n m s hs) := by
  refine ef_isProof_ext_list (resExtPairs n m s hs) ?_ ?_
  · simp only [resExtPairs, List.map_cons, List.map_map, Function.comp_def,
      List.nodup_cons, List.mem_cons, List.mem_map, List.mem_finRange, true_and]
    refine ⟨?_, ?_, (List.nodup_finRange s).map fun _ _ h => ResRFNVar.extLine.inj h⟩
    · rintro (h | ⟨t, h⟩) <;> cases h
    · rintro ⟨t, h⟩; cases h
  · intro p hp
    have hp_not_base : isResBaseVar p.1 = false := by
      simp only [resExtPairs, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hp
      rcases hp with rfl | rfl | ⟨t, rfl⟩ <;> rfl
    have hq_base : ∀ q ∈ resExtPairs n m s hs, ∀ v ∈ q.2.atoms, isResBaseVar v = true := by
      intro q hq v hv
      simp only [resExtPairs, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hq
      rcases hq with rfl | rfl | ⟨t, rfl⟩
      · exact isResBaseVar_of_mem_atoms_proofValid (hs := hs) hv
      · exact isResBaseVar_of_mem_atoms_cnfSat hv
      · exact isResBaseVar_of_mem_atoms_clauseSat (fun _ => rfl) (fun _ => rfl) hv
    refine ⟨fun hmem => ?_, fun q hq hmem => ?_⟩
    · simp only [rfnResolution, Proposition.atoms, List.append_nil, List.mem_append] at hmem
      have htrue : isResBaseVar p.1 = true := hmem.elim
        (isResBaseVar_of_mem_atoms_proofValid (hs := hs)) isResBaseVar_of_mem_atoms_cnfSat
      rw [hp_not_base] at htrue; cases htrue
    · have htrue := hq_base q hq p.1 hmem
      rw [hp_not_base] at htrue; cases htrue

private theorem proofSize_resExtBase_le (n m s : ℕ) (hs : 0 < s) :
    proofSize (resExtBase n m s hs) ≤ 250 * (n + m + s + 1) ^ 5 := by
  let N := n + m + s + 1
  have hN2 : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right (by dsimp only [N]; omega) (by omega)
  simp only [resExtBase, resExtPairs, List.map_cons, List.map_map,
    Function.comp_def, proofSize_cons, Formula.size_iff, Proposition.size]
  have hV := size_resProofValidFormula_le n m s hs
  have hS := size_resCnfSatFormula_le n m s
  have hLine := Frege.proofSize_le_mul (w := 24 * n + 7)
    (L := (List.finRange s).map fun t =>
      Formula.iff (var (ResRFNVar.extLine (n := n) (m := m) (s := s) t))
        (resClauseSatOf (.posLine t) (.negLine t))) fun φ hφ => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hφ
    have hcl := size_resClauseSatOf_le (n := n) (m := m) (s := s) (.posLine t) (.negLine t)
    simp only [Formula.size_iff, Proposition.size]; omega
  simp only [List.length_map, List.length_finRange] at hLine
  have h1 : 2 * (14 * (m + 1) * (n + 1)) + s * (24 * n + 7) + 10 ≤ 100 * N ^ 2 := by
    dsimp only [N]; nlinarith
  have h2 : 100 * N ^ 2 ≤ 100 * N ^ 5 := Nat.mul_le_mul_left 100 hN2
  dsimp only [N] at h1 h2 ⊢; omega

private theorem exists_frege_resStep_left :
    ∃ C : ℕ, ∀ {n m s : ℕ} (hs : 0 < s) (t : Fin s)
      (Γ : List (Formula (ResRFNVar n m s))),
      (∀ χ ∈ resExtBase n m s hs, χ ∈ Γ) →
      Frege.DerivableInSymbolSize Γ
        (imp (orList ((List.finRange m).map fun j =>
          resSameClause (n := n) (m := m) (s := s)
            (.posInit j) (.negInit j) (.posLine t) (.negLine t)))
          (imp (var .extValid) (imp (var .extSat) (var (.extLine t)))))
        (C * (n + m + s + 1) ^ 7) := by
  obtain ⟨Csame, hCsame⟩ := exists_frege_resSameClause_transfer
  let hyps : List (Formula (Fin 7)) := [Formula.iff (var 0) (var 1), Formula.iff (var 5) (var 4)]
  let prems : List (Formula (Fin 7)) := [imp (var 1) (var 2), imp (var 3) (imp (var 2) (var 4))]
  let concl : Formula (Fin 7) := imp (var 3) (imp (var 6) (imp (var 0) (var 5)))
  let Cinit := Frege.tautBound 7 (imps (hyps ++ prems) concl).size +
    (imps (hyps ++ prems) concl).size * ((hyps ++ prems).length + 1)
  let C_b : ℕ := 15 * 25 + Csame + 16 * Cinit
  refine ⟨C_b + 800, fun {n m s} hs t Γ hExtΓ => ?_⟩
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  have hExtSat_mem : Formula.iff (var .extSat) (resCnfSatFormula n m s) ∈ Γ :=
    hExtΓ _ (by simp [resExtBase, resExtPairs])
  have hExtLine_mem : Formula.iff (var (.extLine t))
      (resClauseSatOf (.posLine t) (.negLine t)) ∈ Γ :=
    hExtΓ _ (by simp [resExtBase, resExtPairs])
  have hlenL : m ≤ N ^ 3 :=
    (by dsimp only [N]; omega : m ≤ N).trans (Nat.le_self_pow (by decide) N)
  refine frege_orList_elim_pow7 hN1 (by simpa using hlenL)
    ((size_resStep_left_le t).trans (Nat.mul_le_mul_right _ (by omega))) le_rfl fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  let H := resSameClause (n := n) (m := m) (s := s) (.posInit j) (.negInit j) (.posLine t)
    (.negLine t)
  let satJ := resClauseSatOf (n := n) (m := m) (s := s) (.posInit j) (.negInit j)
  let satT := resClauseSatOf (n := n) (m := m) (s := s) (.posLine t) (.negLine t)
  have h1 : Frege.DerivableInSymbolSize Γ (imp (resCnfSatFormula n m s) satJ)
      (25 * (m + 1) * ((resCnfSatFormula n m s).size + 1)) := by
    simpa only [resCnfSatFormula, List.length_map, List.length_finRange] using
      Frege.derivableInSymbolSize_listConnective_mem false Γ
        ((List.finRange m).map fun j =>
          resClauseSatOf (n := n) (m := m) (s := s) (.posInit j) (.negInit j))
        (List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩)
  let Mi := 15 * N ^ 2
  have h1N2 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
  have hnN2 : n + 1 ≤ N ^ 2 := (by dsimp only [N]; omega : n + 1 ≤ N).trans
    (Nat.le_self_pow (by decide) N)
  have hJ_sz : satJ.size ≤ 12 * n + 1 := size_resClauseSatOf_le ..
  have hT_sz : satT.size ≤ 12 * n + 1 := size_resClauseSatOf_le ..
  have hH_sz : H.size ≤ 10 * n + 3 := size_resSameClause_le ..
  have hS_Mi : (resCnfSatFormula n m s).size + 1 ≤ Mi := by
    have hS := size_resCnfSatFormula_le n m s
    have hmn : (m + 1) * (n + 1) ≤ N ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [N]; omega)
    dsimp only [Mi]; nlinarith
  refine (Frege.DerivableInSymbolSize.of_taut hyps prems concl
    (Frege.allBool_eq_true_iff.1 (by decide))
    ![var .extSat, resCnfSatFormula n m s, satJ, H, satT, var (.extLine t), var .extValid]
    (M := Mi) (fun k => by fin_cases k <;> dsimp [Proposition.size, Mi] <;> omega)
    (by
      intro h hh
      simp only [hyps, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl
      · exact hExtSat_mem
      · exact hExtLine_mem)
    (.cons h1 (.cons (hCsame Γ (.posInit j) (.negInit j) (.posLine t) (.negLine t)) .nil))).mono ?_
  have hN23 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by omega)
  have h1' : 25 * (m + 1) * ((resCnfSatFormula n m s).size + 1) ≤ 15 * 25 * N ^ 3 :=
    scale_mul_le (mul_assoc 25 _ _).le
      ((Nat.mul_le_mul (by dsimp only [N]; omega : m + 1 ≤ N) hS_Mi).trans
        (by dsimp only [Mi]; ring_nf; exact le_rfl))
  have h2' : Csame * (n + 1) ^ 3 ≤ Csame * N ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [N]; omega) 3)
  have h3' : Cinit * (Mi + 1) ≤ 16 * Cinit * N ^ 3 :=
    scale_mul_le le_rfl ((by dsimp only [Mi]; omega : Mi + 1 ≤ 16 * N ^ 2).trans
      (Nat.mul_le_mul_left 16 hN23))
  simp only [List.sum_cons, List.sum_nil, add_zero]
  change _ ≤ C_b * N ^ 3
  dsimp only [C_b, Cinit] at h3' ⊢
  nlinarith

private theorem exists_frege_resStep_right_branch :
    ∃ C : ℕ, ∀ {n m s : ℕ} (hs : 0 < s) (k : ℕ) (hk : k < s) (a b : Fin k) (v : Fin n)
      (Γ : List (Formula (ResRFNVar n m s))),
      (∀ χ ∈ resExtBase n m s hs, χ ∈ Γ) →
      (∀ u : Fin k,
        imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨u.val, u.isLt.trans hk⟩))) ∈ Γ) →
      Frege.DerivableInSymbolSize Γ
        (imp (resIsResolventOf (n := n) (m := m) (s := s)
              (.posLine ⟨a.val, a.isLt.trans hk⟩) (.negLine ⟨a.val, a.isLt.trans hk⟩)
              (.posLine ⟨b.val, b.isLt.trans hk⟩) (.negLine ⟨b.val, b.isLt.trans hk⟩)
              (.posLine ⟨k, hk⟩) (.negLine ⟨k, hk⟩) v)
          (imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨k, hk⟩)))))
        (C * (n + m + s + 1) ^ 3) := by
  obtain ⟨Cres, hCres⟩ := exists_frege_resIsResolventOf_transfer
  let hyps : List (Formula (Fin 9)) :=
    [Formula.iff (var 4) (var 3), imp (var 5) (imp (var 6) (var 7)), Formula.iff (var 7) (var 1),
     imp (var 5) (imp (var 6) (var 8)), Formula.iff (var 8) (var 2)]
  let prems : List (Formula (Fin 9)) := [imp (var 0) (imp (var 1) (imp (var 2) (var 3)))]
  let concl : Formula (Fin 9) := imp (var 0) (imp (var 5) (imp (var 6) (var 4)))
  let Ccomb := Frege.tautBound 9 (imps (hyps ++ prems) concl).size +
    (imps (hyps ++ prems) concl).size * ((hyps ++ prems).length + 1)
  refine ⟨Cres + 25 * Ccomb, fun {n m s} hs k hk a b v Γ hExtΓ hPrev => ?_⟩
  let N := n + m + s + 1
  let t : Fin s := ⟨k, hk⟩
  let a' : Fin s := ⟨a.val, a.isLt.trans hk⟩
  let b' : Fin s := ⟨b.val, b.isLt.trans hk⟩
  let H := resIsResolventOf (n := n) (m := m) (s := s)
    (.posLine a') (.negLine a') (.posLine b') (.negLine b') (.posLine t) (.negLine t) v
  let satA := resClauseSatOf (n := n) (m := m) (s := s) (.posLine a') (.negLine a')
  let satB := resClauseSatOf (n := n) (m := m) (s := s) (.posLine b') (.negLine b')
  let satT := resClauseSatOf (n := n) (m := m) (s := s) (.posLine t) (.negLine t)
  have hExtLine : ∀ u : Fin s,
      Formula.iff (var (.extLine u)) (resClauseSatOf (.posLine u) (.negLine u)) ∈ Γ := fun u =>
    hExtΓ _ (by simp [resExtBase, resExtPairs])
  let Mr := 21 * N
  have hHM : H.size ≤ Mr := (size_resIsResolventOf_le ..).trans (by dsimp only [Mr, N]; omega)
  have hAM : satA.size ≤ Mr := (size_resClauseSatOf_le ..).trans (by dsimp only [Mr, N]; omega)
  have hBM : satB.size ≤ Mr := (size_resClauseSatOf_le ..).trans (by dsimp only [Mr, N]; omega)
  have hTM : satT.size ≤ Mr := (size_resClauseSatOf_le ..).trans (by dsimp only [Mr, N]; omega)
  have hψ : ∀ σ : Fin 9 → Bool, (imps (hyps ++ prems) concl).eval σ = true := fun σ => by
    simp only [hyps, prems, concl, List.cons_append, List.nil_append, imps_cons, imps_nil,
      Formula.eval_iff, Proposition.eval_imp_bool, Proposition.eval_atom_bool, Bool.or_eq_true,
      Bool.not_eq_true']
    grind
  refine (Frege.DerivableInSymbolSize.of_taut hyps prems concl hψ
    ![H, satA, satB, satT, var (.extLine t), var .extValid, var .extSat,
      var (.extLine a'), var (.extLine b')] (M := Mr)
    (fun j => by fin_cases j <;> dsimp [Proposition.size, Mr, N] <;> omega)
    (by
      intro h hh
      simp only [hyps, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl
      · exact hExtLine t
      · exact hPrev a
      · exact hExtLine a'
      · exact hPrev b
      · exact hExtLine b')
    (.cons (hCres Γ (.posLine a') (.negLine a') (.posLine b') (.negLine b')
      (.posLine t) (.negLine t) v) .nil)).mono ?_
  have hN13 : N ≤ N ^ 3 := Nat.le_self_pow (by decide) N
  have h1' : Cres * (n + 1) ^ 3 ≤ Cres * N ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [N]; omega) 3)
  have hC1 : Ccomb * (Mr + 1) ≤ 25 * Ccomb * N ^ 3 :=
    scale_mul_le le_rfl (by dsimp only [Mr]; omega)
  simp only [List.sum_cons, List.sum_nil, add_zero]
  change _ ≤ (Cres + 25 * Ccomb) * N ^ 3
  dsimp only [Ccomb] at hC1 ⊢
  nlinarith

private theorem exists_frege_resStep_right :
    ∃ C : ℕ, ∀ {n m s : ℕ} (hs : 0 < s) (k : ℕ) (hk : k < s)
      (Γ : List (Formula (ResRFNVar n m s))),
      (∀ χ ∈ resExtBase n m s hs, χ ∈ Γ) →
      (∀ a : Fin k,
        imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨a.val, a.isLt.trans hk⟩))) ∈ Γ) →
      Frege.DerivableInSymbolSize Γ
        (imp (orList ((List.finRange k).flatMap fun a =>
          (List.finRange k).flatMap fun b =>
            (List.finRange n).map fun v =>
              resIsResolventOf (n := n) (m := m) (s := s)
                (.posLine ⟨a.val, a.isLt.trans hk⟩) (.negLine ⟨a.val, a.isLt.trans hk⟩)
                (.posLine ⟨b.val, b.isLt.trans hk⟩) (.negLine ⟨b.val, b.isLt.trans hk⟩)
                (.posLine ⟨k, hk⟩) (.negLine ⟨k, hk⟩) v))
          (imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨k, hk⟩)))))
        (C * (n + m + s + 1) ^ 7) := by
  obtain ⟨C_b, hC_b⟩ := exists_frege_resStep_right_branch
  refine ⟨C_b + 800, fun {n m s} hs k hk Γ hExtΓ hPrev => ?_⟩
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  let t : Fin s := ⟨k, hk⟩
  have hlenR : ((List.finRange k).flatMap fun a =>
      (List.finRange k).flatMap fun b =>
        (List.finRange n).map fun v =>
          resIsResolventOf (n := n) (m := m) (s := s)
            (.posLine ⟨a.val, a.isLt.trans hk⟩) (.negLine ⟨a.val, a.isLt.trans hk⟩)
            (.posLine ⟨b.val, b.isLt.trans hk⟩) (.negLine ⟨b.val, b.isLt.trans hk⟩)
            (.posLine t) (.negLine t) v).length ≤ N ^ 3 := by
    calc _ ≤ s * s * n := length_resStep_right_le t
      _ ≤ N * N * N := Nat.mul_le_mul (Nat.mul_le_mul (by dsimp only [N]; omega)
          (by dsimp only [N]; omega)) (by dsimp only [N]; omega)
      _ = N ^ 3 := by ring
  refine frege_orList_elim_pow7 hN1 hlenR
    ((size_resStep_right_le t).trans (Nat.mul_le_mul_right _ (by omega))) le_rfl fun x hx => ?_
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hx
  obtain ⟨a, b, v, rfl⟩ := hx
  exact hC_b hs k hk a b v Γ hExtΓ hPrev

private theorem exists_frege_resStep_ind :
    ∃ C : ℕ, ∀ {n m s : ℕ} (hs : 0 < s) (k : ℕ) (hk : k < s)
      (Γ : List (Formula (ResRFNVar n m s))),
      (∀ χ ∈ resExtBase n m s hs, χ ∈ Γ) →
      (∀ a : Fin k,
        imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨a.val, a.isLt.trans hk⟩))) ∈ Γ) →
      Frege.DerivableInSymbolSize Γ
        (imp (var .extValid) (imp (var .extSat) (var (.extLine ⟨k, hk⟩))))
        (C * (n + m + s + 1) ^ 7) := by
  obtain ⟨Cleft, hCleft⟩ := exists_frege_resStep_left
  obtain ⟨Cright, hCright⟩ := exists_frege_resStep_right
  let hyps : List (Formula (Fin 7)) := [Formula.iff (var 0) (.and (var 1) (var 2))]
  let prems : List (Formula (Fin 7)) :=
    [imp (var 1) (.or (var 3) (var 4)),
     imp (var 3) (imp (var 0) (imp (var 5) (var 6))),
     imp (var 4) (imp (var 0) (imp (var 5) (var 6)))]
  let concl : Formula (Fin 7) := imp (var 0) (imp (var 5) (var 6))
  let Cind := Frege.tautBound 7 (imps (hyps ++ prems) concl).size +
    (imps (hyps ++ prems) concl).size * ((hyps ++ prems).length + 1)
  refine ⟨65 * 25 + 61 * Cind + Cleft + Cright, fun {n m s} hs k hk Γ hExtΓ hPrev => ?_⟩
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  let stepItems := (List.finRange s).map (resStepValidFormula (n := n) (m := m) (s := s))
  let t : Fin s := ⟨k, hk⟩
  let leftF := orList ((List.finRange m).map fun j =>
    resSameClause (n := n) (m := m) (s := s) (.posInit j) (.negInit j) (.posLine t) (.negLine t))
  let rightF := orList ((List.finRange k).flatMap fun a =>
    (List.finRange k).flatMap fun b =>
      (List.finRange n).map fun v =>
        resIsResolventOf (n := n) (m := m) (s := s)
          (.posLine ⟨a.val, a.isLt.trans hk⟩) (.negLine ⟨a.val, a.isLt.trans hk⟩)
          (.posLine ⟨b.val, b.isLt.trans hk⟩) (.negLine ⟨b.val, b.isLt.trans hk⟩)
          (.posLine t) (.negLine t) v)
  have hExtValid_mem : Formula.iff (var .extValid) (resProofValidFormula n m s hs) ∈ Γ :=
    hExtΓ _ (by simp [resExtBase, resExtPairs])
  have hAelim : Frege.DerivableInSymbolSize Γ (imp (andList stepItems) (.or leftF rightF))
      (25 * (s + 1) * ((andList stepItems).size + 1)) := by
    simpa only [stepItems, leftF, rightF, resStepValidFormula, List.length_map,
      List.length_finRange] using
      Frege.derivableInSymbolSize_listConnective_mem false Γ stepItems
        (List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩)
  let Mv := 60 * N ^ 5
  have hPV := size_resProofValidFormula_le n m s hs
  have hN45 : N ^ 4 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by omega)
  have hLeftSz : leftF.size ≤ 15 * N ^ 4 := size_resStep_left_le (n := n) (m := m) (s := s) t
  have hRightSz : rightF.size ≤ 24 * N ^ 4 := size_resStep_right_le (n := n) (m := m) (s := s) t
  have hAndSteps_sz : (andList stepItems).size ≤ Mv := by
    simp only [resProofValidFormula, Proposition.size] at hPV; dsimp only [stepItems, Mv, N]; omega
  have hEmpLast_sz : (resEmptyLineFormula (n := n) (m := m) (s := s)
      ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩).size ≤ Mv := by
    simp only [resProofValidFormula, Proposition.size] at hPV; dsimp only [Mv, N]; omega
  have h1N5 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN1
  have hψ : ∀ σ : Fin 7 → Bool, (imps (hyps ++ prems) concl).eval σ = true := fun σ => by
    simp only [hyps, prems, concl, List.cons_append, List.nil_append, imps_cons, imps_nil,
      Formula.eval_iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
      Proposition.eval_or_bool, Proposition.eval_atom_bool, Bool.or_eq_true, Bool.not_eq_true']
    grind
  have hL : Frege.DerivableInSymbolSize Γ
      (imp leftF (imp (var .extValid) (imp (var .extSat) (var (.extLine t))))) (Cleft * N ^ 7) :=
    hCleft hs t Γ hExtΓ
  have hR : Frege.DerivableInSymbolSize Γ
      (imp rightF (imp (var .extValid) (imp (var .extSat) (var (.extLine t))))) (Cright * N ^ 7) :=
    hCright hs k hk Γ hExtΓ hPrev
  refine (Frege.DerivableInSymbolSize.of_taut hyps prems concl hψ
    ![var .extValid, andList stepItems,
      resEmptyLineFormula (n := n) (m := m) (s := s) ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩,
      leftF, rightF, var .extSat, var (.extLine t)] (M := Mv)
    (fun j => by fin_cases j <;> dsimp [Proposition.size, Mv] <;> omega)
    (by
      intro h hh
      simp only [hyps, List.mem_singleton] at hh
      subst hh
      exact hExtValid_mem)
    (.cons hAelim (.cons hL (.cons hR .nil)))).mono ?_
  have hN57 : N ^ 5 ≤ N ^ 7 := Nat.pow_le_pow_right hN1 (by omega)
  have hN67 : N ^ 6 ≤ N ^ 7 := Nat.pow_le_pow_right hN1 (by omega)
  have hAelim' : 25 * (s + 1) * ((andList stepItems).size + 1) ≤ 65 * 25 * N ^ 7 :=
    scale_mul_le (mul_assoc 25 _ _).le
      (((Nat.mul_le_mul (by dsimp only [N]; omega) (by dsimp only [Mv] at hAndSteps_sz; omega) :
        _ ≤ N * (65 * N ^ 5)).trans (by ring_nf; exact le_rfl)).trans (Nat.mul_le_mul_left 65 hN67))
  have hInd' : Cind * (Mv + 1) ≤ 61 * Cind * N ^ 7 :=
    scale_mul_le le_rfl (by dsimp only [Mv]; omega)
  simp only [List.sum_cons, List.sum_nil, add_zero]
  change _ ≤ (65 * 25 + 61 * Cind + Cleft + Cright) * N ^ 7
  dsimp only [Cind] at hInd' ⊢
  nlinarith

private theorem exists_frege_resStep_all :
    ∃ C : ℕ, ∀ (n m s : ℕ) (hs : 0 < s),
      ∃ L, Frege.IsProof (resExtBase n m s hs) L ∧
        (∀ t : Fin s,
          imp (var .extValid) (imp (var .extSat) (var (.extLine t))) ∈ L) ∧
        proofSize L ≤ C * (n + m + s + 1) ^ 8 := by
  obtain ⟨Cstep, hCstep⟩ := exists_frege_resStep_ind
  refine ⟨Cstep, fun n m s hs => ?_⟩
  let N := n + m + s + 1
  let Γ := resExtBase n m s hs
  let inv (t : Fin s) : Formula (ResRFNVar n m s) :=
    imp (var .extValid) (imp (var .extSat) (var (.extLine t)))
  have hInd : ∀ k (hk : k ≤ s), ∃ L, Frege.IsProof Γ L ∧
      (∀ t : Fin k, inv ⟨t.val, t.isLt.trans_le hk⟩ ∈ L) ∧
      proofSize L ≤ k * (Cstep * N ^ 7) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨[], .nil, fun t => t.elim0, by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨Lk, hLk, hmLk, hszLk⟩ := ih (Nat.le_of_succ_le hk)
      let Δ := (List.finRange k).map fun a => inv ⟨a.val, a.isLt.trans_le (Nat.le_of_succ_le hk)⟩
      obtain ⟨L', ⟨M', rfl, hM', hM'_sz⟩, hM'_mem⟩ :=
        Frege.GrowsSize.cut hLk (fun δ hδ => by
          obtain ⟨a, -, rfl⟩ := List.mem_map.1 hδ; exact hmLk a)
          (hCstep hs k hk (Γ ++ Δ) (fun χ hχ => List.mem_append_left _ hχ)
            (fun a => List.mem_append_right _ (List.mem_map.2 ⟨a, List.mem_finRange a, rfl⟩)))
      refine ⟨M' ++ Lk, hM', fun t => ?_, ?_⟩
      · by_cases hlt : t.val < k
        · exact List.mem_append_right _ (hmLk ⟨t.val, hlt⟩)
        · have heq : t.val = k := by have := t.isLt; omega
          have hfin : (⟨t.val, t.isLt.trans_le hk⟩ : Fin s) = ⟨k, hk⟩ := Fin.ext heq
          exact hfin ▸ hM'_mem
      · simp only [proofSize_append, Nat.add_mul, one_mul]; dsimp only [N] at hszLk ⊢; omega
  obtain ⟨Ls, hLs, hmLs, hszLs⟩ := hInd s le_rfl
  refine ⟨Ls, hLs, hmLs, ?_⟩
  calc proofSize Ls ≤ s * (Cstep * N ^ 7) := hszLs
    _ ≤ N * (Cstep * N ^ 7) := Nat.mul_le_mul_right _ (by dsimp only [N]; omega)
    _ = Cstep * N ^ 8 := by ring

/-- **Explicit polynomial-symbol-size `EF` proof of `RFN(Resolution)`**: for all `n, m` and `s > 0`,
`rfnResolution n m s hs` has a closed `EF` proof of total symbol size `≤ C * (n + m + s + 1) ^ 8`,
using `2 + s` fresh extension atoms to keep every inductive line truth invariant of constant
formula size. -/
theorem derivableInSize_rfnResolution :
    ∃ C : ℕ, ∀ (n m s : ℕ) (hs : 0 < s),
      DerivableInSize ([] : List (Formula (ResRFNVar n m s)))
        (rfnResolution n m s hs) (C * (n + m + s + 1) ^ 8) := by
  obtain ⟨Call, hCall⟩ := exists_frege_resStep_all
  obtain ⟨Cemp, hCemp⟩ := exists_frege_resEmptyLine_contra
  let hyps : List (Formula (Fin 7)) :=
    [Formula.iff (var 2) (var 3), Formula.iff (var 0) (.and (var 4) (var 5)),
     Formula.iff (var 1) (var 6)]
  let prems : List (Formula (Fin 7)) :=
    [imp (var 0) (imp (var 1) (var 2)), imp (var 5) (imp (var 3) ⊥)]
  let concl : Formula (Fin 7) := imp (.and (var 4) (var 5)) (imp (var 6) ⊥)
  let Crfn := Frege.tautBound 7 (imps (hyps ++ prems) concl).size +
    (imps (hyps ++ prems) concl).size * ((hyps ++ prems).length + 1)
  refine ⟨Call + Cemp + 65 * Crfn + 250, fun n m s hs => ?_⟩
  let N := n + m + s + 1
  have hN1 : 1 ≤ N := by dsimp only [N]; omega
  let Γ := resExtBase n m s hs
  obtain ⟨Ls, hLs, hmLs, hszLs⟩ := hCall n m s hs
  let last : Fin s := ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  let satLast := resClauseSatOf (n := n) (m := m) (s := s) (.posLine last) (.negLine last)
  let empLast := resEmptyLineFormula (n := n) (m := m) (s := s) last
  let stepAnd := andList ((List.finRange s).map (resStepValidFormula (n := n) (m := m) (s := s)))
  let Mbig := 60 * N ^ 5
  have hPV := size_resProofValidFormula_le n m s hs
  have hCS := size_resCnfSatFormula_le n m s
  have hSatLast : satLast.size ≤ 12 * n + 1 := size_resClauseSatOf_le ..
  have hEmpLast : empLast.size ≤ 10 * n + 3 := size_resEmptyLineFormula_le ..
  have hN25 : N ^ 2 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by omega)
  have hN38 : N ^ 3 ≤ N ^ 8 := Nat.pow_le_pow_right hN1 (by omega)
  have hN58 : N ^ 5 ≤ N ^ 8 := Nat.pow_le_pow_right hN1 (by omega)
  have h1N5 : 1 ≤ N ^ 5 := Nat.one_le_pow _ _ hN1
  have hnN5 : n + 1 ≤ N ^ 5 := (by dsimp only [N]; omega : n + 1 ≤ N).trans
    (Nat.le_self_pow (by decide) N)
  have hstepAnd_sz : stepAnd.size ≤ Mbig := by
    simp only [resProofValidFormula, Proposition.size] at hPV; dsimp only [stepAnd, Mbig, N]; omega
  have hCS_sz : (resCnfSatFormula n m s).size ≤ Mbig := by
    have : 14 * (m + 1) * (n + 1) ≤ 14 * N ^ 2 := by dsimp only [N]; nlinarith
    dsimp only [Mbig]; omega
  have hEvΓ : Formula.iff (var .extValid) (.and stepAnd empLast) ∈ Γ := by
    simp [Γ, resExtBase, resExtPairs, resProofValidFormula, stepAnd, empLast, last]
  have hEsΓ : Formula.iff (var .extSat) (resCnfSatFormula n m s) ∈ Γ := by
    simp [Γ, resExtBase, resExtPairs]
  have hElΓ : Formula.iff (var (.extLine last)) satLast ∈ Γ := by
    simp [Γ, resExtBase, resExtPairs, satLast]
  have hψrfn : ∀ σ : Fin 7 → Bool, (imps (hyps ++ prems) concl).eval σ = true := fun σ => by
    simp only [hyps, prems, concl, List.cons_append, List.nil_append, imps_cons, imps_nil,
      Formula.eval_iff, Proposition.eval_imp_bool, Proposition.eval_and_bool,
      Proposition.eval_bot_bool, Proposition.eval_atom_bool, Bool.or_eq_true, Bool.not_eq_true',
      Bool.false_eq_true, or_false]
    grind
  change proofSize Ls ≤ Call * N ^ 8 at hszLs
  let env : Fin 7 → Formula (ResRFNVar n m s) :=
    ![var .extValid, var .extSat, var (.extLine last), satLast, stepAnd, empLast,
      resCnfSatFormula n m s]
  obtain ⟨Lfin, hLfin, hmFin, hszFin⟩ :=
    Frege.DerivableInSymbolSize.of_taut (Γ := Γ) hyps prems concl hψrfn
    env (M := Mbig) (fun k => by fin_cases k <;> dsimp [env, Proposition.size, Mbig] <;> omega)
    (by
      intro h hh
      simp only [hyps, List.mem_cons, List.not_mem_nil, or_false] at hh
      rcases hh with rfl | rfl | rfl
      · exact hElΓ
      · exact hEvΓ
      · exact hEsΓ)
    (.cons ⟨Ls, hLs, hmLs last, hszLs⟩ (.cons (hCemp Γ last) .nil))
  obtain ⟨M', hM', -, hM'_sz, hM'_mem⟩ :=
    EF.IsProof.cut_frege (Γ := []) (Δ := Γ) (by rw [List.nil_append]; exact hLfin)
      (isProof_resExtBase n m s hs) (fun χ hχ => hχ)
  refine hM'.derivableInSize (hM'_mem _ hmFin) ?_
  have hLemp_le : Cemp * (n + 1) ^ 3 ≤ Cemp * N ^ 8 :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp only [N]; omega) 3).trans hN38)
  have hTaut_le : Crfn * (Mbig + 1) ≤ 65 * Crfn * N ^ 8 :=
    scale_mul_le le_rfl (by dsimp only [Mbig]; omega)
  have hΓ_le : proofSize Γ ≤ 250 * N ^ 8 :=
    (proofSize_resExtBase_le n m s hs).trans (Nat.mul_le_mul_left 250 hN58)
  simp only [List.sum_cons, List.sum_nil, add_zero, proofSize_append] at hszFin ⊢
  change proofSize M' + proofSize Γ ≤ (Call + Cemp + 65 * Crfn + 250) * N ^ 8
  dsimp only [Crfn] at hTaut_le hszFin ⊢
  nlinarith

end Cslib.Logic.PL.EF
