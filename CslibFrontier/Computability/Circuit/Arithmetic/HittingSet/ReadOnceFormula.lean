/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazLowerBound
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Combinatorics.Nullstellensatz

/-!
# Black-box hitting sets and structural zero test for read-once arithmetic formulas

This module formalizes the Shpilka–Volkovich [ShpilkaVolkovich2015] deterministic algebraic
generator and black-box hitting sets for read-once arithmetic formulas without characteristic
restrictions on the coefficient ring or field, together with a decidable single-formula bottom-up
structural zero test (with no formal machine running-time bound) and the fixed `(n = 3, k = 2)`
base case of `0`-justified hardness of representation after [ShpilkaVolkovich2015].

Rather than duplicating arithmetic formula syntax, a read-once arithmetic formula is defined
directly as a `Formula (arithSignature F) n` satisfying `Formula.IsReadOnce` (i.e.,
`Formula.DecomposesOver (fun _ => True) fun i => {i}`), reusing `Formula.DecomposesOver`,
`Formula.gate₂`, `supportInterpretation`, `Formula.varSupport`, and `Formula.arithPoly` from
`CslibFrontier.Computability.Circuit.DecomposableFormula`,
`CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.Formula`, and
`CslibFrontier.Computability.Circuit.Arithmetic.SyntacticMultilinear.RazLowerBound`, and reusing
`IsHittingSet` from `CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs`.

## Main definitions

* `Cslib.Circuits.Formula.IsReadOnce`: read-once decomposability predicate on arithmetic formulas
  `Formula (arithSignature F) n`.
* `Cslib.Circuits.Formula.svRank`: Horton–Strahler rank on `Formula (arithSignature F) n`
  (ignoring variable-free constant branches).
* `Cslib.Circuits.Formula.deriv`: syntactic partial derivative preserving `IsReadOnce` and
  non-increasing `svRank`.
* `Cslib.Circuits.Formula.IsZeroJustified`: syntactic `0`-justification condition forcing nonzero
  constant evaluations at both children of every multiplication gate (strictly stronger on formulas
  than semantic `0`-justification).
* `Cslib.Circuits.Formula.simplifyConst`, `Cslib.Circuits.Formula.isZero`: bottom-up
  structural constant evaluator and decidable zero test on `Formula (arithSignature F) n`.
* `Cslib.Circuits.Arithmetic.svGenerator`, `Cslib.Circuits.Arithmetic.svGrid`: Shpilka–Volkovich
  `2k`-variable Lagrange generator and explicit black-box evaluation grid.
* `Cslib.Circuits.Arithmetic.oneSparseSet`: `(n + 1)`-element `1`-sparse point set over any
  ring with `0` and `1`.

## Main results

* `Cslib.Circuits.Formula.two_pow_sub_one_le_card_varSupport`,
  `Cslib.Circuits.Formula.svRank_le_log_add_one`: Horton–Strahler lower bound
  `2 ^ (Φ.svRank - 1) ≤ Φ.varSupport.card` and `Φ.svRank ≤ Nat.log 2 n + 1`.
* `Cslib.Circuits.Arithmetic.aeval_svGenerator_ne_zero`: characteristic-free non-vanishing of
  `MvPolynomial.aeval (svGenerator α Φ.svRank) (Φ.arithPoly + C c)` for every nonzero
  `Φ.arithPoly + C c` given distinct interpolation nodes `α : Fin n ↪ F` (`|F| ≥ n`)
  ([ShpilkaVolkovich2015]).
* `Cslib.Circuits.Arithmetic.isHittingSet_svGrid_boundedRank`,
  `Cslib.Circuits.Arithmetic.isHittingSet_svGrid`: explicit black-box hitting sets of size
  `≤ (#S_y * #S_z) ^ r` via `card_svGrid_le` — polynomial-size for fixed `r`
  (`((n + 1) * (n * (n - 1) + 1)) ^ r` at `#S_y = n + 1, #S_z = n * (n - 1) + 1`) at bounded
  `svRank ≤ r`, and quasipolynomial `((n + 1) * (n * (n - 1) + 1)) ^ (Nat.log 2 n + 1)` for
  general read-once formulas.
* `Cslib.Circuits.Arithmetic.isHittingSet_oneSparseSet_zeroJustified`: characteristic-free
  `(n + 1)`-point hitting set for syntactically `0`-justified read-once formulas, including
  `ZMod 2`.
* `Cslib.Circuits.Formula.simplifyConst_eq_some_iff`,
  `Cslib.Circuits.Formula.isZero_eq_true_iff`: soundness and completeness of the single-formula
  decidable structural zero test `Φ.isZero` over any `[CommRing F] [IsDomain F] [DecidableEq F]`.
* `Cslib.Circuits.Arithmetic.monomial_three_not_sum_two_zeroJustified`: fixed `(n = 3, k = 2)`
  base case after [ShpilkaVolkovich2015] showing over every integral domain `F` that
  `X 0 * X 1 * X 2` is not a sum of two `0`-justified read-once formulas.

## Scope

* **Formula representation:** read-once arithmetic formulas are formalized directly as
  `Formula (arithSignature F) n` satisfying `Formula.IsReadOnce`, with zero parallel ASTs.
* **Field-size requirements:**
  - `aeval_svGenerator_ne_zero` is characteristic-free but requires distinct interpolation nodes
    `α : Fin n ↪ F` (`|F| ≥ n`; so `ZMod 2` only for `n ≤ 2`, and an extension field `GF(2 ^ m)`
    with `2 ^ m ≥ n` in general).
  - `isHittingSet_svGrid_boundedRank` and `isHittingSet_svGrid` additionally require subsets
    `S_y, S_z` satisfying `#S_y ≥ n + 1` and `#S_z ≥ n * (n - 1) + 1` (passing to an extension
    field when `|F| < n * (n - 1) + 1`).
  - By contrast, `isHittingSet_oneSparseSet_zeroJustified`, `Formula.isZero_eq_true_iff`, and
    `monomial_three_not_sum_two_zeroJustified` hold over every field or integral domain `F`
    (including `ZMod 2` for all `n`) without field-size restrictions.
* **Relation to `SumROABPPit.Generator`:**
  `CslibFrontier/Computability/Circuit/Arithmetic/SumROABPPit/Generator.lean` defines a
  division-free Shpilka–Volkovich generator `SumROABPPit.svGen` over an arbitrary `[CommRing E]`
  using unnormalized Lagrange factors `∏_{r ≠ i} (X - α r)` (which evaluate to a nonzero
  `lagrangeScale α i` at `α i` rather than `1`) paired with a total-degree simplex hitting set
  `SumROABPPit.svHittingSet`. By contrast, `svGenerator` here works over `[Field F]` using
  Mathlib's normalized `Lagrange.basis Finset.univ α i` (evaluating to `1` at `α i` and `0` at
  `α j` for `j ≠ i`, with `α : Fin n ↪ F` bundled as an embedding and `Sum.inl`/`Sum.inr`
  carrying scalar weights/interpolation variables respectively), so setting the last spike to
  `(Polynomial.X, α j)` produces an exact unscaled additive shift `Polynomial.X` in coordinate `j`
  for the Horton–Strahler partial-derivative induction. Correspondingly, `svGrid` is the product
  grid `S_y ^ k × S_z ^ k` matching the multilinear individual-degree Combinatorial Nullstellensatz
  (`#S_y ≥ n + 1`, `#S_z ≥ n * (n - 1) + 1`), rather than `SumROABPPit.svHittingSet`'s total-degree
  simplex grid. Keeping `svGenerator` and `svGrid` separate also avoids pulling `ZMod` and
  `FractionRing` into this module's public imports.
* **White-box complexity boundary:** `Formula.isZero` is a
  decidable bottom-up structural evaluator in Lean (`Bool`) proving equivalence with
  `Φ.arithPoly = 0` for a single read-once formula, not a formal `MultiTapeTM` or `RAMTIME`
  running-time bound.
* **Sums of read-once formulas & general-`k` hardness:** polynomial identity
  testing for sums of `k ≥ 2` read-once formulas and the general `k`-summand asymptotic
  hardness-of-representation theorem (`∏_{i=1}^n x_i` not a sum of `k` `0`-justified ROFs) are
  outside the scope of this module.

## References

* [A. Shpilka, I. Volkovich, *Read-once polynomial identity testing*][ShpilkaVolkovich2015]
-/

open Finset MvPolynomial

public section

namespace Cslib.Circuits

section ReadOnceDefs

/-! ### 1. Read-once predicate, Horton–Strahler rank, syntactic derivative, and white-box PIT -/

private theorem Formula.varSupport_gate {σ : Signature} {n : ℕ} (op : σ.Op)
    (args : Fin (σ.Arity op) → Formula σ n) :
    (Formula.gate op args).varSupport = Finset.univ.biUnion fun a => (args a).varSupport :=
  rfl

/-- A read-once arithmetic formula: an arithmetic formula whose addition and multiplication gates
both have pairwise disjoint variable supports
(`Formula.DecomposesOver (fun _ => True) fun i => {i}`). -/
abbrev Formula.IsReadOnce {F : Type*} {n : ℕ} (Φ : Formula (arithSignature F) n) : Prop :=
  Φ.DecomposesOver (fun _ => True) fun i => {i}

/-- Unfolding lemma for `Formula.IsReadOnce` on constant gates. -/
theorem Formula.isReadOnce_const {F : Type*} {n : ℕ} (c : F)
    (args : Fin 0 → Formula (arithSignature F) n) :
    (Formula.gate (ArithOp.const c) args).IsReadOnce :=
  ⟨fun _ a b hab => absurd (Subsingleton.elim a b) hab, fun a => a.elim0⟩

private theorem Formula.isReadOnce_gate₂_iff {F : Type*} {n : ℕ}
    (op : ArithOp F) (hop : (arithSignature F).Arity op = 2)
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) op hop Φ₁ Φ₂).IsReadOnce ↔
      Disjoint Φ₁.varSupport Φ₂.varSupport ∧ Φ₁.IsReadOnce ∧ Φ₂.IsReadOnce := by
  have h : ∀ {k : ℕ} (hk : k = 2),
      ((True → Pairwise fun a b : Fin k =>
          Disjoint (![Φ₁, Φ₂] (a.cast hk)).varSupport
            (![Φ₁, Φ₂] (b.cast hk)).varSupport) ∧
        ∀ a : Fin k, (![Φ₁, Φ₂] (a.cast hk)).IsReadOnce) ↔
        Disjoint Φ₁.varSupport Φ₂.varSupport ∧ Φ₁.IsReadOnce ∧ Φ₂.IsReadOnce := by
    intro k hk
    subst hk
    constructor
    · rintro ⟨hdisj, hargs⟩
      exact ⟨hdisj trivial (by decide : (0 : Fin 2) ≠ 1), hargs 0, hargs 1⟩
    · rintro ⟨hdisj, h1, h2⟩
      refine ⟨fun _ a b hab => ?_, fun a => ?_⟩
      · fin_cases a <;> fin_cases b
        · exact absurd rfl hab
        · exact hdisj
        · exact hdisj.symm
        · exact absurd rfl hab
      · fin_cases a
        · exact h1
        · exact h2
  exact h hop

/-- Unfolding lemma for `Formula.IsReadOnce` on addition gates. -/
theorem Formula.isReadOnce_add_iff {F : Type*} {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .add rfl Φ₁ Φ₂).IsReadOnce ↔
      Disjoint Φ₁.varSupport Φ₂.varSupport ∧ Φ₁.IsReadOnce ∧ Φ₂.IsReadOnce :=
  Formula.isReadOnce_gate₂_iff .add rfl Φ₁ Φ₂

/-- Unfolding lemma for `Formula.IsReadOnce` on multiplication gates. -/
theorem Formula.isReadOnce_mul_iff {F : Type*} {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ Φ₂).IsReadOnce ↔
      Disjoint Φ₁.varSupport Φ₂.varSupport ∧ Φ₁.IsReadOnce ∧ Φ₂.IsReadOnce :=
  Formula.isReadOnce_gate₂_iff .mul rfl Φ₁ Φ₂

/-- Every read-once arithmetic formula is syntactically multilinear. -/
theorem Formula.IsReadOnce.isSyntacticallyMultilinear {F : Type*} {n : ℕ}
    {Φ : Formula (arithSignature F) n} (h : Φ.IsReadOnce) :
    Φ.IsSyntacticallyMultilinear := by
  induction Φ with
  | input _ => trivial
  | gate op args ih =>
    rcases h with ⟨hdisj, hargs⟩
    exact ⟨fun _ => hdisj trivial, fun a => ih a (hargs a)⟩

private theorem Formula.gate_add_eq_gate₂ {F : Type*} {n : ℕ}
    (args : Fin 2 → Formula (arithSignature F) n) :
    Formula.gate (σ := arithSignature F) .add args =
      Formula.gate₂ (σ := arithSignature F) .add rfl (args 0) (args 1) := by
  dsimp only [Formula.gate₂]
  congr 1; funext a; fin_cases a <;> rfl

private theorem Formula.gate_mul_eq_gate₂ {F : Type*} {n : ℕ}
    (args : Fin 2 → Formula (arithSignature F) n) :
    Formula.gate (σ := arithSignature F) .mul args =
      Formula.gate₂ (σ := arithSignature F) .mul rfl (args 0) (args 1) := by
  dsimp only [Formula.gate₂]
  congr 1; funext a; fin_cases a <;> rfl

private theorem Formula.arithPoly_gate₂_add {F : Type*} [CommSemiring F] {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .add rfl Φ₁ Φ₂).arithPoly =
      Φ₁.arithPoly + Φ₂.arithPoly := rfl

private theorem Formula.arithPoly_gate₂_mul {F : Type*} [CommSemiring F] {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ Φ₂).arithPoly =
      Φ₁.arithPoly * Φ₂.arithPoly := rfl

private theorem Formula.vars_subset_varSupport_bin {F : Type*} [CommSemiring F] {n : ℕ}
    {op : ArithOp F} (hop : (arithSignature F).Arity op = 2)
    {Φ₁ Φ₂ : Formula (arithSignature F) n} {p : MvPolynomial (Fin n) F}
    (hp : p.vars ⊆ Φ₁.arithPoly.vars ∪ Φ₂.arithPoly.vars)
    (h1 : Φ₁.arithPoly.vars ⊆ Φ₁.varSupport) (h2 : Φ₂.arithPoly.vars ⊆ Φ₂.varSupport) :
    p.vars ⊆ (Formula.gate₂ (σ := arithSignature F) op hop Φ₁ Φ₂).varSupport := by
  rw [Formula.varSupport_gate₂]
  exact hp.trans (Finset.union_subset_union h1 h2)

private theorem Formula.arithPoly_vars_subset_varSupport {F : Type*} [CommSemiring F] {n : ℕ}
    (Φ : Formula (arithSignature F) n) :
    Φ.arithPoly.vars ⊆ Φ.varSupport := by
  induction Φ with
  | input i => exact MvPolynomial.vars_X_subset
  | gate op args ih =>
    cases op with
    | const c =>
      rw [Formula.arithPoly_const, MvPolynomial.vars_C]
      exact Finset.empty_subset _
    | add =>
      rw [Formula.arithPoly_add, Formula.gate_add_eq_gate₂]
      exact Formula.vars_subset_varSupport_bin rfl (MvPolynomial.vars_add_subset _ _) (ih 0) (ih 1)
    | mul =>
      rw [Formula.arithPoly_mul, Formula.gate_mul_eq_gate₂]
      exact Formula.vars_subset_varSupport_bin rfl (MvPolynomial.vars_mul _ _) (ih 0) (ih 1)

private theorem Formula.arithPoly_eq_C_of_varSupport_eq_empty {F : Type*} [CommSemiring F] {n : ℕ}
    {Φ : Formula (arithSignature F) n} (h : Φ.varSupport = ∅) :
    Φ.arithPoly = C (Φ.arithPoly.coeff 0) :=
  MvPolynomial.vars_eq_empty_iff_eq_C.mp
    (Finset.subset_empty.mp ((Formula.arithPoly_vars_subset_varSupport _).trans h.subset))

private theorem pderiv_eq_zero_of_notMem_varSupport {F : Type*} [CommSemiring F] {n : ℕ}
    {Φ : Formula (arithSignature F) n} {i : Fin n} (hi : i ∉ Φ.varSupport) :
    pderiv i Φ.arithPoly = 0 :=
  MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hm =>
    hi (Formula.arithPoly_vars_subset_varSupport _ hm)

private theorem pderiv_eq_zero_of_disjoint {F : Type*} [CommSemiring F] {n : ℕ}
    {Φ₀ Φ₁ : Formula (arithSignature F) n} (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport)
    {i : Fin n} (hi : i ∈ Φ₀.varSupport) :
    pderiv i Φ₁.arithPoly = 0 :=
  pderiv_eq_zero_of_notMem_varSupport (Finset.disjoint_left.mp hdisj hi)

private theorem Formula.IsSyntacticallyMultilinear.degreeOf_arithPoly_le_one {F : Type*}
    [CommSemiring F] {n : ℕ} {Φ : Formula (arithSignature F) n}
    (h : Φ.IsSyntacticallyMultilinear) (i : Fin n) :
    Φ.arithPoly.degreeOf i ≤ 1 := by
  induction Φ with
  | input j =>
    rw [Formula.arithPoly_input, MvPolynomial.degreeOf_le_iff]
    intro m hm
    have hm' : m ∈ (MvPolynomial.monomial (Finsupp.single j 1) (1 : F)).support := hm
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')]
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> omega
  | gate op args ih =>
    rcases h with ⟨hdisj, hargs⟩
    cases op with
    | const c =>
      rw [Formula.arithPoly_const, MvPolynomial.degreeOf_C]
      exact Nat.zero_le 1
    | add =>
      rw [Formula.arithPoly_add]
      exact (MvPolynomial.degreeOf_add_le i _ _).trans
        (max_le (ih 0 (hargs 0)) (ih 1 (hargs 1)))
    | mul =>
      rw [Formula.arithPoly_mul]
      have hd : Disjoint (args 0).varSupport (args 1).varSupport :=
        hdisj rfl (by decide : (0 : Fin 2) ≠ 1)
      have hle : (args 0).arithPoly.degreeOf i + (args 1).arithPoly.degreeOf i ≤ 1 := by
        by_cases hi0 : i ∈ (args 0).varSupport
        · have hi1 : i ∉ (args 1).varSupport := Finset.disjoint_left.mp hd hi0
          have hv1 : i ∉ (args 1).arithPoly.vars :=
            fun hm => hi1 (Formula.arithPoly_vars_subset_varSupport _ hm)
          have hdeg1 : (args 1).arithPoly.degreeOf i = 0 := by
            by_contra hne
            exact hv1 (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne)
          have hdeg0 := ih 0 (hargs 0)
          omega
        · have hv0 : i ∉ (args 0).arithPoly.vars :=
            fun hm => hi0 (Formula.arithPoly_vars_subset_varSupport _ hm)
          have hdeg0 : (args 0).arithPoly.degreeOf i = 0 := by
            by_contra hne
            exact hv0 (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne)
          have hdeg1 := ih 1 (hargs 1)
          omega
      exact (MvPolynomial.degreeOf_mul_le i _ _).trans hle

/-- Horton–Strahler rank on `Formula (arithSignature F) n`, ignoring variable-free constant
subtrees. -/
def Formula.svRank {F : Type*} {n : ℕ} : Formula (arithSignature F) n → ℕ
  | .input _ => 1
  | .gate (.const _) _ => 0
  | .gate .add args | .gate .mul args =>
    let Φ₁ := args 0
    let Φ₂ := args 1
    if Φ₁.varSupport = ∅ then Φ₂.svRank
    else if Φ₂.varSupport = ∅ then Φ₁.svRank
    else if Φ₁.svRank = Φ₂.svRank then Φ₁.svRank + 1
    else max Φ₁.svRank Φ₂.svRank

/-- Unfolding lemma for `Formula.svRank` on input leaves. -/
theorem Formula.svRank_input {F : Type*} {n : ℕ} (i : Fin n) :
    (Formula.input i : Formula (arithSignature F) n).svRank = 1 := by
  rw [Formula.svRank]

/-- Unfolding lemma for `Formula.svRank` on constant gates. -/
theorem Formula.svRank_const {F : Type*} {n : ℕ} (c : F)
    (args : Fin 0 → Formula (arithSignature F) n) :
    (Formula.gate (ArithOp.const c) args).svRank = 0 := by
  rw [Formula.svRank]

/-- Unfolding lemma for `Formula.svRank` on addition gates. -/
theorem Formula.svRank_add {F : Type*} {n : ℕ} (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .add rfl Φ₁ Φ₂).svRank =
      if Φ₁.varSupport = ∅ then Φ₂.svRank
      else if Φ₂.varSupport = ∅ then Φ₁.svRank
      else if Φ₁.svRank = Φ₂.svRank then Φ₁.svRank + 1
      else max Φ₁.svRank Φ₂.svRank := by
  rw [Formula.gate₂, Formula.svRank]
  rfl

/-- Unfolding lemma for `Formula.svRank` on multiplication gates. -/
theorem Formula.svRank_mul {F : Type*} {n : ℕ} (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ Φ₂).svRank =
      if Φ₁.varSupport = ∅ then Φ₂.svRank
      else if Φ₂.varSupport = ∅ then Φ₁.svRank
      else if Φ₁.svRank = Φ₂.svRank then Φ₁.svRank + 1
      else max Φ₁.svRank Φ₂.svRank := by
  rw [Formula.gate₂, Formula.svRank]
  rfl

private theorem Formula.svRank_eq_zero_of_varSupport_eq_empty {F : Type*} {n : ℕ}
    {Φ : Formula (arithSignature F) n} (h : Φ.varSupport = ∅) :
    Φ.svRank = 0 := by
  induction Φ with
  | input i => simp at h
  | gate op args ih =>
    cases op with
    | const _ => exact Formula.svRank_const _ _
    | add =>
      rw [Formula.gate_add_eq_gate₂, Formula.varSupport_gate₂, Finset.union_eq_empty] at h
      rw [Formula.gate_add_eq_gate₂, Formula.svRank_add, ite_eq_left h.1]
      exact ih 1 h.2
    | mul =>
      rw [Formula.gate_mul_eq_gate₂, Formula.varSupport_gate₂, Finset.union_eq_empty] at h
      rw [Formula.gate_mul_eq_gate₂, Formula.svRank_mul, ite_eq_left h.1]
      exact ih 1 h.2

private abbrev svRankBin {α : Type*} [DecidableEq α] (s₀ s₁ : Finset α) (r₀ r₁ : ℕ) : ℕ :=
  if s₀ = ∅ then r₁
  else if s₁ = ∅ then r₀
  else if r₀ = r₁ then r₀ + 1
  else max r₀ r₁

private theorem svRankBin_pos {α : Type*} [DecidableEq α] {s₀ s₁ : Finset α} {r₀ r₁ : ℕ}
    (hne : (s₀ ∪ s₁).Nonempty) (h0 : s₀.Nonempty → 1 ≤ r₀) (h1 : s₁.Nonempty → 1 ≤ r₁) :
    1 ≤ svRankBin s₀ s₁ r₀ r₁ := by
  dsimp only [svRankBin]
  by_cases hem0 : s₀ = ∅
  · rw [ite_eq_left hem0]
    rcases hne with ⟨x, hx⟩
    rw [hem0, Finset.empty_union] at hx
    exact h1 ⟨x, hx⟩
  · rw [ite_eq_right hem0]
    have hr0 := h0 (Finset.ne_empty_iff_nonempty.mp hem0)
    by_cases hem1 : s₁ = ∅
    · rw [ite_eq_left hem1]
      exact hr0
    · rw [ite_eq_right hem1]
      split_ifs <;> omega

private theorem two_pow_sub_one_le_card_svRankBin {α : Type*} [DecidableEq α]
    {s₀ s₁ : Finset α} {r₀ r₁ : ℕ} (hdisj : Disjoint s₀ s₁) (hne : (s₀ ∪ s₁).Nonempty)
    (ih0 : s₀.Nonempty → 2 ^ (r₀ - 1) ≤ s₀.card)
    (ih1 : s₁.Nonempty → 2 ^ (r₁ - 1) ≤ s₁.card)
    (hr0 : s₀.Nonempty → 1 ≤ r₀) :
    2 ^ (svRankBin s₀ s₁ r₀ r₁ - 1) ≤ (s₀ ∪ s₁).card := by
  rw [Finset.card_union_of_disjoint hdisj]
  dsimp only [svRankBin]
  by_cases h0 : s₀ = ∅
  · have hne1 : s₁.Nonempty := by simpa [h0] using hne
    rw [ite_eq_left h0]
    exact (ih1 hne1).trans (Nat.le_add_left _ _)
  · have hne0 : s₀.Nonempty := Finset.ne_empty_iff_nonempty.mp h0
    rw [ite_eq_right h0]
    by_cases h1 : s₁ = ∅
    · rw [ite_eq_left h1]
      exact (ih0 hne0).trans (Nat.le_add_right _ _)
    · have hne1 : s₁.Nonempty := Finset.ne_empty_iff_nonempty.mp h1
      rw [ite_eq_right h1]
      have hle0 := ih0 hne0
      have hle1 := ih1 hne1
      have hpos0 := hr0 hne0
      split_ifs with heq
      · have hpow0 : 2 ^ r₀ = 2 * 2 ^ (r₀ - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos0, pow_succ']
        rw [← heq] at hle1
        rw [Nat.add_sub_cancel, hpow0]
        omega
      · rcases Nat.le_total r₀ r₁ with hle | hle
        · rw [max_eq_right hle]
          exact hle1.trans (Nat.le_add_left _ _)
        · rw [max_eq_left hle]
          exact hle0.trans (Nat.le_add_right _ _)

private theorem Formula.one_le_svRank_of_nonempty {F : Type*} {n : ℕ}
    {Φ : Formula (arithSignature F) n} (h : Φ.varSupport.Nonempty) :
    1 ≤ Φ.svRank := by
  induction Φ with
  | input _ => rw [Formula.svRank_input]
  | gate op args ih =>
    cases op with
    | const _ => simp [Formula.varSupport, supportInterpretation] at h
    | add =>
      rw [Formula.gate_add_eq_gate₂, Formula.varSupport_gate₂] at h
      rw [Formula.gate_add_eq_gate₂, Formula.svRank_add]
      exact svRankBin_pos h (ih 0) (ih 1)
    | mul =>
      rw [Formula.gate_mul_eq_gate₂, Formula.varSupport_gate₂] at h
      rw [Formula.gate_mul_eq_gate₂, Formula.svRank_mul]
      exact svRankBin_pos h (ih 0) (ih 1)

private theorem Formula.svRank_le_mul_left {F : Type*} {n : ℕ}
    (Φ₀ Φ₁ : Formula (arithSignature F) n) :
    Φ₀.svRank ≤ (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₀ Φ₁).svRank := by
  rw [Formula.svRank_mul]
  by_cases h0 : Φ₀.varSupport = ∅
  · rw [Formula.svRank_eq_zero_of_varSupport_eq_empty h0]; exact Nat.zero_le _
  · rw [ite_eq_right h0]
    by_cases h1 : Φ₁.varSupport = ∅
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]; split_ifs <;> omega

private theorem Formula.svRank_le_mul_right {F : Type*} {n : ℕ}
    (Φ₀ Φ₁ : Formula (arithSignature F) n) :
    Φ₁.svRank ≤ (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₀ Φ₁).svRank := by
  rw [Formula.svRank_mul]
  by_cases h0 : Φ₀.varSupport = ∅
  · rw [ite_eq_left h0]
  · rw [ite_eq_right h0]
    by_cases h1 : Φ₁.varSupport = ∅
    · rw [Formula.svRank_eq_zero_of_varSupport_eq_empty h1]; exact Nat.zero_le _
    · rw [ite_eq_right h1]; split_ifs <;> omega

/-- Horton–Strahler variable lower bound: every read-once formula with nonempty support
satisfies `2 ^ (Φ.svRank - 1) ≤ Φ.varSupport.card`. -/
theorem Formula.two_pow_sub_one_le_card_varSupport {F : Type*} {n : ℕ}
    {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) (hne : Φ.varSupport.Nonempty) :
    2 ^ (Φ.svRank - 1) ≤ Φ.varSupport.card := by
  induction Φ with
  | input i => simp [Formula.svRank_input]
  | gate op args ih =>
    cases op with
    | const _ => simp [Formula.varSupport, supportInterpretation] at hne
    | add =>
      rw [Formula.gate_add_eq_gate₂, Formula.isReadOnce_add_iff] at hRO
      rcases hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [Formula.gate_add_eq_gate₂, Formula.varSupport_gate₂] at hne ⊢
      rw [Formula.svRank_add]
      exact two_pow_sub_one_le_card_svRankBin hdisj hne (ih 0 hRO0) (ih 1 hRO1)
        Formula.one_le_svRank_of_nonempty
    | mul =>
      rw [Formula.gate_mul_eq_gate₂, Formula.isReadOnce_mul_iff] at hRO
      rcases hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [Formula.gate_mul_eq_gate₂, Formula.varSupport_gate₂] at hne ⊢
      rw [Formula.svRank_mul]
      exact two_pow_sub_one_le_card_svRankBin hdisj hne (ih 0 hRO0) (ih 1 hRO1)
        Formula.one_le_svRank_of_nonempty

/-- Universal logarithmic upper bound on Horton–Strahler rank: every `n`-variable read-once
formula has `Φ.svRank ≤ Nat.log 2 n + 1`. -/
theorem Formula.svRank_le_log_add_one {F : Type*} {n : ℕ}
    {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) :
    Φ.svRank ≤ Nat.log 2 n + 1 := by
  by_cases hem : Φ.varSupport = ∅
  · rw [Formula.svRank_eq_zero_of_varSupport_eq_empty hem]
    exact Nat.zero_le _
  · have hne : Φ.varSupport.Nonempty := Finset.ne_empty_iff_nonempty.mp hem
    have hpow := Formula.two_pow_sub_one_le_card_varSupport hRO hne
    have hcard : Φ.varSupport.card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ Φ.varSupport
    have hlog : Φ.svRank - 1 ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide) (hpow.trans hcard)
    omega

/-- Syntactic partial derivative on `Formula (arithSignature F) n`. At binary gates, `IsReadOnce`
ensures `j` appears in at most one child's input support. -/
def Formula.deriv {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n) :
    Formula (arithSignature F) n → Formula (arithSignature F) n
  | .input i => Formula.gate (ArithOp.const (if j = i then 1 else 0)) Fin.elim0
  | .gate (.const _) _ => Formula.gate (ArithOp.const 0) Fin.elim0
  | .gate .add args =>
    if j ∈ (args 0).varSupport then (args 0).deriv j else (args 1).deriv j
  | .gate .mul args =>
    if j ∈ (args 0).varSupport then
      Formula.gate₂ (σ := arithSignature F) .mul rfl ((args 0).deriv j) (args 1)
    else if j ∈ (args 1).varSupport then
      Formula.gate₂ (σ := arithSignature F) .mul rfl (args 0) ((args 1).deriv j)
    else Formula.gate (ArithOp.const 0) Fin.elim0

/-- Unfolding lemma for `Formula.deriv` on input leaves. -/
theorem Formula.deriv_input {F : Type*} [Zero F] [One F] {n : ℕ} (j i : Fin n) :
    (Formula.input i : Formula (arithSignature F) n).deriv j =
      Formula.gate (ArithOp.const (if j = i then 1 else 0)) Fin.elim0 := by
  rw [Formula.deriv]

/-- Unfolding lemma for `Formula.deriv` on constant gates. -/
theorem Formula.deriv_const {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n) (c : F)
    (args : Fin 0 → Formula (arithSignature F) n) :
    (Formula.gate (ArithOp.const c) args).deriv j =
      Formula.gate (ArithOp.const 0) Fin.elim0 := by
  rw [Formula.deriv]

/-- Unfolding lemma for `Formula.deriv` on addition gates. -/
theorem Formula.deriv_add {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n)
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .add rfl Φ₁ Φ₂).deriv j =
      if j ∈ Φ₁.varSupport then Φ₁.deriv j else Φ₂.deriv j := by
  rw [Formula.gate₂, Formula.deriv]
  rfl

/-- Unfolding lemma for `Formula.deriv` on multiplication gates. -/
theorem Formula.deriv_mul {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n)
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ Φ₂).deriv j =
      if j ∈ Φ₁.varSupport then Formula.gate₂ (σ := arithSignature F) .mul rfl (Φ₁.deriv j) Φ₂
      else if j ∈ Φ₂.varSupport then Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ (Φ₂.deriv j)
      else Formula.gate (ArithOp.const 0) Fin.elim0 := by
  rw [Formula.gate₂, Formula.deriv]
  rfl

/-- Syntactic differentiation removes `j` from the input support without adding other variables. -/
theorem Formula.varSupport_deriv_subset {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n)
    {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) :
    (Φ.deriv j).varSupport ⊆ Φ.varSupport.erase j := by
  induction Φ with
  | input i =>
    rw [Formula.deriv_input, Formula.varSupport_gate]
    simp
  | gate op args ih =>
    cases op with
    | const c =>
      rw [Formula.deriv_const, Formula.varSupport_gate]
      simp
    | add =>
      rw [Formula.gate_add_eq_gate₂, Formula.isReadOnce_add_iff] at hRO
      rw [Formula.gate_add_eq_gate₂, Formula.deriv_add, Formula.varSupport_gate₂]
      split_ifs with hj0
      · exact (ih 0 hRO.2.1).trans (Finset.erase_subset_erase j Finset.subset_union_left)
      · exact (ih 1 hRO.2.2).trans (Finset.erase_subset_erase j Finset.subset_union_right)
    | mul =>
      rw [Formula.gate_mul_eq_gate₂, Formula.isReadOnce_mul_iff] at hRO
      rcases hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [Formula.gate_mul_eq_gate₂, Formula.deriv_mul, Formula.varSupport_gate₂]
      split_ifs with hj0 hj1
      · rw [Formula.varSupport_gate₂]
        refine Finset.union_subset ((ih 0 hRO0).trans
          (Finset.erase_subset_erase j Finset.subset_union_left)) ?_
        have hjnot : j ∉ (args 1).varSupport := Finset.disjoint_left.mp hdisj hj0
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun heq => hjnot (heq ▸ hx), Finset.mem_union_right _ hx⟩
      · rw [Formula.varSupport_gate₂]
        refine Finset.union_subset ?_ ((ih 1 hRO1).trans
          (Finset.erase_subset_erase j Finset.subset_union_right))
        have hjnot : j ∉ (args 0).varSupport := Finset.disjoint_right.mp hdisj hj1
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun heq => hjnot (heq ▸ hx), Finset.mem_union_left _ hx⟩
      · rw [Formula.varSupport_gate]
        simp

/-- Syntactic differentiation preserves read-once decomposability. -/
theorem Formula.IsReadOnce.deriv {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n)
    {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) :
    (Φ.deriv j).IsReadOnce := by
  induction Φ with
  | input i =>
    rw [Formula.deriv_input]
    exact Formula.isReadOnce_const _ _
  | gate op args ih =>
    cases op with
    | const c =>
      rw [Formula.deriv_const]
      exact Formula.isReadOnce_const _ _
    | add =>
      rw [Formula.gate_add_eq_gate₂, Formula.isReadOnce_add_iff] at hRO
      rw [Formula.gate_add_eq_gate₂, Formula.deriv_add]
      split_ifs
      · exact ih 0 hRO.2.1
      · exact ih 1 hRO.2.2
    | mul =>
      rw [Formula.gate_mul_eq_gate₂, Formula.isReadOnce_mul_iff] at hRO
      rcases hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [Formula.gate_mul_eq_gate₂, Formula.deriv_mul]
      split_ifs
      · rw [Formula.isReadOnce_mul_iff]
        have hsub : ((args 0).deriv j).varSupport ⊆ (args 0).varSupport :=
          (Formula.varSupport_deriv_subset j hRO0).trans (Finset.erase_subset _ _)
        exact ⟨Finset.disjoint_of_subset_left hsub hdisj, ih 0 hRO0, hRO1⟩
      · rw [Formula.isReadOnce_mul_iff]
        have hsub : ((args 1).deriv j).varSupport ⊆ (args 1).varSupport :=
          (Formula.varSupport_deriv_subset j hRO1).trans (Finset.erase_subset _ _)
        exact ⟨Finset.disjoint_of_subset_right hsub hdisj, hRO0, ih 1 hRO1⟩
      · exact Formula.isReadOnce_const _ _

private theorem svRank_combine_mono {r₀' r₀ r₁ : ℕ} (h : r₀' ≤ r₀) :
    (if r₀' = r₁ then r₀' + 1 else max r₀' r₁) ≤
      (if r₀ = r₁ then r₀ + 1 else max r₀ r₁) := by
  split_ifs <;> omega

private theorem svRank_combine_symm_mono {r₀ r₁' r₁ : ℕ} (h : r₁' ≤ r₁) :
    (if r₀ = r₁' then r₀ + 1 else max r₀ r₁') ≤
      (if r₀ = r₁ then r₀ + 1 else max r₀ r₁) := by
  split_ifs <;> omega

/-- Syntactic differentiation never increases Horton–Strahler rank. -/
theorem Formula.svRank_deriv_le {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n)
    {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) :
    (Φ.deriv j).svRank ≤ Φ.svRank := by
  induction Φ with
  | input i =>
    rw [Formula.deriv_input, Formula.svRank_const, Formula.svRank_input]
    exact Nat.zero_le 1
  | gate op args ih =>
    cases op with
    | const c =>
      rw [Formula.deriv_const, Formula.svRank_const, Formula.svRank_const]
    | add =>
      rw [Formula.gate_add_eq_gate₂, Formula.isReadOnce_add_iff] at hRO
      rw [Formula.gate_add_eq_gate₂, Formula.deriv_add, Formula.svRank_add]
      by_cases hj0 : j ∈ (args 0).varSupport
      · rw [ite_eq_left hj0]
        have h0ne : (args 0).varSupport ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr ⟨j, hj0⟩
        rw [ite_eq_right h0ne]
        have ih0 := ih 0 hRO.2.1
        split_ifs <;> omega
      · rw [ite_eq_right hj0]
        by_cases h0 : (args 0).varSupport = ∅
        · rw [ite_eq_left h0]; exact ih 1 hRO.2.2
        · rw [ite_eq_right h0]
          by_cases h1 : (args 1).varSupport = ∅
          · rw [ite_eq_left h1]
            have hd1 : ((args 1).deriv j).varSupport = ∅ :=
              Finset.subset_empty.mp ((Formula.varSupport_deriv_subset j hRO.2.2).trans
                (by rw [h1, Finset.erase_empty]))
            rw [Formula.svRank_eq_zero_of_varSupport_eq_empty hd1]
            exact Nat.zero_le _
          · rw [ite_eq_right h1]
            have ih1 := ih 1 hRO.2.2
            split_ifs <;> omega
    | mul =>
      rw [Formula.gate_mul_eq_gate₂, Formula.isReadOnce_mul_iff] at hRO
      rw [Formula.gate_mul_eq_gate₂, Formula.deriv_mul, Formula.svRank_mul]
      by_cases hj0 : j ∈ (args 0).varSupport
      · rw [ite_eq_left hj0, Formula.svRank_mul]
        have h0ne : (args 0).varSupport ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr ⟨j, hj0⟩
        rw [ite_eq_right h0ne]
        by_cases hd0 : ((args 0).deriv j).varSupport = ∅
        · rw [ite_eq_left hd0]
          by_cases h1 : (args 1).varSupport = ∅
          · rw [ite_eq_left h1, Formula.svRank_eq_zero_of_varSupport_eq_empty h1]
            exact Nat.zero_le _
          · rw [ite_eq_right h1]
            split_ifs <;> omega
        · rw [ite_eq_right hd0]
          by_cases h1 : (args 1).varSupport = ∅
          · rw [ite_eq_left h1, ite_eq_left h1]
            exact ih 0 hRO.2.1
          · rw [ite_eq_right h1, ite_eq_right h1]
            exact svRank_combine_mono (ih 0 hRO.2.1)
      · rw [ite_eq_right hj0]
        by_cases hj1 : j ∈ (args 1).varSupport
        · rw [ite_eq_left hj1, Formula.svRank_mul]
          have h1ne : (args 1).varSupport ≠ ∅ := Finset.ne_empty_iff_nonempty.mpr ⟨j, hj1⟩
          by_cases h0 : (args 0).varSupport = ∅
          · rw [ite_eq_left h0, ite_eq_left h0]
            exact ih 1 hRO.2.2
          · rw [ite_eq_right h0, ite_eq_right h0, ite_eq_right h1ne]
            by_cases hd1 : ((args 1).deriv j).varSupport = ∅
            · rw [ite_eq_left hd1]
              split_ifs <;> omega
            · rw [ite_eq_right hd1]
              exact svRank_combine_symm_mono (ih 1 hRO.2.2)
        · rw [ite_eq_right hj1, Formula.svRank_const]
          exact Nat.zero_le _

private theorem Formula.nodeCount_deriv_le {F : Type*} [Zero F] [One F] {n : ℕ} (j : Fin n)
    (Φ : Formula (arithSignature F) n) :
    (Φ.deriv j).nodeCount ≤ Φ.nodeCount := by
  induction Φ with
  | input i =>
    rw [Formula.deriv_input, Formula.nodeCount_gate, Formula.nodeCount_input]
    simp
  | gate op args ih =>
    cases op with
    | const c =>
      rw [Formula.deriv_const, Formula.nodeCount_gate, Formula.nodeCount_gate]
      simp
    | add =>
      nth_rw 1 [Formula.gate_add_eq_gate₂, Formula.deriv_add]
      rw [Formula.nodeCount_gate, Fin.sum_univ_two]
      split_ifs
      · exact (ih 0).trans (by omega)
      · exact (ih 1).trans (by omega)
    | mul =>
      nth_rw 1 [Formula.gate_mul_eq_gate₂, Formula.deriv_mul]
      rw [Formula.nodeCount_gate, Fin.sum_univ_two]
      split_ifs
      · dsimp only [Formula.gate₂]
        rw [Formula.nodeCount_gate, Fin.sum_univ_two]
        have := ih 0
        simp only [Fin.cast_refl, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      · dsimp only [Formula.gate₂]
        rw [Formula.nodeCount_gate, Fin.sum_univ_two]
        have := ih 1
        simp only [Fin.cast_refl, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        omega
      · rw [Formula.nodeCount_gate]
        simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
        omega

/-- Semantic soundness of syntactic differentiation: for every read-once arithmetic formula `Φ`,
`(Φ.deriv j).arithPoly = MvPolynomial.pderiv j Φ.arithPoly`. -/
theorem Formula.arithPoly_deriv {F : Type*} [CommSemiring F] {n : ℕ} (j : Fin n)
    {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) :
    (Φ.deriv j).arithPoly = MvPolynomial.pderiv j Φ.arithPoly := by
  induction Φ with
  | input i =>
    rw [Formula.deriv_input, Formula.arithPoly_const, Formula.arithPoly_input]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  | gate op args ih =>
    cases op with
    | const c =>
      rw [Formula.deriv_const, Formula.arithPoly_const, Formula.arithPoly_const,
        MvPolynomial.pderiv_C]
      simp
    | add =>
      rw [Formula.gate_add_eq_gate₂, Formula.isReadOnce_add_iff] at hRO
      rcases hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [Formula.gate_add_eq_gate₂, Formula.deriv_add, Formula.arithPoly_gate₂_add, map_add]
      split_ifs with hj0
      · have hj1 : j ∉ (args 1).arithPoly.vars :=
          fun hm => (Finset.disjoint_left.mp hdisj hj0)
            (Formula.arithPoly_vars_subset_varSupport _ hm)
        rw [ih 0 hRO0, MvPolynomial.pderiv_eq_zero_of_notMem_vars hj1, add_zero]
      · have hj0' : j ∉ (args 0).arithPoly.vars :=
          fun hm => hj0 (Formula.arithPoly_vars_subset_varSupport _ hm)
        rw [ih 1 hRO1, MvPolynomial.pderiv_eq_zero_of_notMem_vars hj0', zero_add]
    | mul =>
      rw [Formula.gate_mul_eq_gate₂, Formula.isReadOnce_mul_iff] at hRO
      rcases hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [Formula.gate_mul_eq_gate₂, Formula.deriv_mul, Formula.arithPoly_gate₂_mul,
        MvPolynomial.pderiv_mul]
      split_ifs with hj0 hj1
      · have hj1' : j ∉ (args 1).arithPoly.vars :=
          fun hm => (Finset.disjoint_left.mp hdisj hj0)
            (Formula.arithPoly_vars_subset_varSupport _ hm)
        rw [Formula.arithPoly_gate₂_mul, ih 0 hRO0,
          MvPolynomial.pderiv_eq_zero_of_notMem_vars hj1', mul_zero, add_zero]
      · have hj0' : j ∉ (args 0).arithPoly.vars :=
          fun hm => hj0 (Formula.arithPoly_vars_subset_varSupport _ hm)
        rw [Formula.arithPoly_gate₂_mul, ih 1 hRO1,
          MvPolynomial.pderiv_eq_zero_of_notMem_vars hj0', zero_mul, zero_add]
      · have hj0' : j ∉ (args 0).arithPoly.vars :=
          fun hm => hj0 (Formula.arithPoly_vars_subset_varSupport _ hm)
        have hj1' : j ∉ (args 1).arithPoly.vars :=
          fun hm => hj1 (Formula.arithPoly_vars_subset_varSupport _ hm)
        rw [Formula.arithPoly_const, MvPolynomial.pderiv_eq_zero_of_notMem_vars hj0',
          MvPolynomial.pderiv_eq_zero_of_notMem_vars hj1', zero_mul, mul_zero, add_zero, map_zero]

/-- Syntactic `0`-justification of an arithmetic formula: every multiplication gate has both
children evaluating to nonzero scalars at `0`. On formulas, this is strictly stronger than
semantic `0`-justification (e.g., `(const 2).mkMul (.input 0)` fails `IsZeroJustified`). -/
def Formula.IsZeroJustified {F : Type*} [CommSemiring F] {n : ℕ} :
    Formula (arithSignature F) n → Prop
  | .input _ => True
  | .gate (.const _) _ => True
  | .gate .add args => (args 0).IsZeroJustified ∧ (args 1).IsZeroJustified
  | .gate .mul args =>
    (args 0).arithPoly.eval 0 ≠ 0 ∧ (args 1).arithPoly.eval 0 ≠ 0 ∧
      (args 0).IsZeroJustified ∧ (args 1).IsZeroJustified

/-- Unfolding lemma for `Formula.IsZeroJustified` on input leaves. -/
theorem Formula.isZeroJustified_input {F : Type*} [CommSemiring F] {n : ℕ} (i : Fin n) :
    (Formula.input i : Formula (arithSignature F) n).IsZeroJustified := trivial

/-- Unfolding lemma for `Formula.IsZeroJustified` on constant gates. -/
theorem Formula.isZeroJustified_const {F : Type*} [CommSemiring F] {n : ℕ} (c : F)
    (args : Fin 0 → Formula (arithSignature F) n) :
    (Formula.gate (ArithOp.const c) args).IsZeroJustified := trivial

/-- Unfolding lemma for `Formula.IsZeroJustified` on addition gates. -/
theorem Formula.isZeroJustified_add_iff {F : Type*} [CommSemiring F] {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .add rfl Φ₁ Φ₂).IsZeroJustified ↔
      Φ₁.IsZeroJustified ∧ Φ₂.IsZeroJustified := by
  rw [Formula.gate₂, Formula.IsZeroJustified]
  rfl

/-- Unfolding lemma for `Formula.IsZeroJustified` on multiplication gates. -/
theorem Formula.isZeroJustified_mul_iff {F : Type*} [CommSemiring F] {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ Φ₂).IsZeroJustified ↔
      Φ₁.arithPoly.eval 0 ≠ 0 ∧ Φ₂.arithPoly.eval 0 ≠ 0 ∧
        Φ₁.IsZeroJustified ∧ Φ₂.IsZeroJustified := by
  rw [Formula.gate₂, Formula.IsZeroJustified]
  rfl

/-- Bottom-up structural constant evaluator on `Formula (arithSignature F) n`. -/
def Formula.simplifyConst {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ} :
    Formula (arithSignature F) n → Option F
  | .input _ => none
  | .gate (.const c) _ => some c
  | .gate .add args =>
    match (args 0).simplifyConst, (args 1).simplifyConst with
    | some c₁, some c₂ => some (c₁ + c₂)
    | _, _ => none
  | .gate .mul args =>
    let o₁ := (args 0).simplifyConst
    let o₂ := (args 1).simplifyConst
    if o₁ = some 0 ∨ o₂ = some 0 then some 0
    else match o₁, o₂ with
      | some c₁, some c₂ => some (c₁ * c₂)
      | _, _ => none

/-- Unfolding lemma for `Formula.simplifyConst` on input leaves. -/
theorem Formula.simplifyConst_input {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (i : Fin n) :
    (Formula.input i : Formula (arithSignature F) n).simplifyConst = none := by
  rw [Formula.simplifyConst]

/-- Unfolding lemma for `Formula.simplifyConst` on constant gates. -/
theorem Formula.simplifyConst_const {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (c : F) (args : Fin 0 → Formula (arithSignature F) n) :
    (Formula.gate (ArithOp.const c) args).simplifyConst = some c := by
  rw [Formula.simplifyConst]

/-- Unfolding lemma for `Formula.simplifyConst` on addition gates. -/
theorem Formula.simplifyConst_add {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .add rfl Φ₁ Φ₂).simplifyConst =
      match Φ₁.simplifyConst, Φ₂.simplifyConst with
      | some c₁, some c₂ => some (c₁ + c₂)
      | _, _ => none := by
  rw [Formula.gate₂, Formula.simplifyConst]
  rfl

/-- Unfolding lemma for `Formula.simplifyConst` on multiplication gates. -/
theorem Formula.simplifyConst_mul {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (Φ₁ Φ₂ : Formula (arithSignature F) n) :
    (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₁ Φ₂).simplifyConst =
      if Φ₁.simplifyConst = some 0 ∨ Φ₂.simplifyConst = some 0 then some 0
      else match Φ₁.simplifyConst, Φ₂.simplifyConst with
        | some c₁, some c₂ => some (c₁ * c₂)
        | _, _ => none := by
  rw [Formula.gate₂, Formula.simplifyConst]
  rfl

/-- Bottom-up decidable white-box identity test for read-once arithmetic formulas. -/
def Formula.isZero {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (Φ : Formula (arithSignature F) n) : Bool :=
  Φ.simplifyConst == some 0

/-- Unfolding lemma for `Formula.isZero`. -/
theorem Formula.isZero_eq {F : Type*} [CommSemiring F] [DecidableEq F] {n : ℕ}
    (Φ : Formula (arithSignature F) n) :
    Φ.isZero = (Φ.simplifyConst == some 0) := by
  rw [Formula.isZero]

private theorem exists_pderiv_ne_zero_of_not_const {F : Type*} [CommSemiring F]
    {n : ℕ} {p : MvPolynomial (Fin n) F} (hml : ∀ i, p.degreeOf i ≤ 1)
    (hnc : ∀ c : F, p ≠ C c) :
    ∃ j : Fin n, pderiv j p ≠ 0 := by
  by_contra hall
  push Not at hall
  have hvars : p.vars = ∅ := by
    by_contra hne
    obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hne
    have hdeg1 : p.degreeOf j = 1 := by
      have h0 := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj
      have h1 := hml j
      omega
    have hsup : ∃ m ∈ p.support, m j = 1 := by
      by_contra hm
      push Not at hm
      have hle : p.degreeOf j ≤ 0 := by
        rw [MvPolynomial.degreeOf_le_iff]
        intro m hms
        have := hm m hms
        have hmj := MvPolynomial.le_degreeOf_of_mem_support j hms
        have := hml j
        omega
      omega
    obtain ⟨m, hm, hmj⟩ := hsup
    have hc : (pderiv j p).coeff (m - Finsupp.single j 1) = p.coeff m * 1 := by
      rw [MvPolynomial.coeff_pderiv]
      have heq : m - Finsupp.single j 1 + Finsupp.single j 1 = m := by
        ext k
        simp only [FunLike.coe_add, Finsupp.tsub_apply, Pi.add_apply, Finsupp.single_apply]
        split_ifs with hk
        · subst hk; omega
        · omega
      have hval : (m - Finsupp.single j 1 : Fin n →₀ ℕ) j = 0 := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      rw [heq, hval]
      simp
    have h0 := congrArg (fun q => q.coeff (m - Finsupp.single j 1)) (hall j)
    rw [AddMonoidAlgebra.coeff_zero, zero_apply, hc, mul_one] at h0
    exact MvPolynomial.mem_support_iff.mp hm h0
  exact hnc (p.coeff 0) (MvPolynomial.vars_eq_empty_iff_eq_C.mp hvars)

private theorem Formula.exists_arithPoly_eq_C_of_pderiv_eq_zero {F : Type*} [CommRing F] {n : ℕ}
    {Φ₀ Φ₁ : Formula (arithSignature F) n}
    (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport) (hRO₀ : Φ₀.IsReadOnce)
    (hpd : ∀ j : Fin n, pderiv j Φ₁.arithPoly = 0 → pderiv j Φ₀.arithPoly = 0) :
    ∃ a : F, Φ₀.arithPoly = C a := by
  by_contra hnc
  push Not at hnc
  obtain ⟨j, hj⟩ := exists_pderiv_ne_zero_of_not_const
    hRO₀.isSyntacticallyMultilinear.degreeOf_arithPoly_le_one hnc
  have hjmem : j ∈ Φ₀.varSupport := by
    by_contra hnot
    exact hj (pderiv_eq_zero_of_notMem_varSupport hnot)
  exact hj (hpd j (pderiv_eq_zero_of_disjoint hdisj hjmem))

private theorem Formula.exists_arithPoly_eq_C_of_add_eq_C {F : Type*} [CommRing F] {n : ℕ}
    {Φ₀ Φ₁ : Formula (arithSignature F) n} {c : F}
    (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport) (hRO₀ : Φ₀.IsReadOnce)
    (heq : Φ₀.arithPoly + Φ₁.arithPoly = C c) :
    ∃ a : F, Φ₀.arithPoly = C a :=
  Formula.exists_arithPoly_eq_C_of_pderiv_eq_zero hdisj hRO₀ fun j hj1 => by
    have h := congrArg (MvPolynomial.pderiv j) heq
    rw [map_add, MvPolynomial.pderiv_C, hj1, add_zero] at h
    exact h

private theorem Formula.exists_arithPoly_eq_C_of_mul_eq_C {F : Type*} [CommRing F] [IsDomain F]
    {n : ℕ} {Φ₀ Φ₁ : Formula (arithSignature F) n} {c : F}
    (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport) (hRO₀ : Φ₀.IsReadOnce)
    (hz₁ : Φ₁.arithPoly ≠ 0) (heq : Φ₀.arithPoly * Φ₁.arithPoly = C c) :
    ∃ a : F, Φ₀.arithPoly = C a :=
  Formula.exists_arithPoly_eq_C_of_pderiv_eq_zero hdisj hRO₀ fun j hj1 => by
    have h := congrArg (MvPolynomial.pderiv j) heq
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, hj1, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right hz₁

private theorem simplifyConst_match_some {F : Type*} [CommRing F] {n : ℕ}
    {o₀ o₁ : Option F} {p₀ p₁ : MvPolynomial (Fin n) F}
    {opF : F → F → F}
    {opP : MvPolynomial (Fin n) F → MvPolynomial (Fin n) F → MvPolynomial (Fin n) F}
    {c : F}
    (h : (match o₀, o₁ with | some a₀, some a₁ => some (opF a₀ a₁) | _, _ => none) = some c)
    (hop : ∀ a b : F, C (opF a b) = opP (C a) (C b))
    (h0 : ∀ a, o₀ = some a → p₀ = C a) (h1 : ∀ a, o₁ = some a → p₁ = C a) :
    opP p₀ p₁ = C c := by
  cases o₀ with
  | none => cases h
  | some a₀ =>
    cases o₁ with
    | none => cases h
    | some a₁ =>
      cases h
      rw [h0 a₀ rfl, h1 a₁ rfl, ← hop]

/-- Soundness and completeness of `Formula.simplifyConst`: on any read-once formula over an
integral domain, `Φ.simplifyConst = some c` holds if and only if `Φ.arithPoly = C c`. -/
theorem Formula.simplifyConst_eq_some_iff {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    {n : ℕ} {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) (c : F) :
    Φ.simplifyConst = some c ↔ Φ.arithPoly = C c := by
  induction Φ generalizing c with
  | input i =>
    refine ⟨fun h => by simp [Formula.simplifyConst] at h, fun h => ?_⟩
    exfalso
    have h1 := congrArg (MvPolynomial.degreeOf i) h
    rw [Formula.arithPoly_input, MvPolynomial.degreeOf_X_self, MvPolynomial.degreeOf_C] at h1
    exact one_ne_zero h1
  | gate op args ih =>
    cases op with
    | const a =>
      simp [Formula.simplifyConst, Formula.arithPoly_const]
    | add =>
      rw [Formula.gate_add_eq_gate₂, Formula.isReadOnce_add_iff] at hRO
      rcases hRO with ⟨hdisj, hRO0, hRO1⟩
      dsimp only [Formula.simplifyConst]
      rw [Formula.arithPoly_add]
      constructor
      · exact fun h => simplifyConst_match_some h (fun a b => map_add C a b)
          (fun a h => (ih 0 hRO0 a).mp h) (fun a h => (ih 1 hRO1 a).mp h)
      · intro heq
        obtain ⟨a₀, ha₀⟩ := Formula.exists_arithPoly_eq_C_of_add_eq_C hdisj hRO0 heq
        obtain ⟨a₁, ha₁⟩ := Formula.exists_arithPoly_eq_C_of_add_eq_C hdisj.symm hRO1
          (by rwa [add_comm])
        rw [(ih 0 hRO0 a₀).mpr ha₀, (ih 1 hRO1 a₁).mpr ha₁]
        rw [ha₀, ha₁, ← map_add] at heq
        exact congrArg some (MvPolynomial.C_injective _ _ heq)
    | mul =>
      rw [Formula.gate_mul_eq_gate₂, Formula.isReadOnce_mul_iff] at hRO
      rcases hRO with ⟨hdisj, hRO0, hRO1⟩
      dsimp only [Formula.simplifyConst]
      rw [Formula.arithPoly_mul]
      constructor
      · intro h
        split_ifs at h with h0
        · simp only [Option.some.injEq] at h
          rcases h0 with hs0 | hs1
          · rw [(ih 0 hRO0 0).mp hs0, map_zero, zero_mul, ← h, map_zero]
          · rw [(ih 1 hRO1 0).mp hs1, map_zero, mul_zero, ← h, map_zero]
        · exact simplifyConst_match_some h (fun a b => map_mul C a b)
            (fun a h => (ih 0 hRO0 a).mp h) (fun a h => (ih 1 hRO1 a).mp h)
      · intro heq
        by_cases hz : (args 0).arithPoly = 0 ∨ (args 1).arithPoly = 0
        · have hs0 : (args 0).simplifyConst = some 0 ∨ (args 1).simplifyConst = some 0 :=
            hz.imp (fun h => (ih 0 hRO0 0).mpr (by rwa [map_zero]))
              (fun h => (ih 1 hRO1 0).mpr (by rwa [map_zero]))
          rw [ite_eq_left hs0]
          have hmul0 : (args 0).arithPoly * (args 1).arithPoly = 0 :=
            hz.elim (fun h => by rw [h, zero_mul]) (fun h => by rw [h, mul_zero])
          rw [hmul0, ← map_zero C] at heq
          exact congrArg some (MvPolynomial.C_injective _ _ heq)
        · push Not at hz
          rcases hz with ⟨hz0, hz1⟩
          obtain ⟨a₀, ha₀⟩ := Formula.exists_arithPoly_eq_C_of_mul_eq_C hdisj hRO0 hz1 heq
          obtain ⟨a₁, ha₁⟩ := Formula.exists_arithPoly_eq_C_of_mul_eq_C hdisj.symm hRO1 hz0
            (by rwa [mul_comm])
          have ha₀0 : a₀ ≠ 0 := fun h => hz0 (by rw [ha₀, h, map_zero])
          have ha₁0 : a₁ ≠ 0 := fun h => hz1 (by rw [ha₁, h, map_zero])
          have hs0 : (args 0).simplifyConst = some a₀ := (ih 0 hRO0 a₀).mpr ha₀
          have hs1 : (args 1).simplifyConst = some a₁ := (ih 1 hRO1 a₁).mpr ha₁
          have hne0 : ¬ (args 0).simplifyConst = some 0 ∧ ¬ (args 1).simplifyConst = some 0 := by
            rw [hs0, hs1]
            exact ⟨fun h => ha₀0 (Option.some.inj h), fun h => ha₁0 (Option.some.inj h)⟩
          rw [ite_eq_right (not_or.mpr hne0), hs0, hs1]
          rw [ha₀, ha₁, ← map_mul] at heq
          exact congrArg some (MvPolynomial.C_injective _ _ heq)

/-- Soundness and completeness of the white-box identity test `Formula.isZero` on read-once
formulas over any integral domain with decidable equality. -/
theorem Formula.isZero_eq_true_iff {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F] {n : ℕ}
    {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) :
    Φ.isZero = true ↔ Φ.arithPoly = 0 := by
  rw [Formula.isZero_eq, beq_iff_eq, Formula.simplifyConst_eq_some_iff hRO 0, map_zero]

end ReadOnceDefs

namespace Arithmetic

open Cslib.Circuits

/-! ### 2. Shpilka–Volkovich generator and Horton–Strahler non-vanishing -/

/-- Shpilka–Volkovich `2k`-variable generator constructed from normalized Mathlib
`Lagrange.basis` polynomials over a field `F` at distinct field points `α : Fin n ↪ F`
([ShpilkaVolkovich2015]). Note that `Sum.inl` carries the scalar weights `y_ℓ` and `Sum.inr`
carries the Lagrange evaluation variables `z_ℓ` (swapped relative to the notation
`G_k(y, z)_i = ∑_j L_i(y_j) · z_j`).

Unlike the division-free `SumROABPPit.svGen` in
`CslibFrontier/Computability/Circuit/Arithmetic/SumROABPPit/Generator.lean` (which works over any
`[CommRing E]` using unnormalized products evaluating to `lagrangeScale α i` at `α i`),
normalization here ensures `(Lagrange.basis Finset.univ α i).eval (α j) = if i = j then 1 else 0`,
giving an unscaled additive shift `Polynomial.X` at coordinate `j` in the Horton–Strahler
partial-derivative induction without introducing `FractionRing` dependencies. -/
noncomputable def svGenerator {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) (k : ℕ) (i : Fin n) : MvPolynomial (Fin k ⊕ Fin k) F :=
  ∑ ℓ : Fin k, X (.inl ℓ) * Polynomial.aeval (X (.inr ℓ)) (Lagrange.basis Finset.univ α i)

/-- Unfolding lemma for `svGenerator`. -/
theorem svGenerator_eq {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) (k : ℕ) (i : Fin n) :
    svGenerator α k i =
      ∑ ℓ : Fin k, X (.inl ℓ) * Polynomial.aeval (X (.inr ℓ)) (Lagrange.basis Finset.univ α i) :=
  by rw [svGenerator]

/-- Evaluating a `svGenerator α k`-substituted polynomial at `(y, z) : Fin k ⊕ Fin k → F` equals
evaluating `p` at the Lagrange-interpolated point `i ↦ ∑ ℓ, y ℓ * L_i(z ℓ)`. -/
theorem eval_aeval_svGenerator {F : Type*} [Field F] {n k : ℕ}
    (α : Fin n ↪ F) (p : MvPolynomial (Fin n) F) (y z : Fin k → F) :
    MvPolynomial.eval (Sum.elim y z) (MvPolynomial.aeval (svGenerator α k) p) =
      MvPolynomial.eval
        (fun i => ∑ ℓ : Fin k, y ℓ * (Lagrange.basis Finset.univ α i).eval (z ℓ)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, eval_C, eval_C]
  | add p₁ p₂ h1 h2 =>
    rw [map_add, map_add, h1, h2, map_add]
  | mul_X p₁ i h1 =>
    rw [map_mul, MvPolynomial.aeval_X, map_mul, h1, map_mul, eval_X]
    congr 1
    simp only [svGenerator, map_sum, map_mul, eval_X, Sum.elim_inl]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    congr 1
    change (MvPolynomial.aeval (Sum.elim y z) : MvPolynomial (Fin k ⊕ Fin k) F →ₐ[F] F)
      (Polynomial.aeval (X (.inr ℓ)) (Lagrange.basis Finset.univ α i)) = _
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Sum.elim_inr]
    simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

private theorem eval_zero_aeval_svGenerator {F : Type*} [Field F] {n k : ℕ}
    (α : Fin n ↪ F) (p : MvPolynomial (Fin n) F) :
    MvPolynomial.eval 0 (MvPolynomial.aeval (svGenerator α k) p) = MvPolynomial.eval 0 p := by
  have h0 : (0 : Fin k ⊕ Fin k → F) = Sum.elim (0 : Fin k → F) (0 : Fin k → F) := by
    ext x; cases x <;> rfl
  rw [h0, eval_aeval_svGenerator]
  exact congrArg (fun x => MvPolynomial.eval x p) (funext fun i => by simp)

private theorem bind₁_svGenerator_mono {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) {k k' : ℕ} (hk : k ≤ k') {p : MvPolynomial (Fin n) F}
    (h : MvPolynomial.aeval (svGenerator α k) p ≠ 0) :
    MvPolynomial.aeval (svGenerator α k') p ≠ 0 := by
  let restrictVar : Fin k' ⊕ Fin k' → MvPolynomial (Fin k ⊕ Fin k) F
    | .inl ℓ => if hlt : ℓ.val < k then X (.inl ⟨ℓ.val, hlt⟩) else 0
    | .inr ℓ => if hlt : ℓ.val < k then X (.inr ⟨ℓ.val, hlt⟩) else 0
  have hgen (i : Fin n) :
      MvPolynomial.aeval restrictVar (svGenerator α k' i) = svGenerator α k i := by
    simp only [svGenerator, map_sum, map_mul, aeval_X]
    have hterm : ∀ ℓ' : Fin k',
        restrictVar (.inl ℓ') *
          MvPolynomial.aeval restrictVar
            (Polynomial.aeval (X (R := F) (.inr ℓ')) (Lagrange.basis Finset.univ α i)) =
        if hlt : ℓ'.val < k then
          X (R := F) (Sum.inl (⟨ℓ'.val, hlt⟩ : Fin k)) *
            Polynomial.aeval (X (R := F) (Sum.inr (⟨ℓ'.val, hlt⟩ : Fin k)))
              (Lagrange.basis Finset.univ α i)
        else 0 := fun ℓ' => by
      by_cases hlt : ℓ'.val < k
      · simp only [hlt, ↓reduceDIte, restrictVar]
        congr 1
        exact (Polynomial.aeval_algHom_apply (aeval restrictVar) _ _).symm.trans (by
          simp only [aeval_X, restrictVar, hlt, ↓reduceDIte])
      · simp [restrictVar, hlt]
    simp_rw [hterm]
    have hfilt :
        (∑ ℓ' : Fin k',
          if hlt : ℓ'.val < k then
            X (R := F) (Sum.inl (⟨ℓ'.val, hlt⟩ : Fin k)) *
              Polynomial.aeval (X (R := F) (Sum.inr (⟨ℓ'.val, hlt⟩ : Fin k)))
                (Lagrange.basis Finset.univ α i)
          else 0) =
        ∑ ℓ' ∈ Finset.univ.filter (fun ℓ' : Fin k' => ℓ'.val < k),
          if hlt : ℓ'.val < k then
            X (R := F) (Sum.inl (⟨ℓ'.val, hlt⟩ : Fin k)) *
              Polynomial.aeval (X (R := F) (Sum.inr (⟨ℓ'.val, hlt⟩ : Fin k)))
                (Lagrange.basis Finset.univ α i)
          else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ℓ' _ => ?_
      by_cases hlt : ℓ'.val < k <;> simp [hlt]
    rw [hfilt]
    refine Finset.sum_bij (fun ℓ' hℓ' => (⟨ℓ'.val, (Finset.mem_filter.mp hℓ').2⟩ : Fin k))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ heq => Fin.ext (@congrArg (Fin k) ℕ _ _ Fin.val heq))
      (fun ℓ _ => ⟨⟨ℓ.val, lt_of_lt_of_le ℓ.isLt hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ℓ.isLt⟩, rfl⟩)
      (fun ℓ' hℓ' => by
        have hlt := (Finset.mem_filter.mp hℓ').2
        simp [hlt])
  intro hzero
  have hcomp :
      MvPolynomial.aeval restrictVar (MvPolynomial.aeval (svGenerator α k') p) =
        MvPolynomial.aeval (svGenerator α k) p := by
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun g => MvPolynomial.aeval g p) (funext hgen)
  rw [hzero, map_zero] at hcomp
  exact h hcomp.symm

private theorem coeff_bind₁_update_zero {F : Type*} [CommSemiring F] {n : ℕ}
    (j : Fin n) (p : MvPolynomial (Fin n) F) (m : Fin n →₀ ℕ) :
    (MvPolynomial.aeval (Function.update (X (R := F)) j 0) p).coeff m =
      if m j = 0 then p.coeff m else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp₁, hp₂,
      AddMonoidAlgebra.coeff_add, add_apply]
    split_ifs <;> simp
  | monomial d a =>
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    by_cases hdj : d j = 0
    · have hprod : d.prod (fun i e => Function.update (X (R := F)) j 0 i ^ e) =
          monomial d (1 : F) := by
        rw [Finsupp.prod]
        have heq : (∏ i ∈ d.support, Function.update (X (R := F)) j 0 i ^ d i) =
            ∏ i ∈ d.support, (X (R := F) i) ^ d i := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hij : i ≠ j := fun h => by
            subst h; exact (Finsupp.mem_support_iff.mp hi) hdj
          rw [Function.update_of_ne hij]
        rw [heq, ← Finsupp.prod, MvPolynomial.monomial_eq, map_one, one_mul]
      simp only [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
      split_ifs with hdm hm0
      · rfl
      · subst hdm; exact absurd hdj hm0
      · rfl
      · rfl
    · have hjmem : j ∈ d.support := Finsupp.mem_support_iff.mpr hdj
      have hprod0 : d.prod (fun i e => Function.update (X (R := F)) j 0 i ^ e) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero hjmem ?_
        rw [Function.update_self, zero_pow hdj]
      rw [hprod0, mul_zero, AddMonoidAlgebra.coeff_zero, zero_apply,
        MvPolynomial.coeff_monomial]
      split_ifs with hm0 hdm
      · exfalso; subst hdm; exact hdj hm0
      · rfl
      · rfl

private theorem eq_bind₁_update_zero_add_X_mul_pderiv {F : Type*} [CommSemiring F] {n : ℕ}
    (j : Fin n) {p : MvPolynomial (Fin n) F} (hdeg : p.degreeOf j ≤ 1) :
    p = MvPolynomial.aeval (Function.update (X (R := F)) j 0) p + X j * pderiv j p ∧
      j ∉ (MvPolynomial.aeval (Function.update (X (R := F)) j 0) p).vars ∧
      j ∉ (pderiv j p).vars := by
  classical
  have hj1 : j ∉ (MvPolynomial.aeval (Function.update (X (R := F)) j 0) p).vars := by
    intro hm
    rcases (MvPolynomial.mem_vars_iff_mem_support j).mp hm with ⟨m, hms, hmj⟩
    have hc := MvPolynomial.mem_support_iff.mp hms
    rw [coeff_bind₁_update_zero, ite_eq_right (Finsupp.mem_support_iff.mp hmj)] at hc
    exact hc rfl
  have hpd_zero : ∀ m : Fin n →₀ ℕ, m j ≠ 0 → (pderiv j p).coeff m = 0 := by
    intro m hm0
    rw [MvPolynomial.coeff_pderiv]
    have hnot : m + Finsupp.single j 1 ∉ p.support := by
      apply MvPolynomial.notMem_support_of_degreeOf_lt j
      simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same]
      omega
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  have hj2 : j ∉ (pderiv j p).vars := by
    intro hm
    rcases (MvPolynomial.mem_vars_iff_mem_support j).mp hm with ⟨m, hms, hmj⟩
    exact MvPolynomial.mem_support_iff.mp hms (hpd_zero m (Finsupp.mem_support_iff.mp hmj))
  refine ⟨?_, hj1, hj2⟩
  ext m
  rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_bind₁_update_zero,
    mul_comm (X j), MvPolynomial.coeff_mul_X']
  by_cases hm0 : m j = 0
  · rw [ite_eq_left hm0, ite_eq_right (fun h => Finsupp.mem_support_iff.mp h hm0), add_zero]
  · rw [ite_eq_right hm0, zero_add]
    by_cases hm1 : m j = 1
    · have hjmem : j ∈ m.support := Finsupp.mem_support_iff.mpr hm0
      rw [ite_eq_left hjmem, MvPolynomial.coeff_pderiv]
      have hsub : m - Finsupp.single j 1 + Finsupp.single j 1 = m := by
        ext k
        simp only [FunLike.coe_add, Finsupp.tsub_apply, Pi.add_apply, Finsupp.single_apply]
        split_ifs with hk
        · subst hk; omega
        · omega
      have hmj0 : (m - Finsupp.single j 1 : Fin n →₀ ℕ) j = 0 := by
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
        omega
      rw [hsub, hmj0]
      simp
    · have hmgt : 1 < m j := by omega
      have hnot : m ∉ p.support :=
        MvPolynomial.notMem_support_of_degreeOf_lt j (lt_of_le_of_lt hdeg hmgt)
      rw [MvPolynomial.notMem_support_iff.mp hnot]
      split_ifs with hjmem
      · symm
        exact hpd_zero (m - Finsupp.single j 1) (by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega)
      · rfl

private theorem aeval_eq_of_eq_on_vars {σ F B : Type*} [CommSemiring F] [CommSemiring B]
    [Algebra F B] {f g : σ → B} {q : MvPolynomial σ F} (h : ∀ i ∈ q.vars, f i = g i) :
    MvPolynomial.aeval f q = MvPolynomial.aeval g q := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff q]
  conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff q]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, Finsupp.prod, Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [h i (MvPolynomial.support_subset_vars_of_mem_support hm hi)]

private theorem polynomial_aeval_C_right {F R : Type*} [CommRing F] [CommRing R]
    [Algebra F R] (v : R) (q : Polynomial F) :
    Polynomial.aeval (Polynomial.C v) q = Polynomial.C (Polynomial.aeval v q) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h1 h2 =>
    rw [map_add, h1, map_add, h2, Polynomial.C_add]
  | monomial d a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      IsScalarTower.algebraMap_apply F R (Polynomial R) a, ← Polynomial.C_eq_algebraMap,
      map_mul, map_pow]

private theorem aeval_C_lagrange_basis {F : Type*} [Field F] {n m : ℕ}
    (α : Fin n ↪ F) (i j : Fin n) :
    Polynomial.aeval
        (Polynomial.C (C (α j)) : Polynomial (MvPolynomial (Fin m ⊕ Fin m) F))
        (Lagrange.basis Finset.univ α i) =
      Polynomial.C (C (if i = j then (1 : F) else 0) : MvPolynomial (Fin m ⊕ Fin m) F) := by
  let R := MvPolynomial (Fin m ⊕ Fin m) F
  rw [polynomial_aeval_C_right]
  congr 1
  have hae : ∀ q : Polynomial F,
      Polynomial.aeval (C (α j) : R) q = C (q.eval (α j)) := fun q => by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h1 h2 => rw [map_add, h1, h2, Polynomial.eval_add, map_add]
    | monomial d a =>
      rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, MvPolynomial.algebraMap_eq,
        map_mul, map_pow]
  rw [hae]
  congr 1
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Lagrange.eval_basis_self α.injective.injOn (Finset.mem_univ _)]
  · rw [ite_eq_right hij, Lagrange.eval_basis_of_ne hij (Finset.mem_univ _)]

private theorem aeval_C_svGenerator_of_notMem_vars {F : Type*} [Field F] {n m : ℕ}
    (α : Fin n ↪ F) (j : Fin n) {q : MvPolynomial (Fin n) F} (hq : j ∉ q.vars) :
    MvPolynomial.aeval (fun i => Polynomial.C (svGenerator α m i) +
      if i = j then Polynomial.X else 0) q =
      Polynomial.C (MvPolynomial.aeval (svGenerator α m) q) := by
  let R := MvPolynomial (Fin m ⊕ Fin m) F
  have hvar :
      MvPolynomial.aeval (fun i => Polynomial.C (svGenerator α m i) +
        if i = j then Polynomial.X else 0) q =
      MvPolynomial.aeval (fun i => Polynomial.C (svGenerator α m i)) q :=
    aeval_eq_of_eq_on_vars fun i hi => by
      have hij : i ≠ j := fun h => hq (h ▸ hi)
      simp [hij]
  rw [hvar]
  clear hq hvar
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C,
      IsScalarTower.algebraMap_apply F R (Polynomial R) a, ← Polynomial.C_eq_algebraMap]
  | add r₁ r₂ h1 h2 =>
    rw [map_add, map_add, h1, h2, Polynomial.C_add]
  | mul_X r₁ i h1 =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, h1, Polynomial.C_mul]

private theorem bind₁_svGenerator_step_last {F : Type*} [Field F] {n k : ℕ}
    (α : Fin n ↪ F) (hk : 1 ≤ k) (j : Fin n) {p : MvPolynomial (Fin n) F}
    (hdeg : p.degreeOf j ≤ 1) (c : F)
    (hpd : MvPolynomial.aeval (svGenerator α (k - 1)) (pderiv j p) ≠ 0) :
    MvPolynomial.aeval (svGenerator α k) (p + C c) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one] at hpd ⊢
  rw [Nat.add_sub_cancel] at hpd
  let R := MvPolynomial (Fin m ⊕ Fin m) F
  let evalLast : Fin (m + 1) ⊕ Fin (m + 1) → Polynomial R
    | .inl ℓ => if hlt : ℓ.val < m then Polynomial.C (X (.inl ⟨ℓ.val, hlt⟩)) else Polynomial.X
    | .inr ℓ =>
      if hlt : ℓ.val < m then Polynomial.C (X (.inr ⟨ℓ.val, hlt⟩)) else Polynomial.C (C (α j))
  let ψ : MvPolynomial (Fin (m + 1) ⊕ Fin (m + 1)) F →ₐ[F] Polynomial R :=
    MvPolynomial.aeval evalLast
  have hgen (i : Fin n) :
      ψ (svGenerator α (m + 1) i) =
        Polynomial.C (svGenerator α m i) + if i = j then Polynomial.X else 0 := by
    nth_rw 1 [svGenerator]
    simp only [ψ, map_sum, map_mul, MvPolynomial.aeval_X]
    rw [Fin.sum_univ_castSucc]
    have hlast :
        evalLast (.inl (Fin.last m)) *
          ψ (Polynomial.aeval (X (R := F) (.inr (Fin.last m)))
            (Lagrange.basis Finset.univ α i)) =
        if i = j then Polynomial.X else 0 := by
      rw [← Polynomial.aeval_algHom_apply ψ, MvPolynomial.aeval_X]
      have hnl : ¬ ((Fin.last m).val < m) := by simp
      simp only [evalLast, hnl, ↓reduceDIte]
      rw [aeval_C_lagrange_basis (m := m) α i j]
      split_ifs <;> simp
    have hrest :
        (∑ ℓ : Fin m,
          evalLast (.inl ℓ.castSucc) *
            ψ (Polynomial.aeval (X (R := F) (.inr ℓ.castSucc))
              (Lagrange.basis Finset.univ α i))) =
        Polynomial.C (svGenerator α m i) := by
      rw [svGenerator, map_sum]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have hlt : (ℓ.castSucc).val < m := ℓ.isLt
      rw [← Polynomial.aeval_algHom_apply ψ, MvPolynomial.aeval_X]
      simp only [evalLast, hlt, ↓reduceDIte]
      change Polynomial.C (X (Sum.inl ℓ)) *
          Polynomial.aeval (Polynomial.C (X (R := F) (Sum.inr ℓ)))
            (Lagrange.basis Finset.univ α i) =
        Polynomial.C (X (Sum.inl ℓ) *
          Polynomial.aeval (X (R := F) (Sum.inr ℓ)) (Lagrange.basis Finset.univ α i))
      rw [polynomial_aeval_C_right, Polynomial.C_mul]
    rw [hlast, hrest]
  obtain ⟨hsplit, hj0, hjpd⟩ := eq_bind₁_update_zero_add_X_mul_pderiv j hdeg
  set p₀ := MvPolynomial.aeval (Function.update (X (R := F)) j 0) p
  have hcomp : ψ (MvPolynomial.aeval (svGenerator α (m + 1)) (p + C c)) =
      Polynomial.C (MvPolynomial.aeval (svGenerator α m) (p₀ + C c) +
          svGenerator α m j * MvPolynomial.aeval (svGenerator α m) (pderiv j p)) +
        Polynomial.X * Polynomial.C (MvPolynomial.aeval (svGenerator α m) (pderiv j p)) := by
    rw [MvPolynomial.comp_aeval_apply]
    simp_rw [hgen]
    have hp_eq : p + C c = (p₀ + C c) + X j * pderiv j p := by
      conv_lhs => rw [hsplit]
      ring
    have hc_val : MvPolynomial.aeval (fun i => Polynomial.C (svGenerator α m i) +
        if i = j then Polynomial.X else 0) (C c) = Polynomial.C (C c) := by
      rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply F R (Polynomial R) c,
        ← Polynomial.C_eq_algebraMap, MvPolynomial.algebraMap_eq]
    rw [hp_eq, map_add, map_add, map_mul, MvPolynomial.aeval_X, ite_eq_left rfl,
      aeval_C_svGenerator_of_notMem_vars α j hj0, aeval_C_svGenerator_of_notMem_vars α j hjpd,
      hc_val, map_add (MvPolynomial.aeval (svGenerator α m)), MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, Polynomial.C_add, Polynomial.C_add, Polynomial.C_mul]
    ring
  intro hzero
  have hcoeff := congrArg (fun q : Polynomial R => q.coeff 1) hcomp
  rw [hzero, map_zero, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C,
    ite_eq_right one_ne_zero, zero_add, mul_comm, Polynomial.coeff_mul_X,
    Polynomial.coeff_C, ite_eq_left rfl] at hcoeff
  exact hpd hcoeff.symm

private theorem svGenerator_add_nonconst_step {F : Type*} [Field F] {n : ℕ} (α : Fin n ↪ F)
    {Φ₀ Φ₁ : Formula (arithSignature F) n} (c : F) {k : ℕ}
    (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport)
    (hRO₀ : Φ₀.IsReadOnce) (hnc₀ : ∀ a : F, Φ₀.arithPoly ≠ C a)
    (hrk : Φ₀.svRank + 1 ≤ k)
    (hih : ∀ j : Fin n, (Φ₀.deriv j).arithPoly ≠ 0 →
      MvPolynomial.aeval (svGenerator α (Φ₀.deriv j).svRank) (Φ₀.deriv j).arithPoly ≠ 0) :
    MvPolynomial.aeval (svGenerator α k) (Φ₀.arithPoly + Φ₁.arithPoly + C c) ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_pderiv_ne_zero_of_not_const
    (hRO₀.isSyntacticallyMultilinear.degreeOf_arithPoly_le_one) hnc₀
  have hj0 : j ∈ Φ₀.varSupport := by
    by_contra hnot
    exact hj (MvPolynomial.pderiv_eq_zero_of_notMem_vars
      (fun hm => hnot (Formula.arithPoly_vars_subset_varSupport _ hm)))
  have hj1 : j ∉ Φ₁.arithPoly.vars :=
    fun hm => (Finset.disjoint_left.mp hdisj hj0)
      (Formula.arithPoly_vars_subset_varSupport _ hm)
  have hpd_eq : pderiv j (Φ₀.arithPoly + Φ₁.arithPoly) = (Φ₀.deriv j).arithPoly := by
    rw [map_add, MvPolynomial.pderiv_eq_zero_of_notMem_vars hj1, add_zero,
      Formula.arithPoly_deriv j hRO₀]
  have hr₀ : 1 ≤ Φ₀.svRank := Formula.one_le_svRank_of_nonempty ⟨j, hj0⟩
  have hle_k : (Φ₀.deriv j).svRank ≤ k - 1 :=
    (Formula.svRank_deriv_le j hRO₀).trans (by omega)
  have hpd_nz :
      MvPolynomial.aeval (svGenerator α (k - 1)) (pderiv j (Φ₀.arithPoly + Φ₁.arithPoly)) ≠ 0 := by
    rw [hpd_eq]
    exact bind₁_svGenerator_mono α hle_k (hih j (by rwa [Formula.arithPoly_deriv j hRO₀]))
  have hdeg : (Φ₀.arithPoly + Φ₁.arithPoly).degreeOf j ≤ 1 := by
    refine (MvPolynomial.degreeOf_add_le j _ _).trans (max_le ?_ ?_)
    · exact hRO₀.isSyntacticallyMultilinear.degreeOf_arithPoly_le_one j
    · by_contra hgt
      have hne0 : Φ₁.arithPoly.degreeOf j ≠ 0 := by omega
      exact hj1 (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne0)
  exact bind₁_svGenerator_step_last α (by omega) j hdeg c hpd_nz

private theorem svGenerator_mul_nonconst_step {F : Type*} [Field F] {n : ℕ} (α : Fin n ↪ F)
    {Φ₀ Φ₁ : Formula (arithSignature F) n} (c : F) {k : ℕ}
    (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport)
    (hRO₀ : Φ₀.IsReadOnce) (hnc₀ : ∀ a : F, Φ₀.arithPoly ≠ C a)
    (heval1 : Φ₁.arithPoly.eval 0 ≠ 0) (hrk : Φ₀.svRank + 1 ≤ k)
    (hih : ∀ j : Fin n, (Φ₀.deriv j).arithPoly ≠ 0 →
      MvPolynomial.aeval (svGenerator α (Φ₀.deriv j).svRank) (Φ₀.deriv j).arithPoly ≠ 0) :
    MvPolynomial.aeval (svGenerator α k) (Φ₀.arithPoly * Φ₁.arithPoly + C c) ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_pderiv_ne_zero_of_not_const
    (hRO₀.isSyntacticallyMultilinear.degreeOf_arithPoly_le_one) hnc₀
  have hj0 : j ∈ Φ₀.varSupport := by
    by_contra hnot
    exact hj (MvPolynomial.pderiv_eq_zero_of_notMem_vars
      (fun hm => hnot (Formula.arithPoly_vars_subset_varSupport _ hm)))
  have hj1 : j ∉ Φ₁.arithPoly.vars :=
    fun hm => (Finset.disjoint_left.mp hdisj hj0)
      (Formula.arithPoly_vars_subset_varSupport _ hm)
  have hpd_eq : pderiv j (Φ₀.arithPoly * Φ₁.arithPoly) =
      (Φ₀.deriv j).arithPoly * Φ₁.arithPoly := by
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_eq_zero_of_notMem_vars hj1, mul_zero,
      add_zero, Formula.arithPoly_deriv j hRO₀]
  have hr₀ : 1 ≤ Φ₀.svRank := Formula.one_le_svRank_of_nonempty ⟨j, hj0⟩
  have hle_k : (Φ₀.deriv j).svRank ≤ k - 1 :=
    (Formula.svRank_deriv_le j hRO₀).trans (by omega)
  have hd_nz : MvPolynomial.aeval (svGenerator α (k - 1)) (Φ₀.deriv j).arithPoly ≠ 0 :=
    bind₁_svGenerator_mono α hle_k (hih j (by rwa [Formula.arithPoly_deriv j hRO₀]))
  have h1_nz : MvPolynomial.aeval (svGenerator α (k - 1)) Φ₁.arithPoly ≠ 0 := by
    intro hz1
    have := congrArg (MvPolynomial.eval 0) hz1
    rw [map_zero, eval_zero_aeval_svGenerator] at this
    exact heval1 this
  have hpd_nz :
      MvPolynomial.aeval (svGenerator α (k - 1)) (pderiv j (Φ₀.arithPoly * Φ₁.arithPoly)) ≠ 0 := by
    rw [hpd_eq, map_mul]
    exact mul_ne_zero hd_nz h1_nz
  have hdeg : (Φ₀.arithPoly * Φ₁.arithPoly).degreeOf j ≤ 1 := by
    refine (MvPolynomial.degreeOf_mul_le j _ _).trans ?_
    have hdeg1 : Φ₁.arithPoly.degreeOf j = 0 := by
      by_contra hne0
      exact hj1 (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne0)
    have hdeg0 := hRO₀.isSyntacticallyMultilinear.degreeOf_arithPoly_le_one j
    omega
  exact bind₁_svGenerator_step_last α (by omega) j hdeg c hpd_nz

private theorem svRankBin_succ_le_of_le {r₀ r₁ : ℕ} (h : r₀ ≤ r₁) :
    r₀ + 1 ≤ if r₀ = r₁ then r₀ + 1 else max r₀ r₁ := by
  split_ifs <;> omega

private theorem bind₁_svGenerator_of_eval_zero_ne_zero {F : Type*} [Field F] {n k : ℕ}
    (α : Fin n ↪ F) {p : MvPolynomial (Fin n) F} {c : F} (hz : p.eval 0 + c ≠ 0) :
    MvPolynomial.aeval (svGenerator α k) (p + C c) ≠ 0 := fun hzero => by
  have hev := congrArg (MvPolynomial.eval 0) hzero
  rw [map_zero, eval_zero_aeval_svGenerator, map_add, eval_C] at hev
  exact hz hev

private theorem bind₁_svGenerator_deriv_ne_zero {F : Type*} [Field F] {n N : ℕ} (α : Fin n ↪ F)
    {Ψ : Formula (arithSignature F) n}
    (hih : ∀ (Φ : Formula (arithSignature F) n) (d : F),
      Φ.nodeCount ≤ N → Φ.IsReadOnce → Φ.arithPoly + C d ≠ 0 →
      MvPolynomial.aeval (svGenerator α Φ.svRank) (Φ.arithPoly + C d) ≠ 0)
    (hcnt : Ψ.nodeCount ≤ N) (hRO : Ψ.IsReadOnce) (j : Fin n) (hj : (Ψ.deriv j).arithPoly ≠ 0) :
    MvPolynomial.aeval (svGenerator α (Ψ.deriv j).svRank) (Ψ.deriv j).arithPoly ≠ 0 := by
  have hres := hih (Ψ.deriv j) 0 ((Ψ.nodeCount_deriv_le j).trans hcnt) (hRO.deriv j)
    (by simpa [map_zero] using hj)
  simpa [map_zero] using hres

private theorem bind₁_svGenerator_add_step {F : Type*} [Field F] {n N : ℕ} (α : Fin n ↪ F)
    {Φ₀ Φ₁ : Formula (arithSignature F) n} (c : F)
    (hcnt0 : Φ₀.nodeCount ≤ N) (hcnt1 : Φ₁.nodeCount ≤ N)
    (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport) (hRO0 : Φ₀.IsReadOnce) (hRO1 : Φ₁.IsReadOnce)
    (hne : Φ₀.arithPoly + Φ₁.arithPoly + C c ≠ 0)
    (hih : ∀ (Ψ : Formula (arithSignature F) n) (d : F),
      Ψ.nodeCount ≤ N → Ψ.IsReadOnce → Ψ.arithPoly + C d ≠ 0 →
      MvPolynomial.aeval (svGenerator α Ψ.svRank) (Ψ.arithPoly + C d) ≠ 0) :
    MvPolynomial.aeval (svGenerator α (Formula.gate₂ (σ := arithSignature F) .add rfl Φ₀ Φ₁).svRank)
      (Φ₀.arithPoly + Φ₁.arithPoly + C c) ≠ 0 := by
  have hconst_step (Ψ₀ Ψ₁ : Formula (arithSignature F) n) (a : F) (k : ℕ)
      (hcnt : Ψ₁.nodeCount ≤ N) (hRO : Ψ₁.IsReadOnce) (ha : Ψ₀.arithPoly = C a)
      (hk : Ψ₁.svRank ≤ k) (hsum : Ψ₀.arithPoly + Ψ₁.arithPoly + C c ≠ 0) :
      MvPolynomial.aeval (svGenerator α k) (Ψ₀.arithPoly + Ψ₁.arithPoly + C c) ≠ 0 := by
    have heq : Ψ₀.arithPoly + Ψ₁.arithPoly + C c = Ψ₁.arithPoly + C (a + c) := by
      rw [ha, map_add]
      ring
    rw [heq] at hsum ⊢
    exact bind₁_svGenerator_mono α hk (hih Ψ₁ (a + c) hcnt hRO hsum)
  rw [Formula.svRank_add]
  by_cases h0 : Φ₀.varSupport = ∅
  · rw [ite_eq_left h0]
    exact hconst_step Φ₀ Φ₁ _ _ hcnt1 hRO1
      (Formula.arithPoly_eq_C_of_varSupport_eq_empty h0) le_rfl hne
  · rw [ite_eq_right h0]
    by_cases h1 : Φ₁.varSupport = ∅
    · rw [ite_eq_left h1, add_comm Φ₀.arithPoly Φ₁.arithPoly]
      exact hconst_step Φ₁ Φ₀ _ _ hcnt0 hRO0
        (Formula.arithPoly_eq_C_of_varSupport_eq_empty h1) le_rfl
        (by rwa [add_comm Φ₀.arithPoly Φ₁.arithPoly] at hne)
    · rw [ite_eq_right h1]
      set k := if Φ₀.svRank = Φ₁.svRank then Φ₀.svRank + 1 else max Φ₀.svRank Φ₁.svRank
      by_cases hc0 : ∃ a : F, Φ₀.arithPoly = C a
      · rcases hc0 with ⟨a, ha⟩
        exact hconst_step Φ₀ Φ₁ a k hcnt1 hRO1 ha (by dsimp only [k]; split_ifs <;> omega) hne
      · by_cases hc1 : ∃ b : F, Φ₁.arithPoly = C b
        · rcases hc1 with ⟨b, hb⟩
          rw [add_comm Φ₀.arithPoly Φ₁.arithPoly]
          exact hconst_step Φ₁ Φ₀ b k hcnt0 hRO0 hb (by dsimp only [k]; split_ifs <;> omega)
            (by rwa [add_comm Φ₀.arithPoly Φ₁.arithPoly] at hne)
        · push Not at hc0 hc1
          rcases le_total Φ₀.svRank Φ₁.svRank with hcmp | hcmp
          · exact svGenerator_add_nonconst_step α c hdisj hRO0 hc0
              (svRankBin_succ_le_of_le hcmp) (bind₁_svGenerator_deriv_ne_zero α hih hcnt0 hRO0)
          · rw [add_comm Φ₀.arithPoly Φ₁.arithPoly]
            have hk : Φ₁.svRank + 1 ≤ k := by dsimp only [k]; split_ifs <;> omega
            exact svGenerator_add_nonconst_step α c hdisj.symm hRO1 hc1 hk
              (bind₁_svGenerator_deriv_ne_zero α hih hcnt1 hRO1)

private theorem bind₁_svGenerator_mul_step {F : Type*} [Field F] {n N : ℕ} (α : Fin n ↪ F)
    {Φ₀ Φ₁ : Formula (arithSignature F) n} (c : F)
    (hcnt0 : Φ₀.nodeCount ≤ N) (hcnt1 : Φ₁.nodeCount ≤ N)
    (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport) (hRO0 : Φ₀.IsReadOnce) (hRO1 : Φ₁.IsReadOnce)
    (hne : Φ₀.arithPoly * Φ₁.arithPoly + C c ≠ 0)
    (hih : ∀ (Ψ : Formula (arithSignature F) n) (d : F),
      Ψ.nodeCount ≤ N → Ψ.IsReadOnce → Ψ.arithPoly + C d ≠ 0 →
      MvPolynomial.aeval (svGenerator α Ψ.svRank) (Ψ.arithPoly + C d) ≠ 0) :
    MvPolynomial.aeval (svGenerator α (Formula.gate₂ (σ := arithSignature F) .mul rfl Φ₀ Φ₁).svRank)
      (Φ₀.arithPoly * Φ₁.arithPoly + C c) ≠ 0 := by
  by_cases hc_zero : c = 0
  · subst hc_zero
    rw [map_zero, add_zero] at hne ⊢
    have h0_res := hih Φ₀ 0 hcnt0 hRO0
      (by simpa [map_zero] using fun h => hne (by rw [h, zero_mul]))
    have h1_res := hih Φ₁ 0 hcnt1 hRO1
      (by simpa [map_zero] using fun h => hne (by rw [h, mul_zero]))
    simp only [map_zero, add_zero] at h0_res h1_res
    rw [map_mul]
    exact mul_ne_zero
      (bind₁_svGenerator_mono α (Formula.svRank_le_mul_left Φ₀ Φ₁) h0_res)
      (bind₁_svGenerator_mono α (Formula.svRank_le_mul_right Φ₀ Φ₁) h1_res)
  · by_cases hz : (Φ₀.arithPoly * Φ₁.arithPoly).eval 0 + c ≠ 0
    · exact bind₁_svGenerator_of_eval_zero_ne_zero α hz
    push Not at hz
    rw [map_mul] at hz
    have heval0 : Φ₀.arithPoly.eval 0 ≠ 0 := fun h =>
      hc_zero (by rw [h, zero_mul, zero_add] at hz; exact hz)
    have heval1 : Φ₁.arithPoly.eval 0 ≠ 0 := fun h =>
      hc_zero (by rw [h, mul_zero, zero_add] at hz; exact hz)
    have hconst_step (Ψ₀ Ψ₁ : Formula (arithSignature F) n) (a : F) (k : ℕ)
        (hcnt : Ψ₁.nodeCount ≤ N) (hRO : Ψ₁.IsReadOnce) (ha : Ψ₀.arithPoly = C a)
        (hev : Ψ₀.arithPoly.eval 0 ≠ 0) (hk : Ψ₁.svRank ≤ k)
        (hprod : Ψ₀.arithPoly * Ψ₁.arithPoly + C c ≠ 0) :
        MvPolynomial.aeval (svGenerator α k) (Ψ₀.arithPoly * Ψ₁.arithPoly + C c) ≠ 0 := by
      have ha0 : a ≠ 0 := fun h => hev (by simp [ha, h])
      have hfac : Ψ₀.arithPoly * Ψ₁.arithPoly + C c = C a * (Ψ₁.arithPoly + C (c / a)) := by
        rw [ha, mul_add, ← map_mul, mul_div_cancel₀ _ ha0]
      rw [hfac, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      have hne1 : Ψ₁.arithPoly + C (c / a) ≠ 0 := fun h => hprod (by rw [hfac, h, mul_zero])
      exact mul_ne_zero (by simpa [C_eq_zero] using ha0)
        (bind₁_svGenerator_mono α hk (hih Ψ₁ (c / a) hcnt hRO hne1))
    by_cases hc0 : ∃ a : F, Φ₀.arithPoly = C a
    · rcases hc0 with ⟨a, ha⟩
      exact hconst_step Φ₀ Φ₁ a _ hcnt1 hRO1 ha heval0 (Formula.svRank_le_mul_right Φ₀ Φ₁) hne
    · by_cases hc1 : ∃ b : F, Φ₁.arithPoly = C b
      · rcases hc1 with ⟨b, hb⟩
        rw [mul_comm Φ₀.arithPoly Φ₁.arithPoly]
        exact hconst_step Φ₁ Φ₀ b _ hcnt0 hRO0 hb heval1 (Formula.svRank_le_mul_left Φ₀ Φ₁)
          (by rwa [mul_comm] at hne)
      · push Not at hc0 hc1
        have h0ne : Φ₀.varSupport ≠ ∅ := fun hem =>
          hc0 _ (Formula.arithPoly_eq_C_of_varSupport_eq_empty hem)
        have h1ne : Φ₁.varSupport ≠ ∅ := fun hem =>
          hc1 _ (Formula.arithPoly_eq_C_of_varSupport_eq_empty hem)
        rw [Formula.svRank_mul, ite_eq_right h0ne, ite_eq_right h1ne]
        rcases le_total Φ₀.svRank Φ₁.svRank with hcmp | hcmp
        · exact svGenerator_mul_nonconst_step α c hdisj hRO0 hc0 heval1
            (svRankBin_succ_le_of_le hcmp) (bind₁_svGenerator_deriv_ne_zero α hih hcnt0 hRO0)
        · rw [mul_comm Φ₀.arithPoly Φ₁.arithPoly]
          have hk : Φ₁.svRank + 1 ≤
              if Φ₀.svRank = Φ₁.svRank then Φ₀.svRank + 1 else max Φ₀.svRank Φ₁.svRank := by
            split_ifs <;> omega
          exact svGenerator_mul_nonconst_step α c hdisj.symm hRO1 hc1 heval0 hk
            (bind₁_svGenerator_deriv_ne_zero α hih hcnt1 hRO1)

private theorem gate₂_unpack_add_mul {F : Type*} {n N : ℕ} {op : (arithSignature F).Op}
    (hop : (arithSignature F).Arity op = 2)
    (args : Fin ((arithSignature F).Arity op) → Formula (arithSignature F) n)
    (hnc : (Formula.gate op args).nodeCount ≤ N + 1)
    (hRO : (Formula.gate op args).IsReadOnce) :
    (args (hop ▸ (0 : Fin 2))).nodeCount ≤ N ∧ (args (hop ▸ (1 : Fin 2))).nodeCount ≤ N ∧
    Disjoint (args (hop ▸ (0 : Fin 2))).varSupport (args (hop ▸ (1 : Fin 2))).varSupport ∧
    (args (hop ▸ (0 : Fin 2))).IsReadOnce ∧ (args (hop ▸ (1 : Fin 2))).IsReadOnce := by
  cases op with
  | const a => cases hop
  | add | mul =>
    rw [Formula.nodeCount_gate, Fin.sum_univ_two] at hnc
    have hRO' : Disjoint (args 0).varSupport (args 1).varSupport ∧
        (args 0).IsReadOnce ∧ (args 1).IsReadOnce := by
      simpa [Formula.gate_add_eq_gate₂, Formula.gate_mul_eq_gate₂,
        Formula.isReadOnce_add_iff, Formula.isReadOnce_mul_iff] using hRO
    exact ⟨by change (args 0).nodeCount ≤ N; omega,
      by change (args 1).nodeCount ≤ N; omega, hRO'⟩

private theorem bind₁_svGenerator_ne_zero_aux {F : Type*} [Field F] {n : ℕ} (α : Fin n ↪ F) :
    ∀ (N : ℕ) (Φ : Formula (arithSignature F) n) (c : F),
      Φ.nodeCount ≤ N → Φ.IsReadOnce → Φ.arithPoly + C c ≠ 0 →
      MvPolynomial.aeval (svGenerator α Φ.svRank) (Φ.arithPoly + C c) ≠ 0
  | 0, Φ, _, hnc, _, _ => absurd hnc (by have := Φ.nodeCount_pos; omega)
  | N + 1, .input i, c, _, _, _ => by
    rw [Formula.arithPoly_input, Formula.svRank_input]
    intro hzero
    have hev := congrArg (MvPolynomial.eval (Sum.elim (fun _ : Fin 1 => (1 : F))
      (fun _ : Fin 1 => α i))) hzero
    rw [map_zero, eval_aeval_svGenerator] at hev
    simp only [map_add, eval_X, eval_C, Fin.sum_univ_one, one_mul,
      Lagrange.eval_basis_self α.injective.injOn (Finset.mem_univ _)] at hev
    have hev0 := congrArg (MvPolynomial.eval (Sum.elim (fun _ : Fin 1 => (0 : F))
      (fun _ : Fin 1 => α i))) hzero
    rw [map_zero, eval_aeval_svGenerator] at hev0
    simp only [map_add, eval_X, eval_C, Fin.sum_univ_one, zero_mul, zero_add] at hev0
    rw [hev0, add_zero] at hev
    exact one_ne_zero hev
  | N + 1, .gate (.const a) args, c, _, _, hne => by
    intro hzero
    have hev := congrArg (MvPolynomial.eval 0) hzero
    rw [map_zero, eval_zero_aeval_svGenerator, Formula.arithPoly_const, map_add,
      eval_C, eval_C] at hev
    exact hne (by rw [Formula.arithPoly_const, ← map_add, hev, map_zero])
  | N + 1, .gate .add args, c, hnc, hRO, hne => by
    obtain ⟨h0, h1, hdisj, hRO0, hRO1⟩ := gate₂_unpack_add_mul rfl args hnc hRO
    rw [Formula.gate_add_eq_gate₂, Formula.arithPoly_gate₂_add] at hne ⊢
    exact bind₁_svGenerator_add_step α c h0 h1 hdisj hRO0 hRO1 hne
      (bind₁_svGenerator_ne_zero_aux α N)
  | N + 1, .gate .mul args, c, hnc, hRO, hne => by
    obtain ⟨h0, h1, hdisj, hRO0, hRO1⟩ := gate₂_unpack_add_mul rfl args hnc hRO
    rw [Formula.gate_mul_eq_gate₂, Formula.arithPoly_gate₂_mul] at hne ⊢
    exact bind₁_svGenerator_mul_step α c h0 h1 hdisj hRO0 hRO1 hne
      (bind₁_svGenerator_ne_zero_aux α N)

/-- **Shpilka–Volkovich non-vanishing theorem**: over any field `F` of arbitrary characteristic
admitting distinct interpolation nodes `α : Fin n ↪ F` (`|F| ≥ n`; so `ZMod 2` only for `n ≤ 2`,
and `GF(2 ^ m)` with `2 ^ m ≥ n` in general), for every `n`-variable read-once arithmetic formula
`Φ` and scalar `c : F` with `Φ.arithPoly + C c ≠ 0`, substituting the `2 * Φ.svRank`-variable
Shpilka–Volkovich generator yields a nonzero polynomial ([ShpilkaVolkovich2015]). -/
theorem aeval_svGenerator_ne_zero {F : Type*} [Field F] {n : ℕ} (α : Fin n ↪ F)
    (Φ : Formula (arithSignature F) n) (c : F)
    (hRO : Φ.IsReadOnce) (hne : Φ.arithPoly + C c ≠ 0) :
    MvPolynomial.aeval (svGenerator α Φ.svRank) (Φ.arithPoly + C c) ≠ 0 :=
  bind₁_svGenerator_ne_zero_aux α Φ.nodeCount Φ c le_rfl hRO hne

/-! ### 3. Explicit black-box Shpilka–Volkovich hitting sets -/

open scoped Classical in
/-- Explicit Shpilka–Volkovich product evaluation grid obtained by substituting all pairs `(y, z)`
in `S_y ^ k × S_z ^ k` into `svGenerator α k` ([ShpilkaVolkovich2015]). Unlike the total-degree
simplex grid `SumROABPPit.svHittingSet` in
`CslibFrontier/Computability/Circuit/Arithmetic/SumROABPPit/Generator.lean`, this Cartesian product
grid matches the individual-degree Combinatorial Nullstellensatz on multilinear formulas
(`degreeOf (.inl ℓ) ≤ n` and `degreeOf (.inr ℓ) ≤ n * (n - 1)`). -/
noncomputable def svGrid {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) (k : ℕ) (S_y S_z : Finset F) : Finset (Fin n → F) :=
  ((Fintype.piFinset fun _ : Fin k => S_y) ×ˢ (Fintype.piFinset fun _ : Fin k => S_z)).image
    fun p i => ∑ ℓ : Fin k, p.1 ℓ * (Lagrange.basis Finset.univ α i).eval (p.2 ℓ)

/-- Membership characterization for `svGrid`. -/
theorem mem_svGrid_iff {F : Type*} [Field F] {n : ℕ} (α : Fin n ↪ F) (k : ℕ)
    (S_y S_z : Finset F) (x : Fin n → F) :
    x ∈ svGrid α k S_y S_z ↔
      ∃ (y z : Fin k → F), (∀ ℓ, y ℓ ∈ S_y) ∧ (∀ ℓ, z ℓ ∈ S_z) ∧
        x = fun i => ∑ ℓ : Fin k, y ℓ * (Lagrange.basis Finset.univ α i).eval (z ℓ) := by
  classical
  simp only [svGrid, Finset.mem_image, Finset.mem_product, Fintype.mem_piFinset, Prod.exists]
  constructor
  · rintro ⟨y, z, ⟨hy, hz⟩, rfl⟩
    exact ⟨y, z, hy, hz, rfl⟩
  · rintro ⟨y, z, hy, hz, rfl⟩
    exact ⟨y, z, ⟨hy, hz⟩, rfl⟩

/-- Cardinality upper bound on `svGrid`: at most `(#S_y * #S_z) ^ k` points. -/
theorem card_svGrid_le {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) (k : ℕ) (S_y S_z : Finset F) :
    (svGrid α k S_y S_z).card ≤ (S_y.card * S_z.card) ^ k := by
  classical
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset,
    Finset.prod_const, Finset.prod_const, Finset.card_fin, ← mul_pow]

private theorem degreeOf_aeval_X_of_ne {F τ : Type*} [CommSemiring F]
    {v w : τ} (hvw : v ≠ w) (q : Polynomial F) :
    (Polynomial.aeval (X (R := F) v : MvPolynomial τ F) q).degreeOf w = 0 := by
  classical
  have hnot : w ∉ (Polynomial.aeval (X (R := F) v : MvPolynomial τ F) q).vars := by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h1 h2 =>
      rw [map_add]
      intro hm
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with ha | hb
      · exact h1 ha
      · exact h2 hb
    | monomial d a =>
      rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      intro hm
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with ha | hb
      · rw [MvPolynomial.vars_C] at ha; simp at ha
      · have hsub := MvPolynomial.vars_pow _ _ hb
        exact hvw (Finset.mem_singleton.mp (MvPolynomial.vars_X_subset hsub)).symm
  by_contra hne0
  exact hnot (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne0)

private theorem degreeOf_aeval_X_inr_le_natDegree {F : Type*} [Field F] {k : ℕ}
    (ℓ : Fin k) (q : Polynomial F) :
    (Polynomial.aeval (X (R := F) (.inr ℓ) : MvPolynomial (Fin k ⊕ Fin k) F) q).degreeOf
      (.inr ℓ) ≤ q.natDegree := by
  conv_lhs => arg 2; rw [q.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.degreeOf_C_mul_le _ _ _).trans ?_
  rw [MvPolynomial.degreeOf_X_self_pow]
  exact Polynomial.le_natDegree_of_mem_supp d hd

private theorem degreeOf_bind₁_le_of_multilinear {F : Type*} [Field F] {n : ℕ} {τ : Type*}
    {p : MvPolynomial (Fin n) F} (hml : ∀ i, p.degreeOf i ≤ 1)
    (g : Fin n → MvPolynomial τ F) (v : τ) {d : ℕ} (hg : ∀ i, (g i).degreeOf v ≤ d) :
    (MvPolynomial.aeval g p).degreeOf v ≤ n * d := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
  rw [map_sum]
  refine (MvPolynomial.degreeOf_sum_le v _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.degreeOf_C_mul_le _ v _).trans ?_
  rw [Finsupp.prod]
  refine (MvPolynomial.degreeOf_prod_le v _ _).trans ?_
  calc
    ∑ i ∈ m.support, (g i ^ m i).degreeOf v
      ≤ ∑ i ∈ m.support, m i * (g i).degreeOf v :=
        Finset.sum_le_sum fun i _ => MvPolynomial.degreeOf_pow_le v (g i) (m i)
    _ ≤ ∑ _i ∈ m.support, d := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hmi : m i ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support i hm).trans (hml i)
        calc
          m i * (g i).degreeOf v ≤ 1 * (g i).degreeOf v := Nat.mul_le_mul_right _ hmi
          _ = (g i).degreeOf v := one_mul _
          _ ≤ d := hg i
    _ = m.support.card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * d := by
        refine Nat.mul_le_mul_right d ?_
        simpa [Fintype.card_fin] using Finset.card_le_univ m.support

private theorem degreeOf_svGenerator_inl_le {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) (k : ℕ) (i : Fin n) (ℓ : Fin k) :
    (svGenerator α k i).degreeOf (.inl ℓ) ≤ 1 := by
  rw [svGenerator]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_aeval_X_of_ne (by rintro ⟨⟩), add_zero]
  classical
  rw [MvPolynomial.degreeOf_X]
  split_ifs <;> omega

private theorem degreeOf_svGenerator_inr_le {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) (k : ℕ) (i : Fin n) (ℓ : Fin k) :
    (svGenerator α k i).degreeOf (.inr ℓ) ≤ n - 1 := by
  rw [svGenerator]
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m _ => ?_)
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  have hxinl : (X (R := F) (.inl m) : MvPolynomial (Fin k ⊕ Fin k) F).degreeOf (.inr ℓ) = 0 :=
    MvPolynomial.degreeOf_X_of_ne (by rintro ⟨⟩)
  rw [hxinl, zero_add]
  by_cases hml : m = ℓ
  · subst hml
    refine (degreeOf_aeval_X_inr_le_natDegree m _).trans ?_
    rw [Lagrange.natDegree_basis α.injective.injOn (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  · rw [degreeOf_aeval_X_of_ne fun h => hml (Sum.inr.inj h)]
    exact Nat.zero_le _

/-- Explicit Shpilka–Volkovich black-box hitting set (polynomial-size for fixed `r`, via
`card_svGrid_le`) for read-once formulas of bounded Horton–Strahler rank `svRank ≤ r`, over any
field `F` with `α : Fin n ↪ F`, `#S_y ≥ n + 1`, and `#S_z ≥ n * (n - 1) + 1`
([ShpilkaVolkovich2015]). -/
theorem isHittingSet_svGrid_boundedRank {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) (r : ℕ) {S_y S_z : Finset F}
    (hSy : n + 1 ≤ S_y.card) (hSz : n * (n - 1) + 1 ≤ S_z.card) :
    IsHittingSet (svGrid α r S_y S_z)
      {p | ∃ (Φ : Formula (arithSignature F) n) (c : F),
        Φ.IsReadOnce ∧ Φ.svRank ≤ r ∧ p = Φ.arithPoly + C c} := by
  rintro p ⟨Φ, c, hRO, hrk, rfl⟩ hne
  have hp_bind : MvPolynomial.aeval (svGenerator α r) (Φ.arithPoly + C c) ≠ 0 :=
    bind₁_svGenerator_mono α hrk (aeval_svGenerator_ne_zero α Φ c hRO hne)
  have hml : ∀ i : Fin n, (Φ.arithPoly + C c).degreeOf i ≤ 1 := fun i => by
    refine (MvPolynomial.degreeOf_add_le i _ _).trans ?_
    rw [MvPolynomial.degreeOf_C, max_eq_left (Nat.zero_le _)]
    exact hRO.isSyntacticallyMultilinear.degreeOf_arithPoly_le_one i
  let S : Fin r ⊕ Fin r → Finset F := Sum.elim (fun _ => S_y) (fun _ => S_z)
  have hdeg : ∀ v : Fin r ⊕ Fin r,
      (MvPolynomial.aeval (svGenerator α r) (Φ.arithPoly + C c)).degreeOf v < (S v).card := by
    rintro (ℓ | ℓ)
    · have hle := degreeOf_bind₁_le_of_multilinear hml (svGenerator α r) (.inl ℓ) (d := 1)
        fun i => degreeOf_svGenerator_inl_le α r i ℓ
      rw [mul_one] at hle
      exact hle.trans_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hSy)
    · have hle := degreeOf_bind₁_le_of_multilinear hml (svGenerator α r) (.inr ℓ) (d := n - 1)
        fun i => degreeOf_svGenerator_inr_le α r i ℓ
      exact hle.trans_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (n * (n - 1))) hSz)
  have hex : ∃ x : Fin r ⊕ Fin r → F, (∀ v, x v ∈ S v) ∧
      MvPolynomial.eval x (MvPolynomial.aeval (svGenerator α r) (Φ.arithPoly + C c)) ≠ 0 := by
    by_contra! hzero
    exact hp_bind (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ S hdeg hzero)
  rcases hex with ⟨x, hxS, hxne⟩
  have hx_eq : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by
    ext (ℓ | ℓ) <;> rfl
  rw [hx_eq, eval_aeval_svGenerator] at hxne
  refine ⟨_, (mem_svGrid_iff α r S_y S_z _).mpr
    ⟨x ∘ Sum.inl, x ∘ Sum.inr, fun ℓ => hxS (.inl ℓ), fun ℓ => hxS (.inr ℓ), rfl⟩, hxne⟩

/-- Explicit quasipolynomial black-box hitting set for all `n`-variable read-once arithmetic
formulas over any field `F` with `#S_y ≥ n + 1` and `#S_z ≥ n * (n - 1) + 1`
([ShpilkaVolkovich2015]). -/
theorem isHittingSet_svGrid {F : Type*} [Field F] {n : ℕ}
    (α : Fin n ↪ F) {S_y S_z : Finset F}
    (hSy : n + 1 ≤ S_y.card) (hSz : n * (n - 1) + 1 ≤ S_z.card) :
    IsHittingSet (svGrid α (Nat.log 2 n + 1) S_y S_z)
      {p | ∃ (Φ : Formula (arithSignature F) n) (c : F),
        Φ.IsReadOnce ∧ p = Φ.arithPoly + C c} := by
  refine (isHittingSet_svGrid_boundedRank α (Nat.log 2 n + 1) hSy hSz).mono
    (Finset.Subset.refl _) ?_
  rintro p ⟨Φ, c, hRO, rfl⟩
  exact ⟨Φ, c, hRO, Φ.svRank_le_log_add_one hRO, rfl⟩

/-! ### 4. All-field `(n + 1)`-point hitting set for `0`-justified ROFs -/

open scoped Classical in
/-- The `(n + 1)`-element set consisting of `0` and all standard basis vectors `Pi.single i 1`. -/
noncomputable def oneSparseSet (F : Type*) [Zero F] [One F] (n : ℕ) : Finset (Fin n → F) :=
  insert 0 (Finset.univ.image fun i : Fin n => Pi.single i (1 : F))

/-- Membership characterization for `oneSparseSet`. -/
theorem mem_oneSparseSet_iff {F : Type*} [Zero F] [One F] {n : ℕ} (x : Fin n → F) :
    x ∈ oneSparseSet F n ↔ x = 0 ∨ ∃ i : Fin n, x = Pi.single i (1 : F) := by
  classical
  simp only [oneSparseSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    eq_comm]

/-- Over any nontrivial ring, `oneSparseSet F n` has cardinality `n + 1`. -/
theorem card_oneSparseSet_eq (F : Type*) [Zero F] [One F] [NeZero (1 : F)] (n : ℕ) :
    (oneSparseSet F n).card = n + 1 := by
  classical
  have hnot : (0 : Fin n → F) ∉ Finset.univ.image fun i : Fin n => Pi.single i (1 : F) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro ⟨i, hi⟩
    have h0 := congrFun hi i
    simp only [Pi.single_eq_same, Pi.zero_apply] at h0
    exact one_ne_zero h0
  rw [oneSparseSet, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have hi := congrFun hij i
    by_contra hne
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hi
    exact one_ne_zero hi

private theorem eval_zero_pderiv_ne_zero_of_isZeroJustified {F : Type*} [CommRing F] [IsDomain F]
    {n : ℕ} {Φ : Formula (arithSignature F) n} (hRO : Φ.IsReadOnce) (hzj : Φ.IsZeroJustified)
    {i : Fin n} (hpd : pderiv i Φ.arithPoly ≠ 0) :
    (pderiv i Φ.arithPoly).eval 0 ≠ 0 := by
  induction Φ with
  | input k =>
    rw [Formula.arithPoly_input] at hpd ⊢
    by_cases hik : i = k
    · subst hik; simp
    · exfalso; apply hpd; simp [hik]
  | gate op args ih =>
    cases op with
    | const a =>
      rw [Formula.arithPoly_const, MvPolynomial.pderiv_C] at hpd
      exact absurd rfl hpd
    | add =>
      rw [Formula.gate_add_eq_gate₂, Formula.isReadOnce_add_iff] at hRO
      rw [Formula.gate_add_eq_gate₂, Formula.isZeroJustified_add_iff] at hzj
      rw [Formula.arithPoly_add, map_add] at hpd ⊢
      by_cases hi0 : i ∈ (args 0).varSupport
      · rw [pderiv_eq_zero_of_disjoint hRO.1 hi0, add_zero] at hpd ⊢
        exact ih 0 hRO.2.1 hzj.1 hpd
      · rw [pderiv_eq_zero_of_notMem_varSupport hi0, zero_add] at hpd ⊢
        exact ih 1 hRO.2.2 hzj.2 hpd
    | mul =>
      rw [Formula.gate_mul_eq_gate₂, Formula.isReadOnce_mul_iff] at hRO
      rw [Formula.gate_mul_eq_gate₂, Formula.isZeroJustified_mul_iff] at hzj
      rcases hzj with ⟨he0, he1, hzj0, hzj1⟩
      rw [Formula.arithPoly_mul, MvPolynomial.pderiv_mul] at hpd ⊢
      by_cases hi0 : i ∈ (args 0).varSupport
      · rw [pderiv_eq_zero_of_disjoint hRO.1 hi0, mul_zero, add_zero] at hpd ⊢
        rw [map_mul]
        exact mul_ne_zero (ih 0 hRO.2.1 hzj0 fun h => hpd (by rw [h, zero_mul])) he1
      · rw [pderiv_eq_zero_of_notMem_varSupport hi0, zero_mul, zero_add] at hpd ⊢
        rw [map_mul]
        exact mul_ne_zero he0 (ih 1 hRO.2.2 hzj1 fun h => hpd (by rw [h, mul_zero]))

/-- Over **every** integral domain `F` (including `ZMod 2`, with no field-size hypothesis), the
`(n + 1)`-element set `oneSparseSet F n` is a hitting set for all `0`-justified read-once
formulas and their constant shifts ([ShpilkaVolkovich2015]). -/
theorem isHittingSet_oneSparseSet_zeroJustified {F : Type*} [CommRing F] [IsDomain F] {n : ℕ} :
    IsHittingSet (oneSparseSet F n)
      {p | ∃ (Φ : Formula (arithSignature F) n) (c : F),
        Φ.IsReadOnce ∧ Φ.IsZeroJustified ∧ p = Φ.arithPoly + C c} := by
  rintro p ⟨Φ, c, hRO, hzj, rfl⟩ hne
  by_cases hz : (Φ.arithPoly + C c).eval 0 ≠ 0
  · exact ⟨0, (mem_oneSparseSet_iff 0).mpr (Or.inl rfl), hz⟩
  push Not at hz
  have hnc : ∀ a : F, Φ.arithPoly ≠ C a := by
    rintro a ha
    rw [ha, map_add, eval_C, eval_C] at hz
    exact hne (by rw [ha, ← map_add, hz, map_zero])
  obtain ⟨i, hi⟩ := exists_pderiv_ne_zero_of_not_const
    (hRO.isSyntacticallyMultilinear.degreeOf_arithPoly_le_one) hnc
  have hpd0 : (pderiv i Φ.arithPoly).eval 0 ≠ 0 :=
    eval_zero_pderiv_ne_zero_of_isZeroJustified hRO hzj hi
  obtain ⟨hsplit, _, hjpd⟩ := eq_bind₁_update_zero_add_X_mul_pderiv i
    (hRO.isSyntacticallyMultilinear.degreeOf_arithPoly_le_one i)
  let e_i : Fin n → F := Pi.single i (1 : F)
  have heval_p0 :
      MvPolynomial.eval e_i
          (MvPolynomial.aeval (Function.update (X (R := F)) i 0) Φ.arithPoly) =
        MvPolynomial.eval 0
          (MvPolynomial.aeval (Function.update (X (R := F)) i 0) Φ.arithPoly) := by
    rw [MvPolynomial.map_aeval, MvPolynomial.algebraMap_eq]
    have hcomp : (MvPolynomial.eval e_i).comp C = RingHom.id F := by ext x; simp
    rw [hcomp]
    change MvPolynomial.eval (fun k => MvPolynomial.eval e_i (Function.update (X (R := F)) i 0 k))
        Φ.arithPoly =
      MvPolynomial.eval 0 (MvPolynomial.aeval (Function.update (X (R := F)) i 0) Φ.arithPoly)
    rw [MvPolynomial.map_aeval, MvPolynomial.algebraMap_eq]
    have hcomp0 : (MvPolynomial.eval (0 : Fin n → F)).comp C = RingHom.id F := by ext x; simp
    rw [hcomp0]
    change MvPolynomial.eval _ Φ.arithPoly =
      MvPolynomial.eval (fun k => MvPolynomial.eval 0 (Function.update (X (R := F)) i 0 k))
        Φ.arithPoly
    refine congrArg (fun f => MvPolynomial.eval f Φ.arithPoly) (funext fun k => ?_)
    by_cases hki : k = i
    · subst hki; simp
    · simp [e_i, Function.update_of_ne hki, Pi.single_eq_of_ne hki]
  have heval_pd :
      MvPolynomial.eval e_i (pderiv i Φ.arithPoly) =
        MvPolynomial.eval 0 (pderiv i Φ.arithPoly) := by
    change MvPolynomial.aeval e_i (pderiv i Φ.arithPoly) =
      MvPolynomial.aeval (0 : Fin n → F) (pderiv i Φ.arithPoly)
    refine aeval_eq_of_eq_on_vars fun k hk => ?_
    have hki : k ≠ i := fun h => hjpd (h ▸ hk)
    simp [e_i, Pi.single_eq_of_ne hki]
  have hval : (Φ.arithPoly + C c).eval e_i = (pderiv i Φ.arithPoly).eval 0 := by
    have h0' :
        (MvPolynomial.aeval (Function.update (X (R := F)) i 0) Φ.arithPoly).eval 0 + c = 0 := by
      have hsub := congrArg (MvPolynomial.eval 0) hsplit
      rw [map_add, map_mul, eval_X, Pi.zero_apply, zero_mul, add_zero] at hsub
      rw [map_add, eval_C] at hz
      rwa [hsub] at hz
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, map_mul, eval_X, heval_p0, heval_pd, eval_C]
    simp only [e_i, Pi.single_eq_same, one_mul]
    rw [add_right_comm, h0', zero_add]
  refine ⟨e_i, (mem_oneSparseSet_iff e_i).mpr (Or.inr ⟨i, rfl⟩), ?_⟩
  rwa [hval]

/-! ### 5. All-domain hardness of representation for `X 0 * X 1 * X 2` -/

private noncomputable def mOne (i : Fin 3) : Fin 3 →₀ ℕ :=
  Finsupp.single i 1

private noncomputable def mTwo (i j : Fin 3) : Fin 3 →₀ ℕ :=
  Finsupp.single i 1 + Finsupp.single j 1

private noncomputable def mThree : Fin 3 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1

private theorem support_mOne_subset (i : Fin 3) : (mOne i).support ⊆ {i} :=
  Finsupp.support_single_subset

private theorem support_mTwo_subset (i j : Fin 3) : (mTwo i j).support ⊆ {i, j} := by
  refine Finsupp.support_add.trans (Finset.union_subset ?_ ?_)
  · exact (Finsupp.support_single_subset (a := i)).trans
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i {j}))
  · exact (Finsupp.support_single_subset (a := j)).trans
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self j)))

private theorem mOne_ne_mTwo {i j k : Fin 3} (hjk : j ≠ k) : mOne i ≠ mTwo j k := by
  intro heq
  have h1 := congrFun (congrArg DFunLike.coe heq) j
  have h2 := congrFun (congrArg DFunLike.coe heq) k
  simp only [mOne, mTwo, FunLike.coe_add, Pi.add_apply, Finsupp.single_apply] at h1 h2
  split_ifs at h1 h2 <;> omega

private theorem mOne_ne_mThree (i : Fin 3) : mOne i ≠ mThree := by
  intro heq
  fin_cases i
  · have h := congrFun (congrArg DFunLike.coe heq) 1
    simp [mOne, mThree] at h
  · have h := congrFun (congrArg DFunLike.coe heq) 0
    simp [mOne, mThree] at h
  · have h := congrFun (congrArg DFunLike.coe heq) 0
    simp [mOne, mThree] at h

private theorem mTwo_ne_mThree (i j : Fin 3) : mTwo i j ≠ mThree := by
  intro heq
  fin_cases i <;> fin_cases j
  · have h := congrFun (congrArg DFunLike.coe heq) 1; simp [mTwo, mThree] at h
  · have h := congrFun (congrArg DFunLike.coe heq) 2; simp [mTwo, mThree] at h
  · have h := congrFun (congrArg DFunLike.coe heq) 1; simp [mTwo, mThree] at h
  · have h := congrFun (congrArg DFunLike.coe heq) 2; simp [mTwo, mThree] at h
  · have h := congrFun (congrArg DFunLike.coe heq) 0; simp [mTwo, mThree] at h
  · have h := congrFun (congrArg DFunLike.coe heq) 0; simp [mTwo, mThree] at h
  · have h := congrFun (congrArg DFunLike.coe heq) 1; simp [mTwo, mThree] at h
  · have h := congrFun (congrArg DFunLike.coe heq) 0; simp [mTwo, mThree] at h
  · have h := congrFun (congrArg DFunLike.coe heq) 0; simp [mTwo, mThree] at h

private theorem coeff_X_mul_X_mul_X {F : Type*} [CommSemiring F] :
    (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) F) = monomial mThree 1 := by
  simp only [mThree, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]

private theorem coeff_eq_zero_of_mem_support_notMem_vars {F : Type*} [CommSemiring F] {n : ℕ}
    {p : MvPolynomial (Fin n) F} {k : Fin n} (hk : k ∉ p.vars)
    {m : Fin n →₀ ℕ} (hm : k ∈ m.support) : p.coeff m = 0 := by
  by_contra hc
  exact hk
    (MvPolynomial.support_subset_vars_of_mem_support (MvPolynomial.mem_support_iff.mpr hc) hm)

private theorem coeff_eq_zero_of_varSupport_eq_empty {F : Type*} [CommSemiring F] {n : ℕ}
    {Φ : Formula (arithSignature F) n} (hem : Φ.varSupport = ∅)
    {m : Fin n →₀ ℕ} (hm : m ≠ 0) :
    Φ.arithPoly.coeff m = 0 := by
  obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hm
  refine coeff_eq_zero_of_mem_support_notMem_vars ?_ hk
  intro hmem
  exact Finset.notMem_empty k (hem ▸ Formula.arithPoly_vars_subset_varSupport _ hmem)

private theorem mOne_ne_zero (i : Fin 3) : mOne i ≠ 0 := fun h => by
  have := congrFun (congrArg DFunLike.coe h) i
  simp [mOne] at this

private theorem mTwo_ne_zero (i j : Fin 3) : mTwo i j ≠ 0 := fun h => by
  have := congrFun (congrArg DFunLike.coe h) i
  simp [mTwo] at this

private theorem mThree_ne_zero : mThree ≠ 0 := fun h => by
  have := congrFun (congrArg DFunLike.coe h) 0
  simp [mThree] at this

private theorem coeff_mul_eq_of_vars_subset {F : Type*} [CommSemiring F] {n : ℕ}
    {p₁ p₂ : MvPolynomial (Fin n) F} {S₁ S₂ : Finset (Fin n)}
    (hdisj : Disjoint S₁ S₂) (hv₁ : p₁.vars ⊆ S₁) (hv₂ : p₂.vars ⊆ S₂)
    {a b : Fin n →₀ ℕ} (ha : a.support ⊆ S₁) (hb : b.support ⊆ S₂) :
    (p₁ * p₂).coeff (a + b) = p₁.coeff a * p₂.coeff b := by
  classical
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_single (a, b) ?_ ?_
  · rintro ⟨u, v⟩ huv hne
    rw [Finset.mem_antidiagonal] at huv
    by_cases hu : p₁.coeff u = 0
    · rw [hu, zero_mul]
    · by_cases hv : p₂.coeff v = 0
      · rw [hv, mul_zero]
      · exfalso
        have hus : u.support ⊆ S₁ :=
          (MvPolynomial.support_subset_vars_of_mem_support
            (MvPolynomial.mem_support_iff.mpr hu)).trans hv₁
        have hvs : v.support ⊆ S₂ :=
          (MvPolynomial.support_subset_vars_of_mem_support
            (MvPolynomial.mem_support_iff.mpr hv)).trans hv₂
        have hua : u = a := by
          ext k
          by_cases hk1 : k ∈ S₁
          · have hk2 : k ∉ S₂ := Finset.disjoint_left.mp hdisj hk1
            have hvk : v k = 0 := by
              by_contra hn; exact hk2 (hvs (Finsupp.mem_support_iff.mpr hn))
            have hbk : b k = 0 := by
              by_contra hn; exact hk2 (hb (Finsupp.mem_support_iff.mpr hn))
            have hk_eq := congrFun (congrArg DFunLike.coe huv) k
            simp only [FunLike.coe_add, Pi.add_apply] at hk_eq
            omega
          · have huk : u k = 0 := by
              by_contra hn; exact hk1 (hus (Finsupp.mem_support_iff.mpr hn))
            have hak : a k = 0 := by
              by_contra hn; exact hk1 (ha (Finsupp.mem_support_iff.mpr hn))
            omega
        subst hua
        have hvb : v = b := by
          ext k
          have hk_eq := congrFun (congrArg DFunLike.coe huv) k
          simp only [FunLike.coe_add, Pi.add_apply] at hk_eq
          omega
        subst hvb
        exact hne rfl
  · intro hnot
    exfalso
    exact hnot (Finset.mem_antidiagonal.mpr rfl)

private theorem fin3_mem_triple_of_pairwise_ne (a b c : Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (t : Fin 3) :
    t = a ∨ t = b ∨ t = c := by
  have hcard : ({a, b, c} : Finset (Fin 3)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hbc]
    simp [hab, hac]
  have huniv : ({a, b, c} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
  have ht : t ∈ ({a, b, c} : Finset (Fin 3)) := by rw [huniv]; exact Finset.mem_univ t
  simpa only [Finset.mem_insert, Finset.mem_singleton] using ht

private theorem coeff_mOne_ne_zero_mul_disjoint_pair {F : Type*} [CommRing F] [IsDomain F]
    {P Q : MvPolynomial (Fin 3) F} {S₀ S₁ : Finset (Fin 3)} {i j : Fin 3} (hij : i ≠ j)
    (hdisj : Disjoint S₀ S₁) (hsub : S₀ ∪ S₁ ⊆ {i, j})
    (h0 : S₀ ≠ ∅) (h1 : S₁ ≠ ∅) (hv₀ : P.vars ⊆ S₀) (hv₁ : Q.vars ⊆ S₁)
    (hP0 : P.coeff 0 ≠ 0) (hQ0 : Q.coeff 0 ≠ 0) (hne : (P * Q).coeff (mTwo i j) ≠ 0) :
    (P * Q).coeff (mOne i) ≠ 0 ∧ (P * Q).coeff (mOne j) ≠ 0 := by
  have hc01 : S₀.card = 1 ∧ S₁.card = 1 := by
    have hne0 := Finset.ne_empty_iff_nonempty.mp h0
    have hne1 := Finset.ne_empty_iff_nonempty.mp h1
    finset_card
  obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hc01.1
  obtain ⟨u₁, hu₁⟩ := Finset.card_eq_one.mp hc01.2
  have hu₀_mem : u₀ ∈ ({i, j} : Finset (Fin 3)) :=
    hsub (Finset.mem_union_left _ (by rw [hu₀]; exact Finset.mem_singleton_self _))
  have hu₁_mem : u₁ ∈ ({i, j} : Finset (Fin 3)) :=
    hsub (Finset.mem_union_right _ (by rw [hu₁]; exact Finset.mem_singleton_self _))
  have hu_ne : u₀ ≠ u₁ := fun h => by
    subst h
    exact Finset.disjoint_left.mp hdisj
      (by rw [hu₀]; exact Finset.mem_singleton_self _)
      (by rw [hu₁]; exact Finset.mem_singleton_self _)
  have hsplit_pair : (u₀ = i ∧ u₁ = j) ∨ (u₀ = j ∧ u₁ = i) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu₀_mem hu₁_mem
    rcases hu₀_mem with rfl | rfl <;> rcases hu₁_mem with rfl | rfl
    · exact absurd rfl hu_ne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hu_ne
  have hstep {A B : MvPolynomial (Fin 3) F} (hAv : A.vars ⊆ {i}) (hBv : B.vars ⊆ {j})
      (hA0 : A.coeff 0 ≠ 0) (hB0 : B.coeff 0 ≠ 0) (hm2 : (A * B).coeff (mTwo i j) ≠ 0) :
      (A * B).coeff (mOne i) ≠ 0 ∧ (A * B).coeff (mOne j) ≠ 0 := by
    have hm2_eq : (A * B).coeff (mTwo i j) = A.coeff (mOne i) * B.coeff (mOne j) :=
      coeff_mul_eq_of_vars_subset (Finset.disjoint_singleton.mpr hij) hAv hBv
        (support_mOne_subset i) (support_mOne_subset j)
    rw [hm2_eq] at hm2
    have hAi : A.coeff (mOne i) ≠ 0 := fun h => hm2 (by rw [h, zero_mul])
    have hBj : B.coeff (mOne j) ≠ 0 := fun h => hm2 (by rw [h, mul_zero])
    have hmi_eq : (A * B).coeff (mOne i) = A.coeff (mOne i) * B.coeff 0 := by
      nth_rw 1 [← add_zero (mOne i)]
      exact coeff_mul_eq_of_vars_subset (Finset.disjoint_singleton.mpr hij) hAv hBv
        (support_mOne_subset i) (by rw [Finsupp.support_zero]; exact Finset.empty_subset _)
    have hmj_eq : (A * B).coeff (mOne j) = A.coeff 0 * B.coeff (mOne j) := by
      nth_rw 1 [← zero_add (mOne j)]
      exact coeff_mul_eq_of_vars_subset (Finset.disjoint_singleton.mpr hij) hAv hBv
        (by rw [Finsupp.support_zero]; exact Finset.empty_subset _) (support_mOne_subset j)
    rw [hmi_eq, hmj_eq]
    exact ⟨mul_ne_zero hAi hB0, mul_ne_zero hA0 hBj⟩
  rcases hsplit_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hstep (hv₀.trans hu₀.subset) (hv₁.trans hu₁.subset) hP0 hQ0 hne
  · rw [mul_comm] at hne ⊢
    exact hstep (hv₁.trans hu₁.subset) (hv₀.trans hu₀.subset) hQ0 hP0 hne

private theorem coeff_mTwo_eq_zero_of_card_varSupport_eq_one {F : Type*} [CommRing F]
    {Ψ : Formula (arithSignature F) 3} {i j : Fin 3} (hij : i ≠ j) (hcΨ : Ψ.varSupport.card = 1) :
    Ψ.arithPoly.coeff (mTwo i j) = 0 := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcΨ
  by_cases hui : i = u
  · refine coeff_eq_zero_of_mem_support_notMem_vars (k := j) ?_ (by simp [mTwo])
    intro hm
    have hjmem := Formula.arithPoly_vars_subset_varSupport _ hm
    rw [hu, Finset.mem_singleton] at hjmem
    exact hij (hui.trans hjmem.symm)
  · refine coeff_eq_zero_of_mem_support_notMem_vars (k := i) ?_ (by simp [mTwo])
    intro hm
    have himem := Formula.arithPoly_vars_subset_varSupport _ hm
    rw [hu, Finset.mem_singleton] at himem
    exact hui himem

private theorem coeff_mOne_ne_zero_mul_empty_left {F : Type*} [CommRing F] [IsDomain F]
    {i j : Fin 3} {Ψ₀ Ψ₁ : Formula (arithSignature F) 3} (hem : Ψ₀.varSupport = ∅)
    (hc₀ : Ψ₀.arithPoly.coeff 0 ≠ 0) (hprod : (Ψ₀.arithPoly * Ψ₁.arithPoly).coeff (mTwo i j) ≠ 0)
    (hrec : Ψ₁.arithPoly.coeff (mTwo i j) ≠ 0 →
      Ψ₁.arithPoly.coeff (mOne i) ≠ 0 ∧ Ψ₁.arithPoly.coeff (mOne j) ≠ 0) :
    (Ψ₀.arithPoly * Ψ₁.arithPoly).coeff (mOne i) ≠ 0 ∧
      (Ψ₀.arithPoly * Ψ₁.arithPoly).coeff (mOne j) ≠ 0 := by
  have ha := Formula.arithPoly_eq_C_of_varSupport_eq_empty hem
  rw [ha, MvPolynomial.coeff_C_mul] at hprod
  rw [ha, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
  obtain ⟨hi1, hj1⟩ := hrec fun h => hprod (by rw [h, mul_zero])
  exact ⟨mul_ne_zero hc₀ hi1, mul_ne_zero hc₀ hj1⟩

private theorem coeff_mOne_ne_zero_of_vars_subset_pair {F : Type*} [CommRing F] [IsDomain F]
    {Φ : Formula (arithSignature F) 3} (hRO : Φ.IsReadOnce) (hzj : Φ.IsZeroJustified) :
    ∀ {i j : Fin 3}, i ≠ j → Φ.varSupport ⊆ {i, j} →
      Φ.arithPoly.coeff (mTwo i j) ≠ 0 →
      Φ.arithPoly.coeff (mOne i) ≠ 0 ∧ Φ.arithPoly.coeff (mOne j) ≠ 0 := by
  induction Φ with
  | input k =>
    intro i j hij _ hne
    exfalso
    rw [Formula.arithPoly_input, MvPolynomial.X, MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · exact mOne_ne_mTwo hij heq.symm
    · exact hne rfl
  | gate op args ih =>
    cases op with
    | const a =>
      intro i j _ _ hne
      exfalso
      rw [Formula.arithPoly_const, MvPolynomial.C_apply, MvPolynomial.coeff_monomial] at hne
      split_ifs at hne with heq
      · exact mTwo_ne_zero i j heq
      · exact hne rfl
    | add =>
      intro i j hij hsub hne
      rw [Formula.gate_add_eq_gate₂, Formula.isReadOnce_add_iff] at hRO
      rcases hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [Formula.gate_add_eq_gate₂, Formula.isZeroJustified_add_iff] at hzj
      rcases hzj with ⟨hzj0, hzj1⟩
      rw [Formula.gate_add_eq_gate₂, Formula.varSupport_gate₂] at hsub
      rw [Formula.arithPoly_add] at hne ⊢
      have hadd_empty (Ψ₀ Ψ₁ : Formula (arithSignature F) 3) (hem : Ψ₀.varSupport = ∅)
          (hsum : (Ψ₀.arithPoly + Ψ₁.arithPoly).coeff (mTwo i j) ≠ 0)
          (hrec : Ψ₁.arithPoly.coeff (mTwo i j) ≠ 0 →
            Ψ₁.arithPoly.coeff (mOne i) ≠ 0 ∧ Ψ₁.arithPoly.coeff (mOne j) ≠ 0) :
          (Ψ₀.arithPoly + Ψ₁.arithPoly).coeff (mOne i) ≠ 0 ∧
            (Ψ₀.arithPoly + Ψ₁.arithPoly).coeff (mOne j) ≠ 0 := by
        simp only [AddMonoidAlgebra.coeff_add, add_apply,
          coeff_eq_zero_of_varSupport_eq_empty hem (mTwo_ne_zero i j),
          coeff_eq_zero_of_varSupport_eq_empty hem (mOne_ne_zero i),
          coeff_eq_zero_of_varSupport_eq_empty hem (mOne_ne_zero j), zero_add] at hsum ⊢
        exact hrec hsum
      by_cases h0 : (args 0).varSupport = ∅
      · exact hadd_empty (args 0) (args 1) h0 hne
          (ih 1 hRO1 hzj1 hij (Finset.subset_union_right.trans hsub))
      · by_cases h1 : (args 1).varSupport = ∅
        · rw [add_comm] at hne ⊢
          exact hadd_empty (args 1) (args 0) h1 hne
            (ih 0 hRO0 hzj0 hij (Finset.subset_union_left.trans hsub))
        · exfalso
          have hc01 : (args 0).varSupport.card = 1 ∧ (args 1).varSupport.card = 1 := by
            have hne0 := Finset.ne_empty_iff_nonempty.mp h0
            have hne1 := Finset.ne_empty_iff_nonempty.mp h1
            finset_card
          rw [AddMonoidAlgebra.coeff_add, add_apply,
            coeff_mTwo_eq_zero_of_card_varSupport_eq_one hij hc01.1,
            coeff_mTwo_eq_zero_of_card_varSupport_eq_one hij hc01.2, add_zero] at hne
          exact hne rfl
    | mul =>
      intro i j hij hsub hne
      rw [Formula.gate_mul_eq_gate₂, Formula.isReadOnce_mul_iff] at hRO
      rcases hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [Formula.gate_mul_eq_gate₂, Formula.isZeroJustified_mul_iff] at hzj
      rcases hzj with ⟨he0, he1, hzj0, hzj1⟩
      rw [Formula.gate_mul_eq_gate₂, Formula.varSupport_gate₂] at hsub
      rw [Formula.arithPoly_mul] at hne ⊢
      have hc0_eq : (args 0).arithPoly.coeff 0 ≠ 0 := by
        rwa [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      have hc1_eq : (args 1).arithPoly.coeff 0 ≠ 0 := by
        rwa [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      by_cases h0 : (args 0).varSupport = ∅
      · exact coeff_mOne_ne_zero_mul_empty_left h0 hc0_eq hne
          (ih 1 hRO1 hzj1 hij (Finset.subset_union_right.trans hsub))
      · by_cases h1 : (args 1).varSupport = ∅
        · rw [mul_comm] at hne ⊢
          exact coeff_mOne_ne_zero_mul_empty_left h1 hc1_eq hne
            (ih 0 hRO0 hzj0 hij (Finset.subset_union_left.trans hsub))
        · exact coeff_mOne_ne_zero_mul_disjoint_pair hij hdisj hsub h0 h1
            (Formula.arithPoly_vars_subset_varSupport _)
            (Formula.arithPoly_vars_subset_varSupport _) hc0_eq hc1_eq hne

private def GoodAt {F : Type*} [CommSemiring F] (P : MvPolynomial (Fin 3) F) (x : Fin 3) : Prop :=
  P.coeff (mOne x) ≠ 0 ∧
    ∀ y z : Fin 3, y ≠ x → z ≠ x → y ≠ z →
      P.coeff (mTwo x y) * P.coeff (mTwo x z) = P.coeff (mOne x) * P.coeff mThree

private def Fin3Dichotomy {F : Type*} [CommSemiring F] (P : MvPolynomial (Fin 3) F) : Prop :=
  (P.coeff mThree = 0 ∧
    (P.coeff (mTwo 0 1) = 0 ∨ P.coeff (mTwo 0 2) = 0 ∨ P.coeff (mTwo 1 2) = 0)) ∨
  (P.coeff mThree ≠ 0 ∧
    (∀ u v : Fin 3, u ≠ v → P.coeff (mTwo u v) ≠ 0) ∧
    ∃ i j : Fin 3, i ≠ j ∧ GoodAt P i ∧ GoodAt P j)

private theorem goodAt_C_mul {F : Type*} [CommRing F] [IsDomain F]
    {P : MvPolynomial (Fin 3) F} {a : F} (ha : a ≠ 0) {x : Fin 3} (h : GoodAt P x) :
    GoodAt (C a * P) x := by
  refine ⟨?_, fun y z hyx hzx hyz => ?_⟩
  · rw [MvPolynomial.coeff_C_mul]
    exact mul_ne_zero ha h.1
  · simp only [MvPolynomial.coeff_C_mul]
    have heq := h.2 y z hyx hzx hyz
    calc
      a * P.coeff (mTwo x y) * (a * P.coeff (mTwo x z))
        = a * a * (P.coeff (mTwo x y) * P.coeff (mTwo x z)) := by ring
      _ = a * a * (P.coeff (mOne x) * P.coeff mThree) := by rw [heq]
      _ = a * P.coeff (mOne x) * (a * P.coeff mThree) := by ring

private theorem mThree_apply (t : Fin 3) : mThree t = 1 := by
  fin_cases t <;> simp [mThree]

private theorem mTwo_comm (a b : Fin 3) : mTwo a b = mTwo b a := by
  simp only [mTwo, add_comm]

private theorem fin3_or_mTwo_eq_zero_of_eq_zero {F : Type*} [CommSemiring F]
    {P : MvPolynomial (Fin 3) F} {u v : Fin 3} (huv : u ≠ v) (h0 : P.coeff (mTwo u v) = 0) :
    P.coeff (mTwo 0 1) = 0 ∨ P.coeff (mTwo 0 2) = 0 ∨ P.coeff (mTwo 1 2) = 0 := by
  fin_cases u <;> fin_cases v
  · exact absurd rfl huv
  · exact Or.inl h0
  · exact Or.inr (Or.inl h0)
  · exact Or.inl (by dsimp only at h0; rwa [mTwo_comm] at h0)
  · exact absurd rfl huv
  · exact Or.inr (Or.inr h0)
  · exact Or.inr (Or.inl (by dsimp only at h0; rwa [mTwo_comm] at h0))
  · exact Or.inr (Or.inr (by dsimp only at h0; rwa [mTwo_comm] at h0))
  · exact absurd rfl huv

private theorem fin3Dichotomy_add_empty {F : Type*} [CommRing F]
    {Ψ₀ Ψ₁ : Formula (arithSignature F) 3} (hem : Ψ₀.varSupport = ∅)
    (ih₁ : Fin3Dichotomy Ψ₁.arithPoly) :
    Fin3Dichotomy (Ψ₀.arithPoly + Ψ₁.arithPoly) := by
  have hadd {m : Fin 3 →₀ ℕ} (hm : m ≠ 0) :
      (Ψ₀.arithPoly + Ψ₁.arithPoly).coeff m = Ψ₁.arithPoly.coeff m := by
    rw [AddMonoidAlgebra.coeff_add, add_apply,
      coeff_eq_zero_of_varSupport_eq_empty hem hm, zero_add]
  have hgood {x : Fin 3} (hx : GoodAt Ψ₁.arithPoly x) : GoodAt (Ψ₀.arithPoly + Ψ₁.arithPoly) x := by
    refine ⟨by rw [hadd (mOne_ne_zero x)]; exact hx.1, fun y z hyx hzx hyz => ?_⟩
    rw [hadd (mTwo_ne_zero x y), hadd (mTwo_ne_zero x z), hadd (mOne_ne_zero x),
      hadd mThree_ne_zero]
    exact hx.2 y z hyx hzx hyz
  rcases ih₁ with ⟨hm3, hm2⟩ | ⟨hm3, hm2, i, j, hij, hi, hj⟩
  · left
    rw [hadd mThree_ne_zero, hadd (mTwo_ne_zero 0 1), hadd (mTwo_ne_zero 0 2),
      hadd (mTwo_ne_zero 1 2)]
    exact ⟨hm3, hm2⟩
  · right
    refine ⟨by rw [hadd mThree_ne_zero]; exact hm3, fun u v huv => ?_,
      i, j, hij, hgood hi, hgood hj⟩
    rw [hadd (mTwo_ne_zero u v)]
    exact hm2 u v huv

private theorem fin3Dichotomy_add_nonempty {F : Type*} [CommRing F]
    {Φ₀ Φ₁ : Formula (arithSignature F) 3} (hdisj : Disjoint Φ₀.varSupport Φ₁.varSupport)
    (h0 : Φ₀.varSupport ≠ ∅) (h1 : Φ₁.varSupport ≠ ∅) :
    Fin3Dichotomy (Φ₀.arithPoly + Φ₁.arithPoly) := by
  left
  have hmiss {Ψ : Formula (arithSignature F) 3} (hlt : Ψ.varSupport.card < 3) :
      Ψ.arithPoly.coeff mThree = 0 := by
    have hex : ∃ k : Fin 3, k ∉ Ψ.varSupport := by
      by_contra hall
      push Not at hall
      have huniv : Ψ.varSupport = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [huniv, Finset.card_univ, Fintype.card_fin] at hlt
      omega
    obtain ⟨k, hk⟩ := hex
    exact coeff_eq_zero_of_mem_support_notMem_vars
      (fun hm => hk (Formula.arithPoly_vars_subset_varSupport _ hm))
      (by fin_cases k <;> simp [mThree])
  have hlt0 : Φ₀.varSupport.card < 3 := by
    have hne1 := Finset.ne_empty_iff_nonempty.mp h1
    finset_card
  have hlt1 : Φ₁.varSupport.card < 3 := by
    have hne0 := Finset.ne_empty_iff_nonempty.mp h0
    finset_card
  have hm3 : (Φ₀.arithPoly + Φ₁.arithPoly).coeff mThree = 0 := by
    rw [AddMonoidAlgebra.coeff_add, add_apply, hmiss hlt0, hmiss hlt1, add_zero]
  refine ⟨hm3, ?_⟩
  have hone : Φ₀.varSupport.card = 1 ∨ Φ₁.varSupport.card = 1 := by
    have hne0 := Finset.ne_empty_iff_nonempty.mp h0
    have hne1 := Finset.ne_empty_iff_nonempty.mp h1
    finset_card
  have hm2_of_disj_one {Ψ₀ Ψ₁ : Formula (arithSignature F) 3}
      (hd : Disjoint Ψ₀.varSupport Ψ₁.varSupport) (hc1 : Ψ₁.varSupport.card = 1) :
      (Ψ₀.arithPoly + Ψ₁.arithPoly).coeff (mTwo 0 1) = 0 ∨
        (Ψ₀.arithPoly + Ψ₁.arithPoly).coeff (mTwo 0 2) = 0 ∨
        (Ψ₀.arithPoly + Ψ₁.arithPoly).coeff (mTwo 1 2) = 0 := by
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨u, huk⟩ : ∃ u : Fin 3, u ≠ k := by
      fin_cases k
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    refine fin3_or_mTwo_eq_zero_of_eq_zero huk.symm ?_
    rw [AddMonoidAlgebra.coeff_add, add_apply]
    have z0 : Ψ₀.arithPoly.coeff (mTwo k u) = 0 :=
      coeff_eq_zero_of_mem_support_notMem_vars
        (fun hm => Finset.disjoint_right.mp hd (by rw [hk]; exact Finset.mem_singleton_self _)
          (Formula.arithPoly_vars_subset_varSupport _ hm))
        (by simp [mTwo])
    have z1 : Ψ₁.arithPoly.coeff (mTwo k u) = 0 :=
      coeff_eq_zero_of_mem_support_notMem_vars
        (fun hm => by
          have hmem := Formula.arithPoly_vars_subset_varSupport _ hm
          rw [hk, Finset.mem_singleton] at hmem
          exact huk hmem)
        (by simp [mTwo])
    rw [z0, z1, add_zero]
  rcases hone with hc0 | hc1
  · simpa only [add_comm Φ₀.arithPoly] using hm2_of_disj_one hdisj.symm hc0
  · exact hm2_of_disj_one hdisj hc1

private theorem fin3Dichotomy_mul_empty {F : Type*} [CommRing F] [IsDomain F]
    {Ψ₀ Ψ₁ : Formula (arithSignature F) 3} (hem : Ψ₀.varSupport = ∅)
    (heΨ₀ : Ψ₀.arithPoly.eval 0 ≠ 0) (ih₁ : Fin3Dichotomy Ψ₁.arithPoly) :
    Fin3Dichotomy (Ψ₀.arithPoly * Ψ₁.arithPoly) := by
  have ha := Formula.arithPoly_eq_C_of_varSupport_eq_empty hem
  have ha0 : Ψ₀.arithPoly.coeff 0 ≠ 0 := by
    rwa [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
  rw [ha]
  rcases ih₁ with ⟨hm3, hm2⟩ | ⟨hm3, hm2, i, j, hij, hi, hj⟩
  · left
    simp only [MvPolynomial.coeff_C_mul, hm3, mul_zero, true_and]
    rcases hm2 with h | h | h
    · exact Or.inl (by rw [h, mul_zero])
    · exact Or.inr (Or.inl (by rw [h, mul_zero]))
    · exact Or.inr (Or.inr (by rw [h, mul_zero]))
  · right
    refine ⟨?_, fun u v huv => ?_, i, j, hij, goodAt_C_mul ha0 hi, goodAt_C_mul ha0 hj⟩
    · rw [MvPolynomial.coeff_C_mul]
      exact mul_ne_zero ha0 hm3
    · rw [MvPolynomial.coeff_C_mul]
      exact mul_ne_zero ha0 (hm2 u v huv)

private theorem goodAt_of_pair_triple_eq {F : Type*} [CommRing F]
    {R : MvPolynomial (Fin 3) F} {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : R.coeff (mOne a) ≠ 0)
    (hid : R.coeff (mTwo a b) * R.coeff (mTwo a c) = R.coeff (mOne a) * R.coeff mThree) :
    GoodAt R a := by
  refine ⟨h1, fun y z hya hza hyz => ?_⟩
  have hyz_eq : (y = b ∧ z = c) ∨ (y = c ∧ z = b) := by
    rcases fin3_mem_triple_of_pairwise_ne a b c hab hac hbc y with hy | hy | hy
    · exact absurd hy hya
    · rcases fin3_mem_triple_of_pairwise_ne a b c hab hac hbc z with hz | hz | hz
      · exact absurd hz hza
      · exact absurd (hy.trans hz.symm) hyz
      · exact Or.inl ⟨hy, hz⟩
    · rcases fin3_mem_triple_of_pairwise_ne a b c hab hac hbc z with hz | hz | hz
      · exact absurd hz hza
      · exact Or.inr ⟨hy, hz⟩
      · exact absurd (hy.trans hz.symm) hyz
  rcases hyz_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hid
  · rw [mul_comm, hid]

private theorem fin3_forall_mTwo_ne_zero {F : Type*} [CommSemiring F] {P : MvPolynomial (Fin 3) F}
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hij_ne : P.coeff (mTwo i j) ≠ 0) (hik_ne : P.coeff (mTwo i k) ≠ 0)
    (hjk_ne : P.coeff (mTwo j k) ≠ 0) :
    ∀ u v : Fin 3, u ≠ v → P.coeff (mTwo u v) ≠ 0 := by
  intro u v huv
  rcases fin3_mem_triple_of_pairwise_ne i j k hij hik hjk u with hu | hu | hu <;>
    rcases fin3_mem_triple_of_pairwise_ne i j k hij hik hjk v with hv | hv | hv
  · exact absurd (hu.trans hv.symm) huv
  · rw [hu, hv]
    exact hij_ne
  · rw [hu, hv]
    exact hik_ne
  · rw [hu, hv, mTwo_comm]
    exact hij_ne
  · exact absurd (hu.trans hv.symm) huv
  · rw [hu, hv]
    exact hjk_ne
  · rw [hu, hv, mTwo_comm]
    exact hik_ne
  · rw [hu, hv, mTwo_comm]
    exact hjk_ne
  · exact absurd (hu.trans hv.symm) huv

private theorem fin3Dichotomy_mul_two_one {F : Type*} [CommRing F] [IsDomain F]
    {Ψ₁ Ψ₂ : Formula (arithSignature F) 3} (hd : Disjoint Ψ₁.varSupport Ψ₂.varSupport)
    (hRO₁ : Ψ₁.IsReadOnce) (hzj₁ : Ψ₁.IsZeroJustified) (he₂ : Ψ₂.arithPoly.eval 0 ≠ 0)
    (hc₁ : Ψ₁.varSupport.card = 2) (hc₂ : Ψ₂.varSupport.card = 1) :
    Fin3Dichotomy (Ψ₁.arithPoly * Ψ₂.arithPoly) := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hc₂
  have hS₁_eq : Ψ₁.varSupport = Finset.univ.erase k := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_erase.mpr
      ⟨fun h => Finset.disjoint_left.mp hd hx (by rw [hk, h]; exact Finset.mem_singleton_self _),
        Finset.mem_univ _⟩) ?_
    rw [hc₁, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hpair : ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      Finset.univ.erase k = ({i, j} : Finset (Fin 3)) := by
    fin_cases k
    · exact ⟨1, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by decide⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide⟩
  rcases hpair with ⟨i, j, hij, hik, hjk, hpair_eq⟩
  have hsub₁ : Ψ₁.varSupport ⊆ {i, j} := by rw [hS₁_eq, hpair_eq]
  have hv₁ : Ψ₁.arithPoly.vars ⊆ ({i, j} : Finset (Fin 3)) :=
    (Formula.arithPoly_vars_subset_varSupport _).trans hsub₁
  have hv₂ : Ψ₂.arithPoly.vars ⊆ ({k} : Finset (Fin 3)) :=
    (Formula.arithPoly_vars_subset_varSupport _).trans hk.subset
  have hdij_k : Disjoint ({i, j} : Finset (Fin 3)) {k} :=
    Finset.disjoint_singleton_right.mpr (by simp [hik.symm, hjk.symm])
  have hc2_0 : Ψ₂.arithPoly.coeff 0 ≠ 0 := by
    rwa [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
  have hm3_eq : (Ψ₁.arithPoly * Ψ₂.arithPoly).coeff mThree =
      Ψ₁.arithPoly.coeff (mTwo i j) * Ψ₂.arithPoly.coeff (mOne k) := by
    have hm3_split : mThree = mTwo i j + mOne k := by
      ext t
      rw [mThree_apply t, add_apply]
      rcases fin3_mem_triple_of_pairwise_ne i j k hij hik hjk t with rfl | rfl | rfl <;>
        simp [mTwo, mOne, hij, hij.symm, hik, hik.symm, hjk, hjk.symm]
    rw [hm3_split]
    exact coeff_mul_eq_of_vars_subset hdij_k hv₁ hv₂
      (support_mTwo_subset i j) (support_mOne_subset k)
  have hmul_zero_r {a : Fin 3 →₀ ℕ} (ha : a.support ⊆ {i, j}) :
      (Ψ₁.arithPoly * Ψ₂.arithPoly).coeff a = Ψ₁.arithPoly.coeff a * Ψ₂.arithPoly.coeff 0 := by
    nth_rw 1 [← add_zero a]
    exact coeff_mul_eq_of_vars_subset hdij_k hv₁ hv₂ ha
      (by rw [Finsupp.support_zero]; exact Finset.empty_subset _)
  have hmul_k {u : Fin 3} (hu : u ∈ ({i, j} : Finset (Fin 3))) :
      (Ψ₁.arithPoly * Ψ₂.arithPoly).coeff (mTwo u k) =
        Ψ₁.arithPoly.coeff (mOne u) * Ψ₂.arithPoly.coeff (mOne k) :=
    coeff_mul_eq_of_vars_subset hdij_k hv₁ hv₂
      ((support_mOne_subset u).trans (Finset.singleton_subset_iff.mpr hu)) (support_mOne_subset k)
  have hm2_ij_eq := hmul_zero_r (support_mTwo_subset i j)
  have hm1_i_eq := hmul_zero_r ((support_mOne_subset i).trans
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self i _)))
  have hm1_j_eq := hmul_zero_r ((support_mOne_subset j).trans
    (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))))
  have hm2_ik_eq := hmul_k (Finset.mem_insert_self i _)
  have hm2_jk_eq := hmul_k (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  by_cases hm3_zero : (Ψ₁.arithPoly * Ψ₂.arithPoly).coeff mThree = 0
  · left
    refine ⟨hm3_zero, ?_⟩
    rw [hm3_eq, mul_eq_zero] at hm3_zero
    rcases hm3_zero with hP₁ | hP₂
    · exact fin3_or_mTwo_eq_zero_of_eq_zero hij (by rw [hm2_ij_eq, hP₁, zero_mul])
    · exact fin3_or_mTwo_eq_zero_of_eq_zero hik (by rw [hm2_ik_eq, hP₂, mul_zero])
  · right
    have hP₁ : Ψ₁.arithPoly.coeff (mTwo i j) ≠ 0 := fun h => hm3_zero (by rw [hm3_eq, h, zero_mul])
    have hP₂ : Ψ₂.arithPoly.coeff (mOne k) ≠ 0 := fun h => hm3_zero (by rw [hm3_eq, h, mul_zero])
    obtain ⟨hmi, hmj⟩ := coeff_mOne_ne_zero_of_vars_subset_pair hRO₁ hzj₁ hij hsub₁ hP₁
    have hall_m2 := fin3_forall_mTwo_ne_zero hij hik hjk
      (by rw [hm2_ij_eq]; exact mul_ne_zero hP₁ hc2_0)
      (by rw [hm2_ik_eq]; exact mul_ne_zero hmi hP₂)
      (by rw [hm2_jk_eq]; exact mul_ne_zero hmj hP₂)
    have hGood_i := goodAt_of_pair_triple_eq hij hik hjk
      (hm1_i_eq ▸ mul_ne_zero hmi hc2_0)
      (by
        rw [hm2_ij_eq, hm2_ik_eq, hm1_i_eq, hm3_eq]
        ring)
    have hGood_j := goodAt_of_pair_triple_eq hij.symm hjk hik
      (hm1_j_eq ▸ mul_ne_zero hmj hc2_0)
      (by
        rw [mTwo_comm j i, hm2_ij_eq, hm2_jk_eq, hm1_j_eq, hm3_eq]
        ring)
    exact ⟨hm3_zero, hall_m2, i, j, hij, hGood_i, hGood_j⟩

private theorem zeroJustified_fin3_dichotomy {F : Type*} [CommRing F] [IsDomain F] :
    ∀ (Φ : Formula (arithSignature F) 3), Φ.IsReadOnce → Φ.IsZeroJustified →
      Fin3Dichotomy Φ.arithPoly := by
  intro Φ hRO hzj
  induction Φ with
  | input k =>
    left
    rw [Formula.arithPoly_input, MvPolynomial.X]
    refine ⟨?_, Or.inl ?_⟩
    · rw [MvPolynomial.coeff_monomial,
        ite_eq_right (show Finsupp.single k 1 ≠ mThree from mOne_ne_mThree k).symm]
    · rw [MvPolynomial.coeff_monomial,
        ite_eq_right (show Finsupp.single k 1 ≠ mTwo 0 1 from mOne_ne_mTwo (by decide)).symm]
  | gate op args ih =>
    cases op with
    | const a =>
      left
      rw [Formula.arithPoly_const, MvPolynomial.C_apply]
      refine ⟨?_, Or.inl ?_⟩
      · rw [MvPolynomial.coeff_monomial, ite_eq_right mThree_ne_zero]
      · rw [MvPolynomial.coeff_monomial, ite_eq_right (mTwo_ne_zero 0 1)]
    | add =>
      rw [Formula.gate_add_eq_gate₂, Formula.isReadOnce_add_iff] at hRO
      rcases hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [Formula.gate_add_eq_gate₂, Formula.isZeroJustified_add_iff] at hzj
      rcases hzj with ⟨hzj0, hzj1⟩
      rw [Formula.arithPoly_add]
      by_cases h0 : (args 0).varSupport = ∅
      · exact fin3Dichotomy_add_empty h0 (ih 1 hRO1 hzj1)
      · by_cases h1 : (args 1).varSupport = ∅
        · rw [add_comm]
          exact fin3Dichotomy_add_empty h1 (ih 0 hRO0 hzj0)
        · exact fin3Dichotomy_add_nonempty hdisj h0 h1
    | mul =>
      rw [Formula.gate_mul_eq_gate₂, Formula.isReadOnce_mul_iff] at hRO
      rcases hRO with ⟨hdisj, hRO0, hRO1⟩
      rw [Formula.gate_mul_eq_gate₂, Formula.isZeroJustified_mul_iff] at hzj
      rcases hzj with ⟨he0, he1, hzj0, hzj1⟩
      rw [Formula.arithPoly_mul]
      by_cases h0 : (args 0).varSupport = ∅
      · exact fin3Dichotomy_mul_empty h0 he0 (ih 1 hRO1 hzj1)
      · by_cases h1 : (args 1).varSupport = ∅
        · rw [mul_comm]
          exact fin3Dichotomy_mul_empty h1 he1 (ih 0 hRO0 hzj0)
        · by_cases hlt3 : (args 0).varSupport.card + (args 1).varSupport.card < 3
          · left
            have hu_lt : ((args 0).varSupport ∪ (args 1).varSupport).card < 3 := by
              rwa [Finset.card_union_of_disjoint hdisj]
            have hmiss : ∃ k : Fin 3, k ∉ (args 0).varSupport ∪ (args 1).varSupport := by
              by_contra hall
              push Not at hall
              have : (args 0).varSupport ∪ (args 1).varSupport = Finset.univ :=
                Finset.eq_univ_iff_forall.mpr hall
              rw [this, Finset.card_univ, Fintype.card_fin] at hu_lt
              omega
            obtain ⟨k, hk⟩ := hmiss
            have hk_not_vars : k ∉ ((args 0).arithPoly * (args 1).arithPoly).vars := fun hm => by
              rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h0v | h1v
              · exact hk (Finset.mem_union_left _ (Formula.arithPoly_vars_subset_varSupport _ h0v))
              · exact hk (Finset.mem_union_right _ (Formula.arithPoly_vars_subset_varSupport _ h1v))
            obtain ⟨u, huk⟩ : ∃ u : Fin 3, u ≠ k := by
              fin_cases k
              · exact ⟨1, by decide⟩
              · exact ⟨0, by decide⟩
              · exact ⟨0, by decide⟩
            exact ⟨coeff_eq_zero_of_mem_support_notMem_vars hk_not_vars
                (by fin_cases k <;> simp [mThree]),
              fin3_or_mTwo_eq_zero_of_eq_zero huk.symm
                (coeff_eq_zero_of_mem_support_notMem_vars hk_not_vars (by simp [mTwo]))⟩
          · have hc_cases : ((args 0).varSupport.card = 2 ∧ (args 1).varSupport.card = 1) ∨
                ((args 0).varSupport.card = 1 ∧ (args 1).varSupport.card = 2) := by
              have hne0 := Finset.ne_empty_iff_nonempty.mp h0
              have hne1 := Finset.ne_empty_iff_nonempty.mp h1
              finset_card
            rcases hc_cases with ⟨hc0, hc1⟩ | ⟨hc0, hc1⟩
            · exact fin3Dichotomy_mul_two_one hdisj hRO0 hzj0 he1 hc0 hc1
            · rw [mul_comm]
              exact fin3Dichotomy_mul_two_one hdisj.symm hRO1 hzj1 he0 hc1 hc0

/-- **Fixed `(n = 3, k = 2)` hardness-of-representation base case after [ShpilkaVolkovich2015]**
(does not prove the general `k`-summand asymptotic hardness-of-representation theorem): over
**every** integral domain `F` (including `ZMod 2`), the degree-`3`
monomial `X 0 * X 1 * X 2` cannot be represented as the sum of two `0`-justified read-once
arithmetic formulas. -/
theorem monomial_three_not_sum_two_zeroJustified {F : Type*} [CommRing F] [IsDomain F]
    (Φ₁ Φ₂ : Formula (arithSignature F) 3)
    (hRO₁ : Φ₁.IsReadOnce) (hRO₂ : Φ₂.IsReadOnce)
    (hzj₁ : Φ₁.IsZeroJustified) (hzj₂ : Φ₂.IsZeroJustified) :
    Φ₁.arithPoly + Φ₂.arithPoly ≠ X 0 * X 1 * X 2 := by
  intro heq
  have hm3_sum : Φ₁.arithPoly.coeff mThree + Φ₂.arithPoly.coeff mThree = 1 := by
    have h := congrArg (fun p : MvPolynomial (Fin 3) F => p.coeff mThree) heq
    rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_X_mul_X_mul_X,
      MvPolynomial.coeff_monomial, ite_eq_left rfl] at h
    exact h
  have hm2_sum (u v : Fin 3) (_huv : u ≠ v) :
      Φ₁.arithPoly.coeff (mTwo u v) + Φ₂.arithPoly.coeff (mTwo u v) = 0 := by
    have h := congrArg (fun p : MvPolynomial (Fin 3) F => p.coeff (mTwo u v)) heq
    rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_X_mul_X_mul_X,
      MvPolynomial.coeff_monomial, ite_eq_right (mTwo_ne_mThree u v)] at h
    exact h
  have hm1_sum (x : Fin 3) :
      Φ₁.arithPoly.coeff (mOne x) + Φ₂.arithPoly.coeff (mOne x) = 0 := by
    have h := congrArg (fun p : MvPolynomial (Fin 3) F => p.coeff (mOne x)) heq
    rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_X_mul_X_mul_X,
      MvPolynomial.coeff_monomial, ite_eq_right (mOne_ne_mThree x)] at h
    exact h
  have hcontra {P Q : MvPolynomial (Fin 3) F}
      (hm2 : P.coeff (mTwo 0 1) = 0 ∨ P.coeff (mTwo 0 2) = 0 ∨ P.coeff (mTwo 1 2) = 0)
      (hall : ∀ u v : Fin 3, u ≠ v → Q.coeff (mTwo u v) ≠ 0)
      (hsum : ∀ u v : Fin 3, u ≠ v → P.coeff (mTwo u v) + Q.coeff (mTwo u v) = 0) : False := by
    rcases hm2 with h01 | h02 | h12
    · exact hall 0 1 (by decide) (by simpa [h01] using hsum 0 1 (by decide))
    · exact hall 0 2 (by decide) (by simpa [h02] using hsum 0 2 (by decide))
    · exact hall 1 2 (by decide) (by simpa [h12] using hsum 1 2 (by decide))
  rcases zeroJustified_fin3_dichotomy Φ₁ hRO₁ hzj₁ with
    ⟨hz₁, hm2₁⟩ | ⟨hnz₁, hall₁, i₁, j₁, hij₁, hg₁i, hg₁j⟩ <;>
  rcases zeroJustified_fin3_dichotomy Φ₂ hRO₂ hzj₂ with
    ⟨hz₂, hm2₂⟩ | ⟨hnz₂, hall₂, i₂, j₂, hij₂, hg₂i, hg₂j⟩
  · rw [hz₁, hz₂, add_zero] at hm3_sum
    exact zero_ne_one hm3_sum
  · exact hcontra hm2₁ hall₂ hm2_sum
  · exact hcontra hm2₂ hall₁ fun u v huv => by rw [add_comm]; exact hm2_sum u v huv
  · have hcommon : ∃ x : Fin 3, (x = i₁ ∨ x = j₁) ∧ (x = i₂ ∨ x = j₂) := by
      by_contra hnone
      push Not at hnone
      have hdisj : Disjoint ({i₁, j₁} : Finset (Fin 3)) {i₂, j₂} := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
        rcases hx₂ with rfl | rfl
        · exact (hnone x hx₁).1 rfl
        · exact (hnone x hx₁).2 rfl
      have hcard : ({i₁, j₁} ∪ {i₂, j₂} : Finset (Fin 3)).card ≤ 3 := by
        simpa [Fintype.card_fin] using Finset.card_le_univ ({i₁, j₁} ∪ {i₂, j₂})
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hij₁,
        Finset.card_pair hij₂] at hcard
      omega
    obtain ⟨x, hx₁, hx₂⟩ := hcommon
    have hgx₁ : GoodAt Φ₁.arithPoly x := by rcases hx₁ with rfl | rfl <;> assumption
    have hgx₂ : GoodAt Φ₂.arithPoly x := by rcases hx₂ with rfl | rfl <;> assumption
    have hpair : ∃ y z : Fin 3, y ≠ x ∧ z ≠ x ∧ y ≠ z := by
      fin_cases x
      · exact ⟨1, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide⟩
    obtain ⟨y, z, hyx, hzx, hyz⟩ := hpair
    have hxy_neg : Φ₂.arithPoly.coeff (mTwo x y) = - Φ₁.arithPoly.coeff (mTwo x y) :=
      eq_neg_of_add_eq_zero_right (hm2_sum x y hyx.symm)
    have hxz_neg : Φ₂.arithPoly.coeff (mTwo x z) = - Φ₁.arithPoly.coeff (mTwo x z) :=
      eq_neg_of_add_eq_zero_right (hm2_sum x z hzx.symm)
    have hx_neg : Φ₂.arithPoly.coeff (mOne x) = - Φ₁.arithPoly.coeff (mOne x) :=
      eq_neg_of_add_eq_zero_right (hm1_sum x)
    have hm3_sub : Φ₂.arithPoly.coeff mThree = 1 - Φ₁.arithPoly.coeff mThree :=
      eq_sub_of_add_eq' hm3_sum
    have hid₁ := hgx₁.2 y z hyx hzx hyz
    have hid₂ := hgx₂.2 y z hyx hzx hyz
    rw [hxy_neg, hxz_neg, hx_neg, hm3_sub, neg_mul_neg, hid₁] at hid₂
    have hmul : Φ₁.arithPoly.coeff (mOne x) * Φ₁.arithPoly.coeff mThree =
        Φ₁.arithPoly.coeff (mOne x) * (Φ₁.arithPoly.coeff mThree - 1) := by
      rw [hid₂]; ring
    have hcancel := mul_left_cancel₀ hgx₁.1 hmul
    have h10 : (1 : F) = 0 := by
      have := congrArg (fun t : F => Φ₁.arithPoly.coeff mThree - t) hcancel
      simp at this
    exact one_ne_zero h10

end Arithmetic

end Cslib.Circuits
