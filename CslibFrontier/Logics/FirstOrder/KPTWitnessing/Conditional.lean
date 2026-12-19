/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Theorem
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# Conditional Single-Term Witnessing and Universal Conditional Arithmetic

This module formalizes abstract quantifier-free definition-by-cases (`HasCaseSplit`,
`HasBooleanCondBasis`), collapses finite Herbrand disjunctions into single witness terms
(`herbrand_multivar_single_term_iff`, `herbrand_single_term_iff`), and instantiates the interface
on a finite 9-symbol, 16-axiom quantifier-free universal conditional-arithmetic base theory
(`condArithLang`, `condArithTheory`, `natCondArithStructure`).

**Scope note on `condArithLang` / `condArithTheory`:** this is a finite 9-symbol, 16-axiom
quantifier-free universal conditional-arithmetic base theory—*not* Cook's `PV` (1975) or KPT's
`PV₁` (1991). It omits Cobham's poly-time function symbols, induction on notation
(open/`PIND`/`LIND`), `Σ^b_1` bounded quantifiers, and any `MultiTapeTM` / `ComputableInPolyTime`
bridge; full `PV`/`PV₁` and `Σ^b_1` witnessing remain open.

## Main definitions

- `Cslib.Logic.FO.HasCaseSplit`, `Cslib.Logic.FO.HasBooleanCondBasis`,
  `Cslib.Logic.FO.HasBooleanCondBasis.charTerm`,
  `Cslib.Logic.FO.HasBooleanCondBasis.toHasCaseSplit`: abstract conditional definition-by-cases
  interfaces for collapsing Herbrand disjunctions into single terms.
- `Cslib.Logic.FO.CondArithFunc`, `Cslib.Logic.FO.CondArithRel`,
  `Cslib.Logic.FO.condArithLang`, `Cslib.Logic.FO.condArithTheory`,
  `Cslib.Logic.FO.natCondArithStructure`, `Cslib.Logic.FO.condArithHasBooleanCondBasis`:
  finite 9-symbol, 16-axiom quantifier-free universal conditional-arithmetic base theory and its
  standard natural-number model.

## Main results

- `Cslib.Logic.FO.HasBooleanCondBasis.realize_charTerm`,
  `Cslib.Logic.FO.herbrand_multivar_single_term_iff`, `Cslib.Logic.FO.herbrand_single_term_iff`:
  abstract conditional single-term witnessing theorems.
- `Cslib.Logic.FO.isUniversal_condArithTheory`,
  `Cslib.Logic.FO.natCondArithStructure_models_condArithTheory`,
  `Cslib.Logic.FO.condArith_multivar_single_term_witnessing_iff`,
  `Cslib.Logic.FO.condArith_single_term_witnessing_iff`: concrete conditional-arithmetic
  single-term witnessing theorems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Logic.FO

open FirstOrder Language

/-! ### Part A: Abstract Conditional Case-Splitting (`HasCaseSplit`, `HasBooleanCondBasis`) -/

/-- A theory `T` admits quantifier-free definition-by-cases (`if ψ then t₁ else t₂`) if for every
quantifier-free formula `ψ` and terms `t₁, t₂` there is a term agreeing with `t₁` where `ψ` holds
and with `t₂` where `ψ` fails across all models of `T`. -/
structure HasCaseSplit (L : Language.{0, 0}) (T : L.Theory) where
  /-- Conditional term selecting `t₁` when `ψ` holds and `t₂` otherwise. -/
  condTerm : ∀ {α : Type} (ψ : L.Formula α), ψ.IsQF → L.Term α → L.Term α → L.Term α
  /-- Realization of `condTerm` on the true branch. -/
  realize_condTerm_pos : ∀ {α : Type} (ψ : L.Formula α) (hψ : ψ.IsQF)
    (t₁ t₂ : L.Term α) (M : T.ModelType.{0, 0, 0}) (v : α → M),
    ψ.Realize v → (condTerm ψ hψ t₁ t₂).realize v = t₁.realize v
  /-- Realization of `condTerm` on the false branch. -/
  realize_condTerm_neg : ∀ {α : Type} (ψ : L.Formula α) (hψ : ψ.IsQF)
    (t₁ t₂ : L.Term α) (M : T.ModelType.{0, 0, 0}) (v : α → M),
    ¬ ψ.Realize v → (condTerm ψ hψ t₁ t₂).realize v = t₂.realize v

/-- Algebraic basis for building quantifier-free characteristic terms and `HasCaseSplit`:
distinct closed terms `0 ≠ 1`, a ternary conditional `cond(c, a, b)`, and characteristic terms
for equality and every atomic relation symbol (instantiated by `condArithTheory` below). -/
structure HasBooleanCondBasis (L : Language.{0, 0}) (T : L.Theory) where
  /-- Closed term representing Boolean `false` (`0`). -/
  zeroTerm : L.Term Empty
  /-- Closed term representing Boolean `true` (`1`). -/
  oneTerm : L.Term Empty
  /-- `0 ≠ 1` in every model of `T`. -/
  one_ne_zero : ∀ (M : T.ModelType.{0, 0, 0}),
    oneTerm.realize (Empty.elim : Empty → M) ≠ zeroTerm.realize (Empty.elim : Empty → M)
  /-- Ternary conditional term builder `cond(c, a, b)`. -/
  condOp : ∀ {α : Type}, L.Term α → L.Term α → L.Term α → L.Term α
  /-- `cond(c, a, b) = b` when `c = 0`. -/
  realize_condOp_zero : ∀ {α : Type} (c a b : L.Term α) (M : T.ModelType.{0, 0, 0}) (v : α → M),
    c.realize v = zeroTerm.realize (Empty.elim : Empty → M) →
    (condOp c a b).realize v = b.realize v
  /-- `cond(c, a, b) = a` when `c ≠ 0`. -/
  realize_condOp_ne_zero : ∀ {α : Type} (c a b : L.Term α) (M : T.ModelType.{0, 0, 0}) (v : α → M),
    c.realize v ≠ zeroTerm.realize (Empty.elim : Empty → M) →
    (condOp c a b).realize v = a.realize v
  /-- Characteristic term for equality `t₁ = t₂`. -/
  eqChar : ∀ {α : Type}, L.Term α → L.Term α → L.Term α
  /-- Correctness of `eqChar`: nonzero iff `t₁ = t₂`. -/
  realize_eqChar_ne_zero : ∀ {α : Type} (t₁ t₂ : L.Term α) (M : T.ModelType.{0, 0, 0}) (v : α → M),
    (eqChar t₁ t₂).realize v ≠ zeroTerm.realize (Empty.elim : Empty → M) ↔
      t₁.realize v = t₂.realize v
  /-- Characteristic term for each atomic relation `R(ts)`. -/
  relChar : ∀ {α : Type} {l : ℕ}, L.Relations l → (Fin l → L.Term α) → L.Term α
  /-- Correctness of `relChar`: nonzero iff `R(ts)` holds. -/
  realize_relChar_ne_zero : ∀ {α : Type} {l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term α)
    (M : T.ModelType.{0, 0, 0}) (v : α → M),
    (relChar R ts).realize v ≠ zeroTerm.realize (Empty.elim : Empty → M) ↔
      Structure.RelMap R (fun i => (ts i).realize v)

private lemma realize_relabel_stripFin0 {L : Language.{0, 0}} {α M : Type} [L.Structure M]
    (t : L.Term (α ⊕ Fin 0)) (v : α → M) :
    (t.relabel (Sum.elim id Fin.elim0)).realize v = t.realize (Sum.elim v Fin.elim0) := by
  rw [Term.realize_relabel]
  congr 1
  funext x
  rcases x with a | i
  · rfl
  · exact Fin.elim0 i

/-- Computable characteristic term of a quantifier-free formula `ψ` built from a
`HasBooleanCondBasis`. -/
@[expose] def HasBooleanCondBasis.charTerm {L : Language.{0, 0}} {T : L.Theory}
    (B : HasBooleanCondBasis L T) {α : Type} :
    (ψ : L.Formula α) → ψ.IsQF → L.Term α
  | .falsum, _ => B.zeroTerm.relabel Empty.elim
  | .equal t₁ t₂, _ =>
      B.eqChar (t₁.relabel (Sum.elim id Fin.elim0)) (t₂.relabel (Sum.elim id Fin.elim0))
  | .rel R ts, _ => B.relChar R (fun i => (ts i).relabel (Sum.elim id Fin.elim0))
  | .imp ψ₁ ψ₂, h =>
      have h₁ : ψ₁.IsQF := by
        cases h with
        | of_isAtomic hAt => cases hAt
        | imp h1 _ => exact h1
      have h₂ : ψ₂.IsQF := by
        cases h with
        | of_isAtomic hAt => cases hAt
        | imp _ h2 => exact h2
      B.condOp (B.charTerm ψ₁ h₁) (B.charTerm ψ₂ h₂) (B.oneTerm.relabel Empty.elim)
  | .all _, h => by
      exfalso
      cases h with
      | of_isAtomic hAt => cases hAt

/-- Soundness of `HasBooleanCondBasis.charTerm`: `B.charTerm ψ hψ` evaluates to a nonzero value iff
`ψ` holds in every model of `T`. -/
theorem HasBooleanCondBasis.realize_charTerm {L : Language.{0, 0}} {T : L.Theory}
    (B : HasBooleanCondBasis L T) {α : Type} :
    ∀ (ψ : L.Formula α) (hψ : ψ.IsQF) (M : T.ModelType.{0, 0, 0}) (v : α → M),
      (B.charTerm ψ hψ).realize v ≠ B.zeroTerm.realize (Empty.elim : Empty → M) ↔
        ψ.Realize v
  | .falsum, _, M, v => by
      simp only [HasBooleanCondBasis.charTerm, Term.realize_relabel,
        Subsingleton.elim (v ∘ Empty.elim) Empty.elim]
      exact ⟨fun h => absurd rfl h, False.elim⟩
  | .equal t₁ t₂, _, M, v => by
      simp only [HasBooleanCondBasis.charTerm, B.realize_eqChar_ne_zero, realize_relabel_stripFin0]
      rfl
  | .rel R ts, _, M, v => by
      simp only [HasBooleanCondBasis.charTerm, B.realize_relChar_ne_zero, realize_relabel_stripFin0]
      rfl
  | .imp ψ₁ ψ₂, hψ, M, v => by
      have h₁ : ψ₁.IsQF := by
        cases hψ with
        | of_isAtomic hAt => cases hAt
        | imp h1 _ => exact h1
      have h₂ : ψ₂.IsQF := by
        cases hψ with
        | of_isAtomic hAt => cases hAt
        | imp _ h2 => exact h2
      simp only [HasBooleanCondBasis.charTerm]
      have h1iff := B.realize_charTerm ψ₁ h₁ M v
      have h2iff := B.realize_charTerm ψ₂ h₂ M v
      by_cases hc :
          (B.charTerm ψ₁ h₁).realize v = B.zeroTerm.realize (Empty.elim : Empty → M)
      · rw [B.realize_condOp_zero _ _ _ M v hc, Term.realize_relabel,
          Subsingleton.elim (v ∘ Empty.elim) Empty.elim]
        exact ⟨fun _ hψ1 => absurd hc (h1iff.mpr hψ1), fun _ => B.one_ne_zero M⟩
      · rw [B.realize_condOp_ne_zero _ _ _ M v hc, h2iff]
        exact ⟨fun hψ2 _ => hψ2, fun himp => himp (h1iff.mp hc)⟩
  | .all _, hψ, _, _ => by
      exfalso
      cases hψ with
      | of_isAtomic hAt => cases hAt

/-- Any theory with a `HasBooleanCondBasis` (`0 ≠ 1`, `cond`, `eqChar`, `relChar`) admits full
quantifier-free definition-by-cases (`HasCaseSplit`). -/
@[expose] def HasBooleanCondBasis.toHasCaseSplit {L : Language.{0, 0}} {T : L.Theory}
    (B : HasBooleanCondBasis L T) : HasCaseSplit L T where
  condTerm ψ hψ t₁ t₂ := B.condOp (B.charTerm ψ hψ) t₁ t₂
  realize_condTerm_pos ψ hψ t₁ t₂ M v hpos :=
    B.realize_condOp_ne_zero _ t₁ t₂ M v ((B.realize_charTerm ψ hψ M v).mpr hpos)
  realize_condTerm_neg ψ hψ t₁ t₂ M v hneg :=
    B.realize_condOp_zero _ t₁ t₂ M v
      (Classical.byContradiction fun hne => hneg ((B.realize_charTerm ψ hψ M v).mp hne))

private lemma realize_subst_sumElim {L : Language.{0, 0}} {α β M : Type} [L.Structure M]
    (φ : L.Formula (α ⊕ β)) (t : β → L.Term α) (x : α → M) :
    Formula.Realize (φ.subst (Sum.elim Term.var t)) x ↔
      φ.Realize (Sum.elim x (fun b => (t b).realize x)) := by
  fo_simp
  refine iff_of_eq (congrArg φ.Realize ?_)
  funext a
  rcases a with a0 | b <;> rfl

private def foldCaseTerms {L : Language.{0, 0}} {T : L.Theory} (H : HasCaseSplit L T)
    {α β : Type} (φ : L.Formula (α ⊕ β)) (hφ : φ.IsQF) :
    ∀ (m : ℕ), (Fin (m + 1) → β → L.Term α) → β → L.Term α
  | 0, f => f 0
  | m + 1, f =>
      let ψm : L.Formula α := φ.subst (Sum.elim Term.var (f 0))
      let hψm : ψm.IsQF := isQF_subst hφ _
      fun b => H.condTerm ψm hψm (f 0 b) (foldCaseTerms H φ hφ m (fun j => f j.succ) b)

private lemma realize_foldCaseTerms {L : Language.{0, 0}} {T : L.Theory} (H : HasCaseSplit L T)
    {α β : Type} (φ : L.Formula (α ⊕ β)) (hφ : φ.IsQF) :
    ∀ (m : ℕ) (f : Fin (m + 1) → β → L.Term α) (M : T.ModelType.{0, 0, 0}) (x : α → M),
      (∃ i : Fin (m + 1), φ.Realize (Sum.elim x (fun b => (f i b).realize x))) →
      φ.Realize (Sum.elim x (fun b => (foldCaseTerms H φ hφ m f b).realize x))
  | 0, f, _, x, ⟨i, hi⟩ => by
      obtain rfl : i = 0 := Fin.ext (by omega)
      exact hi
  | m + 1, f, M, x, ⟨i, hi⟩ => by
      let ψm : L.Formula α := φ.subst (Sum.elim Term.var (f 0))
      have hψm : ψm.IsQF := isQF_subst hφ _
      have hψm_iff : ψm.Realize x ↔ φ.Realize (Sum.elim x (fun b => (f 0 b).realize x)) :=
        realize_subst_sumElim φ (f 0) x
      by_cases h0 : ψm.Realize x
      · have heq : (fun b : β => (foldCaseTerms H φ hφ (m + 1) f b).realize x) =
            (fun b : β => (f 0 b).realize x) :=
          funext fun b => H.realize_condTerm_pos ψm hψm (f 0 b) _ M x h0
        rw [heq]
        exact hψm_iff.mp h0
      · have heq : (fun b : β => (foldCaseTerms H φ hφ (m + 1) f b).realize x) =
            (fun b : β => (foldCaseTerms H φ hφ m (fun j => f j.succ) b).realize x) :=
          funext fun b => H.realize_condTerm_neg ψm hψm (f 0 b) _ M x h0
        rw [heq]
        refine realize_foldCaseTerms H φ hφ m (fun j => f j.succ) M x ?_
        exact Fin.cases (fun hzero => absurd (hψm_iff.mpr hzero) h0) (fun j hj => ⟨j, hj⟩) i hi

private lemma collapse_herbrand_disj
    {L : Language.{0, 0}} {T : L.Theory} (H : HasCaseSplit L T)
    {α β : Type} (φ : L.Formula (α ⊕ β)) (hφ : φ.IsQF) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (ts : Fin k → β → L.Term α),
      (∀ (M : T.ModelType.{0, 0, 0}) (x : α → M),
        ∃ i : Fin k, φ.Realize (Sum.elim x (fun b => (ts i b).realize x))) →
      ∃ t : β → L.Term α,
        ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M),
          φ.Realize (Sum.elim x (fun b => (t b).realize x))
  | 0, hk, _, _ => absurd hk (by omega)
  | m + 1, _, ts, hDisj =>
      ⟨foldCaseTerms H φ hφ m ts,
        fun M x => realize_foldCaseTerms H φ hφ m ts M x (hDisj M x)⟩

/-- **Multi-Variable Single-Term Witnessing**: in any universal theory `T` admitting
quantifier-free definition-by-cases (`HasCaseSplit L T`), a provable `∀ x ∃ y, φ(x, y)` formula
(with `φ.IsQF`) is witnessed by a single term tuple `t : β → L.Term α`. -/
theorem herbrand_multivar_single_term_iff
    (L : Language.{0, 0}) {α β : Type} [Finite α] [Finite β]
    (hTerm : Nonempty (L.Term α))
    (T : L.Theory) [T.IsUniversal] (H : HasCaseSplit L T)
    (φ : L.Formula (α ⊕ β)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T (closeAll α (Formula.iExs β φ)) ↔
      ∃ t : β → L.Term α,
        Theory.ModelsBoundedFormula.{0, 0, 0} T
          (closeAll α (φ.subst (Sum.elim Term.var t))) := by
  constructor
  · intro hAll
    rcases (herbrand_multivar_iff L hTerm T φ hφ).mp hAll with ⟨k, hk, ts, hDisj⟩
    have hSem : ∀ (M : T.ModelType.{0, 0, 0}) (x : α → M),
        ∃ i : Fin k, φ.Realize (Sum.elim x (fun b => (ts i b).realize x)) := fun M =>
      (realize_mvHerbrandDisjunction φ ts).mp ((Theory.models_sentence_iff (T := T)).mp hDisj M)
    rcases collapse_herbrand_disj H φ hφ k hk ts hSem with ⟨t, ht⟩
    refine ⟨t, (Theory.models_sentence_iff (T := T)).mpr fun M => ?_⟩
    rw [realize_closeAll]
    intro x
    rw [realize_subst_sumElim]
    exact ht M x
  · rintro ⟨t, ht⟩
    simp only [Theory.models_sentence_iff] at ht ⊢
    intro M
    rw [realize_closeAll]
    intro x
    rw [Formula.realize_iExs]
    exact ⟨fun b => (t b).realize x,
      (realize_subst_sumElim φ t x).mp ((realize_closeAll α _).mp (ht M) x)⟩

/-- **Single-Variable Single-Term Witnessing**: specialization of
`herbrand_multivar_single_term_iff` to `∀ x ∃ y, φ(x, y)`. -/
theorem herbrand_single_term_iff
    (L : Language.{0, 0}) (T : L.Theory) [T.IsUniversal] (H : HasCaseSplit L T)
    (φ : L.Formula (Unit ⊕ Unit)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T (closeAll Unit (Formula.iExs Unit φ)) ↔
      ∃ t : L.Term Unit,
        Theory.ModelsBoundedFormula.{0, 0, 0} T
          (closeAll Unit (φ.subst (Sum.elim (fun _ => Term.var ()) (fun _ => t)))) := by
  rw [herbrand_multivar_single_term_iff L ⟨Term.var ()⟩ T H φ hφ]
  have heq (f : Unit → L.Term Unit) :
      (Sum.elim Term.var f : Unit ⊕ Unit → L.Term Unit) =
        Sum.elim (fun _ => Term.var ()) (fun _ => f ()) := by
    funext a
    rcases a with ⟨⟩ | ⟨⟩ <;> rfl
  exact ⟨fun ⟨f, hf⟩ => ⟨f (), heq f ▸ hf⟩, fun ⟨t, ht⟩ => ⟨fun _ => t, (heq fun _ => t).symm ▸ ht⟩⟩

/-! ### Part B: Concrete Finite Universal Conditional-Arithmetic Base Theory

The language `condArithLang` and universal theory `condArithTheory` below form a finite 9-symbol,
16-axiom quantifier-free universal conditional-arithmetic base theory modeled by `ℕ`
(`natCondArithStructure`). This is *not* Cook's `PV` (1975) or KPT's `PV₁` (1991): it omits
Cobham's polynomial-time function symbols, induction on notation (open/`PIND`/`LIND`), `Σ^b_1`
bounded quantifiers, and any `MultiTapeTM` / `ComputableInPolyTime` bridge. Full `PV`/`PV₁` and
`Σ^b_1` witnessing remain open. -/

/-- Function symbols for the finite 9-symbol conditional-arithmetic language `condArithLang`. -/
inductive CondArithFunc : ℕ → Type
  /-- Constant symbol `0`. -/
  | zero : CondArithFunc 0
  /-- Constant symbol `1`. -/
  | one : CondArithFunc 0
  /-- Unary successor function `S(x)`. -/
  | succ : CondArithFunc 1
  /-- Binary addition `x + y`. -/
  | add : CondArithFunc 2
  /-- Binary multiplication `x * y`. -/
  | mul : CondArithFunc 2
  /-- Binary truncated subtraction `x ∸ y`. -/
  | sub : CondArithFunc 2
  /-- Binary equality test (`1` if `x = y`, else `0`). -/
  | eqTest : CondArithFunc 2
  /-- Binary order test (`1` if `x ≤ y`, else `0`). -/
  | leTest : CondArithFunc 2
  /-- Ternary conditional (`b` if `c = 0`, else `a`). -/
  | cond : CondArithFunc 3

/-- Relation symbols for the finite conditional-arithmetic language `condArithLang`. -/
inductive CondArithRel : ℕ → Type
  /-- Binary order relation `x ≤ y`. -/
  | le : CondArithRel 2

/-- First-order language for the finite 9-symbol conditional-arithmetic base theory
`condArithTheory` (not Cook's `PV` / KPT's `PV₁`). -/
@[expose] def condArithLang : Language.{0, 0} where
  Functions := CondArithFunc
  Relations := CondArithRel

/-- Constant term `0` in `condArithLang`. -/
@[expose] def condArithZero {α : Type} : condArithLang.Term α :=
  Term.func CondArithFunc.zero Fin.elim0

/-- Constant term `1` in `condArithLang`. -/
@[expose] def condArithOne {α : Type} : condArithLang.Term α :=
  Term.func CondArithFunc.one Fin.elim0

/-- Successor term `S(t)` in `condArithLang`. -/
@[expose] def condArithSucc {α : Type} (t : condArithLang.Term α) : condArithLang.Term α :=
  Term.func CondArithFunc.succ ![t]

/-- Addition term `t₁ + t₂` in `condArithLang`. -/
@[expose] def condArithAdd {α : Type} (t₁ t₂ : condArithLang.Term α) : condArithLang.Term α :=
  Term.func CondArithFunc.add ![t₁, t₂]

/-- Multiplication term `t₁ * t₂` in `condArithLang`. -/
@[expose] def condArithMul {α : Type} (t₁ t₂ : condArithLang.Term α) : condArithLang.Term α :=
  Term.func CondArithFunc.mul ![t₁, t₂]

/-- Truncated subtraction term `t₁ ∸ t₂` in `condArithLang`. -/
@[expose] def condArithSub {α : Type} (t₁ t₂ : condArithLang.Term α) : condArithLang.Term α :=
  Term.func CondArithFunc.sub ![t₁, t₂]

/-- Equality-test term `eqTest(t₁, t₂)` in `condArithLang`. -/
@[expose] def condArithEqTest {α : Type} (t₁ t₂ : condArithLang.Term α) : condArithLang.Term α :=
  Term.func CondArithFunc.eqTest ![t₁, t₂]

/-- Order-test term `leTest(t₁, t₂)` in `condArithLang`. -/
@[expose] def condArithLeTest {α : Type} (t₁ t₂ : condArithLang.Term α) : condArithLang.Term α :=
  Term.func CondArithFunc.leTest ![t₁, t₂]

/-- Conditional term `cond(c, a, b)` in `condArithLang` (`b` when `c = 0`, else `a`). -/
@[expose] def condArithCond {α : Type} (c a b : condArithLang.Term α) : condArithLang.Term α :=
  Term.func CondArithFunc.cond ![c, a, b]

/-- Atomic order formula `t₁ ≤ t₂` in `condArithLang`. -/
@[expose] def condArithLe {α : Type} (t₁ t₂ : condArithLang.Term α) : condArithLang.Formula α :=
  Relations.formula CondArithRel.le ![t₁, t₂]

/-- Finite 16-axiom quantifier-free universal conditional-arithmetic base theory axiomatizing
`0 ≠ 1`, `cond`, `eqTest`, `leTest`, primitive-recursive `+`, `*`, `∸`, and `x ≤ y ↔ x ∸ y = 0`.
This is a finite conditional-arithmetic fragment, not Cook's `PV` or KPT's `PV₁` (it omits Cobham
poly-time symbols, induction on notation, `Σ^b_1` bounded quantifiers, and any `MultiTapeTM`
bridge). -/
@[expose] noncomputable def condArithTheory : condArithLang.Theory :=
  let v1 : condArithLang.Term (Fin 1) := Term.var 0
  let v20 : condArithLang.Term (Fin 2) := Term.var 0
  let v21 : condArithLang.Term (Fin 2) := Term.var 1
  let v30 : condArithLang.Term (Fin 3) := Term.var 0
  let v31 : condArithLang.Term (Fin 3) := Term.var 1
  let v32 : condArithLang.Term (Fin 3) := Term.var 2
  { closeAll Empty (BoundedFormula.not (Term.equal condArithZero condArithOne)),
    closeAll (Fin 3)
      (BoundedFormula.imp (Term.equal v30 condArithZero)
        (Term.equal (condArithCond v30 v31 v32) v32)),
    closeAll (Fin 3)
      (BoundedFormula.imp (BoundedFormula.not (Term.equal v30 condArithZero))
        (Term.equal (condArithCond v30 v31 v32) v31)),
    closeAll (Fin 2)
      (BoundedFormula.imp (Term.equal v20 v21)
        (Term.equal (condArithEqTest v20 v21) condArithOne)),
    closeAll (Fin 2)
      (BoundedFormula.imp (BoundedFormula.not (Term.equal v20 v21))
        (Term.equal (condArithEqTest v20 v21) condArithZero)),
    closeAll (Fin 2)
      (BoundedFormula.imp (condArithLe v20 v21)
        (Term.equal (condArithLeTest v20 v21) condArithOne)),
    closeAll (Fin 2)
      (BoundedFormula.imp (BoundedFormula.not (condArithLe v20 v21))
        (Term.equal (condArithLeTest v20 v21) condArithZero)),
    closeAll (Fin 1) (Term.equal (condArithAdd v1 condArithZero) v1),
    closeAll (Fin 2)
      (Term.equal (condArithAdd v20 (condArithSucc v21))
        (condArithSucc (condArithAdd v20 v21))),
    closeAll (Fin 1) (Term.equal (condArithMul v1 condArithZero) condArithZero),
    closeAll (Fin 2)
      (Term.equal (condArithMul v20 (condArithSucc v21))
        (condArithAdd (condArithMul v20 v21) v20)),
    closeAll (Fin 1) (Term.equal (condArithSub v1 condArithZero) v1),
    closeAll (Fin 1) (Term.equal (condArithSub condArithZero v1) condArithZero),
    closeAll (Fin 2)
      (Term.equal (condArithSub (condArithSucc v20) (condArithSucc v21))
        (condArithSub v20 v21)),
    closeAll (Fin 2)
      (BoundedFormula.imp (condArithLe v20 v21)
        (Term.equal (condArithSub v20 v21) condArithZero)),
    closeAll (Fin 2)
      (BoundedFormula.imp (Term.equal (condArithSub v20 v21) condArithZero)
        (condArithLe v20 v21)) }

/-- Standard arithmetic interpretation of `condArithLang` on `ℕ`. -/
@[expose, instance_reducible] def natCondArithStructure : condArithLang.Structure ℕ where
  funMap
    | CondArithFunc.zero, _ => 0
    | CondArithFunc.one, _ => 1
    | CondArithFunc.succ, v => v 0 + 1
    | CondArithFunc.add, v => v 0 + v 1
    | CondArithFunc.mul, v => v 0 * v 1
    | CondArithFunc.sub, v => v 0 - v 1
    | CondArithFunc.eqTest, v => if v 0 = v 1 then 1 else 0
    | CondArithFunc.leTest, v => if v 0 ≤ v 1 then 1 else 0
    | CondArithFunc.cond, v => if v 0 = 0 then v 2 else v 1
  RelMap
    | CondArithRel.le, v => v 0 ≤ v 1

/-- Realization of `condArithZero` in any `condArithLang`-structure is independent of the variable
assignment. -/
@[fo_realize]
theorem realize_condArithZero {M : Type*} [condArithLang.Structure M] {α : Type} (v : α → M) :
    (condArithZero : condArithLang.Term α).realize v =
      Structure.funMap (L := condArithLang) CondArithFunc.zero Fin.elim0 :=
  congrArg (Structure.funMap (L := condArithLang) CondArithFunc.zero) (Subsingleton.elim _ _)

/-- Realization of `condArithOne` in any `condArithLang`-structure is independent of the variable
assignment. -/
@[fo_realize]
theorem realize_condArithOne {M : Type*} [condArithLang.Structure M] {α : Type} (v : α → M) :
    (condArithOne : condArithLang.Term α).realize v =
      Structure.funMap (L := condArithLang) CondArithFunc.one Fin.elim0 :=
  congrArg (Structure.funMap (L := condArithLang) CondArithFunc.one) (Subsingleton.elim _ _)

/-- Realization of `condArithCond c a b` in any `condArithLang`-structure. -/
@[fo_realize]
theorem realize_condArithCond {M : Type*} [condArithLang.Structure M] {α : Type} (v : α → M)
    (c a b : condArithLang.Term α) :
    (condArithCond c a b).realize v =
      Structure.funMap (L := condArithLang) CondArithFunc.cond
        ![c.realize v, a.realize v, b.realize v] := by
  refine congrArg (Structure.funMap (L := condArithLang) CondArithFunc.cond) ?_
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

/-- Realization of `condArithEqTest t₁ t₂` in any `condArithLang`-structure. -/
@[fo_realize]
theorem realize_condArithEqTest {M : Type*} [condArithLang.Structure M] {α : Type} (v : α → M)
    (t₁ t₂ : condArithLang.Term α) :
    (condArithEqTest t₁ t₂).realize v =
      Structure.funMap (L := condArithLang) CondArithFunc.eqTest
        ![t₁.realize v, t₂.realize v] := by
  refine congrArg (Structure.funMap (L := condArithLang) CondArithFunc.eqTest) ?_
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ => rfl

/-- Realization of `condArithLeTest t₁ t₂` in any `condArithLang`-structure. -/
@[fo_realize]
theorem realize_condArithLeTest {M : Type*} [condArithLang.Structure M] {α : Type} (v : α → M)
    (t₁ t₂ : condArithLang.Term α) :
    (condArithLeTest t₁ t₂).realize v =
      Structure.funMap (L := condArithLang) CondArithFunc.leTest
        ![t₁.realize v, t₂.realize v] := by
  refine congrArg (Structure.funMap (L := condArithLang) CondArithFunc.leTest) ?_
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ => rfl

/-- Realization of `condArithLe t₁ t₂` in any `condArithLang`-structure. -/
@[fo_realize]
theorem realize_condArithLe {M : Type*} [condArithLang.Structure M] {α : Type} (v : α → M)
    (t₁ t₂ : condArithLang.Term α) :
    (condArithLe t₁ t₂).Realize v ↔
      Structure.RelMap (L := condArithLang) CondArithRel.le ![t₁.realize v, t₂.realize v] := by
  have h0 : (condArithLe t₁ t₂).Realize v ↔
      Structure.RelMap (L := condArithLang) CondArithRel.le
        (fun i => Term.realize v (![t₁, t₂] i)) :=
    Formula.realize_rel (L := condArithLang) (R := (CondArithRel.le : condArithLang.Relations 2))
  refine h0.trans (iff_of_eq (congrArg (Structure.RelMap (L := condArithLang) CondArithRel.le) ?_))
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ => rfl

/-- `condArithTheory` is a universal first-order theory. -/
theorem isUniversal_condArithTheory : condArithTheory.IsUniversal :=
  ⟨by
    intro ψ hψ
    have hEqQF : ∀ {α : Type} (t₁ t₂ : condArithLang.Term α), (Term.equal t₁ t₂).IsQF :=
      fun _ _ => (BoundedFormula.IsAtomic.equal _ _).isQF
    have hLeQF : ∀ {α : Type} (t₁ t₂ : condArithLang.Term α), (condArithLe t₁ t₂).IsQF :=
      fun _ _ => (BoundedFormula.IsAtomic.rel _ _).isQF
    simp only [condArithTheory, Set.mem_insert_iff, Set.mem_singleton_iff] at hψ
    rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
      refine isUniversal_closeAll _ ?_
    · exact (hEqQF _ _).not
    · exact (hEqQF _ _).imp (hEqQF _ _)
    · exact (hEqQF _ _).not.imp (hEqQF _ _)
    · exact (hEqQF _ _).imp (hEqQF _ _)
    · exact (hEqQF _ _).not.imp (hEqQF _ _)
    · exact (hLeQF _ _).imp (hEqQF _ _)
    · exact (hLeQF _ _).not.imp (hEqQF _ _)
    · exact hEqQF _ _
    · exact hEqQF _ _
    · exact hEqQF _ _
    · exact hEqQF _ _
    · exact hEqQF _ _
    · exact hEqQF _ _
    · exact hEqQF _ _
    · exact (hLeQF _ _).imp (hEqQF _ _)
    · exact (hEqQF _ _).imp (hLeQF _ _)⟩

/-- The standard arithmetic structure `natCondArithStructure` on `ℕ` models `condArithTheory`. -/
theorem natCondArithStructure_models_condArithTheory :
    @Theory.Model condArithLang ℕ natCondArithStructure condArithTheory := by
  let _ : condArithLang.Structure ℕ := natCondArithStructure
  rw [Theory.model_iff]
  intro ψ hψ
  simp only [condArithTheory, Set.mem_insert_iff, Set.mem_singleton_iff] at hψ
  rcases hψ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;>
    fo_simp [Structure.funMap, Structure.RelMap, natCondArithStructure]
  · decide
  · exact fun v h => by simp only [h, ↓reduceIte]
  · exact fun v h => by simp only [h, ↓reduceIte]
  · exact fun v h => by simp only [h, ↓reduceIte]
  · exact fun v h => by simp only [h, ↓reduceIte]
  · exact fun v h => by simp only [h, ↓reduceIte]
  · exact fun v h => by simp only [h, ↓reduceIte]
  · exact fun v => Nat.add_zero (v 0)
  · exact fun v => Nat.add_succ (v 0) (v 1)
  · exact fun v => Nat.mul_zero (v 0)
  · exact fun v => Nat.mul_succ (v 0) (v 1)
  · exact fun v => Nat.sub_zero (v 0)
  · exact fun v => Nat.zero_sub (v 0)
  · exact fun v => Nat.succ_sub_succ (v 0) (v 1)
  · exact fun v => Nat.sub_eq_zero_of_le
  · exact fun v => Nat.le_of_sub_eq_zero

/-- Any extension `T ⊇ condArithTheory` inherits a canonical `HasBooleanCondBasis` from the
`condArithTheory` axioms for `0 ≠ 1`, `cond`, `eqTest`, and `leTest`. -/
@[expose] def condArithHasBooleanCondBasis (T : condArithLang.Theory)
    (hsub : condArithTheory ⊆ T) :
    HasBooleanCondBasis condArithLang T where
  zeroTerm := condArithZero
  oneTerm := condArithOne
  one_ne_zero M := by
    have hax := (Theory.model_iff T).mp M.is_model _ (hsub (.inl rfl))
    fo_simp at hax ⊢
    exact Ne.symm hax
  condOp := condArithCond
  realize_condOp_zero c a b M v hc := by
    have hax := (Theory.model_iff T).mp M.is_model _ (hsub (.inr (.inl rfl)))
    fo_simp [Matrix.cons_val_two] at hax hc ⊢
    exact hax ![c.realize v, a.realize v, b.realize v] hc
  realize_condOp_ne_zero c a b M v hc := by
    have hax := (Theory.model_iff T).mp M.is_model _ (hsub (.inr (.inr (.inl rfl))))
    fo_simp [Matrix.cons_val_two] at hax hc ⊢
    exact hax ![c.realize v, a.realize v, b.realize v] hc
  eqChar := condArithEqTest
  realize_eqChar_ne_zero t₁ t₂ M v := by
    have hmod := (Theory.model_iff T).mp M.is_model
    have h01 := hmod _ (hsub (.inl rfl))
    have hpos := (realize_closeAll (Fin 2) _).mp
      (hmod _ (hsub (.inr (.inr (.inr (.inl rfl)))))) ![t₁.realize v, t₂.realize v]
    have hneg := (realize_closeAll (Fin 2) _).mp
      (hmod _ (hsub (.inr (.inr (.inr (.inr (.inl rfl))))))) ![t₁.realize v, t₂.realize v]
    fo_simp at h01 hpos hneg ⊢
    exact ⟨fun hne => Classical.byContradiction fun h => hne (hneg h),
      fun heq => (hpos heq).symm ▸ Ne.symm h01⟩
  relChar {_} {l} R ts :=
    match l, R, ts with
    | 2, CondArithRel.le, ts => condArithLeTest (ts 0) (ts 1)
  realize_relChar_ne_zero {_} {l} R ts M v := by
    cases R with
    | le =>
      have hmod := (Theory.model_iff T).mp M.is_model
      have h01 := hmod _ (hsub (.inl rfl))
      have hpos := (realize_closeAll (Fin 2) _).mp
        (hmod _ (hsub (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
        ![(ts 0).realize v, (ts 1).realize v]
      have hneg := (realize_closeAll (Fin 2) _).mp
        (hmod _ (hsub (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))))
        ![(ts 0).realize v, (ts 1).realize v]
      have hpair : (fun i : Fin 2 => (ts i).realize v) = ![(ts 0).realize v, (ts 1).realize v] :=
        funext fun | ⟨0, _⟩ | ⟨1, _⟩ => rfl
      rw [hpair]
      fo_simp at h01 hpos hneg ⊢
      exact ⟨fun hne => Classical.byContradiction fun h => hne (hneg h),
        fun hle => (hpos hle).symm ▸ Ne.symm h01⟩

/-- **Multi-Variable Conditional-Arithmetic Single-Term Witnessing**: over any universal extension
`T ⊇ condArithTheory`, a quantifier-free formula `φ(x, y)` satisfies `T ⊨ᵇ ∀ x ∃ y, φ(x, y)` iff
there is a single term tuple `t : β → condArithLang.Term α` witnessing `φ` in every model of `T`.
This covers the finite 9-symbol, 16-axiom quantifier-free conditional-arithmetic base theory, not
full Cook `PV` / KPT `PV₁` with Cobham poly-time symbols, induction on notation, or `Σ^b_1`
bounded quantifiers. -/
theorem condArith_multivar_single_term_witnessing_iff
    {α β : Type} [Finite α] [Finite β]
    (T : condArithLang.Theory) [T.IsUniversal] (hsub : condArithTheory ⊆ T)
    (φ : condArithLang.Formula (α ⊕ β)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T (closeAll α (Formula.iExs β φ)) ↔
      ∃ t : β → condArithLang.Term α,
        Theory.ModelsBoundedFormula.{0, 0, 0} T
          (closeAll α (φ.subst (Sum.elim Term.var t))) :=
  herbrand_multivar_single_term_iff condArithLang ⟨condArithZero⟩ T
    (condArithHasBooleanCondBasis T hsub).toHasCaseSplit φ hφ

/-- **Single-Variable Conditional-Arithmetic Single-Term Witnessing**: over any universal extension
`T ⊇ condArithTheory`, a quantifier-free formula `φ(x, y)` satisfies `T ⊨ᵇ ∀ x ∃ y, φ(x, y)` iff
there is a single `condArithLang`-term `t` witnessing `φ` in every model of `T`. This covers the
finite 9-symbol, 16-axiom quantifier-free conditional-arithmetic base theory, not full Cook `PV` /
KPT `PV₁`. -/
theorem condArith_single_term_witnessing_iff
    (T : condArithLang.Theory) [T.IsUniversal] (hsub : condArithTheory ⊆ T)
    (φ : condArithLang.Formula (Unit ⊕ Unit)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T (closeAll Unit (Formula.iExs Unit φ)) ↔
      ∃ t : condArithLang.Term Unit,
        Theory.ModelsBoundedFormula.{0, 0, 0} T
          (closeAll Unit (φ.subst (Sum.elim (fun _ => Term.var ()) (fun _ => t)))) :=
  herbrand_single_term_iff condArithLang T (condArithHasBooleanCondBasis T hsub).toHasCaseSplit φ hφ

end Cslib.Logic.FO
