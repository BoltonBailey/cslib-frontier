/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Basic.Finite.Sum
public import Mathlib.ModelTheory.Complexity
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# Core Definitions and Realization Lemmas for KPT Witnessing and Herbrand Disjunctions

This module defines the multi-variable and single-variable Krajíček–Pudlák–Takeuti (KPT)
substitutions and Herbrand disjunction sentences, along with syntactic preservation
(`isUniversal_closeAll`, `isQF_subst`) and model-theoretic realization characterizations.

## Main definitions

- `Cslib.Logic.FO.mvKptSubst`, `Cslib.Logic.FO.mvKptDisjunction`,
  `Cslib.Logic.FO.mvHerbrandDisjunction`: multi-variable KPT and Herbrand disjunction sentences.
- `Cslib.Logic.FO.kptSubst`, `Cslib.Logic.FO.kptDisjunction`,
  `Cslib.Logic.FO.herbrandDisjunction`: single-variable KPT and Herbrand disjunction sentences.

## Main results

- `Cslib.Logic.FO.isUniversal_closeAll`, `Cslib.Logic.FO.isQF_subst`: universal-closure and
  substitution preservation of syntactic classes.
- `Cslib.Logic.FO.realize_mvForallExistsForall`, `Cslib.Logic.FO.realize_mvKptDisjunction`,
  `Cslib.Logic.FO.realize_mvHerbrandDisjunction`, `Cslib.Logic.FO.realize_kptDisjunction`,
  `Cslib.Logic.FO.realize_herbrandDisjunction`: exact realization characterizations in any
  `L`-structure.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Logic.FO

open FirstOrder Language

/-- Multi-variable KPT substitution for round `i : Fin k`, mapping `(x : α, y : β, z : γ)` into
terms over `α ⊕ (Fin k × γ)`. -/
@[expose] def mvKptSubst {L : Language.{0, 0}} {α β γ : Type} {k : ℕ}
    (ts : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × γ))) (i : Fin k) :
    ((α ⊕ β) ⊕ γ) → L.Term (α ⊕ (Fin k × γ))
  | Sum.inl (Sum.inl a) => Term.var (Sum.inl a)
  | Sum.inl (Sum.inr b) =>
      Term.relabel
        (Sum.map id (fun p : Fin i.val × γ =>
          ((⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ : Fin k), p.snd)))
        (ts i b)
  | Sum.inr g => Term.var (Sum.inr (i, g))

/-- Multi-variable `k`-round KPT Herbrand disjunction sentence
`∀ (x : α → _) (z : Fin k × γ → _), ⋁_{i < k} φ(x, t_i(x, z₀, …, z_{i-1}), z_i)`. -/
@[expose] noncomputable def mvKptDisjunction {L : Language.{0, 0}} {α β γ : Type}
    [Finite α] [Finite γ]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) {k : ℕ}
    (ts : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × γ))) : L.Sentence :=
  closeAll (α ⊕ (Fin k × γ))
    (Formula.iSup fun i : Fin k => φ.subst (mvKptSubst ts i))

/-- Multi-variable Herbrand disjunction sentence `∀ (x : α → _), ⋁_{i < k} φ(x, t_i(x))`. -/
@[expose] noncomputable def mvHerbrandDisjunction {L : Language.{0, 0}} {α β : Type} [Finite α]
    (φ : L.Formula (α ⊕ β)) {k : ℕ} (ts : Fin k → β → L.Term α) : L.Sentence :=
  closeAll α (Formula.iSup fun i : Fin k => φ.subst (Sum.elim Term.var (ts i)))

/-- Single-variable KPT substitution for round `i : Fin k`, mapping
`x ↦ x`, `y ↦ t_i(x, z₀, …, z_{i-1})`, and `z ↦ z_i`. -/
@[expose] def kptSubst {L : Language.{0, 0}} {k : ℕ}
    (ts : ∀ i : Fin k, L.Term (Unit ⊕ Fin i.val)) (i : Fin k) :
    ((Unit ⊕ Unit) ⊕ Unit) → L.Term (Unit ⊕ Fin k)
  | Sum.inl (Sum.inl ()) => Term.var (Sum.inl ())
  | Sum.inl (Sum.inr ()) =>
      Term.relabel
        (Sum.map id (fun j : Fin i.val => (⟨j.val, lt_trans j.isLt i.isLt⟩ : Fin k)))
        (ts i)
  | Sum.inr () => Term.var (Sum.inr i)

/-- Single-variable `k`-round KPT Herbrand disjunction sentence
`∀ x z₀ … z_{k-1}, ⋁_{i < k} φ(x, t_i(x, z₀, …, z_{i-1}), z_i)`. -/
@[expose] noncomputable def kptDisjunction {L : Language.{0, 0}}
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) {k : ℕ}
    (ts : ∀ i : Fin k, L.Term (Unit ⊕ Fin i.val)) : L.Sentence :=
  closeAll (Unit ⊕ Fin k) (Formula.iSup fun i : Fin k => φ.subst (kptSubst ts i))

/-- Single-variable Herbrand disjunction sentence `∀ x, ⋁_{i < k} φ(x, t_i(x))`. -/
@[expose] noncomputable def herbrandDisjunction {L : Language.{0, 0}}
    (φ : L.Formula (Unit ⊕ Unit)) {k : ℕ} (ts : Fin k → L.Term Unit) : L.Sentence :=
  closeAll Unit
    (Formula.iSup fun i : Fin k =>
      φ.subst (Sum.elim (fun _ => Term.var ()) (fun _ => ts i)))

private lemma isUniversal_alls {L : Language.{0, 0}} {α : Type} :
    ∀ {n : ℕ} {φ : L.BoundedFormula α n}, φ.IsUniversal → φ.alls.IsUniversal
  | 0, _, h => h
  | _ + 1, φ, h => isUniversal_alls (φ := φ.all) h.all

/-- The universal closure `closeAll V φ` of any quantifier-free formula `φ` is a universal
sentence. -/
theorem isUniversal_closeAll {L : Language.{0, 0}} (V : Type) [Finite V]
    {φ : L.Formula V} (hφ : φ.IsQF) : (closeAll V φ).IsUniversal := by
  unfold closeAll Formula.iAlls
  exact isUniversal_alls ((hφ.relabel _).relabel _).isUniversal

/-- Term substitution preserves `BoundedFormula.IsQF`. -/
theorem isQF_subst {L : Language.{0, 0}} {α β : Type} {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (f : α → L.Term β) :
    (φ.subst f).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.IsQF.falsum
  | of_isAtomic ha =>
    cases ha with
    | equal t₁ t₂ => exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.equal _ _)
    | rel R ts => exact BoundedFormula.IsQF.of_isAtomic (BoundedFormula.IsAtomic.rel R _)
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

/-- Realization of `∀ (x : α → _) ∃ (y : β → _) ∀ (z : γ → _), φ(x, y, z)`. -/
theorem realize_mvForallExistsForall {L : Language.{0, 0}} {α β γ M : Type}
    [Finite α] [Finite β] [Finite γ] [L.Structure M]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) :
    M ⊨ closeAll α (Formula.iExs β (Formula.iAlls γ φ)) ↔
      ∀ (x : α → M), ∃ (y : β → M), ∀ (z : γ → M),
        φ.Realize (Sum.elim (Sum.elim x y) z) := by
  fo_simp

/-- Realization of `mvKptDisjunction φ ts` in any `L`-structure `M`. -/
@[fo_realize]
theorem realize_mvKptDisjunction {L : Language.{0, 0}} {α β γ M : Type}
    [Finite α] [Finite γ] [L.Structure M]
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) {k : ℕ}
    (ts : ∀ i : Fin k, β → L.Term (α ⊕ (Fin i.val × γ))) :
    M ⊨ mvKptDisjunction φ ts ↔
      ∀ (x : α → M) (zs : Fin k → γ → M), ∃ i : Fin k,
        φ.Realize (Sum.elim
          (Sum.elim x (fun b => (ts i b).realize
            (Sum.elim x (fun p => zs ⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩ p.snd))))
          (zs i)) := by
  fo_simp [mvKptDisjunction]
  have hfun (v : α ⊕ (Fin k × γ) → M) (i : Fin k) :
      (fun a => (mvKptSubst ts i a).realize v) =
        Sum.elim
          (Sum.elim (v ∘ Sum.inl) (fun b => (ts i b).realize
            (Sum.elim (v ∘ Sum.inl)
              (fun p => v (Sum.inr (⟨p.fst.val, lt_trans p.fst.isLt i.isLt⟩, p.snd))))))
          (fun g => v (Sum.inr (i, g))) := by
    funext a
    rcases a with (a0 | b) | g
    · rfl
    · simp only [mvKptSubst, Term.realize_relabel]
      congr 1
      funext p
      rcases p with a1 | ⟨j, g1⟩ <;> rfl
    · rfl
  simp only [hfun]
  exact ⟨fun h x zs => h (Sum.elim x (fun p => zs p.fst p.snd)),
    fun h v => h (v ∘ Sum.inl) (fun i g => v (Sum.inr (i, g)))⟩

/-- Realization of `mvHerbrandDisjunction φ ts` in any `L`-structure `M`. -/
@[fo_realize]
theorem realize_mvHerbrandDisjunction {L : Language.{0, 0}} {α β M : Type}
    [Finite α] [L.Structure M]
    (φ : L.Formula (α ⊕ β)) {k : ℕ} (ts : Fin k → β → L.Term α) :
    M ⊨ mvHerbrandDisjunction φ ts ↔
      ∀ (x : α → M), ∃ i : Fin k, φ.Realize (Sum.elim x (fun b => (ts i b).realize x)) := by
  fo_simp [mvHerbrandDisjunction]
  have hfun (x : α → M) (i : Fin k) :
      (fun a : α ⊕ β => (Sum.elim Term.var (ts i) a).realize x) =
        Sum.elim x (fun b => (ts i b).realize x) := by
    funext a
    rcases a with a0 | b <;> rfl
  simp only [hfun]

/-- Realization of single-variable `kptDisjunction φ ts` in any `L`-structure `M`. -/
@[fo_realize]
theorem realize_kptDisjunction {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) {k : ℕ}
    (ts : ∀ i : Fin k, L.Term (Unit ⊕ Fin i.val)) :
    M ⊨ kptDisjunction φ ts ↔
      ∀ (x : M) (zs : Fin k → M), ∃ i : Fin k,
        φ.Realize (Sum.elim
          (Sum.elim (fun _ => x)
            (fun _ => (ts i).realize
              (Sum.elim (fun _ => x) (fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩))))
          (fun _ => zs i)) := by
  fo_simp [kptDisjunction]
  have hfun (v : Unit ⊕ Fin k → M) (i : Fin k) :
      (fun a => (kptSubst ts i a).realize v) =
        Sum.elim
          (Sum.elim (fun _ => v (Sum.inl ()))
            (fun _ => (ts i).realize
              (Sum.elim (fun _ => v (Sum.inl ()))
                (fun j : Fin i.val => v (Sum.inr ⟨j.val, lt_trans j.isLt i.isLt⟩)))))
          (fun _ => v (Sum.inr i)) := by
    funext a
    rcases a with (⟨⟩ | ⟨⟩) | ⟨⟩
    · rfl
    · simp only [kptSubst, Term.realize_relabel]
      congr 1
      funext p
      rcases p with ⟨⟩ | j <;> rfl
    · rfl
  simp only [hfun]
  exact ⟨fun h x zs => h (Sum.elim (fun _ => x) zs),
    fun h v => h (v (Sum.inl ())) (fun i => v (Sum.inr i))⟩

/-- Realization of single-variable `herbrandDisjunction φ ts` in any `L`-structure `M`. -/
@[fo_realize]
theorem realize_herbrandDisjunction {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (φ : L.Formula (Unit ⊕ Unit)) {k : ℕ} (ts : Fin k → L.Term Unit) :
    M ⊨ herbrandDisjunction φ ts ↔
      ∀ x : M, ∃ i : Fin k,
        φ.Realize (Sum.elim (fun _ => x) (fun _ => (ts i).realize (fun _ => x))) := by
  fo_simp [herbrandDisjunction]
  have hfun (v : Unit → M) (i : Fin k) :
      (fun a : Unit ⊕ Unit =>
        (Sum.elim (fun _ => Term.var ()) (fun _ => ts i) a).realize v) =
        Sum.elim (fun _ => v ()) (fun _ => (ts i).realize (fun _ => v ())) := by
    funext a
    rcases a with ⟨⟩ | ⟨⟩
    · rfl
    · have hv : v = fun _ : Unit => v () := funext fun u => congrArg v (Subsingleton.elim u ())
      change (ts i).realize v = (ts i).realize (fun _ => v ())
      rw [← hv]
  simp only [hfun]
  exact ⟨fun h x => h (fun _ => x), fun h v => h (v ())⟩

end Cslib.Logic.FO
