/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Logics.Propositional.Defs
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Heyting.Basic

import CslibFrontier.Foundations.Logic.IntuitionisticHeytingGlivenkoKripkeAndModalS4.Internal

/-!
# Intuitionistic Propositional Calculus and Lindenbaum–Tarski `HeytingAlgebra`

Heyting's intuitionistic propositional calculus (`IPCProvable`) on `Cslib.Logic.PL.Proposition ℕ`,
subformula and variable closure (`ipcDneg`, `ipcSubforms`, `ipcVars`), deduction and weakening
theorems (`ipc_deduction_iff`, `ipc_weaken`), and the computable Lindenbaum–Tarski `HeytingAlgebra`
on `LindenbaumIPC Γ`.
-/

public section

assert_not_exists Real
assert_not_exists Complex
assert_not_exists TopologicalSpace

namespace Cslib.Logic.IntuitionisticHeytingAndKripke

open Cslib.Logic.PL
open Cslib.Logic.IntuitionisticHeytingAndKripke.Internal

/-! ### Subformulas, variables, and `IPCProvable` -/

/-- Defined double negation `¬¬φ := (φ → ⊥) → ⊥` on `Cslib.Logic.PL.Proposition ℕ`. -/
@[expose] def ipcDneg (φ : Proposition ℕ) : Proposition ℕ :=
  φ.neg.neg

/-- Finite set of all subformulas of a `Proposition ℕ`. -/
@[expose] def ipcSubforms : Proposition ℕ → Finset (Proposition ℕ)
  | .atom p => {.atom p}
  | .falsum => {.falsum}
  | .and φ ψ => insert (.and φ ψ) (ipcSubforms φ ∪ ipcSubforms ψ)
  | .or φ ψ => insert (.or φ ψ) (ipcSubforms φ ∪ ipcSubforms ψ)
  | .imp φ ψ => insert (.imp φ ψ) (ipcSubforms φ ∪ ipcSubforms ψ)

/-- Finite set of propositional variable indices occurring in a `Proposition ℕ`. -/
@[expose] def ipcVars : Proposition ℕ → Finset ℕ
  | .atom p => {p}
  | .falsum => ∅
  | .and φ ψ => ipcVars φ ∪ ipcVars ψ
  | .or φ ψ => ipcVars φ ∪ ipcVars ψ
  | .imp φ ψ => ipcVars φ ∪ ipcVars ψ

/-- Every proposition belongs to its own subformula set `ipcSubforms φ`. -/
theorem mem_ipcSubforms_self (φ : Proposition ℕ) : φ ∈ ipcSubforms φ := by
  cases φ <;> simp only [ipcSubforms, Finset.mem_singleton, Finset.mem_insert, true_or]

/-- Every proposition has at least one subformula. -/
theorem one_le_card_ipcSubforms (φ : Proposition ℕ) : 1 ≤ (ipcSubforms φ).card :=
  Finset.one_le_card.mpr ⟨φ, mem_ipcSubforms_self φ⟩

private theorem ipcSubforms_subset_of_mem {φ ψ : Proposition ℕ} (h : ψ ∈ ipcSubforms φ) :
    ipcSubforms ψ ⊆ ipcSubforms φ := by
  induction φ with
  | atom _ | falsum =>
    simp only [ipcSubforms, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    simp only [ipcSubforms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.refl _
    · exact (iha ha).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb hb).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- An atom `.atom p` lies in `ipcSubforms φ` iff `p ∈ ipcVars φ`. -/
theorem atom_mem_ipcSubforms_iff (φ : Proposition ℕ) (p : ℕ) :
    .atom p ∈ ipcSubforms φ ↔ p ∈ ipcVars φ := by
  induction φ with
  | atom _ => simp only [ipcSubforms, ipcVars, Finset.mem_singleton, Proposition.atom.injEq]
  | falsum => simp only [ipcSubforms, ipcVars, Finset.mem_singleton, Finset.notMem_empty,
      reduceCtorEq]
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    simp only [ipcSubforms, ipcVars, Finset.mem_insert, Finset.mem_union,
      reduceCtorEq, false_or, iha, ihb]

private theorem ipcSubforms_children_mem {φ a b c : Proposition ℕ} (hc : c ∈ ipcSubforms φ)
    (heq : ipcSubforms c = insert c (ipcSubforms a ∪ ipcSubforms b)) :
    a ∈ ipcSubforms φ ∧ b ∈ ipcSubforms φ := by
  have hsub := ipcSubforms_subset_of_mem hc
  rw [heq] at hsub
  exact ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_ipcSubforms_self a))),
    hsub (Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_ipcSubforms_self b)))⟩

/-- Conjunction subformula closure of `ipcSubforms`. -/
theorem mem_ipcSubforms_of_and {φ ψ χ : Proposition ℕ} (h : .and ψ χ ∈ ipcSubforms φ) :
    ψ ∈ ipcSubforms φ ∧ χ ∈ ipcSubforms φ :=
  ipcSubforms_children_mem h rfl

/-- Disjunction subformula closure of `ipcSubforms`. -/
theorem mem_ipcSubforms_of_or {φ ψ χ : Proposition ℕ} (h : .or ψ χ ∈ ipcSubforms φ) :
    ψ ∈ ipcSubforms φ ∧ χ ∈ ipcSubforms φ :=
  ipcSubforms_children_mem h rfl

/-- Implication subformula closure of `ipcSubforms`. -/
theorem mem_ipcSubforms_of_imp {φ ψ χ : Proposition ℕ} (h : .imp ψ χ ∈ ipcSubforms φ) :
    ψ ∈ ipcSubforms φ ∧ χ ∈ ipcSubforms φ :=
  ipcSubforms_children_mem h rfl

/-- Hilbert-style derivability `Γ ⊢_IPC φ` for Heyting's intuitionistic propositional calculus on
`Cslib.Logic.PL.Proposition ℕ`. -/
inductive IPCProvable (Γ : List (Proposition ℕ)) : Proposition ℕ → Prop where
  /-- Assumption rule `φ ∈ Γ`. -/
  | ax {φ : Proposition ℕ} : φ ∈ Γ → IPCProvable Γ φ
  /-- Modus ponens. -/
  | mp {φ ψ : Proposition ℕ} : IPCProvable Γ (.imp φ ψ) → IPCProvable Γ φ → IPCProvable Γ ψ
  /-- Combinator `K : φ → ψ → φ`. -/
  | axK (φ ψ : Proposition ℕ) : IPCProvable Γ (.imp φ (.imp ψ φ))
  /-- Combinator `S : (φ → ψ → χ) → (φ → ψ) → φ → χ`. -/
  | axS (φ ψ χ : Proposition ℕ) :
      IPCProvable Γ (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  /-- Conjunction left elimination `(φ ∧ ψ) → φ`. -/
  | andElimL (φ ψ : Proposition ℕ) : IPCProvable Γ (.imp (.and φ ψ) φ)
  /-- Conjunction right elimination `(φ ∧ ψ) → ψ`. -/
  | andElimR (φ ψ : Proposition ℕ) : IPCProvable Γ (.imp (.and φ ψ) ψ)
  /-- Conjunction introduction `φ → ψ → (φ ∧ ψ)`. -/
  | andIntro (φ ψ : Proposition ℕ) : IPCProvable Γ (.imp φ (.imp ψ (.and φ ψ)))
  /-- Disjunction left introduction `φ → (φ ∨ ψ)`. -/
  | orIntroL (φ ψ : Proposition ℕ) : IPCProvable Γ (.imp φ (.or φ ψ))
  /-- Disjunction right introduction `ψ → (φ ∨ ψ)`. -/
  | orIntroR (φ ψ : Proposition ℕ) : IPCProvable Γ (.imp ψ (.or φ ψ))
  /-- Disjunction elimination `(φ → χ) → (ψ → χ) → (φ ∨ ψ) → χ`. -/
  | orElim (φ ψ χ : Proposition ℕ) :
      IPCProvable Γ (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  /-- Principle of explosion `⊥ → φ`. -/
  | exFalso (φ : Proposition ℕ) : IPCProvable Γ (.imp .falsum φ)

/-! ### Deduction and weakening for `IPCProvable` -/

private theorem ipc_elim {Γ : List (Proposition ℕ)} {P : Proposition ℕ → Prop}
    (hax : ∀ {ψ}, ψ ∈ Γ → P ψ)
    (hmp : ∀ {a b}, P (.imp a b) → P a → P b)
    (h0 : ∀ {ψ}, (∀ Δ, IPCProvable Δ ψ) → P ψ)
    {φ : Proposition ℕ} (h : IPCProvable Γ φ) : P φ := by
  induction h with
  | ax hm => exact hax hm
  | mp _ _ ih₁ ih₂ => exact hmp ih₁ ih₂
  | axK a b => exact h0 fun _ => .axK a b
  | axS a b c => exact h0 fun _ => .axS a b c
  | andElimL a b => exact h0 fun _ => .andElimL a b
  | andElimR a b => exact h0 fun _ => .andElimR a b
  | andIntro a b => exact h0 fun _ => .andIntro a b
  | orIntroL a b => exact h0 fun _ => .orIntroL a b
  | orIntroR a b => exact h0 fun _ => .orIntroR a b
  | orElim a b c => exact h0 fun _ => .orElim a b c
  | exFalso a => exact h0 fun _ => .exFalso a

/-- Deduction theorem for `IPCProvable`. -/
theorem ipc_deduction_iff (Γ : List (Proposition ℕ)) (φ ψ : Proposition ℕ) :
    IPCProvable (φ :: Γ) ψ ↔ IPCProvable Γ (.imp φ ψ) :=
  hilbert_deduct_of_elim .ax .mp (.axK _ _) (.axS _ _ _) ipc_elim Γ φ ψ

/-- Context weakening for `IPCProvable`. -/
theorem ipc_weaken {Γ Δ : List (Proposition ℕ)} {ψ : Proposition ℕ}
    (hsub : ∀ θ ∈ Γ, θ ∈ Δ) (h : IPCProvable Γ ψ) : IPCProvable Δ ψ :=
  ipc_elim (fun hm => .ax (hsub _ hm)) .mp (fun h0 => h0 Δ) h

/-! ### Lindenbaum–Tarski `HeytingAlgebra` -/

private theorem ipc_imp_self (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    IPCProvable Γ (.imp φ φ) :=
  .mp (.mp (.axS φ (.imp φ φ) φ) (.axK φ (.imp φ φ))) (.axK φ φ)

/-- Provable bi-implication equivalence relation on `Proposition ℕ` over a context `Γ`. -/
def ipcEquivSetoid (Γ : List (Proposition ℕ)) : Setoid (Proposition ℕ) where
  r φ ψ := IPCProvable Γ (.imp φ ψ) ∧ IPCProvable Γ (.imp ψ φ)
  iseqv :=
    { refl := fun φ => ⟨ipc_imp_self Γ φ, ipc_imp_self Γ φ⟩
      symm := fun h => ⟨h.right, h.left⟩
      trans := fun h₁ h₂ =>
        ⟨hilbert_imp_trans ipc_deduction_iff .ax .mp ipc_weaken h₁.left h₂.left,
         hilbert_imp_trans ipc_deduction_iff .ax .mp ipc_weaken h₂.right h₁.right⟩ }

/-- Specification of the equivalence relation of `ipcEquivSetoid Γ`. -/
theorem ipcEquivSetoid_r_iff (Γ : List (Proposition ℕ)) (φ ψ : Proposition ℕ) :
    (ipcEquivSetoid Γ).r φ ψ ↔ IPCProvable Γ (.imp φ ψ) ∧ IPCProvable Γ (.imp ψ φ) :=
  Iff.rfl

/-- Computable Lindenbaum–Tarski quotient algebra of `IPC` over a context `Γ`. -/
abbrev LindenbaumIPC (Γ : List (Proposition ℕ)) : Type :=
  Quotient (ipcEquivSetoid Γ)

private theorem ipc_and_congr {Γ : List (Proposition ℕ)} {φ₁ φ₂ ψ₁ ψ₂ : Proposition ℕ}
    (h₁ : IPCProvable Γ (.imp φ₁ φ₂)) (h₂ : IPCProvable Γ (.imp ψ₁ ψ₂)) :
    IPCProvable Γ (.imp (.and φ₁ ψ₁) (.and φ₂ ψ₂)) :=
  (ipc_deduction_iff _ _ _).mp
    (.mp (.mp (.andIntro φ₂ ψ₂)
      (.mp (hilbert_weaken_cons ipc_weaken h₁) (.mp (.andElimL φ₁ ψ₁) (.ax List.mem_cons_self))))
      (.mp (hilbert_weaken_cons ipc_weaken h₂) (.mp (.andElimR φ₁ ψ₁) (.ax List.mem_cons_self))))

private theorem ipc_or_congr {Γ : List (Proposition ℕ)} {φ₁ φ₂ ψ₁ ψ₂ : Proposition ℕ}
    (h₁ : IPCProvable Γ (.imp φ₁ φ₂)) (h₂ : IPCProvable Γ (.imp ψ₁ ψ₂)) :
    IPCProvable Γ (.imp (.or φ₁ ψ₁) (.or φ₂ ψ₂)) :=
  .mp (.mp (.orElim φ₁ ψ₁ (.or φ₂ ψ₂))
    (hilbert_imp_trans ipc_deduction_iff .ax .mp ipc_weaken h₁ (.orIntroL φ₂ ψ₂)))
    (hilbert_imp_trans ipc_deduction_iff .ax .mp ipc_weaken h₂ (.orIntroR φ₂ ψ₂))

private theorem ipc_imp_congr {Γ : List (Proposition ℕ)} {φ₁ φ₂ ψ₁ ψ₂ : Proposition ℕ}
    (h₁ : IPCProvable Γ (.imp φ₂ φ₁)) (h₂ : IPCProvable Γ (.imp ψ₁ ψ₂)) :
    IPCProvable Γ (.imp (.imp φ₁ ψ₁) (.imp φ₂ ψ₂)) :=
  (ipc_deduction_iff _ _ _).mp ((ipc_deduction_iff _ _ _).mp
    (.mp (hilbert_weaken_cons ipc_weaken (hilbert_weaken_cons ipc_weaken h₂))
      (.mp (.ax (List.mem_cons_of_mem _ List.mem_cons_self))
        (.mp (hilbert_weaken_cons ipc_weaken (hilbert_weaken_cons ipc_weaken h₁))
          (.ax List.mem_cons_self)))))

private theorem ipc_curry_iff {Γ : List (Proposition ℕ)} {φ ψ χ : Proposition ℕ} :
    IPCProvable Γ (.imp φ (.imp ψ χ)) ↔ IPCProvable Γ (.imp (.and φ ψ) χ) :=
  ⟨fun h => (ipc_deduction_iff _ _ _).mp
      (.mp (.mp (hilbert_weaken_cons ipc_weaken h) (.mp (.andElimL φ ψ) (.ax List.mem_cons_self)))
        (.mp (.andElimR φ ψ) (.ax List.mem_cons_self))),
   fun h => (ipc_deduction_iff _ _ _).mp ((ipc_deduction_iff _ _ _).mp
      (.mp (hilbert_weaken_cons ipc_weaken (hilbert_weaken_cons ipc_weaken h))
        (.mp (.mp (.andIntro φ ψ) (.ax (List.mem_cons_of_mem _ List.mem_cons_self)))
          (.ax List.mem_cons_self))))⟩

private theorem quotient_ind₃ {s : Setoid (Proposition ℕ)}
    {motive : Quotient s → Quotient s → Quotient s → Prop}
    (f : ∀ a b c, motive ⟦a⟧ ⟦b⟧ ⟦c⟧) (x y z : Quotient s) : motive x y z :=
  Quotient.ind (fun c => Quotient.ind₂ (fun a b => f a b c) x y) z

/-- Computable `HeytingAlgebra` instance on `LindenbaumIPC Γ`. -/
instance instHeytingAlgebraLindenbaumIPC (Γ : List (Proposition ℕ)) :
    HeytingAlgebra (LindenbaumIPC Γ) where
  le := Quotient.lift₂ (fun φ ψ => IPCProvable Γ (.imp φ ψ)) (by
    intro _ _ _ _ ha hb
    have tr : ∀ {a b c}, IPCProvable Γ (.imp a b) → IPCProvable Γ (.imp b c) →
        IPCProvable Γ (.imp a c) := fun h₁ h₂ =>
      hilbert_imp_trans ipc_deduction_iff .ax .mp ipc_weaken h₁ h₂
    exact propext ⟨fun h => tr ha.right (tr h hb.left), fun h => tr ha.left (tr h hb.right)⟩)
  le_refl := by exact Quotient.ind (ipc_imp_self Γ)
  le_trans := by
    exact quotient_ind₃ fun _ _ _ => hilbert_imp_trans ipc_deduction_iff .ax .mp ipc_weaken
  le_antisymm := by exact Quotient.ind₂ fun _ _ h₁ h₂ => Quotient.sound ⟨h₁, h₂⟩
  sup := Quotient.map₂ Proposition.or (by
    intro _ _ ha _ _ hb
    exact ⟨ipc_or_congr ha.left hb.left, ipc_or_congr ha.right hb.right⟩)
  le_sup_left := Quotient.ind₂ .orIntroL
  le_sup_right := Quotient.ind₂ .orIntroR
  sup_le := by exact quotient_ind₃ fun φ ψ χ h₁ h₂ => .mp (.mp (.orElim φ ψ χ) h₁) h₂
  inf := Quotient.map₂ Proposition.and (by
    intro _ _ ha _ _ hb
    exact ⟨ipc_and_congr ha.left hb.left, ipc_and_congr ha.right hb.right⟩)
  inf_le_left := Quotient.ind₂ .andElimL
  inf_le_right := Quotient.ind₂ .andElimR
  le_inf := by
    exact quotient_ind₃ fun φ ψ χ h₁ h₂ => (ipc_deduction_iff _ _ _).mp
      (.mp (.mp (.andIntro ψ χ)
        (.mp (hilbert_weaken_cons ipc_weaken h₁) (.ax List.mem_cons_self)))
        (.mp (hilbert_weaken_cons ipc_weaken h₂) (.ax List.mem_cons_self)))
  top := Quotient.mk (ipcEquivSetoid Γ) Proposition.verum
  le_top := by exact Quotient.ind fun φ => .mp (.axK Proposition.verum φ) (ipc_imp_self Γ .falsum)
  bot := Quotient.mk (ipcEquivSetoid Γ) Proposition.falsum
  bot_le := Quotient.ind .exFalso
  himp := Quotient.map₂ Proposition.imp (by
    intro _ _ ha _ _ hb
    exact ⟨ipc_imp_congr ha.right hb.left, ipc_imp_congr ha.left hb.right⟩)
  le_himp_iff := by exact quotient_ind₃ fun _ _ _ => ipc_curry_iff
  compl := Quotient.map Proposition.neg (by
    intro _ _ ha
    exact ⟨ipc_imp_congr ha.right (ipc_imp_self Γ .falsum),
      ipc_imp_congr ha.left (ipc_imp_self Γ .falsum)⟩)
  himp_bot := Quotient.ind fun _ => rfl

/-- Order characterization of `LindenbaumIPC Γ`: `[φ] ≤ [ψ]` iff `Γ ⊢_IPC φ → ψ`. -/
theorem lindenbaumIPC_mk_le_iff (Γ : List (Proposition ℕ)) (φ ψ : Proposition ℕ) :
    (Quotient.mk (ipcEquivSetoid Γ) φ : LindenbaumIPC Γ) ≤
      Quotient.mk (ipcEquivSetoid Γ) ψ ↔ IPCProvable Γ (.imp φ ψ) :=
  Iff.rfl

/-- Top-element characterization of `LindenbaumIPC Γ`: `[φ] = ⊤` iff `Γ ⊢_IPC φ`. -/
theorem lindenbaumIPC_mk_eq_top_iff (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    (Quotient.mk (ipcEquivSetoid Γ) φ : LindenbaumIPC Γ) = ⊤ ↔ IPCProvable Γ φ := by
  constructor
  · intro h
    have htop : (⊤ : LindenbaumIPC Γ) ≤ Quotient.mk (ipcEquivSetoid Γ) φ := by rw [h]
    exact .mp htop (ipc_imp_self Γ .falsum)
  · intro h
    exact le_antisymm le_top (.mp (.axK φ Proposition.verum) h)

end Cslib.Logic.IntuitionisticHeytingAndKripke
