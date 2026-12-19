/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Logic.IntuitionisticHeytingGlivenkoKripkeAndModalS4.IPC
public import CslibFrontier.Init

import CslibFrontier.Foundations.Logic.IntuitionisticHeytingGlivenkoKripkeAndModalS4.Internal
import CslibFrontier.Foundations.Logic.IntuitionisticHeytingGlivenkoKripkeAndModalS4.Kripke
import Mathlib.Data.Finset.Powerset

/-!
# Modal Logic `S4`, Preorder Kripke FMP, Decidability, and Gödel–McKinsey–Tarski Embedding

Formalizes propositional modal logic `S4` (`S4Form`, `S4Provable`, `FinS4Kripke`,
`s4KripkeForces`), the local deduction theorem (`s4_deduction_iff`), explicit bounded
`2 ^ |s4Subforms|` preorder-Kripke finite-model completeness (`s4_kripke_fmp_completeness_iff`),
the boxed disjunction property (`s4_boxed_disjunction_property_iff`), `S5`/`B` separation
(`s4_not_provable_ax5`, `s4_not_provable_axB`), computable decidability (`s4DecideBool`,
`instDecidableS4ProvableNil`), and K. Gödel (1933) and J. C. C. McKinsey and A. Tarski's (1948)
faithful `IPC ↪ S4` box embedding (`godelBoxTrans`, `godelBoxTrans_box_stable`,
`godel_mckinsey_tarski_s4_embedding_iff`).
-/

public section

assert_not_exists Real
assert_not_exists Complex
assert_not_exists TopologicalSpace

namespace Cslib.Logic.IntuitionisticHeytingAndKripke

open Cslib.Logic.PL
open Cslib.Logic.IntuitionisticHeytingAndKripke.Internal

/-! ### Modal `S4` syntax, calculus, Kripke semantics, and deduction -/

/-- Formulas of propositional modal logic `S4` over atomic indices `ℕ`. -/
inductive S4Form : Type where
  /-- Propositional variable `p : ℕ`. -/
  | var : ℕ → S4Form
  /-- Falsum `⊥`. -/
  | bot : S4Form
  /-- Material implication `φ → ψ`. -/
  | imp : S4Form → S4Form → S4Form
  /-- Necessity modality `□φ`. -/
  | box : S4Form → S4Form
  deriving DecidableEq, Repr

/-- Defined classical negation `¬φ := φ → ⊥` in `S4`. -/
@[expose] def S4Form.s4Neg (φ : S4Form) : S4Form :=
  S4Form.imp φ S4Form.bot

/-- Defined classical conjunction `φ ∧ ψ := ¬(φ → ¬ψ)` in `S4`. -/
@[expose] def S4Form.s4And (φ ψ : S4Form) : S4Form :=
  (S4Form.imp φ ψ.s4Neg).s4Neg

/-- Defined classical disjunction `φ ∨ ψ := ¬φ → ψ` in `S4`. -/
@[expose] def S4Form.s4Or (φ ψ : S4Form) : S4Form :=
  S4Form.imp φ.s4Neg ψ

/-- Defined possibility modality `◇φ := ¬□¬φ` in `S4`. -/
@[expose] def S4Form.s4Dia (φ : S4Form) : S4Form :=
  (S4Form.box φ.s4Neg).s4Neg

/-- Finite set of all subformulas of an `S4Form`. -/
@[expose] def S4Form.s4Subforms : S4Form → Finset S4Form
  | .var p => {.var p}
  | .bot => {.bot}
  | .imp φ ψ => insert (.imp φ ψ) (φ.s4Subforms ∪ ψ.s4Subforms)
  | .box φ => insert (.box φ) φ.s4Subforms

/-- Hilbert-style derivability `Γ ⊢_S4 φ` for modal logic `S4` with local assumptions `Γ` and
necessitation restricted to theorems (`S4Provable [] φ`). -/
inductive S4Provable : List S4Form → S4Form → Prop where
  /-- Local assumption `φ ∈ Γ`. -/
  | ax {Γ : List S4Form} {φ : S4Form} : φ ∈ Γ → S4Provable Γ φ
  /-- Modus ponens. -/
  | mp {Γ : List S4Form} {φ ψ : S4Form} :
      S4Provable Γ (.imp φ ψ) → S4Provable Γ φ → S4Provable Γ ψ
  /-- Combinator `K : φ → ψ → φ`. -/
  | axK (Γ : List S4Form) (φ ψ : S4Form) : S4Provable Γ (.imp φ (.imp ψ φ))
  /-- Combinator `S : (φ → ψ → χ) → (φ → ψ) → φ → χ`. -/
  | axS (Γ : List S4Form) (φ ψ χ : S4Form) :
      S4Provable Γ (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  /-- Classical double-negation elimination `¬¬φ → φ`. -/
  | dne (Γ : List S4Form) (φ : S4Form) : S4Provable Γ (.imp (φ.s4Neg).s4Neg φ)
  /-- Normal modal distribution axiom `K_□ : □(φ → ψ) → □φ → □ψ`. -/
  | axBoxK (Γ : List S4Form) (φ ψ : S4Form) :
      S4Provable Γ (.imp (.box (.imp φ ψ)) (.imp (.box φ) (.box ψ)))
  /-- Reflexivity axiom `T : □φ → φ`. -/
  | axT (Γ : List S4Form) (φ : S4Form) : S4Provable Γ (.imp (.box φ) φ)
  /-- Transitivity axiom `4 : □φ → □□φ`. -/
  | axFour (Γ : List S4Form) (φ : S4Form) : S4Provable Γ (.imp (.box φ) (.box (.box φ)))
  /-- Necessitation rule on theorems: `⊢_S4 φ` implies `Γ ⊢_S4 □φ`. -/
  | nec (Γ : List S4Form) {φ : S4Form} : S4Provable [] φ → S4Provable Γ (.box φ)

/-- Computable finite reflexive-transitive (preorder) Kripke model for modal logic `S4` on
`Fin m`. -/
structure FinS4Kripke (m : ℕ) where
  /-- Reflexive-transitive accessibility relation on `Fin m`. -/
  acc : Fin m → Fin m → Bool
  /-- Unrestricted Boolean valuation on `Fin m × ℕ`. -/
  val : Fin m → ℕ → Bool
  /-- Reflexivity of `acc` (validates `T : □φ → φ`). -/
  refl : ∀ w : Fin m, acc w w = true
  /-- Transitivity of `acc` (validates `4 : □φ → □□φ`). -/
  trans : ∀ u v w : Fin m, acc u v = true → acc v w = true → acc u w = true

/-- Computable modal forcing relation `M, w ⊨_S4 φ` on `FinS4Kripke m`. -/
@[expose] def s4KripkeForces {m : ℕ} (M : FinS4Kripke m) (w : Fin m) : S4Form → Bool
  | .var p => M.val w p
  | .bot => false
  | .imp φ ψ => (!s4KripkeForces M w φ) || s4KripkeForces M w ψ
  | .box φ => decide (∀ v : Fin m, M.acc w v = true → s4KripkeForces M v φ = true)

/-- Every modal formula belongs to its own subformula set `S4Form.s4Subforms φ`. -/
theorem mem_s4Subforms_self (φ : S4Form) : φ ∈ φ.s4Subforms := by
  cases φ <;> simp only [S4Form.s4Subforms, Finset.mem_singleton, Finset.mem_insert, true_or]

private theorem s4Form_subforms_subset_of_mem {φ ψ : S4Form} (h : ψ ∈ φ.s4Subforms) :
    ψ.s4Subforms ⊆ φ.s4Subforms := by
  induction φ with
  | var _ | bot =>
    simp only [S4Form.s4Subforms, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | imp _ _ iha ihb =>
    simp only [S4Form.s4Subforms, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | ha | hb
    · exact Finset.Subset.refl _
    · exact (iha ha).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ihb hb).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | box _ iha =>
    simp only [S4Form.s4Subforms, Finset.mem_insert] at h
    rcases h with rfl | ha
    · exact Finset.Subset.refl _
    · exact (iha ha).trans (Finset.subset_insert _ _)

private theorem s4_elim {Γ : List S4Form} {P : S4Form → Prop}
    (hax : ∀ {ψ}, ψ ∈ Γ → P ψ)
    (hmp : ∀ {a b}, P (.imp a b) → P a → P b)
    (h0 : ∀ {ψ}, (∀ Δ, S4Provable Δ ψ) → P ψ)
    {φ : S4Form} (h : S4Provable Γ φ) : P φ := by
  induction h with
  | ax hm => exact hax hm
  | mp _ _ ih₁ ih₂ => exact hmp (ih₁ hax) (ih₂ hax)
  | axK _ a b => exact h0 fun Δ => .axK Δ a b
  | axS _ a b c => exact h0 fun Δ => .axS Δ a b c
  | dne _ a => exact h0 fun Δ => .dne Δ a
  | axBoxK _ a b => exact h0 fun Δ => .axBoxK Δ a b
  | axT _ a => exact h0 fun Δ => .axT Δ a
  | axFour _ a => exact h0 fun Δ => .axFour Δ a
  | @nec _ _ ha _ => exact h0 fun Δ => .nec Δ ha

/-- Local deduction theorem for modal logic `S4` (`S4Provable`). -/
theorem s4_deduction_iff (Γ : List S4Form) (φ ψ : S4Form) :
    S4Provable (φ :: Γ) ψ ↔ S4Provable Γ (.imp φ ψ) :=
  hilbert_deduct_of_elim .ax .mp (.axK _ _ _) (.axS _ _ _ _) s4_elim Γ φ ψ

private theorem s4_weaken {Γ Δ : List S4Form} {ψ : S4Form}
    (hsub : ∀ θ ∈ Γ, θ ∈ Δ) (h : S4Provable Γ ψ) : S4Provable Δ ψ :=
  s4_elim (fun hm => .ax (hsub _ hm)) .mp (fun h0 => h0 Δ) h

private theorem s4_cut {Γ Δ : List S4Form} {ψ : S4Form}
    (hctx : ∀ θ ∈ Γ, S4Provable Δ θ) (h : S4Provable Γ ψ) : S4Provable Δ ψ :=
  s4_elim (fun hm => hctx _ hm) .mp (fun h0 => h0 Δ) h

private theorem s4_exFalso (Γ : List S4Form) (φ : S4Form) : S4Provable Γ (.imp .bot φ) :=
  (s4_deduction_iff Γ .bot φ).mp
    (.mp (.dne _ φ) (.mp (.axK _ .bot φ.s4Neg) (.ax List.mem_cons_self)))

private theorem s4_box_list_imp (L : List S4Form) (χ : S4Form) (h : S4Provable L χ) :
    S4Provable (L.map S4Form.box) (.box χ) := by
  induction L generalizing χ with
  | nil => exact .nec [] h
  | cons a tl ih =>
    have h1 := ih (.imp a χ) ((s4_deduction_iff tl a χ).mp h)
    exact (s4_deduction_iff (tl.map S4Form.box) (.box a) (.box χ)).mpr (.mp (.axBoxK _ a χ) h1)

/-! ### `S4` Kripke soundness and bounded `2 ^ |s4Subforms|` FMP completeness -/

private theorem s4KripkeForces_imp_eq_true {m : ℕ} (M : FinS4Kripke m) (w : Fin m)
    (a b : S4Form) :
    s4KripkeForces M w (.imp a b) = true ↔
      (s4KripkeForces M w a = true → s4KripkeForces M w b = true) := by
  rw [s4KripkeForces]
  cases s4KripkeForces M w a <;> cases s4KripkeForces M w b <;> decide

private theorem s4KripkeForces_box_eq_true {m : ℕ} (M : FinS4Kripke m) (w : Fin m) (a : S4Form) :
    s4KripkeForces M w (.box a) = true ↔
      ∀ v : Fin m, M.acc w v = true → s4KripkeForces M v a = true := by
  rw [s4KripkeForces, decide_eq_true_iff]

private theorem s4_kripke_soundness {m : ℕ} (M : FinS4Kripke m) {Γ : List S4Form} {φ : S4Form}
    (hprov : S4Provable Γ φ) :
    ∀ w : Fin m, (∀ ψ ∈ Γ, s4KripkeForces M w ψ = true) → s4KripkeForces M w φ = true := by
  induction hprov with
  | ax hm => exact fun w hΓ => hΓ _ hm
  | mp _ _ ih₁ ih₂ =>
    exact fun w hΓ => (s4KripkeForces_imp_eq_true M w _ _).mp (ih₁ w hΓ) (ih₂ w hΓ)
  | axK _ _ _ =>
    exact fun w _ => (s4KripkeForces_imp_eq_true M w _ _).mpr fun ha =>
      (s4KripkeForces_imp_eq_true M w _ _).mpr fun _ => ha
  | axS _ _ _ _ =>
    exact fun w _ => (s4KripkeForces_imp_eq_true M w _ _).mpr fun f =>
      (s4KripkeForces_imp_eq_true M w _ _).mpr fun g =>
        (s4KripkeForces_imp_eq_true M w _ _).mpr fun ha =>
          (s4KripkeForces_imp_eq_true M w _ _).mp
            ((s4KripkeForces_imp_eq_true M w _ _).mp f ha)
            ((s4KripkeForces_imp_eq_true M w _ _).mp g ha)
  | dne _ a =>
    exact fun w _ => by
      simp only [S4Form.s4Neg, s4KripkeForces]
      cases s4KripkeForces M w a <;> rfl
  | axBoxK _ a b =>
    exact fun w _ => by
      simp only [s4KripkeForces_imp_eq_true, s4KripkeForces_box_eq_true]
      exact fun hab ha v hwv => hab v hwv (ha v hwv)
  | axT _ a =>
    exact fun w _ => by
      simp only [s4KripkeForces_imp_eq_true, s4KripkeForces_box_eq_true]
      exact fun h => h w (M.refl w)
  | axFour _ a =>
    exact fun w _ => by
      simp only [s4KripkeForces_imp_eq_true, s4KripkeForces_box_eq_true]
      exact fun h v hwv u hvu => h u (M.trans w v u hwv hvu)
  | nec _ _ ih =>
    exact fun w _ => (s4KripkeForces_box_eq_true M w _).mpr fun v _ =>
      ih v fun _ hm => (List.not_mem_nil hm).elim

private def S4CtxProvable (S Δ : Finset S4Form) (φ : S4Form) : Prop :=
  S4Provable (Δ.toList ++ (S \ Δ).toList.map S4Form.s4Neg) φ

private def IsS4Consistent (S Δ : Finset S4Form) : Prop :=
  ¬ S4CtxProvable S Δ .bot

private theorem s4Ctx_mem {S Δ : Finset S4Form} {γ : S4Form} (hγ : γ ∈ Δ) :
    S4CtxProvable S Δ γ :=
  .ax (List.mem_append_left _ (Finset.mem_toList.mpr hγ))

private theorem s4Ctx_neg {S Δ : Finset S4Form} {γ : S4Form} (hγS : γ ∈ S) (hγn : γ ∉ Δ) :
    S4CtxProvable S Δ γ.s4Neg :=
  .ax (List.mem_append_right _ (List.mem_map_of_mem
    (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hγS, hγn⟩))))

private theorem s4Ctx_closed {S Δ : Finset S4Form} (hcons : IsS4Consistent S Δ) {γ : S4Form}
    (hγS : γ ∈ S) (hp : S4CtxProvable S Δ γ) : γ ∈ Δ := by
  by_contra hγn
  exact hcons (.mp (s4Ctx_neg hγS hγn) hp)

private theorem s4_case_split {Γ : List S4Form} {ψ θ : S4Form}
    (h1 : S4Provable (ψ :: Γ) θ) (h2 : S4Provable (ψ.s4Neg :: Γ) θ) : S4Provable Γ θ := by
  apply S4Provable.mp (.dne Γ θ)
  apply (s4_deduction_iff Γ θ.s4Neg .bot).mp
  have hnψ : S4Provable (θ.s4Neg :: Γ) ψ.s4Neg :=
    (s4_deduction_iff (θ.s4Neg :: Γ) ψ .bot).mp
      (.mp (.ax (List.mem_cons_of_mem _ List.mem_cons_self))
        (s4_weaken (Δ := ψ :: θ.s4Neg :: Γ) (fun _ hm => by grind) h1))
  have hθ2 : S4Provable (θ.s4Neg :: Γ) θ :=
    .mp ((s4_deduction_iff _ ψ.s4Neg θ).mp
      (s4_weaken (Δ := ψ.s4Neg :: θ.s4Neg :: Γ) (fun _ hm => by grind) h2)) hnψ
  exact .mp (.ax List.mem_cons_self) hθ2

private theorem exists_s4Consistent_avoiding {S A : Finset S4Form} {θ : S4Form}
    (hAS : A ⊆ S) (hAnot : ¬ S4Provable A.toList θ) :
    ∃ Δ : Finset S4Form, Δ ⊆ S ∧ A ⊆ Δ ∧ θ ∉ Δ ∧ IsS4Consistent S Δ := by
  obtain ⟨Δ, hΔS, hAΔ, hΔnot, hΔmax⟩ :=
    exists_maximal_subset (P := fun T => ¬ S4Provable T.toList θ) hAS hAnot
  have hθnot : θ ∉ Δ := fun h => hΔnot (.ax (Finset.mem_toList.mpr h))
  have hmax : ∀ ψ ∈ S \ Δ, S4Provable (ψ :: Δ.toList) θ := fun ψ hψ => by
    rcases Finset.mem_sdiff.mp hψ with ⟨hψS, hψΔ⟩
    have hp : S4Provable (insert ψ Δ).toList θ := by_contra fun h => hΔmax ψ hψS hψΔ h
    exact s4_weaken (fun η hη => by simp_all) hp
  have hcons : IsS4Consistent S Δ := fun hbot => by
    have helim : ∀ (L : List S4Form), (∀ ψ ∈ L, S4Provable (ψ :: Δ.toList) θ) →
        S4Provable (Δ.toList ++ L.map S4Form.s4Neg) θ → S4Provable Δ.toList θ := by
      intro L
      induction L with
      | nil => exact fun _ h => by simpa only [List.map_nil, List.append_nil] using h
      | cons ψ tl ih =>
        intro hL h
        exact ih (fun α hα => hL α (List.mem_cons_of_mem ψ hα))
          (s4_case_split (ψ := ψ)
            (s4_weaken (fun _ hm => by grind) (hL ψ List.mem_cons_self))
            (s4_weaken (fun _ hm => by grind) h))
    exact hΔnot (helim (S \ Δ).toList
      (fun ψ hψ => hmax ψ (Finset.mem_toList.mp hψ)) (.mp (s4_exFalso _ θ) hbot))
  exact ⟨Δ, hΔS, hAΔ, hθnot, hcons⟩

private theorem s4Canonical_truth {φ : S4Form} {W : Finset (Finset S4Form)}
    (hW : ∀ Δ, Δ ∈ W ↔ Δ ⊆ φ.s4Subforms ∧ IsS4Consistent φ.s4Subforms Δ)
    (e : {Δ : Finset S4Form // Δ ∈ W} ≃ Fin W.card)
    (M : FinS4Kripke W.card)
    (hacc : ∀ i j, M.acc i j = true ↔
      ∀ α : S4Form, .box α ∈ (e.symm i).val → .box α ∈ (e.symm j).val)
    (hval : ∀ i q, M.val i q = decide (.var q ∈ (e.symm i).val)) :
    ∀ η ∈ φ.s4Subforms, ∀ i : Fin W.card,
      s4KripkeForces M i η = true ↔ η ∈ (e.symm i).val := by
  let S := φ.s4Subforms
  have hWi : ∀ i : Fin W.card, (e.symm i).val ⊆ S ∧ IsS4Consistent S (e.symm i).val := fun i =>
    (hW _).mp (e.symm i).property
  intro η
  induction η with
  | var _ => exact fun _ i => by simp only [s4KripkeForces, hval, decide_eq_true_eq]
  | bot => exact fun _ i => ⟨fun h => Bool.noConfusion h, fun h => ((hWi i).2 (s4Ctx_mem h)).elim⟩
  | imp a b iha ihb =>
    intro hab i
    have hsub := s4Form_subforms_subset_of_mem hab
    have haS := hsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_s4Subforms_self a)))
    have hbS := hsub (Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_s4Subforms_self b)))
    have hcons := (hWi i).2
    rw [s4KripkeForces_imp_eq_true, iha haS i, ihb hbS i]
    refine ⟨fun himp => ?_, fun h ha => s4Ctx_closed hcons hbS (.mp (s4Ctx_mem h) (s4Ctx_mem ha))⟩
    by_cases ha : a ∈ (e.symm i).val
    · exact s4Ctx_closed hcons hab (.mp (.axK _ b a) (s4Ctx_mem (himp ha)))
    · exact s4Ctx_closed hcons hab ((s4_deduction_iff _ a b).mp
        (.mp (s4_exFalso _ b) (.mp (hilbert_weaken_cons s4_weaken (s4Ctx_neg haS ha))
          (.ax List.mem_cons_self))))
  | box a iha =>
    intro hbox i
    have haS :=
      (s4Form_subforms_subset_of_mem hbox) (Finset.mem_insert_of_mem (mem_s4Subforms_self a))
    rcases hWi i with ⟨hΔiS, hcons⟩
    rw [s4KripkeForces_box_eq_true]
    refine ⟨fun hfor => ?_, fun hmem j hij => (iha haS j).mpr
      (s4Ctx_closed (hWi j).2 haS (.mp (.axT _ a) (s4Ctx_mem ((hacc i j).mp hij a hmem))))⟩
    by_contra hnotbox
    let B : Finset S4Form :=
      (e.symm i).val.filter fun γ => (match γ with | .box _ => true | _ => false) = true
    have hBnot : ¬ S4Provable B.toList a := fun hBa =>
      hcons (.mp (s4Ctx_neg hbox hnotbox) <|
        s4_weaken (fun γ hγ => List.mem_append_left _
          (Finset.mem_toList.mpr (Finset.filter_subset _ _ (Finset.mem_toList.mp hγ)))) <|
        s4_cut (fun γ hγ => by
          rcases List.mem_map.mp hγ with ⟨β, hβ, rfl⟩
          have hβB := Finset.mem_filter.mp (Finset.mem_toList.mp hβ)
          cases β with
          | var _ | bot | imp _ _ => cases hβB.right
          | box δ => exact .mp (.axFour _ δ) (.ax hβ)) (s4_box_list_imp B.toList a hBa))
    obtain ⟨Δ', hΔ'S, hBΔ', hanotΔ', hΔ'cons⟩ :=
      exists_s4Consistent_avoiding ((Finset.filter_subset _ _).trans hΔiS) hBnot
    let j : Fin W.card := e ⟨Δ', (hW Δ').mpr ⟨hΔ'S, hΔ'cons⟩⟩
    have hij : M.acc i j = true := (hacc i j).mpr <| by
      simpa only [j, Equiv.symm_apply_apply] using
        fun α hα => hBΔ' (Finset.mem_filter.mpr ⟨hα, rfl⟩)
    have hja := (iha haS j).mp (hfor j hij)
    simp only [j, Equiv.symm_apply_apply] at hja
    exact hanotΔ' hja

/-- Modal logic `S4` soundness, completeness, and explicit bounded `2 ^ |s4Subforms|`
preorder-Kripke finite-model property (`iff`). -/
theorem s4_kripke_fmp_completeness_iff (φ : S4Form) :
    S4Provable [] φ ↔
      ∀ (m : ℕ), 1 ≤ m → m ≤ 2 ^ φ.s4Subforms.card →
        ∀ (M : FinS4Kripke m) (w : Fin m), s4KripkeForces M w φ = true := by
  constructor
  · intro h m _ _ M w
    exact s4_kripke_soundness M h w fun _ hm => (List.not_mem_nil hm).elim
  · intro hsem
    by_contra hnot
    classical
    let S := φ.s4Subforms
    let W : Finset (Finset S4Form) := S.powerset.filter (IsS4Consistent S)
    have hWmem : ∀ Δ, Δ ∈ W ↔ Δ ⊆ S ∧ IsS4Consistent S Δ := fun Δ => by
      simp only [W, Finset.mem_filter, Finset.mem_powerset]
    have hnotEmpty : ¬ S4Provable (∅ : Finset S4Form).toList φ := by
      simpa only [Finset.toList_empty] using hnot
    obtain ⟨Δ₀, hΔ₀S, _, hφnotΔ₀, hΔ₀cons⟩ :=
      exists_s4Consistent_avoiding (Finset.empty_subset S) hnotEmpty
    have hΔ₀W : Δ₀ ∈ W := (hWmem Δ₀).mpr ⟨hΔ₀S, hΔ₀cons⟩
    have hm_pos : 1 ≤ W.card := Finset.one_le_card.mpr ⟨Δ₀, hΔ₀W⟩
    have hm_le : W.card ≤ 2 ^ S.card :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_powerset S)
    let e : {Δ : Finset S4Form // Δ ∈ W} ≃ Fin W.card :=
      Fintype.equivFinOfCardEq (Fintype.card_coe W)
    let M : FinS4Kripke W.card :=
      { acc := fun i j =>
          decide (∀ α : S4Form, .box α ∈ (e.symm i).val → .box α ∈ (e.symm j).val)
        val := fun i q => decide (.var q ∈ (e.symm i).val)
        refl := fun _ => decide_eq_true fun _ h => h
        trans := fun _ _ _ hij hjk =>
          decide_eq_true fun α h => (of_decide_eq_true hjk) α ((of_decide_eq_true hij) α h) }
    have htruth := s4Canonical_truth hWmem e M (fun _ _ => decide_eq_true_iff) (fun _ _ => rfl)
    let i₀ : Fin W.card := e ⟨Δ₀, hΔ₀W⟩
    have hmem := (htruth φ (mem_s4Subforms_self φ) i₀).mp (hsem W.card hm_pos hm_le M i₀)
    simp only [i₀, Equiv.symm_apply_apply] at hmem
    exact hφnotΔ₀ hmem

/-! ### Boxed disjunction property, `S5`/`B` separation, and computable decidability -/

private def glueS4KripkeRoot {m₁ m₂ : ℕ} (M₁ : FinS4Kripke m₁) (M₂ : FinS4Kripke m₂) :
    FinS4Kripke (1 + m₁ + m₂) where
  acc := glueRawRel M₁.acc M₂.acc
  val := glueRawVal M₁.val M₂.val
  refl := glueRaw_refl M₁.refl M₂.refl
  trans := glueRaw_trans M₁.trans M₂.trans

private theorem s4KripkeForces_of_pMorphism {m₁ m₂ : ℕ} (M₁ : FinS4Kripke m₁)
    (M₂ : FinS4Kripke m₂) (emb : Fin m₁ → Fin m₂)
    (hval : ∀ x p, M₂.val (emb x) p = M₁.val x p)
    (hforth : ∀ x y, M₂.acc (emb x) (emb y) = M₁.acc x y)
    (hback : ∀ x v, M₂.acc (emb x) v = true → ∃ y, v = emb y ∧ M₁.acc x y = true)
    (φ : S4Form) (x : Fin m₁) :
    s4KripkeForces M₂ (emb x) φ = s4KripkeForces M₁ x φ := by
  induction φ generalizing x with
  | var p => exact hval x p
  | bot => rfl
  | imp _ _ iha ihb => simp only [s4KripkeForces, iha x, ihb x]
  | box _ iha =>
    rw [s4KripkeForces, s4KripkeForces, decide_eq_decide]
    refine ⟨fun h y hxy => ?_, fun h v hxv => ?_⟩
    · rw [← iha y]
      exact h (emb y) (by rwa [hforth x y])
    · rcases hback x v hxv with ⟨y, rfl, hxy⟩
      rw [iha y]
      exact h y hxy

/-- Modal `S4` boxed disjunction property (`iff`): `⊢_S4 □φ ∨ □ψ` iff `⊢_S4 φ` or `⊢_S4 ψ`. -/
theorem s4_boxed_disjunction_property_iff (φ ψ : S4Form) :
    S4Provable [] (S4Form.s4Or (.box φ) (.box ψ)) ↔ S4Provable [] φ ∨ S4Provable [] ψ := by
  refine ⟨fun hor => disjunction_property_of_fmp
      (Bound := fun χ m => 1 ≤ m ∧ m ≤ 2 ^ χ.s4Subforms.card)
      (fun χ h => (s4_kripke_fmp_completeness_iff χ).mpr fun m h1 h2 => h m ⟨h1, h2⟩)
      fun {m₁ m₂} M₁ M₂ w₁ w₂ => ?_,
    fun h => h.elim
      (fun hφ => (s4_deduction_iff [] (S4Form.box φ).s4Neg (S4Form.box ψ)).mp
        (.mp (s4_exFalso _ (S4Form.box ψ)) (.mp (.ax List.mem_cons_self) (.nec _ hφ))))
      (fun hψ => .mp (.axK [] (S4Form.box ψ) (S4Form.box φ).s4Neg) (.nec [] hψ))⟩
  let G := glueS4KripkeRoot M₁ M₂
  let root : Fin (1 + m₁ + m₂) := ⟨0, Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one m₁) m₂⟩
  have hsound := s4_kripke_soundness G hor root fun _ hm => (List.not_mem_nil hm).elim
  simp only [S4Form.s4Or, S4Form.s4Neg, s4KripkeForces, Bool.or_false, Bool.not_not,
    Bool.or_eq_true, decide_eq_true_eq] at hsound
  rcases glueRaw_branch1 M₁.acc M₂.acc M₁.val M₂.val with ⟨hv1, hr1, hb1⟩
  rcases glueRaw_branch2 M₁.acc M₂.acc M₁.val M₂.val with ⟨hv2, hr2, hb2⟩
  refine hsound.imp (fun hboxφ => ?_) (fun hboxψ => ?_)
  · simpa only [s4KripkeForces_of_pMorphism M₁ G glueEmb₁ hv1 hr1 hb1 φ w₁] using
      hboxφ (glueEmb₁ w₁) (glueRawRel_zero M₁.acc M₂.acc _)
  · simpa only [s4KripkeForces_of_pMorphism M₂ G glueEmb₂ hv2 hr2 hb2 ψ w₂] using
      hboxψ (glueEmb₂ w₂) (glueRawRel_zero M₁.acc M₂.acc _)

private def s4CountermodelS5B : FinS4Kripke 2 where
  acc := fun u v => decide (u.val ≤ v.val)
  val := fun u _ => decide (u.val = 0)
  refl := by decide
  trans := by decide

private def s4ZeroVars : S4Form → S4Form
  | .var _ => .var 0
  | .bot => .bot
  | .imp a b => .imp (s4ZeroVars a) (s4ZeroVars b)
  | .box a => .box (s4ZeroVars a)

private theorem s4Forces_s5b_zeroVars (w : Fin 2) (φ : S4Form) :
    s4KripkeForces s4CountermodelS5B w φ = s4KripkeForces s4CountermodelS5B w (s4ZeroVars φ) := by
  induction φ generalizing w with
  | var _ | bot => rfl
  | imp _ _ iha ihb => simp only [s4ZeroVars, s4KripkeForces, iha w, ihb w]
  | box _ iha =>
    rw [s4ZeroVars, s4KripkeForces, s4KripkeForces, decide_eq_decide]
    exact forall_congr' fun v => imp_congr_right fun _ => by rw [iha v]

private theorem s4_not_provable_of_s5b {φ : S4Form}
    (h : s4KripkeForces s4CountermodelS5B 0 (s4ZeroVars φ) = false) : ¬ S4Provable [] φ :=
  fun hp => by
    have hs := s4_kripke_soundness s4CountermodelS5B hp 0 fun _ hm => (List.not_mem_nil hm).elim
    rw [s4Forces_s5b_zeroVars, h] at hs
    cases hs

/-- Unprovability of the `S5` Euclidean axiom `◇p → □◇p` in `S4`. -/
theorem s4_not_provable_ax5 (p : ℕ) :
    ¬ S4Provable [] (.imp (S4Form.var p).s4Dia (.box (S4Form.var p).s4Dia)) :=
  s4_not_provable_of_s5b (by
    simp only [S4Form.s4Dia, S4Form.s4Neg, s4ZeroVars]
    decide)

/-- Unprovability of the Brouwer symmetry axiom `p → □◇p` in `S4`. -/
theorem s4_not_provable_axB (p : ℕ) :
    ¬ S4Provable [] (.imp (.var p) (.box (S4Form.var p).s4Dia)) :=
  s4_not_provable_of_s5b (by
    simp only [S4Form.s4Dia, S4Form.s4Neg, s4ZeroVars]
    decide)

/-- Computable duplicate-free list of propositional variable indices occurring in an `S4Form`
(used by `s4DecideBool` for compressed valuation bitmasks). -/
@[expose] def S4Form.s4VarList : S4Form → List ℕ
  | .var p => [p]
  | .bot => []
  | .imp φ ψ => φ.s4VarList.foldr
      (fun x acc => if acc.contains x then acc else x :: acc) ψ.s4VarList
  | .box φ => φ.s4VarList

private theorem mem_s4VarList_of_mem_s4Subforms {φ : S4Form} {p : ℕ}
    (h : S4Form.var p ∈ φ.s4Subforms) : p ∈ φ.s4VarList := by
  induction φ with
  | var _ | bot => simp_all [S4Form.s4Subforms, S4Form.s4VarList]
  | imp _ _ iha ihb =>
    simp only [S4Form.s4Subforms, Finset.mem_insert, Finset.mem_union, reduceCtorEq, false_or] at h
    exact (mem_foldr_insertUnique _ _ _).mpr (h.imp iha ihb)
  | box _ iha =>
    simp only [S4Form.s4Subforms, Finset.mem_insert, reduceCtorEq, false_or] at h
    exact iha h

/-- Computable Boolean decision function for `S4Provable [] φ` via exhaustive preorder-Kripke
model checking up to `2 ^ φ.s4Subforms.card` worlds, with valuations compressed to
`Fin φ.s4VarList.length` distinct variables.

Note on complexity: this brute-force finite-model-property procedure enumerates up to
`2 ^ (n² + n · |φ.s4VarList|)` bitmasks per world count `n ≤ 2 ^ |s4Subforms φ|` (worst-case
`O(2 ^ (4 ^ |s4Subforms φ|))`), intended for decidability proofs and tiny formulas rather than
kernel evaluation on large formulas. -/
@[expose] def s4DecideBool (φ : S4Form) : Bool :=
  let vars := φ.s4VarList
  let k := vars.length
  decide (∀ m : Fin (2 ^ φ.s4Subforms.card),
    let n := m.val + 1
    ∀ relMask : Fin (2 ^ (n * n)),
      let acc : Fin n → Fin n → Bool := fun u v => relMask.val.testBit (u.val * n + v.val)
      ∀ (hrefl : ∀ w : Fin n, acc w w = true)
        (htrans : ∀ u v w : Fin n, acc u v = true → acc v w = true → acc u w = true),
      ∀ valMask : Fin (2 ^ (n * k)),
        let val : Fin n → ℕ → Bool := fun u p =>
          match vars.findIdx? (· == p) with
          | some j => valMask.val.testBit (u.val * k + j)
          | none => false
        ∀ w : Fin n,
          s4KripkeForces ⟨acc, val, hrefl, htrans⟩ w φ = true)

private theorem s4KripkeForces_congr_val {m : ℕ} (M₁ M₂ : FinS4Kripke m)
    (hacc : M₁.acc = M₂.acc) (φ : S4Form)
    (hval : ∀ (u : Fin m) (p : ℕ), S4Form.var p ∈ φ.s4Subforms → M₁.val u p = M₂.val u p)
    (w : Fin m) : s4KripkeForces M₁ w φ = s4KripkeForces M₂ w φ := by
  induction φ generalizing w with
  | var p => exact hval w p (Finset.mem_singleton_self _)
  | bot => rfl
  | imp _ _ iha ihb =>
    simp only [s4KripkeForces]
    rw [iha (fun u p hp => hval u p (Finset.mem_insert_of_mem (Finset.mem_union_left _ hp))) w,
      ihb (fun u p hp => hval u p (Finset.mem_insert_of_mem (Finset.mem_union_right _ hp))) w]
  | box _ iha =>
    rw [s4KripkeForces, s4KripkeForces, decide_eq_decide]
    refine forall_congr' fun v => ?_
    rw [hacc, iha (fun u p hp => hval u p (Finset.mem_insert_of_mem hp)) v]

/-- Exact soundness and completeness of the computable modal `S4` decision procedure
`s4DecideBool`. -/
theorem s4DecideBool_eq_true_iff (φ : S4Form) :
    s4DecideBool φ = true ↔ S4Provable [] φ := by
  rw [s4_kripke_fmp_completeness_iff φ, s4DecideBool, decide_eq_true_eq]
  let vars := φ.s4VarList
  constructor
  · intro h m hm1 hm2 M w
    cases m with
    | zero => omega
    | succ r =>
      obtain ⟨relMask, valMask, haccFun, hrefl, htrans, _, hvalEq⟩ :=
        exists_preorder_masks M.acc M.val vars M.refl M.trans
      rw [← h ⟨r, by omega⟩ relMask hrefl htrans valMask w]
      exact (s4KripkeForces_congr_val _ M haccFun φ
        (fun u p hp => hvalEq u p (mem_s4VarList_of_mem_s4Subforms hp)) w).symm
  · intro h m
    dsimp only
    intro relMask hrefl htrans valMask w
    exact h (m.val + 1) (Nat.succ_pos m.val) (Nat.succ_le_of_lt m.isLt) _ w

/-- Computable `Decidable` instance for modal `S4` theoremhood `S4Provable [] φ` backed by
`s4DecideBool` (worst-case doubly exponential in `|s4Subforms φ|`; intended for decidability
proofs and tiny formulas). -/
instance instDecidableS4ProvableNil (φ : S4Form) : Decidable (S4Provable [] φ) :=
  decidable_of_iff (s4DecideBool φ = true) (s4DecideBool_eq_true_iff φ)

/-! ### Gödel–McKinsey–Tarski faithful `IPC ↪ S4` box embedding -/

/-- K. Gödel (1933) and J. C. C. McKinsey and A. Tarski's (1948, exact locators not verified
offline) modal box translation `Proposition ℕ → S4Form`. -/
@[expose] def godelBoxTrans : Proposition ℕ → S4Form
  | .atom p => .box (.var p)
  | .falsum => .bot
  | .and φ ψ => S4Form.s4And (godelBoxTrans φ) (godelBoxTrans ψ)
  | .or φ ψ => S4Form.s4Or (godelBoxTrans φ) (godelBoxTrans ψ)
  | .imp φ ψ => .box (.imp (godelBoxTrans φ) (godelBoxTrans ψ))

private theorem s4_forces_godelBoxTrans_monotone {m : ℕ} (M : FinS4Kripke m) (φ : Proposition ℕ)
    {u v : Fin m} (huv : M.acc u v = true)
    (hu : s4KripkeForces M u (godelBoxTrans φ) = true) :
    s4KripkeForces M v (godelBoxTrans φ) = true := by
  induction φ generalizing u v with
  | atom _ | imp _ _ =>
    rw [godelBoxTrans, s4KripkeForces, decide_eq_true_eq] at hu ⊢
    exact fun w hvw => hu w (M.trans u v w huv hvw)
  | falsum => cases hu
  | and _ _ iha ihb =>
    simp only [godelBoxTrans, S4Form.s4And, S4Form.s4Neg, s4KripkeForces, Bool.or_false,
      Bool.not_or, Bool.not_not, Bool.and_eq_true] at hu ⊢
    exact ⟨iha huv hu.left, ihb huv hu.right⟩
  | or _ _ iha ihb =>
    simp only [godelBoxTrans, S4Form.s4Or, S4Form.s4Neg, s4KripkeForces, Bool.or_false,
      Bool.not_not, Bool.or_eq_true] at hu ⊢
    exact hu.elim (fun ha => Or.inl (iha huv ha)) (fun hb => Or.inr (ihb huv hb))

private theorem s4_forces_godelBoxTrans_eq_ipc {m : ℕ} (M : FinPosetKripke m) (w : Fin m)
    (φ : Proposition ℕ) :
    s4KripkeForces ⟨M.leRel, M.val, M.refl, M.trans⟩ w (godelBoxTrans φ) =
      ipcKripkeForces M w φ := by
  induction φ generalizing w with
  | atom p =>
    rw [godelBoxTrans, s4KripkeForces, ipcKripkeForces]
    cases hval : M.val w p
    · exact decide_eq_false fun h => Bool.noConfusion (hval.symm.trans (h w (M.refl w)))
    · exact decide_eq_true fun v hwv => M.monotone_val w v p hwv hval
  | falsum => rfl
  | and _ _ iha ihb =>
    simp only [godelBoxTrans, S4Form.s4And, S4Form.s4Neg, s4KripkeForces, ipcKripkeForces,
      Bool.or_false, Bool.not_or, Bool.not_not, iha w, ihb w]
  | or _ _ iha ihb =>
    simp only [godelBoxTrans, S4Form.s4Or, S4Form.s4Neg, s4KripkeForces, ipcKripkeForces,
      Bool.or_false, Bool.not_not, iha w, ihb w]
  | imp _ _ iha ihb =>
    rw [godelBoxTrans, s4KripkeForces, ipcKripkeForces, decide_eq_decide]
    exact forall_congr' fun v => imp_congr_right fun _ => by rw [s4KripkeForces_imp_eq_true, iha v,
      ihb v]

/-- Box stability of the Gödel–McKinsey–Tarski translation: `⊢_S4 T(φ) → □T(φ)`. -/
theorem godelBoxTrans_box_stable (φ : Proposition ℕ) :
    S4Provable [] (.imp (godelBoxTrans φ) (.box (godelBoxTrans φ))) := by
  refine (s4_kripke_fmp_completeness_iff _).mpr fun m _ _ M w => ?_
  rw [s4KripkeForces_imp_eq_true, s4KripkeForces, decide_eq_true_eq]
  exact fun hw v hwv => s4_forces_godelBoxTrans_monotone M φ hwv hw

/-- K. Gödel (1933) and J. C. C. McKinsey and A. Tarski's (1948, exact locators not verified
offline) faithful `IPC ↪ S4` embedding (`iff`). -/
theorem godel_mckinsey_tarski_s4_embedding_iff (φ : Proposition ℕ) :
    IPCProvable [] φ ↔ S4Provable [] (godelBoxTrans φ) := by
  constructor
  · intro hipc
    refine (s4_kripke_fmp_completeness_iff (godelBoxTrans φ)).mpr fun m _ _ M w => ?_
    have himp : ∀ (u : Fin m) (a b : Proposition ℕ),
        s4KripkeForces M u (godelBoxTrans (.imp a b)) = true ↔
          ∀ v : Fin m, M.acc u v = true →
            s4KripkeForces M v (godelBoxTrans a) = true →
            s4KripkeForces M v (godelBoxTrans b) = true := fun u a b => by
      rw [godelBoxTrans, s4KripkeForces_box_eq_true]
      exact forall_congr' fun v => imp_congr_right fun _ => s4KripkeForces_imp_eq_true M v _ _
    obtain ⟨hk, hs, hal, har, hai, hol, hor, hoe, hefq⟩ :=
      kripke_forces_ipc_axioms M.acc M.refl M.trans
        (fun u ψ => s4KripkeForces M u (godelBoxTrans ψ))
        (fun _ _ ψ huv hu => s4_forces_godelBoxTrans_monotone M ψ huv hu)
        (fun _ => rfl)
        (fun _ _ _ => by
          simp only [godelBoxTrans, S4Form.s4And, S4Form.s4Neg, s4KripkeForces, Bool.or_false,
            Bool.not_or, Bool.not_not])
        (fun _ _ _ => by
          simp only [godelBoxTrans, S4Form.s4Or, S4Form.s4Neg, s4KripkeForces, Bool.or_false,
            Bool.not_not])
        himp
    have hsound : ∀ {ψ : Proposition ℕ}, IPCProvable [] ψ →
        s4KripkeForces M w (godelBoxTrans ψ) = true := by
      intro ψ h
      induction h with
      | ax hm => cases hm
      | mp _ _ ih₁ ih₂ => exact (himp w _ _).mp ih₁ w (M.refl w) ih₂
      | axK a b => exact hk w a b
      | axS a b c => exact hs w a b c
      | andElimL a b => exact hal w a b
      | andElimR a b => exact har w a b
      | andIntro a b => exact hai w a b
      | orIntroL a b => exact hol w a b
      | orIntroR a b => exact hor w a b
      | orElim a b c => exact hoe w a b c
      | exFalso a => exact hefq w a
    exact hsound hipc
  · intro hs4
    refine (ipc_kripke_fmp_completeness_iff φ).mpr fun m _ _ M w => ?_
    have hs := s4_kripke_soundness ⟨M.leRel, M.val, M.refl, M.trans⟩ hs4 w fun _ hm =>
      (List.not_mem_nil hm).elim
    rwa [s4_forces_godelBoxTrans_eq_ipc M w φ] at hs

end Cslib.Logic.IntuitionisticHeytingAndKripke
