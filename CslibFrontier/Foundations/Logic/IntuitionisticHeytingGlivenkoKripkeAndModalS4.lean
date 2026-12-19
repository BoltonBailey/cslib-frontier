/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Logic.IntuitionisticHeytingGlivenkoKripkeAndModalS4.IPC
public import CslibFrontier.Foundations.Logic.IntuitionisticHeytingGlivenkoKripkeAndModalS4.Kripke
public import CslibFrontier.Foundations.Logic.IntuitionisticHeytingGlivenkoKripkeAndModalS4.ModalS4
public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Frege
public import CslibFrontier.Logics.Propositional.Semantics

import CslibFrontier.Foundations.Logic.IntuitionisticHeytingGlivenkoKripkeAndModalS4.Internal
import Mathlib.Data.Finset.Max

/-!
# Intuitionistic Propositional Calculus, Heyting Completeness, Glivenko, Kripke FMP, and Modal `S4`

Umbrella module and classical `Frege`/`Proposition.eval` bridge for the intuitionistic and modal
propositional logic development:

* `CslibFrontier.Foundations.Logic.IntuitionisticHeytingGlivenkoKripkeAndModalS4.IPC`:
  `IPCProvable`, subformula/variable closure, deduction, weakening, and the computable
  Lindenbaum–Tarski `HeytingAlgebra` on `LindenbaumIPC Γ`;
* `CslibFrontier.Foundations.Logic.IntuitionisticHeytingGlivenkoKripkeAndModalS4.Kripke`:
  finite-poset Kripke semantics, bounded `< 2 ^ |ipcSubforms|` FMP completeness, decidability,
  classical and Dummett countermodels, linear-frame Dummett validity, root-gluing, and the
  disjunction property;
* `CslibFrontier.Foundations.Logic.IntuitionisticHeytingGlivenkoKripkeAndModalS4.ModalS4`:
  modal logic `S4`, bounded `2 ^ |s4Subforms|` preorder-Kripke FMP completeness, boxed disjunction
  property, `S5`/`B` countermodels, decidability, and the Gödel–McKinsey–Tarski `IPC ↪ S4`
  embedding;
* This top-level module: Heyting-algebra soundness and completeness (`ipc_heyting_soundness`,
  `ipc_heyting_completeness_iff`), classical `Frege.IsProof` deduction/weakening and Boolean
  completeness (`frege_bool_completeness_iff`, `frege_boolean_completeness_iff`), V. Glivenko's
  (1929) double-negation theorems (`glivenko_double_negation_iff`, `glivenko_neg_iff`,
  `glivenko_falsum_iff`), and K. Gödel and G. Gentzen's (1933) negative translation
  (`godelGentzenTrans`, `godel_gentzen_negative_translation_iff`).
-/

public section

assert_not_exists Real
assert_not_exists Complex
assert_not_exists TopologicalSpace

namespace Cslib.Logic.IntuitionisticHeytingAndKripke

open Cslib.Logic.PL
open Cslib.Logic.IntuitionisticHeytingAndKripke.Internal

universe u

/-! ### Classical `Frege.IsProof` weakening, deduction, and induction -/

/-- Context weakening for classical `Frege.IsProof` derivability. -/
theorem frege_weaken {Γ Δ : List (Proposition ℕ)} {ψ : Proposition ℕ}
    (hsub : ∀ θ ∈ Γ, θ ∈ Δ) (h : ∃ L, Frege.IsProof Γ L ∧ ψ ∈ L) :
    ∃ L, Frege.IsProof Δ L ∧ ψ ∈ L :=
  let ⟨L, hL, hm⟩ := h
  ⟨L, hL.mono hsub, hm⟩

/-- Deduction theorem for classical `Frege.IsProof` derivability. -/
theorem frege_deduction_iff (Γ : List (Proposition ℕ)) (φ ψ : Proposition ℕ) :
    (∃ L, Frege.IsProof (φ :: Γ) L ∧ ψ ∈ L) ↔
      (∃ L, Frege.IsProof Γ L ∧ Proposition.imp φ ψ ∈ L) := by
  constructor
  · rintro ⟨L, hL, hψ⟩
    have hL' : Frege.IsProof (Γ ++ [φ]) L :=
      hL.mono fun _ hm => by simpa [List.mem_append, or_comm] using hm
    obtain ⟨L', g, hmem⟩ := hL'.deduction Frege.IsProof.nil
    exact ⟨L', g.proof, hmem ψ hψ⟩
  · rintro ⟨L, hL, hmem⟩
    have hL' : Frege.IsProof (φ :: Γ) (φ :: L) :=
      (hL.mono (fun _ hm => List.mem_cons_of_mem φ hm)).hyp List.mem_cons_self
    exact ⟨ψ :: φ :: L, hL'.mp List.mem_cons_self (List.mem_cons_of_mem φ hmem), List.mem_cons_self⟩

private theorem frege_provable_ind {Γ : List (Proposition ℕ)} {P : Proposition ℕ → Prop}
    (hhyp : ∀ {φ}, φ ∈ Γ → P φ)
    (hax : ∀ {φ}, Frege.IsAxiom φ → P φ)
    (hmp : ∀ {φ ψ}, P (.imp φ ψ) → P φ → P ψ)
    {φ : Proposition ℕ} (h : ∃ L, Frege.IsProof Γ L ∧ φ ∈ L) : P φ := by
  rcases h with ⟨L, hL, hφ⟩
  have hall : ∀ ψ ∈ L, P ψ := by
    clear hφ
    induction hL with
    | nil =>
      intro _ hm
      cases hm
    | hyp _ hm ih =>
      intro ψ hψ
      exact (List.mem_cons.mp hψ).elim (fun e => e ▸ hhyp hm) (ih ψ)
    | ax _ ha ih =>
      intro ψ hψ
      exact (List.mem_cons.mp hψ).elim (fun e => e ▸ hax ha) (ih ψ)
    | mp _ h1 h2 ih =>
      intro ψ hψ
      exact (List.mem_cons.mp hψ).elim (fun e => e ▸ hmp (ih _ h2) (ih _ h1)) (ih ψ)
  exact hall φ hφ

private theorem frege_mp {Γ : List (Proposition ℕ)} {φ ψ : Proposition ℕ}
    (h₁ : ∃ L, Frege.IsProof Γ L ∧ Proposition.imp φ ψ ∈ L)
    (h₂ : ∃ L, Frege.IsProof Γ L ∧ φ ∈ L) :
    ∃ L, Frege.IsProof Γ L ∧ ψ ∈ L := by
  rcases h₁ with ⟨L₁, hL₁, hm₁⟩
  rcases h₂ with ⟨L₂, hL₂, hm₂⟩
  exact ⟨ψ :: (L₂ ++ L₁),
    (hL₁.append hL₂).mp (List.mem_append_left _ hm₂) (List.mem_append_right _ hm₁),
    List.mem_cons_self⟩

private theorem frege_of_ipc {Γ : List (Proposition ℕ)} {φ : Proposition ℕ}
    (h : IPCProvable Γ φ) : ∃ L, Frege.IsProof Γ L ∧ φ ∈ L := by
  induction h with
  | ax hm => exact ⟨_, Frege.IsProof.nil.hyp hm, List.mem_cons_self⟩
  | mp _ _ ih₁ ih₂ => exact frege_mp ih₁ ih₂
  | axK a b => exact ⟨_, Frege.IsProof.nil.ax (.k a b), List.mem_cons_self⟩
  | axS a b c => exact ⟨_, Frege.IsProof.nil.ax (.s a b c), List.mem_cons_self⟩
  | andElimL a b => exact ⟨_, Frege.IsProof.nil.ax (.andElimL a b), List.mem_cons_self⟩
  | andElimR a b => exact ⟨_, Frege.IsProof.nil.ax (.andElimR a b), List.mem_cons_self⟩
  | andIntro a b => exact ⟨_, Frege.IsProof.nil.ax (.andIntro a b), List.mem_cons_self⟩
  | orIntroL a b => exact ⟨_, Frege.IsProof.nil.ax (.orIntroL a b), List.mem_cons_self⟩
  | orIntroR a b => exact ⟨_, Frege.IsProof.nil.ax (.orIntroR a b), List.mem_cons_self⟩
  | orElim a b c => exact ⟨_, Frege.IsProof.nil.ax (.orElim a b c), List.mem_cons_self⟩
  | exFalso a =>
    exact (frege_deduction_iff _ _ _).mp
      (frege_mp ⟨_, Frege.IsProof.nil.ax (.dne a), List.mem_cons_self⟩
        (frege_mp ⟨_, Frege.IsProof.nil.ax (.k .falsum a.neg), List.mem_cons_self⟩
          ⟨_, Frege.IsProof.nil.hyp List.mem_cons_self, List.mem_cons_self⟩))

/-! ### Heyting-algebra soundness and Lindenbaum–Tarski completeness -/

/-- Canonical valuation of `φ` in `LindenbaumIPC Γ` equals its equivalence class `[φ]`. -/
theorem lindenbaumIPC_eval_eq_mk (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    Proposition.eval (fun p => (Quotient.mk (ipcEquivSetoid Γ) (.atom p) : LindenbaumIPC Γ)) φ =
      Quotient.mk (ipcEquivSetoid Γ) φ := by
  induction φ with
  | atom _ | falsum => rfl
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
    simp only [Proposition.eval, iha, ihb]
    rfl

private theorem heyting_axS_eq_top {H : Type u} [HeytingAlgebra H] (a b c : H) :
    (a ⇨ (b ⇨ c)) ⇨ ((a ⇨ b) ⇨ (a ⇨ c)) = ⊤ := by
  rw [himp_eq_top_iff, le_himp_iff, le_himp_iff]
  have hbc : (a ⇨ (b ⇨ c)) ⊓ (a ⇨ b) ⊓ a ≤ b ⇨ c :=
    (inf_le_inf_right a inf_le_left).trans himp_inf_le
  have hb : (a ⇨ (b ⇨ c)) ⊓ (a ⇨ b) ⊓ a ≤ b :=
    (inf_le_inf_right a inf_le_right).trans himp_inf_le
  exact (le_inf hb hbc).trans inf_himp_le

private theorem heyting_orElim_eq_top {H : Type u} [HeytingAlgebra H] (a b c : H) :
    (a ⇨ c) ⇨ ((b ⇨ c) ⇨ ((a ⊔ b) ⇨ c)) = ⊤ := by
  rw [himp_eq_top_iff, le_himp_iff, le_himp_iff, inf_sup_left]
  exact sup_le
    ((inf_le_inf_right a inf_le_left).trans himp_inf_le)
    ((inf_le_inf_right b inf_le_right).trans himp_inf_le)

/-- Soundness of `IPCProvable` in every `HeytingAlgebra`. -/
theorem ipc_heyting_soundness {H : Type u} [HeytingAlgebra H] {Γ : List (Proposition ℕ)}
    {φ : Proposition ℕ} (hprov : IPCProvable Γ φ) (v : ℕ → H)
    (hΓ : ∀ ψ ∈ Γ, Proposition.eval v ψ = ⊤) :
    Proposition.eval v φ = ⊤ := by
  induction hprov with
  | ax hm => exact hΓ _ hm
  | mp _ _ ih₁ ih₂ =>
    have hle : Proposition.eval v _ ≤ Proposition.eval v _ := himp_eq_top_iff.mp ih₁
    rw [ih₂] at hle
    exact top_unique hle
  | axK _ _ => exact himp_eq_top_iff.mpr (le_himp_iff.mpr inf_le_left)
  | axS _ _ _ => exact heyting_axS_eq_top _ _ _
  | andElimL _ _ => exact himp_eq_top_iff.mpr inf_le_left
  | andElimR _ _ => exact himp_eq_top_iff.mpr inf_le_right
  | andIntro _ _ => exact himp_eq_top_iff.mpr (le_himp_iff.mpr le_rfl)
  | orIntroL _ _ => exact himp_eq_top_iff.mpr le_sup_left
  | orIntroR _ _ => exact himp_eq_top_iff.mpr le_sup_right
  | orElim _ _ _ => exact heyting_orElim_eq_top _ _ _
  | exFalso _ => exact himp_eq_top_iff.mpr bot_le

/-- Heyting-algebra soundness and Lindenbaum–Tarski completeness of `IPC` (M. H. Stone 1937 /
A. Tarski 1938, `iff`, exact locators not verified offline). -/
theorem ipc_heyting_completeness_iff (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    IPCProvable Γ φ ↔
      ∀ (H : Type) [HeytingAlgebra H] (v : ℕ → H),
        (∀ ψ ∈ Γ, Proposition.eval v ψ = ⊤) → Proposition.eval v φ = ⊤ := by
  constructor
  · intro h H _ v hΓ
    exact ipc_heyting_soundness h v hΓ
  · intro h
    have htop := h (LindenbaumIPC Γ)
      (fun p => Quotient.mk (ipcEquivSetoid Γ) (.atom p)) fun ψ hψ => by
        rw [lindenbaumIPC_eval_eq_mk Γ ψ, lindenbaumIPC_mk_eq_top_iff Γ ψ]
        exact .ax hψ
    rw [lindenbaumIPC_eval_eq_mk Γ φ, lindenbaumIPC_mk_eq_top_iff Γ φ] at htop
    exact htop

/-! ### Classical `Bool` and `BooleanAlgebra` completeness of `Frege.IsProof` -/

private theorem exists_maximal_above {m : ℕ} (M : FinPosetKripke m) (u : Fin m) :
    ∃ v : Fin m, M.leRel u v = true ∧ ∀ x : Fin m, M.leRel v x = true → x = v := by
  let pred : Fin m → Finset (Fin m) := fun y => Finset.univ.filter (M.leRel · y = true)
  let S := Finset.univ.filter (M.leRel u · = true)
  obtain ⟨v, hvS, hmax⟩ := Finset.exists_max_image S (fun y => (pred y).card)
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, M.refl u⟩⟩
  have huv := (Finset.mem_filter.mp hvS).right
  refine ⟨v, huv, fun x hvx => ?_⟩
  by_contra hne
  have hlt : (pred v).card < (pred x).card := Finset.card_lt_card <| Finset.ssubset_iff.mpr
    ⟨x, fun hxv => hne (M.antisymm x v (Finset.mem_filter.mp hxv).right hvx),
      Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_univ x, M.refl x⟩)
        fun z hz => Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, M.trans z v x (Finset.mem_filter.mp hz).right hvx⟩⟩
  have hle := hmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, M.trans u v x huv hvx⟩)
  omega

private theorem ipcKripkeForces_eq_eval_of_max {m : ℕ} (M : FinPosetKripke m) (v : Fin m)
    (hmax : ∀ x : Fin m, M.leRel v x = true → x = v) (ψ : Proposition ℕ) :
    ipcKripkeForces M v ψ = Proposition.eval (M.val v) ψ := by
  induction ψ with
  | atom _ | falsum => rfl
  | and _ _ iha ihb => simp only [ipcKripkeForces, Proposition.eval_and_bool, iha, ihb]
  | or _ _ iha ihb => simp only [ipcKripkeForces, Proposition.eval_or_bool, iha, ihb]
  | imp a b iha ihb =>
    simp only [ipcKripkeForces, Proposition.eval_imp_bool]
    refine Bool.eq_iff_iff.mpr ?_
    rw [decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨fun h => ?_, fun h x hvx hxa => ?_⟩
    · cases ha : Proposition.eval (M.val v) a with
      | false => exact Or.inl rfl
      | true => exact Or.inr (ihb ▸ h v (M.refl v) (iha.trans ha))
    · obtain rfl := hmax x hvx
      exact ihb ▸ h.elim (fun hf => Bool.noConfusion (hf.symm.trans (iha ▸ hxa))) id

/-- Two-valued (`Bool`) soundness and completeness of classical `Frege.IsProof` derivability
(`iff`). -/
theorem frege_bool_completeness_iff (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    (∃ L, Frege.IsProof Γ L ∧ φ ∈ L) ↔
      ∀ v : ℕ → Bool,
        (∀ ψ ∈ Γ, Proposition.eval v ψ = true) → Proposition.eval v φ = true := by
  induction Γ generalizing φ with
  | nil =>
    constructor
    · rintro ⟨L, hL, hm⟩ v _
      exact hL.eval (fun _ h => (List.not_mem_nil h).elim) φ hm
    · intro hval
      have hdneg : IPCProvable [] (ipcDneg φ) := by
        refine (ipc_kripke_fmp_completeness_iff (ipcDneg φ)).mpr fun m _ _ M w => ?_
        rw [ipcDneg, Proposition.neg, Proposition.neg, ipcKripkeForces, decide_eq_true_eq]
        intro u _ hu
        rw [ipcKripkeForces, decide_eq_true_eq] at hu
        obtain ⟨v, huv, hmax⟩ := exists_maximal_above M u
        have hv : ipcKripkeForces M v φ = true :=
          (ipcKripkeForces_eq_eval_of_max M v hmax φ).trans (hval (M.val v) fun _ h =>
            (List.not_mem_nil h).elim)
        exact hu v huv hv
      exact frege_mp ⟨_, Frege.IsProof.nil.ax (.dne φ), List.mem_cons_self⟩ (frege_of_ipc hdneg)
  | cons a Γ ih =>
    rw [frege_deduction_iff, ih]
    constructor
    · intro h v hΓ
      have himp := h v fun ψ hψ => hΓ ψ (List.mem_cons_of_mem a hψ)
      rw [Proposition.eval_imp_bool, hΓ a List.mem_cons_self] at himp
      simpa using himp
    · intro h v hΓ
      rw [Proposition.eval_imp_bool]
      cases ha : Proposition.eval v a with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_or]
        exact h v fun ψ hψ => (List.mem_cons.mp hψ).elim (fun e => e ▸ ha) (hΓ ψ)

private theorem frege_isAxiom_boolean_sound {B : Type u} [BooleanAlgebra B] (v : ℕ → B)
    {φ : Proposition ℕ} (hax : Frege.IsAxiom φ) : Proposition.eval v φ = ⊤ := by
  have hipc : ∀ {ψ : Proposition ℕ}, IPCProvable [] ψ → Proposition.eval v ψ = ⊤ := fun h =>
    ipc_heyting_soundness h v fun _ hm => (List.not_mem_nil hm).elim
  cases hax with
  | k a b => exact hipc (.axK a b)
  | s a b c => exact hipc (.axS a b c)
  | dne a =>
    change ((Proposition.eval v a ⇨ ⊥) ⇨ ⊥) ⇨ Proposition.eval v a = ⊤
    rw [himp_bot, himp_bot, compl_compl, himp_self]
  | andElimL a b => exact hipc (.andElimL a b)
  | andElimR a b => exact hipc (.andElimR a b)
  | andIntro a b => exact hipc (.andIntro a b)
  | orIntroL a b => exact hipc (.orIntroL a b)
  | orIntroR a b => exact hipc (.orIntroR a b)
  | orElim a b c => exact hipc (.orElim a b c)

/-- Boolean-algebra soundness and completeness of classical `Frege.IsProof` derivability
(`iff`). -/
theorem frege_boolean_completeness_iff (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    (∃ L, Frege.IsProof Γ L ∧ φ ∈ L) ↔
      ∀ (B : Type) [BooleanAlgebra B] (v : ℕ → B),
        (∀ ψ ∈ Γ, Proposition.eval v ψ = ⊤) → Proposition.eval v φ = ⊤ := by
  constructor
  · intro h B _ v hΓ
    refine frege_provable_ind (fun hm => hΓ _ hm) (frege_isAxiom_boolean_sound v) ?_ h
    intro a b ih₁ ih₂
    have hle : Proposition.eval v a ≤ Proposition.eval v b := himp_eq_top_iff.mp ih₁
    rw [ih₂] at hle
    exact top_unique hle
  · intro h
    exact (frege_bool_completeness_iff Γ φ).mpr fun v hΓ => h Bool v hΓ

/-! ### Glivenko's double-negation theorems and Gödel–Gentzen negative translation -/

private theorem ipc_weaken_nil {Γ : List (Proposition ℕ)} {φ : Proposition ℕ}
    (h : IPCProvable [] φ) : IPCProvable Γ φ :=
  ipc_weaken (fun _ hm => (List.not_mem_nil hm).elim) h

private theorem ipc_dneg_intro {Γ : List (Proposition ℕ)} {φ : Proposition ℕ}
    (h : IPCProvable Γ φ) : IPCProvable Γ (ipcDneg φ) :=
  (ipc_deduction_iff Γ φ.neg .falsum).mp
    (.mp (.ax List.mem_cons_self) (hilbert_weaken_cons ipc_weaken h))

private theorem ipc_contra {Γ : List (Proposition ℕ)} {φ ψ : Proposition ℕ}
    (h : IPCProvable Γ (.imp φ ψ)) : IPCProvable Γ (.imp ψ.neg φ.neg) :=
  (ipc_deduction_iff Γ ψ.neg φ.neg).mp
    (hilbert_imp_trans ipc_deduction_iff .ax .mp ipc_weaken (hilbert_weaken_cons ipc_weaken h)
      (.ax List.mem_cons_self))

private theorem ipc_tneg_elim {Γ : List (Proposition ℕ)} (φ : Proposition ℕ) :
    IPCProvable Γ (.imp (ipcDneg φ.neg) φ.neg) :=
  ipc_contra ((ipc_deduction_iff Γ φ (ipcDneg φ)).mp (ipc_dneg_intro (.ax List.mem_cons_self)))

private theorem ipc_dneg_bot (Γ : List (Proposition ℕ)) :
    IPCProvable Γ (.imp (ipcDneg .falsum) .falsum) :=
  (ipc_deduction_iff Γ (ipcDneg .falsum) .falsum).mp
    (.mp (.ax List.mem_cons_self)
      ((ipc_deduction_iff _ .falsum .falsum).mp (.ax List.mem_cons_self)))

private theorem ipc_dneg_mp {Γ : List (Proposition ℕ)} {φ ψ : Proposition ℕ}
    (hf : IPCProvable Γ (ipcDneg (.imp φ ψ))) (hx : IPCProvable Γ (ipcDneg φ)) :
    IPCProvable Γ (ipcDneg ψ) := by
  apply (ipc_deduction_iff Γ ψ.neg .falsum).mp
  have hnimp : IPCProvable (ψ.neg :: Γ) (Proposition.imp φ ψ).neg := by
    apply (ipc_deduction_iff _ _ _).mp
    have hnφ : IPCProvable (Proposition.imp φ ψ :: ψ.neg :: Γ) φ.neg :=
      hilbert_imp_trans ipc_deduction_iff .ax .mp ipc_weaken
        (.ax List.mem_cons_self) (.ax (List.mem_cons_of_mem _ List.mem_cons_self))
    exact .mp (hilbert_weaken_cons ipc_weaken (hilbert_weaken_cons ipc_weaken hx)) hnφ
  exact .mp (hilbert_weaken_cons ipc_weaken hf) hnimp

private theorem ipc_dneg_dne (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    IPCProvable Γ (ipcDneg (.imp (ipcDneg φ) φ)) := by
  apply (ipc_deduction_iff Γ _ .falsum).mp
  have hnφ : IPCProvable ((Proposition.imp (ipcDneg φ) φ).neg :: Γ) φ.neg :=
    hilbert_imp_trans ipc_deduction_iff .ax .mp ipc_weaken
      (.axK φ (ipcDneg φ)) (.ax List.mem_cons_self)
  have hdne : IPCProvable ((Proposition.imp (ipcDneg φ) φ).neg :: Γ) (.imp (ipcDneg φ) φ) :=
    (ipc_deduction_iff _ _ _).mp
      (.mp (.exFalso φ) (.mp (.ax List.mem_cons_self) (hilbert_weaken_cons ipc_weaken hnφ)))
  exact .mp (.ax List.mem_cons_self) hdne

private theorem ipc_dneg_of_frege_ax {Γ : List (Proposition ℕ)} {φ : Proposition ℕ}
    (hax : Frege.IsAxiom φ) : IPCProvable Γ (ipcDneg φ) := by
  cases hax with
  | k a b => exact ipc_dneg_intro (.axK a b)
  | s a b c => exact ipc_dneg_intro (.axS a b c)
  | dne a => exact ipc_dneg_dne Γ a
  | andElimL a b => exact ipc_dneg_intro (.andElimL a b)
  | andElimR a b => exact ipc_dneg_intro (.andElimR a b)
  | andIntro a b => exact ipc_dneg_intro (.andIntro a b)
  | orIntroL a b => exact ipc_dneg_intro (.orIntroL a b)
  | orIntroR a b => exact ipc_dneg_intro (.orIntroR a b)
  | orElim a b c => exact ipc_dneg_intro (.orElim a b c)

/-- V. Glivenko's double-negation theorem (1929, `iff`, exact locator not verified offline):
`Γ ⊢_CPC φ` iff `Γ ⊢_IPC ¬¬φ`. -/
theorem glivenko_double_negation_iff (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    (∃ L, Frege.IsProof Γ L ∧ φ ∈ L) ↔ IPCProvable Γ (ipcDneg φ) := by
  constructor
  · exact frege_provable_ind (fun hm => ipc_dneg_intro (.ax hm)) ipc_dneg_of_frege_ax ipc_dneg_mp
  · intro h
    refine (frege_bool_completeness_iff Γ φ).mpr fun v hΓ => ?_
    have hnn := ipc_heyting_soundness h v hΓ
    simp only [ipcDneg, Proposition.neg, Proposition.eval_imp_bool,
      Proposition.eval_bot_bool] at hnn
    cases hφ : Proposition.eval v φ <;> simp_all

/-- Glivenko's theorem for negated formulas: `Γ ⊢_CPC ¬φ` iff `Γ ⊢_IPC ¬φ`. -/
theorem glivenko_neg_iff (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    (∃ L, Frege.IsProof Γ L ∧ φ.neg ∈ L) ↔ IPCProvable Γ φ.neg :=
  ⟨fun h => .mp (ipc_tneg_elim φ) ((glivenko_double_negation_iff Γ φ.neg).mp h), frege_of_ipc⟩

/-- Glivenko's equiconsistency theorem: `Γ ⊢_CPC ⊥` iff `Γ ⊢_IPC ⊥`. -/
theorem glivenko_falsum_iff (Γ : List (Proposition ℕ)) :
    (∃ L, Frege.IsProof Γ L ∧ .falsum ∈ L) ↔ IPCProvable Γ .falsum :=
  ⟨fun h => .mp (ipc_dneg_bot Γ) ((glivenko_double_negation_iff Γ .falsum).mp h), frege_of_ipc⟩

/-- K. Gödel and G. Gentzen's (1933, exact locators not verified offline) negative translation
`Proposition ℕ → Proposition ℕ`. -/
@[expose] def godelGentzenTrans : Proposition ℕ → Proposition ℕ
  | .atom p => ipcDneg (.atom p)
  | .falsum => .falsum
  | .and φ ψ => .and (godelGentzenTrans φ) (godelGentzenTrans ψ)
  | .or φ ψ => (Proposition.and (godelGentzenTrans φ).neg (godelGentzenTrans ψ).neg).neg
  | .imp φ ψ => .imp (godelGentzenTrans φ) (godelGentzenTrans ψ)

/-- Double-negation stability in `IPC` of `godelGentzenTrans φ`. -/
theorem godelGentzenTrans_dneg_stable (φ : Proposition ℕ) :
    IPCProvable [] (.imp (ipcDneg (godelGentzenTrans φ)) (godelGentzenTrans φ)) := by
  induction φ with
  | atom p => exact ipc_tneg_elim (Proposition.atom p).neg
  | falsum => exact ipc_dneg_bot []
  | and a b iha ihb =>
    apply (ipc_deduction_iff _ _ _).mp
    have hnn : IPCProvable [ipcDneg (godelGentzenTrans (.and a b))]
        (ipcDneg (.and (godelGentzenTrans a) (godelGentzenTrans b))) := .ax List.mem_cons_self
    have ha := IPCProvable.mp (ipc_weaken_nil iha)
      (.mp (ipc_contra (ipc_contra (.andElimL _ _))) hnn)
    have hb := IPCProvable.mp (ipc_weaken_nil ihb)
      (.mp (ipc_contra (ipc_contra (.andElimR _ _))) hnn)
    exact .mp (.mp (.andIntro _ _) ha) hb
  | or a b _ _ =>
    exact ipc_tneg_elim (.and (godelGentzenTrans a).neg (godelGentzenTrans b).neg)
  | imp a b _ ihb =>
    apply (ipc_deduction_iff _ _ _).mp
    apply (ipc_deduction_iff _ _ _).mp
    have hnn : IPCProvable [godelGentzenTrans a, ipcDneg (godelGentzenTrans (.imp a b))]
        (ipcDneg (.imp (godelGentzenTrans a) (godelGentzenTrans b))) :=
      .ax (List.mem_cons_of_mem _ List.mem_cons_self)
    exact .mp (ipc_weaken_nil ihb) (ipc_dneg_mp hnn (ipc_dneg_intro (.ax List.mem_cons_self)))

private theorem godelGentzenTrans_eval_bool (v : ℕ → Bool) (ψ : Proposition ℕ) :
    Proposition.eval v (godelGentzenTrans ψ) = Proposition.eval v ψ := by
  induction ψ with
  | atom p =>
    simp only [godelGentzenTrans, ipcDneg, Proposition.neg, Proposition.eval_imp_bool,
      Proposition.eval_atom_bool, Proposition.eval_bot_bool]
    cases v p <;> decide
  | falsum => rfl
  | and _ _ iha ihb => simp only [godelGentzenTrans, Proposition.eval_and_bool, iha, ihb]
  | or a b iha ihb =>
    simp only [godelGentzenTrans, Proposition.neg, Proposition.eval_imp_bool,
      Proposition.eval_and_bool, Proposition.eval_or_bool, Proposition.eval_bot_bool, iha, ihb]
    cases Proposition.eval v a <;> cases Proposition.eval v b <;> decide
  | imp _ _ iha ihb => simp only [godelGentzenTrans, Proposition.eval_imp_bool, iha, ihb]

/-- Classical equivalence of `φ` and `godelGentzenTrans φ` in `Frege.IsProof`. -/
theorem godelGentzenTrans_frege_equiv (φ : Proposition ℕ) :
    (∃ L, Frege.IsProof [] L ∧ Proposition.imp φ (godelGentzenTrans φ) ∈ L) ∧
      (∃ L, Frege.IsProof [] L ∧ Proposition.imp (godelGentzenTrans φ) φ ∈ L) := by
  constructor <;>
    refine (frege_bool_completeness_iff [] _).mpr fun v _ => ?_ <;>
    simp only [Proposition.eval_imp_bool, godelGentzenTrans_eval_bool] <;>
    cases Proposition.eval v φ <;> decide

private theorem godelGentzenTrans_of_frege_ax {Γ : List (Proposition ℕ)} {φ : Proposition ℕ}
    (hax : Frege.IsAxiom φ) : IPCProvable Γ (godelGentzenTrans φ) := by
  cases hax with
  | k a b => exact .axK (godelGentzenTrans a) (godelGentzenTrans b)
  | s a b c => exact .axS (godelGentzenTrans a) (godelGentzenTrans b) (godelGentzenTrans c)
  | dne a => exact ipc_weaken_nil (godelGentzenTrans_dneg_stable a)
  | andElimL a b => exact .andElimL (godelGentzenTrans a) (godelGentzenTrans b)
  | andElimR a b => exact .andElimR (godelGentzenTrans a) (godelGentzenTrans b)
  | andIntro a b => exact .andIntro (godelGentzenTrans a) (godelGentzenTrans b)
  | orIntroL a b =>
    exact (ipc_deduction_iff _ _ _).mp ((ipc_deduction_iff _ _ _).mp
      (.mp (.mp (.andElimL _ _) (.ax List.mem_cons_self))
        (.ax (List.mem_cons_of_mem _ List.mem_cons_self))))
  | orIntroR a b =>
    exact (ipc_deduction_iff _ _ _).mp ((ipc_deduction_iff _ _ _).mp
      (.mp (.mp (.andElimR _ _) (.ax List.mem_cons_self))
        (.ax (List.mem_cons_of_mem _ List.mem_cons_self))))
  | orElim a b c =>
    apply (ipc_deduction_iff _ _ _).mp
    apply (ipc_deduction_iff _ _ _).mp
    apply (ipc_deduction_iff _ _ _).mp
    apply IPCProvable.mp (ipc_weaken_nil (godelGentzenTrans_dneg_stable c))
    apply (ipc_deduction_iff _ _ _).mp
    exact .mp (.ax (φ := godelGentzenTrans (.or a b)) (by simp))
      (.mp (.mp (.andIntro _ _)
        (hilbert_imp_trans ipc_deduction_iff .ax .mp ipc_weaken
          (.ax (φ := .imp (godelGentzenTrans a) (godelGentzenTrans c))
            (by simp [godelGentzenTrans]))
          (.ax (φ := (godelGentzenTrans c).neg) (by simp))))
        (hilbert_imp_trans ipc_deduction_iff .ax .mp ipc_weaken
          (.ax (φ := .imp (godelGentzenTrans b) (godelGentzenTrans c))
            (by simp [godelGentzenTrans]))
          (.ax (φ := (godelGentzenTrans c).neg) (by simp))))

/-- K. Gödel and G. Gentzen's negative translation theorem (1933, `iff`, exact locators not
verified offline): `Γ ⊢_CPC φ` iff `Γ^g ⊢_IPC φ^g`. -/
theorem godel_gentzen_negative_translation_iff (Γ : List (Proposition ℕ)) (φ : Proposition ℕ) :
    (∃ L, Frege.IsProof Γ L ∧ φ ∈ L) ↔
      IPCProvable (Γ.map godelGentzenTrans) (godelGentzenTrans φ) := by
  constructor
  · exact frege_provable_ind (fun hm => .ax (List.mem_map_of_mem hm))
      godelGentzenTrans_of_frege_ax .mp
  · intro h
    refine (frege_bool_completeness_iff Γ φ).mpr fun v hΓ => ?_
    rw [← godelGentzenTrans_eval_bool v φ]
    refine ipc_heyting_soundness h v fun θ hθ => ?_
    rcases List.mem_map.mp hθ with ⟨ψ, hψ, rfl⟩
    rw [godelGentzenTrans_eval_bool v ψ]
    exact hΓ ψ hψ

end Cslib.Logic.IntuitionisticHeytingAndKripke
