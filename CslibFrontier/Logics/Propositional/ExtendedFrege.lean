/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Logics.Propositional.Frege.Completeness
public import CslibFrontier.Logics.Propositional.Frege.Resolution
import CslibFrontier.Computability.Circuit.FanIn

/-!
# Extended Frege proofs

An **Extended Frege (`EF`)** proof system [Cook and Reckhow][CookReckhow1979] extends a Frege
system with the *extension rule*, which introduces a fresh propositional atom `v` as an
abbreviation for an arbitrary formula `ψ` via the biconditional `v ↔ ψ`
(`Cslib.Logic.PL.Frege.Formula.iff`). Freshness requires that `v` does not occur in the defining
formula `ψ`, in any hypothesis in `Γ`, in the target formula `φ`, or in any earlier line of the
derivation (`Cslib.Logic.PL.EF.IsProof`).

Standard proof complexity measures `EF` derivations by their **total symbol size**
(`Cslib.Logic.PL.Frege.proofSize`), summing the formula node count `Cslib.Logic.PL.Proposition.size`
across all lines of the derivation.

This module establishes the syntax, symbol-size measures, soundness, implicational completeness,
Frege embedding/cut, and Boolean circuit wire-extension compilation of Extended Frege atop
`Cslib.Logic.PL.Frege`:

* **Soundness and completeness** (`Cslib.Logic.PL.EF.IsProof.exists_eval`,
  `Cslib.Logic.PL.EF.IsProof.eval`, `Cslib.Logic.PL.EF.exists_isProof_iff_forall_eval`): any
  truth assignment satisfying `Γ` updates inductively along the fresh extension atoms so that every
  proof line evaluates to `true` while preserving the assignment on all atoms of `Γ` and `φ`.
  Consequently, `EF` is sound and implicationally complete, and refutes exactly the unsatisfiable
  CNFs (`Cslib.Logic.PL.CNF.not_satisfiable_of_ef`,
  `Cslib.Logic.PL.CNF.exists_ef_refutation_iff_not_satisfiable`).
* **`Frege ⊆ EF` embedding and cut** (`Cslib.Logic.PL.Frege.IsProof.toEF`,
  `Cslib.Logic.PL.EF.IsProof.cut_frege`): every Frege proof embeds into `EF` with identical lines
  and symbol size, and any Frege derivation from `Γ ++ Δ` replays on top of an `EF` derivation
  already containing `Δ`.
* **Boolean circuit wire-extension compilation** (`Cslib.Logic.PL.EF.circuitExtLines`,
  `Cslib.Logic.PL.EF.isProof_circuitExtLines`,
  `Cslib.Logic.PL.EF.eval_circuitExtLines_iff_eq_trace`): a straight-line De Morgan Boolean program
  with `g` shared gates compiles into `g` extension axioms of total symbol size at most `11 * g`
  whose satisfying valuations are precisely those carrying the circuit trace on every wire.

## Main definitions

* `Cslib.Logic.PL.EF.IsProof`: Extended Frege derivations of target `φ` from hypotheses `Γ`.
* `Cslib.Logic.PL.EF.DerivableInSize`, `Cslib.Logic.PL.EF.RefutableInSize`: derivability and
  refutability within a symbol-size budget (`Cslib.Logic.PL.Frege.proofSize`).
* `Cslib.Logic.PL.EF.gateFormula`, `Cslib.Logic.PL.EF.circuitExtLines`: wire-extension axioms for a
  De Morgan straight-line Boolean program.

## Main results

* `Cslib.Logic.PL.EF.IsProof.exists_eval`, `Cslib.Logic.PL.EF.IsProof.eval`,
  `Cslib.Logic.PL.EF.exists_isProof_iff_forall_eval`: soundness and implicational completeness of
  Extended Frege.
* `Cslib.Logic.PL.CNF.not_satisfiable_of_ef`,
  `Cslib.Logic.PL.CNF.exists_ef_refutation_iff_not_satisfiable`: CNF refutation soundness and
  completeness.
* `Cslib.Logic.PL.Frege.IsProof.toEF`, `Cslib.Logic.PL.EF.IsProof.cut_frege`: exact embedding of
  Frege into `EF` and replay of Frege proofs over `EF` extension prefixes.
* `Cslib.Logic.PL.EF.isProof_circuitExtLines`, `Cslib.Logic.PL.EF.proofSize_circuitExtLines_le`,
  `Cslib.Logic.PL.EF.eval_circuitExtLines_iff_eq_trace`: linear-symbol-size `EF` wire extensions
  for Boolean circuits with exact semantic equivalence.

## References

* [S. A. Cook, R. A. Reckhow, *The relative efficiency of propositional proof
  systems*][CookReckhow1979]
-/

public section

namespace Cslib.Logic.PL

open Cslib.Circuits Frege Frege.Formula

/-! ### Extended Frege derivations and symbol size -/

namespace EF

variable {V : Type*}

/-- **Extended Frege (`EF`) proofs** of a target formula `φ` from hypotheses `Γ`
[Cook and Reckhow][CookReckhow1979], listed from the last line to the first. Besides hypotheses,
Frege axiom instances, and modus ponens, the extension rule introduces `v ↔ ψ`
(`Formula.iff (var v) ψ`) for a fresh atom `v` that does not occur in `ψ`, in any hypothesis of
`Γ`, in the target formula `φ`, or in any earlier line of `L`. -/
inductive IsProof (Γ : List (Formula V)) (φ : Formula V) : List (Formula V) → Prop
  /-- The empty derivation. -/
  | nil : IsProof Γ φ []
  /-- A hypothesis from `Γ` added as a new line. -/
  | hyp {L : List (Formula V)} {ψ : Formula V} :
      IsProof Γ φ L → ψ ∈ Γ → IsProof Γ φ (ψ :: L)
  /-- A Frege axiom instance added as a new line. -/
  | ax {L : List (Formula V)} {ψ : Formula V} :
      IsProof Γ φ L → Frege.IsAxiom ψ → IsProof Γ φ (ψ :: L)
  /-- Modus ponens from two earlier lines `ψ` and `ψ → χ`. -/
  | mp {L : List (Formula V)} {ψ χ : Formula V} :
      IsProof Γ φ L → ψ ∈ L → imp ψ χ ∈ L → IsProof Γ φ (χ :: L)
  /-- Cook–Reckhow extension axiom `v ↔ ψ` introducing a fresh atom `v`. -/
  | ext {L : List (Formula V)} {v : V} {ψ : Formula V} :
      IsProof Γ φ L → v ∉ ψ.atoms → (∀ γ ∈ Γ, v ∉ γ.atoms) → v ∉ φ.atoms →
        (∀ χ ∈ L, v ∉ χ.atoms) → IsProof Γ φ (Formula.iff (var v) ψ :: L)

/-- `φ` has an Extended Frege proof from `Γ` of total symbol size (sum of `Proposition.size` over
all lines, `Frege.proofSize`) at most `s`. -/
@[expose] def DerivableInSize (Γ : List (Formula V)) (φ : Formula V) (s : ℕ) : Prop :=
  ∃ L, IsProof Γ φ L ∧ φ ∈ L ∧ proofSize L ≤ s

/-- `Γ` has an Extended Frege refutation (a proof of `⊥`) of total symbol size (sum of
`Proposition.size` over all lines, `Frege.proofSize`) at most `s`. -/
abbrev RefutableInSize (Γ : List (Formula V)) (s : ℕ) : Prop :=
  DerivableInSize Γ ⊥ s

/-- Raising the symbol-size budget preserves `EF.DerivableInSize`. -/
theorem DerivableInSize.mono {Γ : List (Formula V)} {φ : Formula V} {s t : ℕ}
    (h : DerivableInSize Γ φ s) (hst : s ≤ t) : DerivableInSize Γ φ t :=
  let ⟨L, hL, hφ, hs⟩ := h
  ⟨L, hL, hφ, hs.trans hst⟩

/-! ### Soundness -/

/-- **Inductive assignment extension for Extended Frege**: given an `EF` derivation `L` of target
`φ` from `Γ` and any truth assignment `σ` satisfying `Γ`, there exists a truth assignment `σ'`
agreeing with `σ` on all atoms of `φ` and `Γ` such that every line of `L` evaluates to `true`
under `σ'`. -/
theorem IsProof.exists_eval {Γ L : List (Formula V)} {φ : Formula V} (h : IsProof Γ φ L)
    {σ : V → Bool} (hσ : ∀ γ ∈ Γ, γ.eval σ = true) :
    ∃ σ' : V → Bool,
      (∀ u, (u ∈ φ.atoms ∨ ∃ γ ∈ Γ, u ∈ γ.atoms) → σ' u = σ u) ∧
      ∀ χ ∈ L, χ.eval σ' = true := by
  classical
  induction h with
  | nil => exact ⟨σ, fun _ _ => rfl, by simp⟩
  | @hyp L ψ _ hψ ih =>
    obtain ⟨σ', hagree, hL⟩ := ih
    refine ⟨σ', hagree, List.forall_mem_cons.2 ⟨?_, hL⟩⟩
    rw [Proposition.eval_congr fun u hu => hagree u (.inr ⟨ψ, hψ, hu⟩)]
    exact hσ ψ hψ
  | @ax L ψ _ hψ ih =>
    obtain ⟨σ', hagree, hL⟩ := ih
    exact ⟨σ', hagree, List.forall_mem_cons.2 ⟨hψ.eval σ', hL⟩⟩
  | @mp L ψ χ _ h₁ h₂ ih =>
    obtain ⟨σ', hagree, hL⟩ := ih
    have e₁ := hL ψ h₁
    have e₂ := hL (imp ψ χ) h₂
    simp only [Proposition.eval_imp_bool, e₁, Bool.not_true, Bool.false_or] at e₂
    exact ⟨σ', hagree, List.forall_mem_cons.2 ⟨e₂, hL⟩⟩
  | @ext L v ψ _ hvψ hvΓ hvφ hvL ih =>
    obtain ⟨σ', hagree, hL⟩ := ih
    refine ⟨Function.update σ' v (ψ.eval σ'), fun u hu => ?_,
      List.forall_mem_cons.2 ⟨?_, fun χ hχ => ?_⟩⟩
    · have huv : u ≠ v := by
        rcases hu with huφ | ⟨γ, hγ, huγ⟩
        · exact fun h => hvφ (h ▸ huφ)
        · exact fun h => hvΓ γ hγ (h ▸ huγ)
      rw [Function.update_of_ne huv, hagree u hu]
    · have hψ_eq : ψ.eval (Function.update σ' v (ψ.eval σ')) = ψ.eval σ' :=
        Proposition.eval_congr fun u hu =>
          Function.update_of_ne (fun h : u = v => hvψ (h ▸ hu)) _ _
      simp [Formula.eval_iff, hψ_eq]
    · rw [Proposition.eval_congr fun u hu =>
        Function.update_of_ne (fun h : u = v => hvL χ hχ (h ▸ hu)) _ _]
      exact hL χ hχ

/-- **Soundness of Extended Frege**: if `L` is an `EF` proof of `φ` from `Γ` containing `φ`, then
every assignment satisfying `Γ` also satisfies `φ`. -/
theorem IsProof.eval {Γ L : List (Formula V)} {φ : Formula V} (h : IsProof Γ φ L) (hφ : φ ∈ L)
    {σ : V → Bool} (hσ : ∀ γ ∈ Γ, γ.eval σ = true) : φ.eval σ = true := by
  obtain ⟨σ', hagree, hL⟩ := h.exists_eval hσ
  rw [← Proposition.eval_congr fun u hu => hagree u (.inl hu)]
  exact hL φ hφ

/-- An Extended Frege refutation of `Γ` rules out any assignment satisfying every formula of `Γ`. -/
theorem RefutableInSize.not_exists_eval {Γ : List (Formula V)} {s : ℕ} (h : RefutableInSize Γ s) :
    ¬ ∃ σ : V → Bool, ∀ γ ∈ Γ, γ.eval σ = true := by
  rintro ⟨σ, hσ⟩
  obtain ⟨L, hL, hbot, -⟩ := h
  have := hL.eval hbot hσ
  simp at this

private theorem mem_atoms_of_mem_atoms_subst_var_comp {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {ψ : Formula α} {v : α}
    (hv : f v ∈ (ψ.subst (var ∘ f)).atoms) : v ∈ ψ.atoms := by
  obtain ⟨a, ha, hva⟩ := (Frege.mem_atoms_subst_iff _ ψ (f v)).1 hv
  simp only [Function.comp_apply, Proposition.atoms, List.mem_singleton] at hva
  exact hf hva ▸ ha

/-- **Injective atom relabelling with hypothesis/target change for Extended Frege**: mapping an
injective `f : α → β` across proof lines preserves `EF.IsProof` for any new hypotheses `Γ'` and
target `φ'` containing the mapped hypotheses `Γ` and avoiding `f v` whenever `v` is fresh for `Γ`
and `φ`. -/
theorem IsProof.mapAtoms_to {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {Γ L : List (Formula α)} {φ : Formula α} (h : IsProof Γ φ L)
    {Γ' : List (Formula β)} {φ' : Formula β}
    (hΓ_sub : ∀ γ ∈ Γ, γ.subst (var ∘ f) ∈ Γ')
    (hΓ_fresh : ∀ v, (∀ γ ∈ Γ, v ∉ γ.atoms) → v ∉ φ.atoms → ∀ γ' ∈ Γ', f v ∉ γ'.atoms)
    (hφ_fresh : ∀ v, (∀ γ ∈ Γ, v ∉ γ.atoms) → v ∉ φ.atoms → f v ∉ φ'.atoms) :
    IsProof Γ' φ' (L.map (Proposition.subst (var ∘ f))) := by
  induction h with
  | nil => exact .nil
  | hyp _ hψ ih => exact ih.hyp (hΓ_sub _ hψ)
  | ax _ hax ih => exact ih.ax (hax.subst _)
  | mp _ h₁ h₂ ih => exact ih.mp (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
  | @ext L₀ v ψ _ hvψ hvΓ hvφ hvL ih =>
    simp only [List.map_cons, Frege.subst_iff]
    refine ih.ext (fun hv => hvψ (mem_atoms_of_mem_atoms_subst_var_comp hf hv))
      (hΓ_fresh v hvΓ hvφ) (hφ_fresh v hvΓ hvφ) ?_
    intro χ' hχ' hv
    obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hχ'
    exact hvL χ hχ (mem_atoms_of_mem_atoms_subst_var_comp hf hv)

/-- **Injective atom relabelling for Extended Frege**: mapping an injective `f : α → β` across
hypotheses, target, and proof lines preserves `EF.IsProof`. -/
theorem IsProof.mapAtoms {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {Γ L : List (Formula α)} {φ : Formula α} (h : IsProof Γ φ L) :
    IsProof (Γ.map (Proposition.subst (var ∘ f))) (φ.subst (var ∘ f))
      (L.map (Proposition.subst (var ∘ f))) := by
  refine h.mapAtoms_to hf (fun _ hγ => List.mem_map_of_mem hγ) (fun v hvΓ _ γ' hγ' hv => ?_)
    (fun v _ hvφ hv => hvφ (mem_atoms_of_mem_atoms_subst_var_comp hf hv))
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hγ'
  exact hvΓ γ hγ (mem_atoms_of_mem_atoms_subst_var_comp hf hv)

/-- **Linear-size partial constant substitution for closed `EF` proofs**: in any `EF` proof of a
target formula `φ` from no hypotheses (`Γ = []`), substituting Boolean constants (`⊤` / `⊥`) on
any subset of the target atoms `φ.atoms` (leaving all other atoms unchanged) yields a valid
`EF` proof of `φ.subst σ` of symbol size at most `3 * proofSize L`. -/
theorem IsProof.subst_const {V : Type*} {φ : Formula V} {L : List (Formula V)}
    (h : IsProof [] φ L) (σ : V → Formula V)
    (hconst : ∀ v, σ v = var v ∨ (v ∈ φ.atoms ∧ ∃ b : Bool, σ v = boolConst b)) :
    IsProof [] (φ.subst σ) (L.map (Proposition.subst σ)) ∧
      proofSize (L.map (Proposition.subst σ)) ≤ 3 * proofSize L := by
  have hnotmem : ∀ (ψ : Formula V) (v : V), v ∉ φ.atoms → v ∉ ψ.atoms →
      v ∉ (ψ.subst σ).atoms := by
    intro ψ v hvφ hvψ hmem
    obtain ⟨a, ha, hva⟩ := (Frege.mem_atoms_subst_iff σ ψ v).1 hmem
    rcases hconst a with hvar | ⟨-, b, hb⟩
    · rw [hvar, Proposition.atoms, List.mem_singleton] at hva
      exact hvψ (hva ▸ ha)
    · rw [hb, atoms_boolConst] at hva
      cases hva
  have hproof : IsProof [] (φ.subst σ) (L.map (Proposition.subst σ)) := by
    induction h with
    | nil => exact .nil
    | hyp _ hψ _ => cases hψ
    | ax _ hax ih => exact ih.ax (hax.subst σ)
    | mp _ h₁ h₂ ih => exact ih.mp (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
    | @ext L₀ v ψ _ hvψ _ hvφ hvL ih =>
      simp only [List.map_cons, Frege.subst_iff]
      have hσv : (var v).subst σ = var v := (hconst v).elim id fun ⟨hm, _⟩ => absurd hm hvφ
      rw [hσv]
      refine ih.ext (hnotmem ψ v hvφ hvψ) (by simp) (hnotmem φ v hvφ hvφ) ?_
      intro χ' hχ'
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hχ'
      exact hnotmem χ v hvφ (hvL χ hχ)
  have hM : ∀ v, (σ v).size ≤ 3 := fun v => by
    rcases hconst v with hvar | ⟨-, b, hb⟩
    · rw [hvar]; simp [Proposition.size]
    · rw [hb]; exact size_boolConst_le b
  have hsize := Frege.proofSize_map_subst_le (L := L) (fun _ _ a _ => hM a)
  rw [show max 1 3 = 3 from rfl, mul_comm] at hsize
  exact ⟨hproof, hsize⟩

end EF

/-! ### Embedding Frege into Extended Frege, completeness, and CNF refutations -/

/-- **Every Frege proof is an Extended Frege proof** of any target formula `φ`, with the exact same
lines, line count, and total symbol size. -/
theorem Frege.IsProof.toEF {V : Type*} {Γ L : List (Formula V)} (h : Frege.IsProof Γ L)
    (φ : Formula V) : EF.IsProof Γ φ L := by
  induction h with
  | nil => exact .nil
  | hyp _ hψ ih => exact ih.hyp hψ
  | ax _ hψ ih => exact ih.ax hψ
  | mp _ h₁ h₂ ih => exact ih.mp h₁ h₂

/-- **Soundness and implicational completeness of Extended Frege**: `φ` has an `EF` proof from `Γ`
if and only if every Boolean valuation satisfying every formula in `Γ` satisfies `φ`. -/
theorem EF.exists_isProof_iff_forall_eval {V : Type*} {Γ : List (Formula V)} {φ : Formula V} :
    (∃ L, EF.IsProof Γ φ L ∧ φ ∈ L) ↔
      (∀ σ : V → Bool, (∀ γ ∈ Γ, γ.eval σ = true) → φ.eval σ = true) :=
  ⟨fun ⟨_, hL, hφ⟩ _ hσ => hL.eval hφ hσ, fun h =>
    let ⟨L, hL, hφ⟩ := Frege.exists_isProof_iff_forall_eval.2 h
    ⟨L, hL.toEF φ, hφ⟩⟩

/-- **Replay of a Frege derivation over an Extended Frege prefix**: if `L` is an `EF` derivation of
`φ` from `Γ` and `M` is a Frege proof from `Γ ++ Δ` whose extra hypotheses `Δ` already appear in
`L`, then `M` replays on top of `L` with no new extension variables, adding at most `M.length`
lines and at most `Frege.proofSize M` symbols. -/
theorem EF.IsProof.cut_frege {V : Type*} {Γ Δ M L : List (Formula V)} {φ : Formula V}
    (hM : Frege.IsProof (Γ ++ Δ) M) (hL : EF.IsProof Γ φ L) (hΔ : ∀ δ ∈ Δ, δ ∈ L) :
    ∃ M', EF.IsProof Γ φ (M' ++ L) ∧ M'.length ≤ M.length ∧
      proofSize M' ≤ proofSize M ∧ ∀ χ ∈ M, χ ∈ M' ++ L := by
  induction hM with
  | nil => exact ⟨[], hL, le_rfl, le_rfl, by simp⟩
  | @hyp M₀ ψ _ hψ ih =>
    obtain ⟨M', hM', hlen, hsize, hmem⟩ := ih
    rcases List.mem_append.1 hψ with hΓ | hΔ'
    · exact ⟨ψ :: M', hM'.hyp hΓ, Nat.succ_le_succ hlen, Nat.add_le_add_left hsize _,
        List.forall_mem_cons.2 ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ (hmem x hx)⟩⟩
    · exact ⟨M', hM', hlen.trans (Nat.le_succ _), hsize.trans (Nat.le_add_left _ _),
        List.forall_mem_cons.2 ⟨List.mem_append_right _ (hΔ ψ hΔ'), hmem⟩⟩
  | @ax M₀ ψ _ hax ih =>
    obtain ⟨M', hM', hlen, hsize, hmem⟩ := ih
    exact ⟨ψ :: M', hM'.ax hax, Nat.succ_le_succ hlen, Nat.add_le_add_left hsize _,
      List.forall_mem_cons.2 ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ (hmem x hx)⟩⟩
  | @mp M₀ ψ χ _ h₁ h₂ ih =>
    obtain ⟨M', hM', hlen, hsize, hmem⟩ := ih
    exact ⟨χ :: M', hM'.mp (hmem _ h₁) (hmem _ h₂), Nat.succ_le_succ hlen,
      Nat.add_le_add_left hsize _,
      List.forall_mem_cons.2 ⟨List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ (hmem x hx)⟩⟩

section CNFRefutation

variable {V : Type*} [DecidableEq V]

/-- **CNF refutation soundness for Extended Frege**: if `φ.map Clause.toFormula` has an `EF`
refutation within symbol size `s`, then `φ` is unsatisfiable. -/
theorem CNF.not_satisfiable_of_ef {φ : CNF V} {s : ℕ}
    (h : EF.RefutableInSize (φ.map Clause.toFormula) s) : ¬ φ.Satisfiable := by
  rintro ⟨σ, hσ⟩
  refine h.not_exists_eval ⟨σ, fun γ hγ => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hγ
  rw [Clause.eval_toFormula]
  exact (CNF.eval_eq_true_iff σ φ).1 hσ c hc

/-- **Extended Frege refutes exactly the unsatisfiable CNFs**: `φ.map Clause.toFormula` has an `EF`
refutation iff `φ` is unsatisfiable. -/
theorem CNF.exists_ef_refutation_iff_not_satisfiable {φ : CNF V} :
    (∃ L, EF.IsProof (φ.map Clause.toFormula) ⊥ L ∧ (⊥ : Formula V) ∈ L) ↔ ¬ φ.Satisfiable := by
  refine ⟨fun ⟨L, hL, hbot⟩ => CNF.not_satisfiable_of_ef ⟨L, hL, hbot, le_rfl⟩, fun h => ?_⟩
  obtain ⟨L, hL, hbot⟩ := CNF.exists_frege_refutation_iff_not_satisfiable.2 h
  exact ⟨L, hL.toEF ⊥, hbot⟩

end CNFRefutation

/-! ### Boolean circuit wire-extension compilation in Extended Frege -/

namespace EF

variable {V : Type*}

/-- The defining formula of a single De Morgan Boolean gate `line` over wire atoms
`w : Wire n g → V`: `⊥` or `⊤` for constants, `¬ w(u₀)` for negation, `w(u₀) ∧ w(u₁)` for
conjunction, and `w(u₀) ∨ w(u₁)` for disjunction. -/
def gateFormula {n g : ℕ} (w : Wire n g → V)
    (line : Line Boolean.signature n g) : Formula V :=
  match line.op, line.wires with
  | .const false, _ => ⊥
  | .const true, _ => ⊤
  | .not, ws => Proposition.neg (var (w (ws 0)))
  | .and, ws => .and (var (w (ws 0))) (var (w (ws 1)))
  | .or, ws => .or (var (w (ws 0))) (var (w (ws 1)))

@[simp] theorem gateFormula_const_false {n g : ℕ} (w : Wire n g → V) (ws : Fin 0 → Wire n g) :
    gateFormula w ⟨.const false, ws⟩ = ⊥ := by rfl

@[simp] theorem gateFormula_const_true {n g : ℕ} (w : Wire n g → V) (ws : Fin 0 → Wire n g) :
    gateFormula w ⟨.const true, ws⟩ = ⊤ := by rfl

@[simp] theorem gateFormula_not {n g : ℕ} (w : Wire n g → V) (ws : Fin 1 → Wire n g) :
    gateFormula w ⟨.not, ws⟩ = Proposition.neg (var (w (ws 0))) := by rfl

@[simp] theorem gateFormula_and {n g : ℕ} (w : Wire n g → V) (ws : Fin 2 → Wire n g) :
    gateFormula w ⟨.and, ws⟩ = .and (var (w (ws 0))) (var (w (ws 1))) := by rfl

@[simp] theorem gateFormula_or {n g : ℕ} (w : Wire n g → V) (ws : Fin 2 → Wire n g) :
    gateFormula w ⟨.or, ws⟩ = .or (var (w (ws 0))) (var (w (ws 1))) := by rfl

/-- Evaluating `gateFormula w line` under `σ` agrees with `Boolean.interpretation` on the wire
values `a ↦ σ (w (line.wires a))`. -/
@[simp] theorem eval_gateFormula {n g : ℕ} (w : Wire n g → V)
    (line : Line Boolean.signature n g) (σ : V → Bool) :
    (gateFormula w line).eval σ =
      Boolean.interpretation line.op (fun a => σ (w (line.wires a))) := by
  obtain ⟨op, ws⟩ := line
  cases op with
  | const b => cases b <;> rfl
  | not | and | or => simp [gateFormula, Boolean.interpretation]

/-- Every atom occurring in `gateFormula w line` is the atom of one of `line`'s argument wires. -/
theorem mem_atoms_gateFormula {n g : ℕ} {w : Wire n g → V} {line : Line Boolean.signature n g}
    {v : V} (hv : v ∈ (gateFormula w line).atoms) : ∃ a, v = w (line.wires a) := by
  obtain ⟨op, ws⟩ := line
  cases op with
  | const b => cases b <;> simp [gateFormula, Proposition.atoms] at hv
  | not =>
    simp only [gateFormula, Proposition.neg, Proposition.atoms, List.append_nil,
      List.mem_singleton] at hv
    exact ⟨0, hv⟩
  | and | or =>
    simp only [gateFormula, Proposition.atoms, List.mem_append, List.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- Every De Morgan gate formula has symbol size at most `3`. -/
theorem size_gateFormula_le {n g : ℕ} (w : Wire n g → V)
    (line : Line Boolean.signature n g) : (gateFormula w line).size ≤ 3 := by
  obtain ⟨op, ws⟩ := line
  cases op with
  | const b =>
    cases b <;> simp only [gateFormula, Top.top, Proposition.verum, Bot.bot, Proposition.size] <;>
      omega
  | not | and | or =>
    simp only [gateFormula, Proposition.neg, Bot.bot, Proposition.size]
    omega

/-- **Wire-extension lines for a De Morgan straight-line program**: for a program
`p : Program Boolean.signature n g` and wire-to-atom naming `w : Wire n g → V`, emits one
Cook–Reckhow extension axiom `w (.gate k) ↔ gateFormula ...` per gate in reverse program order
(last gate at the head, first gate at the tail). -/
def circuitExtLines {n : ℕ} :
    {g : ℕ} → (Wire n g → V) → Program Boolean.signature n g → List (Formula V)
  | 0, _, .empty => []
  | k + 1, w, .gate q line =>
    Formula.iff (var (w (.gate (Fin.last k)))) (gateFormula (w ∘ Wire.castSucc) line) ::
      circuitExtLines (w ∘ Wire.castSucc) q

@[simp] theorem circuitExtLines_empty {n : ℕ} (w : Wire n 0 → V) :
    circuitExtLines w .empty = [] := by rfl

@[simp] theorem circuitExtLines_gate {n k : ℕ} (w : Wire n (k + 1) → V)
    (q : Program Boolean.signature n k) (line : Line Boolean.signature n k) :
    circuitExtLines w (.gate q line) =
      Formula.iff (var (w (.gate (Fin.last k)))) (gateFormula (w ∘ Wire.castSucc) line) ::
        circuitExtLines (w ∘ Wire.castSucc) q := by rfl

/-- `circuitExtLines` emits exactly one extension line per gate. -/
@[simp] theorem length_circuitExtLines {n g : ℕ} (w : Wire n g → V)
    (p : Program Boolean.signature n g) : (circuitExtLines w p).length = g := by
  induction p with
  | empty => rfl
  | gate _ _ ih => simp [ih]

/-- **Linear symbol size of Boolean circuit wire extensions**: `circuitExtLines w p` has total
symbol size at most `11 * g` for a `g`-gate De Morgan program. -/
theorem proofSize_circuitExtLines_le {n g : ℕ} (w : Wire n g → V)
    (p : Program Boolean.signature n g) : proofSize (circuitExtLines w p) ≤ 11 * g := by
  induction p with
  | empty => simp [circuitExtLines]
  | @gate k q line ih =>
    have hgate := size_gateFormula_le (w ∘ Wire.castSucc) line
    have htail := ih (w ∘ Wire.castSucc)
    simp only [circuitExtLines, proofSize_cons, Formula.size_iff, Proposition.size]
    omega

/-- Every individual wire-extension line in `circuitExtLines w p` has symbol size at most `11`. -/
theorem size_mem_circuitExtLines_le {n g : ℕ} (w : Wire n g → V)
    (p : Program Boolean.signature n g) {χ : Formula V} (hχ : χ ∈ circuitExtLines w p) :
    χ.size ≤ 11 := by
  induction p with
  | empty => simp [circuitExtLines] at hχ
  | @gate k q line ih =>
    rcases List.mem_cons.1 hχ with rfl | hχ
    · have hgate := size_gateFormula_le (w ∘ Wire.castSucc) line
      simp only [Formula.size_iff, Proposition.size]
      omega
    · exact ih (w ∘ Wire.castSucc) hχ

/-- Every atom occurring in `circuitExtLines w p` lies in `Set.range w`. -/
theorem mem_range_of_mem_atoms_circuitExtLines {n g : ℕ} {w : Wire n g → V}
    {p : Program Boolean.signature n g} {χ : Formula V} (hχ : χ ∈ circuitExtLines w p) {v : V}
    (hv : v ∈ χ.atoms) : ∃ u : Wire n g, v = w u := by
  induction p with
  | empty => simp [circuitExtLines] at hχ
  | @gate k q line ih =>
    rcases List.mem_cons.1 hχ with rfl | hχ
    · simp only [Formula.iff, Proposition.atoms, List.mem_append, List.mem_singleton] at hv
      rcases hv with (rfl | hv) | (hv | rfl)
      · exact ⟨.gate (Fin.last k), rfl⟩
      · obtain ⟨a, ha⟩ := mem_atoms_gateFormula hv
        exact ⟨(line.wires a).castSucc, ha⟩
      · obtain ⟨a, ha⟩ := mem_atoms_gateFormula hv
        exact ⟨(line.wires a).castSucc, ha⟩
      · exact ⟨.gate (Fin.last k), rfl⟩
    · obtain ⟨u, hu⟩ := ih hχ
      exact ⟨u.castSucc, hu⟩

private theorem castSucc_ne_gate_last {n k : ℕ} (u : Wire n k) :
    u.castSucc ≠ (.gate (Fin.last k) : Wire n (k + 1)) := by
  cases u with
  | input i => simp [Wire.castSucc]
  | gate j => simp [Wire.castSucc, Fin.castSucc_ne_last]

/-- **Validity of Boolean circuit wire extensions in Extended Frege**: if each gate wire
`w (.gate k)` has a distinct atom disjoint from all input wire atoms (so no other wire maps to
`w (.gate k)`, while input wires may freely share atoms) and none of the gate atoms occurs in the
hypotheses `Γ` or target `φ`, then `circuitExtLines w p` is a valid `EF` derivation of `φ` from
`Γ`. -/
theorem isProof_circuitExtLines {n g : ℕ} {w : Wire n g → V}
    (hw : ∀ (k : Fin g) (u : Wire n g), w u = w (.gate k) → u = .gate k)
    (p : Program Boolean.signature n g) {Γ : List (Formula V)} {φ : Formula V}
    (hΓ : ∀ k : Fin g, ∀ γ ∈ Γ, w (.gate k) ∉ γ.atoms)
    (hφ : ∀ k : Fin g, w (.gate k) ∉ φ.atoms) :
    IsProof Γ φ (circuitExtLines w p) := by
  induction p with
  | empty => exact .nil
  | @gate k q line ih =>
    have hw' : ∀ (j : Fin k) (u : Wire n k),
        (w ∘ Wire.castSucc) u = (w ∘ Wire.castSucc) (.gate j) → u = .gate j := fun j u hu =>
      Wire.castSucc_injective (hw j.castSucc u.castSucc hu)
    have hq : IsProof Γ φ (circuitExtLines (w ∘ Wire.castSucc) q) :=
      ih hw' (fun j γ hγ => hΓ j.castSucc γ hγ) (fun j => hφ j.castSucc)
    refine hq.ext ?_ (hΓ (Fin.last k)) (hφ (Fin.last k)) ?_
    · intro hv
      obtain ⟨a, ha⟩ := mem_atoms_gateFormula hv
      exact castSucc_ne_gate_last (line.wires a) (hw (Fin.last k) _ ha.symm)
    · intro χ hχ hv
      obtain ⟨u, hu⟩ := mem_range_of_mem_atoms_circuitExtLines hχ hv
      exact castSucc_ne_gate_last u (hw (Fin.last k) _ hu.symm)

/-- **Semantic characterization of Boolean circuit wire extensions**: a valuation `σ : V → Bool`
satisfies every extension axiom in `circuitExtLines w p` if and only if every wire `u : Wire n g`
carries the exact Boolean trace value of `p` on the input bits `i ↦ σ (w (.input i))`. -/
theorem eval_circuitExtLines_iff_eq_trace {n g : ℕ} (w : Wire n g → V)
    (p : Program Boolean.signature n g) {σ : V → Bool} :
    (∀ χ ∈ circuitExtLines w p, χ.eval σ = true) ↔
      ∀ u : Wire n g, σ (w u) = p.trace Boolean.interpretation (fun i => σ (w (.input i))) u := by
  induction p with
  | empty =>
    refine ⟨fun _ u => ?_, fun _ => by simp [circuitExtLines]⟩
    cases u with
    | input i => rfl
    | gate j => exact j.elim0
  | @gate k q line ih =>
    have hih := ih (w ∘ Wire.castSucc)
    simp only [circuitExtLines, List.forall_mem_cons, Formula.eval_iff, Proposition.eval_atom_bool,
      decide_eq_true_eq, eval_gateFormula, Function.comp_apply, Wire.castSucc_input] at hih ⊢
    constructor
    · rintro ⟨hhead, htail⟩ u
      have hu := hih.1 htail
      cases u using Wire.lastCases with
      | last =>
        rw [hhead, Program.trace_gate_last]
        exact congrArg (Boolean.interpretation line.op) (funext fun a => hu (line.wires a))
      | castSucc u' =>
        rw [Program.trace_gate_castSucc]
        exact hu u'
    · intro h
      have hu : ∀ u' : Wire n k,
          σ (w u'.castSucc) = q.trace Boolean.interpretation (fun i => σ (w (.input i))) u' :=
        fun u' => (h u'.castSucc).trans (Program.trace_gate_castSucc q line _ _ u')
      refine ⟨?_, hih.2 hu⟩
      rw [h (.gate (Fin.last k)), Program.trace_gate_last]
      exact congrArg (Boolean.interpretation line.op) (funext fun a => (hu (line.wires a)).symm)

end EF

end Cslib.Logic.PL
