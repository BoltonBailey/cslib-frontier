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
derivation (`Cslib.Logic.PL.EF.IsProof`). Note that `Cslib.Logic.PL.EF.IsProof` draws extension
atoms from the ambient atom type `V` (so finite `V` limits how many fresh atoms can be introduced
in an ambient-`V` derivation), whereas `Cslib.Logic.PL.EF.DerivableInSize` and
`Cslib.Logic.PL.EF.RefutableInSize` lift `Γ` and `φ` into `V ⊕ ℕ` via `Sum.inl` so an unbounded
pool `Sum.inr : ℕ → V ⊕ ℕ` of fresh extension atoms is always available (matching
`Cslib.Logic.PL.ER.RefutableInSize`, and agreeing with ambient-`V` derivability whenever
`[Infinite V]` via `Cslib.Logic.PL.EF.derivableInSize_iff_of_infinite`).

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
(`Formula.iff (var v) ψ`) for a fresh atom `v : V` from the ambient atom type `V` that does not
occur in `ψ`, in any hypothesis of `Γ`, in the target formula `φ`, or in any earlier line of `L`.
Because `IsProof` draws extension atoms from `V`, callers over a finite `V` that need unbounded
fresh extension atoms should use `EF.DerivableInSize` / `EF.RefutableInSize` (which lift `Γ` and
`φ` into `V ⊕ ℕ`). -/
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
all lines, `Frege.proofSize`) at most `s`, with an unbounded pool `ℕ` of fresh extension atoms
(`V ⊕ ℕ`, lifting `Γ` and `φ` along `Sum.inl`). -/
@[expose] def DerivableInSize (Γ : List (Formula V)) (φ : Formula V) (s : ℕ) : Prop :=
  ∃ L : List (Formula (V ⊕ ℕ)),
    IsProof (Γ.map (Proposition.subst (var ∘ Sum.inl))) (φ.subst (var ∘ Sum.inl)) L ∧
      φ.subst (var ∘ Sum.inl) ∈ L ∧ proofSize L ≤ s

/-- `Γ` has an Extended Frege refutation (a proof of `⊥`) of total symbol size (sum of
`Proposition.size` over all lines, `Frege.proofSize`) at most `s`, with an unbounded pool `ℕ` of
fresh extension atoms (`V ⊕ ℕ`, lifting `Γ` along `Sum.inl`). -/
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
  | @hyp _ ψ _ hψ ih =>
    exact ih.imp fun σ' ⟨hagree, hL⟩ => ⟨hagree, List.forall_mem_cons.2
      ⟨(Proposition.eval_congr fun u hu => hagree u (.inr ⟨ψ, hψ, hu⟩)).trans (hσ ψ hψ), hL⟩⟩
  | ax _ hψ ih =>
    exact ih.imp fun σ' ⟨hagree, hL⟩ => ⟨hagree, List.forall_mem_cons.2 ⟨hψ.eval σ', hL⟩⟩
  | @mp _ ψ _ _ h₁ h₂ ih =>
    exact ih.imp fun _ ⟨hagree, hL⟩ => ⟨hagree, List.forall_mem_cons.2
      ⟨by simpa [Proposition.eval_imp_bool, hL ψ h₁] using hL (imp ψ _) h₂, hL⟩⟩
  | @ext _ v ψ _ hvψ hvΓ hvφ hvL ih =>
    obtain ⟨σ', hagree, hL⟩ := ih
    have hup {χ : Formula V} (hv : v ∉ χ.atoms) :=
      Proposition.eval_congr (v := Function.update σ' v (ψ.eval σ')) (w := σ')
        fun u hu => Function.update_of_ne (fun (heq : u = v) => hv (heq ▸ hu)) _ _
    exact ⟨_, fun u hu => by grind [Function.update_of_ne], List.forall_mem_cons.2
      ⟨by simp [Formula.eval_iff, hup hvψ], fun χ hχ => (hup (hvL χ hχ)).trans (hL χ hχ)⟩⟩

/-- **Soundness of Extended Frege**: if `L` is an `EF` proof of `φ` from `Γ` containing `φ`, then
every assignment satisfying `Γ` also satisfies `φ`. -/
theorem IsProof.eval {Γ L : List (Formula V)} {φ : Formula V} (h : IsProof Γ φ L) (hφ : φ ∈ L)
    {σ : V → Bool} (hσ : ∀ γ ∈ Γ, γ.eval σ = true) : φ.eval σ = true := by
  obtain ⟨σ', hagree, hL⟩ := h.exists_eval hσ
  exact (Proposition.eval_congr fun u hu => hagree u (.inl hu)) ▸ hL φ hφ

/-- An Extended Frege refutation of `Γ` rules out any assignment satisfying every formula of `Γ`. -/
theorem RefutableInSize.not_exists_eval {Γ : List (Formula V)} {s : ℕ} (h : RefutableInSize Γ s) :
    ¬ ∃ σ : V → Bool, ∀ γ ∈ Γ, γ.eval σ = true := by
  rintro ⟨σ, hσ⟩
  obtain ⟨L, hL, hbot, -⟩ := h
  refine Bool.false_ne_true (hL.eval hbot (σ := Sum.elim σ fun _ => false) fun γ' hγ' => ?_)
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hγ'
  rw [Frege.eval_subst_bool]
  exact (Proposition.eval_congr fun _ _ => rfl).trans (hσ γ hγ)

private theorem mem_atoms_of_mem_atoms_subst_var_comp {α β : Type*} {f : α → β}
    (hf : Function.Injective f) {ψ : Formula α} {v : α}
    (hv : f v ∈ (ψ.subst (var ∘ f)).atoms) : v ∈ ψ.atoms := by
  obtain ⟨a, ha, hva⟩ := (Frege.mem_atoms_subst_iff _ ψ (f v)).1 hv
  exact hf (List.mem_singleton.1 hva) ▸ ha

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
  | @ext _ v _ _ hvψ hvΓ hvφ hvL ih =>
    simp only [List.map_cons, Frege.subst_iff]
    exact ih.ext (fun hv => hvψ (mem_atoms_of_mem_atoms_subst_var_comp hf hv))
      (hΓ_fresh v hvΓ hvφ) (hφ_fresh v hvΓ hvφ) fun _ hχ' hv =>
        let ⟨χ, hχ, heq⟩ := List.mem_map.1 hχ'
        hvL χ hχ (mem_atoms_of_mem_atoms_subst_var_comp hf (heq ▸ hv))

/-- **Injective atom relabelling for Extended Frege**: mapping an injective `f : α → β` across
hypotheses, target, and proof lines preserves `EF.IsProof`. -/
theorem IsProof.mapAtoms {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {Γ L : List (Formula α)} {φ : Formula α} (h : IsProof Γ φ L) :
    IsProof (Γ.map (Proposition.subst (var ∘ f))) (φ.subst (var ∘ f))
      (L.map (Proposition.subst (var ∘ f))) :=
  h.mapAtoms_to hf (fun _ => List.mem_map_of_mem)
    (fun _ hvΓ _ _ hγ' hv => let ⟨γ, hγ, heq⟩ := List.mem_map.1 hγ'
      hvΓ γ hγ (mem_atoms_of_mem_atoms_subst_var_comp hf (heq ▸ hv)))
    (fun _ _ hvφ hv => hvφ (mem_atoms_of_mem_atoms_subst_var_comp hf hv))

private theorem IsProof.mapAtoms_injOn {α β : Type*} {f : α → β} {Γ L : List (Formula α)}
    {φ : Formula α} (h : IsProof Γ φ L)
    (hf : ∀ u v, (u ∈ φ.atoms ∨ (∃ γ ∈ Γ, u ∈ γ.atoms) ∨ ∃ χ ∈ L, u ∈ χ.atoms) →
      (v ∈ φ.atoms ∨ (∃ γ ∈ Γ, v ∈ γ.atoms) ∨ ∃ χ ∈ L, v ∈ χ.atoms) → f u = f v → u = v) :
    IsProof (Γ.map (Proposition.subst (var ∘ f))) (φ.subst (var ∘ f))
      (L.map (Proposition.subst (var ∘ f))) := by
  have hsub {ψ : Formula α} {L₀ : List (Formula α)} {u : α}
      (hu : u ∈ φ.atoms ∨ (∃ γ ∈ Γ, u ∈ γ.atoms) ∨ ∃ χ ∈ L₀, u ∈ χ.atoms) :
      u ∈ φ.atoms ∨ (∃ γ ∈ Γ, u ∈ γ.atoms) ∨ ∃ χ ∈ ψ :: L₀, u ∈ χ.atoms :=
    hu.imp_right fun h => h.imp_right fun ⟨χ, hχ, huχ⟩ => ⟨χ, List.mem_cons_of_mem _ hχ, huχ⟩
  induction h with
  | nil => exact .nil
  | hyp _ hψ ih =>
    exact (ih fun _ _ hu hv => hf _ _ (hsub hu) (hsub hv)).hyp (List.mem_map_of_mem hψ)
  | ax _ hax ih => exact (ih fun _ _ hu hv => hf _ _ (hsub hu) (hsub hv)).ax (hax.subst _)
  | mp _ h₁ h₂ ih =>
    exact (ih fun _ _ hu hv => hf _ _ (hsub hu) (hsub hv)).mp
      (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
  | @ext L₀ v ψ _ hvψ hvΓ hvφ hvL ih =>
    have hv_in : v ∈ φ.atoms ∨ (∃ γ ∈ Γ, v ∈ γ.atoms) ∨
        ∃ χ ∈ Formula.iff (var v) ψ :: L₀, v ∈ χ.atoms :=
      .inr (.inr ⟨_, List.mem_cons_self, by simp [Formula.iff, Proposition.atoms]⟩)
    have hψ_in {a : α} (ha : a ∈ ψ.atoms) : a ∈ φ.atoms ∨ (∃ γ ∈ Γ, a ∈ γ.atoms) ∨
        ∃ χ ∈ Formula.iff (var v) ψ :: L₀, a ∈ χ.atoms :=
      .inr (.inr ⟨_, List.mem_cons_self, by simp [Formula.iff, Proposition.atoms, ha]⟩)
    simp only [List.map_cons, Frege.subst_iff]
    refine (ih fun _ _ hu hv => hf _ _ (hsub hu) (hsub hv)).ext ?_ ?_ ?_ ?_
    · intro hv
      obtain ⟨a, ha, hva⟩ := (Frege.mem_atoms_subst_iff _ ψ (f v)).1 hv
      exact hvψ ((hf v a hv_in (hψ_in ha) (List.mem_singleton.1 hva)) ▸ ha)
    · intro γ' hγ' hv
      obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hγ'
      obtain ⟨a, ha, hva⟩ := (Frege.mem_atoms_subst_iff _ γ (f v)).1 hv
      exact hvΓ γ hγ ((hf v a hv_in (.inr (.inl ⟨γ, hγ, ha⟩)) (List.mem_singleton.1 hva)) ▸ ha)
    · intro hv
      obtain ⟨a, ha, hva⟩ := (Frege.mem_atoms_subst_iff _ φ (f v)).1 hv
      exact hvφ ((hf v a hv_in (.inl ha) (List.mem_singleton.1 hva)) ▸ ha)
    · intro χ' hχ' hv
      obtain ⟨χ, hχ, rfl⟩ := List.mem_map.1 hχ'
      obtain ⟨a, ha, hva⟩ := (Frege.mem_atoms_subst_iff _ χ (f v)).1 hv
      exact hvL χ hχ
        ((hf v a hv_in (.inr (.inr ⟨χ, List.mem_cons_of_mem _ hχ, ha⟩))
          (List.mem_singleton.1 hva)) ▸ ha)

/-- Any ambient-`V` `EF.IsProof` yields `EF.DerivableInSize` by embedding `V` into `V ⊕ ℕ` via
`Sum.inl`. -/
theorem IsProof.derivableInSize {Γ L : List (Formula V)} {φ : Formula V}
    (h : IsProof Γ φ L) (hφ : φ ∈ L) {s : ℕ} (hs : proofSize L ≤ s) :
    DerivableInSize Γ φ s :=
  ⟨L.map (Proposition.subst (var ∘ Sum.inl)), h.mapAtoms Sum.inl_injective,
    List.mem_map_of_mem hφ, (Frege.proofSize_map_var Sum.inl L).trans_le hs⟩

/-- Over an infinite atom type `V`, `EF.DerivableInSize` agrees with ambient-`V` `EF.IsProof`
derivability in the same symbol size. -/
theorem derivableInSize_iff_of_infinite [Infinite V] {Γ : List (Formula V)} {φ : Formula V}
    {s : ℕ} :
    DerivableInSize Γ φ s ↔ ∃ L : List (Formula V), IsProof Γ φ L ∧ φ ∈ L ∧ proofSize L ≤ s := by
  classical
  refine ⟨fun ⟨L, hL, hφ, hs⟩ => ?_, fun ⟨L, hL, hφ, hs⟩ => hL.derivableInSize hφ hs⟩
  let inlV : V → V ⊕ ℕ := Sum.inl
  let A : Finset V :=
    (φ.atoms ++ Γ.flatMap Proposition.atoms ++
      (L.flatMap Proposition.atoms).filterMap (Sum.elim some fun _ => none)).toFinset
  have hInf : (Aᶜ : Set V).Infinite := A.finite_toSet.infinite_compl
  let _ : Infinite ↑(Aᶜ : Set V) := hInf.to_subtype
  let e : ℕ ↪ ↑(Aᶜ : Set V) := Infinite.natEmbedding _
  let f : V ⊕ ℕ → V := Sum.elim id fun k => (e k).val
  have hmemA : ∀ v, (Sum.inl v ∈ (φ.subst (var ∘ inlV)).atoms ∨
      (∃ γ ∈ Γ.map (Proposition.subst (var ∘ inlV)), Sum.inl v ∈ γ.atoms) ∨
      ∃ χ ∈ L, Sum.inl v ∈ χ.atoms) → v ∈ A := by
    intro v hv
    simp only [A, List.mem_toFinset, List.mem_append, List.mem_flatMap, List.mem_filterMap]
    rcases hv with h1 | ⟨_, hγ', h2⟩ | ⟨χ, hχ, h3⟩
    · exact .inl (.inl (mem_atoms_of_mem_atoms_subst_var_comp Sum.inl_injective h1))
    · obtain ⟨γ, hγ, rfl⟩ := List.mem_map.1 hγ'
      exact .inl (.inr ⟨γ, hγ, mem_atoms_of_mem_atoms_subst_var_comp Sum.inl_injective h2⟩)
    · exact .inr ⟨Sum.inl v, ⟨χ, hχ, h3⟩, rfl⟩
  have hf_inj : ∀ u v,
      (u ∈ (φ.subst (var ∘ inlV)).atoms ∨
        (∃ γ ∈ Γ.map (Proposition.subst (var ∘ inlV)), u ∈ γ.atoms) ∨ ∃ χ ∈ L, u ∈ χ.atoms) →
      (v ∈ (φ.subst (var ∘ inlV)).atoms ∨
        (∃ γ ∈ Γ.map (Proposition.subst (var ∘ inlV)), v ∈ γ.atoms) ∨ ∃ χ ∈ L, v ∈ χ.atoms) →
      f u = f v → u = v := by
    rintro (u | k) (v | l) hu hv heq <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, id_eq] at heq
    · exact congrArg Sum.inl heq
    · exact absurd (heq ▸ hmemA u hu) (e l).property
    · exact absurd (heq.symm ▸ hmemA v hv) (e k).property
    · exact congrArg Sum.inr (e.injective (Subtype.ext heq))
  have hcomp (ψ : Formula V) : (ψ.subst (var ∘ inlV)).subst (var ∘ f) = ψ := by
    rw [Frege.subst_subst]
    simpa only [Function.comp_def, Proposition.subst, f, inlV, Sum.elim_inl, id_eq] using
      Frege.subst_var ψ
  have hL' := hL.mapAtoms_injOn hf_inj
  rw [hcomp φ, List.map_map, show ((Proposition.subst (var ∘ f)) ∘ Proposition.subst (var ∘ inlV))
      = id from funext hcomp, List.map_id] at hL'
  exact ⟨L.map (Proposition.subst (var ∘ f)), hL', hcomp φ ▸ List.mem_map_of_mem hφ,
    (Frege.proofSize_map_var f L).trans_le hs⟩

private theorem notMem_atoms_double_inl {E : Type*} (ψ : Formula V) (e : E) :
    (Sum.inl (Sum.inr e) : (V ⊕ E) ⊕ ℕ) ∉
      ((ψ.subst (var ∘ (Sum.inl : V → V ⊕ E))).subst
        (var ∘ (Sum.inl : V ⊕ E → (V ⊕ E) ⊕ ℕ))).atoms := by
  intro hmem
  have h1 := mem_atoms_of_mem_atoms_subst_var_comp Sum.inl_injective hmem
  obtain ⟨_, -, h2⟩ := (Frege.mem_atoms_subst_iff _ ψ (Sum.inr e)).1 h1
  simp only [Function.comp_apply, Proposition.atoms, List.mem_singleton] at h2
  exact Sum.inl_ne_inr h2.symm

/-- An `EF` derivation over an explicitly extended atom type `V ⊕ E` compresses back to
`EF.DerivableInSize` over `V` with the exact same symbol size. -/
theorem DerivableInSize.of_relabel_inl {E : Type*} {Γ : List (Formula V)} {φ : Formula V}
    {s : ℕ}
    (h : DerivableInSize (Γ.map (Proposition.subst (var ∘ (Sum.inl : V → V ⊕ E))))
      (φ.subst (var ∘ (Sum.inl : V → V ⊕ E))) s) :
    DerivableInSize Γ φ s := by
  classical
  obtain ⟨L, hL, hφ, hs⟩ := h
  let inl₁ : V → V ⊕ E := Sum.inl
  let inl₂ : V ⊕ E → (V ⊕ E) ⊕ ℕ := Sum.inl
  let es : List E :=
    (L.flatMap Proposition.atoms).filterMap (Sum.elim (Sum.elim (fun _ => none) some) fun _ => none)
  let f : (V ⊕ E) ⊕ ℕ → V ⊕ ℕ :=
    Sum.elim (Sum.elim Sum.inl fun e => Sum.inr (2 * es.idxOf e)) fun k => Sum.inr (2 * k + 1)
  have hmem_es {e : E}
      (he : Sum.inl (Sum.inr e) ∈ ((φ.subst (var ∘ inl₁)).subst (var ∘ inl₂)).atoms ∨
        (∃ γ' ∈ (Γ.map (Proposition.subst (var ∘ inl₁))).map (Proposition.subst (var ∘ inl₂)),
          Sum.inl (Sum.inr e) ∈ γ'.atoms) ∨
        ∃ χ ∈ L, Sum.inl (Sum.inr e) ∈ χ.atoms) : e ∈ es := by
    rcases he with h1 | ⟨γ', hγ', h2⟩ | ⟨χ, hχ, h3⟩
    · exact absurd h1 (notMem_atoms_double_inl φ e)
    · obtain ⟨_, hγ₁, rfl⟩ := List.mem_map.1 hγ'
      obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hγ₁
      exact absurd h2 (notMem_atoms_double_inl γ e)
    · exact List.mem_filterMap.2 ⟨Sum.inl (Sum.inr e), List.mem_flatMap.2 ⟨χ, hχ, h3⟩, rfl⟩
  have hf_inj : ∀ u v,
      (u ∈ ((φ.subst (var ∘ inl₁)).subst (var ∘ inl₂)).atoms ∨
        (∃ γ' ∈ (Γ.map (Proposition.subst (var ∘ inl₁))).map (Proposition.subst (var ∘ inl₂)),
          u ∈ γ'.atoms) ∨ ∃ χ ∈ L, u ∈ χ.atoms) →
      (v ∈ ((φ.subst (var ∘ inl₁)).subst (var ∘ inl₂)).atoms ∨
        (∃ γ' ∈ (Γ.map (Proposition.subst (var ∘ inl₁))).map (Proposition.subst (var ∘ inl₂)),
          v ∈ γ'.atoms) ∨ ∃ χ ∈ L, v ∈ χ.atoms) → f u = f v → u = v := by
    rintro ((v₁ | e₁) | k₁) ((v₂ | e₂) | k₂) hu hv heq <;>
      simp only [f, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq] at heq
    · exact congrArg (Sum.inl ∘ Sum.inl) heq
    · exact absurd heq Sum.inl_ne_inr
    · exact absurd heq Sum.inl_ne_inr
    · exact absurd heq Sum.inr_ne_inl
    · exact congrArg (Sum.inl ∘ Sum.inr) ((List.idxOf_inj (hmem_es hu)).1 (by omega))
    · omega
    · exact absurd heq Sum.inr_ne_inl
    · omega
    · exact congrArg Sum.inr (by omega)
  have hcomp (ψ : Formula V) :
      ((ψ.subst (var ∘ inl₁)).subst (var ∘ inl₂)).subst (var ∘ f) = ψ.subst (var ∘ Sum.inl) := by
    rw [Frege.subst_subst, Frege.subst_subst]; rfl
  have hL' := hL.mapAtoms_injOn hf_inj
  rw [hcomp φ, List.map_map, List.map_map,
    show ((Proposition.subst (var ∘ f) ∘ Proposition.subst (var ∘ inl₂)) ∘
        Proposition.subst (var ∘ inl₁)) = Proposition.subst (var ∘ Sum.inl)
      from funext hcomp] at hL'
  exact ⟨L.map (Proposition.subst (var ∘ f)), hL', hcomp φ ▸ List.mem_map_of_mem hφ,
    (Frege.proofSize_map_var f L).trans_le hs⟩

/-- **Linear-size partial constant substitution for closed `EF` proofs**: in any `EF` proof of a
target formula `φ` from no hypotheses (`Γ = []`), substituting Boolean constants (`⊤` / `⊥`) on
any subset of the target atoms `φ.atoms` (leaving all other atoms unchanged) yields a valid
`EF` proof of `φ.subst σ` of symbol size at most `3 * proofSize L`. -/
theorem IsProof.subst_const {V : Type*} {φ : Formula V} {L : List (Formula V)}
    (h : IsProof [] φ L) (σ : V → Formula V)
    (hconst : ∀ v, σ v = var v ∨ (v ∈ φ.atoms ∧ ∃ b : Bool, σ v = boolConst b)) :
    IsProof [] (φ.subst σ) (L.map (Proposition.subst σ)) ∧
      proofSize (L.map (Proposition.subst σ)) ≤ 3 * proofSize L := by
  have hnotmem (ψ : Formula V) (v : V) (hvψ : v ∉ ψ.atoms) (hmem : v ∈ (ψ.subst σ).atoms) :
      False := by
    obtain ⟨a, ha, hva⟩ := (Frege.mem_atoms_subst_iff σ ψ v).1 hmem
    rcases hconst a with hvar | ⟨-, _, hb⟩ <;> simp_all [Proposition.atoms]
  refine ⟨?_, ?_⟩
  · induction h with
    | nil => exact .nil
    | hyp _ hψ => cases hψ
    | ax _ hax ih => exact ih.ax (hax.subst σ)
    | mp _ h₁ h₂ ih => exact ih.mp (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂)
    | @ext _ v ψ _ hvψ _ hvφ hvL ih =>
      simp only [List.map_cons, Frege.subst_iff,
        show (var v).subst σ = var v from (hconst v).elim id fun ⟨hm, _⟩ => absurd hm hvφ]
      exact ih.ext (hnotmem ψ v hvψ) (by simp) (hnotmem φ v hvφ) fun _ hχ' =>
        let ⟨χ, hχ, heq⟩ := List.mem_map.1 hχ'
        heq ▸ hnotmem χ v (hvL χ hχ)
  · exact (Frege.proofSize_map_subst_le (L := L) (M := 3) fun _ _ a _ =>
      (hconst a).elim (fun h => by simp [h, Proposition.size]) fun ⟨_, b, hb⟩ =>
        hb ▸ size_boolConst_le b).trans_eq
      ((mul_comm _ _).trans (congrArg (· * proofSize L) (show max 1 3 = 3 from rfl)))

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

private theorem EF.cut_frege_step {V : Type*} {Γ L M₀ : List (Formula V)} {φ χ : Formula V}
    (ih : ∃ M', EF.IsProof Γ φ (M' ++ L) ∧ M'.length ≤ M₀.length ∧
      proofSize M' ≤ proofSize M₀ ∧ ∀ ψ ∈ M₀, ψ ∈ M' ++ L)
    (h : ∀ {M'}, EF.IsProof Γ φ (M' ++ L) → (∀ ψ ∈ M₀, ψ ∈ M' ++ L) →
      EF.IsProof Γ φ (χ :: M' ++ L)) :
    ∃ M'', EF.IsProof Γ φ (M'' ++ L) ∧ M''.length ≤ (χ :: M₀).length ∧
      proofSize M'' ≤ proofSize (χ :: M₀) ∧ ∀ ψ ∈ χ :: M₀, ψ ∈ M'' ++ L :=
  let ⟨M', hM', hlen, hsize, hmem⟩ := ih
  ⟨χ :: M', h hM' hmem, Nat.succ_le_succ hlen, Nat.add_le_add_left hsize _,
    List.forall_mem_cons.2 ⟨List.mem_cons_self, fun _ hx => .tail _ (hmem _ hx)⟩⟩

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
  | @hyp _ ψ _ hψ ih =>
    exact (List.mem_append.1 hψ).elim (fun hΓ => EF.cut_frege_step ih fun hM' _ => hM'.hyp hΓ)
      fun hΔ' => ih.imp fun _ ⟨hM', hlen, hsize, hmem⟩ =>
        ⟨hM', hlen.trans (Nat.le_succ _), hsize.trans (Nat.le_add_left _ _),
          List.forall_mem_cons.2 ⟨List.mem_append_right _ (hΔ ψ hΔ'), hmem⟩⟩
  | ax _ hax ih => exact EF.cut_frege_step ih fun hM' _ => hM'.ax hax
  | mp _ h₁ h₂ ih => exact EF.cut_frege_step ih fun hM' hmem => hM'.mp (hmem _ h₁) (hmem _ h₂)

section CNFRefutation

variable {V : Type*} [DecidableEq V]

/-- **CNF refutation soundness for Extended Frege**: if `φ.map Clause.toFormula` has an `EF`
refutation within symbol size `s`, then `φ` is unsatisfiable. -/
theorem CNF.not_satisfiable_of_ef {φ : CNF V} {s : ℕ}
    (h : EF.RefutableInSize (φ.map Clause.toFormula) s) : ¬ φ.Satisfiable :=
  fun ⟨σ, hσ⟩ => h.not_exists_eval ⟨σ, fun _ hγ =>
    let ⟨c, hc, hce⟩ := List.mem_map.1 hγ
    hce ▸ (Clause.eval_toFormula σ c).trans ((CNF.eval_eq_true_iff σ φ).1 hσ c hc)⟩

/-- **Extended Frege refutes exactly the unsatisfiable CNFs**: `φ.map Clause.toFormula` has an `EF`
refutation iff `φ` is unsatisfiable. -/
theorem CNF.exists_ef_refutation_iff_not_satisfiable {φ : CNF V} :
    (∃ L, EF.IsProof (φ.map Clause.toFormula) ⊥ L ∧ (⊥ : Formula V) ∈ L) ↔ ¬ φ.Satisfiable :=
  ⟨fun ⟨_, hL, hbot⟩ => CNF.not_satisfiable_of_ef (hL.derivableInSize hbot le_rfl), fun h =>
    let ⟨L, hL, hbot⟩ := CNF.exists_frege_refutation_iff_not_satisfiable.2 h
    ⟨L, hL.toEF ⊥, hbot⟩⟩

/-- Translating a relabelled clause along an injective variable map commutes with
`Proposition.subst`. -/
theorem Clause.toFormula_relabel_of_injective {W : Type*} [DecidableEq W] {f : V → W}
    (hf : Function.Injective f) (c : Clause V) :
    (c.relabel f).toFormula = c.toFormula.subst (var ∘ f) := by
  have hdedup : (c.relabel f).dedup = c.dedup.map (Prod.map f id) :=
    List.dedup_map_of_injective (hf.prodMap Function.injective_id) c
  rw [Clause.toFormula, Clause.toFormula, Frege.subst_imps, hdedup]
  change imps _ ⊥ = imps _ ⊥
  congr 1
  simp only [List.map_map]
  exact List.map_congr_left fun ⟨v, b⟩ _ => by cases b <;> rfl

/-- An `EF` refutation of `φ.relabel Sum.inl` over `V ⊕ E` compresses back to an `EF` refutation
of `φ` over `V` with the exact same symbol size. -/
theorem CNF.ef_refutableInSize_of_relabel_inl {E : Type*} [DecidableEq E] {φ : CNF V} {s : ℕ}
    (h : EF.RefutableInSize ((φ.relabel (Sum.inl : V → V ⊕ E)).map Clause.toFormula) s) :
    EF.RefutableInSize (φ.map Clause.toFormula) s := by
  have hmap : (φ.relabel (Sum.inl : V → V ⊕ E)).map Clause.toFormula =
      (φ.map Clause.toFormula).map (Proposition.subst (var ∘ Sum.inl)) := by
    simp only [CNF.relabel, List.map_map]
    exact List.map_congr_left fun c _ => Clause.toFormula_relabel_of_injective Sum.inl_injective c
  rw [hmap] at h
  exact h.of_relabel_inl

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
  | not => exact ⟨0, by simpa [gateFormula, Proposition.neg, Proposition.atoms] using hv⟩
  | and | or =>
    rcases (by simpa [gateFormula, Proposition.atoms] using hv : v = w (ws 0) ∨ v = w (ws 1)) with
      rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]

/-- Every De Morgan gate formula has symbol size at most `3`. -/
theorem size_gateFormula_le {n g : ℕ} (w : Wire n g → V)
    (line : Line Boolean.signature n g) : (gateFormula w line).size ≤ 3 := by
  obtain ⟨op, ws⟩ := line
  cases op with
  | const b => cases b <;> simp [gateFormula, Top.top, Proposition.verum, Bot.bot, Proposition.size]
  | not | and | or => simp [gateFormula, Proposition.neg, Bot.bot, Proposition.size]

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
  | gate _ line ih =>
    have := size_gateFormula_le (w ∘ Wire.castSucc) line
    have := ih (w ∘ Wire.castSucc)
    simp only [circuitExtLines, proofSize_cons, Formula.size_iff, Proposition.size]
    omega

/-- Every individual wire-extension line in `circuitExtLines w p` has symbol size at most `11`. -/
theorem size_mem_circuitExtLines_le {n g : ℕ} (w : Wire n g → V)
    (p : Program Boolean.signature n g) {χ : Formula V} (hχ : χ ∈ circuitExtLines w p) :
    χ.size ≤ 11 := by
  induction p with
  | empty => cases hχ
  | gate _ line ih =>
    rcases List.mem_cons.1 hχ with rfl | hχ
    · have := size_gateFormula_le (w ∘ Wire.castSucc) line
      simp only [Formula.size_iff, Proposition.size]
      omega
    · exact ih (w ∘ Wire.castSucc) hχ

/-- Every atom occurring in `circuitExtLines w p` lies in `Set.range w`. -/
theorem mem_range_of_mem_atoms_circuitExtLines {n g : ℕ} {w : Wire n g → V}
    {p : Program Boolean.signature n g} {χ : Formula V} (hχ : χ ∈ circuitExtLines w p) {v : V}
    (hv : v ∈ χ.atoms) : ∃ u : Wire n g, v = w u := by
  induction p with
  | empty => cases hχ
  | @gate k _ line ih =>
    rcases List.mem_cons.1 hχ with rfl | hχ
    · have hgate (hv' : v ∈ (gateFormula (w ∘ Wire.castSucc) line).atoms) :
          ∃ u : Wire n (k + 1), v = w u :=
        let ⟨a, ha⟩ := mem_atoms_gateFormula hv'
        ⟨(line.wires a).castSucc, ha⟩
      simp only [Formula.iff, Proposition.atoms, List.mem_append, List.mem_singleton] at hv
      rcases hv with (rfl | hv) | (hv | rfl)
      exacts [⟨.gate (Fin.last k), rfl⟩, hgate hv, hgate hv, ⟨.gate (Fin.last k), rfl⟩]
    · exact let ⟨u, hu⟩ := ih hχ
        ⟨u.castSucc, hu⟩

private theorem castSucc_ne_gate_last {n k : ℕ} (u : Wire n k) :
    u.castSucc ≠ (.gate (Fin.last k) : Wire n (k + 1)) := by
  cases u <;> simp [Wire.castSucc, Fin.castSucc_ne_last]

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
  | @gate k _ line ih =>
    refine (ih (fun j u hu => Wire.castSucc_injective (hw j.castSucc u.castSucc hu))
        (fun j => hΓ j.castSucc) (fun j => hφ j.castSucc)).ext
      (fun hv => let ⟨a, ha⟩ := mem_atoms_gateFormula hv
        castSucc_ne_gate_last (line.wires a) (hw (Fin.last k) _ ha.symm))
      (hΓ (Fin.last k)) (hφ (Fin.last k))
      fun _ hχ hv => let ⟨u, hu⟩ := mem_range_of_mem_atoms_circuitExtLines hχ hv
        castSucc_ne_gate_last u (hw (Fin.last k) _ hu.symm)

/-- **Semantic characterization of Boolean circuit wire extensions**: a valuation `σ : V → Bool`
satisfies every extension axiom in `circuitExtLines w p` if and only if every wire `u : Wire n g`
carries the exact Boolean trace value of `p` on the input bits `i ↦ σ (w (.input i))`. -/
theorem eval_circuitExtLines_iff_eq_trace {n g : ℕ} (w : Wire n g → V)
    (p : Program Boolean.signature n g) {σ : V → Bool} :
    (∀ χ ∈ circuitExtLines w p, χ.eval σ = true) ↔
      ∀ u : Wire n g, σ (w u) = p.trace Boolean.interpretation (fun i => σ (w (.input i))) u := by
  induction p with
  | empty => exact ⟨fun _ u => by cases u with | input _ => rfl | gate j => exact j.elim0, by simp⟩
  | @gate k q line ih =>
    simp only [circuitExtLines, List.forall_mem_cons, Formula.eval_iff, Proposition.eval_atom_bool,
      decide_eq_true_eq, eval_gateFormula, Function.comp_apply, Wire.castSucc_input,
      ih (w ∘ Wire.castSucc)]
    refine ⟨fun ⟨hhead, hu⟩ u => ?_, fun h => ?_⟩
    · cases u using Wire.lastCases with
      | last =>
        rw [hhead, Program.trace_gate_last]
        exact congrArg (Boolean.interpretation line.op) (funext fun a => hu (line.wires a))
      | castSucc u' => exact (hu u').trans (Program.trace_gate_castSucc q line _ _ u').symm
    · have hu (u' : Wire n k) := (h u'.castSucc).trans (Program.trace_gate_castSucc q line _ _ u')
      exact ⟨(h (.gate (Fin.last k))).trans ((Program.trace_gate_last q line _ _).trans
        (congrArg (Boolean.interpretation line.op) (funext fun a => (hu (line.wires a)).symm))), hu⟩

end EF

end Cslib.Logic.PL
