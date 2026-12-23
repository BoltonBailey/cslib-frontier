/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Redundancy.Basic
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resolution Under Restrictions and Refutation Completeness

Structural restriction of resolution proofs under partial assignments (`IsResProof.restrict`,
`resolution_under_restrictions`), variable-restricted proof normalization
(`IsResProof.restrict_to_vars`), embedding of resolution into `SBC⁻` (`sizeSBCNoNew_le_sizeRes`),
and refutation completeness with the explicit `2^(|var(Γ)| + 1) - 1` size upper bound
(`exists_isResProof_le_two_pow`, `sizeRes_le_two_pow_vars`).

## Relationship to list-based `CNF` resolution modules

List-based resolution restrictions, lifting, and completeness live in
`CslibFrontier/Logics/Propositional/Resolution/Proof.lean` (`Cslib.Logic.PL.CNF.IsProof.restrict`,
`Cslib.Logic.PL.CNF.IsProof.lift`, `Cslib.Logic.PL.CNF.IsProof.restrictBy`,
`Cslib.Logic.PL.CNF.exists_refutableInSize_iff_not_satisfiable`) and
`CslibFrontier/Logics/Propositional/Resolution/Restrict.lean`. The results here are proved
directly for the set-based `ClauseSet V` resolution system with explicit nontautological weakening
and nontautological resolvents, providing the restriction monotonicity of `sizeRes`, the
no-new-variable embedding into `sizeSBCNoNew`, and the explicit `2^(|var(Γ)| + 1) - 1` size bound
used in proof-complexity arguments for redundancy systems [BussThapen2021; Yolcu2024].

## Main results

* `IsResProof.restrict`, `resolution_under_restrictions`: restricting a resolution proof of `Γ`
  under a partial assignment `α` yields a resolution proof of `Γ|_α` of size at most the original,
  so `sizeRes (restrictFormula α Γ) ≤ sizeRes Γ`.
* `IsResProof.restrict_to_vars`, `sizeSBCNoNew_le_sizeRes`: every resolution proof normalizes to
  variables of `Γ` without increasing size, giving `sizeSBCNoNew Γ ≤ sizeRes Γ`.
* `exists_isResProof_le_two_pow`, `sizeRes_le_two_pow_vars`: every unsatisfiable formula `Γ` has a
  resolution refutation of length at most `2^(|var(Γ)| + 1) - 1`, so
  `sizeRes Γ ≤ 2^(|var(Γ)| + 1)`.

## References

* [S. Buss, N. Thapen, *DRAT and Propagation Redundancy Proofs Without New
  Variables*][BussThapen2021]
* [E. Yolcu, *Lower Bounds for Set-Blocked Clauses Proofs*][Yolcu2024]
-/

public section

namespace Cslib.Logic.PL.Redundancy

open Finset

section ResolutionRestrictions

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private lemma restrictClause_mono {α : PartialAssign V} {C D : Finset (Literal V)} (h : C ⊆ D) :
    restrictClause α C ⊆ restrictClause α D := by
  intro l hl
  obtain ⟨hlC, hne⟩ := mem_restrictClause.mp hl
  exact mem_restrictClause.mpr ⟨h hlC, hne⟩

omit [DecidableEq V] in
private lemma not_satisfiesClause_of_subset {α : PartialAssign V} {C D : Finset (Literal V)}
    (h : C ⊆ D) (hD : ¬ SatisfiesClause α D) : ¬ SatisfiesClause α C := fun hC => by
  obtain ⟨l, hl, hsat⟩ := satisfiesClause_iff.mp hC
  exact hD (satisfiesClause_iff.mpr ⟨l, h hl, hsat⟩)

private lemma subset_restrictClause_of_not_mem {α : PartialAssign V}
    {D' D R : Finset (Literal V)} {l : Literal V}
    (hsub : D' ⊆ restrictClause α D) (hl : l ∉ D') (herase : D.erase l ⊆ R) :
    D' ⊆ restrictClause α R := by
  intro m hm
  obtain ⟨hmD, hmf⟩ := mem_restrictClause.mp (hsub hm)
  exact mem_restrictClause.mpr ⟨herase (mem_erase.mpr ⟨fun h => hl (h ▸ hm), hmD⟩), hmf⟩

private lemma restrict_resolvent_sat_side {α : PartialAssign V}
    {D₁ D₂ R : Finset (Literal V)} {l : Literal V}
    (hsat₁ : SatisfiesClause α D₁) (hunsatR : ¬ SatisfiesClause α R)
    (hsub₁ : D₁.erase l ⊆ R) (hsub₂ : D₂.erase l.negate ⊆ R) :
    ¬ SatisfiesClause α D₂ ∧ restrictClause α D₂ ⊆ restrictClause α R := by
  obtain ⟨m, hm, hmsat⟩ := satisfiesClause_iff.mp hsat₁
  have hml : m = l := by
    by_contra hne
    exact hunsatR (satisfiesClause_iff.mpr ⟨m, hsub₁ (mem_erase.mpr ⟨hne, hm⟩), hmsat⟩)
  have hαl : α l.1 = some l.2 := by simpa [hml, satisfiesLit_iff] using hmsat
  have hunsat₂ : ¬ SatisfiesClause α D₂ := fun hsat₂ => by
    obtain ⟨q, hq, hqsat⟩ := satisfiesClause_iff.mp hsat₂
    by_cases hql : q = l.negate
    · rw [hql, satisfiesLit_iff] at hqsat
      rcases l with ⟨x, b⟩
      simp [Std.Internal.Sat.Literal.negate, hαl] at hqsat
    · exact hunsatR (satisfiesClause_iff.mpr ⟨q, hsub₂ (mem_erase.mpr ⟨hql, hq⟩), hqsat⟩)
  have hnot_mem : l.negate ∉ restrictClause α D₂ := by
    intro hmem
    have hne := (mem_restrictClause.mp hmem).2
    rcases l with ⟨x, b⟩
    simp [Std.Internal.Sat.Literal.negate, hαl] at hne
  exact ⟨hunsat₂, subset_restrictClause_of_not_mem Subset.rfl hnot_mem hsub₂⟩

private lemma restrict_res_step {α : PartialAssign V}
    {Γ Φ : ClauseSet V} {ds : List (Finset (Literal V))} {R : Finset (Literal V)}
    (hdderiv : IsClauseDerivation IsResStep (restrictFormula α Γ) ds)
    (hdown : ∀ C ∈ Φ, ¬ SatisfiesClause α C →
      ∃ D ∈ restrictFormula α Γ ∪ ds.toFinset, D ⊆ restrictClause α C)
    (hstep : IsResStep Φ R) (hunsatR : ¬ SatisfiesClause α R) :
    ∃ ds' : List (Finset (Literal V)),
      ds'.length ≤ ds.length + 1 ∧
      IsClauseDerivation IsResStep (restrictFormula α Γ) ds' ∧
      ds.toFinset ⊆ ds'.toFinset ∧
      (∃ D ∈ restrictFormula α Γ ∪ ds'.toFinset, D ⊆ restrictClause α R) ∧
      (∀ D ∈ ds'.toFinset, D ∈ ds.toFinset ∨ D ⊆ restrictClause α R) := by
  rcases isResStep_iff.mp hstep with ⟨D₁, hD₁, D₂, hD₂, x, hRes⟩ | ⟨E, hE, hW⟩
  · obtain ⟨-, -, hnt, hReq⟩ := isResolvent_iff.mp hRes
    have hsub₁R : D₁.erase (x, true) ⊆ R := hReq ▸ subset_union_left
    have hsub₂R : D₂.erase (x, false) ⊆ R := hReq ▸ subset_union_right
    by_cases hsat₁ : SatisfiesClause α D₁
    · obtain ⟨hunsat₂, hsubR⟩ := restrict_resolvent_sat_side hsat₁ hunsatR hsub₁R hsub₂R
      obtain ⟨D₂', hD₂', hsub₂⟩ := hdown D₂ hD₂ hunsat₂
      exact ⟨ds, Nat.le_succ _, hdderiv, Subset.rfl,
        ⟨D₂', hD₂', hsub₂.trans hsubR⟩, fun _ hD => Or.inl hD⟩
    · by_cases hsat₂ : SatisfiesClause α D₂
      · obtain ⟨-, hsubR⟩ :=
          restrict_resolvent_sat_side (l := (x, false)) hsat₂ hunsatR hsub₂R hsub₁R
        obtain ⟨D₁', hD₁', hsub₁⟩ := hdown D₁ hD₁ hsat₁
        exact ⟨ds, Nat.le_succ _, hdderiv, Subset.rfl,
          ⟨D₁', hD₁', hsub₁.trans hsubR⟩, fun _ hD => Or.inl hD⟩
      · obtain ⟨D₁', hD₁', hsub₁⟩ := hdown D₁ hD₁ hsat₁
        obtain ⟨D₂', hD₂', hsub₂⟩ := hdown D₂ hD₂ hsat₂
        by_cases hx₁ : (x, true) ∈ D₁'
        · by_cases hx₂ : (x, false) ∈ D₂'
          · let R' := D₁'.erase (x, true) ∪ D₂'.erase (x, false)
            have hR'sub : R' ⊆ restrictClause α R := union_subset
              (subset_restrictClause_of_not_mem (Subset.trans (erase_subset _ _) hsub₁)
                (notMem_erase _ _) hsub₁R)
              (subset_restrictClause_of_not_mem (Subset.trans (erase_subset _ _) hsub₂)
                (notMem_erase _ _) hsub₂R)
            have hR'nt : IsNontaut R' :=
              ((hReq ▸ hnt).subset (restrictClause_subset α R)).subset hR'sub
            have hstepR' : IsResStep (restrictFormula α Γ ∪ ds.toFinset) R' :=
              isResStep_iff.mpr (Or.inl ⟨D₁', hD₁', D₂', hD₂', x,
                isResolvent_iff.mpr ⟨hx₁, hx₂, hR'nt, rfl⟩⟩)
            refine ⟨ds ++ [R'], by simp,
              hdderiv.append (IsClauseDerivation.singleton hstepR'),
              by intro D hD; simp [hD], ⟨R', by simp, hR'sub⟩, fun D hD => ?_⟩
            simp only [List.mem_toFinset, List.mem_append, List.mem_singleton] at hD
            exact hD.elim (fun h => Or.inl (List.mem_toFinset.mpr h)) fun h => Or.inr (h ▸ hR'sub)
          · exact ⟨ds, Nat.le_succ _, hdderiv, Subset.rfl,
              ⟨D₂', hD₂', subset_restrictClause_of_not_mem hsub₂ hx₂ hsub₂R⟩,
              fun _ hD => Or.inl hD⟩
        · exact ⟨ds, Nat.le_succ _, hdderiv, Subset.rfl,
            ⟨D₁', hD₁', subset_restrictClause_of_not_mem hsub₁ hx₁ hsub₁R⟩,
            fun _ hD => Or.inl hD⟩
  · obtain ⟨hEsub, -⟩ := isWeakening_iff.mp hW
    obtain ⟨E', hE', hsubE⟩ := hdown E hE (not_satisfiesClause_of_subset hEsub hunsatR)
    exact ⟨ds, Nat.le_succ _, hdderiv, Subset.rfl,
      ⟨E', hE', hsubE.trans (restrictClause_mono hEsub)⟩, fun _ hD => Or.inl hD⟩

/-- Structural restriction of a resolution proof under a partial assignment `α`: produces a
resolution proof of `Γ|_α` of size at most `|pf|` such that every clause in the new proof is a
subset of `C|_α` for some clause `C` in `pf.getLast` not satisfied by `α`. -/
theorem IsResProof.restrict {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsResProof Γ pf) (α : PartialAssign V) :
    ∃ pf', IsResProof (restrictFormula α Γ) pf' ∧
      pf'.length ≤ pf.length ∧
      ∀ Φ ∈ pf', ∀ D ∈ Φ,
        ∃ C ∈ pf.getLast (isResProof_iff.mp hpf).ne_nil,
          ¬ SatisfiesClause α C ∧ D ⊆ restrictClause α C := by
  obtain ⟨cs, rfl, -, hderiv, hbot⟩ := (isResProof_iff.mp hpf).exists_trace
  have hbuild : ∀ k (hk : k ≤ cs.length),
      ∃ ds : List (Finset (Literal V)),
        ds.length ≤ k ∧
        IsClauseDerivation IsResStep (restrictFormula α Γ) ds ∧
        (∀ C ∈ Γ ∪ (cs.take k).toFinset, ¬ SatisfiesClause α C →
          ∃ D ∈ restrictFormula α Γ ∪ ds.toFinset, D ⊆ restrictClause α C) ∧
        (∀ D ∈ restrictFormula α Γ ∪ ds.toFinset,
          ∃ C ∈ Γ ∪ (cs.take k).toFinset, ¬ SatisfiesClause α C ∧ D ⊆ restrictClause α C) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], le_rfl, IsClauseDerivation.nil _ _, ?_, ?_⟩
      · intro C hC hunsat
        simp only [List.take_zero, List.toFinset_nil, union_empty] at hC ⊢
        exact ⟨restrictClause α C, mem_restrictFormula.mpr ⟨C, hC, hunsat, rfl⟩, Subset.rfl⟩
      · intro D hD
        simp only [List.take_zero, List.toFinset_nil, union_empty] at hD ⊢
        obtain ⟨C, hC, hunsat, rfl⟩ := mem_restrictFormula.mp hD
        exact ⟨C, hC, hunsat, Subset.rfl⟩
    | succ k ih =>
      intro hk
      have hlt : k < cs.length := Nat.lt_of_succ_le hk
      obtain ⟨ds, hdslen, hdderiv, hdown, hup⟩ := ih (Nat.le_of_lt hlt)
      set Φk : ClauseSet V := Γ ∪ (cs.take k).toFinset
      set Φk1 : ClauseSet V := Γ ∪ (cs.take (k + 1)).toFinset
      have hΦk1 : Φk1 = insert cs[k] Φk := union_toFinset_take_succ Γ cs hlt
      by_cases hsatk : SatisfiesClause α cs[k]
      · refine ⟨ds, hdslen.trans (Nat.le_succ k), hdderiv, ?_, ?_⟩
        · intro C hC hunsat
          rw [hΦk1] at hC
          exact (mem_insert.mp hC).elim (fun h => absurd (h ▸ hsatk) hunsat)
            (fun hC' => hdown C hC' hunsat)
        · intro D hD
          obtain ⟨C, hC, hunsat, hsub⟩ := hup D hD
          exact ⟨C, hΦk1 ▸ mem_insert_of_mem hC, hunsat, hsub⟩
      · obtain ⟨ds', hds'len, hds'deriv, hds_sub, hnew, hup'⟩ :=
          restrict_res_step hdderiv hdown (isClauseDerivation_iff.mp hderiv k hlt) hsatk
        refine ⟨ds', hds'len.trans (Nat.add_le_add_right hdslen 1), hds'deriv, ?_, ?_⟩
        · intro C hC hunsat
          rw [hΦk1] at hC
          rcases mem_insert.mp hC with rfl | hC'
          · exact hnew
          · obtain ⟨D, hD, hsubD⟩ := hdown C hC' hunsat
            exact ⟨D, union_subset_union_right hds_sub hD, hsubD⟩
        · intro D hD
          rcases mem_union.mp hD with hDΓ | hDds'
          · obtain ⟨C, hC, hunsat, hsubC⟩ := hup D (mem_union_left _ hDΓ)
            exact ⟨C, hΦk1 ▸ mem_insert_of_mem hC, hunsat, hsubC⟩
          · rcases hup' D hDds' with hDds | hsubk
            · obtain ⟨C, hC, hunsat, hsubC⟩ := hup D (mem_union_right _ hDds)
              exact ⟨C, hΦk1 ▸ mem_insert_of_mem hC, hunsat, hsubC⟩
            · exact ⟨cs[k], hΦk1 ▸ mem_insert_self _ _, hsatk, hsubk⟩
  obtain ⟨ds, hdslen, hdderiv, hdown, hup⟩ := hbuild cs.length le_rfl
  have hbot_unsat : ¬ SatisfiesClause α (∅ : Finset (Literal V)) := fun h => by
    obtain ⟨l, hl, -⟩ := satisfiesClause_iff.mp h; simp at hl
  have hbot' : (∅ : Finset (Literal V)) ∈ restrictFormula α Γ ∪ ds.toFinset := by
    obtain ⟨D, hD, hsub⟩ := hdown ∅ (by simpa using hbot) hbot_unsat
    have hDempty : D = ∅ := Finset.subset_empty.mp (hsub.trans (restrictClause_subset α ∅))
    rwa [hDempty] at hD
  refine ⟨traceOfClauses (restrictFormula α Γ) ds,
    isResProof_iff.mpr (isClauseProof_traceOfClauses hdderiv hbot'),
    by simp; omega, ?_⟩
  intro Φ hΦ D hD
  obtain ⟨i, -, rfl⟩ := mem_traceOfClauses_iff.mp hΦ
  have hD_in : D ∈ restrictFormula α Γ ∪ ds.toFinset := by
    rcases mem_union.mp hD with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _
        (List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp h)))
  obtain ⟨C, hC, hunsat, hsub⟩ := hup D hD_in
  rw [List.take_length] at hC
  refine ⟨C, ?_, hunsat, hsub⟩
  rw [traceOfClauses_getLast]
  exact hC

/-- Resolution proof size is nonincreasing under partial-assignment restrictions:
For every formula `Γ` and every partial assignment `α`, `size_Res(Γ|_α) ≤ size_Res(Γ)`. -/
theorem resolution_under_restrictions (Γ : ClauseSet V) (α : PartialAssign V) :
    sizeRes (restrictFormula α Γ) ≤ sizeRes Γ := by
  refine le_sizeRes_of_forall fun pf hpf => ?_
  obtain ⟨pf', hpf', hlen, -⟩ := hpf.restrict α
  exact (sizeRes_le_of_proof hpf').trans (ENat.natCast_le_natCast.mpr hlen)

/-- Every resolution proof of `Γ` can be restricted without increasing size so that all variables
in the proof belong to `varsFormula Γ`. -/
lemma IsResProof.restrict_to_vars {Γ : ClauseSet V} {pf : List (ClauseSet V)}
    (hpf : IsResProof Γ pf) :
    ∃ pf', IsResProof Γ pf' ∧ pf'.length ≤ pf.length ∧ ProofNoNewVars Γ pf' := by
  let α : PartialAssign V := fun v => if v ∈ varsFormula Γ then none else some true
  have hΓeq : restrictFormula α Γ = Γ :=
    restrictFormula_eq_self fun v hv => by simp only [α, hv, ↓reduceIte]
  obtain ⟨pf', hpf', hlen, hsub⟩ := hpf.restrict α
  rw [hΓeq] at hpf'
  refine ⟨pf', hpf', hlen, proofNoNewVars_iff.mpr fun Φ hΦ v hv => ?_⟩
  obtain ⟨D, hD, hvD⟩ := mem_varsFormula.mp hv
  obtain ⟨C, -, hunsat, hDC⟩ := hsub Φ hΦ D hD
  obtain ⟨b, hvb⟩ := mem_varsClause.mp hvD
  obtain ⟨hvbC, hne⟩ := mem_restrictClause.mp (hDC hvb)
  by_contra hvΓ
  have hαv : α v = some true := by simp only [α, hvΓ, ↓reduceIte]
  cases b
  · simp [hαv] at hne
  · exact hunsat (satisfiesClause_iff.mpr ⟨(v, true), hvbC, satisfiesLit_iff.mpr hαv⟩)

/-- Every `SBC⁻` proof size is bounded above by the resolution proof size. -/
lemma sizeSBCNoNew_le_sizeRes (Γ : ClauseSet V) : sizeSBCNoNew Γ ≤ sizeRes Γ := by
  refine le_sizeRes_of_forall fun pf hpf => ?_
  obtain ⟨pf', hpf', hlen, hvars⟩ := hpf.restrict_to_vars
  have hsbc : IsSBCNoNewVarProof Γ pf' :=
    isSBCNoNewVarProof_iff.mpr
      ⟨isSBCProof_iff.mpr ((isResProof_iff.mp hpf').mono_step fun _ _ h =>
        isSBCStep_iff.mpr (Or.inl h)), hvars⟩
  exact (sizeSBCNoNew_le_of_proof hsbc).trans (ENat.natCast_le_natCast.mpr hlen)

end ResolutionRestrictions

/-! ### Completeness and `2^(|var(Γ)| + 1)` size upper bound for Resolution -/

section ResolutionCompleteness

variable {V : Type*} [DecidableEq V]

private lemma varsFormula_restrictFormula_single {Γ : ClauseSet V} {v : V} {b : Bool} :
    varsFormula (restrictFormula (fun u => if u = v then some b else none) Γ) ⊆
      (varsFormula Γ).erase v := by
  intro u hu
  obtain ⟨D, hD, huD⟩ := mem_varsFormula.mp hu
  obtain ⟨C, hC, hunsat, rfl⟩ := mem_restrictFormula.mp hD
  obtain ⟨b', hb'⟩ := mem_varsClause.mp huD
  obtain ⟨hb'C, hne⟩ := mem_restrictClause.mp hb'
  refine mem_erase.mpr ⟨?_, mem_varsFormula.mpr ⟨C, hC, mem_varsClause.mpr ⟨b', hb'C⟩⟩⟩
  rintro rfl
  cases b' <;> cases b
  · exact hunsat (satisfiesClause_iff.mpr ⟨(u, false), hb'C, by simp [satisfiesLit_iff]⟩)
  · simp at hne
  · simp at hne
  · exact hunsat (satisfiesClause_iff.mpr ⟨(u, true), hb'C, by simp [satisfiesLit_iff]⟩)

private lemma not_formulaSat_restrict_single {Γ : ClauseSet V} {v : V} {b : Bool}
    (hunsat : ¬ ClauseSet.Satisfiable Γ) :
    ¬ ClauseSet.Satisfiable
      (restrictFormula (fun u => if u = v then some b else none) Γ) := fun hsat => by
  obtain ⟨σ, hσ⟩ := hsat
  refine hunsat (⟨Function.update σ v b, fun C hC => ?_⟩)
  by_cases hvb : (v, b) ∈ C
  · exact ⟨(v, b), hvb, by simp⟩
  · have hnot : ¬ SatisfiesClause (fun u => if u = v then some b else none) C := fun hsatC => by
      obtain ⟨⟨u, b'⟩, huC, hsat'⟩ := satisfiesClause_iff.mp hsatC
      rw [satisfiesLit_iff] at hsat'
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, Option.some.injEq] at hsat'
        subst hsat'
        exact hvb huC
      · simp [huv] at hsat'
    have hmem : restrictClause (fun u => if u = v then some b else none) C ∈
        restrictFormula (fun u => if u = v then some b else none) Γ :=
      mem_restrictFormula.mpr ⟨C, hC, hnot, rfl⟩
    obtain ⟨⟨u, b'⟩, huR, hsat'⟩ := hσ _ hmem
    obtain ⟨huC, hne⟩ := mem_restrictClause.mp huR
    have huv : u ≠ v := by
      rintro rfl
      cases b' <;> cases b <;> simp_all
    exact ⟨(u, b'), huC, by simpa [Function.update_of_ne huv] using hsat'⟩

private lemma isNontaut_insert_fresh {C : Finset (Literal V)} {l : Literal V}
    (hC : IsNontaut C) (hfresh : l.1 ∉ varsClause C) : IsNontaut (insert l C) := by
  rw [isNontaut_iff]
  intro m hm hmn
  rcases mem_insert.mp hm with rfl | hmC <;> rcases mem_insert.mp hmn with hmnl | hmnC
  · rcases m with ⟨v, b⟩
    simp [Std.Internal.Sat.Literal.negate] at hmnl
  · exact hfresh (mem_varsClause.mpr ⟨!m.2, hmnC⟩)
  · have hm_eq : m = l.negate := by
      have := congrArg Std.Internal.Sat.Literal.negate hmnl
      simpa [negate_negate] using this
    have hneg_eq : l.negate = (l.1, !l.2) := rfl
    exact hfresh (mem_varsClause.mpr ⟨!l.2, hneg_eq ▸ hm_eq ▸ hmC⟩)
  · exact isNontaut_iff.mp hC m hmC hmnC

private lemma lift_res_derivation {Γ : ClauseSet V} {v : V} {b : Bool}
    {ds : List (Finset (Literal V))}
    (hderiv : IsClauseDerivation IsResStep
      (restrictFormula (fun u => if u = v then some b else none) Γ) ds)
    (hv_ds : ∀ D ∈ ds, v ∉ varsClause D) :
    ∃ cs : List (Finset (Literal V)),
      cs.length ≤ ds.length ∧
      IsClauseDerivation IsResStep Γ cs ∧
      ∀ D ∈ restrictFormula (fun u => if u = v then some b else none) Γ ∪ ds.toFinset,
        ∃ C ∈ Γ ∪ cs.toFinset, D ⊆ C ∧ C ⊆ insert (v, !b) D := by
  set α : PartialAssign V := fun u => if u = v then some b else none
  have hbuild : ∀ k (hk : k ≤ ds.length),
      ∃ cs : List (Finset (Literal V)),
        cs.length ≤ k ∧
        IsClauseDerivation IsResStep Γ cs ∧
        ∀ D ∈ restrictFormula α Γ ∪ (ds.take k).toFinset,
          ∃ C ∈ Γ ∪ cs.toFinset, D ⊆ C ∧ C ⊆ insert (v, !b) D := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨[], le_rfl, IsClauseDerivation.nil _ _, ?_⟩
      intro D hD
      simp only [List.take_zero, List.toFinset_nil, union_empty] at hD
      obtain ⟨C, hC, -, rfl⟩ := mem_restrictFormula.mp hD
      refine ⟨C, mem_union_left _ hC, restrictClause_subset α C, fun ⟨u, b'⟩ hl => ?_⟩
      by_cases hfal : α u = some (!b')
      · by_cases huv : u = v
        · subst huv
          simp only [α, ↓reduceIte, Option.some.injEq] at hfal
          have hb' : b' = !b := by cases b <;> cases b' <;> first | rfl | cases hfal
          subst hb'
          exact mem_insert_self _ _
        · simp [α, huv] at hfal
      · exact mem_insert_of_mem (mem_restrictClause.mpr ⟨hl, hfal⟩)
    | succ k ih =>
      intro hk
      have hlt : k < ds.length := Nat.lt_of_succ_le hk
      obtain ⟨cs, hcslen, hcsderiv, hlift⟩ := ih (Nat.le_of_lt hlt)
      set Ψk := restrictFormula α Γ ∪ (ds.take k).toFinset
      have hstepk : IsResStep Ψk ds[k] := isClauseDerivation_iff.mp hderiv k hlt
      have hv_k : v ∉ varsClause ds[k] := hv_ds ds[k] (List.getElem_mem hlt)
      have hstep_lift : ∃ C, IsResStep (Γ ∪ cs.toFinset) C ∧
          ds[k] ⊆ C ∧ C ⊆ insert (v, !b) ds[k] := by
        rcases isResStep_iff.mp hstepk with ⟨D₁, hD₁, D₂, hD₂, x, hRes⟩ | ⟨E, hE, hW⟩
        · obtain ⟨hx₁, hx₂, hnt, hReq⟩ := isResolvent_iff.mp hRes
          obtain ⟨C₁, hC₁, hD₁C₁, hC₁sub⟩ := hlift D₁ hD₁
          obtain ⟨C₂, hC₂, hD₂C₂, hC₂sub⟩ := hlift D₂ hD₂
          let R' := C₁.erase (x, true) ∪ C₂.erase (x, false)
          have hsub₁ : ds[k] ⊆ R' := by
            rw [hReq]
            exact union_subset
              (erase_subset_erase _ hD₁C₁ |>.trans subset_union_left)
              (erase_subset_erase _ hD₂C₂ |>.trans subset_union_right)
          have hsub₂ : R' ⊆ insert (v, !b) ds[k] := by
            intro l hl
            rcases mem_union.mp hl with hl₁ | hl₂
            · obtain ⟨hne, hlC₁⟩ := mem_erase.mp hl₁
              exact (mem_insert.mp (hC₁sub hlC₁)).elim (fun h => h ▸ mem_insert_self _ _)
                fun hlD₁ => mem_insert_of_mem (hReq ▸ mem_union_left _ (mem_erase.mpr ⟨hne, hlD₁⟩))
            · obtain ⟨hne, hlC₂⟩ := mem_erase.mp hl₂
              exact (mem_insert.mp (hC₂sub hlC₂)).elim (fun h => h ▸ mem_insert_self _ _)
                fun hlD₂ => mem_insert_of_mem (hReq ▸ mem_union_right _ (mem_erase.mpr ⟨hne, hlD₂⟩))
          have hR'nt : IsNontaut R' :=
            (isNontaut_insert_fresh (hReq ▸ hnt) hv_k).subset hsub₂
          exact ⟨R', isResStep_iff.mpr (Or.inl ⟨C₁, hC₁, C₂, hC₂, x,
            isResolvent_iff.mpr ⟨hD₁C₁ hx₁, hD₂C₂ hx₂, hR'nt, rfl⟩⟩),
            hsub₁, hsub₂⟩
        · obtain ⟨hEsub, hnt⟩ := isWeakening_iff.mp hW
          obtain ⟨CE, hCE, -, hCEsub⟩ := hlift E hE
          let R' := insert (v, !b) ds[k]
          have hR'nt : IsNontaut R' := isNontaut_insert_fresh hnt hv_k
          have hCER' : CE ⊆ R' := hCEsub.trans (insert_subset_insert _ hEsub)
          exact ⟨R', isResStep_iff.mpr (Or.inr ⟨CE, hCE, isWeakening_iff.mpr ⟨hCER', hR'nt⟩⟩),
            subset_insert _ _, Subset.rfl⟩
      obtain ⟨C, hCstep, hsub₁, hsub₂⟩ := hstep_lift
      refine ⟨cs ++ [C], by simp; omega,
        hcsderiv.append (IsClauseDerivation.singleton hCstep), fun D hD => ?_⟩
      rw [union_toFinset_take_succ (restrictFormula α Γ) ds hlt] at hD
      rcases mem_insert.mp hD with rfl | hDold
      · exact ⟨C, by simp, hsub₁, hsub₂⟩
      · obtain ⟨C', hC', h1, h2⟩ := hlift D hDold
        exact ⟨C', by rw [List.toFinset_append, ← union_assoc]; exact mem_union_left _ hC',
          h1, h2⟩
  obtain ⟨cs, hcslen, hcsderiv, hlift⟩ := hbuild ds.length le_rfl
  rw [List.take_length] at hlift
  exact ⟨cs, hcslen, hcsderiv, hlift⟩

/-- Refutation completeness of resolution with explicit exponential size upper bound
`size_Res(Γ) ≤ 2^(|var(Γ)| + 1) - 1`. -/
theorem exists_isResProof_le_two_pow :
    ∀ (n : ℕ) {Γ : ClauseSet V}, (varsFormula Γ).card ≤ n → ¬ ClauseSet.Satisfiable Γ →
      ∃ pf, IsResProof Γ pf ∧ pf.length ≤ 2 ^ (n + 1) - 1 := by
  intro n
  induction n with
  | zero =>
    intro Γ hcard hunsat
    have hempty_vars : varsFormula Γ = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hbot : (∅ : Finset (Literal V)) ∈ Γ := by
      by_contra hnbot
      refine hunsat (⟨fun _ => false, fun C hC => ?_⟩)
      have hCne : C.Nonempty := Finset.ne_empty_iff_nonempty.symm.mpr fun h => hnbot (h ▸ hC)
      obtain ⟨l, hl⟩ := hCne
      have hv : l.1 ∈ varsFormula Γ := mem_varsFormula.mpr ⟨C, hC, mem_varsClause.mpr ⟨l.2, hl⟩⟩
      rw [hempty_vars] at hv
      simp at hv
    exact ⟨[Γ], isResProof_singleton_of_empty_mem hbot, by norm_num⟩
  | succ n ih =>
    intro Γ hcard hunsat
    by_cases hle : (varsFormula Γ).card ≤ n
    · obtain ⟨pf, hpf, hlen⟩ := ih hle hunsat
      have hpow : 2 ^ (n + 1) ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact ⟨pf, hpf, hlen.trans (Nat.sub_le_sub_right hpow 1)⟩
    · have hne : (varsFormula Γ).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      have hlift_branch (b : Bool) :
          ∃ cs : List (Finset (Literal V)),
            cs.length + 1 ≤ 2 ^ (n + 1) - 1 ∧
            IsClauseDerivation IsResStep Γ cs ∧
            ((∅ : Finset (Literal V)) ∈ Γ ∪ cs.toFinset ∨
              ({(v, !b)} : Finset (Literal V)) ∈ Γ ∪ cs.toFinset) := by
        set Γb := restrictFormula (fun u => if u = v then some b else none) Γ
        have hkb : (varsFormula Γb).card ≤ n := by
          finset_card
            [(varsFormula_restrictFormula_single : varsFormula Γb ⊆ (varsFormula Γ).erase v)]
        obtain ⟨pf₀, hpf₀, hlen₀⟩ := ih hkb (not_formulaSat_restrict_single hunsat)
        obtain ⟨pf₁, hpf₁, hlen₁, hvars₁⟩ := hpf₀.restrict_to_vars
        obtain ⟨ds, rfl, hdslen, hdderiv, hbot⟩ := (isResProof_iff.mp hpf₁).exists_trace
        have hv_ds : ∀ D ∈ ds, v ∉ varsClause D := by
          intro D hD hvD
          have hΦmem : Γb ∪ ds.toFinset ∈ traceOfClauses Γb ds :=
            mem_traceOfClauses_iff.mpr ⟨ds.length, le_rfl, by simp⟩
          have hvΓb : v ∈ varsFormula Γb :=
            proofNoNewVars_iff.mp hvars₁ _ hΦmem
              (mem_varsFormula.mpr ⟨D, mem_union_right _ (List.mem_toFinset.mpr hD), hvD⟩)
          exact (mem_erase.mp (varsFormula_restrictFormula_single hvΓb)).1 rfl
        obtain ⟨cs, hcslen, hcsderiv, hlift⟩ := lift_res_derivation hdderiv hv_ds
        obtain ⟨C, hCmem, -, hCsub⟩ := hlift ∅ hbot
        have hC_cases : C = ∅ ∨ C = {(v, !b)} := by
          have hsub' : C ⊆ {(v, !b)} := by simpa using hCsub
          rw [Finset.subset_singleton_iff] at hsub'
          exact hsub'
        refine ⟨cs, by omega, hcsderiv, ?_⟩
        rcases hC_cases with rfl | rfl
        · exact Or.inl hCmem
        · exact Or.inr hCmem
      obtain ⟨cs₀, hlen₀, hderiv₀, hres₀⟩ := hlift_branch false
      obtain ⟨cs₁, hlen₁, hderiv₁, hres₁⟩ := hlift_branch true
      have hpow2 : 2 ^ (n + 1) ≥ 2 := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpow_step : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
      rcases hres₀ with hbot₀ | hunit₀
      · refine ⟨traceOfClauses Γ cs₀,
          isResProof_iff.mpr (isClauseProof_traceOfClauses hderiv₀ hbot₀), ?_⟩
        rw [traceOfClauses_length]; omega
      · rcases hres₁ with hbot₁ | hunit₁
        · refine ⟨traceOfClauses Γ cs₁,
            isResProof_iff.mpr (isClauseProof_traceOfClauses hderiv₁ hbot₁), ?_⟩
          rw [traceOfClauses_length]; omega
        · have hderiv₁' : IsClauseDerivation IsResStep (Γ ∪ cs₀.toFinset) cs₁ :=
            hderiv₁.mono_axioms (fun hsub h => h.mono hsub) subset_union_left
          have hstep_bot : IsResStep (Γ ∪ (cs₀ ++ cs₁).toFinset) ∅ := by
            refine isResStep_iff.mpr (Or.inl ⟨{(v, true)}, ?_, {(v, false)}, ?_, v,
              isResolvent_iff.mpr ⟨mem_singleton_self _, mem_singleton_self _,
                by simp [isNontaut_empty], by simp⟩⟩)
            · rw [List.toFinset_append, ← union_assoc]
              exact mem_union_left _ (by simpa using hunit₀)
            · rw [List.toFinset_append]
              have hunit₁' : ({(v, false)} : Finset (Literal V)) ∈ Γ ∪ cs₁.toFinset := by
                simpa using hunit₁
              rcases mem_union.mp hunit₁' with h | h
              · exact mem_union_left _ h
              · exact mem_union_right _ (mem_union_right _ h)
          have hderiv_all : IsClauseDerivation IsResStep Γ ((cs₀ ++ cs₁) ++ [∅]) :=
            (hderiv₀.append hderiv₁').append (IsClauseDerivation.singleton hstep_bot)
          refine ⟨traceOfClauses Γ ((cs₀ ++ cs₁) ++ [∅]),
            isResProof_iff.mpr (isClauseProof_traceOfClauses hderiv_all (by simp)), ?_⟩
          rw [traceOfClauses_length]
          simp only [List.length_append, List.length_singleton]
          omega

/-- For every unsatisfiable formula `Γ`, `size_Res(Γ) ≤ 2^(|var(Γ)| + 1)`. -/
theorem sizeRes_le_two_pow_vars {Γ : ClauseSet V} (hunsat : ¬ ClauseSet.Satisfiable Γ) :
    sizeRes Γ ≤ ((2 ^ ((varsFormula Γ).card + 1) : ℕ) : ℕ∞) := by
  obtain ⟨pf, hpf, hlen⟩ := exists_isResProof_le_two_pow (varsFormula Γ).card le_rfl hunsat
  exact (sizeRes_le_of_proof hpf).trans (ENat.natCast_le_natCast.mpr (hlen.trans (Nat.sub_le _ _)))

end ResolutionCompleteness

end Cslib.Logic.PL.Redundancy
