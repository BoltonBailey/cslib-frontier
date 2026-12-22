/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Restriction
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Ring

/-!
# Degree-Preserving PCR-to-PC Translation and Twin-Variable Systems

This module provides the general degree-preserving `PCR → PC` projection over any commutative ring
`R` under the affine literal substitution `X (v, true) ↦ X v`, `X (v, false) ↦ 1 - X v`
(`MvPolynomial.aeval (Literal.truthPoly R)` [AlekhnovichBenSassonRazborovWigderson2002, §4.1]),
together with the general twin-variable `PCR` embedding `PC.toPCRSystem`:

1. **General `aeval (Literal.truthPoly R)` projection:** any twin-variable `PC` refutation of `G`
   of degree at most `d` translates directly to a single-variable `PC` refutation of `F` of degree
   at most `d` whenever every degree-`≤ d` input of `G` projects to `0` or a degree-`≤ d` derivable
   polynomial of `F` (with `Subsingleton R → G ≠ [] → F ≠ []` to handle the trivial ring)
   (`Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_truthPoly`).
2. **Twin-variable polynomial systems (`Cslib.Logic.PL.PC.toPCRSystem`):** embeds any
   single-variable polynomial list `F` via `v ↦ (v, true)` alongside `PCR.axioms V R`, with
   membership (`PC.mem_toPCRSystem`), Boolean-evaluation (`PC.eval_toPCRSystem_eq_zero_iff`), and
   exact degree equivalence (`PC.refutableInDegree_toPCRSystem_iff`) characterizations. This
   unifies twin-variable algebraic encodings such as `Algebraic.algFPHPWithTwins` and twin-variable
   subset sum.
3. **Arbitrary-CNF `PCR → PC` projection:** for any CNF `φ` (including clauses with repeated
   literals, without a `Nodup` assumption), `Clause.aeval_truthPoly_toPCRPoly` identifies the
   projection of `c.toPCRPoly R` with `Clause.toBoolPoly R c.dedup`, yielding
   `Cslib.Logic.PL.PC.RefutableInDegree.of_pcr_dedup`, which `PCRProjection.lean`'s
   `PC.RefutableInDegree.of_pcr` specializes on duplicate-free CNFs.

## Main definitions

* `Cslib.Logic.PL.PC.toPCRSystem`: twin-variable `PCR` embedding of a single-variable polynomial
  system.

## Main results

* `Cslib.Logic.PL.PC.RefutableInDegree.of_aeval_truthPoly`: general degree-preserving `PCR → PC`
  projection under `aeval (Literal.truthPoly R)`.
* `Cslib.Logic.PL.PC.mem_toPCRSystem`, `Cslib.Logic.PL.PC.eval_toPCRSystem_eq_zero_iff`,
  `Cslib.Logic.PL.PC.refutableInDegree_toPCRSystem_iff`: membership, evaluation, and exact
  degree equivalence for `PC.toPCRSystem`.
* `Cslib.Logic.PL.Clause.aeval_truthPoly_toPCRPoly`,
  `Cslib.Logic.PL.PC.RefutableInDegree.of_pcr_dedup`: degree-preserving `PCR → PC` projection for
  arbitrary CNFs onto deduplicated original-variable clause polynomials.

## References

* [M. Alekhnovich, E. Ben-Sasson, A. A. Razborov, A. Wigderson, *Space Complexity in Propositional
  Calculus*, §4.1][AlekhnovichBenSassonRazborovWigderson2002]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Cslib.BitString Cslib.Logic.PL.Algebraic

section TwinProjection

variable {V R : Type*} [CommRing R]

/-- General degree-preserving projection for `PC.RefutableInDegree`: any twin-variable `PC`
refutation of `G` of degree at most `d` projects to a single-variable `PC` refutation of `F` of
degree at most `d` over any `[CommRing R]`, provided every `g ∈ G` of degree at most `d` projects
via `aeval (Literal.truthPoly R)` to `0` or has a degree-`≤ d` derivation from `F` (with
`hsub : Subsingleton R → G ≠ [] → F ≠ []` for the trivial ring, where refutability is equivalent to
nonemptiness of the input list). -/
theorem PC.RefutableInDegree.of_aeval_truthPoly
    {G : List (MvPolynomial (Literal V) R)} {F : List (MvPolynomial V R)} {d : ℕ}
    (hG : ∀ g ∈ G, g.totalDegree ≤ d →
      aeval (Literal.truthPoly R) g = 0 ∨
        ∃ mg, PC.IsProof F mg ∧ aeval (Literal.truthPoly R) g ∈ mg ∧ PC.degree mg ≤ d)
    (hsub : Subsingleton R → G ≠ [] → F ≠ [])
    (h : PC.RefutableInDegree G d) :
    PC.RefutableInDegree F d := by
  rcases subsingleton_or_nontrivial R with hss | _
  · obtain ⟨ls, hls, h1, -⟩ := h
    have hGne : G ≠ [] := fun hemp => by
      simp [(hemp ▸ hls).eq_nil_of_nil] at h1
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil F (hsub hss hGne)
    exact ⟨[f], PC.IsProof.nil.mem hf, by simp [Subsingleton.elim (1 : MvPolynomial V R) f],
      by simp [Subsingleton.elim f 0]⟩
  · exact h.aeval_of_totalDegree_le_one Literal.totalDegree_truthPoly_le
      fun g hg hgd => PC.mem_derivable.2 (hG g hg hgd)

/-- General embedding of any single-variable polynomial system `F` into twin-variable `PCR`,
renaming `v` to `(v, true)` and adjoining all `PCR` complementarity and Boolean axioms. -/
@[expose] noncomputable def PC.toPCRSystem [Fintype V]
    (F : List (MvPolynomial V R)) : List (MvPolynomial (Literal V) R) :=
  F.map (MvPolynomial.rename fun v => (v, true)) ++ PCR.axioms V R

/-- Membership characterization for `PC.toPCRSystem`. -/
theorem PC.mem_toPCRSystem [Fintype V] {F : List (MvPolynomial V R)}
    {p : MvPolynomial (Literal V) R} :
    p ∈ PC.toPCRSystem F ↔
      (∃ f ∈ F, MvPolynomial.rename (fun v => (v, true)) f = p) ∨ p ∈ PCR.axioms V R := by
  simp only [PC.toPCRSystem, List.mem_append, List.mem_map]

/-- At complementary Boolean coordinates, `PC.toPCRSystem F` vanishes exactly on the Boolean
solutions of `F`. -/
theorem PC.eval_toPCRSystem_eq_zero_iff [Fintype V] (F : List (MvPolynomial V R)) (x : V → Bool) :
    (∀ p ∈ PC.toPCRSystem F, eval (Literal.toPolyAssignment R x) p = 0) ↔ IsBoolSolution F x := by
  have hpos : (Literal.toPolyAssignment R x) ∘ (fun v => (v, true)) = bitPoint x := by
    funext v
    cases h : x v <;> simp [bitPoint, h]
  simp only [PC.mem_toPCRSystem, IsBoolSolution, or_imp, forall_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, eval_rename, hpos, and_iff_left_iff_imp]
  exact fun _ _ hp => PCR.eval_eq_zero_of_mem_axioms x hp

private theorem aeval_truthPoly_rename_pos (p : MvPolynomial V R) :
    aeval (Literal.truthPoly R) (MvPolynomial.rename (fun v => (v, true)) p) = p := by
  rw [aeval_rename]
  simpa [Function.comp_def, Literal.truthPoly] using aeval_X_left_apply p

/-- Shared `PCR → PC` projection helper mapping a base polynomial list `G` along
`aeval (Literal.truthPoly R)` into `F`, discharging `PCR.axioms V R` via `boolAxioms V R`. -/
private theorem of_pcr_list_projection [Fintype V]
    {G : List (MvPolynomial (Literal V) R)} {F : List (MvPolynomial V R)} {d : ℕ}
    (hmap : ∀ g ∈ G, aeval (Literal.truthPoly R) g ∈ F)
    (h : PC.RefutableInDegree (G ++ PCR.axioms V R) d) :
    PC.RefutableInDegree (F ++ boolAxioms V R) d := by
  refine h.of_aeval_truthPoly (fun g hg hgd => ?_) (fun _ hGne hE => ?_)
  · have hdeg : (aeval (Literal.truthPoly R) g).totalDegree ≤ d := by
      total_degree [Literal.totalDegree_truthPoly_le]
    rcases List.mem_append.1 hg with hg | hg
    · exact PC.mem_derivable.1 (PC.mem_derivable_of_mem (List.mem_append_left _ (hmap g hg)) hdeg)
    · rcases List.mem_append.1 hg with hg | hg
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hg
        exact Or.inl (by simp [PCR.complementAxiom, Literal.truthPoly])
      · obtain ⟨⟨v, b⟩, rfl⟩ := mem_boolAxioms.1 hg
        have hb : aeval (R := R) (Literal.truthPoly R) (boolAxiom (v, b)) = boolAxiom v := by
          cases b
          · simp [boolAxiom, Literal.truthPoly]
            ring
          · simp [boolAxiom, Literal.truthPoly]
        exact PC.mem_derivable.1
          (PC.mem_derivable_of_mem (List.mem_append_right _ (hb ▸ boolAxiom_mem_boolAxioms v)) hdeg)
  · rcases List.append_eq_nil_iff.1 hE with ⟨hF0, hB0⟩
    have hG0 : G = [] := List.eq_nil_iff_forall_not_mem.2 fun g hg => by
      simpa [hF0] using hmap g hg
    have hVe : IsEmpty V := by
      refine ⟨fun v => ?_⟩
      have hm := boolAxiom_mem_boolAxioms (R := R) v
      rw [hB0] at hm
      simp at hm
    have hP0 : G ++ PCR.axioms V R = [] := by
      simp only [hG0, List.nil_append, PCR.axioms, boolAxioms, List.append_eq_nil_iff,
        List.map_eq_nil_iff, Finset.toList_eq_nil, Finset.univ_eq_empty_iff]
      exact ⟨hVe, isEmpty_prod.2 (Or.inl hVe)⟩
    exact hGne hP0

/-- **Exact degree equivalence between `PC.toPCRSystem F` and `F ++ boolAxioms V R`** over
every commutative ring `R`. -/
theorem PC.refutableInDegree_toPCRSystem_iff [Fintype V]
    {F : List (MvPolynomial V R)} {d : ℕ} :
    PC.RefutableInDegree (PC.toPCRSystem F) d ↔
      PC.RefutableInDegree (F ++ boolAxioms V R) d := by
  constructor
  · exact of_pcr_list_projection fun _ hg =>
      let ⟨f, hf, heq⟩ := List.mem_map.1 hg
      heq ▸ (by rwa [aeval_truthPoly_rename_pos])
  · rintro ⟨ls, hls, h1, hd⟩
    let emb : V → Literal V := fun v => (v, true)
    have hren : aeval (R := R) (fun v => X (emb v)) = MvPolynomial.rename emb :=
      (MvPolynomial.rename_eq_aeval emb).symm
    have hsub : (F ++ boolAxioms V R).map (aeval (fun v => X (emb v))) ⊆ PC.toPCRSystem F := by
      intro q hq
      obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
      rcases List.mem_append.1 hf with hf | hf
      · exact PC.mem_toPCRSystem.2 (.inl ⟨f, hf, by rw [hren]⟩)
      · obtain ⟨v, rfl⟩ := mem_boolAxioms.1 hf
        have hbool : MvPolynomial.rename emb (boolAxiom v : MvPolynomial V R) =
            boolAxiom (emb v) := by
          simp [boolAxiom]
        exact PC.mem_toPCRSystem.2 (.inr (by rw [hren, hbool]; exact PCR.boolAxiom_mem_axioms _))
    refine ⟨ls.map (aeval fun v => X (emb v)),
      (hls.map_aeval fun v => .inl ⟨emb v, rfl⟩).mono hsub,
      by simpa using List.mem_map_of_mem (f := aeval fun v => X (emb v)) h1, ?_⟩
    rw [PC.degree_le_iff]
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
    rw [hren]
    exact (totalDegree_rename_le emb p).trans (PC.degree_le_iff.1 hd p hp)

/-! ### Arbitrary-CNF `PCR → PC` projection onto deduplicated clause polynomials -/

private theorem aeval_truthPoly_toPCRPoly_of_nodup [DecidableEq V] {c : Clause V} (hnd : c.Nodup) :
    aeval (Literal.truthPoly R) (c.toPCRPoly R) = c.toBoolPoly R := by
  induction c with
  | nil => simp
  | cons l c ih =>
    rw [List.nodup_cons] at hnd
    rw [Clause.toPCRPoly_cons_of_not_mem hnd.1, map_mul, aeval_X, Literal.truthPoly_negate,
      Clause.toBoolPoly_cons, ih hnd.2]

/-- Substituting `Literal.truthPoly R` into the squarefree `PCR` polynomial of any clause `c`
yields the original-variable Boolean polynomial of `c.dedup`. -/
theorem Clause.aeval_truthPoly_toPCRPoly [DecidableEq V] (c : Clause V) :
    aeval (Literal.truthPoly R) (c.toPCRPoly R) = Clause.toBoolPoly R c.dedup := by
  have hcongr : c.toPCRPoly R = Clause.toPCRPoly c.dedup R :=
    Clause.toPCRPoly_congr (c := c) (d := c.dedup) (by ext l; simp)
  rw [hcongr]
  exact aeval_truthPoly_toPCRPoly_of_nodup (List.nodup_dedup c)

/-- **Width-free, degree-preserving `PCR → PC` projection for arbitrary CNFs:** over any
`[CommRing R]` and with no `Nodup` or clause-length assumption, every `PCR` refutation of
`φ.toPCRPolys R` of degree at most `d` projects to a single-variable `PC` refutation of
`CNF.toBoolPolys R (φ.map List.dedup) ++ boolAxioms V R` of degree at most `d`. -/
theorem PC.RefutableInDegree.of_pcr_dedup [DecidableEq V] [Fintype V] {φ : CNF V} {d : ℕ}
    (h : PC.RefutableInDegree (φ.toPCRPolys R) d) :
    PC.RefutableInDegree (CNF.toBoolPolys R (φ.map List.dedup) ++ boolAxioms V R) d :=
  of_pcr_list_projection
    (fun _ hg => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
      rw [Clause.aeval_truthPoly_toPCRPoly]
      exact List.mem_map.2 ⟨c.dedup, List.mem_map.2 ⟨c, hc, rfl⟩, rfl⟩) h

end TwinProjection

end Cslib.Logic.PL
