/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Basic
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The `SA ≤ Psatz` degree simulation bridge

Every degree-`d` static Sherali–Adams refutation of `(I, E)` translates without degree loss into a
degree-`d` Positivstellensatz refutation (`SOS.Psatz.RefutableInDegree.of_sheraliAdams`) whenever
the box constraints `Xᵥ ≥ 0`, `1 - Xᵥ ≥ 0` belong to `I`, and dually every Positivstellensatz
pseudo-expectation restricts to a Sherali–Adams pseudo-expectation of the same degree
(`SOS.Psatz.PseudoExpectation.sheraliAdams`).

## Main results

* `Cslib.Logic.PL.SOS.Psatz.RefutableInDegree.of_sheraliAdams`,
  `Cslib.Logic.PL.SOS.Psatz.RefutableInDegree.of_sheraliAdams_cnf`: zero-loss `SA ≤ Psatz`
  refutation simulation.
* `Cslib.Logic.PL.SOS.Psatz.PseudoExpectation.sheraliAdams`: dual pseudo-expectation restriction.

## References

* [N. Fleming, P. K. Kothari, T. Pitassi, *Semialgebraic Proofs and Efficient Algorithm
  Design*][FlemingKothariPitassi2019]
* [D. Grigoriev, E. A. Hirsch, D. V. Pasechnik, *Complexity of semialgebraic proofs*]
  [GrigorievHirschPasechnik2002]
-/

public section

namespace Cslib.Logic.PL.SOS.Psatz

open MvPolynomial Finset SheraliAdams

section BridgeHelpers

variable {σ R : Type*} [CommRing R]

private theorem one_sub_X_injective [Nontrivial R] :
    Function.Injective (fun v => (1 - X v : MvPolynomial σ R)) := fun _ _ h =>
  MvPolynomial.X_injective (by linear_combination -h : (X _ : MvPolynomial σ R) = X _)

private theorem X_ne_one_sub_X [Nontrivial R] (u v : σ) :
    (X u : MvPolynomial σ R) ≠ 1 - X v := fun h => by
  simpa using congrArg constantCoeff h

private noncomputable def termToSummand [DecidableEq σ] [DecidableEq R]
    (t : SheraliAdams.Term σ R) : Summand σ R :=
  let S₀ : Finset (MvPolynomial σ R) :=
    t.pos.image (X (R := R)) ∪ t.neg.image (fun w => (1 - X w : MvPolynomial σ R))
  match t.factor with
  | none => ⟨S₀, t.weight, 1⟩
  | some f => if f ∈ S₀ then ⟨S₀.erase f, t.weight, f⟩ else ⟨insert f S₀, t.weight, 1⟩

private theorem juntaImage_spec [DecidableEq σ] [DecidableEq R] [Nontrivial R]
    {I : Set (MvPolynomial σ R)} (hX : ∀ v, (X v : MvPolynomial σ R) ∈ I)
    (h1X : ∀ v, (1 - X v : MvPolynomial σ R) ∈ I) (pos neg : Finset σ) :
    let S₀ : Finset (MvPolynomial σ R) :=
      pos.image (X (R := R)) ∪ neg.image (fun w => (1 - X w : MvPolynomial σ R))
    (∏ g ∈ S₀, g = juntaPoly pos neg) ∧
      (S₀ : Set (MvPolynomial σ R)) ⊆ I ∧
      ∑ g ∈ S₀, g.totalDegree ≤ #pos + #neg := by
  intro S₀
  have hdisj : Disjoint (pos.image (X (R := R)))
      (neg.image fun w => (1 - X w : MvPolynomial σ R)) :=
    disjoint_left.2 fun _ hg1 hg2 => by
      obtain ⟨u, _, rfl⟩ := mem_image.1 hg1
      obtain ⟨v, _, hEq⟩ := mem_image.1 hg2
      exact X_ne_one_sub_X u v hEq.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [juntaPoly_def, prod_union hdisj,
      prod_image (fun _ _ _ _ h => X_injective h),
      prod_image (fun _ _ _ _ h => one_sub_X_injective h)]
  · intro g hg
    rcases mem_union.1 (mem_coe.1 hg) with hg1 | hg2
    · obtain ⟨u, _, rfl⟩ := mem_image.1 hg1
      exact hX u
    · obtain ⟨w, _, rfl⟩ := mem_image.1 hg2
      exact h1X w
  · rw [sum_union hdisj,
      sum_image (fun _ _ _ _ h => X_injective h),
      sum_image (fun _ _ _ _ h => one_sub_X_injective h)]
    exact add_le_add
      ((sum_le_sum fun v _ => MvPolynomial.totalDegree_X_le v).trans_eq (by simp))
      ((sum_le_sum fun w _ => totalDegree_one_sub_X_le w).trans_eq (by simp))

private theorem termToSummand_spec [DecidableEq σ] [DecidableEq R] [Nontrivial R]
    {I : Set (MvPolynomial σ R)} (hX : ∀ v, (X v : MvPolynomial σ R) ∈ I)
    (h1X : ∀ v, (1 - X v : MvPolynomial σ R) ∈ I) (t : SheraliAdams.Term σ R)
    (hf : ∀ f ∈ t.factor, f ∈ I) :
    (termToSummand t).toPoly = t.toPoly ∧
      ↑(termToSummand t).factors ⊆ I ∧
      (termToSummand t).weight = t.weight ∧
      (termToSummand t).degree ≤ t.degree := by
  classical
  set S₀ : Finset (MvPolynomial σ R) :=
    t.pos.image (X (R := R)) ∪ t.neg.image (fun w => (1 - X w : MvPolynomial σ R))
  obtain ⟨hprod, hS₀_sub, hS₀_deg⟩ := juntaImage_spec hX h1X t.pos t.neg
  cases hfac : t.factor with
  | none =>
    simp only [termToSummand, hfac]
    refine ⟨?_, hS₀_sub, trivial, ?_⟩
    · simp only [Summand.toPoly_def, Term.toPoly_def, hfac, Option.elim_none, one_pow, mul_one]
      rw [hprod]
    · simp only [Summand.degree_def, Term.degree_def, hfac, Option.elim_none, totalDegree_one,
        mul_zero, zero_add, add_zero]
      exact hS₀_deg
  | some f =>
    simp only [termToSummand, hfac]
    split_ifs with hfS₀
    · refine ⟨?_, ?_, rfl, ?_⟩
      · simp only [Summand.toPoly_def, Term.toPoly_def, hfac, Option.elim_some, id_eq]
        rw [← hprod, ← prod_erase_mul S₀ (fun x : MvPolynomial σ R => x) hfS₀]
        ring
      · rw [coe_erase]
        exact Set.sdiff_subset.trans hS₀_sub
      · simp only [Summand.degree_def, Term.degree_def, hfac, Option.elim_some]
        have hsum_er := add_sum_erase S₀ (fun g : MvPolynomial σ R => g.totalDegree) hfS₀
        dsimp only [S₀] at hsum_er
        omega
    · refine ⟨?_, ?_, rfl, ?_⟩
      · simp only [Summand.toPoly_def, Term.toPoly_def, hfac, Option.elim_some, id_eq, one_pow,
          mul_one, prod_insert hfS₀, hprod]
        ring
      · rw [coe_insert, Set.insert_subset_iff]
        exact ⟨hf f (Option.mem_def.2 hfac), hS₀_sub⟩
      · simp only [Summand.degree_def, Term.degree_def, hfac, Option.elim_some, totalDegree_one,
          mul_zero, zero_add, sum_insert hfS₀]
        omega

end BridgeHelpers

variable {σ R : Type*} [CommRing R] [LinearOrder R]

/-- **`SA ≤ Psatz` degree simulation**: whenever the box constraints `Xᵥ` and `1 - Xᵥ` belong to
`I`, every degree-`d` static Sherali–Adams refutation of `(I, E)` gives a degree-`d`
Positivstellensatz refutation of `(I, E)` with zero degree loss. -/
theorem RefutableInDegree.of_sheraliAdams {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (hX : ∀ v, (X v : MvPolynomial σ R) ∈ I) (h1X : ∀ v, (1 - X v : MvPolynomial σ R) ∈ I)
    (h : SheraliAdams.RefutableInDegree I E d) :
    RefutableInDegree I E d := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | hnontriv
  · exact Refutation.refutableInDegree ⟨[], [],
      by simp [Subsingleton.elim (-1 : MvPolynomial σ R) 0],
      by simp, by simp, by simp, by simp, by simp⟩
  · obtain ⟨r⟩ := SheraliAdams.refutableInDegree_iff.1 h
    have hs (t : SheraliAdams.Term σ R) (ht : t ∈ r.terms) :=
      termToSummand_spec hX h1X t (r.factor_mem t ht)
    refine Refutation.refutableInDegree ⟨r.eqTerms, r.terms.map termToSummand, ?_, r.eqTerm_mem,
      r.totalDegree_eqTerm_le, ?_, ?_, ?_⟩
    · rw [List.map_map,
        List.map_congr_left (f := Summand.toPoly ∘ termToSummand) (g := Term.toPoly)
          fun t ht => (hs t ht).1, r.eq]
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun t ht => (hs t ht).2.1
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun t ht => (hs t ht).2.2.1.symm ▸ r.weight_nonneg t ht
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun t ht => (hs t ht).2.2.2.trans (r.degree_le t ht)

/-- **`SA ≤ Psatz` for CNF formulas**: every degree-`d` static Sherali–Adams refutation of
`(cnfIneqs φ, booleanAxioms σ R)` is a degree-`d` Positivstellensatz refutation of the same
system. -/
theorem RefutableInDegree.of_sheraliAdams_cnf [DecidableEq σ] {φ : CNF σ} {d : ℕ}
    (h : SheraliAdams.RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) d) :
    RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) d :=
  RefutableInDegree.of_sheraliAdams (X_mem_cnfIneqs φ) (one_sub_X_mem_cnfIneqs φ) h

/-- Dual `SA ≤ Psatz`: every Positivstellensatz pseudo-expectation induces a Sherali–Adams
pseudo-expectation of the same degree whenever the box constraints belong to `I`. -/
def PseudoExpectation.sheraliAdams {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (P : PseudoExpectation I E d) (hX : ∀ v, (X v : MvPolynomial σ R) ∈ I)
    (h1X : ∀ v, (1 - X v : MvPolynomial σ R) ∈ I) :
    SheraliAdams.PseudoExpectation I E d where
  toLinearMap := P.toLinearMap
  map_one := P.map_one
  map_term_nonneg pos neg hdisj factor hf hdeg := by
    classical
    rcases subsingleton_or_nontrivial R with hsub | hnontriv
    · simp [Subsingleton.elim (juntaPoly pos neg * factor.elim 1 id : MvPolynomial σ R) 0]
    · let t : SheraliAdams.Term σ R := ⟨pos, neg, hdisj, factor, 1⟩
      have hs := termToSummand_spec hX h1X t hf
      have hpoly : (termToSummand t).toPoly = juntaPoly pos neg * factor.elim 1 id := by
        simpa [t, SheraliAdams.Term.toPoly_def] using hs.1
      rw [← hpoly, Summand.toPoly_def, hs.2.2.1]
      simp only [t]
      simpa using P.map_sq_mul_prod_nonneg (termToSummand t).factors (termToSummand t).base
        hs.2.1 (Summand.degree_def (termToSummand t) ▸ hs.2.2.2.trans (Term.degree_def t ▸ hdeg))
  map_mul_eq_zero := P.map_mul_eq_zero

/-- `SOS.Psatz.PseudoExpectation.sheraliAdams` preserves the underlying linear functional. -/
@[simp] theorem PseudoExpectation.sheraliAdams_toLinearMap {I E : Set (MvPolynomial σ R)} {d : ℕ}
    (P : PseudoExpectation I E d) (hX : ∀ v, (X v : MvPolynomial σ R) ∈ I)
    (h1X : ∀ v, (1 - X v : MvPolynomial σ R) ∈ I) :
    (P.sheraliAdams hX h1X).toLinearMap = P.toLinearMap := by
  rfl

end Cslib.Logic.PL.SOS.Psatz
