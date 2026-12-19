/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Basic
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Decomp
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Psatz
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Ring

/-!
# Soundness and completeness of static Sherali–Adams for CNF formulas

Establishes CNF soundness via `SA ≤ Psatz` (`SheraliAdams.not_satisfiable_of_refutableInDegree`)
and degree-`(n + 1)` completeness for unsatisfiable CNFs over `n` variables
(`SheraliAdams.refutableInDegree_of_not_satisfiable`,
`SheraliAdams.exists_refutableInDegree_iff_not_satisfiable`).

## Main results

* `Cslib.Logic.PL.SheraliAdams.not_satisfiable_of_refutableInDegree`: soundness for CNFs.
* `Cslib.Logic.PL.SheraliAdams.refutableInDegree_of_not_satisfiable`,
  `Cslib.Logic.PL.SheraliAdams.exists_refutableInDegree_iff_not_satisfiable`: completeness of
  static Sherali–Adams for unsatisfiable CNFs.

## References

* [H. D. Sherali, W. P. Adams, *A Hierarchy of Relaxations between the Continuous and Convex Hull
  Representations for Zero-One Programming Problems*][SheraliAdams1990]
* [N. Fleming, P. K. Kothari, T. Pitassi, *Semialgebraic Proofs and Efficient Algorithm
  Design*][FlemingKothariPitassi2019]
-/

public section

namespace Cslib.Logic.PL.SheraliAdams

open MvPolynomial Finset SOS.Psatz

variable {σ R : Type*} [CommRing R] [LinearOrder R] [DecidableEq σ]

/-- **Soundness of Sherali–Adams for CNFs**: a CNF with a Sherali–Adams refutation is
unsatisfiable. -/
theorem not_satisfiable_of_refutableInDegree [IsStrictOrderedRing R] {φ : CNF σ} {d : ℕ}
    (h : RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) d) : ¬ φ.Satisfiable :=
  SOS.Psatz.not_satisfiable_of_refutableInDegree (SOS.Psatz.RefutableInDegree.of_sheraliAdams_cnf h)

omit [LinearOrder R] in
private theorem partition_of_unity [Fintype σ] :
    (∑ x : σ → Bool,
      juntaPoly (R := R) (Finset.univ.filter fun v => x v = true)
        (Finset.univ.filter fun v => x v = false)) = 1 := by
  have h1 : (1 : MvPolynomial σ R) = ∏ v : σ, ∑ b : Bool, (if b then X v else 1 - X v) := by
    simp
  rw [h1, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [juntaPoly_def, ← prod_filter_mul_prod_filter_not univ (fun v => x v = true)]
  congr 1
  · exact prod_congr rfl fun v hv => by simp [(mem_filter.1 hv).2]
  · refine prod_congr ?_ fun v hv => by simp [(mem_filter.1 hv).2]
    ext v
    simp

private theorem decomp_neg_juntaPoly_mul_lit [Fintype σ] {φ : CNF σ} (x : σ → Bool)
    {pos neg : Finset σ} (hpos : pos = Finset.univ.filter fun v : σ => x v = true)
    (hneg : neg = Finset.univ.filter fun v : σ => x v = false)
    (hcard : #pos + #neg = Fintype.card σ) {l : Literal σ} (hlval : l.eval x = false) :
    Decomp (R := R) φ (Fintype.card σ + 1)
      (-(juntaPoly pos neg * (bif l.2 then X l.1 else 1 - X l.1))) := by
  rcases l with ⟨v, _ | _⟩
  · have hmem : v ∈ pos := by simpa [hpos, Literal.eval] using hlval
    have hid : -(juntaPoly (R := R) pos neg * (1 - X v)) =
        juntaPoly (pos.erase v) neg * (X v ^ 2 - X v) := by
      simp only [juntaPoly_def, ← prod_erase_mul _ _ hmem]
      ring
    rw [Bool.cond_false, hid]
    exact decomp_eqTerm _ v (by
      have := totalDegree_juntaPoly_le (R := R) (pos.erase v) neg
      have := card_erase_of_mem hmem
      have := card_pos.2 ⟨v, hmem⟩
      total_degree)
  · have hmem : v ∈ neg := by simpa [hneg, Literal.eval] using hlval
    have hid : -(juntaPoly (R := R) pos neg * X v) =
        juntaPoly pos (neg.erase v) * (X v ^ 2 - X v) := by
      simp only [juntaPoly_def, ← prod_erase_mul _ _ hmem]
      ring
    rw [Bool.cond_true, hid]
    exact decomp_eqTerm _ v (by
      have := totalDegree_juntaPoly_le (R := R) pos (neg.erase v)
      have := card_erase_of_mem hmem
      have := card_pos.2 ⟨v, hmem⟩
      total_degree)

/-- **Completeness of static Sherali–Adams for unsatisfiable CNFs**: every unsatisfiable CNF over
`n` variables admits a degree-`(n + 1)` Sherali–Adams refutation. -/
theorem refutableInDegree_of_not_satisfiable [IsStrictOrderedRing R] [Fintype σ] {φ : CNF σ}
    (hφ : ¬ φ.Satisfiable) :
    RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) (Fintype.card σ + 1) := by
  refine decomp_of_neg_one ?_
  rw [← partition_of_unity (R := R) (σ := σ), ← sum_neg_distrib]
  refine decomp_sum Finset.univ _ fun x _ => ?_
  have hfal : ∃ c ∈ φ, c.eval x = false := by
    by_contra h
    push Not at h
    exact hφ ⟨x, (CNF.eval_eq_true_iff x φ).2 fun c hc => Bool.eq_true_of_not_eq_false (h c hc)⟩
  obtain ⟨c, hc, hcx⟩ := hfal
  let pos := Finset.univ.filter fun v : σ => x v = true
  let neg := Finset.univ.filter fun v : σ => x v = false
  have hdisj : Disjoint pos neg := disjoint_filter.2 fun _ _ h1 h2 => by simp [h1] at h2
  have hcard : #pos + #neg = Fintype.card σ := by
    simpa [pos, neg] using card_filter_add_card_filter_not (s := (Finset.univ : Finset σ))
      (p := fun v => x v = true)
  have hl_kill : ∀ l ∈ c.toFinset,
      Decomp (R := R) φ (Fintype.card σ + 1)
        (-(juntaPoly pos neg * (bif l.2 then X l.1 else 1 - X l.1))) := fun l hl => by
    have hlval : l.eval x = false := by
      simp only [Clause.eval, List.any_eq_false] at hcx
      exact Bool.eq_false_iff.2 (hcx l (List.mem_toFinset.1 hl))
    exact decomp_neg_juntaPoly_mul_lit x rfl rfl hcard hlval
  have hid : -juntaPoly (R := R) pos neg =
      juntaPoly (R := R) pos neg * c.toIneq.toPoly +
        ∑ l ∈ c.toFinset, -(juntaPoly (R := R) pos neg * (bif l.2 then X l.1 else 1 - X l.1)) := by
    sum_ring [Clause.toPoly_toIneq, sum_neg_distrib]
  rw [hid]
  refine decomp_add ?_ (decomp_sum c.toFinset _ hl_kill)
  refine decomp_juntaPoly_factor hdisj (some c.toIneq.toPoly)
    (by simpa using toPoly_mem_cnfIneqs hc) ?_
  simp only [Option.elim_some, hcard]
  exact Nat.add_le_add_left (Ineq.totalDegree_toPoly_le _) _

/-- **Completeness equivalence for static Sherali–Adams**: a CNF formula is refutable in static
Sherali–Adams (at some degree) if and only if it is unsatisfiable. -/
theorem exists_refutableInDegree_iff_not_satisfiable [IsStrictOrderedRing R] [Finite σ]
    {φ : CNF σ} :
    (∃ d, RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) d) ↔ ¬ φ.Satisfiable :=
  ⟨fun ⟨_, h⟩ => not_satisfiable_of_refutableInDegree h, fun h => by
    let := Fintype.ofFinite σ
    exact ⟨Fintype.card σ + 1, refutableInDegree_of_not_satisfiable h⟩⟩

end Cslib.Logic.PL.SheraliAdams
