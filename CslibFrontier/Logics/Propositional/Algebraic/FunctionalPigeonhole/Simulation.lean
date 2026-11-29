/-
Copyright (c) 2026 Vincent Palma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.PCR
public import CslibFrontier.Logics.Propositional.Pigeonhole.Variants

import CslibFrontier.Logics.Propositional.Algebraic.CNF.ExactOne
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.Axioms
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.UsedAxioms
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Composition
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Resolution

/-!
# Simulating the two functional pigeonhole presentations in PCR

Standard FPHP encodes each pigeon by the product of its negative literal coordinates.
Algebraic FPHP uses one minus the sum of its positive coordinates. On the common twin
variables, functionality and complementarity derive either row equation from the other.
The column collisions and the remaining PCR axioms carry over directly.

Both transformations replay every source line above derivations of the missing inputs.
For source size `S` and degree `D`, the resulting refutation has size at most `S + 6 * S ^ 3`
in either direction, uniformly in the grid dimensions and over every nontrivial commutative
ring. Its degree is at most `D` from standard FPHP to algebraic FPHP and at most `max D n`
in the opposite direction, where `n` is the number of holes. Size counts supported monomials
on every line, with repetitions across lines. The two bounds hold for the same refutation.

Both systems keep their literal twins throughout this comparison. With no holes their row
polynomials both equal `1`. Whenever there are more pigeons than holes, the two minimum
refutation sizes exist and each is bounded by the same cubic in the other.

## Main results

* `PC.IsProof.exists_algFPHPWithTwins_refutation` translates a standard FPHP refutation
  to the linear-row presentation.
* `PC.IsProof.exists_functionalPigeonhole_pcr_refutation` translates a linear-row refutation
  to standard FPHP.
* `PC.functionalPigeonhole_minSize_bounds` compares the attained minimum sizes.
-/

public section

namespace Cslib.Logic.PL.PC

open Algebraic MvPolynomial

variable {m n : ℕ} {R : Type*} [CommRing R]

private theorem rowProduct_degree [Nontrivial R] (i : Fin m) :
    (∏ j : Fin n, X ((i, j), false) : MvPolynomial (Literal (Fin m × Fin n)) R).totalDegree =
      n := by
  classical
  erw [← monomial_sum_one, totalDegree_monomial _ one_ne_zero]
  change (∑ j : Fin n, Finsupp.single ((i, j), false) 1).degree = n
  simp

private theorem rowCost_le {s : ℕ} (hn : 0 < n) (hs : 2 * n + 1 ≤ s) :
    10 * (n + 1) ^ 2 ≤ 6 * s ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine le_trans ?_ (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hs 2))
  nlinarith only [Nat.zero_le k, Nat.zero_le (k * k)]

private theorem replay_rows {V : Type*} {F G ls : List (MvPolynomial V R)} {d : ℕ}
    (h : IsProof F ls) (h1 : 1 ∈ ls) (hs : 2 * n + 1 ≤ size ls)
    (hinput : ∀ p ∈ F, p ∈ ls → p ∈ G ∨ (0 < n ∧ p ≠ 0 ∧
      ∃ qs, IsProof G qs ∧ p ∈ qs ∧ size qs ≤ 10 * (n + 1) ^ 2 ∧ degree qs ≤ d)) :
    ∃ q, IsProof G q ∧ 1 ∈ q ∧ size q ≤ size ls + 6 * size ls ^ 3 ∧
      degree q ≤ max (degree ls) d := by
  obtain ⟨qs, hq, hsq, hdq⟩ := h.exists_simulation (G := G) (b := 6 * size ls ^ 2) (d := d)
    fun p hf hm hmiss => by
      obtain ⟨hn, hne, qs, hqs, hp, hsize, hdeg⟩ := (hinput p hf hm).resolve_left hmiss
      have hw := Finset.one_le_card.mpr (support_nonempty.mpr hne)
      exact ⟨qs, hqs, hp, (hsize.trans (rowCost_le hn hs)).trans
        (Nat.le_mul_of_pos_right _ hw), hdeg⟩
  refine ⟨ls ++ qs, hq, List.mem_append_left _ h1, ?_, ?_⟩
  · simpa only [size_append, pow_succ (size ls) 2, Nat.mul_assoc] using
      Nat.add_le_add_left hsq (size ls)
  · rw [degree_append]
    exact max_le_max_left _ hdq

variable [Nontrivial R] {p : List (MvPolynomial (Literal (Fin m × Fin n)) R)}

/-- A standard FPHP refutation of size `S` and degree `D` gives a refutation of algebraic
FPHP on the same twin variables of size at most `S + 6 * S ^ 3` and degree at most `D`. -/
theorem IsProof.exists_algFPHPWithTwins_refutation
    (hp : IsProof ((CNF.functionalPigeonhole m n).toPCRPolys R) p) (h1 : 1 ∈ p) :
    ∃ q, IsProof (algFPHPWithTwins m n R) q ∧ 1 ∈ q ∧
      size q ≤ size p + 6 * size p ^ 3 ∧ degree q ≤ degree p := by
  suffices ∃ q, IsProof (algFPHPWithTwins m n R) q ∧ 1 ∈ q ∧
      size q ≤ size p + 6 * size p ^ 3 ∧ degree q ≤ max (degree p) (degree p) by
    simpa using this
  apply replay_rows hp h1 (two_mul_add_one_le_size_of_isProof_functionalPigeonhole hp h1)
  intro f hf hm
  rcases mem_functionalPigeonhole_toPCRPolys_iff.1 hf with ⟨i, rfl⟩ | h
  · by_cases hn : n = 0
    · subst n
      exact .inl (mem_algFPHPWithTwins_iff.2 (.inl ⟨i, by simp⟩))
    have hnz : (∏ j : Fin n, X ((i, j), false) : MvPolynomial _ R) ≠ 0 := by
      intro hz
      have he := congrArg (eval fun _ => (1 : R)) hz
      simp at he
    refine .inr ⟨Nat.pos_of_ne_zero hn, hnz, ?_⟩
    obtain ⟨qs, hqs, hmem, hsize, hdeg⟩ := PCR.exists_isProof_prod_neg_of_one_sub_sum_pos
      (F := algFPHPWithTwins m n R) Finset.univ (fun j : Fin n => (i, j))
      (fun j _ => mem_algFPHPWithTwins_iff.2 (.inr (.complement (i, j))))
      (fun j _ k _ hjk => mem_algFPHPWithTwins_iff.2 (.inr (.rowCollision i hjk)))
      (mem_algFPHPWithTwins_iff.2 (.inl ⟨i, rfl⟩))
    have hrow := degree_le_iff.1 (le_refl (degree p)) _ hm
    rw [rowProduct_degree] at hrow
    exact ⟨qs, hqs, hmem, by simpa using hsize, (by simpa using hdeg : degree qs ≤ n).trans hrow⟩
  · exact .inl (mem_algFPHPWithTwins_iff.2 (.inr h))

/-- An algebraic FPHP refutation on twin variables of size `S` and degree `D` gives a standard
FPHP refutation of size at most `S + 6 * S ^ 3` and degree at most `max D n`.
The degree `n` accounts for the product in a standard pigeon axiom. -/
theorem IsProof.exists_functionalPigeonhole_pcr_refutation
    (hp : IsProof (algFPHPWithTwins m n R) p) (h1 : 1 ∈ p) :
    ∃ q, IsProof ((CNF.functionalPigeonhole m n).toPCRPolys R) q ∧ 1 ∈ q ∧
      size q ≤ size p + 6 * size p ^ 3 ∧ degree q ≤ max (degree p) n := by
  apply replay_rows hp h1 (two_mul_add_one_le_size_of_isProof_algFPHPWithTwins hp h1)
  intro f hf _
  rcases mem_algFPHPWithTwins_iff.1 hf with ⟨i, rfl⟩ | h
  · by_cases hn : n = 0
    · subst n
      exact .inl (mem_functionalPigeonhole_toPCRPolys_iff.2 (.inl ⟨i, by simp⟩))
    have hnz : sumEqOnePoly (R := R) Finset.univ (fun j : Fin n => ((i, j), true)) ≠ 0 := by
      intro hz
      have he := congrArg (eval fun _ => (0 : R)) hz
      rw [eval_sumEqOnePoly] at he
      simp at he
    refine .inr ⟨Nat.pos_of_ne_zero hn, hnz, ?_⟩
    simpa using PCR.exists_isProof_one_sub_sum_pos_of_prod_neg
      (F := (CNF.functionalPigeonhole m n).toPCRPolys R) Finset.univ (fun j : Fin n => (i, j))
      (fun j _ => mem_functionalPigeonhole_toPCRPolys_iff.2 (.inr (.complement (i, j))))
      (fun j _ k _ hjk => mem_functionalPigeonhole_toPCRPolys_iff.2 (.inr (.rowCollision i hjk)))
      (mem_functionalPigeonhole_toPCRPolys_iff.2 (.inl ⟨i, rfl⟩))
  · exact .inl (mem_functionalPigeonhole_toPCRPolys_iff.2 (.inr h))

/-- For more pigeons than holes, both presentations attain a minimum PCR refutation size.
If the respective minima are `s` and `t`, then `s ≤ t + 6 * t ^ 3` and `t ≤ s + 6 * s ^ 3`. -/
theorem functionalPigeonhole_minSize_bounds (R : Type*) [CommRing R] [Nontrivial R]
    (hmn : n < m) :
    ∃ s t : ℕ, IsLeast {s | RefutableInSize ((CNF.functionalPigeonhole m n).toPCRPolys R) s} s ∧
      IsLeast {t | RefutableInSize (algFPHPWithTwins m n R) t} t ∧
      s ≤ t + 6 * t ^ 3 ∧ t ≤ s + 6 * s ^ 3 := by
  let φ := CNF.functionalPigeonhole m n
  have hunsat : ¬ φ.Satisfiable := fun ⟨x, hx⟩ => CNF.not_satisfiable_pigeonhole hmn
    ⟨x, ((CNF.eval_functionalPigeonhole_eq_true_iff x).1 hx).1⟩
  obtain ⟨k, hk⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.2 hunsat
  have hstd := isLeast_csInf (s := {s | RefutableInSize (φ.toPCRPolys R) s})
    ⟨_, hk.pcr_refutableInSize (R := R)⟩
  obtain ⟨p, hp, h1, hsize⟩ := hstd.1
  obtain ⟨q, hq, hq1, hs, _⟩ := hp.exists_algFPHPWithTwins_refutation h1
  have halg := isLeast_csInf (s := {t | RefutableInSize (algFPHPWithTwins m n R) t})
    ⟨size q, q, hq, hq1, le_rfl⟩
  obtain ⟨a, ha, ha1, hsize'⟩ := halg.1
  obtain ⟨b, hb, hb1, ht, _⟩ := ha.exists_functionalPigeonhole_pcr_refutation ha1
  have mono : Monotone (fun s : ℕ => s + 6 * s ^ 3) :=
    fun _ _ h => Nat.add_le_add h (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left h 3))
  have hsb := hstd.2 (show RefutableInSize (φ.toPCRPolys R) (size b) from ⟨b, hb, hb1, le_rfl⟩)
  have htq := halg.2
    (show RefutableInSize (algFPHPWithTwins m n R) (size q) from ⟨q, hq, hq1, le_rfl⟩)
  exact ⟨_, _, hstd, halg, hsb.trans (ht.trans (mono hsize')), htq.trans (hs.trans (mono hsize))⟩

end Cslib.Logic.PL.PC
