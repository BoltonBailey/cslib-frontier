/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.DualBoolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Restriction

/-!
# Refutations of a CNF formula with `1` read as true and with `1` read as false

A CNF formula has two polynomial encodings: with `1` read as true
(`Cslib.Logic.PL.CNF.toBoolPolys`) and with `1` read as false, as in equation `(2.2)` of
[Mikša and Nordström][MiksaNordstrom2024] (`Cslib.Logic.PL.CNF.toDualBoolPolys`). The substitution
`X v ↦ 1 - X v` exchanges them and the Boolean axioms (`aeval_one_sub_X_boolAxiom`), and it
preserves the total degree. So a polynomial calculus refutation of one encoding gives a refutation
of the other of the same degree. The number of monomials of the lines is not preserved, which is why
the size bounds of `FunctionalPigeonholeSize.lean` and `GraphFunctionalPigeonhole.lean` are proved
for each encoding from its own inputs.

## Main results

* `Cslib.Logic.PL.PC.refutableInDegree_toDualBoolPolys_iff`: a CNF formula over a finite type has a
  polynomial calculus refutation of degree `e` in one encoding exactly when it has one in the
  other.

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 2.1, equation (2.2)
-/

public section

namespace Cslib.Logic.PL.PC

open MvPolynomial Cslib.Logic.PL.Algebraic

variable {𝕜 : Type*} [CommRing 𝕜]

/-- The substitution `X v ↦ 1 - X v` fixes the Boolean axiom of a variable. -/
theorem aeval_one_sub_X_boolAxiom {V : Type*} (y : V) :
    aeval (fun v => (1 : MvPolynomial V 𝕜) - X v) (boolAxiom y : MvPolynomial V 𝕜) =
      boolAxiom y := by
  simp only [boolAxiom, map_sub, map_pow, aeval_X]
  ring

/-- The substitution `X v ↦ 1 - X v` preserves refutability in degree `e` between two systems if it
sends every input of the first to an input of the second. Over the zero ring, a refutation exists
exactly when there is an input. -/
private theorem refutableInDegree_of_aeval_one_sub_X {V : Type*}
    {F F' : List (MvPolynomial V 𝕜)} {e : ℕ}
    (hF : ∀ f ∈ F, aeval (fun v => (1 : MvPolynomial V 𝕜) - X v) f ∈ F')
    (h : RefutableInDegree F e) : RefutableInDegree F' e := by
  rcases subsingleton_or_nontrivial 𝕜 with _ | _
  · obtain ⟨ls, hls, h1, -⟩ := h
    have hFne : F ≠ [] := fun hemp => by simp [(hemp ▸ hls).eq_nil_of_nil] at h1
    obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil F hFne
    set g := aeval (fun v => (1 : MvPolynomial V 𝕜) - X v) f
    exact ⟨[g], IsProof.nil.mem (hF f hf), by simp [Subsingleton.elim (1 : MvPolynomial V 𝕜) g],
      by simp [Subsingleton.elim g 0]⟩
  have hg : ∀ v : V, ((1 : MvPolynomial V 𝕜) - X v).totalDegree ≤ 1 := fun v => by
    simpa [Literal.truthPoly] using Literal.totalDegree_truthPoly_le (R := 𝕜) (v, false)
  exact h.aeval_of_totalDegree_le_one hg fun f hf hfd => mem_derivable_of_mem (hF f hf)
    ((Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le hg f).trans hfd)

/-- A CNF formula over a finite type has a polynomial calculus refutation of degree `e` with `1`
read as false (`toDualBoolPolys`, the encoding of the source) exactly when it has one with `1` read
as true (`toBoolPolys`): the encodings are exchanged by `X v ↦ 1 - X v`, which preserves degree. -/
theorem refutableInDegree_toDualBoolPolys_iff {V : Type*} [Fintype V]
    {φ : CNF V} {e : ℕ} :
    RefutableInDegree (φ.toDualBoolPolys 𝕜 ++ boolAxioms V 𝕜) e ↔
      RefutableInDegree (φ.toBoolPolys 𝕜 ++ boolAxioms V 𝕜) e := by
  refine ⟨refutableInDegree_of_aeval_one_sub_X fun f hf => ?_,
    refutableInDegree_of_aeval_one_sub_X fun f hf => ?_⟩
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
      exact List.mem_append_left _
        (List.mem_map.2 ⟨c, hc, (Clause.aeval_one_sub_X_toDualBoolPoly c).symm⟩)
    · obtain ⟨y, rfl⟩ := mem_boolAxioms.1 hf
      rw [aeval_one_sub_X_boolAxiom]
      exact List.mem_append_right _ (boolAxiom_mem_boolAxioms y)
  · rcases List.mem_append.1 hf with hf | hf
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
      exact List.mem_append_left _
        (List.mem_map.2 ⟨c, hc, (Clause.aeval_one_sub_X_toBoolPoly c).symm⟩)
    · obtain ⟨y, rfl⟩ := mem_boolAxioms.1 hf
      rw [aeval_one_sub_X_boolAxiom]
      exact List.mem_append_right _ (boolAxiom_mem_boolAxioms y)

end Cslib.Logic.PL.PC
