/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.DualBoolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Logics.Propositional.Pigeonhole.Variants
public import Mathlib.Analysis.Complex.Exponential
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.GraphFunctionalPigeonhole
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.Axioms
import CslibFrontier.Logics.Propositional.Algebraic.FunctionalPigeonhole.Simulation
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.SizeDegree
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.ThreeXORSeparation
import CslibFrontier.Logics.Propositional.Pigeonhole.Functional
import CslibFrontier.Tactic.LinarithCast

/-!
# Size lower bounds for the functional pigeonhole principle by restriction to a graph

[Mikša and Nordström, Theorem 5.9][MiksaNordstrom2024]: the functional pigeonhole principle
`FPHP^{n+1}_n` has `PC` and `PCR` refutations only of exponential size. The formula
`FPHP(G)` of a bipartite graph `G` is the restriction of `FPHP^m_n` that sets the variable of every
non-edge to `false`. A refutation of `FPHP^m_n` becomes one of `FPHP(G)` by this substitution, and
no line gets more monomials. The refutation of `FPHP(G)` has degree at least that of
`GraphFunctionalPigeonhole.lean` (Theorem 5.8), so the size–degree tradeoff
`Cslib.Logic.PL.PC.IsProof.exp_sq_div_le_size_of_restrict` bounds the number of monomials of the
original refutation. The variables of `FPHP(G)` are the edges of `G`, at most `d m` of them,
whereas `FPHP^m_n` has `m n`: the restriction is what makes the tradeoff give an exponential
bound.

**The encoding.** The size of a refutation depends on the polynomial encoding of the clauses. The
source encodes a clause with `1` read as false (`(2.2)`, `Cslib.Logic.PL.Clause.toDualBoolPoly`),
so the pigeon clause of a row is the monomial `∏ x`. The `PC` statements here use it. With `1` read
as true (`Cslib.Logic.PL.CNF.toBoolPolys`) the pigeon clause is `∏ (1 - x)` with `2 ^ n`
monomials over a field, and every refutation contains one, so a size bound of this form would hold
for a trivial reason. The degree bounds of `GraphFunctionalPigeonhole.lean` are for `toBoolPolys`;
they transfer to the other encoding along `X v ↦ 1 - X v`, which preserves degree. The `PCR`
encoding with twin variables is the same in both readings, up to exchanging each variable with its
twin.

## Main results

* `Cslib.Logic.PL.PC.exp_le_of_pc_refutableInSize_functionalPigeonhole`,
  `Cslib.Logic.PL.PC.exp_le_of_pcr_refutableInSize_functionalPigeonhole`: quantitative restriction
  lemmas, the size bound of `FPHP^m_n` for `PC` and `PCR` from a boundary expander `G` of bounded
  left degree, for arbitrary `m` and `n`. They use
  `Cslib.Logic.PL.PC.IsProof.exp_sq_div_le_size_of_restrict` of `SizeDegree.lean`, the size bound
  through a substitution of variables and constants.
* `Cslib.Logic.PL.PC.exp_le_of_pc_refutableInSize_functionalPigeonhole_succ`,
  `Cslib.Logic.PL.PC.exp_le_of_pcr_refutableInSize_functionalPigeonhole_succ`: Theorem 5.9,
  `FPHP^{n+1}_n` needs `exp (n / 2 ^ 106)` monomials in `PC` and `exp (n / 2 ^ 107)` in `PCR` for
  `n ≥ 2 ^ 53`, from the left-degree-3 boundary expanders of
  `exists_threeXOR_boundaryExpander`.

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 5, Theorems 5.8 and 5.9
-/

public section

namespace Cslib.Logic.PL.PC

open Finset MvPolynomial Cslib.Bipartite Cslib.Logic.PL.CNF Cslib.Logic.PL.Algebraic

section Shared

variable {m n : ℕ} {𝕜 : Type*} [CommRing 𝕜] {G : Fin m → Fin n → Bool}

/-- A clause of `FPHP^m_n` is a pigeon clause or a clause of two distinct negative literals, and
the restriction to two edges of `G` of the second kind is a clause of `FPHP(G)`: the pairs of
holes of a pigeon and the pairs of pigeons of a hole are the two cases. -/
private theorem pigeonClause_or_negPair {c : Clause (Fin m × Fin n)}
    (hc : c ∈ functionalPigeonhole m n) :
    (∃ i, c = pigeonClause n i) ∨ ∃ a b : Fin m × Fin n, a ≠ b ∧ c = [(a, false), (b, false)] ∧
      ∀ (ha : G a.1 a.2 = true) (hb : G b.1 b.2 = true),
        ([(⟨a, ha⟩, false), (⟨b, hb⟩, false)] : Clause {e : Fin m × Fin n // G e.1 e.2 = true}) ∈
          graphFunctionalPigeonhole G := by
  rcases mem_functionalPigeonhole.1 hc with h | ⟨i, j, k, hjk, rfl⟩ | ⟨i, k, j, hik, rfl⟩
  · exact .inl h
  · exact .inr ⟨(i, j), (i, k), by simpa using hjk.ne, rfl, fun hj hk =>
      mem_graphFunctionalPigeonhole.2 (.inr ⟨i, j, k, hj, hk, hjk, rfl⟩)⟩
  · exact .inr ⟨(i, j), (k, j), by simpa using hik.ne, by simp [holeClause], fun hi hk =>
      mem_graphFunctionalPigeonhole.2
        (.inl (mem_graphPigeonhole.2 (.inr ⟨i, k, j, hi, hk, hik, rfl⟩)))⟩

/-- Substituting for the two variables of a clause of two negative literals gives `0` when one of
them is not an edge, and otherwise the product of the two variables of the edges. -/
private theorem mul_eq_zero_or_mem {Y : Type*} {L : List (MvPolynomial Y 𝕜)}
    {g : Fin m × Fin n → MvPolynomial Y 𝕜}
    {t : {e : Fin m × Fin n // G e.1 e.2 = true} → MvPolynomial Y 𝕜}
    (hg1 : ∀ (a : Fin m × Fin n) (h : G a.1 a.2 = true), g a = t ⟨a, h⟩)
    (hg0 : ∀ a : Fin m × Fin n, ¬ G a.1 a.2 = true → g a = 0) {a b : Fin m × Fin n}
    (hL : ∀ (ha : G a.1 a.2 = true) (hb : G b.1 b.2 = true), t ⟨a, ha⟩ * t ⟨b, hb⟩ ∈ L) :
    g a * g b = 0 ∨ g a * g b ∈ L := by
  by_cases ha : G a.1 a.2 = true
  · by_cases hb : G b.1 b.2 = true
    · rw [hg1 a ha, hg1 b hb]
      exact .inr (hL ha hb)
    · rw [hg0 b hb, mul_zero]
      exact .inl rfl
  · rw [hg0 a ha, zero_mul]
    exact .inl rfl

end Shared

section Boolean

variable {m n : ℕ} {𝕜 : Type*} [CommRing 𝕜] {G : Fin m → Fin n → Bool}

/-- The substitution of `FPHP^m_n` into `FPHP(G)`: the variable of an edge stays, the variable of
a non-edge becomes `0`. -/
private noncomputable def edgeSubst (G : Fin m → Fin n → Bool) (𝕜 : Type*) [CommRing 𝕜]
    (e : Fin m × Fin n) : MvPolynomial {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜 :=
  if h : G e.1 e.2 = true then X ⟨e, h⟩ else 0

private theorem toBoolPoly_negPair {V : Type*} (a b : V) :
    Clause.toBoolPoly 𝕜 ([(a, false), (b, false)] : Clause V) = X a * X b := by
  simp [Clause.toBoolPoly_cons, Literal.truthPoly]

/-- The substitution turns the pigeon clause of `u` in `PHP^m_n` into that in `PHP(G)`. -/
private theorem aeval_edgeSubst_pigeonClause (u : Fin m) :
    aeval (edgeSubst G 𝕜) (Clause.toBoolPoly 𝕜 (pigeonClause n u)) =
      Clause.toBoolPoly 𝕜 (graphPigeonClause G u) := by
  have key : ∀ L : List (Fin n),
      aeval (edgeSubst G 𝕜) (Clause.toBoolPoly 𝕜
        (L.map fun j => ((u, j), true) : Clause (Fin m × Fin n))) =
      Clause.toBoolPoly 𝕜 (L.filterMap fun v =>
        if h : G u v = true then some (⟨(u, v), h⟩, true) else none :
          Clause {e : Fin m × Fin n // G e.1 e.2 = true}) := by
    intro L
    induction L with
    | nil => simp
    | cons j L ih =>
      by_cases h : G u j = true
      · simp [Clause.toBoolPoly_cons, ih, Literal.truthPoly, edgeSubst, h]
      · simp [Clause.toBoolPoly_cons, ih, Literal.truthPoly, edgeSubst, h]
  exact key (List.finRange n)

/-- Under the substitution, every input of `FPHP^m_n` is `0` or an input of `FPHP(G)`. -/
private theorem aeval_edgeSubst_mem {f : MvPolynomial (Fin m × Fin n) 𝕜}
    (hf : f ∈ (functionalPigeonhole m n).toBoolPolys 𝕜 ++ boolAxioms (Fin m × Fin n) 𝕜) :
    aeval (edgeSubst G 𝕜) f = 0 ∨ aeval (edgeSubst G 𝕜) f ∈
      (graphFunctionalPigeonhole G).toBoolPolys 𝕜 ++
        boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜 := by
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    rcases pigeonClause_or_negPair (G := G) hc with ⟨i, rfl⟩ | ⟨a, b, -, rfl, hmem⟩
    · exact .inr (List.mem_append_left _ (by
        rw [aeval_edgeSubst_pigeonClause]
        exact List.mem_map.2 ⟨_, mem_graphFunctionalPigeonhole.2
          (.inl (mem_graphPigeonhole.2 (.inl ⟨i, rfl⟩))), rfl⟩))
    · rw [toBoolPoly_negPair, map_mul, aeval_X, aeval_X]
      exact (mul_eq_zero_or_mem (L := (graphFunctionalPigeonhole G).toBoolPolys 𝕜) (t := X)
        (fun a h => by simp [edgeSubst, h]) (fun a h => by simp [edgeSubst, h])
        fun ha hb => by
          rw [← toBoolPoly_negPair]
          exact List.mem_map.2 ⟨_, hmem ha hb, rfl⟩).imp_right (List.mem_append_left _)
  · obtain ⟨e, rfl⟩ := mem_boolAxioms.1 hf
    by_cases h : G e.1 e.2 = true
    · refine .inr (List.mem_append_right _ ?_)
      simpa [boolAxiom, edgeSubst, h] using boolAxiom_mem_boolAxioms (R := 𝕜) (⟨e, h⟩ :
        {e : Fin m × Fin n // G e.1 e.2 = true})
    · simp [boolAxiom, edgeSubst, h]

end Boolean

section Dual

variable {m n : ℕ} {𝕜 : Type*} [CommRing 𝕜] {G : Fin m → Fin n → Bool}

/-- The substitution of `FPHP^m_n` into `FPHP(G)` when `1` means false: the variable of an edge
stays, the variable of a non-edge becomes `1`. -/
private noncomputable def edgeSubstDual (G : Fin m → Fin n → Bool) (𝕜 : Type*) [CommRing 𝕜]
    (e : Fin m × Fin n) : MvPolynomial {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜 :=
  if h : G e.1 e.2 = true then X ⟨e, h⟩ else 1

private theorem edgeSubstDual_cases (e : Fin m × Fin n) :
    (∃ w, edgeSubstDual G 𝕜 e = X w) ∨ ∃ c, edgeSubstDual G 𝕜 e = C c := by
  unfold edgeSubstDual
  split_ifs with h
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨1, by simp⟩

/-- The two substitutions are conjugate by `X v ↦ 1 - X v`: the substitution for `1` read as false
is the one for `1` read as true, between the two encodings. -/
private theorem aeval_edgeSubstDual_aeval_one_sub_X (p : MvPolynomial (Fin m × Fin n) 𝕜) :
    aeval (edgeSubstDual G 𝕜)
        (aeval (fun v => (1 : MvPolynomial (Fin m × Fin n) 𝕜) - X v) p) =
      aeval (fun e => (1 : MvPolynomial {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) - X e)
        (aeval (edgeSubst G 𝕜) p) := by
  have h : (aeval (edgeSubstDual G 𝕜)).comp
        (aeval fun v => (1 : MvPolynomial (Fin m × Fin n) 𝕜) - X v) =
      (aeval fun e => (1 : MvPolynomial {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) - X e).comp
        (aeval (edgeSubst G 𝕜)) :=
    algHom_ext fun v => by
      by_cases hv : G v.1 v.2 = true <;> simp [edgeSubstDual, edgeSubst, hv]
  exact AlgHom.congr_fun h p

private theorem aeval_one_sub_X_boolAxiom {V : Type*} (y : V) :
    aeval (fun v => (1 : MvPolynomial V 𝕜) - X v) (boolAxiom y : MvPolynomial V 𝕜) =
      boolAxiom y := by
  simp only [boolAxiom, map_sub, map_pow, aeval_X]
  ring

/-- Under the substitution, every input of `FPHP^m_n` with `1` read as false is `0` or an input of
`FPHP(G)`. This is the case of `1` read as true, conjugated by `X v ↦ 1 - X v`. -/
private theorem aeval_edgeSubstDual_mem {f : MvPolynomial (Fin m × Fin n) 𝕜}
    (hf : f ∈ (functionalPigeonhole m n).toDualBoolPolys 𝕜 ++ boolAxioms (Fin m × Fin n) 𝕜) :
    aeval (edgeSubstDual G 𝕜) f = 0 ∨ aeval (edgeSubstDual G 𝕜) f ∈
      (graphFunctionalPigeonhole G).toDualBoolPolys 𝕜 ++
        boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜 := by
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    have h := aeval_edgeSubst_mem (G := G) (f := c.toBoolPoly 𝕜)
      (List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩))
    rw [CNF.toDualBoolPolys, ← Clause.aeval_one_sub_X_toBoolPoly c,
      aeval_edgeSubstDual_aeval_one_sub_X]
    rcases h with h | h
    · exact .inl (by rw [h, map_zero])
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨c', hc', hc'e⟩ := List.mem_map.1 h
        refine .inr (List.mem_append_left _ (List.mem_map.2 ⟨c', hc', ?_⟩))
        rw [← hc'e, Clause.aeval_one_sub_X_toBoolPoly]
      · obtain ⟨y, hy⟩ := mem_boolAxioms.1 h
        exact .inr (List.mem_append_right _ (by
          rw [← hy, aeval_one_sub_X_boolAxiom]
          exact boolAxiom_mem_boolAxioms y))
  · obtain ⟨e, rfl⟩ := mem_boolAxioms.1 hf
    by_cases h : G e.1 e.2 = true
    · refine .inr (List.mem_append_right _ ?_)
      simpa [boolAxiom, edgeSubstDual, h] using boolAxiom_mem_boolAxioms (R := 𝕜) (⟨e, h⟩ :
        {e : Fin m × Fin n // G e.1 e.2 = true})
    · simp [boolAxiom, edgeSubstDual, h]

/-- The substitution `X v ↦ 1 - X v` preserves refutability in degree `e` between two systems if it
sends every input of the first to an input of the second. -/
private theorem refutableInDegree_of_aeval_one_sub_X {V : Type*} [Nontrivial 𝕜]
    {F F' : List (MvPolynomial V 𝕜)} {e : ℕ}
    (hF : ∀ f ∈ F, aeval (fun v => (1 : MvPolynomial V 𝕜) - X v) f ∈ F')
    (h : RefutableInDegree F e) : RefutableInDegree F' e := by
  have hg : ∀ v : V, ((1 : MvPolynomial V 𝕜) - X v).totalDegree ≤ 1 := fun v => by
    simpa [Literal.truthPoly] using Literal.totalDegree_truthPoly_le (R := 𝕜) (v, false)
  exact h.aeval_of_totalDegree_le_one hg fun f hf hfd => mem_derivable_of_mem (hF f hf)
    ((Cslib.ForMathlib.MvPolynomial.totalDegree_aeval_le hg f).trans hfd)

/-- A refutation in degree `e` of a CNF formula with `1` read as false is one with `1` read as true:
the encodings are exchanged by `X v ↦ 1 - X v`, which preserves degree. -/
private theorem refutableInDegree_toBoolPolys_of_dual {V : Type*} [Fintype V] [Nontrivial 𝕜]
    {φ : CNF V} {e : ℕ}
    (h : RefutableInDegree (φ.toDualBoolPolys 𝕜 ++ boolAxioms V 𝕜) e) :
    RefutableInDegree (φ.toBoolPolys 𝕜 ++ boolAxioms V 𝕜) e := by
  refine refutableInDegree_of_aeval_one_sub_X (fun f hf => ?_) h
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact List.mem_append_left _
      (List.mem_map.2 ⟨c, hc, (Clause.aeval_one_sub_X_toDualBoolPoly c).symm⟩)
  · obtain ⟨y, rfl⟩ := mem_boolAxioms.1 hf
    rw [aeval_one_sub_X_boolAxiom]
    exact List.mem_append_right _ (boolAxiom_mem_boolAxioms y)

/-- The converse: a refutation in degree `e` with `1` read as true is one with `1` read as false. -/
private theorem refutableInDegree_dual_of_toBoolPolys {V : Type*} [Fintype V] [Nontrivial 𝕜]
    {φ : CNF V} {e : ℕ}
    (h : RefutableInDegree (φ.toBoolPolys 𝕜 ++ boolAxioms V 𝕜) e) :
    RefutableInDegree (φ.toDualBoolPolys 𝕜 ++ boolAxioms V 𝕜) e := by
  refine refutableInDegree_of_aeval_one_sub_X (fun f hf => ?_) h
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact List.mem_append_left _
      (List.mem_map.2 ⟨c, hc, (Clause.aeval_one_sub_X_toBoolPoly c).symm⟩)
  · obtain ⟨y, rfl⟩ := mem_boolAxioms.1 hf
    rw [aeval_one_sub_X_boolAxiom]
    exact List.mem_append_right _ (boolAxiom_mem_boolAxioms y)

/-- The polynomials of `FPHP(G)` with `1` read as false, with the Boolean axioms, have degree at
most `max d 2`. -/
private theorem totalDegree_le_of_mem_graphFunctionalPigeonhole_dual {d : ℕ}
    (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    {f : MvPolynomial {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜}
    (hf : f ∈ (graphFunctionalPigeonhole G).toDualBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) : f.totalDegree ≤ max d 2 := by
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact (Clause.totalDegree_toDualBoolPoly_le c).trans
      (length_le_of_mem_graphFunctionalPigeonhole hdeg hc)
  · obtain ⟨l, rfl⟩ := mem_boolAxioms.1 hf
    exact (totalDegree_boolAxiom_le l).trans (le_max_right _ _)

end Dual

section Twin

variable {m n : ℕ} {𝕜 : Type*} [CommRing 𝕜] {G : Fin m → Fin n → Bool}

/-- The substitution of the twin-variable `FPHP^m_n` into `FPHP(G)`: the literals of an edge stay,
the true literal of a non-edge becomes `0` and its false literal `1`. -/
private noncomputable def edgeSubstTwin (G : Fin m → Fin n → Bool) (𝕜 : Type*) [CommRing 𝕜]
    (l : Literal (Fin m × Fin n)) :
    MvPolynomial (Literal {e : Fin m × Fin n // G e.1 e.2 = true}) 𝕜 :=
  if h : G l.1.1 l.1.2 = true then X (⟨l.1, h⟩, l.2) else if l.2 then 0 else 1

private theorem edgeSubstTwin_cases (l : Literal (Fin m × Fin n)) :
    (∃ w, edgeSubstTwin G 𝕜 l = X w) ∨ ∃ c, edgeSubstTwin G 𝕜 l = C c := by
  unfold edgeSubstTwin
  split_ifs with h h'
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨0, by simp⟩
  · exact .inr ⟨1, by simp⟩

/-- The squarefree polynomial of the pigeon clause of `u` in `PHP(G)` is the product of the
substituted false literals of the row of `u`. -/
private theorem toPCRPoly_graphPigeonClause (u : Fin m) :
    Clause.toPCRPoly (graphPigeonClause G u) 𝕜 =
      ∏ j : Fin n, edgeSubstTwin G 𝕜 ((u, j), false) := by
  have key : ∀ L : List (Fin n), L.Nodup →
      Clause.toPCRPoly (L.filterMap fun v =>
        if h : G u v = true then some (⟨(u, v), h⟩, true) else none :
          Clause {e : Fin m × Fin n // G e.1 e.2 = true}) 𝕜 =
      (L.map fun j => edgeSubstTwin G 𝕜 ((u, j), false)).prod := by
    intro L
    induction L with
    | nil => simp
    | cons j L ih =>
      intro hL
      rw [List.nodup_cons] at hL
      by_cases h : G u j = true
      · have hnot : (⟨(u, j), h⟩, true) ∉ (L.filterMap fun v =>
            if h : G u v = true then some (⟨(u, v), h⟩, true) else none :
              Clause {e : Fin m × Fin n // G e.1 e.2 = true}) := by
          intro hmem
          obtain ⟨a, ha, haj⟩ := List.mem_filterMap.1 hmem
          split_ifs at haj with hau
          obtain rfl : a = j := by simpa using haj
          exact hL.1 ha
        simp only [List.filterMap_cons, h, ↓reduceDIte, List.map_cons, List.prod_cons]
        rw [Clause.toPCRPoly_cons_of_not_mem hnot, ih hL.2]
        simp [edgeSubstTwin, h, Std.Sat.Literal.negate]
      · simp [h, ih hL.2, edgeSubstTwin]
  rw [Fin.prod_univ_def]
  exact key _ (List.nodup_finRange n)

/-- Under the twin substitution, every input of `FPHP^m_n` is `0` or an input of `FPHP(G)`. -/
private theorem aeval_edgeSubstTwin_mem {f : MvPolynomial (Literal (Fin m × Fin n)) 𝕜}
    (hf : f ∈ (functionalPigeonhole m n).toPCRPolys 𝕜) :
    aeval (edgeSubstTwin G 𝕜) f = 0 ∨ aeval (edgeSubstTwin G 𝕜) f ∈
      (graphFunctionalPigeonhole G).toPCRPolys 𝕜 := by
  rcases List.mem_append.1 hf with hf | hax
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    rcases pigeonClause_or_negPair (G := G) hc with ⟨i, rfl⟩ | ⟨a, b, hab, rfl, hmem⟩
    · refine .inr (List.mem_append_left _ ?_)
      rw [toPCRPoly_pigeonClause, map_prod]
      simp only [aeval_X]
      rw [← toPCRPoly_graphPigeonClause]
      exact List.mem_map.2 ⟨_, mem_graphFunctionalPigeonhole.2
        (.inl (mem_graphPigeonhole.2 (.inl ⟨i, rfl⟩))), rfl⟩
    · rw [toPCRPoly_negative_pair hab, map_mul, aeval_X, aeval_X]
      exact mul_eq_zero_or_mem (g := fun a => edgeSubstTwin G 𝕜 (a, true))
        (L := (graphFunctionalPigeonhole G).toPCRPolys 𝕜) (t := fun e => X (e, true))
        (fun a h => by simp [edgeSubstTwin, h]) (fun a h => by simp [edgeSubstTwin, h])
        fun ha hb => List.mem_append_left _ (by
          have hab' : (⟨a, ha⟩ : {e : Fin m × Fin n // G e.1 e.2 = true}) ≠ ⟨b, hb⟩ := by
            simpa using hab
          rw [← toPCRPoly_negative_pair (R := 𝕜) hab']
          exact List.mem_map.2 ⟨_, hmem ha hb, rfl⟩)
  · obtain hc | hb := List.mem_append.1 hax
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
      by_cases h : G v.1 v.2 = true
      · refine .inr ((graphFunctionalPigeonhole G).axioms_subset_toPCRPolys ?_)
        have := PCR.complementAxiom_mem_axioms (R := 𝕜) (⟨v, h⟩ :
          {e : Fin m × Fin n // G e.1 e.2 = true})
        simpa [PCR.complementAxiom, edgeSubstTwin, h] using this
      · simp [PCR.complementAxiom, edgeSubstTwin, h]
    · obtain ⟨l, rfl⟩ := mem_boolAxioms.1 hb
      by_cases h : G l.1.1 l.1.2 = true
      · refine .inr ((graphFunctionalPigeonhole G).axioms_subset_toPCRPolys ?_)
        have := PCR.boolAxiom_mem_axioms (R := 𝕜) ((⟨l.1, h⟩, l.2) :
          Literal {e : Fin m × Fin n // G e.1 e.2 = true})
        simpa [boolAxiom, edgeSubstTwin, h] using this
      · obtain ⟨v, b⟩ := l
        cases b <;> simp [boolAxiom, edgeSubstTwin, h]

end Twin

section Size

variable {m n : ℕ} {𝕜 : Type*} [Field 𝕜] {G : Fin m → Fin n → Bool}

/-- **Quantitative restriction lemma for Theorem 5.9 of [MiksaNordstrom2024], for `PC`.** The
clauses are encoded as in `(2.2)` of the source, with `1` read as false
(`Cslib.Logic.PL.Clause.toDualBoolPoly`).

Let `G` be a bipartite graph between `m` pigeons and `n` holes in which every pigeon has at most
`d ≥ 1` neighbours, and every set of at most `s ≥ 1` pigeons has at least `c` unique neighbours per
pigeon. If `d D ≤ c s / 2` and `max d 2 + 2 ≤ D`, every polynomial calculus refutation of
`FPHP^m_n` has at least `exp ((D - max d 2 - 2) ^ 2 / (4 N))` monomials, where `N` bounds the number
of edges of `G`.

The refutation is restricted to `FPHP(G)` by setting the variable of every non-edge to `1`
(false). The encoding matters for the size: with `1` read as true, the pigeon clause of `n` holes
is `∏ (1 - X)` with `2 ^ n` monomials, and every refutation must contain it. -/
theorem exp_le_of_pc_refutableInSize_functionalPigeonhole {s c : ℝ} {d D N S : ℕ}
    (hd1 : 1 ≤ d) (hm : 0 < m) (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hD : (d : ℝ) * D ≤ c * s / 2) (hgap : max d 2 + 2 ≤ D)
    (hN : Fintype.card {e : Fin m × Fin n // G e.1 e.2 = true} ≤ N)
    (hS : RefutableInSize
      ((functionalPigeonhole m n).toDualBoolPolys 𝕜 ++ boolAxioms (Fin m × Fin n) 𝕜) S) :
    Real.exp ((((D : ℝ) - (max d 2 : ℕ) - 2) ^ 2) / (4 * N)) ≤ S := by
  obtain ⟨ls, hls, h1, hlen⟩ := hS
  have hE := card_edges_pos_of_size hd1 hm hexp hs hD (by omega)
  have hbool : ∀ y : {e : Fin m × Fin n // G e.1 e.2 = true},
      ∃ f ∈ (functionalPigeonhole m n).toDualBoolPolys 𝕜 ++ boolAxioms (Fin m × Fin n) 𝕜,
        aeval (edgeSubstDual G 𝕜) f = boolAxiom y := fun ⟨e, he⟩ =>
    ⟨boolAxiom e, List.mem_append_right _ (boolAxiom_mem_boolAxioms _),
      by simp [boolAxiom, edgeSubstDual, he]⟩
  refine le_trans ?_ ((hls.exp_sq_div_le_size_of_restrict h1 edgeSubstDual_cases
    (fun _ hf => aeval_edgeSubstDual_mem hf) hbool
    (fun f hf => totalDegree_le_of_mem_graphFunctionalPigeonhole_dual hdeg hf)
    (fun e he => le_of_refutableInDegree_graphFunctionalPigeonhole hd1 hdeg hexp hs hD
      (refutableInDegree_toBoolPolys_of_dual he))
    hgap).trans (Nat.cast_le.2 hlen))
  gcongr

/-- **Quantitative restriction lemma for Theorem 5.9 of [MiksaNordstrom2024], for `PCR`.** The same
with twin variables: every refutation of `FPHP^m_n` has at least
`exp ((D - max d 2 - 2) ^ 2 / (8 N))` monomials. -/
theorem exp_le_of_pcr_refutableInSize_functionalPigeonhole {s c : ℝ} {d D N S : ℕ}
    (hd1 : 1 ≤ d) (hm : 0 < m) (hdeg : ∀ u, #{v | G u v = true} ≤ d)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J))
    (hs : 1 ≤ s) (hD : (d : ℝ) * D ≤ c * s / 2) (hgap : max d 2 + 2 ≤ D)
    (hN : Fintype.card {e : Fin m × Fin n // G e.1 e.2 = true} ≤ N)
    (hS : RefutableInSize ((functionalPigeonhole m n).toPCRPolys 𝕜) S) :
    Real.exp ((((D : ℝ) - (max d 2 : ℕ) - 2) ^ 2) / (8 * N)) ≤ S := by
  obtain ⟨ls, hls, h1, hlen⟩ := hS
  have hE := card_edges_pos_of_size hd1 hm hexp hs hD (by omega)
  have hbool : ∀ y : Literal {e : Fin m × Fin n // G e.1 e.2 = true},
      ∃ f ∈ (functionalPigeonhole m n).toPCRPolys 𝕜, aeval (edgeSubstTwin G 𝕜) f = boolAxiom y :=
    fun ⟨⟨e, he⟩, b⟩ => ⟨boolAxiom (e, b), List.mem_append_right _ (PCR.boolAxiom_mem_axioms _),
      by simp [boolAxiom, edgeSubstTwin, he]⟩
  refine le_trans ?_ ((hls.exp_sq_div_le_size_of_restrict h1 edgeSubstTwin_cases
    (fun _ hf => aeval_edgeSubstTwin_mem hf) hbool
    (fun f hf => totalDegree_le_of_mem_graphFunctionalPigeonhole_pcr hdeg hf)
    (fun e he => le_of_refutableInDegree_graphFunctionalPigeonhole_pcr hd1 hdeg hexp hs hD he)
    hgap).trans (Nat.cast_le.2 hlen))
  have hcard : (4 : ℝ) * Fintype.card (Literal {e : Fin m × Fin n // G e.1 e.2 = true}) =
      8 * Fintype.card {e : Fin m × Fin n // G e.1 e.2 = true} := by
    simp only [Literal, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hcard]
  gcongr

end Size

section Family

variable {𝕜 : Type*} [Field 𝕜]

/-- A graph with left degrees at most `d` has at most `m d` edges. -/
private theorem card_edges_le {m n d : ℕ} {G : Fin m → Fin n → Bool}
    (hdeg : ∀ u, #{v | G u v = true} ≤ d) :
    Fintype.card {e : Fin m × Fin n // G e.1 e.2 = true} ≤ m * d := by
  rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  calc ∑ u : Fin m, ∑ v : Fin n, (if G u v = true then 1 else 0)
      = ∑ u : Fin m, #{v | G u v = true} :=
        sum_congr rfl fun u _ => (card_filter _ _).symm
    _ ≤ ∑ _u : Fin m, d := sum_le_sum fun u _ => hdeg u
    _ = m * d := by simp

/-- The parameters of the left-degree-3 expander of `exists_threeXOR_boundaryExpander` read as a
bipartite graph, with the degree bound `D = ⌊n / 2 ^ 49⌋` of Theorem 5.8. -/
private theorem exists_threeXOR_graph (n : ℕ) (hn : 2 ^ 53 ≤ n) :
    ∃ (G : Fin (n + 1) → Fin n → Bool) (D : ℕ), (∀ u, #{v | G u v = true} ≤ 3) ∧
      (∀ J : Finset (Fin (n + 1)), (#J : ℝ) ≤ ((n / 2 ^ 44 : ℕ) : ℝ) →
        (1 / 2 : ℝ) * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J)) ∧
      (3 : ℝ) * D ≤ (1 / 2) * ((n / 2 ^ 44 : ℕ) : ℝ) / 2 ∧ 1 ≤ ((n / 2 ^ 44 : ℕ) : ℝ) ∧
      max 3 2 + 2 ≤ D ∧ (n : ℝ) / 2 ^ 51 ≤ (D : ℝ) - (max 3 2 : ℕ) - 2 := by
  classical
  obtain ⟨H, hH3, hH⟩ := exists_threeXOR_boundaryExpander n (le_trans (by norm_num) hn)
  refine ⟨fun u v => decide (v ∈ H u), n / 2 ^ 49, fun u => ?_, fun J hJ => ?_, ?_⟩
  · have : (univ.filter fun v => decide (v ∈ H u) = true) = H u := by ext; simp
    rw [this, hH3]
  · rcases J.eq_empty_or_nonempty with rfl | hne
    · simp
    · have hU : uniqueNeighbors (fun u v => decide (v ∈ H u) = true) J = uniqueBoundary H J := by
        ext v
        simp [uniqueNeighbors, uniqueBoundary, bipartiteBelow]
      rw [hU]
      have h := hH J (card_pos.2 hne) (by exact_mod_cast hJ)
      cast_linarith
  · set D := n / 2 ^ 49 with hDdef
    have hD1 : D * 2 ^ 49 ≤ n := Nat.div_mul_le_self n _
    have hD2 : n < D * 2 ^ 49 + 2 ^ 49 := Nat.lt_div_mul_add (by norm_num)
    have hR : 12 * D ≤ n / 2 ^ 44 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      calc 12 * D * 2 ^ 44 ≤ 2 ^ 5 * D * 2 ^ 44 := by gcongr; norm_num
        _ = D * 2 ^ 49 := by ring
        _ ≤ n := hD1
    have hD1r : (D : ℝ) * 2 ^ 49 ≤ n := by exact_mod_cast hD1
    have hD2r : (n : ℝ) < D * 2 ^ 49 + 2 ^ 49 := by exact_mod_cast hD2
    have hnr : (2 : ℝ) ^ 53 ≤ n := by exact_mod_cast hn
    have hRr : (12 : ℝ) * D ≤ ((n / 2 ^ 44 : ℕ) : ℝ) := by exact_mod_cast hR
    have hD15 : (15 : ℝ) ≤ D := by nlinarith
    have hDn : (n : ℝ) / 2 ^ 50 ≤ D := by
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    have hD5 : max 3 2 + 2 ≤ D := by
      have : (5 : ℝ) ≤ D := by linarith
      have : 5 ≤ D := by exact_mod_cast this
      simpa using this
    refine ⟨by linarith, by linarith, hD5, ?_⟩
    norm_num
    nlinarith

/-- The arithmetic of Theorem 5.9: from `t ≥ n / 2 ^ 51` and `n ≥ 2 ^ 53`, the exponent
`t ^ 2 / (k (3 (n + 1)))` of the size bound with `k ∈ {4, 8}` is at least `n / (2 ^ 102 k 4)`. -/
private theorem exponent_le {n : ℕ} {t k : ℝ} (hk : 0 < k) (hn : 2 ^ 53 ≤ n)
    (ht : (n : ℝ) / 2 ^ 51 ≤ t) :
    (n : ℝ) / (2 ^ 102 * k * 4) ≤ t ^ 2 / (k * (((n + 1) * 3 : ℕ) : ℝ)) := by
  have hx : (2 : ℝ) ^ 53 ≤ n := by exact_mod_cast hn
  have h1 := pow_le_pow_left₀ (by positivity) ht 2
  have h2 : 3 * (n : ℝ) ≤ n * n := by nlinarith
  have key : (n : ℝ) * (3 * (n + 1)) ≤ t ^ 2 * (2 ^ 102 * 4) := by nlinarith
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (n : ℝ) * (k * ((n + 1) * 3)) = k * (n * (3 * (n + 1))) := by ring
    _ ≤ k * (t ^ 2 * (2 ^ 102 * 4)) := by gcongr
    _ = t ^ 2 * (2 ^ 102 * k * 4) := by ring

/-- **Theorem 5.9 of [MiksaNordstrom2024], for `PC`.** For `n ≥ 2 ^ 53`, every polynomial calculus
refutation of the functional pigeonhole principle `FPHP^{n+1}_n` over a field, with the clauses
encoded as in `(2.2)` of the source (`1` read as false), has at least `exp (n / 2 ^ 106)`
monomials. -/
theorem exp_le_of_pc_refutableInSize_functionalPigeonhole_succ {n S : ℕ} (hn : 2 ^ 53 ≤ n)
    (hS : RefutableInSize ((functionalPigeonhole (n + 1) n).toDualBoolPolys 𝕜 ++
      boolAxioms (Fin (n + 1) × Fin n) 𝕜) S) :
    Real.exp ((n : ℝ) / 2 ^ 106) ≤ S := by
  obtain ⟨G, D, hdeg, hexp, hD, hs, hgap, ht⟩ := exists_threeXOR_graph n hn
  refine le_trans (Real.exp_le_exp.2 ?_) (exp_le_of_pc_refutableInSize_functionalPigeonhole
    (c := 1 / 2) (N := (n + 1) * 3) (by norm_num) n.succ_pos hdeg hexp hs hD hgap
    (card_edges_le hdeg) hS)
  exact (le_of_eq (by norm_num)).trans (exponent_le (k := 4) (by norm_num) hn ht)

/-- **Theorem 5.9 of [MiksaNordstrom2024], for `PCR`.** For `n ≥ 2 ^ 53`, every polynomial calculus
resolution refutation of `FPHP^{n+1}_n` over a field has at least `exp (n / 2 ^ 107)` monomials. -/
theorem exp_le_of_pcr_refutableInSize_functionalPigeonhole_succ {n S : ℕ} (hn : 2 ^ 53 ≤ n)
    (hS : RefutableInSize ((functionalPigeonhole (n + 1) n).toPCRPolys 𝕜) S) :
    Real.exp ((n : ℝ) / 2 ^ 107) ≤ S := by
  obtain ⟨G, D, hdeg, hexp, hD, hs, hgap, ht⟩ := exists_threeXOR_graph n hn
  refine le_trans (Real.exp_le_exp.2 ?_) (exp_le_of_pcr_refutableInSize_functionalPigeonhole
    (c := 1 / 2) (N := (n + 1) * 3) (by norm_num) n.succ_pos hdeg hexp hs hD hgap
    (card_edges_le hdeg) hS)
  exact (le_of_eq (by norm_num)).trans (exponent_le (k := 8) (by norm_num) hn ht)

end Family

section Examples

/-- `FPHP^{n+1}_n` in the encoding of the source has a polynomial calculus refutation over `ℚ`, by
the completeness of polynomial calculus over the cube (`CNF.pc_refutableInDegree_iff`) and the
degree-preserving substitution `X v ↦ 1 - X v`. -/
private theorem exists_refutableInSize_functionalPigeonhole_dual (n : ℕ) :
    ∃ S : ℕ, RefutableInSize ((functionalPigeonhole (n + 1) n).toDualBoolPolys ℚ ++
      boolAxioms (Fin (n + 1) × Fin n) ℚ) S := by
  have hw : ∀ c ∈ functionalPigeonhole (n + 1) n, c.length ≤ n + 2 := fun c hc => by
    rcases pigeonClause_or_negPair (G := fun _ _ => true) hc with ⟨i, rfl⟩ | ⟨a, b, -, rfl, -⟩ <;>
      simp
  obtain ⟨ls, hls, h1, -⟩ := refutableInDegree_dual_of_toBoolPolys
    ((pc_refutableInDegree_iff (K := ℚ) hw).2
      (CNF.not_satisfiable_functionalPigeonhole n.lt_succ_self))
  exact ⟨size ls, ls, hls, h1, le_rfl⟩

/-- At the threshold `n = 2 ^ 53` of Theorem 5.9 over `ℚ`, `FPHP^{n+1}_n` in the encoding of the
source has a polynomial calculus refutation, and the size bound applies to it with a positive
exponent. -/
private example :
    ∃ S : ℕ, RefutableInSize ((functionalPigeonhole (2 ^ 53 + 1) (2 ^ 53)).toDualBoolPolys ℚ ++
        boolAxioms (Fin (2 ^ 53 + 1) × Fin (2 ^ 53)) ℚ) S ∧
      Real.exp (((2 ^ 53 : ℕ) : ℝ) / 2 ^ 106) ≤ S ∧ 0 < ((2 ^ 53 : ℕ) : ℝ) / 2 ^ 106 := by
  obtain ⟨S, hS⟩ := exists_refutableInSize_functionalPigeonhole_dual (2 ^ 53)
  exact ⟨S, hS, exp_le_of_pc_refutableInSize_functionalPigeonhole_succ le_rfl hS, by positivity⟩

/-- The same for `PCR` at `n = 2 ^ 53` over `ℚ`: the refutation exists by the completeness of
resolution and its simulation by `PCR` (`functionalPigeonhole_minSize_bounds`). -/
private example :
    ∃ S : ℕ, RefutableInSize ((functionalPigeonhole (2 ^ 53 + 1) (2 ^ 53)).toPCRPolys ℚ) S ∧
      Real.exp (((2 ^ 53 : ℕ) : ℝ) / 2 ^ 107) ≤ S ∧ 0 < ((2 ^ 53 : ℕ) : ℝ) / 2 ^ 107 := by
  obtain ⟨S, -, ⟨hS, -⟩, -⟩ := functionalPigeonhole_minSize_bounds ℚ
    (m := 2 ^ 53 + 1) (n := 2 ^ 53) (Nat.lt_succ_self _)
  exact ⟨S, hS, exp_le_of_pcr_refutableInSize_functionalPigeonhole_succ le_rfl hS, by positivity⟩

end Examples

end Cslib.Logic.PL.PC
