/-
Copyright (c) 2026 Vincent Palma, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.SumEqOne

/-!
# Algebraic pigeonhole systems

All four systems use variables `X (i, j)` for `m` pigeons and `n` holes. The common constraints
`algPHPConstraints` consist of a linear equation `1 - ∑ j, X (i, j) = 0` for each pigeon and
a collision equation `X (i, j) * X (i', j) = 0` for each hole and pair of pigeons `i < i'`.
Adding the Boolean axioms gives `algPHP`, following [Dawar et al., Definition
19][DawarGradelKullmannPago2025] with the sign of the linear equation reversed.

`algFPHPConstraints` extends the common constraints with the products of distinct entries in
each row. These are the three families in [Impagliazzo, Pudlák and Sgall, Definition 1.2 of
the ECCC preprint][ImpagliazzoPudlakSgall1999], with each unordered pair enumerated once.
`algFPHP` adds the Boolean axioms. A Boolean row with `k` occupied holes satisfies the linear
equation exactly when `(k : R) = 1`. In characteristic two this permits three occupied holes.
The functionality equations force at most one over a nontrivial ring.

`algOntoPHP` and `algOntoFPHP` also require each column to sum to one. On Boolean assignments
over a nontrivial ring, the hole collisions then force exactly one pigeon in each hole.
`algOntoFPHP` is the `onto-PHP` of [Beame and Riis, Definition 7.2][BeameRiis1998], with
the signs of the linear equations reversed, one collision per unordered pair, and explicit
Boolean axioms in place of the Boolean quotient. `algOntoPHP` omits the row collisions.
In every system the Boolean axioms occur once at the end of the input list.
-/

public section

namespace Cslib.Logic.PL.Algebraic

open MvPolynomial

/-- The pigeon equation sets the sum of row `i` equal to one in the coefficient ring. -/
@[expose] noncomputable def algPHPPigeonPoly {m n : ℕ} {R : Type*} [CommRing R] (i : Fin m) :
    MvPolynomial (Fin m × Fin n) R :=
  sumEqOnePoly Finset.univ (fun j => (i, j))

variable (m n : ℕ) (R : Type*) [CommRing R]

/-- The linear pigeon equations, one per row. -/
noncomputable def algPHPPigeonAxioms : List (MvPolynomial (Fin m × Fin n) R) :=
  (List.finRange m).map algPHPPigeonPoly

private noncomputable def collisionAxioms {V : Type*} (r k : ℕ) (v : Fin r → Fin k → V) :
    List (MvPolynomial V R) :=
  (List.finRange r).flatMap fun a => (List.finRange k).flatMap fun i =>
    ((List.finRange k).filter (i < ·)).map fun i' => X (v a i) * X (v a i')

/-- The hole collisions, one product for each pair of distinct pigeons in a column. -/
noncomputable def algPHPHoleAxioms : List (MvPolynomial (Fin m × Fin n) R) :=
  collisionAxioms R n m fun j i => (i, j)

/-- The functionality equations, one product for each pair of distinct holes in a row. -/
noncomputable def algPHPFunctionalityAxioms : List (MvPolynomial (Fin m × Fin n) R) :=
  collisionAxioms R m n Prod.mk

/-- The onto equations, one column sum equal to one for each hole. -/
@[expose] noncomputable def algPHPOntoAxioms : List (MvPolynomial (Fin m × Fin n) R) :=
  (List.finRange n).map fun j => sumEqOnePoly Finset.univ (fun i => (i, j))

/-- The linear pigeon equations and pairwise hole collisions of algebraic PHP. -/
@[expose] noncomputable def algPHPConstraints : List (MvPolynomial (Fin m × Fin n) R) :=
  algPHPPigeonAxioms m n R ++ algPHPHoleAxioms m n R

/-- The common PHP constraints followed by the functionality equations. -/
noncomputable def algFPHPConstraints : List (MvPolynomial (Fin m × Fin n) R) :=
  algPHPConstraints m n R ++ algPHPFunctionalityAxioms m n R

/-- Algebraic PHP with linear pigeon equations, hole collisions, and Boolean axioms. -/
@[expose] noncomputable def algPHP : List (MvPolynomial (Fin m × Fin n) R) :=
  algPHPConstraints m n R ++ boolAxioms (Fin m × Fin n) R

/-- Algebraic functional PHP with Boolean axioms for every cell. -/
noncomputable def algFPHP : List (MvPolynomial (Fin m × Fin n) R) :=
  algFPHPConstraints m n R ++ boolAxioms (Fin m × Fin n) R

/-- Algebraic PHP with an additional linear equation for each hole. -/
@[expose] noncomputable def algOntoPHP : List (MvPolynomial (Fin m × Fin n) R) :=
  algPHPConstraints m n R ++ algPHPOntoAxioms m n R ++ boolAxioms (Fin m × Fin n) R

/-- Algebraic functional PHP with an additional linear equation for each hole. -/
@[expose] noncomputable def algOntoFPHP : List (MvPolynomial (Fin m × Fin n) R) :=
  algFPHPConstraints m n R ++ algPHPOntoAxioms m n R ++ boolAxioms (Fin m × Fin n) R

variable {m n R}

/-- The functionality equations extend the list of common non-Boolean constraints. -/
theorem algFPHPConstraints_eq :
    algFPHPConstraints m n R = algPHPConstraints m n R ++ algPHPFunctionalityAxioms m n R := by
  rfl

/-- The full functional system appends the Boolean axioms to its constraints. -/
theorem algFPHP_eq_append_boolAxioms :
    algFPHP m n R = algFPHPConstraints m n R ++ boolAxioms (Fin m × Fin n) R := by
  rfl

/-- Every ordinary PHP axiom occurs in functional PHP, in the same relative order. -/
theorem algPHP_sublist_algFPHP : (algPHP m n R).Sublist (algFPHP m n R) :=
  (List.sublist_append_left (algPHPConstraints m n R)
    (algPHPFunctionalityAxioms m n R)).append_right _

/-- A pigeon axiom is the linear equation for some row. -/
theorem mem_algPHPPigeonAxioms {p : MvPolynomial (Fin m × Fin n) R} :
    p ∈ algPHPPigeonAxioms m n R ↔ ∃ i : Fin m, algPHPPigeonPoly i = p := by
  simp [algPHPPigeonAxioms]

private theorem mem_collisionAxioms {V : Type*} {r k : ℕ} (v : Fin r → Fin k → V)
    {p : MvPolynomial V R} :
    p ∈ collisionAxioms R r k v ↔ ∃ a i i', i < i' ∧ X (v a i) * X (v a i') = p := by
  simp [collisionAxioms]

/-- A hole collision is a product of distinct entries in a common column. -/
theorem mem_algPHPHoleAxioms {p : MvPolynomial (Fin m × Fin n) R} :
    p ∈ algPHPHoleAxioms m n R ↔
      ∃ i i' : Fin m, ∃ j : Fin n, i < i' ∧ X (i, j) * X (i', j) = p := by
  rw [algPHPHoleAxioms, mem_collisionAxioms]
  exact ⟨fun ⟨j, i, i', h⟩ => ⟨i, i', j, h⟩, fun ⟨i, i', j, h⟩ => ⟨j, i, i', h⟩⟩

/-- A functionality axiom is a product of distinct entries in a common row. -/
theorem mem_algPHPFunctionalityAxioms {p : MvPolynomial (Fin m × Fin n) R} :
    p ∈ algPHPFunctionalityAxioms m n R ↔
      ∃ i : Fin m, ∃ j j' : Fin n, j < j' ∧ X (i, j) * X (i, j') = p :=
  mem_collisionAxioms Prod.mk

/-- Every linear pigeon equation is an axiom of ordinary PHP. -/
theorem algPHPPigeonPoly_mem_algPHP (i : Fin m) :
    (algPHPPigeonPoly i : MvPolynomial (Fin m × Fin n) R) ∈ algPHP m n R :=
  List.mem_append_left _ (List.mem_append_left _ (mem_algPHPPigeonAxioms.2 ⟨i, rfl⟩))

/-- Two distinct pigeons give a hole collision in ordinary PHP, in either order. -/
theorem algPHPHoleAxiom_mem_algPHP {i i' : Fin m} (h : i ≠ i') (j : Fin n) :
    (X (i, j) * X (i', j) : MvPolynomial (Fin m × Fin n) R) ∈ algPHP m n R := by
  apply List.mem_append_left _ ∘ List.mem_append_right _ ∘ mem_algPHPHoleAxioms.2
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact ⟨i, i', j, hlt, rfl⟩
  · exact ⟨i', i, j, hlt, mul_comm _ _⟩

/-- Two distinct holes give a functionality axiom in functional PHP, in either order. -/
theorem algPHPFunctionalityAxiom_mem_algFPHP (i : Fin m) {j j' : Fin n} (h : j ≠ j') :
    (X (i, j) * X (i, j') : MvPolynomial (Fin m × Fin n) R) ∈ algFPHP m n R := by
  apply List.mem_append_left _ ∘ List.mem_append_right _ ∘ mem_algPHPFunctionalityAxioms.2
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact ⟨i, j, j', hlt, rfl⟩
  · exact ⟨i, j', j, hlt, mul_comm _ _⟩

/-- The non-Boolean axioms of functional PHP are the pigeon equations, the row
collisions, and the column collisions. -/
theorem mem_algFPHPConstraints {p : MvPolynomial (Fin m × Fin n) R} :
    p ∈ algFPHPConstraints m n R ↔
      (∃ i : Fin m, algPHPPigeonPoly i = p) ∨
      (∃ i : Fin m, ∃ j j' : Fin n, j < j' ∧ X (i, j) * X (i, j') = p) ∨
      (∃ i i' : Fin m, ∃ j : Fin n, i < i' ∧ X (i, j) * X (i', j) = p) := by
  simp only [algFPHPConstraints, algPHPConstraints, List.mem_append, mem_algPHPPigeonAxioms,
    mem_algPHPHoleAxioms, mem_algPHPFunctionalityAxioms, or_assoc]
  exact or_congr Iff.rfl or_comm

/-- The Boolean equation of each cell is an axiom of ordinary PHP. -/
theorem boolAxiom_mem_algPHP (v : Fin m × Fin n) :
    (boolAxiom v : MvPolynomial (Fin m × Fin n) R) ∈ algPHP m n R :=
  List.mem_append_right _ (boolAxiom_mem_boolAxioms v)

/-- Membership characterization for `algFPHP`. -/
theorem mem_algFPHP {p : MvPolynomial (Fin m × Fin n) R} :
    p ∈ algFPHP m n R ↔
      p ∈ algFPHPConstraints m n R ∨ ∃ v : Fin m × Fin n, boolAxiom v = p := by
  simp only [algFPHP, List.mem_append, mem_boolAxioms]

/-- Every pigeon axiom has total degree at most `1`. -/
theorem totalDegree_algPHPPigeonPoly_le (i : Fin m) :
    (algPHPPigeonPoly i : MvPolynomial (Fin m × Fin n) R).totalDegree ≤ 1 :=
  totalDegree_sumEqOnePoly_le Finset.univ (fun j => (i, j))

/-- With no holes (`n = 0`), every pigeon axiom equals `1`. -/
theorem algPHPPigeonPoly_zero (i : Fin m) :
    (algPHPPigeonPoly (n := 0) (R := R) i) = 1 := by
  simp [algPHPPigeonPoly]

/-- Rewriting `IsBoolSolution` on `algFPHP` in terms of `algFPHPConstraints`. -/
theorem isBoolSolution_algFPHP_iff_constraints {m n : ℕ} {R : Type*} [CommRing R]
    (x : Fin m × Fin n → Bool) :
    IsBoolSolution (algFPHP m n R) x ↔ IsBoolSolution (algFPHPConstraints m n R) x :=
  isBoolSolution_append_boolAxioms (algFPHPConstraints m n R) x

open Cslib.BitString

/-- A Boolean solution of algebraic PHP has each row sum equal to one in `R`, and
the product of two distinct entries of a column vanishes. -/
theorem isBoolSolution_algPHP_iff (x : Fin m × Fin n → Bool) :
    IsBoolSolution (algPHP m n R) x ↔
      (∀ i, (∑ j : Fin n, bitPoint x (i, j) : R) = 1) ∧
        ∀ (i i' : Fin m) (j : Fin n), i < i' →
          (bitPoint x (i, j) : R) * bitPoint x (i', j) = 0 := by
  rw [algPHP, isBoolSolution_append_boolAxioms, algPHPConstraints]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i i' j hij => ?_⟩
    · have hp := h _ (List.mem_append_left _ (mem_algPHPPigeonAxioms.2 ⟨i, rfl⟩))
      symm
      simpa [algPHPPigeonPoly, sub_eq_zero] using hp
    · simpa using h _ (List.mem_append_right _ (mem_algPHPHoleAxioms.2 ⟨i, i', j, hij, rfl⟩))
  · rintro ⟨hrow, hcol⟩ p hp
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨i, rfl⟩ := mem_algPHPPigeonAxioms.1 hp
      simp [algPHPPigeonPoly, hrow]
    · obtain ⟨i, i', j, hij, rfl⟩ := mem_algPHPHoleAxioms.1 hp
      simpa using hcol i i' j hij

private theorem isBoolSolution_onto (F : List (MvPolynomial (Fin m × Fin n) R))
    (x : Fin m × Fin n → Bool) :
    IsBoolSolution (F ++ algPHPOntoAxioms m n R ++ boolAxioms _ R) x ↔
      IsBoolSolution (F ++ boolAxioms _ R) x ∧ ∀ j, (∑ i : Fin m, bitPoint x (i, j) : R) = 1 := by
  rw [isBoolSolution_append_boolAxioms, isBoolSolution_append_boolAxioms]
  simp only [IsBoolSolution, List.mem_append, or_imp, forall_and]
  refine and_congr_right fun _ => ?_
  simpa [algPHPOntoAxioms, sub_eq_zero] using
    (forall_congr' fun j : Fin n => (eq_comm : (1 : R) = ∑ i, bitPoint x (i, j) ↔ _))

/-- Onto algebraic PHP additionally has all column sums equal to one in `R`. -/
theorem isBoolSolution_algOntoPHP_iff (x : Fin m × Fin n → Bool) :
    IsBoolSolution (algOntoPHP m n R) x ↔
      IsBoolSolution (algPHP m n R) x ∧ ∀ j, (∑ i : Fin m, bitPoint x (i, j) : R) = 1 :=
  isBoolSolution_onto _ x

/-- Onto algebraic functional PHP additionally has all column sums equal to one in `R`. -/
theorem isBoolSolution_algOntoFPHP_iff (x : Fin m × Fin n → Bool) :
    IsBoolSolution (algOntoFPHP m n R) x ↔
      IsBoolSolution (algFPHP m n R) x ∧ ∀ j, (∑ i : Fin m, bitPoint x (i, j) : R) = 1 := by
  simpa only [algOntoFPHP, algFPHP_eq_append_boolAxioms] using
    isBoolSolution_onto (algFPHPConstraints m n R) x

end Cslib.Logic.PL.Algebraic
