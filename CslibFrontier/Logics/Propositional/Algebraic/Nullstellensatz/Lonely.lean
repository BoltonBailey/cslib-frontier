/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import Mathlib.Data.Sym.Card

import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.SupportEval
import CslibFrontier.Tactic.TotalDegree

/-!
# Algebraic `Lonely` principle on $K_{2m+1}$ and its tight Nullstellensatz degree

This module formalizes the polynomial encoding `lonelyPolys m R` of the **odd-graph matching
(`Lonely`)** contradiction on the complete graph $K_{2m+1}$ without self-loops over a commutative
ring `R` ([Beame, Cook, Edmonds, Impagliazzo and Pitassi, §§2–4][BeameEtAl1998]), and determines its
exact Nullstellensatz refutation degree.

The variables are the unordered non-diagonal pairs `LonelyVar m := {e : Sym2 (Fin (2 * m + 1)) //
¬ e.IsDiag}`, where `X e = 1` indicates that edge `e` belongs to a putative perfect matching of
$K_{2m+1}$. The polynomial system `lonelyPolys m R` consists of:
- **vertex axioms** `lonelyVertexPoly u := 1 - ∑ e ∈ incidentEdges m u, X e` for every vertex
  `u : Fin (2 * m + 1)` (degree `1` for `m ≥ 1`);
- **conflict (matching) axioms** `X e₁ * X e₂` for every pair of distinct edges `e₁ ≠ e₂` sharing
  an endpoint (degree `2`);
- **Boolean axioms** `boolAxiom e := X e ^ 2 - X e` for every edge `e : LonelyVar m`.

## Main definitions

- `Cslib.Logic.PL.Algebraic.LonelyVar`: non-loop edges of $K_{2m+1}$.
- `Cslib.Logic.PL.Algebraic.lonelyEdge`: the edge between two distinct vertices of `K_{2m+1}`.
- `Cslib.Logic.PL.Algebraic.incidentEdges`: the `2 * m` edges incident to a vertex `u`.
- `Cslib.Logic.PL.Algebraic.lonelyVertexPoly`, `Cslib.Logic.PL.Algebraic.lonelyConstraints`,
  `Cslib.Logic.PL.Algebraic.lonelyPolys`: the `Lonely` polynomial system.
- `Cslib.Logic.PL.Algebraic.IsMatching`, `Cslib.Logic.PL.Algebraic.coveredVerts`: partial matchings
  on $K_{2m+1}$ and their covered vertex sets.

## Main results

- `Cslib.Logic.PL.Algebraic.not_isBoolSolution_lonelyConstraints`: `lonelyConstraints m R` has no
  Boolean solution over any nontrivial commutative ring.
- `Cslib.Logic.PL.NS.refutableInDegree_lonelyPolys`: over every commutative ring `R`,
  `lonelyPolys m R` has a Nullstellensatz refutation of degree at most `m + 1`.
- `Cslib.Logic.PL.NS.refutableInDegree_lonelyPolys_iff`: for `1 ≤ m` and every commutative ring `R`
  with `((2 ^ m * m.factorial : ℕ) : R) ≠ 0` (in particular every `CharZero` ring such as `ℚ` or
  `ℤ`), `NS.RefutableInDegree (lonelyPolys m R) d ↔ m + 1 ≤ d` (in the Nullstellensatz degree
  framework of [BeameEtAl1998, §§2–4]).

## References

* [P. Beame, S. Cook, J. Edmonds, R. Impagliazzo, T. Pitassi, *The relative complexity of NP
  search problems*, J. Comput. Syst. Sci. 57(1), 3–19, §§2–4][BeameEtAl1998]
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial

namespace Algebraic

/-! ### Edge variables, matchings, and the `Lonely` polynomial system -/

/-- Non-loop edges of the complete graph $K_{2m+1}$. -/
abbrev LonelyVar (m : ℕ) : Type :=
  {e : Sym2 (Fin (2 * m + 1)) // ¬ e.IsDiag}

/-- The unordered edge `{u, v}` between distinct vertices `u ≠ v` of `Fin (2 * m + 1)`. -/
@[expose] def lonelyEdge {m : ℕ} (u v : Fin (2 * m + 1)) (h : u ≠ v) : LonelyVar m :=
  ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩

/-- The finite set of all non-loop edges incident to vertex `u` in $K_{2m+1}$. -/
@[expose] def incidentEdges (m : ℕ) (u : Fin (2 * m + 1)) : Finset (LonelyVar m) :=
  Finset.univ.filter fun e => u ∈ e.val

/-- A set of edges of $K_{2m+1}$ is a **matching** if no two distinct edges share a vertex. -/
@[expose] def IsMatching {m : ℕ} (S : Finset (LonelyVar m)) : Prop :=
  ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ u : Fin (2 * m + 1), u ∈ e₁.val → u ∈ e₂.val → e₁ = e₂

/-- The set of vertices of $K_{2m+1}$ incident to at least one edge in `S`. -/
@[expose] def coveredVerts {m : ℕ} (S : Finset (LonelyVar m)) : Finset (Fin (2 * m + 1)) :=
  Finset.univ.filter fun u => ∃ e ∈ S, u ∈ e.val

/-- The degree-`1` vertex axiom `1 - ∑ e ∈ incidentEdges m u, X e` asserting that vertex `u` is
covered by at least one edge (when combined with matching and Boolean axioms). -/
@[expose] noncomputable def lonelyVertexPoly {m : ℕ} {R : Type*} [CommRing R]
    (u : Fin (2 * m + 1)) : MvPolynomial (LonelyVar m) R :=
  1 - ∑ e ∈ incidentEdges m u, X e

/-- The list of vertex axioms for `lonelyPolys m R`. -/
@[expose] noncomputable def lonelyVertexPolys (m : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (LonelyVar m) R) :=
  (List.finRange (2 * m + 1)).map lonelyVertexPoly

/-- The list of matching conflict axioms `X e₁ * X e₂` for distinct edges sharing a vertex. -/
@[expose] noncomputable def lonelyConflictPolys (m : ℕ) (R : Type*) [CommSemiring R] :
    List (MvPolynomial (LonelyVar m) R) :=
  ((Finset.univ : Finset (LonelyVar m × LonelyVar m)).filter fun ⟨e₁, e₂⟩ =>
    e₁ ≠ e₂ ∧ ∃ u : Fin (2 * m + 1), u ∈ e₁.val ∧ u ∈ e₂.val).toList.map
    fun ⟨e₁, e₂⟩ => X e₁ * X e₂

/-- The non-Boolean constraints of `lonelyPolys m R`: vertex and matching-conflict axioms. -/
@[expose] noncomputable def lonelyConstraints (m : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (LonelyVar m) R) :=
  lonelyVertexPolys m R ++ lonelyConflictPolys m R

/-- The algebraic `Lonely` system on $K_{2m+1}$ over `R`: vertex, conflict, and Boolean axioms. -/
@[expose] noncomputable def lonelyPolys (m : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (LonelyVar m) R) :=
  lonelyConstraints m R ++ boolAxioms (LonelyVar m) R

/-! ### Membership, degree, and matching combinatorics -/

section Basic

variable {m : ℕ} {R : Type*} [CommRing R]

theorem mem_incidentEdges {u : Fin (2 * m + 1)} {e : LonelyVar m} :
    e ∈ incidentEdges m u ↔ u ∈ e.val := by
  simp [incidentEdges]

theorem mem_coveredVerts {S : Finset (LonelyVar m)} {u : Fin (2 * m + 1)} :
    u ∈ coveredVerts S ↔ ∃ e ∈ S, u ∈ e.val := by
  simp [coveredVerts]

theorem lonelyEdge_mem_incidentEdges {u v : Fin (2 * m + 1)} (h : u ≠ v) :
    lonelyEdge u v h ∈ incidentEdges m u := by
  simp [incidentEdges, lonelyEdge]

theorem lonelyEdge_comm {u v : Fin (2 * m + 1)} (h : u ≠ v) :
    lonelyEdge u v h = lonelyEdge v u h.symm :=
  Subtype.ext Sym2.eq_swap

theorem lonelyVertexPoly_mem_lonelyPolys (u : Fin (2 * m + 1)) :
    (lonelyVertexPoly u : MvPolynomial (LonelyVar m) R) ∈ lonelyPolys m R := by
  simp [lonelyPolys, lonelyConstraints, lonelyVertexPolys]

theorem lonelyConflict_mem_lonelyPolys {e₁ e₂ : LonelyVar m} (hne : e₁ ≠ e₂)
    {u : Fin (2 * m + 1)} (h₁ : u ∈ e₁.val) (h₂ : u ∈ e₂.val) :
    (X e₁ * X e₂ : MvPolynomial (LonelyVar m) R) ∈ lonelyPolys m R := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  exact List.mem_map.mpr ⟨(e₁, e₂), Finset.mem_toList.mpr (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hne, u, h₁, h₂⟩), rfl⟩

theorem boolAxiom_mem_lonelyPolys (e : LonelyVar m) :
    (boolAxiom e : MvPolynomial (LonelyVar m) R) ∈ lonelyPolys m R :=
  List.mem_append_right _ (boolAxiom_mem_boolAxioms e)

private theorem mem_lonelyConstraints {p : MvPolynomial (LonelyVar m) R} :
    p ∈ lonelyConstraints m R ↔
      (∃ u : Fin (2 * m + 1), lonelyVertexPoly u = p) ∨
      (∃ e₁ e₂ : LonelyVar m, e₁ ≠ e₂ ∧ (∃ u, u ∈ e₁.val ∧ u ∈ e₂.val) ∧ X e₁ * X e₂ = p) := by
  simp only [lonelyConstraints, lonelyVertexPolys, lonelyConflictPolys, List.mem_append,
    List.mem_map, List.mem_finRange, true_and, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, Prod.exists, and_assoc]

/-- Every vertex axiom of `lonelyPolys m R` has total degree at most `1`. -/
theorem totalDegree_lonelyVertexPoly_le (u : Fin (2 * m + 1)) :
    (lonelyVertexPoly u : MvPolynomial (LonelyVar m) R).totalDegree ≤ 1 := by
  total_degree [lonelyVertexPoly]

/-- Over any nontrivial commutative ring, when `1 ≤ m` every vertex axiom has total degree `1`. -/
private theorem totalDegree_lonelyVertexPoly_eq_one [Nontrivial R] (hm : 1 ≤ m)
    (u : Fin (2 * m + 1)) :
    (lonelyVertexPoly u : MvPolynomial (LonelyVar m) R).totalDegree = 1 := by
  obtain ⟨v, hvu⟩ := Fintype.exists_ne_of_one_lt_card (by simp; omega) u
  exact totalDegree_sumEqOnePoly_eq_one (s := incidentEdges m u) (v := id)
    ⟨lonelyEdge u v hvu.symm, lonelyEdge_mem_incidentEdges hvu.symm⟩ Function.injective_id.injOn

private theorem isMatching_empty : IsMatching (∅ : Finset (LonelyVar m)) :=
  fun _ h => absurd h (Finset.notMem_empty _)

private theorem isMatching_mono {S T : Finset (LonelyVar m)} (hT : IsMatching T) (hST : S ⊆ T) :
    IsMatching S :=
  fun e₁ h₁ e₂ h₂ u hu₁ hu₂ => hT e₁ (hST h₁) e₂ (hST h₂) u hu₁ hu₂

/-- A matching `S` on $K_{2m+1}$ covers exactly `2 * S.card` vertices. -/
theorem card_coveredVerts_of_isMatching {S : Finset (LonelyVar m)} (hS : IsMatching S) :
    (coveredVerts S).card = 2 * S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coveredVerts]
  | insert e S heS ih =>
    have hS' := isMatching_mono hS (Finset.subset_insert _ _)
    obtain ⟨u, v, heuv⟩ : ∃ u v, e.val = s(u, v) := ⟨e.val.out.1, e.val.out.2, (Quot.out_eq _).symm⟩
    have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (heuv ▸ e.property)
    have hnot {w} (hw : w ∈ e.val) : w ∉ coveredVerts S := fun h => by
      obtain ⟨e', he', hwe'⟩ := mem_coveredVerts.mp h
      exact heS
        (hS e (Finset.mem_insert_self _ _) e' (Finset.mem_insert_of_mem he') w hw hwe' ▸ he')
    have hcov : coveredVerts (insert e S) = insert u (insert v (coveredVerts S)) := by
      ext w
      simp only [mem_coveredVerts, Finset.mem_insert, exists_eq_or_imp, heuv, Sym2.mem_iff]
      tauto
    rw [hcov,
      Finset.card_insert_of_notMem (by simp [huv, hnot (heuv ▸ Sym2.mem_mk_left u v)]),
      Finset.card_insert_of_notMem (hnot (heuv ▸ Sym2.mem_mk_right u v)),
      Finset.card_insert_of_notMem heS, ih hS']
    omega

/-- Every matching on $K_{2m+1}$ has size at most `m`. -/
theorem card_le_of_isMatching {S : Finset (LonelyVar m)} (hS : IsMatching S) : S.card ≤ m := by
  have := (card_coveredVerts_of_isMatching hS).symm.trans_le
    ((Finset.card_le_univ (coveredVerts S)).trans_eq (Fintype.card_fin _))
  omega

/-- Every matching on $K_{2m+1}$ leaves at least one vertex uncovered. -/
theorem exists_notMem_coveredVerts_of_isMatching {S : Finset (LonelyVar m)} (hS : IsMatching S) :
    ∃ u : Fin (2 * m + 1), u ∉ coveredVerts S := by
  by_contra! hall
  have := card_coveredVerts_of_isMatching hS
  rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ, Fintype.card_fin] at this
  omega

/-- Inserting an edge `e` incident to an uncovered vertex `u` extends a matching `S` if and only
if the other endpoint of `e` is also uncovered by `S`. -/
theorem isMatching_insert_iff {S : Finset (LonelyVar m)} (hS : IsMatching S)
    {u : Fin (2 * m + 1)} (hu : u ∉ coveredVerts S) {e : LonelyVar m} (heu : u ∈ e.val) :
    IsMatching (insert e S) ↔ heu.other ∉ coveredVerts S := by
  refine ⟨fun hins hcov => ?_, fun hnot e₁ h₁ e₂ h₂ w hw₁ hw₂ => ?_⟩
  · obtain ⟨e', he', hv'⟩ := mem_coveredVerts.mp hcov
    exact hu (mem_coveredVerts.mpr ⟨e', he',
      hins e (Finset.mem_insert_self _ _) e' (Finset.mem_insert_of_mem he')
        heu.other (Sym2.other_mem heu) hv' ▸ heu⟩)
  · have hmem {e'} (he' : e' ∈ S) (hw₁ : w ∈ e.val) (hw₂ : w ∈ e'.val) : False := by
      rcases Sym2.mem_iff.mp ((Sym2.other_spec heu).symm ▸ hw₁) with rfl | rfl
      · exact hu (mem_coveredVerts.mpr ⟨e', he', hw₂⟩)
      · exact hnot (mem_coveredVerts.mpr ⟨e', he', hw₂⟩)
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · rfl
    · exact (hmem h₂' hw₁ hw₂).elim
    · exact (hmem h₁' hw₂ hw₁).elim
    · exact hS e₁ h₁' e₂ h₂' w hw₁ hw₂

/-- Over any nontrivial commutative ring `R`, `lonelyConstraints m R` has no Boolean solution. -/
theorem not_isBoolSolution_lonelyConstraints [Nontrivial R] (x : LonelyVar m → Bool) :
    ¬ IsBoolSolution (lonelyConstraints m R) x := by
  classical
  intro hx
  let S : Finset (LonelyVar m) := Finset.univ.filter fun e => x e = true
  have hS : IsMatching S := fun e₁ h₁ e₂ h₂ u hu₁ hu₂ => by
    by_contra hne
    have hev := hx _ (mem_lonelyConstraints.mpr (Or.inr ⟨e₁, e₂, hne, ⟨u, hu₁, hu₂⟩, rfl⟩))
    simp only [map_mul, eval_X, Cslib.BitString.bitPoint, (Finset.mem_filter.mp h₁).2,
      (Finset.mem_filter.mp h₂).2, Cslib.BitString.bitVal_true, one_mul] at hev
    exact one_ne_zero hev
  obtain ⟨u, hu⟩ := exists_notMem_coveredVerts_of_isMatching hS
  have hev := hx _ (mem_lonelyConstraints.mpr (Or.inl ⟨u, rfl⟩))
  simp only [lonelyVertexPoly, map_sub, map_one, map_sum, eval_X] at hev
  rw [Finset.sum_eq_zero fun e he => ?_, sub_zero] at hev
  · exact one_ne_zero hev
  · have hfalse : x e = false := Bool.eq_false_iff.mpr fun hxe =>
      hu (mem_coveredVerts.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxe⟩,
        mem_incidentEdges.mp he⟩)
    simp [Cslib.BitString.bitPoint, hfalse]

end Basic

end Algebraic

/-! ### 1. Sharp `m + 1` Nullstellensatz degree lower bound -/

section NSLowerBound

open Algebraic

variable {m : ℕ} {R : Type*} [CommRing R]

open Classical in
private noncomputable def lonelyMatchWeight (m : ℕ) (R : Type*) [Semiring R]
    (S : Finset (LonelyVar m)) : R :=
  if IsMatching S then ((2 ^ (m - S.card) * (m - S.card).factorial : ℕ) : R) else 0

private theorem card_extEdges_eq_card_freeVerts (u : Fin (2 * m + 1))
    {M : Finset (LonelyVar m)} [DecidablePred fun e => IsMatching (insert e M)]
    (hM : IsMatching M) (hu : u ∉ coveredVerts M) :
    ((incidentEdges m u).filter fun e => IsMatching (insert e M)).card =
      ((Finset.univ \ coveredVerts M).erase u).card := by
  refine Finset.card_bij
    (fun e he => (mem_incidentEdges.mp (Finset.mem_filter.mp he).1).other)
    (fun e he => ?_) (fun e₁ h₁ e₂ h₂ heq => ?_) (fun v hv => ?_)
  · have heinc := mem_incidentEdges.mp (Finset.mem_filter.mp he).1
    exact Finset.mem_erase.mpr ⟨Sym2.other_ne e.property heinc, Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ _, (isMatching_insert_iff hM hu heinc).mp (Finset.mem_filter.mp he).2⟩⟩
  · exact Subtype.ext <| by
      rw [← Sym2.other_spec (mem_incidentEdges.mp (Finset.mem_filter.mp h₁).1),
        ← Sym2.other_spec (mem_incidentEdges.mp (Finset.mem_filter.mp h₂).1), heq]
  · have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    have hother : (mem_incidentEdges.mp (lonelyEdge_mem_incidentEdges hvu.symm)).other = v :=
      Sym2.congr_right.mp (Sym2.other_spec _)
    exact ⟨lonelyEdge u v hvu.symm, Finset.mem_filter.mpr ⟨lonelyEdge_mem_incidentEdges hvu.symm,
      (isMatching_insert_iff hM hu _).mpr
        (hother.symm ▸ (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2)⟩, hother⟩

private theorem lonelyMatchWeight_balance {R : Type*} [CommSemiring R]
    (u : Fin (2 * m + 1)) {S : Finset (LonelyVar m)} (hcard_lt : S.card < m) :
    lonelyMatchWeight m R S =
      ∑ e ∈ incidentEdges m u, lonelyMatchWeight m R (insert e S) := by
  classical
  by_cases hM : IsMatching S
  · by_cases hu : u ∈ coveredVerts S
    · obtain ⟨e₀, he₀, hue₀⟩ := mem_coveredVerts.mp hu
      symm
      refine (Finset.sum_eq_single e₀ (fun e he hne => ?_)
        (fun hnot => absurd (mem_incidentEdges.mpr hue₀) hnot)).trans
        (by rw [Finset.insert_eq_of_mem he₀])
      rw [lonelyMatchWeight]
      exact ite_eq_right fun hm => hne (hm e (Finset.mem_insert_self _ _) e₀
        (Finset.mem_insert_of_mem he₀) u (mem_incidentEdges.mp he) hue₀)
    · have hcard_free : ((Finset.univ \ coveredVerts S).erase u).card = 2 * (m - S.card) := by
        rw [Finset.card_erase_of_mem (by simp [hu]), Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin, card_coveredVerts_of_isMatching hM]
        omega
      have hsum : ∑ e ∈ incidentEdges m u, lonelyMatchWeight m R (insert e S) =
          ∑ _e ∈ (incidentEdges m u).filter fun e => IsMatching (insert e S),
            ((2 ^ (m - (S.card + 1)) * (m - (S.card + 1)).factorial : ℕ) : R) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun e he => ?_
        have hnotmem : e ∉ S := fun hmem =>
          hu (mem_coveredVerts.mpr ⟨e, hmem, mem_incidentEdges.mp he⟩)
        simp only [lonelyMatchWeight, Finset.card_insert_of_notMem hnotmem]
      rw [hsum, Finset.sum_const, nsmul_eq_mul, card_extEdges_eq_card_freeVerts u hM hu,
        hcard_free, lonelyMatchWeight, ite_eq_left hM, ← Nat.cast_mul]
      congr 1
      set r := m - (S.card + 1)
      rw [show m - S.card = r + 1 by omega, pow_succ', Nat.factorial_succ]
      ring
  · rw [lonelyMatchWeight, ite_eq_right hM]
    exact (Finset.sum_eq_zero fun e _ => by
      rw [lonelyMatchWeight,
        ite_eq_right fun hm => hM (isMatching_mono hm (Finset.subset_insert _ _))]).symm

private theorem not_refutableInDegree_lonelyPolys (hm : 1 ≤ m)
    (hfac : ((2 ^ m * m.factorial : ℕ) : R) ≠ 0) :
    ¬ NS.RefutableInDegree (lonelyPolys m R) m := by
  have : Nontrivial R := ⟨⟨((2 ^ m * m.factorial : ℕ) : R), 0, hfac⟩⟩
  rintro ⟨P, hP, hdeg⟩
  rw [NS.degree_le_iff] at hdeg
  have hzero : NS.supportEval (lonelyMatchWeight m R) 1 = 0 := by
    rw [← hP, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hPk : P k = 0
    · rw [hPk, mul_zero, map_zero]
    · have hk_deg := hdeg k hPk
      rcases List.mem_append.mp (List.get_mem (lonelyPolys m R) k) with hc | hb
      · rcases mem_lonelyConstraints.mp hc with ⟨u, hu⟩ | ⟨e₁, e₂, hne, ⟨u, h₁, h₂⟩, hcf⟩
        · rw [← hu] at hk_deg ⊢
          rw [totalDegree_lonelyVertexPoly_eq_one hm u] at hk_deg
          exact NS.supportEval_sumEqOnePoly_mul_eq_zero (s := incidentEdges m u) (v := id)
            (fun _ hlt => lonelyMatchWeight_balance u hlt) (by omega)
        · rw [← hcf]
          exact NS.supportEval_X_mul_X_mul_eq_zero (fun S hS₁ hS₂ => by
            rw [lonelyMatchWeight]
            exact ite_eq_right fun hm => hne (hm e₁ hS₁ e₂ hS₂ u h₁ h₂)) (P k)
      · obtain ⟨e, he⟩ := mem_boolAxioms.mp hb
        rw [← he]
        exact NS.supportEval_boolAxiom_mul _ e (P k)
  rw [NS.supportEval_one, lonelyMatchWeight, ite_eq_left isMatching_empty, Finset.card_empty,
    Nat.sub_zero] at hzero
  exact hfac hzero

end NSLowerBound

/-! ### 2. Matching `m + 1` Nullstellensatz degree upper bound over every commutative ring -/

section NSUpperBound

open Algebraic

variable {m : ℕ} {R : Type*} [CommRing R]

private theorem exists_ns_proof_matching_prod :
    ∀ (r : ℕ) (M : Finset (LonelyVar m)), IsMatching M → m - M.card = r →
      ∃ P, NS.IsProof (lonelyPolys m R) P (∏ e ∈ M, X e) ∧
        NS.degree (lonelyPolys m R) P ≤ m + 1 := by
  classical
  have hsingle {f : MvPolynomial (LonelyVar m) R} (g : MvPolynomial (LonelyVar m) R)
      (hf : f ∈ lonelyPolys m R) (hd : f.totalDegree + g.totalDegree ≤ m + 1) :
      ∃ P, NS.IsProof (lonelyPolys m R) P (f * g) ∧ NS.degree (lonelyPolys m R) P ≤ m + 1 :=
    let ⟨i, hi⟩ := List.get_of_mem hf
    ⟨Pi.single i g, hi ▸ NS.IsProof.single_mul _ i g,
      (NS.degree_single_le _ i g).trans (hi ▸ hd)⟩
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro M hM hr
    obtain ⟨u, hu⟩ := exists_notMem_coveredVerts_of_isMatching hM
    set Mprod : MvPolynomial (LonelyVar m) R := ∏ e ∈ M, X e
    have hid : Mprod = lonelyVertexPoly u * Mprod +
        ∑ e ∈ incidentEdges m u, X e * Mprod := by
      rw [lonelyVertexPoly, sub_mul, one_mul, Finset.sum_mul, sub_add_cancel]
    obtain ⟨P₁, hP₁, hd₁⟩ := hsingle Mprod (lonelyVertexPoly_mem_lonelyPolys u) (by
      have := totalDegree_lonelyVertexPoly_le (m := m) (R := R) u
      have : Mprod.totalDegree ≤ M.card := by total_degree
      have := card_le_of_isMatching hM
      omega)
    have h2_each : ∀ e : incidentEdges m u,
        ∃ P, NS.IsProof (lonelyPolys m R) P (X e.val * Mprod) ∧
          NS.degree (lonelyPolys m R) P ≤ m + 1 := by
      rintro ⟨e, he⟩
      have heu := mem_incidentEdges.mp he
      have hnotmem : e ∉ M := fun hm => hu (mem_coveredVerts.mpr ⟨e, hm, heu⟩)
      by_cases hins : IsMatching (insert e M)
      · have hle_ins := card_le_of_isMatching hins
        have hlt : m - (insert e M).card < r := by
          rw [Finset.card_insert_of_notMem hnotmem] at hle_ins ⊢
          omega
        obtain ⟨P, hP, hPd⟩ := ih (m - (insert e M).card) hlt (insert e M) hins rfl
        exact ⟨P, by simpa [Mprod, Finset.prod_insert hnotmem] using hP, hPd⟩
      · obtain ⟨e₀, he₀, hv₀⟩ := mem_coveredVerts.mp
          (by_contra fun hnot => hins ((isMatching_insert_iff hM hu heu).mpr hnot))
        have hne : e ≠ e₀ := fun heq => hu (mem_coveredVerts.mpr ⟨e₀, he₀, heq ▸ heu⟩)
        have hfac : X e * Mprod = (X e * X e₀) * ∏ e' ∈ M.erase e₀, X e' := by
          dsimp only [Mprod]
          rw [← Finset.mul_prod_erase M (fun e' => (X e' : MvPolynomial (LonelyVar m) R)) he₀,
            mul_assoc]
        obtain ⟨P, hP, hPd⟩ := hsingle (∏ e' ∈ M.erase e₀, X e')
          (lonelyConflict_mem_lonelyPolys hne (Sym2.other_mem heu) hv₀) (by
            have := Finset.card_erase_add_one he₀
            have := card_le_of_isMatching hM
            have : (X e * X e₀ : MvPolynomial (LonelyVar m) R).totalDegree ≤ 2 := by total_degree
            have : (∏ e' ∈ M.erase e₀, (X e' : MvPolynomial (LonelyVar m) R)).totalDegree ≤
                (M.erase e₀).card := by total_degree
            omega)
        exact ⟨P, hfac.symm ▸ hP, hPd⟩
    choose P₂ hP₂ hPd₂ using h2_each
    refine ⟨fun i => P₁ i + ∑ e ∈ (incidentEdges m u).attach, P₂ e i, ?_,
      (NS.degree_add_le _ _ _).trans (max_le hd₁
        (NS.degree_sum_le (lonelyPolys m R) (incidentEdges m u).attach P₂ fun e _ => hPd₂ e))⟩
    rw [hid]
    exact hP₁.add <| (NS.IsProof.sum (incidentEdges m u).attach fun e _ => hP₂ e).trans
      (Finset.sum_attach (incidentEdges m u) fun e => X e * Mprod)

/-- **Degree `m + 1` Nullstellensatz upper bound for `Lonely`** over every commutative ring `R`:
`lonelyPolys m R` has a Nullstellensatz refutation of degree at most `m + 1`. -/
theorem NS.refutableInDegree_lonelyPolys (m : ℕ) (R : Type*) [CommRing R] :
    NS.RefutableInDegree (lonelyPolys m R) (m + 1) := by
  obtain ⟨P, hP, hPd⟩ := exists_ns_proof_matching_prod (m := m) (R := R) m ∅ isMatching_empty
    (by simp)
  exact ⟨P, by simpa using hP, hPd⟩

/-- **Exact tight Nullstellensatz degree characterization of `Lonely_{2m+1}`** (in the
Nullstellensatz degree framework of [BeameEtAl1998, §§2–4]): for `1 ≤ m` and every commutative ring
`R` in which `((2 ^ m * m.factorial : ℕ) : R) ≠ 0` (in particular every `CharZero` ring such as `ℚ`
or `ℤ`), `lonelyPolys m R` has a Nullstellensatz refutation of degree at most `d` if and only if
`m + 1 ≤ d`. -/
theorem NS.refutableInDegree_lonelyPolys_iff {m d : ℕ} {R : Type*} [CommRing R] (hm : 1 ≤ m)
    (hfac : ((2 ^ m * m.factorial : ℕ) : R) ≠ 0) :
    NS.RefutableInDegree (lonelyPolys m R) d ↔ m + 1 ≤ d :=
  ⟨fun href => by_contra fun hlt =>
      not_refutableInDegree_lonelyPolys hm hfac (href.mono (List.Subset.refl _) (by omega)),
    fun hle => (NS.refutableInDegree_lonelyPolys m R).mono (List.Subset.refl _) hle⟩

end NSUpperBound

end Cslib.Logic.PL
