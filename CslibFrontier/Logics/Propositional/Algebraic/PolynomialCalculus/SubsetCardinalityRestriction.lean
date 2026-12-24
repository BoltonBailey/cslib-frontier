/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.DropMatching
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Proof
public import CslibFrontier.Logics.Propositional.Pigeonhole.Graph
public import CslibFrontier.Logics.Propositional.SubsetCardinality
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.Restriction
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree

/-!
# Restricting subset cardinality formulas to graph pigeonhole formulas

The first step of the proof of Theorem 5.7 of Mikša and Nordström [MiksaNordstrom2024]: let `G` be
a `4`-regular bipartite graph on `n + n` vertices with a perfect matching `M`, and let `G'` be `G`
with one more edge `(u₀, v₀)`. Setting the edges of `M` and the new edge to true, and the other
edges at `v₀` to false (`Cslib.Logic.PL.PC.restSubst`), turns the subset cardinality formula
`SC(G')` into the graph pigeonhole formula `PHP(H)` of the graph `H` left after removing the
matching and the edges at `v₀` (`Cslib.Bipartite.dropMatching`):

* a clause of a left vertex becomes `0` if it contains an edge that is set to true, and otherwise
  the pigeon clause of the three remaining holes of that vertex;
* a clause of a right vertex `v ≠ v₀` becomes `0`, a hole clause of `v` or a weakening of one, and a
  clause of `v₀` becomes `0`;
* the Boolean axioms map to Boolean axioms or to `0`.

So a polynomial calculus refutation of `SC(G')` of degree `d ≥ 3` gives one of `PHP(H)` of the same
degree. The substituted polynomials have degree at most one, so the substitution does not raise the
degree (`Cslib.Logic.PL.PC.RefutableInDegree.aeval_of_totalDegree_le_one`).

## Main results

* `Cslib.Logic.PL.PC.refutableInDegree_dropMatching`: a refutation of `SC(G')` of degree `d ≥ 3`
  restricts to a refutation of `PHP(H)` of degree `d`.

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 5, proof of Theorem 5.7
-/

public section

namespace Cslib.Logic.PL.PC

open Finset MvPolynomial Cslib.BitString Cslib.Bipartite Cslib.Logic.PL.CNF
open Cslib.Logic.PL.Algebraic

variable {m n : ℕ} {𝕜 : Type*}

section ClausePolys

variable [CommRing 𝕜] {τ : Type*} {G : Fin m → Fin n → Bool}

private theorem aeval_toBoolPoly_edgeClause
    (g : {e : Fin m × Fin n // G e.1 e.2 = true} → MvPolynomial τ 𝕜) (l : List (Fin m × Fin n)) :
    aeval g ((edgeClause G l).toBoolPoly 𝕜) =
      (l.map fun e => if h : G e.1 e.2 = true then 1 - g ⟨e, h⟩ else 1).prod := by
  induction l with
  | nil => simp [edgeClause]
  | cons e l ih =>
    by_cases h : G e.1 e.2 = true
    · have hcons : edgeClause G (e :: l) = (⟨e, h⟩, true) :: edgeClause G l := by
        simp [edgeClause, h]
      simp [hcons, ih, h, Literal.truthPoly]
    · have hcons : edgeClause G (e :: l) = edgeClause G l := by simp [edgeClause, h]
      simp [hcons, ih, h]

private theorem aeval_toBoolPoly_negativeEdgeClause
    (g : {e : Fin m × Fin n // G e.1 e.2 = true} → MvPolynomial τ 𝕜) (l : List (Fin m × Fin n)) :
    aeval g ((negativeEdgeClause G l).toBoolPoly 𝕜) =
      (l.map fun e => if h : G e.1 e.2 = true then g ⟨e, h⟩ else 1).prod := by
  induction l with
  | nil => simp [negativeEdgeClause]
  | cons e l ih =>
    by_cases h : G e.1 e.2 = true
    · have hcons : negativeEdgeClause G (e :: l) = (⟨e, h⟩, false) :: negativeEdgeClause G l := by
        simp [negativeEdgeClause, h]
      simp [hcons, ih, h, Literal.truthPoly]
    · have hcons : negativeEdgeClause G (e :: l) = negativeEdgeClause G l := by
        simp [negativeEdgeClause, h]
      simp [hcons, ih, h]

end ClausePolys

section Restriction

variable [Field 𝕜] {G : Fin n → Fin n → Bool} {M : Fin n → Fin n} {u₀ v₀ : Fin n}

variable (G M u₀ v₀ 𝕜) in
/-- The restriction: the matching edges and the new edge are true, the other edges at `v₀` are
false, and the edges of the remaining graph stay variables. -/
private noncomputable def restSubst
    (e : {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true}) :
    MvPolynomial {e : Fin n × Fin n // dropMatching G M v₀ e.1 e.2 = true} 𝕜 :=
  if h : dropMatching G M v₀ e.val.1 e.val.2 = true then X ⟨e.val, h⟩
  else if e.val.2 = M e.val.1 ∨ e.val = (u₀, v₀) then 1 else 0

private theorem totalDegree_restSubst_le
    (e : {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true}) :
    (restSubst 𝕜 G M u₀ v₀ e).totalDegree ≤ 1 := by
  rw [restSubst]
  split_ifs <;> simp [totalDegree_X]

/-- The edges of the remaining graph stay variables. -/
private theorem restSubst_of_dropMatching {u v : Fin n} (h' : addEdge G u₀ v₀ u v = true)
    (h : dropMatching G M v₀ u v = true) :
    restSubst 𝕜 G M u₀ v₀ ⟨(u, v), h'⟩ = X ⟨(u, v), h⟩ := by
  rw [restSubst, dite_eq_left h]

/-- The matching edges and the new edge are set to true. -/
private theorem restSubst_eq_one {u v : Fin n} (h' : addEdge G u₀ v₀ u v = true)
    (hc : v = M u ∨ (u, v) = (u₀, v₀)) :
    restSubst 𝕜 G M u₀ v₀ ⟨(u, v), h'⟩ = 1 := by
  have h : ¬ dropMatching G M v₀ u v = true := fun h =>
    hc.elim (fun h1 => (dropMatching_eq_true.1 h).2.1 h1)
      fun h1 => (dropMatching_eq_true.1 h).2.2 (congrArg Prod.snd h1)
  rw [restSubst, dite_eq_right h, ite_eq_left hc]

/-- The other edges that leave the graph are set to false. -/
private theorem restSubst_eq_zero {u v : Fin n} (h' : addEdge G u₀ v₀ u v = true)
    (h : ¬ dropMatching G M v₀ u v = true) (hc : ¬ (v = M u ∨ (u, v) = (u₀, v₀))) :
    restSubst 𝕜 G M u₀ v₀ ⟨(u, v), h'⟩ = 0 := by
  rw [restSubst, dite_eq_right h, ite_eq_right hc]

/-- A Boolean axiom of `SC(G')` becomes the Boolean axiom of the remaining variable or `0`. -/
private theorem aeval_restSubst_boolAxiom_mem_derivable {d : ℕ} (hd : 2 ≤ d)
    (e : {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true}) :
    aeval (restSubst 𝕜 G M u₀ v₀) (boolAxiom e : MvPolynomial _ 𝕜) ∈
      derivable ((graphPigeonhole (dropMatching G M v₀)).toBoolPolys 𝕜 ++
        boolAxioms {e : Fin n × Fin n // dropMatching G M v₀ e.1 e.2 = true} 𝕜) d := by
  classical
  set H := dropMatching G M v₀ with hHdef
  have hmap : aeval (restSubst 𝕜 G M u₀ v₀) (boolAxiom e : MvPolynomial _ 𝕜) =
      restSubst 𝕜 G M u₀ v₀ e ^ 2 - restSubst 𝕜 G M u₀ v₀ e := by
    simp [boolAxiom]
  rw [hmap, restSubst]
  split_ifs with h1 h2
  · refine mem_derivable_of_mem (List.mem_append_right _
      (boolAxiom_mem_boolAxioms (⟨e.val, h1⟩ :
        {e : Fin n × Fin n // H e.1 e.2 = true}))) ?_
    total_degree
  · simp
  · simp

/-- A clause of a left vertex of `SC(G')` becomes `0` or the pigeon clause of the remaining
holes of that vertex. -/
private theorem aeval_restSubst_leftClause_mem_derivable
    (hleft : ∀ u, #{v | G u v = true} = 4) (hM : ∀ u, G u (M u) = true)
    (h₀ : G u₀ v₀ = false) {d : ℕ} (hd : 3 ≤ d) {u : Fin n} {S : List (Fin n)}
    (hS : S.Sublist (leftNeighbors (addEdge G u₀ v₀) u))
    (hlen : S.length = (leftNeighbors (addEdge G u₀ v₀) u).length / 2 + 1) :
    aeval (restSubst 𝕜 G M u₀ v₀)
        ((edgeClause (addEdge G u₀ v₀) (S.map fun v => (u, v))).toBoolPoly 𝕜) ∈
      derivable ((graphPigeonhole (dropMatching G M v₀)).toBoolPolys 𝕜 ++
        boolAxioms {e : Fin n × Fin n // dropMatching G M v₀ e.1 e.2 = true} 𝕜) d := by
  classical
  set H := dropMatching G M v₀ with hHdef
  have hS3 : S.length = 3 := by
    rw [hlen, length_leftNeighbors, card_addEdge_left h₀, hleft]
    split_ifs <;> rfl
  have hSnodup : S.Nodup := (nodup_leftNeighbors u).sublist hS
  have hSmem : ∀ v ∈ S, addEdge G u₀ v₀ u v = true := fun v hv =>
    mem_leftNeighbors.1 (hS.subset hv)
  set F : Fin n → MvPolynomial {e : Fin n × Fin n // H e.1 e.2 = true} 𝕜 := fun v =>
    if h : addEdge G u₀ v₀ u v = true then 1 - restSubst 𝕜 G M u₀ v₀ ⟨(u, v), h⟩ else 1 with hF
  have hval : aeval (restSubst 𝕜 G M u₀ v₀)
      ((edgeClause (addEdge G u₀ v₀) (S.map fun v => (u, v))).toBoolPoly 𝕜) = (S.map F).prod := by
    rw [aeval_toBoolPoly_edgeClause, List.map_map]
    rfl
  rw [hval]
  by_cases hex : ∃ v ∈ S, v = M u ∨ u = u₀ ∧ v = v₀
  · obtain ⟨v, hv, hv'⟩ := hex
    have hFv : F v = 0 := by
      rw [hF]
      simp only [hSmem v hv, ↓reduceDIte]
      rw [restSubst_eq_one _ (hv'.imp_right fun h => by simp [h.1, h.2]), sub_self]
    rw [List.prod_eq_zero (List.mem_map.2 ⟨v, hv, hFv⟩)]
    exact zero_mem _
  · simp only [not_exists, not_and, not_or] at hex
    set N := (univ.filter fun v => G u v = true).erase (M u) with hN
    have hNcard : #N = 3 := by
      rw [hN, card_erase_of_mem (by simp [hM]), hleft]
    have hSN : S.toFinset = N := by
      refine eq_of_subset_of_card_le (fun v hv => ?_)
        (by rw [List.toFinset_card_of_nodup hSnodup, hNcard, hS3])
      have hv' := List.mem_toFinset.1 hv
      refine mem_erase.2 ⟨(hex v hv').1, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      rcases addEdge_eq_true.1 (hSmem v hv') with h | ⟨h1, h2⟩
      · exact h
      · exact absurd h2 ((hex v hv').2 h1)
    set P : Fin n → MvPolynomial {e : Fin n × Fin n // H e.1 e.2 = true} 𝕜 := fun v =>
      if h : H u v = true then 1 - X ⟨(u, v), h⟩ else 1 with hP
    have hFP : ∀ v ∈ N, F v = P v := by
      intro v hv
      obtain ⟨hvM, hvG⟩ := mem_erase.1 hv
      rw [mem_filter] at hvG
      have hG' : addEdge G u₀ v₀ u v = true := addEdge_eq_true.2 (.inl hvG.2)
      simp only [hF, hP, hG', ↓reduceDIte]
      by_cases hHv : H u v = true
      · rw [dite_eq_left hHv, restSubst_of_dropMatching hG' hHv]
      · rw [dite_eq_right hHv, restSubst_eq_zero hG' hHv, sub_zero]
        rintro (h | h)
        · exact hvM h
        · simp only [Prod.mk.injEq] at h
          rw [h.1, h.2, h₀] at hvG
          exact Bool.false_ne_true hvG.2
    have hprod : (S.map F).prod = ∏ v ∈ N, P v := by
      rw [← List.prod_toFinset F hSnodup, hSN]
      exact prod_congr rfl hFP
    have hNP : ∏ v ∈ N, P v = ∏ v, P v := by
      refine prod_subset (subset_univ _) fun v _ hv => ?_
      refine dite_eq_right fun hHv => hv ?_
      rw [hHdef, dropMatching_eq_true] at hHv
      exact mem_erase.2 ⟨hHv.2.1, mem_filter.2 ⟨mem_univ _, hHv.1⟩⟩
    have hclause : (graphPigeonClause H u).toBoolPoly 𝕜 = ∏ v, P v := by
      have := aeval_toBoolPoly_edgeClause (𝕜 := 𝕜) (G := H) X
        ((List.finRange n).map fun v => (u, v))
      rw [aeval_X_left_apply, List.map_map] at this
      rw [graphPigeonClause, this, Fin.prod_univ_def]
      rfl
    rw [hprod, hNP]
    refine mem_derivable_of_mem (List.mem_append_left _ (List.mem_map.2
      ⟨_, mem_graphPigeonhole.2 (.inl ⟨u, rfl⟩), hclause⟩)) ?_
    rw [← hNP]
    refine (totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul N _ 1 fun v _ => ?_).trans
      (by rw [hNcard]; simpa using hd))
    rw [hP]
    dsimp only
    split_ifs <;> total_degree

/-- At `v₀` only the new edge and the edge of the matching stay true, so among three left
vertices adjacent to `v₀` in `G'` one has its edge to `v₀` mapped to `0`. -/
private theorem exists_restSubst_eq_zero (hMinj : Function.Injective M) {T : Finset (Fin n)}
    (hT : 3 ≤ #T) (hTmem : ∀ u ∈ T, addEdge G u₀ v₀ u v₀ = true) :
    ∃ u ∈ T, ∃ h : addEdge G u₀ v₀ u v₀ = true, restSubst 𝕜 G M u₀ v₀ ⟨(u, v₀), h⟩ = 0 := by
  classical
  have hsmall : #(insert u₀ (univ.filter fun u => M u = v₀)) < #T := by
    have h1 : #(univ.filter fun u => M u = v₀) ≤ 1 :=
      card_le_one.2 fun a ha b hb => hMinj ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
    exact (card_insert_le _ _).trans_lt (by omega)
  obtain ⟨u, hu, hu'⟩ := exists_mem_notMem_of_card_lt_card hsmall
  rw [mem_insert, mem_filter, not_or] at hu'
  refine ⟨u, hu, hTmem u hu, restSubst_eq_zero _ (fun h => (dropMatching_eq_true.1 h).2.2 rfl) ?_⟩
  rintro (h | h)
  · exact hu'.2 ⟨mem_univ _, h.symm⟩
  · exact hu'.1 (congrArg Prod.fst h)

/-- A clause of a right vertex of `SC(G')` becomes `0`, a hole clause or a weakening of one. -/
private theorem aeval_restSubst_rightClause_mem_derivable
    (hright : ∀ v, #{u | G u v = true} = 4) (hMinj : Function.Injective M)
    (h₀ : G u₀ v₀ = false) {d : ℕ} (hd : 3 ≤ d) {v : Fin n} {T : List (Fin n)}
    (hT : T.Sublist (rightNeighbors (addEdge G u₀ v₀) v))
    (hlen : T.length = (rightNeighbors (addEdge G u₀ v₀) v).length / 2 + 1) :
    aeval (restSubst 𝕜 G M u₀ v₀)
        ((negativeEdgeClause (addEdge G u₀ v₀) (T.map fun u => (u, v))).toBoolPoly 𝕜) ∈
      derivable ((graphPigeonhole (dropMatching G M v₀)).toBoolPolys 𝕜 ++
        boolAxioms {e : Fin n × Fin n // dropMatching G M v₀ e.1 e.2 = true} 𝕜) d := by
  classical
  set H := dropMatching G M v₀ with hHdef
  have hT3 : T.length = 3 := by
    rw [hlen, length_rightNeighbors, card_addEdge_right h₀, hright]
    split_ifs <;> rfl
  have hTnodup : T.Nodup := (nodup_rightNeighbors v).sublist hT
  have hTcard : #T.toFinset = 3 := by rw [List.toFinset_card_of_nodup hTnodup, hT3]
  have hTmem : ∀ u ∈ T, addEdge G u₀ v₀ u v = true := fun u hu =>
    mem_rightNeighbors.1 (hT.subset hu)
  set F : Fin n → MvPolynomial {e : Fin n × Fin n // H e.1 e.2 = true} 𝕜 := fun u =>
    if h : addEdge G u₀ v₀ u v = true then restSubst 𝕜 G M u₀ v₀ ⟨(u, v), h⟩ else 1 with hF
  have hval : aeval (restSubst 𝕜 G M u₀ v₀)
      ((negativeEdgeClause (addEdge G u₀ v₀) (T.map fun u => (u, v))).toBoolPoly 𝕜) =
      (T.map F).prod := by
    rw [aeval_toBoolPoly_negativeEdgeClause, List.map_map]
    rfl
  rw [hval]
  by_cases hv : v = v₀
  · obtain ⟨u, hu, hu0, hz⟩ := exists_restSubst_eq_zero (𝕜 := 𝕜) hMinj hTcard.ge
      (fun u hu => by simpa only [hv] using hTmem u (List.mem_toFinset.1 hu))
    have hFu : F u = 0 := by
      subst hv
      simp only [hF, hu0, ↓reduceDIte]
      exact hz
    rw [List.prod_eq_zero (List.mem_map.2 ⟨u, List.mem_toFinset.1 hu, hFu⟩)]
    exact zero_mem _
  have hGu : ∀ u ∈ T, G u v = true := fun u hu =>
    (addEdge_eq_true.1 (hTmem u hu)).resolve_right fun h => hv h.2
  rw [← List.prod_toFinset F hTnodup]
  set T' := T.toFinset.filter fun u => M u ≠ v with hT'
  have hmemH : ∀ u ∈ T', H u v = true := fun u hu => by
    obtain ⟨huT, huM⟩ := mem_filter.1 hu
    rw [hHdef, dropMatching_eq_true]
    exact ⟨hGu u (List.mem_toFinset.1 huT), huM.symm, hv⟩
  have hprod : ∏ u ∈ T.toFinset, F u = ∏ u ∈ T', F u := by
    refine (prod_subset (filter_subset _ _) fun u hu huT' => ?_).symm
    have hMu : M u = v := not_not.1 fun h => huT' (mem_filter.2 ⟨hu, h⟩)
    simp only [hF, hTmem u (List.mem_toFinset.1 hu), ↓reduceDIte]
    exact restSubst_eq_one _ (.inl hMu.symm)
  have hT'card : 1 < #T' := by
    have h1 : #(T.toFinset.filter fun u => M u = v) ≤ 1 :=
      card_le_one.2 fun a ha b hb => hMinj ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)
    have h2 := card_filter_add_card_filter_not (s := T.toFinset) (fun u => M u = v)
    simp only [hT', ne_eq]
    omega
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, a ∈ T' ∧ b ∈ T' ∧ a < b :=
    ⟨_, _, T'.min'_mem (card_pos.1 (by omega)), T'.max'_mem (card_pos.1 (by omega)),
      T'.min'_lt_max'_of_card hT'card⟩
  have hbmem : b ∈ T'.erase a := mem_erase.2 ⟨hab.ne', hb⟩
  set R := (T'.erase a).erase b with hR
  have hRcard : #R ≤ 1 := by
    have h3 : #T' ≤ 3 := (card_filter_le _ _).trans hTcard.le
    rw [hR]
    finset_card
  set c := graphHoleClause H a b v (hmemH a ha) (hmemH b hb) with hc'
  have hFX : ∀ u (hu : u ∈ T'), F u = X ⟨(u, v), hmemH u hu⟩ := fun u hu => by
    simp only [hF, hTmem u (List.mem_toFinset.1 (mem_filter.1 hu).1), ↓reduceDIte]
    exact restSubst_of_dropMatching _ _
  have hFab : F a * F b = c.toBoolPoly 𝕜 := by
    rw [hFX a ha, hFX b hb]
    simp [hc', graphHoleClause, Literal.truthPoly]
  have hFdeg : ∀ u, (F u).totalDegree ≤ 1 := fun u => by
    rw [hF]
    dsimp only
    split_ifs
    · exact totalDegree_restSubst_le _
    · simp
  have hcdeg : (c.toBoolPoly 𝕜).totalDegree ≤ 2 := Clause.totalDegree_toBoolPoly_le c
  rw [hprod, ← mul_prod_erase T' F ha, ← mul_prod_erase (T'.erase a) F hbmem, ← hR, ← mul_assoc,
    hFab, mul_comm]
  refine mul_mem_derivable (mem_derivable_of_mem (List.mem_append_left _ (List.mem_map.2
    ⟨_, mem_graphPigeonhole.2 (.inr ⟨a, b, v, _, _, hab, rfl⟩), rfl⟩)) (hcdeg.trans (by omega)))
    ?_
  have hRdeg : (∏ u ∈ R, F u).totalDegree ≤ 1 :=
    (totalDegree_finsetProd _ _).trans ((sum_le_card_nsmul R _ 1 fun u _ => hFdeg u).trans
      (by simpa using hRcard))
  omega

/-- A refutation of degree `d ≥ 3` of `SC(G')` restricts to one of `PHP(H)`, the graph pigeonhole
formula of the graph left after removing the matching and the edges at `v₀`. -/
theorem refutableInDegree_dropMatching
    (hleft : ∀ u, #{v | G u v = true} = 4) (hright : ∀ v, #{u | G u v = true} = 4)
    (hM : ∀ u, G u (M u) = true) (hMinj : Function.Injective M) (h₀ : G u₀ v₀ = false)
    {d : ℕ} (hd : 3 ≤ d)
    (h : RefutableInDegree ((subsetCardinality (addEdge G u₀ v₀)).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin n × Fin n // addEdge G u₀ v₀ e.1 e.2 = true} 𝕜) d) :
    RefutableInDegree ((graphPigeonhole (dropMatching G M v₀)).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin n × Fin n // dropMatching G M v₀ e.1 e.2 = true} 𝕜) d := by
  classical
  refine h.aeval_of_totalDegree_le_one (g := restSubst 𝕜 G M u₀ v₀) totalDegree_restSubst_le
    fun f hf _ => ?_
  rcases List.mem_append.1 hf with hf | hf
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    rcases mem_subsetCardinality.1 hc with ⟨u, S, hS, hlen, rfl⟩ | ⟨v, T, hT, hlen, rfl⟩
    · exact aeval_restSubst_leftClause_mem_derivable hleft hM h₀ hd hS hlen
    · exact aeval_restSubst_rightClause_mem_derivable hright hMinj h₀ hd hT hlen
  · obtain ⟨e, rfl⟩ := mem_boolAxioms.1 hf
    exact aeval_restSubst_boolAxiom_mem_derivable (by omega) e

end Restriction

end Cslib.Logic.PL.PC
