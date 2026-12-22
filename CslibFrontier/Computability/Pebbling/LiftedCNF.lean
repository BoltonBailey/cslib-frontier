/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Lifting.DagLifting.CuttingPlanes
public import CslibFrontier.Computability.Pebbling.Clause
public import CslibFrontier.Computability.Pebbling.Reversible
public import Mathlib.Data.Set.Card
public import CslibFrontier.Logics.Propositional.CuttingPlanes.SemanticDepth
import CslibFrontier.Computability.Pebbling.RealLifting

/-!
# Proof depth for index-lifted pebbling CNFs

Number the vertices of a finite digraph and write the pebbling rules as clauses.
Lift each vertex by an eight-bit pointer and a 256-bit table, using the binary
encoding of `liftedCNF`. Each lifted clause fixes the relevant pointers and tests
only the selected table bits. Its label identifies one original violated rule
independently of the assignment. This gives an original application of comparison
lifting to proof depth.

## Main results

* `not_satisfiable_lifted_pebblingCNF` and the length bounds give unsatisfiable CNFs
  with constant width and a linear number of clauses when indegree and address size are fixed.
* `le_sp_depth_of_lifted_pebblingCNF` and `le_semanticCP_depth_of_lifted_pebblingCNF` bound
  the depths of Stabbing Planes and binary semantic Cutting Planes directly from pebbling.
-/

public section

namespace Cslib.Pebbling

open Communication.Lifting Logic.PL Logic.PL.StabbingPlanes Finset

variable {V : Type*} [Fintype V] {n : ℕ} (G : Digraph V) (t : V) (e : V ≃ Fin n)

open Classical in
/-- One clause encoding a vertex rule or the negative target clause. -/
@[expose] noncomputable def pebblingRule : Option V → Clause (Fin n)
  | none => [(e t, false)]
  | some v => (e v, true) :: {u | G.Adj u v}.toFinset.toList.map fun u => (e u, false)

/-- A falsifying assignment witnesses precisely the indicated violation. -/
theorem pebblingRule_eval (i : Option V) (z : Fin n → Bool) :
    (pebblingRule G t e i).eval z = false ↔ PebblingClause G t (z ∘ e) i := by
  classical
  rw [Bool.eq_false_iff, Ne, Clause.eval_eq_true_iff]
  cases i with
  | none => simp [pebblingRule, PebblingClause]
  | some v => simp [pebblingRule, PebblingClause, not_or]

/-- The target unit clause and one propagation clause per vertex, in the numbering `e`. -/
noncomputable def pebblingCNF : CNF (Fin n) :=
  (univ : Finset (Option V)).toList.map (pebblingRule G t e)

/-- The list of clauses enumerates the rules, including the target clause. -/
theorem mem_pebblingCNF (c : Clause (Fin n)) :
    c ∈ pebblingCNF G t e ↔ ∃ i, pebblingRule G t e i = c := by
  simp [pebblingCNF]

/-- On a DAG, every lifted pebbling CNF is unsatisfiable. -/
theorem not_satisfiable_lifted_pebblingCNF (hw : WellFounded G.Adj) (b : ℕ) :
    ¬(liftedCNF (pebblingCNF G t e) b).Satisfiable := by
  apply liftedCNF_not_satisfiable
  rintro ⟨z, hz⟩
  obtain ⟨v, hv⟩ := exists_pebblingSearch_of_wellFounded hw t (z ∘ e)
  obtain ⟨i, hi, _⟩ := pebblingSearch_iff_exists_pebblingClause.mp hv
  have htrue := (CNF.eval_eq_true_iff z _).mp hz _ ((mem_pebblingCNF G t e _).mpr ⟨i, rfl⟩)
  exact Bool.false_ne_true (((pebblingRule_eval G t e i z).mpr hi).symm.trans htrue)

private theorem length_pebblingClause_le {k : ℕ} (hk : ∀ v, {u | G.Adj u v}.ncard ≤ k)
    (c : Clause (Fin n)) (hc : c ∈ pebblingCNF G t e) : c.length ≤ k + 1 := by
  classical
  obtain ⟨_ | v, rfl⟩ := (mem_pebblingCNF G t e c).mp hc
  · simp [pebblingRule]
  · simp only [pebblingRule, List.length_cons, List.length_map, length_toList, Set.toFinset_card,
      Nat.add_le_add_iff_right]
    simpa only [Set.ncard_ofPred, Nat.card_eq_fintype_card] using! hk v

/-- With `b` address bits and indegree at most `k`, the lifted formula has at most
`(n+1) * (2^b)^(k+1)` clauses. -/
theorem length_lifted_pebblingCNF_le {k : ℕ} (hk : ∀ v, {u | G.Adj u v}.ncard ≤ k) (b : ℕ) :
    (liftedCNF (pebblingCNF G t e) b).length ≤ (n + 1) * (2 ^ b) ^ (k + 1) := by
  simpa [pebblingCNF, Fintype.card_congr e] using
    liftedCNF_length_le (pebblingCNF G t e) b (k + 1) (length_pebblingClause_le G t e hk)

/-- Each tested vertex contributes at most `b` address literals and one table literal. -/
theorem length_mem_lifted_pebblingCNF_le {k b : ℕ}
    (hk : ∀ v, {u | G.Adj u v}.ncard ≤ k) {c : Clause (liftedVar n b)}
    (hc : c ∈ liftedCNF (pebblingCNF G t e) b) : c.length ≤ (k + 1) * (b + 1) := by
  obtain ⟨c₀, h₀, f, rfl⟩ := mem_liftedCNF_iff.mp hc
  have hl := length_pebblingClause_le G t e hk c₀ h₀
  have hd := (List.dedup_sublist (l := c₀.map Prod.fst)).length_le
  rw [List.length_map] at hd
  simp only [liftedClause, List.length_append, List.length_flatMap, List.length_map,
    List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
  rw [Nat.mul_succ]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (hd.trans hl)) hl

variable {G t e} {d : ℕ}

private theorem decode_lift (c : Clause (liftedVar n 8)) :
    ∃ i, ∀ (x : Fin n → Fin (2 ^ 8)) (y : Fin n → Fin (2 ^ 8) → Bool),
      SearchCNF (liftedCNF (pebblingCNF G t e) 8) (aliceAssign x) (bobAssign y) c →
        PebblingClause G t (ind x y ∘ e) i := by
  by_cases h : c ∈ liftedCNF (pebblingCNF G t e) 8
  · obtain ⟨c₀, hc, f, rfl⟩ := mem_liftedCNF_iff.mp h
    obtain ⟨i, rfl⟩ := (mem_pebblingCNF G t e c₀).mp hc
    refine ⟨i, fun x y hxy => (pebblingRule_eval G t e i _).mp ?_⟩
    exact ((liftedClause_eval_iff _ f x y).mp hxy.2).2
  · exact ⟨none, fun _ _ hxy => (h hxy.1).elim⟩

variable [DecidableEq V]

/-- Under the split into address and table variables, clause search for the binary
index lift needs real communication linear in the reversible visiting price. -/
theorem le_real_depth_of_lifted_pebblingCNF (hne : ¬ ReversiblePebblable G (d - 1) t)
    (p : RealProtocol (Fin n × Fin 8 → Bool) (Fin n × Fin (2 ^ 8) → Bool)
      (Clause (liftedVar n 8)))
    (hp : p.Solves (SearchCNF (liftedCNF (pebblingCNF G t e) 8)) Set.univ Set.univ) :
    d ≤ 3100 * p.depth + 15 := by
  let E : IndexAddress ≃ Fin (2 ^ 8) :=
    Fintype.equivFinOfCardEq (by simp [IndexAddress])
  let x' (x : V → IndexAddress) (v : Fin n) := E (x (e.symm v))
  let y' (y : V → IndexAddress → Bool) (v : Fin n) (u : Fin (2 ^ 8)) := y (e.symm v) (E.symm u)
  choose label hlabel using decode_lift (G := G) (t := t) (e := e)
  let q := (p.comap (aliceAssign ∘ x') (bobAssign ∘ y')).map label
  have hq (x : V → IndexAddress) (y : V → IndexAddress → Bool) :
      PebblingClause G t (fun v => y v (x v)) (q.run x y) := by
    simp only [q, RealProtocol.run_map, RealProtocol.run_comap]
    have h := hlabel _ (x' x) (y' y) (hp _ (Set.mem_univ _) _ (Set.mem_univ _))
    simpa only [Function.comp_def, x', y', ind_apply, Equiv.symm_apply_apply] using h
  simpa only [q, RealProtocol.depth_map, RealProtocol.depth_comap] using
    le_real_depth_of_pebblingClause hne q hq

/-- The Stabbing Planes depth bound allows arbitrary internal coefficients and
Farkas leaves. The logarithmic cost pays for locating one false input clause. -/
theorem le_sp_depth_of_lifted_pebblingCNF (hne : ¬ ReversiblePebblable G (d - 1) t)
    (T : StabbingPlanes.Tree (liftedCNF (pebblingCNF G t e) 8) []) :
    d ≤ 3100 * (T.depth + Nat.clog 2 (liftedCNF (pebblingCNF G t e) 8).length) + 15 := by
  obtain ⟨p, hp, hd, _⟩ := exists_realProtocol_of_tree T
  exact (le_real_depth_of_lifted_pebblingCNF hne p hp).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)

/-- In binary semantic Cutting Planes, the depth of any contradiction is linear
in the reversible visiting price. The bound does not depend on coefficient size. -/
theorem le_semanticCP_depth_of_lifted_pebblingCNF (hne : ¬ ReversiblePebblable G (d - 1) t)
    {k : ℕ} {D : Fin k → Set (liftedVar n 8 → Bool)} {depth : Fin k → ℕ} {j : Fin k}
    (h : IsSemanticDerivationAtDepth
      ((fun J : Ineq (liftedVar n 8) => {σ | J.Holds σ}) ''
        (liftedCNF (pebblingCNF G t e) 8).toIneqs) D depth)
    (he : ∀ i, ∃ J : Ineq (liftedVar n 8), D i = {σ | J.Holds σ}) (hj : D j = ∅) :
    d ≤ 3100 * depth j + 15 := by
  obtain ⟨p, hp, hd⟩ := exists_realProtocol_of_semanticCP h he hj
  exact (le_real_depth_of_lifted_pebblingCNF hne p hp).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ hd) _)

end Cslib.Pebbling
