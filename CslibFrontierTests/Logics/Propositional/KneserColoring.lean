/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.CountingPrinciple
import CslibFrontier.Logics.Propositional.KneserColoring

/-! # Tests for Kneser coloring and MOD₂ counting principle CNF formulas -/

set_option linter.privateModule false

/-! ## Logics/Propositional/KneserColoring.lean -/

section
namespace Cslib.Logic.PL.Tests.KneserColoring

open Cslib.Logic.PL CNF
open Cslib.ForMathlib.SimpleGraph (kneserGraph kneserGraph_adj)

/-! ## Small exact clause-count and threshold checks -/

example : (kneserColoringCNF 3 1 2).length = 9 := by
  rw [kneserColoringCNF_length _ _ _ (by omega)]
  decide

example : (kneserColoringCNF 5 2 2).length = 40 := by
  rw [kneserColoringCNF_length _ _ _ (by omega)]
  decide

example : (kneserColoringCNF 5 2 3).length = 55 := by
  rw [kneserColoringCNF_length _ _ _ (by omega)]
  decide

example : (kneserColoringCNF 0 0 2).length = 1 := by
  classical
  let _ := kSubsetLinearOrder 0 0
  rw [kneserColoringCNF_eq_graphColoringCNF, graphColoringCNF_length]
  have hempty : (kneserGraph 0 0).edgeFinset = ∅ := by
    ext e
    induction e using Sym2.ind with
    | _ S T =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, kneserGraph_adj,
        Finset.notMem_empty, iff_false, not_and]
      intro hne
      exact absurd (Subtype.ext (by rw [Finset.card_eq_zero.1 S.property,
        Finset.card_eq_zero.1 T.property])) hne
  simp [hempty]

/-! ## External-module `@[expose]`, order, `graphColoringCNF_length`, and `Nodup` witnesses -/

example : (singletonEquiv 2 0).val = {0} := rfl

example : subsetMask ({0} : Finset (Fin 2)) = ∑ i ∈ ({0} : Finset (Fin 2)), 2 ^ i.val := rfl

example : subsetMask ({0} : Finset (Fin 2)) = 1 := by simp

example :
    (kSubsetLinearOrder 2 1).le (singletonEquiv 2 0) (singletonEquiv 2 1) =
      (subsetMask (singletonEquiv 2 0).val ≤ subsetMask (singletonEquiv 2 1).val) := rfl

example : (kSubsetLinearOrder 2 1).lt (singletonEquiv 2 0) (singletonEquiv 2 1) := by
  simp [kSubsetLinearOrder_lt_iff]

example : (graphColoringCNF (⊥ : SimpleGraph (Fin 2)) 1).length = 2 := by
  rw [graphColoringCNF_length]
  simp

example : (graphColoringCNF (⊥ : SimpleGraph (Fin 2)) 1).Nodup :=
  (nodup_graphColoringCNF_iff _ _).2 (Or.inl le_rfl)

example : ¬ (graphColoringCNF (⊥ : SimpleGraph (Fin 2)) 0).Nodup := by
  rw [nodup_graphColoringCNF_iff]
  simp

example : (graphColoringCNF (⊥ : SimpleGraph (Fin 1)) 0).Nodup := by
  rw [nodup_graphColoringCNF_iff]
  simp

example {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ) :
    graphColoringCNF G c =
      let verts := (Finset.univ : Finset V).sort (· ≤ ·)
      verts.map (graphVertexClause c) ++
        (List.finRange c).flatMap fun j =>
          verts.flatMap fun u =>
            (verts.filter fun v => decide (u < v ∧ G.Adj u v)).map fun v =>
              graphEdgeClause u v j := rfl

example (n k c : ℕ) :
    kneserColoringCNF n k c =
      (letI := kSubsetLinearOrder n k
       letI : DecidableRel (kneserGraph n k).Adj := fun S T =>
         decidable_of_iff (S ≠ T ∧ Disjoint S.val T.val) (kneserGraph_adj S T).symm
       graphColoringCNF (kneserGraph n k) c) := rfl

example : ∀ cl ∈ kneserColoringCNF 5 2 3, cl.length ≤ 3 := fun _ h =>
  (length_le_of_mem_kneserColoringCNF h).trans (by decide)

/-! ## Petersen graph `KG(5, 2)`: critical UNSAT at `c = 2`, SAT witness at `c = 3` -/

example : ¬ (kneserColoringCNF 5 2 2).Satisfiable :=
  not_satisfiable_kneserColoringCNF (n := 5) (k := 2) (by omega) (by omega)

example : (kneserColoringCNF 5 2 3).Satisfiable :=
  (satisfiable_kneserColoringCNF_iff (n := 5) (k := 2) (c := 3) (by omega) (by omega)).2
    (by omega)

/-- Explicit proper 3-coloring of the Petersen graph `KG(5, 2)`. -/
def petersenColor (S : {S : Finset (Fin 5) // S.card = 2}) : Fin 3 :=
  if (0 : Fin 5) ∈ S.val then 0 else if (1 : Fin 5) ∈ S.val then 1 else 2

/-- `petersenColor` satisfies `kneserColoringCNF 5 2 3`. -/
lemma petersenColor_eval :
    (kneserColoringCNF 5 2 3).eval (fun p => decide (petersenColor p.1 = p.2)) = true := by
  rw [eval_kneserColoringCNF_eq_true_iff]
  refine ⟨fun S => ⟨petersenColor S, by simp⟩, fun S T j hdisj hS hT => ?_⟩
  simp only [decide_eq_true_eq] at hS hT
  have heq : petersenColor S = petersenColor T := hS.trans hT.symm
  by_contra hne
  have hsub234 : ∀ (A : Finset (Fin 5)), (0 : Fin 5) ∉ A → (1 : Fin 5) ∉ A →
      A ⊆ ({2, 3, 4} : Finset (Fin 5)) := by
    intro A h0 h1 i hi
    fin_cases i <;> simp_all
  unfold petersenColor at heq
  split_ifs at heq
  · exact Finset.disjoint_left.1 hdisj ‹(0 : Fin 5) ∈ S.val› ‹(0 : Fin 5) ∈ T.val›
  · contradiction
  · contradiction
  · contradiction
  · exact Finset.disjoint_left.1 hdisj ‹(1 : Fin 5) ∈ S.val› ‹(1 : Fin 5) ∈ T.val›
  · contradiction
  · contradiction
  · contradiction
  · have hA : S.val ⊆ ({2, 3, 4} : Finset (Fin 5)) := hsub234 S.val ‹_› ‹_›
    have hB : T.val ⊆ ({2, 3, 4} : Finset (Fin 5)) := hsub234 T.val ‹_› ‹_›
    have hcard_un : (S.val ∪ T.val).card ≤ ({2, 3, 4} : Finset (Fin 5)).card :=
      Finset.card_le_card (Finset.union_subset hA hB)
    rw [Finset.card_union_of_disjoint hdisj, S.property, T.property] at hcard_un
    have : ({2, 3, 4} : Finset (Fin 5)).card ≤ 3 := by decide
    omega

example : (kneserColoringCNF 5 2 3).Satisfiable :=
  ⟨fun p => decide (petersenColor p.1 = p.2), petersenColor_eval⟩

/-! ## Additional small cases (`KG(3, 1)`, `KG(4, 2)`) and `k = 1` pigeonhole isomorphism -/

example : ¬ (kneserColoringCNF 3 1 2).Satisfiable :=
  not_satisfiable_kneserColoringCNF (n := 3) (k := 1) (by omega) (by omega)

example : (kneserColoringCNF 3 1 3).Satisfiable :=
  (satisfiable_kneserColoringCNF_iff (n := 3) (k := 1) (c := 3) (by omega) (by omega)).2
    (by omega)

example : ¬ (kneserColoringCNF 4 2 1).Satisfiable :=
  not_satisfiable_kneserColoringCNF (n := 4) (k := 2) (by omega) (by omega)

example : (kneserColoringCNF 4 2 2).Satisfiable :=
  (satisfiable_kneserColoringCNF_iff (n := 4) (k := 2) (c := 2) (by omega) (by omega)).2
    (by omega)

example :
    ((pigeonhole 3 2).relabel (Prod.map (singletonEquiv 3) id)).length = 9 := by
  rw [relabel_pigeonhole_eq, kneserColoringCNF_length _ _ _ (by omega)]
  decide

end Cslib.Logic.PL.Tests.KneserColoring
end

/-! ## Logics/Propositional/CountingPrinciple.lean -/

section
namespace CslibFrontierTests.Logics.Propositional.CountingPrinciple

open Cslib.Logic.PL Cslib.Logic.PL.CNF

example :
    countEdgeOfNe (0 : Fin 3) 2 (by decide) = countEdgeOfNe (2 : Fin 3) 0 (by decide) ∧
    (countEdgeOfNe (1 : Fin 3) 0 (by decide)).fst = 0 ∧
    (countEdgeOfNe (1 : Fin 3) 0 (by decide)).snd = 1 :=
  ⟨countEdgeOfNe_comm (by decide), rfl, rfl⟩

example : ¬ (countTwo 1).Satisfiable ∧ ¬ (countTwo 3).Satisfiable :=
  ⟨not_satisfiable_countTwo 0, not_satisfiable_countTwo 1⟩

example : (countTwo 0).Satisfiable ∧ (countTwo 2).Satisfiable ∧ (countTwo 4).Satisfiable :=
  ⟨(satisfiable_countTwo_iff 0).mpr ⟨0, rfl⟩,
    satisfiable_countTwo_two_mul 1,
    satisfiable_countTwo_two_mul 2⟩

example :
    (countTwo 2).eval (fun _ => true) = true ∧
    (countTwo 4).eval (fun e => decide (e.fst.val % 2 = 0 ∧ e.snd.val = e.fst.val + 1)) = true := by
  refine ⟨?_, by decide⟩
  rw [eval_countTwo_eq_true_iff]
  refine ⟨fun u => ⟨⟨1 - u.val, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega), rfl⟩,
    fun u v w huv huw _ _ => Fin.ext (by
      have := Fin.val_ne_of_ne huv
      have := Fin.val_ne_of_ne huw
      omega)⟩

example :
    (countTwo 3).length ≤ 3 + 3 ^ 3 ∧
    ∀ c ∈ countTwo 3, c.length ≤ 3 :=
  ⟨length_countTwo_le 3, fun _ hc => length_le_of_mem_countTwo hc⟩

end CslibFrontierTests.Logics.Propositional.CountingPrinciple
end
