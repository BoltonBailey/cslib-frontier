/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceContraction
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkIndex
import CslibFrontier.Foundations.Data.Finset.PowersetCardSum
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# Summing incidence networks over degree arrays

The tuple of subset cardinalities recovers the unique array in Lemma D.2 of [OpenAI2026ETH]
(pp. 55–56) that counts a given bounded selection of incidences.

## Main results

* `Cslib.Circuits.Frontier.IncidenceNetwork.truncNatHom_sum_indexedNetwork_eq_sum_subsets`
  rewrites the whole indexed sum over contractions as a capped sum over block choices.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma D.2, pp. 54–57.
-/

public section

open Cslib.ForMathlib.Finset (sum_degreeArrays_eq_sum_subsets)

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Finset

/-- The complete indexed sum of contractions is the weighted sum over all tuples of block
subsets whose total cardinality is within the incidence cap. The degree-array index has
disappeared: the cardinalities of the chosen sets determine it. -/
theorem truncNatHom_sum_indexedNetwork_eq_sum_subsets (K n : ℕ) (sys : List (List (List ℕ)))
    (hcan : ∀ eq ∈ sys, Cslib.Complexity.IsCanonicalEquation eq) :
    let J := Cslib.ForMathlib.Nat.ceilQuarter n
    truncNatHom (n + 1) (n + 1) (∑ i ∈ range (arrayCount K n),
      let (_, _, _, G) := indexedNetwork K n sys i
      G.polyContraction incEntry) =
    ∑ S ∈ Fintype.piFinset (fun b => (blockScope J sys b).powerset) with ∑ b, #(S b) ≤ K,
      blockChoiceWeight (n + 1) (n + 1) J n sys S := by
  intro J
  rw [sum_polyContraction_indexedNetwork, map_sum, ← sum_degreeArrays_eq_sum_subsets]
  have hcard (b : Fin (J * J)) :
      #(blockScope J sys b) = (pairInc J sys (b.val / J) (b.val % J)).length :=
    List.toFinset_card_of_nodup (nodup_pairInc ..)
  simp only [hcard]
  refine sum_congr rfl fun d hd => ?_
  let a := List.ofFn fun b => (d b).val
  have ha (i : Fin (J * J)) : a.getD i.val 0 = (d i).val := List.getD_ofFn _ _ _
  have hl : live J K a := by
    have hsum : (List.range (J * J)).map (a.getD · 0) = a := by
      simpa only [a, List.length_ofFn] using List.map_getD_range a 0
    simp only [live, decide_eq_true_eq, hsum, a, List.sum_ofFn]
    exact (mem_filter.mp hd).2.1
  rw [lemmaNetwork, truncNatHom_polyContraction_network_eq_sum_blockSubsets _ _ _ _ _ _ _ _ hl hcan]
  let e (b : Fin (J * J)) : ↥((blockScope J sys b).powersetCard (a.getD b.val 0)) ≃
      ↥((blockScope J sys b).powersetCard (d b)) := Equiv.subtypeEquivRight fun _ => by rw [ha]
  exact Fintype.sum_equiv (Equiv.piCongrRight e) _ _ fun _ => rfl

end Cslib.Circuits.Frontier.IncidenceNetwork
