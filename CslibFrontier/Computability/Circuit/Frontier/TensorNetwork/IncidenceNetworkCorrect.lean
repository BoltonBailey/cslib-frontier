/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceCoordinates
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceDegreeSum
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkLoop

/-!
# Correctness of the incidence-network counting loop

In Lemma D.2 of [OpenAI2026ETH] the sum of the indexed contractions represents the
degree-capped incidence expansion in the truncated polynomial ring. Summing its low
coefficients modulo the chosen power of two recovers the exact number of common zeros.

## Main results

* `Cslib.Circuits.Frontier.IncidenceNetwork.truncNatHom_sum_indexedNetwork_eq_incidenceSum`
  identifies the sum of the actual constructed networks with the incidence polynomial.
* `Cslib.Circuits.Frontier.IncidenceNetwork.incidenceCount_eq_rootCount` recovers the input
  system's root count from the streamed loop.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma D.2, pp. 54–57.
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Cslib.BitString Cslib.Complexity Cslib.GenericRAM.HeavyBranchFold Finset Polynomial
open Cslib.ForMathlib.Nat (ceilQuarter_pos)

/-- The indexed contractions represent the degree-capped incidence expansion of the input
system in the truncated ring. -/
theorem truncNatHom_sum_indexedNetwork_eq_incidenceSum (K n : ℕ) (hn : 1 ≤ n)
    (sys : List (List (List ℕ))) (hcan : ∀ eq ∈ sys, IsCanonicalEquation eq)
    (hvars : ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n) :
    truncNatHom (n + 1) (n + 1) (∑ i ∈ range (arrayCount K n),
      let (_, _, _, G) := indexedNetwork K n sys i
      G.polyContraction incEntry) =
    truncRingHom (n + 1) (n + 1) (incidenceSum
      (fun i => equationScope (toFinsetEquation n (sys.get i)))
      (fun i => parityCoeff (n + 1) (toFinsetEquation n (sys.get i))) K) :=
  (truncNatHom_sum_indexedNetwork_eq_sum_subsets K n sys hcan).trans
    ((sum_blockChoiceWeight_eq_sum_equationWeight (ceilQuarter_pos hn) ..).trans
      (sum_equationWeight_eq_incidenceSum _ _ _ _ sys hvars))

/-- With the degree cap from Lemma D.2, the modular loop counts the common zeros of the
original canonical sparse system exactly, including variables absent from every equation. -/
theorem incidenceCount_eq_rootCount (k K n : ℕ) (hn : 1 ≤ n) (sys : List (List (List ℕ)))
    (hcan : ∀ eq ∈ sys, IsCanonicalEquation eq)
    (hvars : ∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n)
    (hk : ∀ eq ∈ sys, ∀ m ∈ eq, m.length ≤ k) (hK : k * (sys.length + 2 * n) ≤ K) :
    incidenceCount (K, n, sys) = rootCount n sys := by
  classical
  let Q (i : Fin sys.length) := toFinsetEquation n (sys.get i)
  let q := incidenceSum (fun i => equationScope (Q i)) (fun i => parityCoeff (n + 1) (Q i)) K
  let G (i) := (indexedNetwork K n sys i).2.2.2
  have he := truncNatHom_sum_indexedNetwork_eq_incidenceSum K n hn sys hcan hvars
  rw [truncNatHom_apply, truncRingHom_eq_iff] at he
  have hcoeff (j : ℕ) (hj : j < n + 1) :
      ((∑ i ∈ range (arrayCount K n), ((G i).polyContraction incEntry).coeff j : ℕ) : ℤ) ≡
        q.coeff j [ZMOD 2 ^ (n + 1)] := by
    simpa only [coeff_map, Nat.coe_castRingHom, finsetSum_coeff] using he j hj
  have hsum : (incidenceCount (K, n, sys) : ℤ) ≡
      ∑ j ∈ range (n + 1), q.coeff j [ZMOD 2 ^ (n + 1)] := by
    unfold incidenceCount
    apply CountingSimulation.truncSum_modEq (P := n + 1) (ℓ := n + 1) (G := G)
    · rfl
    · exact fun _ _ => ⟨_, rfl⟩
    · exact hcoeff
  have hrec := emod_sum_eq_commonZeroCount_of_modEq Q (fun _ => Subset.rfl)
    (fun i _ hM => card_le_of_mem_toFinsetEquation (hk _ (sys.get_mem i)) hM)
    (by simp : Fintype.card (Fin n) < n + 1)
    (by simpa using hK) q.coeff (fun _ _ => Int.ModEq.refl _)
  have hltz : (incidenceCount (K, n, sys) : ℤ) < 2 ^ (n + 1) := by
    exact_mod_cast incidenceCount_lt K n sys
  apply Nat.cast_injective (R := ℤ)
  rw [← Int.emod_eq_of_lt (Nat.cast_nonneg _) hltz, hsum, hrec,
    rootCount_eq_commonZeroCount hcan hvars]
  rfl

end Cslib.Circuits.Frontier.IncidenceNetwork
