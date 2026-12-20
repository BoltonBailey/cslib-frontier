/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceEntry
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkSize
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Foundations.Data.Nat.Radix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeRadix
import CslibFrontier.Foundations.Data.Nat.Radix.Digit
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Indexing the degree arrays for the incidence contraction

Lemma D.2 of [OpenAI2026ETH] (pp. 55–57) sums one network per array of selected incidence
counts with total at most the degree cap. The loop visits all `(K + 1) ^ (J * J)` indices
and constructs the network of the little-endian base-`K + 1` digits. For an array over the
cap, its isolated zero row kills the contraction. If a digit exceeds the number of incidences
in its pair, the corresponding test-group row has no valid index. Consequently summing the indexed
contractions counts each admissible degree array once, including when `K = 0` or `J = 0`.
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Turing.MultiTapeTM
open Cslib.ForMathlib.Nat (ceilQuarter)
open scoped BigOperators

/-- Read one degree for each ordered pair of groups, with pair `(g, h)` at digit `g * J + h`. -/
@[expose] def arrayOfIndex (J K i : ℕ) : List ℕ :=
  (List.range (J * J)).map (Cslib.Radix.digit (K + 1) i)

/-- Encoding any bounded degree assignment at its tuple index recovers it in network order. -/
theorem arrayOfIndex_finFunctionFinEquiv (J K : ℕ) (d : Fin (J * J) → Fin (K + 1)) :
    arrayOfIndex J K (finFunctionFinEquiv d).val = List.ofFn (fun b => (d b).val) := by
  apply List.ext_getElem
  · simp [arrayOfIndex]
  · intro i hi _
    simpa [arrayOfIndex] using Cslib.Radix.digit_finFunctionFinEquiv d
      ⟨i, by simpa [arrayOfIndex] using hi⟩

open ComputableInPolyTime in
/-- Decoding a binary loop index is polynomial-time in the unary group count, unary cap and
binary index, with every output degree in unary as required by the block descriptors. -/
theorem arrayOfIndex_polyTime :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => arrayOfIndex q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encNat) (encList encUnary) := by
  have hd : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => Cslib.Radix.digit (p.1.1.2 + 1) p.1.2 p.2)
      (encProd (encProd (encProd encUnary encUnary) encNat) encUnary) encNat :=
    radix_digit.comp (by polytime : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × ℕ) × ℕ => ((p.1.1.2 + 1, p.1.2), p.2)) _ _)
  have hu := binary_to_unary_bounded hd (by polytime)
    (fun _ => Nat.le_of_lt_succ (Cslib.Radix.digit_lt (Nat.zero_lt_succ _) _ _))
  exact mapWithInput (f := fun (q : (ℕ × ℕ) × ℕ) b => Cslib.Radix.digit (q.1.2 + 1) q.2 b)
    (by polytime) hu

/-- The number of loop indices for the degree cap `K` on `n` variables. -/
@[expose] def arrayCount (K n : ℕ) : ℕ :=
  (K + 1) ^ (ceilQuarter n * ceilQuarter n)

open ComputableInPolyTime in
/-- The binary loop bound can be computed in polynomial time from unary `K` and `n`. -/
theorem arrayCount_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => arrayCount p.1 p.2) (encProd encUnary encUnary)
      encNat := by
  have := unary_ceilQuarter
  polytime [arrayCount]

/-- The input to the truncated contraction in one iteration of the degree-array loop. -/
@[expose] def indexedNetwork (K n : ℕ) (sys : List (List (List ℕ))) (i : ℕ) :
    ℕ × ℕ × ℕ × DescribedNetwork Desc :=
  (n + 1, n + 1, lemmaNetwork K n sys (arrayOfIndex (ceilQuarter n) K i))

/-- A network for an array exceeding the degree budget contributes zero in every coefficient. -/
theorem polyContraction_network_of_not_live {P ℓ J K s n : ℕ} {sys : List (List (List ℕ))}
    {d : List ℕ} (hd : ¬ live J K d) :
    (network P ℓ J K s n sys d).2.polyContraction incEntry = 0 := by
  rw [DescribedNetwork.polyContraction, DescribedNetwork.contraction]
  apply Finset.sum_eq_zero
  intro x _
  simp [network, rows, hd, deadRow, DescribedNetwork.wordBits, tableEntry,
    ExplicitTensorNetwork.entry, Cslib.BitString.lsbValue, Polynomial.ofCoeffList_cons]

/-- Selecting more incidences than the pair contains leaves the corresponding row with no
valid wire assignment, even when the array as a whole is within the degree cap. -/
theorem polyContraction_network_of_lt_degree {P ℓ J K s n g h : ℕ}
    {sys : List (List (List ℕ))} {d : List ℕ} (hg : g < J) (hh : h < J)
    (hdeg : (pairInc J sys g h).length < d.getD (g * J + h) 0) :
    (network P ℓ J K s n sys d).2.polyContraction incEntry = 0 := by
  by_cases hl : live J K d
  · rw [DescribedNetwork.polyContraction, DescribedNetwork.contraction]
    apply Finset.sum_eq_zero
    intro x _
    apply List.prod_eq_zero
    refine List.mem_map.mpr ⟨rowVertex P ℓ J sys d g, ?_, ?_⟩
    · exact List.mem_append_left _ (List.mem_append_left _
        (by simpa only [ite_eq_left hl] using
          List.mem_map_of_mem (f := rowVertex P ℓ J sys d) (List.mem_range.mpr hg)))
    · let blocks := rowBlocks J sys d g
      let bs := DescribedNetwork.wordBits (List.ofFn x) (rowPorts J sys d g)
      change Polynomial.ofCoeffList (rowEntry ⟨_, _, _, blocks⟩ bs) = 0
      rw [rowEntry_of_not_valid, Polynomial.ofCoeffList_nil]
      by_contra! hv
      have hv' : validIndices blocks (blockIndices blocks bs) = true := by simpa using hv
      have hall := List.all_eq_true.mp hv'
      have hh' : h < (blocks.zip (blockIndices blocks bs)).length := by
        simpa [blocks, rowBlocks, length_blockIndices] using hh
      have hbound := hall _ (List.getElem_mem hh')
      simp only [List.getElem_zip, blocks, rowBlocks, List.getElem_map, List.getElem_range,
        decide_eq_true_eq] at hbound
      simp only [Nat.choose_eq_zero_of_lt hdeg, Nat.not_lt_zero] at hbound
  · exact polyContraction_network_of_not_live hl

/-- The polynomial summed by the indexed loop is the sum over precisely the degree assignments
satisfying both the total cap and the capacity of each pair of groups. -/
theorem sum_polyContraction_indexedNetwork (K n : ℕ) (sys : List (List (List ℕ))) :
    let J := ceilQuarter n
    (∑ i ∈ Finset.range (arrayCount K n),
      let (_, _, _, G) := indexedNetwork K n sys i
      G.polyContraction incEntry) =
    ∑ d : Fin (J * J) → Fin (K + 1) with
      (∑ b, (d b).val) ≤ K ∧ ∀ b, (d b).val ≤ (pairInc J sys (b.val / J) (b.val % J)).length,
      (lemmaNetwork K n sys (List.ofFn fun b => (d b).val)).2.polyContraction incEntry := by
  intro J
  let f (i : ℕ) := (indexedNetwork K n sys i).2.2.2.polyContraction incEntry
  rw [arrayCount, ← Fin.sum_univ_eq_sum_range f, ← Equiv.sum_comp finFunctionFinEquiv]
  simp only [f, indexedNetwork, arrayOfIndex_finFunctionFinEquiv]
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.filter_subset _ _)
  · intro d hd
    have h := (Finset.mem_sdiff.mp hd).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    by_cases hcap : (∑ b, (d b).val) ≤ K
    · obtain ⟨b, hb⟩ := not_forall.mp (fun hpair => h ⟨hcap, hpair⟩)
      have hJ : 0 < J := by
        by_contra! hz
        have := b.isLt
        simp [Nat.eq_zero_of_le_zero hz] at this
      apply polyContraction_network_of_lt_degree
        ((Nat.div_lt_iff_lt_mul hJ).mpr b.isLt) (Nat.mod_lt _ hJ)
      rw [Nat.div_add_mod' b.val J,
        List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using b.isLt)]
      simpa using Nat.lt_of_not_ge hb
    apply polyContraction_network_of_not_live
    let a := List.ofFn fun b => (d b).val
    have ha : (List.range (J * J)).map (a.getD · 0) = a := by
      simpa only [a, List.length_ofFn] using List.map_getD_range a 0
    change ¬ decide (((List.range (J * J)).map (a.getD · 0)).sum ≤ K) = true
    rw [ha]
    simpa [a, List.sum_ofFn] using hcap
  · intro _ _
    rfl

end Cslib.Circuits.Frontier.IncidenceNetwork
