/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceEntryCertificate
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.IncidenceNetworkSize
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TruncatedEntry

/-!
# Entry admissibility for the incidence networks

For the reduced sparse systems of Lemma D.2 of [OpenAI2026ETH] (pp. 54–56), every degree-array
network satisfies the shape and entry-evaluation requirements of the truncated contraction
algorithm. The row evaluator enumerates words on selected incidences. Its time exponent is
bounded by the whole group's incidence count, which is polynomial in the logarithm times the
number of equations per group. Padding, dead arrays, and variable-side entries add no such factor.
-/

public section

namespace Cslib.Circuits.Frontier.IncidenceNetwork

open Cslib.Complexity Turing.MultiTapeTM

private theorem descInc_le {P ℓ J K s n : ℕ} {sys : List (List (List ℕ))} {d : List ℕ}
    (hJ : 0 < J) {S : ℕ} (hS : ∀ eq ∈ sys, (equationVars eq).length ≤ S) :
    ∀ v ∈ (network P ℓ J K s n sys d).2.vertices, descInc v.2 ≤ (sys.length / J + 1) * S := by
  by_cases hl : live J K d
  · simp only [network, rows, cols, ite_eq_left hl, List.forall_mem_append, List.forall_mem_map,
      List.mem_range, rowVertex, rowBlocks, colVertex, padRow, padCol, descInc, rowInc,
      List.map_map, Function.comp_def, List.sum_map_range_eq_sum_range, Nat.zero_le, implies_true,
      and_true]
    exact fun g _ => sum_length_pairInc_row_le hJ g hS
  · simp [network, rows, cols, hl, deadRow,
      padRow, padCol, descInc]

/-- At `s = n ν`, the machine evaluating the entries of every network built on a reduced sparse
branch satisfies the complete admissibility contract for truncated contraction. The admissibility
constant and the lower threshold on `n` depend only on the sparsity exponent `c`. -/
theorem exists_truncEntryAdmissible (c : ℕ) : ∃ C n₀ : ℕ, ∀ n ≥ n₀,
    ∀ (K : ℕ) (sys : List (List (List ℕ))) (d : List ℕ),
    sys.length ≤ c * n → n ≤ K → K ≤ c * n →
    (∀ eq ∈ sys, (equationVars eq).length ≤ Nat.clog 2 n ^ c) →
    (∀ eq ∈ sys, ∀ m ∈ eq, ∀ v ∈ m, v < n) →
    (∀ v < n, varDegree v sys ≤ Nat.clog 2 n ^ c) →
    TruncEntryAdmissible incCertificate C (sizeParam n) (lemmaNetwork K n sys d) := by
  obtain ⟨C₀, n₁, hshape⟩ := exists_size c
  obtain ⟨n₂, hgroup⟩ := exists_groupInc_le c
  obtain ⟨a, ha⟩ := exists_incCertificate_le
  let C := C₀ + a * 3 ^ a + a + 1
  refine ⟨C, max (max n₁ n₂) 1, fun n hn K sys d hsys hnK hKn hS hvars hD => ?_⟩
  obtain ⟨hmin, hedges, hvertices, hports⟩ :=
    hshape n (by omega) K sys d hsys hnK hKn hS hvars hD
  have hC : C₀ ≤ C := by dsimp [C]; omega
  refine ⟨⟨isRowsFirstBipartite_network, hmin, hedges.trans (Nat.mul_le_mul_right _ hC),
    hports, ?_⟩, hvertices.trans (Nat.mul_le_mul_right _ hC)⟩
  intro v hv bs hbs
  let G := (lemmaNetwork K n sys d).2
  let s := sizeParam n
  let L := (DescribedNetwork.encDescribed encDesc G).length
  have hlen := G.length_entryInput_le (encT := encDesc) hv hbs
  have hbase : a * ((encProd encDesc encBits (v.2, bs)).length + 1) ^ a ≤
      C * (s + L + 1) ^ C := by
    calc
      _ ≤ a * (3 * (L + 1)) ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen _)
      _ = (a * 3 ^ a) * (L + 1) ^ a := by rw [mul_pow]; ac_rfl
      _ ≤ C * (s + L + 1) ^ C := by
        dsimp [C]
        gcongr <;> omega
  have hexp : descInc v.2 ≤ C * ceilNineTenths s := by
    have hJ := Cslib.ForMathlib.Nat.ceilQuarter_pos (n := n) (by omega)
    have hvinc := descInc_le hJ hS v hv
    refine hvinc.trans ((Nat.mul_le_mul_right _ (Nat.add_le_add_right
      (Nat.div_le_div_right (hsys.trans ?_)) 1)).trans ((hgroup n (by omega)).trans ?_))
    · exact Nat.mul_le_mul_right _ (Nat.le_succ c)
    · exact Nat.le_mul_of_pos_left _ (by dsimp [C]; omega)
  obtain ⟨ht, hspace⟩ := ha (v.2, bs)
  exact ⟨ht.trans (Nat.mul_le_mul hbase (Nat.pow_le_pow_right (by decide) hexp)),
    hspace.trans hbase⟩

end Cslib.Circuits.Frontier.IncidenceNetwork
