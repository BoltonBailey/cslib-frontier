/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.SatisfiabilityHypothesis
public import CslibFrontier.Computability.Complexity.Problems.Hamiltonian.Plesnik.CNF
import Mathlib.Tactic.Linarith

/-!
# The exponent transfer for Plesník's graph construction

The polynomial-time compiler and its quadratic vertex bounds give the transfer
step of [MITHardnessGroup2026SH, Theorem 3.1] for graph classes containing the
Plesník outputs. The solver uses the ordinary listed-graph encoding and counts
listed vertices.
-/

public section

namespace Cslib.Complexity.Plesnik

open Cslib.Logic.PL Turing.MultiTapeTM

private theorem quadratic_size (φ : CNF ℕ) :
    1044 * φ.length ^ 2 + 546 * φ.length + 5028 ≤ 5028 * (φ.numVars + φ.length + 1) ^ 2 := by
  have h := Nat.pow_le_pow_left (show φ.length + 1 ≤ φ.numVars + φ.length + 1 by omega) 2
  calc
    _ ≤ 5028 * (φ.length + 1) ^ 2 := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ h

/-- Under SH, every listed-graph language agreeing with Hamiltonicity on the directed
or split-undirected Plesník outputs has no power-exponential solver below exponent one half. -/
theorem not_decidableInPowerExpTime_of_agreesOn_outputs (hSH : SH) (L : Set Graph)
    (undirected : Bool) {p : ℝ} (hp : 0 < p) (hp₂ : p < 1 / 2)
    (agrees : ∀ φ, let G := if undirected then (reduce φ).split else reduce φ
      G ∈ L ↔ G ∈ (if undirected then HamCycle else DirHamCycle)) :
    ¬DecidableInPowerExpTime L encGraph (fun G => G.vertices.length) p := by
  let f (φ : CNF ℕ) := if undirected then (reduce φ).split else reduce φ
  intro solver
  apply (SH_iff_KSAT (k := 3) le_rfl).mp hSH (2 * p) (by positivity) (by linarith)
  rw [KSAT_three]
  have hf : ComputableInPolyTime f encCNF encGraph := by
    cases undirected
    · exact computableInPolyTime_reduce
    · exact Graph.computableInPolyTime_split.comp computableInPolyTime_reduce
  refine solver.of_polyTime_reduction (b := 2) hf ?_ (K := 15084) ?_ (by norm_num) hp.le
  · intro φ
    have hm : f φ ∈ (if undirected then HamCycle else DirHamCycle) ↔ φ ∈ ThreeSAT := by
      cases undirected
      · exact reduce_mem_iff φ
      · exact split_reduce_mem_iff φ
    exact ((agrees φ).trans hm).symm
  · intro φ
    have hspl : (f φ).vertices.length ≤ 3 * (reduce φ).vertices.length := by
      cases undirected
      · change (reduce φ).vertices.length ≤ 3 * (reduce φ).vertices.length
        omega
      · exact (Graph.length_split_fst _).le
    have hs := ((Nat.mul_le_mul_left 3 (reduce_vertices_le φ)).trans
      (Nat.mul_le_mul_left 3 (quadratic_size φ)))
    have hpos : 1 ≤ (φ.numVars + φ.length + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    have hbound : (f φ).vertices.length + 1 ≤ 15085 * (φ.numVars + φ.length + 1) ^ 2 := by
      have := hspl.trans hs
      omega
    rw [Real.rpow_two]
    exact_mod_cast hbound

end Cslib.Complexity.Plesnik
