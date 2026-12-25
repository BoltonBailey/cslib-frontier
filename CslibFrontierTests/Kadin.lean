/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.BooleanHierarchy.ChangKadin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

/-! Clients for Kadin's and Chang–Kadin's polynomial-hierarchy collapse theorems. -/

namespace CslibFrontierTests.Kadin

open Cslib.Complexity Turing.MultiTapeTM Polynomial

private abbrev sampleE : Set (List Bool × List Bool) :=
  {y | y.2.headD false = true}

private theorem sampleE_mem_NP : sampleE ∈ NP (encProd encBits encBits) :=
  mem_NP.2 ⟨0, fun x => x.1.2.headD false, by fun_prop, fun _ => by simp [sampleE]⟩

/-- The `kadinChain` built from a concrete `NP` language lies in `BH r` at every level `r`. -/
example (r : ℕ) :
    kadinChain encBits (1 : ℕ[X]) sampleE r ∈ BH (encProd encBits encBits) r :=
  kadinChain_mem_BH sampleE_mem_NP r

/-- The `allWordsIn` block predicate built from a concrete `NP` language lies in `NP`. -/
example (d : ℕ) :
    allWordsIn encBits (1 : ℕ[X]) sampleE d ∈ NP (encProd encBits encBits) :=
  allWordsIn_mem_NP sampleE_mem_NP d

/-- Concrete witness check: at level `2`, the two-bit word `[false, true]` belongs to
`kadinChain encBits 1 sampleE 2` because its second `1`-bit block `[true]` is in `sampleE` while its
first `1`-bit block `[false]` is not in `kadinChain encBits 1 sampleE 1`. -/
example : ([], [false, true]) ∈ kadinChain encBits (1 : ℕ[X]) sampleE 2 := by
  have hsplit : ([false, true] : List Bool) = [false] ++ [true] := rfl
  rw [hsplit]
  have h1 : ([false] : List Bool).length =
      (1 • (1 : ℕ[X])).eval (encBits ([] : List Bool)).length := by
    simp
  rw [mem_kadinChain_succ_append h1]
  refine ⟨rfl, ?_⟩
  have h0 : ([] : List Bool).length =
      (0 • (1 : ℕ[X])).eval (encBits ([] : List Bool)).length := by
    simp
  simpa [sampleE] using (mem_kadinChain_succ_append (E := sampleE) (y := [false]) h0).not.mpr
    (by simp [sampleE])

/-- Concrete witness check for `allWordsIn`: `[true, true]` has both `1`-bit blocks in `sampleE`. -/
example : ([], [true, true]) ∈ allWordsIn encBits (1 : ℕ[X]) sampleE 2 := by
  have hsplit : ([true, true] : List Bool) = [true] ++ [true] := rfl
  rw [hsplit]
  have h1 : ([true] : List Bool).length = (1 : ℕ[X]).eval (encBits ([] : List Bool)).length := by
    simp
  rw [mem_allWordsIn_succ_append h1]
  refine ⟨rfl, ?_⟩
  simpa using (mem_allWordsIn_succ_append (E := sampleE) (d := 0) (z := []) h1).mpr
    ⟨rfl, by simp [allWordsIn]⟩

/-- Every `BH` language over an arbitrary encoding polynomial-time many-one reduces to
`BH encBits`. -/
example (r : ℕ) :
    ∃ B ∈ BH encBits r,
      PolyTimeReducible (encProd encBits encBits) encBits
        (kadinChain encBits (1 : ℕ[X]) sampleE r) B :=
  exists_mem_BH_encBits_and_polyTimeReducible (kadinChain_mem_BH sampleE_mem_NP r)

/-- Kadin's level-3 collapse at a fixed instance encoding. -/
example {k : ℕ} (h : coBH (encProd encBits encBits) k ⊆ BH (encProd encBits encBits) k) :
    SigmaP 3 encBits = PiP 3 encBits :=
  SigmaP_three_eq_PiP_three_of_coBH_subset_BH h

/-- Kadin's full PH collapse from `coBH encBits k ⊆ BH encBits k`. -/
example {k : ℕ} (h : coBH encBits k ⊆ BH encBits k) :
    PH encBits = SigmaP 3 encBits :=
  PH_eq_SigmaP_three_of_coBH_subset_BH h

/-- Kadin's full PH collapse from `BH encBits (k + 1) = BH encBits k`. -/
example {k : ℕ} (h : BH encBits (k + 1) = BH encBits k) :
    PH encBits = SigmaP 3 encBits :=
  PH_eq_SigmaP_three_of_BH_succ_eq h

/-- Kadin's collapse from `DP encBits = coDP encBits`. -/
example (h : DP encBits = coDP encBits) :
    PH encBits = SigmaP 3 encBits :=
  PH_eq_SigmaP_three_of_DP_eq_coDP h

/-- Kadin's collapse from `SATUNSAT ∈ coDP`. -/
example (h : SATUNSAT ∈ coDP (encProd encCNF encCNF)) :
    PH encBits = SigmaP 3 encBits :=
  PH_eq_SigmaP_three_of_SATUNSAT_mem_coDP h

/-- Concrete level-2 (`coDP ⊆ DP`) witness for Kadin's `UNSAT ∈ NP/poly` and sparse-oracle
constructions (`∃ S ∈ SPARSE, coNP ⊆ NP^S`), deriving `UNSAT ∈ NP^S` directly. -/
example (h : coDP encBits ⊆ DP encBits) :
    UNSAT ∈ NPPoly encCNF ∧
      ∃ S ∈ SPARSE encBits, UNSAT ∈ NPWithOracle S encCNF := by
  have hBH : coBH encBits 2 ⊆ BH encBits 2 := by simpa [coBH_two, BH_two] using h
  obtain ⟨S, hS, hcoNP⟩ := exists_mem_SPARSE_coNP_subset_NPWithOracle_of_coBH_subset_BH hBH
  exact ⟨UNSAT_mem_NPPoly_of_coBH_subset_BH hBH, S, hS, hcoNP encCNF (by
    rw [← compl_SAT, mem_coNP, compl_compl]
    exact SAT.mem_NP)⟩

/-- Boundary witness at `k = 0` (`coBH 0 ⊆ BH 0`) and `k = 1` (`coNP ⊆ NP`): both yield
`∃ S ∈ SPARSE, coNP ⊆ NP^S`. -/
example (h0 : coBH encBits 0 ⊆ BH encBits 0) (h1 : coNP encBits ⊆ NP encBits) :
    (∃ S ∈ SPARSE encBits, coNP encBits ⊆ NPWithOracle S encBits) ∧
      (∃ S ∈ SPARSE encBits, coNP encBits ⊆ NPWithOracle S encBits) := by
  obtain ⟨S₀, hS₀, h₀⟩ := exists_mem_SPARSE_coNP_subset_NPWithOracle_of_coBH_subset_BH h0
  have hBH1 : coBH encBits 1 ⊆ BH encBits 1 := by simpa [coBH_one, BH_one] using h1
  obtain ⟨S₁, hS₁, h₁⟩ := exists_mem_SPARSE_coNP_subset_NPWithOracle_of_coBH_subset_BH hBH1
  exact ⟨⟨S₀, hS₀, h₀ encBits⟩, ⟨S₁, hS₁, h₁ encBits⟩⟩

/-- Direct unfolding check at callers: `Θ₃ᴾ = P^{NP^{SAT}[O(log n)]}` and
`Δ₃ᴾ = P^{NP^{SAT}}` follow by unfolding `ThetaP`/`DeltaP` with `SigmaP_two_eq_NPWithOracle_SAT`. -/
example :
    ThetaP 3 encBits =
      (⋃ A ∈ NPWithOracle (encCNF '' SAT) encBits,
        ⋃ c : ℕ, PWithOracleQueries A (fun n => c * Nat.log 2 n + c) encBits) ∧
    DeltaP 3 encBits =
      (⋃ A ∈ NPWithOracle (encCNF '' SAT) encBits, PWithOracle A encBits) := by
  refine ⟨?_, ?_⟩
  · rw [ThetaP, SigmaP_two_eq_NPWithOracle_SAT encBits]
  · rw [DeltaP, SigmaP_two_eq_NPWithOracle_SAT encBits]

/-- Deeper Boolean-hierarchy collapse from `coBH encBits k ⊆ BH encBits k`: `PH` collapses to
`differenceHierarchy (SigmaP 2) (2 * k - 1)`, the Boolean closure of `Σ₂ᴾ`,
`Θ₃ᴾ = P^{NP^{NP}[O(log n)]}`, `Δ₃ᴾ`, and constant-query `P^{Σ₂SAT[2k - 1]}`. -/
example {k : ℕ} (h : coBH encBits k ⊆ BH encBits k) :
    PH encBits = differenceHierarchy (SigmaP 2 encBits) (2 * k - 1) ∧
      PH encBits = (⋃ m, differenceHierarchy (SigmaP 2 encBits) m) ∧
      PH encBits = ThetaP 3 encBits ∧
      PH encBits = DeltaP 3 encBits ∧
      PH encBits ⊆ PWithOracleQueries (encQBF '' SigmaSAT 2) (fun _ => 2 * k - 1) encBits :=
  ⟨PH_eq_differenceHierarchy_SigmaP_two_of_coBH_subset_BH h encBits,
    PH_eq_iUnion_differenceHierarchy_SigmaP_two_of_coBH_subset_BH h encBits,
    PH_eq_ThetaP_three_of_coBH_subset_BH h encBits,
    PH_eq_DeltaP_three_of_coBH_subset_BH h encBits,
    PH_subset_PWithOracleQueries_SigmaSAT_two_of_coBH_subset_BH h encBits⟩

/-- Deeper collapse from `BH (k + 1) = BH k` into `Θ₃ᴾ` and `Δ₃ᴾ`. -/
example {k : ℕ} (hBH : BH encBits (k + 1) = BH encBits k) :
    PH encBits = ThetaP 3 encBits ∧ PH encBits ⊆ DeltaP 3 encBits :=
  ⟨PH_eq_ThetaP_three_of_BH_succ_eq hBH encBits,
    (PH_eq_ThetaP_three_of_BH_succ_eq hBH encBits).subset.trans (ThetaP_subset_DeltaP 3 encBits)⟩

/-- Deeper collapse from `DP = coDP` into `Θ₃ᴾ`, `Δ₃ᴾ`, and `P^{Σ₂SAT[3]}`. -/
example (hDP : DP encBits = coDP encBits) :
    PH encBits = ThetaP 3 encBits ∧ PH encBits = DeltaP 3 encBits ∧
      PH encBits ⊆ PWithOracleQueries (encQBF '' SigmaSAT 2) (fun _ => 3) encBits := by
  have hcoDP : coBH encBits 2 ⊆ BH encBits 2 := by rw [coBH_two, BH_two, hDP]
  exact ⟨PH_eq_ThetaP_three_of_DP_eq_coDP hDP encBits,
    PH_eq_DeltaP_three_of_coBH_subset_BH hcoDP encBits,
    PH_subset_PWithOracleQueries_SigmaSAT_two_of_coBH_subset_BH hcoDP encBits⟩

/-- Deeper collapse from `SATUNSAT ∈ coDP` into `Θ₃ᴾ` and `Δ₃ᴾ`. -/
example (hSAT : SATUNSAT ∈ coDP (encProd encCNF encCNF)) :
    PH encBits = ThetaP 3 encBits ∧ PH encBits ⊆ DeltaP 3 encBits :=
  ⟨PH_eq_ThetaP_three_of_SATUNSAT_mem_coDP hSAT encBits,
    (PH_eq_ThetaP_three_of_SATUNSAT_mem_coDP hSAT encBits).subset.trans
      (ThetaP_subset_DeltaP 3 encBits)⟩

/-- Boundary witnesses: at `k = 0` on the empty domain `Empty` (no `Nonempty` assumption needed),
and at `k = 1` (`coNP ⊆ NP`), `PH` collapses to `differenceHierarchy (SigmaP 2) 1 = Σ₂ᴾ = Θ₃ᴾ`. -/
example (h1 : coNP encBits ⊆ NP encBits) :
    (SigmaP 3 (Function.Embedding.ofIsEmpty : Empty ↪ List Bool) ⊆
        differenceHierarchy (SigmaP 2 (Function.Embedding.ofIsEmpty : Empty ↪ List Bool)) 0) ∧
      PH encBits = SigmaP 2 encBits ∧ PH encBits = ThetaP 3 encBits := by
  have h0 : coBH (encProd (Function.Embedding.ofIsEmpty : Empty ↪ List Bool) encBits) 0 ⊆
      BH (encProd (Function.Embedding.ofIsEmpty : Empty ↪ List Bool) encBits) 0 := by
    intro A _
    have hA : A = ∅ := Set.eq_empty_of_forall_notMem fun x _ => x.1.elim
    exact hA ▸ rfl
  have hBH1 : coBH encBits 1 ⊆ BH encBits 1 := by simpa [coBH_one, BH_one] using h1
  refine ⟨SigmaP_three_subset_differenceHierarchy_SigmaP_two_of_coBH_subset_BH h0, ?_,
    PH_eq_ThetaP_three_of_coBH_subset_BH hBH1 encBits⟩
  simpa [differenceHierarchy_one] using
    PH_eq_differenceHierarchy_SigmaP_two_of_coBH_subset_BH hBH1 encBits

end CslibFrontierTests.Kadin
