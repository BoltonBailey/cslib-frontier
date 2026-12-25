/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.PPoly.Closure
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Image
import CslibFrontier.Computability.Complexity.Classes.Oracle.BennettGill
import CslibFrontier.Computability.Complexity.Classes.Oracle.Hemachandra
import CslibFrontier.Computability.Complexity.Classes.Oracle.PartialOracle
import CslibFrontier.Computability.Complexity.Classes.PH.Delta
import CslibFrontier.Computability.Complexity.Classes.PH.LowHierarchy
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Init
import CslibFrontier.Tactic.PolyTime

/-!
# Oracle Basic Witnesses (Bennett-Gill, Partial Oracles, Hemachandra, and Low/High Hierarchies)

Consolidated concrete witnesses for Bennett-Gill random oracles, partial oracle definiteness,
Hemachandra's theorem (`P^{NP[O(log n)]} = P^{NP}_{tt}`), `AM` closure boundaries,
Schöning's low/high hierarchies in `NP`, and `DeltaP` / `ThetaP`.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.BennettGill

open Cslib.Complexity _root_.Turing.MultiTapeTM

example : [true] ∈ oracleOf (fun w => w.length == 1) := rfl

example : decide ([true, false] ∈ oracleOf (fun w => w.length == 1)) = false := by
  rw [decide_mem_oracleOf]
  rfl

example : bennettGillQuery [false] 0 ≠ bennettGillQuery [true] 0 := by
  intro h
  have hp := @bennettGillQuery_injective ([false], 0) ([true], 0) h
  simp at hp

example : [true, true, true] ∈ bennettGillLanguage (Set.univ : Set (List Bool)) := by
  refine ⟨1, rfl, [false], rfl, fun i hi => ?_⟩
  rcases i with _ | _ | _ | i <;> [simp; simp; simp; (simp at hi; omega)]

example : [false, true] ∉ bennettGillLanguage (Set.univ : Set (List Bool)) := by
  rintro ⟨n, hn, -⟩
  simp only [List.length_cons, List.length_nil] at hn
  omega

example (A : Set (List Bool)) : bennettGillLanguage A ∈ NPWithOracle A encBits :=
  bennettGillLanguage_mem_NPWithOracle A

example : randomOracleMeasure Set.univ = 1 :=
  MeasureTheory.measure_univ

example : ∃ ω : OracleSpace,
    bennettGillLanguage (oracleOf ω) ∉ PWithOracle (oracleOf ω) encBits ∧
    PWithOracle (oracleOf ω) encBits ⊂ NPWithOracle (oracleOf ω) encBits := by
  have h1 := ae_bennettGillLanguage_notMem_PWithOracle
  have h2 := ae_PWithOracle_ssubset_NPWithOracle
  exact (h1.and h2).exists

/-- A random oracle gives another proof that some oracle separates `NP` from `coNP`
(`exists_NPWithOracle_ne_coNPWithOracle`, proved there by stages). -/
example : ∃ B : Set (List Bool), NPWithOracle B encBits ≠ coNPWithOracle B encBits :=
  let ⟨ω, hω⟩ := ae_NPWithOracle_ne_coNPWithOracle.exists
  ⟨oracleOf ω, hω⟩

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.BennettGill

namespace CslibFrontierTests.PartialOracle

open Cslib Cslib.Complexity

/-- Request the word `[true]` and return the answer. -/
def ask : WordQueryComp Unit (List Bool) := OracleComp.query ((), [true])

/-- The nowhere-defined partial oracle. -/
def undefinedOracle : PartialOracle := fun _ => none

/-- The partial oracle defined only on `[true]`, answering *yes*. -/
def yesOracle : PartialOracle := fun u => if u = [true] then some true else none

example : OracleComp.interpret (m := Id) (languageOracle undefinedOracle.toSet) ask = [false] := by
  simp [ask, undefinedOracle, languageOracle, PartialOracle.toSet]

example : ¬ undefinedOracle.IsDefinite ask := by
  intro h
  simpa [undefinedOracle] using h ((), [true]) (by simp [ask])

example : undefinedOracle.Extends yesOracle := fun _ _ h => by simp [undefinedOracle] at h

example : OracleComp.interpret (m := Id) (languageOracle yesOracle.toSet) ask = [true] := by
  simp [ask, yesOracle, languageOracle, PartialOracle.toSet]

example : yesOracle.IsDefinite ask := by
  intro q hq
  simp only [ask, OracleComp.queriesWith_query, List.mem_singleton] at hq
  simp [hq, yesOracle]

/-- The total oracle of `{[true]}` extends `yesOracle`, so the definite run keeps its result. -/
example : OracleComp.interpret (m := Id) (languageOracle (PartialOracle.ofSet {[true]}).toSet) ask =
    OracleComp.interpret (m := Id) (languageOracle yesOracle.toSet) ask := by
  refine (PartialOracle.IsDefinite.interpret_eq_of_extends ?_ ?_).1
  · intro q hq
    simp only [ask, OracleComp.queriesWith_query, List.mem_singleton] at hq
    simp [hq, yesOracle]
  · intro u b h
    simp only [yesOracle] at h
    split_ifs at h with hu
    cases h
    simp [PartialOracle.ofSet, hu]

end CslibFrontierTests.PartialOracle

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.Hemachandra

open Cslib Cslib.Complexity Cslib.Logic.PL _root_.Turing.MultiTapeTM

/-- Pairs of CNF formulas where exactly one formula is satisfiable (non-monotone XOR over `SAT`). -/
private def xorSAT : Set (CNF ℕ × CNF ℕ) :=
  {p | (p.1 ∈ SAT) ≠ (p.2 ∈ SAT)}

private theorem sat_unitTrue : ([[(0, true)]] : CNF ℕ) ∈ SAT :=
  ⟨fun _ => true, by simp [CNF.eval, Clause.eval, Literal.eval]⟩

private theorem notMem_sat_emptyClause : ([[]] : CNF ℕ) ∉ SAT := by
  rintro ⟨σ, hσ⟩
  simp [CNF.eval, Clause.eval] at hσ

/-- Positive and negative membership witnesses for `xorSAT`. -/
example :
    (([[(0, true)]], [[]]) : CNF ℕ × CNF ℕ) ∈ xorSAT ∧
    (([[(0, true)]], [[(0, true)]]) : CNF ℕ × CNF ℕ) ∉ xorSAT ∧
    (([[]], [[]]) : CNF ℕ × CNF ℕ) ∉ xorSAT := by
  refine ⟨?_, ?_, ?_⟩
  · simp [xorSAT, sat_unitTrue, notMem_sat_emptyClause]
  · simp [xorSAT, sat_unitTrue]
  · simp [xorSAT, notMem_sat_emptyClause]

/-- A non-monotone 2-query truth-table reduction places `xorSAT` in `PNPLog`, `PNPtt`, and the
single-oracle `O(log n)`-query class relative to `encCNF '' SAT`. -/
example :
    xorSAT ∈ PNPLog (encProd encCNF encCNF) ∧
    xorSAT ∈ PNPtt (encProd encCNF encCNF) ∧
    xorSAT ∈ ⋃ c : ℕ, PWithOracleQueries (encCNF '' SAT)
      (fun n => c * Nat.log 2 n + c) (encProd encCNF encCNF) := by
  have htt : PolyTimeTruthTableReducible (encProd encCNF encCNF) encCNF xorSAT SAT := by
    refine ⟨fun _ => 2, fun x => if x.2 = 0 then x.1.1 else x.1.2,
      fun x => x.2.getD 0 false != x.2.getD 1 false, ⟨by polytime, by polytime, by polytime⟩,
      fun ⟨φ, ψ⟩ => ?_⟩
    simp only [xorSAT, Set.mem_ofPred_eq, truthTableAnswers, List.ofFn_succ, List.ofFn_zero,
      Fin.val_zero, Fin.val_succ, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Set.mem_preimage, List.getD_cons_zero, List.getD_cons_succ, bne_iff_ne]
    by_cases hφ : φ ∈ SAT <;> by_cases hψ : ψ ∈ SAT <;> simp [hφ, hψ]
  have hlog : xorSAT ∈ PNPLog (encProd encCNF encCNF) := by
    rw [PNPLog_eq_setOf_polyTimeTruthTableReducible_SAT]
    exact htt
  have hnp : NPComplete encBits (encCNF '' SAT) :=
    ⟨image_SAT_mem_NP, fun _ enc L hL =>
      (CookLevin.SAT_npHard enc L hL).trans
        ⟨encCNF, .of_eq fun _ => rfl, fun φ => encCNF.injective.mem_set_image.symm⟩⟩
  refine ⟨hlog, PNPLog_eq_PNPtt _ ▸ hlog, ?_⟩
  rwa [← PNPLog_eq_iUnion_PWithOracleQueries_of_npComplete hnp]

/-- Empty-query (`r = 0`) boundary witness for `PWithParallelQueries` vs. truth-table reducibility:
the input-dependent language `{w | w.headD false = true}` lies in both classes for every oracle `A`,
with concrete positive (`[true]`) and negative (`[false]`, `[]`) instances. -/
example (A : Set (List Bool)) :
    let L : Set (List Bool) := {w | w.headD false = true}
    [true] ∈ L ∧ [false] ∉ L ∧ [] ∉ L ∧
      L ∈ PWithParallelQueries A encBits ∧
      PolyTimeTruthTableReducible encBits encBits L A := by
  intro L
  have hpar : L ∈ PWithParallelQueries A encBits :=
    ⟨fun _ => [], fun x => x.1.headD false, by polytime, by polytime, fun _ => Iff.rfl⟩
  have htt : PolyTimeTruthTableReducible encBits encBits L A := by
    rwa [PWithParallelQueries_eq_setOf_polyTimeTruthTableReducible] at hpar
  exact ⟨rfl, by simp [L], by simp [L], hpar, htt⟩

/-- Closure of `PNPLog = PNPtt` under truth-table reductions: `OddMaxSATᶜ` truth-table reduces to
`OddMaxSAT`, hence lies in `PNPtt encCNF` and truth-table reduces to `SAT`, with concrete boundary
witnesses `[] ∈ OddMaxSATᶜ` (score `0`) and `[[(0, true)]] ∉ OddMaxSATᶜ` (score `1`). -/
example :
    ([] : CNF ℕ) ∈ OddMaxSATᶜ ∧ ([[(0, true)]] : CNF ℕ) ∉ OddMaxSATᶜ ∧
      OddMaxSATᶜ ∈ PNPtt encCNF ∧
      PolyTimeTruthTableReducible encCNF encCNF OddMaxSATᶜ SAT := by
  have h0 : ([] : CNF ℕ) ∉ OddMaxSAT := by
    rw [mem_OddMaxSAT, Nat.eq_zero_of_le_zero (MaxSAT.maxClauseScore_spec []).1]
    decide
  have h1 : ([[(0, true)]] : CNF ℕ) ∈ OddMaxSAT := by
    rw [mem_OddMaxSAT]
    have hspec := MaxSAT.maxClauseScore_spec [[(0, true)]]
    have hge : 1 ≤ MaxSAT.maxClauseScore [[(0, true)]] := by
      simpa [Clause.eval, Literal.eval] using hspec.2.2 (fun _ => true)
    have hle : MaxSAT.maxClauseScore [[(0, true)]] ≤ 1 := hspec.1
    have heq : MaxSAT.maxClauseScore [[(0, true)]] = 1 := le_antisymm hle hge
    rw [heq]
    decide
  have hmem : OddMaxSATᶜ ∈ PNPLog encCNF :=
    (PolyTimeTruthTableReducible.refl encCNF OddMaxSAT).compl_left.mem_PNPLog OddMaxSAT_mem_PNPLog
  refine ⟨h0, not_not.mpr h1, PNPLog_eq_PNPtt _ ▸ hmem, ?_⟩
  rwa [PNPLog_eq_setOf_polyTimeTruthTableReducible_SAT] at hmem

/-- Query-preserving oracle monotonicity (`PWithOracleQueries_subset`) on concrete singleton
oracles: bit-flip reduces `{[true]}` to `{[false]}` and transfers `1`-query decidability with exact
bound `1`. -/
example :
    let A : Set (List Bool) := {[true]}
    let B : Set (List Bool) := {[false]}
    [true] ∈ A ∧ [false] ∉ A ∧ [false] ∈ B ∧ [true] ∉ B ∧
      A ∈ PWithOracleQueries B (fun _ => 1) encBits := by
  intro A B
  have hred : PolyTimeReducible encBits encBits A B := by
    refine ⟨fun w => w.map (!·), by polytime, fun w => ?_⟩
    cases w with
    | nil => simp [A, B]
    | cons b t =>
      cases b <;> cases t <;> simp [A, B]
  have hself : A ∈ PWithOracleQueries A (fun _ => 1) encBits :=
    mem_PWithOracleQueries_of_reduction (req := id) .id' fun _ => Iff.rfl
  exact ⟨rfl, by simp [A], rfl, by simp [B], hred.PWithOracleQueries_subset encBits hself⟩

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.Hemachandra

namespace CslibFrontierTests.LowHierarchy

open Cslib.Circuits.Boolean Cslib.Complexity _root_.Turing.MultiTapeTM

private theorem singleton_true_mem_P : ({[true]} : Set (List Bool)) ∈ P encBits :=
  ⟨fun w => decide (w = [true]), by fun_prop, fun _ => by simp⟩

private theorem image_SAT_mem_HighP_zero : encCNF '' SAT ∈ HighP 0 :=
  mem_HighP_zero_iff_SAT_mem_PWithOracle.mpr
    ⟨image_SAT_mem_NP,
      (show PolyTimeReducible encCNF encBits SAT (encCNF '' SAT) from
        ⟨encCNF, by fun_prop, fun _ => by simp [encCNF.injective.eq_iff]⟩).mem_PWithOracle
        (mem_PWithOracle_self _)⟩

example : ({[true]} : Set (List Bool)) ∈ LowP 0 :=
  LowP_zero.symm ▸ singleton_true_mem_P

example : ({[true]} : Set (List Bool)) ∈ LowP 1 :=
  LowP_one.symm ▸ ⟨P_subset_NP singleton_true_mem_P, P_subset_coNP singleton_true_mem_P⟩

example : SigmaPWithOracle ({[true]} : Set (List Bool)) 2 encCNF = SigmaP 2 encCNF :=
  SigmaPWithOracle_eq_SigmaP_of_mem_LowP
    (NP_inter_SPARSE_subset_LowP_two
      ⟨P_subset_NP singleton_true_mem_P, (Set.finite_singleton [true]).mem_SPARSE⟩) encCNF

example : SigmaPWithOracle ({[true]} : Set (List Bool)) 3 encCNF = SigmaP 3 encCNF :=
  SigmaPWithOracle_eq_SigmaP_of_mem_LowP
    (NP_inter_PPolyOn_subset_LowP_three
      ⟨P_subset_NP singleton_true_mem_P, P_subset_PPolyOn singleton_true_mem_P⟩) encCNF

example : SigmaPWithOracle (encGraphIsomorphism '' GraphIsomorphism) 2 encCNF = SigmaP 2 encCNF :=
  SigmaPWithOracle_eq_SigmaP_of_mem_LowP image_GraphIsomorphism_mem_LowP_two encCNF

example (hPH : PH encBits ≠ SigmaP 2 encBits) :
    encGraphIsomorphism '' GraphIsomorphism ∉ HighP 2 := fun hHigh =>
  hPH (PH_eq_SigmaP_of_mem_LowP_inter_HighP ⟨image_GraphIsomorphism_mem_LowP_two, hHigh⟩ encBits)

example : SigmaPWithOracle (encCNF '' SAT) 1 encBits = SigmaP 2 encBits :=
  SigmaPWithOracle_eq_SigmaP_succ_of_mem_HighP le_rfl
    (HighP_mono (Nat.zero_le 1) image_SAT_mem_HighP_zero) encBits

example (hPH : PH encBits ≠ SigmaP 0 encBits) : encCNF '' SAT ∉ LowP 0 := fun hLow =>
  Set.disjoint_left.mp (disjoint_LowP_HighP_iff.mpr hPH) hLow image_SAT_mem_HighP_zero

example : (Set.univ : Set (List Bool)) ∈ AM encBits := by
  have h := mem_AM_of_forall_lt (enc := encBits) (N := fun _ => 0) (by fun_prop)
    (NP_subset_AM (P_subset_NP (empty_mem_P (enc := encProd encBits encUnary))))
  convert h using 1
  ext w
  simp

example : ({[true]} : Set (List Bool)) ∈ AM encBits := by
  convert union_mem_AM_of_mem_P singleton_true_mem_P
    (NP_subset_AM (P_subset_NP (empty_mem_P (enc := encBits)))) using 1
  simp

end CslibFrontierTests.LowHierarchy

namespace CslibFrontierTests.PH.Delta

open Cslib.Complexity _root_.Turing.MultiTapeTM

private theorem singleton_true_mem_P : ({[true]} : Set (List Bool)) ∈ P encBits :=
  ⟨fun w => decide (w = [true]), by fun_prop, fun _ => by simp⟩

/-- Unconditional identifications and inclusions for `Θₖᴾ` and `Δₖᴾ`:
`Δ₀ᴾ = Θ₀ᴾ = P`, `Δ₂ᴾ = P^{NP}`, `Θ₂ᴾ = PNPLog`, `Θ₃ᴾ = P^{NP^{NP}[O(log n)]} ⊆ Δ₃ᴾ = P^{NP^{NP}}
⊆ Σ₃ᴾ ∩ Π₃ᴾ ⊆ PH`. -/
example :
    DeltaP 0 encBits = P encBits ∧
      ThetaP 0 encBits = P encBits ∧
      DeltaP 2 encBits = (⋃ A ∈ NP encBits, PWithOracle A encBits) ∧
      ThetaP 2 encBits = PNPLog encBits ∧
      ThetaP 3 encBits =
        (⋃ A ∈ (⋃ B ∈ NP encBits, NPWithOracle B encBits),
          ⋃ c : ℕ, PWithOracleQueries A (fun n => c * Nat.log 2 n + c) encBits) ∧
      DeltaP 3 encBits =
        (⋃ A ∈ (⋃ B ∈ NP encBits, NPWithOracle B encBits), PWithOracle A encBits) ∧
      ThetaP 3 encBits ⊆ DeltaP 3 encBits ∧
      DeltaP 3 encBits ⊆ SigmaP 3 encBits ∩ PiP 3 encBits ∧
      ThetaP 3 encBits ⊆ PH encBits ∧
      DeltaP 3 encBits ⊆ PH encBits :=
  ⟨DeltaP_zero encBits, ThetaP_zero encBits, DeltaP_two encBits, ThetaP_two encBits,
    ThetaP_three_eq_iUnion_NPWithOracle encBits, DeltaP_three_eq_iUnion_NPWithOracle encBits,
    ThetaP_subset_DeltaP 3 encBits, DeltaP_succ_subset_SigmaP_inter_PiP 2 encBits,
    ThetaP_subset_PH 3 encBits, DeltaP_subset_PH 3 encBits⟩

/-- Concrete membership check: `{[true]} ∈ P ⊆ Σ₂ᴾ ⊆ Θ₃ᴾ ⊆ Δ₃ᴾ`, and both `Θ₃ᴾ` and `Δ₃ᴾ` are
closed under complement. -/
example :
    ({[true]} : Set (List Bool)) ∈ ThetaP 3 encBits ∧
      ({[true]} : Set (List Bool))ᶜ ∈ ThetaP 3 encBits ∧
      ({[true]} : Set (List Bool)) ∈ DeltaP 3 encBits ∧
      ({[true]} : Set (List Bool))ᶜ ∈ DeltaP 3 encBits := by
  have hS2 : ({[true]} : Set (List Bool)) ∈ SigmaP 2 encBits :=
    SigmaP_subset_SigmaP_succ 1 (SigmaP_one ▸ P_subset_NP singleton_true_mem_P)
  have hT3 : ({[true]} : Set (List Bool)) ∈ ThetaP 3 encBits :=
    SigmaP_union_PiP_subset_ThetaP_succ 2 encBits (Or.inl hS2)
  have hD3 : ({[true]} : Set (List Bool)) ∈ DeltaP 3 encBits :=
    ThetaP_subset_DeltaP 3 encBits hT3
  exact ⟨hT3, compl_mem_ThetaP hT3, hD3, compl_mem_DeltaP hD3⟩

/-- Base-level (`k = 0`) inclusion: the difference hierarchy over `Σ₀ᴾ = P` and `Σ₀ᴾ ∪ Π₀ᴾ` lie
in `Θ₁ᴾ` without any `1 ≤ k` side condition. -/
example (m : ℕ) :
    differenceHierarchy (SigmaP 0 encBits) m ⊆ ThetaP 1 encBits ∧
      SigmaP 0 encBits ∪ PiP 0 encBits ⊆ ThetaP 1 encBits :=
  ⟨differenceHierarchy_SigmaP_subset_ThetaP_succ 0 encBits m,
    SigmaP_union_PiP_subset_ThetaP_succ 0 encBits⟩

end CslibFrontierTests.PH.Delta
