/-
Copyright (c) 2026 Johannes Bausch, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.AdviceSeparation
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.MarkedVerifier
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.PermutationSeparation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Permutation-Oracle QMA and Quantum-Advice Witnesses

Consolidated concrete permutation-oracle, subset-verification, and quantum-advice boundary
witnesses.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.OracleQMAPermutationOracle

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

/-- Concrete positive and negative checks for `UnitaryOracleCircuit.IsForwardOnly`. -/
example : UnitaryOracleCircuit.IsForwardOnly [.query ⟨false, some 0, [1, 2]⟩] := by
  intro q hq
  simp only [List.mem_singleton, UnitaryOracleGateCode.query.injEq] at hq
  rw [hq]

example : ¬UnitaryOracleCircuit.IsForwardOnly [.query ⟨true, none, [0]⟩] := by
  intro h
  have := h ⟨true, none, [0]⟩ (List.mem_singleton_self _)
  simp at this

/-- Minimal forward-only verifier that performs no queries and measures qubit `0`. -/
def trivialForwardVerifier : UniformUnitaryOracleVerifierFamily where
  description ℓ := ⟨ℓ + 1, 0, []⟩
  computableInPolyTime_description := by
    open scoped UnitaryOracleCircuitDescription in
    fun_prop
  wellFormed ℓ := ⟨Nat.succ_pos ℓ, Nat.le_succ ℓ, fun _ h => by simp at h⟩

/-- Concrete forward-only check and preservation under `decohereWitness`. -/
example : trivialForwardVerifier.IsForwardOnly ∧
    trivialForwardVerifier.decohereWitness.IsForwardOnly := by
  have hfwd : trivialForwardVerifier.IsForwardOnly := fun _ _ hq => by
    simp [trivialForwardVerifier] at hq
  exact ⟨hfwd, trivialForwardVerifier.isForwardOnly_decohereWitness hfwd⟩

/-- Concrete `DistPermOracle.plant` off-arity invariance and singleton realization on
`trivialForwardVerifier`. -/
example (σ : (k : ℕ) → Equiv.Perm (Fin k → Bool))
    (S : Finset (Equiv.Perm (Fin 1 → Bool))) (hS : S.Nonempty) (x : List Bool) :
    trivialForwardVerifier.expectedAcceptProb ((DistPermOracle.singleton σ).plant 1 S hS) x
        (ket fun _ => false) =
      trivialForwardVerifier.acceptProb (ofPermFamily σ) x (ket fun _ => false) := by
  rw [trivialForwardVerifier.expectedAcceptProb_plant_of_gt (DistPermOracle.singleton σ) x
      (by simp [trivialForwardVerifier, UnitaryOracleCircuit.maxQueryArity]) S hS,
    trivialForwardVerifier.expectedAcceptProb_singleton]

/-- Concrete chaining of forward-only inclusions and involutive collapse on a classical language
oracle. -/
example (A : Set (List Bool)) :
    ForwardQCMAWithUnitaryOracle (languageUnitaryOracle A) encBits ⊆
      QMAWithUnitaryOracle (languageUnitaryOracle A) encBits := by
  rw [← ForwardQMAWithUnitaryOracle_eq_QMAWithUnitaryOracle_of_involutive
    (languageUnitaryOracle_inv A) encBits]
  exact ForwardQCMAWithUnitaryOracle_subset_ForwardQMAWithUnitaryOracle _ _

end CslibFrontierTests.OracleQMAPermutationOracle

namespace CslibFrontierTests.OracleQMAPermutationSeparation

open Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

/-- Concrete singleton distributional permutation oracle consisting of identity permutations. -/
def reflDistOracle : DistPermOracle :=
  DistPermOracle.singleton fun _ => Equiv.refl _

private def flipDistOracle : DistPermOracle :=
  DistPermOracle.singleton bitFlip0

private theorem isPreimage_reflDistOracle : IsPreimageDistOracle reflDistOracle := by
  intro n hn
  left
  exact ⟨targetPrefix n, isSharedYesPreimage_singleton_refl (by omega)⟩

private theorem isPreimage_flipDistOracle : IsPreimageDistOracle flipDistOracle := by
  intro n hn
  right
  intro σ hσ
  obtain rfl := Finset.mem_singleton.mp hσ
  exact isNoPreimagePerm_bitFlip0 (by omega)

/-- Concrete positive and negative membership witnesses for `permPreimageLanguage` on both YES and
NO distributional permutation oracles, including length-`< 6` and non-all-`true` boundary inputs. -/
example :
    List.replicate 6 true ∈ permPreimageLanguage reflDistOracle ∧
    List.replicate 5 true ∉ permPreimageLanguage reflDistOracle ∧
    [true, false, true, true, true, true] ∉ permPreimageLanguage reflDistOracle ∧
    List.replicate 6 true ∉ permPreimageLanguage flipDistOracle := by
  refine ⟨⟨6, le_rfl, rfl, (isPreimage_reflDistOracle 6 le_rfl).resolve_right (fun hno =>
    not_isYes_and_isNo (isYesPreimagePerm_refl (by decide))
      (hno _ (Finset.mem_singleton_self _)))⟩, ?_, ?_, ?_⟩
  · rintro ⟨n, hn, heq, _⟩
    have hlen := congrArg List.length heq
    simp only [List.length_replicate] at hlen
    omega
  · rintro ⟨n, hn, heq, _⟩
    have h1 := congrArg (fun l => l[1]?) heq
    cases n with
    | zero => omega
    | succ k =>
      cases k with
      | zero => omega
      | succ m => simp at h1
  · rintro ⟨n, hn, heq, hyes⟩
    have hlen := congrArg List.length heq
    simp only [List.length_replicate] at hlen
    subst hlen
    exact not_isYesDistPermAt_and_isNoDistPermAt hyes
      (fun σ hσ => (Finset.mem_singleton.mp hσ) ▸ isNoPreimagePerm_bitFlip0 (by omega))

/-- Concrete instantiation of the `ForwardQMA^D` upper bound and unconditional separation. -/
example :
    permPreimageLanguage reflDistOracle ∈
        ForwardQMAWithDistPermOracle reflDistOracle encBits ∧
      ∃ D : DistPermOracle, ∃ L : Set (List Bool),
        L ∈ ForwardQMAWithDistPermOracle D encBits ∧
        L ∉ ForwardQCMAWithDistPermOracle D encBits := by
  refine ⟨permPreimageLanguage_mem_ForwardQMAWithDistPermOracle isPreimage_reflDistOracle, ?_⟩
  obtain ⟨D, hsub, hns⟩ := exists_distPermOracle_forwardQCMA_ssubset_forwardQMA
  rw [Set.not_subset] at hns
  obtain ⟨L, hLq, hLnc⟩ := hns
  exact ⟨D, L, hLq, hLnc⟩

end CslibFrontierTests.OracleQMAPermutationSeparation

namespace CslibFrontierTests.OracleQMASubsetVerification

open Cslib.Quantum Cslib.Complexity

/-- Concrete cardinalities and positive/negative YES/NO classification at `n = 6`. -/
example :
    (targetPrefix 6).card = 8 ∧
    (preimageSet (bitFlip0 6)).card = 8 ∧
    IsYesPreimagePerm (Equiv.refl (Fin 6 → Bool)) ∧
    ¬IsNoPreimagePerm (Equiv.refl (Fin 6 → Bool)) ∧
    IsNoPreimagePerm (bitFlip0 6) ∧
    ¬IsYesPreimagePerm (bitFlip0 6) := by
  have hyes : IsYesPreimagePerm (Equiv.refl (Fin 6 → Bool)) :=
    isYesPreimagePerm_refl (by decide)
  have hno : IsNoPreimagePerm (bitFlip0 6) := isNoPreimagePerm_bitFlip0 (by decide)
  exact ⟨by rw [card_targetPrefix]; decide,
    by rw [card_preimageSet]; decide,
    hyes,
    fun h => not_isYes_and_isNo hyes h,
    hno,
    fun h => not_isYes_and_isNo h hno⟩

/-- Concrete query-count boundary (`ℓ = 5` vs `ℓ = 6`) and forward-only witness for
`subsetPreimageVerifier`. -/
theorem subsetPreimageVerifier_queryCount_witness :
    subsetPreimageVerifier.IsForwardOnly ∧
    (subsetPreimageVerifier.description 5).instructions.queryCount = 0 ∧
    (subsetPreimageVerifier.description 6).instructions.queryCount = 4 :=
  ⟨subsetPreimageVerifier_isForwardOnly,
    by rw [subsetPreimageVerifier_queryCount]; decide,
    by rw [subsetPreimageVerifier_queryCount]; decide⟩

/-- Concrete completeness (`= 1`) on `Equiv.refl`, soundness (`≤ 81 / 256`) on `bitFlip0`, and
zero acceptance on non-all-`true` input at `n = 6`. -/
example :
    (∃ w : Qubits (subsetPreimageVerifier.description (List.replicate 6 true).length).witnessLength,
      ‖w‖ = 1 ∧
      subsetPreimageVerifier.acceptProb (ofPermFamily fun _ => Equiv.refl _)
        (List.replicate 6 true) w = 1) ∧
    (∀ w : Qubits (subsetPreimageVerifier.description (List.replicate 6 true).length).witnessLength,
      ‖w‖ = 1 →
      subsetPreimageVerifier.acceptProb (ofPermFamily bitFlip0) (List.replicate 6 true) w ≤
        81 / 256) ∧
    (∀ w : Qubits (subsetPreimageVerifier.description 6).witnessLength,
      subsetPreimageVerifier.acceptProb (ofPermFamily bitFlip0)
        [true, false, true, true, true, true] w = 0) := by
  have hsub : targetPrefix 6 ⊆ halfZero 6 := by
    have h := isYesPreimagePerm_refl (n := 6) (by decide)
    simpa [IsYesPreimagePerm, preimageSet] using h
  obtain ⟨w, hw, hacc⟩ := subsetPreimageVerifier_completeness (n := 6) le_rfl hsub
    (card_targetPrefix 6)
  refine ⟨⟨w, hw, hacc (ofPermFamily fun _ => Equiv.refl _) (Equiv.refl _) rfl (by
    ext x
    simp [mem_preimageSet])⟩,
    fun w hw => subsetPreimageVerifier_soundness (n := 6) le_rfl (U := ofPermFamily bitFlip0)
      (σ := bitFlip0 6) rfl (isNoPreimagePerm_bitFlip0 (by decide)) w hw,
    fun w => subsetPreimageVerifier_soundness_not_all_true (ofPermFamily bitFlip0)
      [true, false, true, true, true, true] (Or.inr (by decide)) w⟩

/-- Boundary checks for `subsetPreimageVerifier` witness length, width, uncontrolled queries, and
arity-indexed query counts across `ℓ = 0`, `ℓ = 3 < 6`, and `ℓ = 6`. -/
example :
    (subsetPreimageVerifier.description 0).width = 1 ∧
    (subsetPreimageVerifier.description 3).width = 4 ∧
    (subsetPreimageVerifier.description 6).width = 78 ∧
    (subsetPreimageVerifier.description 0).witnessLength = 0 ∧
    (subsetPreimageVerifier.description 3).witnessLength = 0 ∧
    (subsetPreimageVerifier.description 6).witnessLength = 24 ∧
    (subsetPreimageVerifier.description 6).instructions.queryCountAt 6 = 4 ∧
    (subsetPreimageVerifier.description 6).instructions.queryCountAt 5 = 0 ∧
    (subsetPreimageVerifier.description 5).instructions.queryCountAt 5 = 0 ∧
    (∀ q, UnitaryOracleGateCode.query q ∈ (subsetPreimageVerifier.description 6).instructions →
      q.ctrl = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [subsetPreimageVerifier_width]
  · simp [subsetPreimageVerifier_width]
  · simp [subsetPreimageVerifier_width]
  · simp [subsetPreimageVerifier_witnessLength]
  · simp [subsetPreimageVerifier_witnessLength]
  · simp [subsetPreimageVerifier_witnessLength]
  · simp [subsetPreimageVerifier_queryCountAt]
  · simp [subsetPreimageVerifier_queryCountAt]
  · simp [subsetPreimageVerifier_queryCountAt]
  · intro q hq
    exact subsetPreimageVerifier_query_ctrl_none hq

end CslibFrontierTests.OracleQMASubsetVerification

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.Advice

open Cslib.Quantum Cslib.Complexity

-- Concrete bit-concatenation and tensor-product basis witness at `a = 1, w = 3`.
example :
    let s : Fin 1 → Bool := ![true]
    let y : Fin (3 - 1) → Bool := ![false, true]
    concatBits (by decide : 1 ≤ 3) s y = ![true, false, true] ∧
    combineAdviceWitness (by decide : 1 ≤ 3) (ket s) (ket y) = ket ![true, false, true] ∧
    ‖combineAdviceWitness (by decide : 1 ≤ 3) (ket s) (ket y)‖ = 1 := by
  intro s y
  have hcb : concatBits (by decide : 1 ≤ 3) s y = ![true, false, true] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨hcb, ?_, ?_⟩
  · rw [combineAdviceWitness_ket, hcb]
  · rw [norm_combineAdviceWitness, norm_ket, norm_ket, mul_one]

-- Non-vacuous positive witness of `aaronson_kuperberg_query_advice_tradeoff` at `n = 12`, `a = 1`,
-- `m = 1`, `T = 1`, `ε = 1 / 6` (`32 * 1^2 * (1 + 1 + 1) = 96 < (1 / 6)^2 * 2^12 = 1024 / 9`): no
-- 1-query 12-qubit circuit evaluating the same `(s, y)` pair (`a = 1`, `m = 1`, equivalent to a
-- 2-bit untrusted witness) against both `R_{ψ_f}` and the identity oracle can distinguish all
-- `12`-qubit Boolean phase-state reflections from the identity oracle by `1 / 6`.
example :
    let qCircuit : UnitaryOracleCircuit := [.query ⟨false, none, List.range 12⟩]
    let init : (Fin 1 → Bool) → (Fin 1 → Bool) → Qubits 12 := fun s y =>
      ket fun i => if i.val = 0 then s 0 else if i.val = 1 then y 0 else false
    ∃ f : (Fin 12 → Bool) → Bool,
      ∀ (s : Fin 1 → Bool) (y : Fin 1 → Bool),
        |measureProb ((UnitaryOracleCircuit.toCircuit 12
              (plantReflection (fun _ => 1) 12 (phaseState f) (norm_phaseState f)) qCircuit).eval
              (init s y)) (accepting 12) -
          measureProb ((UnitaryOracleCircuit.toCircuit 12 (fun _ => 1) qCircuit).eval
              (init s y)) (accepting 12)| < (1 / 6 : ℝ) := by
  intro qCircuit init
  have hwf : ∀ g ∈ qCircuit, g.WellFormed 12 := by
    intro g hg
    rw [List.mem_singleton.mp hg]
    exact ⟨List.nodup_range, fun w hw => List.mem_range.mp hw, fun _ h => by cases h⟩
  have hcnt : qCircuit.queryCountAt 12 = 1 := by decide
  by_contra hnot
  push Not at hnot
  have hle := aaronson_kuperberg_query_advice_tradeoff (W := 12) (n := 12) (a := 1) (m := 1)
    (V := fun _ => 1) rfl qCircuit hwf init (fun s y => norm_ket _) (by norm_num) hnot
  rw [hcnt] at hle
  norm_num at hle

-- Negative/boundary witness for `aaronson_kuperberg_query_advice_tradeoff`: allowing distinct
-- oracle-dependent advice strings `s_f ≠ s_V` (`a = 1`, `m = 0`, `T = 0`, `ε = 1`) distinguishes
-- every `1`-qubit phase-state reflection `R_{ψ_f}` from `V = 1` with gap `1`, even though
-- `32 * 0^2 * (1 + 0 + 1) = 0 < 1^2 * 2^1` (whereas evaluating the same `(s, y)` yields gap `0`).
example :
    let qCircuit : UnitaryOracleCircuit := []
    let init : (Fin 1 → Bool) → (Fin 0 → Bool) → Qubits 1 := fun s _ => ket (fun _ => s 0)
    qCircuit.queryCountAt 1 = 0 ∧
    (∀ (f : (Fin 1 → Bool) → Bool) (y : Fin 0 → Bool),
      |measureProb ((UnitaryOracleCircuit.toCircuit 1
            (plantReflection (fun _ => 1) 1 (phaseState f) (norm_phaseState f)) qCircuit).eval
            (init ![true] y)) (accepting 1) -
        measureProb ((UnitaryOracleCircuit.toCircuit 1 (fun _ => 1) qCircuit).eval
            (init ![false] y)) (accepting 1)| = (1 : ℝ)) ∧
    (∀ (f : (Fin 1 → Bool) → Bool) (s : Fin 1 → Bool) (y : Fin 0 → Bool),
      |measureProb ((UnitaryOracleCircuit.toCircuit 1
            (plantReflection (fun _ => 1) 1 (phaseState f) (norm_phaseState f)) qCircuit).eval
            (init s y)) (accepting 1) -
        measureProb ((UnitaryOracleCircuit.toCircuit 1 (fun _ => 1) qCircuit).eval
            (init s y)) (accepting 1)| = (0 : ℝ)) := by
  intro qCircuit init
  have hprob (b : Bool) :
      measureProb (ket (fun _ : Fin 1 => b)) (accepting 1) = if b then (1 : ℝ) else 0 := by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, measureProb]
      refine Finset.sum_eq_zero fun z hz => ?_
      have hz0 : z 0 = true := (mem_accepting Nat.one_pos).mp hz
      have hne : z ≠ fun _ => false := fun h => by rw [h] at hz0; cases hz0
      simp only [ket_apply, ite_eq_right hne, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
    · simp only [↓reduceIte, measureProb]
      rw [Finset.sum_eq_single (fun _ : Fin 1 => true)]
      · simp only [ket_apply, ↓reduceIte, norm_one, one_pow]
      · intro z _ hz
        simp only [ket_apply, ite_eq_right hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
      · intro h
        exact absurd ((mem_accepting Nat.one_pos).mpr rfl) h
  refine ⟨rfl, fun f y => ?_, fun f s y => ?_⟩
  · simp only [qCircuit, UnitaryOracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil,
      init, Matrix.cons_val_zero, hprob, ↓reduceIte, Bool.false_eq_true, sub_zero, abs_one]
  · simp only [qCircuit, UnitaryOracleCircuit.toCircuit, List.filterMap_nil, Circuit.eval_nil,
      sub_self, abs_zero]

-- Positive and negative/boundary witness for `markedStateVerifier`: `0` queries at `ℓ = 0`, `1`
-- query at `ℓ = 1`, exact completeness `1` against a planted 1-qubit reflection oracle on `[true]`,
-- and exact soundness `0` for every witness against the identity oracle `U = 1` on `[true]`.
example :
    let Urefl : UnitaryOracle :=
      plantReflection (fun _ => 1) 1 (phaseState fun _ => false) (norm_phaseState _)
    (markedStateVerifier.description 0).instructions.queryCount = 0 ∧
    (markedStateVerifier.description 1).instructions.queryCount = 1 ∧
    (∃ w : Qubits (markedStateVerifier.description [true].length).witnessLength,
      ‖w‖ = 1 ∧ markedStateVerifier.acceptProb Urefl [true] w = 1) ∧
    (∀ w : Qubits (markedStateVerifier.description [true].length).witnessLength,
      markedStateVerifier.acceptProb (fun _ => 1) [true] w = 0) := by
  intro Urefl
  refine ⟨markedStateVerifier_queryCount 0, by simp only [markedStateVerifier_queryCount]; decide,
    markedStateVerifier_acceptProb_yes (n := 1) le_rfl (norm_phaseState _)
      (plantReflection_self _ _ _ _),
    fun w => markedStateVerifier_acceptProb_no_of_one [true] rfl w⟩

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.Advice

namespace CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.AdviceSeparation

open Cslib Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

-- Concrete `blockPair` / `leftHalf` / `rightHalf` round-trip witness at `n = 2`.
example :
    let x : Fin 2 → Bool := ![true, false]
    let z : Fin 2 → Bool := ![false, true]
    leftHalf (blockPair x z) = x ∧ rightHalf (blockPair x z) = z :=
  ⟨leftHalf_blockPair _ _, rightHalf_blockPair _ _⟩

-- Concrete `IsBlockReflectionOracle` and positive / negative / empty-word boundary witnesses for
-- `unitaryBlockMarkedLanguage` at `n = 1` with `g x := x 0`.
example :
    let g1 : (Fin 1 → Bool) → Bool := fun x => x 0
    let ψ1 : Qubits 1 := ket ![false]
    let U : UnitaryOracle := fun r =>
      if h : r = 2 then h ▸ blockReflectGate g1 ψ1 (norm_ket _) else 1
    IsBlockReflectionOracle U ∧
    [true] ∈ unitaryBlockMarkedLanguage U ∧
    [false] ∉ unitaryBlockMarkedLanguage U ∧
    ([] : List Bool) ∉ unitaryBlockMarkedLanguage U := by
  intro g1 ψ1 U
  have hU2 : U 2 = blockReflectGate g1 ψ1 (norm_ket _) := by simp [U]
  have hIs : IsBlockReflectionOracle U := by
    refine ⟨fun n hn => ?_, fun r hr => ?_⟩
    · by_cases h1 : n = 1
      · subst h1
        exact ⟨g1, ψ1, norm_ket _, hU2⟩
      · refine ⟨fun _ => false, ket (fun _ => false), norm_ket _, ?_⟩
        have hne : 2 * n ≠ 2 := by omega
        simp [U, hne, blockReflectGate_const_false]
    · have hne : r ≠ 2 := by omega
      simp [U, hne]
  refine ⟨hIs, ?_, ?_, fun h => by simp [unitaryBlockMarkedLanguage] at h⟩
  · exact (mem_unitaryBlockMarkedLanguage_iff (n := 1) le_rfl (norm_ket _) hU2 [true] rfl).mpr rfl
  · rw [mem_unitaryBlockMarkedLanguage_iff (n := 1) le_rfl (norm_ket _) hU2 [false] rfl]
    decide

-- Simultaneous separation consequence: one unitary oracle witnesses `BQP^U/qpoly ⊄ QCMA^U/poly`
-- and `QCMA^U ⊂ QMA^U`.
example : ∃ U : UnitaryOracle,
    (¬ BQPWithUnitaryOracleQPoly U encBits ⊆ QCMAWithUnitaryOraclePoly U encBits) ∧
    QCMAWithUnitaryOracle U encBits ⊂ QMAWithUnitaryOracle U encBits := by
  obtain ⟨U, _, hQMA, hnot⟩ := exists_simultaneous_advice_and_proof_separations
  exact ⟨U, hnot, hQMA⟩

end CslibFrontierTests.Computability.Complexity.Classes.Oracle.QMA.AdviceSeparation
