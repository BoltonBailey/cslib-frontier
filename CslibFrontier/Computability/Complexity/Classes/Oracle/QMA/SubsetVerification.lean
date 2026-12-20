/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.Defs
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.CopySemantics
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.QMAUpperBound
import CslibFrontier.Computability.Complexity.Classes.Oracle.QMA.SubsetVerification.QCMALowerBound

/-!
# In-Place Permutation Subset-Preimage Verification: `QMA` Upper Bound and `QCMA` Lower Bound

Self-contained quantitative in-place permutation-oracle separation between `QMA` and `QCMA`
following [Fefferman and Kimmel][FeffermanKimmel2018] in the forward-only (`P_σ` without
`P_σ⁻¹`) distributional permutation-oracle model:

1. **Forward-only 4-query `QMA` upper bound**: a polynomial-time uniform verifier family
   `Cslib.Quantum.subsetPreimageVerifier` makes `4` forward queries on inputs `1^n` (`n ≥ 6`),
   achieves exact completeness `1` on every YES distributional permutation oracle using the
   4-copy product witness `|S⟩^{⊗ 4}`, soundness `≤ (3 / 4)^4 = 81 / 256` against arbitrarily
   entangled `4n`-qubit witnesses on every NO permutation, and exact soundness `0` on malformed
   inputs, yielding `Cslib.Complexity.permPreimageLanguage_mem_ForwardQMAWithDistPermOracle`.
2. **Exponential forward-only `QCMA` lower bound**: any `T`-query forward-only unitary-oracle
   circuit with an `m`-bit classical witness separating all YES and NO distributional permutation
   oracles over any base-oracle ensemble by margin `≥ 1 / 3` satisfies either
   `2 ^ (n - n / 2) < 4 * m` or `√(2 ^ (n / 2 - 1)) ≤ 648 * T`
   (`Cslib.Quantum.inPlacePerm_qcma_query_witness_lb`).

## Main definitions

* `Cslib.Quantum.subsetPreimageVerifier`: 4-query polynomial-time uniform forward-only `QMA`
  verifier family.

## Main results

* `Cslib.Quantum.subsetPreimageVerifier_isForwardOnly`,
  `Cslib.Quantum.subsetPreimageVerifier_query_ctrl_none`,
  `Cslib.Quantum.subsetPreimageVerifier_queryCount`,
  `Cslib.Quantum.subsetPreimageVerifier_queryCountAt`,
  `Cslib.Quantum.subsetPreimageVerifier_width`,
  `Cslib.Quantum.subsetPreimageVerifier_witnessLength`: forward-only, uncontrolled, 4-query
  arity/dimension specification.
* `Cslib.Quantum.subsetPreimageVerifier_completeness`: exact completeness `= 1` on `1^n` (`n ≥ 6`).
* `Cslib.Quantum.subsetPreimageVerifier_soundness`: soundness `≤ 81 / 256` on NO permutations.
* `Cslib.Quantum.subsetPreimageVerifier_soundness_not_all_true`: exact rejection (`= 0`) on
  malformed inputs.
* `Cslib.Complexity.permPreimageLanguage_mem_ForwardQMAWithDistPermOracle`: membership of
  `permPreimageLanguage D` in `ForwardQMAWithDistPermOracle D encBits`.
* `Cslib.Quantum.exists_yesSpec_or_noSpec_defeats_forward_qcma`: adversarial distributional YES
  or NO permutation finset defeating any forward-only `QCMA` verifier below the query–witness
  threshold.
* `Cslib.Quantum.inPlacePerm_qcma_query_witness_lb`: exponential query–witness tradeoff
  `2 ^ (n - n / 2) < 4 * m ∨ √(2 ^ (n / 2 - 1)) ≤ 648 * T`.

## Implementation notes

The proof is organized into cohesive submodules under `SubsetVerification`:

* `Defs.lean`: public subset-preimage sets (`halfZero`, `targetPrefix`, `preimageSet`), YES/NO
  predicates, `IsSharedYesPreimage`, and `permPreimageLanguage`.
* `VerifierCircuit.lean` (private): circuit descriptions, polynomial-time uniformity,
  well-formedness, wire layout, and bit-projection primitives.
* `CopySemantics.lean` (private): single-copy exact completeness (`= 1`) and soundness (`≤ 3 / 4`).
* `QMAUpperBound.lean` (private): four-copy tensor witness, slice invariants, final-AND measurement
  bounds, product soundness (`81 / 256`), and malformed-input rejection.
* `Buckets.lean` (private): bucketed permutation-swap machinery, greedy block-fixing
  (`IsLowMarginalFixing`), and Hilbert-space averaging helpers.
* `BucketPotential.lean` (private): one-step quadratic-potential drop bound (`≤ 18 / √L`).
* `QCMALowerBound.lean` (private): circuit induction, witness-fiber pigeonhole, variance lower
  bound (`1 / 36`), and NO-side averaging bound.

Only `Defs.lean` is re-exported via `public import`, while all six implementation submodules are
imported privately so internal circuits, bucket swaps, and potential helpers stay encapsulated
behind the registered headline theorems defined in this module.

## References

* [B. Fefferman, S. Kimmel, *Quantum vs. Classical Proofs and Subset
  Verification*][FeffermanKimmel2018]
-/

public section

namespace Cslib.Quantum

open Finset

/-! ### The 4-query forward-only `QMA` verifier family -/

/-- **The 4-query polynomial-time uniform forward-only `QMA` verifier family** for
`permPreimageLanguage D` [Fefferman and Kimmel][FeffermanKimmel2018]. -/
def subsetPreimageVerifier : UniformUnitaryOracleVerifierFamily where
  description := preimageVerifierDesc
  computableInPolyTime_description := computableInPolyTime_preimageVerifierDesc
  wellFormed := preimageVerifierDesc_wellFormed

private theorem mem_preimageVerifierDesc_query {ℓ : ℕ} {q : UnitaryOracleQueryCode}
    (hq : UnitaryOracleGateCode.query q ∈ (subsetPreimageVerifier.description ℓ).instructions) :
    q.inv = false ∧ q.ctrl = none ∧ q.wires.length = ℓ := by
  change UnitaryOracleGateCode.query q ∈ (preimageVerifierDesc ℓ).instructions at hq
  unfold preimageVerifierDesc at hq
  split_ifs at hq with h0 hlt
  · cases hq
  · exact absurd hq (UnitaryOracleCircuit.query_not_mem_map_gateCode q _)
  · dsimp only at hq
    unfold preimageVerifierInstructions at hq
    simp only [List.mem_append] at hq
    have hcopy (r : ℕ) (h : UnitaryOracleGateCode.query q ∈ copyInstructions ℓ r) :
        q.inv = false ∧ q.ctrl = none ∧ q.wires.length = ℓ := by
      unfold copyInstructions at h
      simp only [List.mem_append] at h
      rcases h with (h | h) | h
      · exact absurd h (UnitaryOracleCircuit.query_not_mem_map_gateCode q _)
      · cases List.mem_singleton.mp h
        simp [copyWitnessWires]
      · exact absurd h (UnitaryOracleCircuit.query_not_mem_map_gateCode q _)
    rcases hq with ((((h | h) | h) | h) | h) | h
    · exact absurd h (UnitaryOracleCircuit.query_not_mem_map_gateCode q _)
    · exact hcopy 0 h
    · exact hcopy 1 h
    · exact hcopy 2 h
    · exact hcopy 3 h
    · exact absurd h (UnitaryOracleCircuit.query_not_mem_map_gateCode q _)

/-- `subsetPreimageVerifier` is strictly forward-only (`inv = false` on every query). -/
theorem subsetPreimageVerifier_isForwardOnly : subsetPreimageVerifier.IsForwardOnly :=
  fun _ _ hq => (mem_preimageVerifierDesc_query hq).1

/-- Every oracle query emitted by `subsetPreimageVerifier` is uncontrolled (`q.ctrl = none`). -/
theorem subsetPreimageVerifier_query_ctrl_none {ℓ : ℕ} {q : UnitaryOracleQueryCode}
    (hq : UnitaryOracleGateCode.query q ∈ (subsetPreimageVerifier.description ℓ).instructions) :
    q.ctrl = none :=
  (mem_preimageVerifierDesc_query hq).2.1

/-- Register width of `subsetPreimageVerifier` at input length `ℓ`. -/
theorem subsetPreimageVerifier_width (ℓ : ℕ) :
    (subsetPreimageVerifier.description ℓ).width =
      if ℓ < 6 then ℓ + 1 else 10 * ℓ + 18 := by
  change (preimageVerifierDesc ℓ).width = _
  unfold preimageVerifierDesc
  by_cases h0 : ℓ = 0
  · subst h0
    rfl
  · by_cases hlt : ℓ < 6 <;> simp [h0, hlt]

/-- Witness length of `subsetPreimageVerifier` at input length `ℓ` (`0` for `ℓ < 6`, `4 * ℓ` for
`6 ≤ ℓ`). -/
theorem subsetPreimageVerifier_witnessLength (ℓ : ℕ) :
    (subsetPreimageVerifier.description ℓ).witnessLength = if ℓ < 6 then 0 else 4 * ℓ := by
  change (preimageVerifierDesc ℓ).witnessLength = _
  unfold preimageVerifierDesc
  by_cases h0 : ℓ = 0
  · subst h0
    rfl
  · by_cases hlt : ℓ < 6 <;> simp [h0, hlt]

/-- `subsetPreimageVerifier` makes `0` queries on inputs of length `< 6` and exactly `4` queries
on every input of length `≥ 6`. -/
theorem subsetPreimageVerifier_queryCount (ℓ : ℕ) :
    (subsetPreimageVerifier.description ℓ).instructions.queryCount = if ℓ < 6 then 0 else 4 := by
  change (preimageVerifierDesc ℓ).instructions.queryCount = _
  unfold preimageVerifierDesc
  have h0a := UnitaryOracleCircuit.countP_map_gateCode_eq_zero
    UnitaryOracleGateCode.isQuery (fun _ => rfl)
  by_cases h0 : ℓ = 0
  · subst h0
    rfl
  · by_cases hlt : ℓ < 6
    · simp only [h0, hlt, ↓reduceIte, UnitaryOracleCircuit.queryCount, h0a]
    · simp only [h0, hlt, ↓reduceIte]
      unfold preimageVerifierInstructions UnitaryOracleCircuit.queryCount
      have hcopy1 (r : ℕ) :
          (copyInstructions ℓ r).countP UnitaryOracleGateCode.isQuery = 1 := by
        rw [copyInstructions, List.countP_append, List.countP_append, h0a, h0a,
          zero_add, add_zero]
        rfl
      rw [List.countP_append, List.countP_append, List.countP_append,
        List.countP_append, List.countP_append, h0a, h0a,
        hcopy1 0, hcopy1 1, hcopy1 2, hcopy1 3]

/-- Number of arity-`m` oracle queries made by `subsetPreimageVerifier` at input length `ℓ`: `4`
when `6 ≤ ℓ ∧ m = ℓ`, and `0` otherwise. -/
theorem subsetPreimageVerifier_queryCountAt (ℓ m : ℕ) :
    (subsetPreimageVerifier.description ℓ).instructions.queryCountAt m =
      if 6 ≤ ℓ ∧ m = ℓ then 4 else 0 := by
  by_cases hm : m = ℓ
  · subst hm
    have hcongr : (subsetPreimageVerifier.description m).instructions.queryCountAt m =
        (subsetPreimageVerifier.description m).instructions.queryCount := by
      refine List.countP_congr fun g hg => ?_
      cases g with
      | gate _ => rfl
      | query q =>
        simp [UnitaryOracleGateCode.isQueryAt, UnitaryOracleGateCode.isQuery,
          (mem_preimageVerifierDesc_query hg).2.2]
    rw [hcongr, subsetPreimageVerifier_queryCount]
    by_cases h6 : 6 ≤ m
    · simp [h6, not_lt.2 h6]
    · simp [h6, Nat.lt_of_not_le h6]
  · have hzero : (subsetPreimageVerifier.description ℓ).instructions.queryCountAt m = 0 := by
      rw [UnitaryOracleCircuit.queryCountAt, List.countP_eq_zero]
      intro g hg hq
      cases g with
      | gate _ => cases hq
      | query q =>
        exact hm ((of_decide_eq_true hq).symm.trans (mem_preimageVerifierDesc_query hg).2.2)
    simp [hzero, hm]

/-! ### Exact `QMA` completeness (`= 1`) and soundness (`≤ 81 / 256`) -/

/-- **Exact completeness `= 1` for `subsetPreimageVerifier`**: on `x = 1^n` (`6 ≤ n`), if
`S ⊆ halfZero n` has size `2 ^ (n - n / 2)`, then the single `4n`-qubit witness `|S⟩^{⊗ 4}` is
accepted with exact probability `1` against **every** unitary oracle `U` with `U n = Gate.ofPerm σ`
and `preimageSet σ = S`. -/
theorem subsetPreimageVerifier_completeness {n : ℕ} (hn : 6 ≤ n)
    {S : Finset (Fin n → Bool)} (hS : S ⊆ halfZero n) (hcard : S.card = 2 ^ (n - n / 2)) :
    ∃ w : Qubits (subsetPreimageVerifier.description (List.replicate n true).length).witnessLength,
      ‖w‖ = 1 ∧
      ∀ (U : UnitaryOracle) (σ : Equiv.Perm (Fin n → Bool)),
        U n = Gate.ofPerm σ → preimageSet σ = S →
          subsetPreimageVerifier.acceptProb U (List.replicate n true) w = 1 := by
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by rw [hcard]; positivity)
  have hlen : (List.replicate n true).length = n := List.length_replicate
  have hwlen : (subsetPreimageVerifier.description (List.replicate n true).length).witnessLength =
      4 * n := hlen.symm ▸ preimageVerifier_witnessLength_eq (V := subsetPreimageVerifier) rfl hn
  let w :
      Qubits (subsetPreimageVerifier.description (List.replicate n true).length).witnessLength :=
    WithLp.toLp 2 fun z => (fourCopyWitness S).ofLp (z ∘ Fin.cast hwlen.symm)
  refine ⟨w, (norm_recastQubits hwlen.symm (fourCopyWitness S)).trans (norm_fourCopyWitness hS_ne),
    fun U σ hUn hpre => ?_⟩
  rw [preimageVerifier_acceptProb_eq_of_len (V := subsetPreimageVerifier) rfl hn U
      (List.replicate n true) hlen w (fourCopyWitness S) hwlen (fun _ => rfl),
    preimageVerifier_eval_eq_finalAnd]
  set x := List.replicate n true
  set W := 10 * n + 18
  set φ₀ : Qubits W :=
    embedState (verifierWitnessEmb n) (verifierPrefixState n x) (fourCopyWitness S)
  have hyes : IsYesPreimagePerm σ := by
    rw [IsYesPreimagePerm, hpre]
    exact hS
  have hn0 : 0 < n := by omega
  let step (k : ℕ) (v : Qubits W) : Qubits W :=
    (UnitaryOracleCircuit.toCircuit W U (copyInstructions n k)).eval v
  let φ : ℕ → Qubits W := Nat.rec φ₀ step
  have hinv (k : ℕ) (hk : k ≤ 4) :
      (∀ r, k ≤ r → AncZero n r (φ k)) ∧
      (∀ r (hr : r < 4), k ≤ r →
        ∀ ext, ∃ c : ℂ, copyWitnessSlice hr (φ k) ext = c • preimageState σ) ∧
      (∀ r (hr : r < 4), r < k → bitProj (copyOutFin n r hr) false (φ k) = 0) := by
    induction k with
    | zero =>
      exact ⟨fun r _ => preimagePrefix_ancZero hlen (fourCopyWitness S) r,
        fun r hr _ => fourCopyWitness_slice_eq_smul hr hpre (verifierPrefixState n x),
        fun _ _ hr => absurd hr (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨hanc, hsl, hout⟩ := ih (by omega)
      refine ⟨fun r hr =>
          copyCircuit_preserves_ancZero hn0 (by omega) (by omega) U (hanc r (by omega)),
        fun r hr hkr => copyCircuit_preserves_slice hn0 hr (by omega) U _ (hsl r hr (by omega)),
        fun r hr hkr => ?_⟩
      by_cases heq : r = k
      · subst heq
        exact copyCircuit_completeness_bitProj hn hr hUn hyes (hanc r le_rfl) (hsl r hr le_rfl)
      · exact copyCircuit_preserves_bitProj_zero hn0 U _
          (not_inCopyBlock_out (by omega) (by omega)) false (hout r hr (by omega))
  have h6n_0 : bitProj ⟨6 * n, by omega⟩ false φ₀ = 0 := by
    ext z
    simp only [bitProj_apply, WithLp.ofLp_zero, Pi.zero_apply]
    split_ifs with h
    · exact preimagePrefix_bit_6n hlen (fourCopyWitness S) (b := true) (by simp [x]) z h
    · rfl
  have h6n_4 : bitProj ⟨6 * n, by omega⟩ false (evalFourCopies n U φ₀) = 0 :=
    copyCircuit_preserves_bitProj_zero hn0 U _ (not_inCopyBlock_6n (by omega)) false
      (copyCircuit_preserves_bitProj_zero hn0 U _ (not_inCopyBlock_6n (by omega)) false
        (copyCircuit_preserves_bitProj_zero hn0 U _ (not_inCopyBlock_6n (by omega)) false
          (copyCircuit_preserves_bitProj_zero hn0 U _ (not_inCopyBlock_6n (by omega)) false h6n_0)))
  have hnorm4 : ‖evalFourCopies n U φ₀‖ = 1 := by
    rw [norm_evalFourCopies, LinearIsometry.norm_map, norm_fourCopyWitness hS_ne]
  exact preimageFinalAnd_measureProb_eq_one hnorm4 (fun r hr => (hinv 4 le_rfl).2.2 r hr hr) h6n_4
    fun j hj => evalFourCopies_preserves_bit_false hn0 U ⟨10 * n + 13 + j, by omega⟩
      (fun r hr => not_inCopyBlock_fb hr)
      (preimagePrefix_bit_false hlen (fourCopyWitness S) ⟨10 * n + 13 + j, by omega⟩
        (by dsimp only; omega))

/-- **Soundness `≤ 81 / 256 < 1 / 3` for `subsetPreimageVerifier` on NO permutations**: on `1^n`
(`6 ≤ n`), if `U n = Gate.ofPerm σ` and `IsNoPreimagePerm σ`, then **every** unit `4n`-qubit
quantum witness (possibly arbitrarily entangled across the 4 copies) is accepted with probability
at most `(3 / 4) ^ 4 = 81 / 256`. -/
theorem subsetPreimageVerifier_soundness {n : ℕ} (hn : 6 ≤ n)
    {U : UnitaryOracle} {σ : Equiv.Perm (Fin n → Bool)} (hUn : U n = Gate.ofPerm σ)
    (hno : IsNoPreimagePerm σ)
    (w : Qubits (subsetPreimageVerifier.description (List.replicate n true).length).witnessLength)
    (hw : ‖w‖ = 1) :
    subsetPreimageVerifier.acceptProb U (List.replicate n true) w ≤ 81 / 256 := by
  let x := List.replicate n true
  have hlen : x.length = n := List.length_replicate
  have hwlen : (subsetPreimageVerifier.description x.length).witnessLength = 4 * n :=
    hlen.symm ▸ preimageVerifier_witnessLength_eq (V := subsetPreimageVerifier) rfl hn
  let ψ : Qubits (4 * n) := WithLp.toLp 2 fun z => w.ofLp (z ∘ Fin.cast hwlen)
  have hψ_norm : ‖ψ‖ = 1 := (norm_recastQubits hwlen w).trans hw
  rw [preimageVerifier_acceptProb_eq_of_len (V := subsetPreimageVerifier) rfl hn U x hlen w ψ
      hwlen (fun _ => rfl),
    preimageVerifier_eval_eq_finalAnd]
  set φ₀ : Qubits (10 * n + 18) :=
    embedState (verifierWitnessEmb n) (verifierPrefixState n x) ψ
  have hle1 := preimageFinalAnd_measureProb_le_proj (evalFourCopies n U φ₀) fun j hj =>
    evalFourCopies_preserves_bit_false (by omega) U ⟨10 * n + 13 + j, by omega⟩
      (fun r hr => not_inCopyBlock_fb hr)
      (preimagePrefix_bit_false hlen ψ ⟨10 * n + 13 + j, by omega⟩ (by dsimp only; omega))
  have hle2 := evalFourCopies_soundness_norm_sq hn hUn hno
    (fun r _ => preimagePrefix_ancZero hlen ψ r)
  rw [show ‖φ₀‖ = 1 by rw [LinearIsometry.norm_map, hψ_norm], one_pow, mul_one] at hle2
  exact hle1.trans hle2

/-- **Exact soundness `= 0` on inputs not of the form `1^n` (`6 ≤ n`)** (for any unitary oracle). -/
theorem subsetPreimageVerifier_soundness_not_all_true (U : UnitaryOracle) (x : List Bool)
    (hx : x.length < 6 ∨ x.all id = false)
    (w : Qubits (subsetPreimageVerifier.description x.length).witnessLength) :
    subsetPreimageVerifier.acceptProb U x w = 0 := by
  by_cases h0 : x.length = 0
  · obtain rfl := List.eq_nil_of_length_eq_zero h0
    exact preimageVerifier_acceptProb_nil (V := subsetPreimageVerifier) rfl U w
  · by_cases hlt6 : x.length < 6
    · exact preimageVerifier_acceptProb_small (V := subsetPreimageVerifier) rfl U x h0 hlt6 w
    · exact preimageVerifier_acceptProb_not_all_true_ge (V := subsetPreimageVerifier) rfl U x
        (by omega) (hx.resolve_left hlt6) w

/-! ### Exponential forward-only `QCMA` query–witness lower bound -/

/-- **Exponential forward-only `QCMA` lower bound (adversarial distributional witness)**:
for every `n ≥ 6`, finite nonempty base-oracle family `base : ι → UnitaryOracle`,
well-formed `W`-qubit unitary-oracle circuit `codes` that is forward-only at arity `n`
(`UnitaryOracleCircuit.IsForwardOnlyAt n codes`), and `m`-bit classical witness map
`init : (Fin m → Bool) → Qubits W` of unit initial states, if
`4 * m ≤ 2 ^ (n - n / 2)` and
`648 * (codes.queryCountAt n : ℝ) < Real.sqrt ((2 : ℝ) ^ (n / 2 - 1))`,
then there exists a nonempty finset `S : Finset (Equiv.Perm (Fin n → Bool))` of arity-`n`
permutations such that either:
* `(∃ T, IsSharedYesPreimage T S)` (a YES distributional oracle) and for every `y : Fin m → Bool`,
  the uniform average acceptance probability over `(i : ι, σ ∈ S)` is `< 2 / 3`; or
* `(∀ σ ∈ S, IsNoPreimagePerm σ)` (a NO distributional oracle) and there exists
  `y : Fin m → Bool` whose uniform average acceptance probability over `(i : ι, σ ∈ S)` is
  `> 1 / 3` (self-contained bucketed quadratic-potential formalization of the `QCMA` lower bound
  in [Fefferman and Kimmel][FeffermanKimmel2018], using half-zero / prefix-target subsets in place
  of the paper's parity subsets and adversary matrix). -/
theorem exists_yesSpec_or_noSpec_defeats_forward_qcma {n W m : ℕ} (hn : 6 ≤ n)
    {ι : Type*} [Fintype ι] [Nonempty ι] (base : ι → UnitaryOracle)
    (codes : UnitaryOracleCircuit) (hwf : ∀ inst ∈ codes, inst.WellFormed W)
    (hfwd : UnitaryOracleCircuit.IsForwardOnlyAt n codes)
    (init : (Fin m → Bool) → Qubits W) (hinit : ∀ y, ‖init y‖ = 1)
    (hm : 4 * m ≤ 2 ^ (n - n / 2))
    (hT : 648 * (codes.queryCountAt n : ℝ) < Real.sqrt ((2 : ℝ) ^ (n / 2 - 1))) :
    ∃ S : Finset (Equiv.Perm (Fin n → Bool)), S.Nonempty ∧
      (((∃ T : Finset (Fin n → Bool), IsSharedYesPreimage T S) ∧
          ∀ y : Fin m → Bool,
            (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (S.card : ℝ)⁻¹ *
              ∑ σ ∈ S, measureProb
                ((UnitaryOracleCircuit.toCircuit W (plantPerm (base i) n σ) codes).eval (init y))
                (accepting W) < 2 / 3) ∨
        ((∀ σ ∈ S, IsNoPreimagePerm σ) ∧
          ∃ y : Fin m → Bool,
            1 / 3 < (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (S.card : ℝ)⁻¹ *
              ∑ σ ∈ S, measureProb
                ((UnitaryOracleCircuit.toCircuit W (plantPerm (base i) n σ) codes).eval (init y))
                (accepting W))) := by
  classical
  by_contra hcontra
  push Not at hcontra
  let avgAcc (S : Finset (Equiv.Perm (Fin n → Bool))) (y : Fin m → Bool) : ℝ :=
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (S.card : ℝ)⁻¹ *
      ∑ σ ∈ S, measureProb
        ((UnitaryOracleCircuit.toCircuit W (plantPerm (base i) n σ) codes).eval (init y))
        (accepting W)
  have hYES (h : BucketMap n) :
      ∃ y : Fin m → Bool, 2 / 3 ≤ avgAcc (specPermFinset hn (fun v => (false, h v))) y :=
    (hcontra (specPermFinset hn (fun v => (false, h v)))
      (specPermFinset_nonempty hn _)).1 (specPermFinset_isYes hn fun _ => rfl)
  have hNO (spec : Bucket n → Bool × Slot n)
      (hspec : 4 * (univ.filter fun v => (spec v).1 = false).card ≤ 2 ^ (n - n / 2))
      (y : Fin m → Bool) : avgAcc (specPermFinset hn spec) y ≤ 1 / 3 :=
    (hcontra (specPermFinset hn spec) (specPermFinset_nonempty hn _)).2
      (specPermFinset_isNo hn hspec) y
  -- Phase 1: pigeonhole a dense witness fiber `F₀` and greedily fix a block `J` (`|J| ≤ m`).
  choose wit hwit using hYES
  obtain ⟨y₀, hF₀_card⟩ := exists_dense_witness_fiber wit
  let F₀ := univ.filter fun h : BucketMap n => wit h = y₀
  have hslot_pos : 1 ≤ Fintype.card (Slot n) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.one_le_two_pow
  obtain ⟨J, g, F, hfix⟩ := exists_fixing_low_marginal hslot_pos m F₀ hF₀_card
  have hF_low' (v : Bucket n) (hv : v ∉ J) (a : Slot n) :
      2 ^ (n / 2 - 1) * (F.filter fun h => h v = a).card ≤ 2 * F.card := by
    have h := hfix.low_marginal v hv a
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    omega
  -- Phase 2: compare YES and NO pivot-averaged acceptance probabilities for the fixed witness `y₀`.
  let ψEnd (i : ι) (σ : Equiv.Perm (Fin n → Bool)) : Qubits W :=
    (UnitaryOracleCircuit.toCircuit W (plantPerm (base i) n σ) codes).eval (init y₀)
  have hψEnd_unit (i : ι) (σ : Equiv.Perm (Fin n → Bool)) : ‖ψEnd i σ‖ = 1 := by
    simp only [ψEnd, LinearIsometryEquiv.norm_map, hinit y₀]
  have hι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hF_pos : (0 : ℝ) < F.card := Nat.cast_pos.mpr hfix.nonempty.card_pos
  let accY (i : ι) (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) : ℝ :=
    (F.card : ℝ)⁻¹ * ∑ h ∈ F, measureProb (ψEnd i (π * yesSwap hn J c h)) (accepting W)
  let accN (i : ι) (c : BucketMap n) (π : Equiv.Perm (Fin n → Bool)) : ℝ :=
    (Fintype.card (BucketMap n) : ℝ)⁻¹ *
      ∑ b : BucketMap n, measureProb (ψEnd i (π * noSwap hn J c b)) (accepting W)
  have hE_accY : 2 / 3 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (accY i) := by
    have heq := avg_bucketSwap_eq hn J g F (fun h v => (false, h v))
      (fun i σ => measureProb (ψEnd i σ) (accepting W))
    have hmod (h : BucketMap n) (hh : h ∈ F) :
        modSpec J g (fun v => (false, h v)) = fun v => (false, h v) := by
      funext v
      simp only [modSpec]
      split_ifs with hv
      · exact Prod.ext rfl (hfix.agrees_on h hh v hv).symm
      · rfl
    have haccY_eq :
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (accY i) =
          (F.card : ℝ)⁻¹ * ∑ h ∈ F, avgAcc (specPermFinset hn (fun v => (false, h v))) y₀ := by
      change (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (fun c π =>
          (F.card : ℝ)⁻¹ * ∑ h ∈ F,
            measureProb (ψEnd i (π * bucketSwap hn Jᶜ c (fun v => (false, h v)))) (accepting W)) =
        _
      rw [heq]
      congr 1
      exact Finset.sum_congr rfl fun h hh => by simp only [hmod h hh, avgAcc, ψEnd]
    rw [haccY_eq]
    calc (2 / 3 : ℝ) = (F.card : ℝ)⁻¹ * ∑ _h ∈ F, (2 / 3 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ hF_pos.ne']
      _ ≤ (F.card : ℝ)⁻¹ * ∑ h ∈ F, avgAcc (specPermFinset hn (fun v => (false, h v))) y₀ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh =>
            (mem_filter.mp (hfix.subset hh)).2 ▸ hwit h) (inv_nonneg.mpr hF_pos.le)
  have hE_accN : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, avgPivot hn J g (accN i) ≤ 1 / 3 := by
    refine avgPivot_accN_le hn J g ?_
      (fun i σ => measureProb (ψEnd i σ) (accepting W)) fun spec hspec => hNO spec hspec y₀
    have hcard := hfix.card_le
    omega
  -- Phase 3: contrast the variance lower bound `1 / 36` with the `18 T / √L` circuit upper bound.
  have h1_36 := avg_gap_implies_pot_drop hn J g F hfix.nonempty ψEnd hψEnd_unit (by
    simp_rw [avgPivot_sub, Finset.sum_sub_distrib, mul_sub]
    linarith)
  have hdrop_avg :
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (4 - avgQuadPot hn J g F (ψEnd i)) ≤
        18 * (codes.queryCountAt n : ℝ) / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
    calc _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι,
            (18 * (codes.queryCountAt n : ℝ) / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
            (inv_nonneg.mpr hι_pos.le)
          rw [← avgQuadPot_const_eq_four hn J g F hfix.nonempty (hinit y₀)]
          exact avgQuadPot_circuit_drop_le hn J g F hfix.nonempty hF_low' (base i) codes hwf hfwd
            (fun _ => init y₀) (fun _ => hinit y₀)
      _ = 18 * (codes.queryCountAt n : ℝ) / Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by
          rw [Finset.sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hι_pos.ne']
  have hfinal := h1_36.trans hdrop_avg
  have hsqrt_pos : 0 < Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) := by positivity
  rw [le_div_iff₀ hsqrt_pos] at hfinal
  linarith

/-- **Exponential `QCMA` query–witness tradeoff for forward-only in-place permutation oracles**:
any well-formed `W`-qubit forward-only (`inv = false` at arity `n ≥ 6`) unitary-oracle circuit
with `m`-bit classical witness achieving completeness `≥ 2 / 3` on every YES distributional
in-place permutation oracle and soundness `≤ 1 / 3` on every NO distributional in-place
permutation oracle (averaged over any base-oracle ensemble `base : ι → UnitaryOracle`) must
satisfy either `2 ^ (n - n / 2) < 4 * m` or
`Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) ≤ 648 * (codes.queryCountAt n : ℝ)` (self-contained bucketed
quadratic-potential formalization following [Fefferman and Kimmel][FeffermanKimmel2018]). -/
theorem inPlacePerm_qcma_query_witness_lb {n W m : ℕ} (hn : 6 ≤ n)
    {ι : Type*} [Fintype ι] [Nonempty ι] (base : ι → UnitaryOracle)
    (codes : UnitaryOracleCircuit) (hwf : ∀ inst ∈ codes, inst.WellFormed W)
    (hfwd : UnitaryOracleCircuit.IsForwardOnlyAt n codes)
    (init : (Fin m → Bool) → Qubits W) (hinit : ∀ y, ‖init y‖ = 1)
    (hcomp : ∀ (S : Finset (Equiv.Perm (Fin n → Bool))), S.Nonempty →
      (∃ T : Finset (Fin n → Bool), IsSharedYesPreimage T S) →
      ∃ y : Fin m → Bool,
        2 / 3 ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (S.card : ℝ)⁻¹ *
          ∑ σ ∈ S, measureProb
            ((UnitaryOracleCircuit.toCircuit W (plantPerm (base i) n σ) codes).eval (init y))
            (accepting W))
    (hsound : ∀ (S : Finset (Equiv.Perm (Fin n → Bool))), S.Nonempty →
      (∀ σ ∈ S, IsNoPreimagePerm σ) →
      ∀ y : Fin m → Bool,
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (S.card : ℝ)⁻¹ *
          ∑ σ ∈ S, measureProb
            ((UnitaryOracleCircuit.toCircuit W (plantPerm (base i) n σ) codes).eval (init y))
            (accepting W) ≤ 1 / 3) :
    2 ^ (n - n / 2) < 4 * m ∨
      Real.sqrt ((2 : ℝ) ^ (n / 2 - 1)) ≤ 648 * (codes.queryCountAt n : ℝ) := by
  by_contra h
  push Not at h
  obtain ⟨S, hSne, ⟨hYes, hfailY⟩ | ⟨hNo, y, hfailN⟩⟩ :=
    exists_yesSpec_or_noSpec_defeats_forward_qcma hn base codes hwf hfwd init hinit h.1 h.2
  · obtain ⟨y, hy⟩ := hcomp S hSne hYes
    linarith [hfailY y]
  · linarith [hsound S hSne hNo y]

end Cslib.Quantum

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

/-- **Forward-only `QMA` membership of `permPreimageLanguage D`**: for every preimage-structured
distributional permutation oracle `D`, `permPreimageLanguage D` is verified in
`ForwardQMAWithDistPermOracle D encBits` with exact completeness `1` and soundness `≤ 81 / 256`
by `subsetPreimageVerifier` [Fefferman and Kimmel][FeffermanKimmel2018]. -/
theorem permPreimageLanguage_mem_ForwardQMAWithDistPermOracle {D : DistPermOracle}
    (hD : IsPreimageDistOracle D) :
    permPreimageLanguage D ∈ ForwardQMAWithDistPermOracle D encBits := by
  have hB_le (n : ℕ) (hn : 6 ≤ n) :
      n ≤ (subsetPreimageVerifier.description
        (List.replicate n true).length).instructions.maxQueryArity := by
    have hmem : UnitaryOracleGateCode.query ⟨false, none, copyWitnessWires n 0⟩ ∈
        (subsetPreimageVerifier.description (List.replicate n true).length).instructions := by
      rw [List.length_replicate]
      change _ ∈ (preimageVerifierDesc n).instructions
      unfold preimageVerifierDesc
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      dsimp only
      unfold preimageVerifierInstructions copyInstructions
      simp
    have hle := UnitaryOracleCircuit.queryArity_le_maxQueryArity hmem
    simpa [UnitaryOracleGateCode.queryArity, copyWitnessWires] using hle
  refine ⟨subsetPreimageVerifier, subsetPreimageVerifier_isForwardOnly, fun x => ⟨fun hx => ?_,
    fun hx w hw => ?_⟩⟩
  · -- Completeness on `x = 1^n` with shared YES preimage `S`.
    rcases hx with ⟨n, hn, rfl, S, hS⟩
    obtain ⟨w, hw, hacc⟩ := subsetPreimageVerifier_completeness hn hS.subset_halfZero hS.card_eq
    refine ⟨w, hw, ?_⟩
    change 2 / 3 ≤ subsetPreimageVerifier.expectedAcceptProb D (List.replicate n true) w
    have heq : subsetPreimageVerifier.expectedAcceptProb D (List.replicate n true) w = 1 := by
      refine subsetPreimageVerifier.expectedAcceptProb_eq_of_forall_eq D _ w fun s => ?_
      have hB := hB_le n hn
      have hreal : D.realize _ s n = Gate.ofPerm (s ⟨n, Nat.lt_succ_of_le hB⟩).val := by
        simp only [DistPermOracle.realize, hB, ↓reduceDIte]
      exact hacc _ _ hreal (hS.preimageSet_eq _ (s ⟨n, Nat.lt_succ_of_le hB⟩).property)
    rw [heq]
    norm_num
  · -- Soundness on NO arities (`≤ 81 / 256 < 1 / 3`) and malformed inputs (`= 0`).
    change subsetPreimageVerifier.expectedAcceptProb D x w ≤ 1 / 3
    by_cases hform : ∃ n : ℕ, 6 ≤ n ∧ x = List.replicate n true
    · obtain ⟨n, hn, rfl⟩ := hform
      have hno : IsNoDistPermAt D n := by
        rcases hD n hn with hyes | hno
        · exact absurd ⟨n, hn, rfl, hyes⟩ hx
        · exact hno
      have hle : subsetPreimageVerifier.expectedAcceptProb D (List.replicate n true) w ≤
          81 / 256 := by
        refine subsetPreimageVerifier.expectedAcceptProb_le_of_forall_le D _ w fun s => ?_
        have hB := hB_le n hn
        have hreal : D.realize _ s n = Gate.ofPerm (s ⟨n, Nat.lt_succ_of_le hB⟩).val :=
          dite_eq_left hB
        exact subsetPreimageVerifier_soundness hn hreal
          (hno _ (s ⟨n, Nat.lt_succ_of_le hB⟩).property) w hw
      linarith
    · have hbad : x.length < 6 ∨ x.all id = false := by
        by_cases hlt : x.length < 6
        · exact Or.inl hlt
        · right
          cases hall : x.all id
          · rfl
          · exfalso
            apply hform
            refine ⟨x.length, by omega, List.eq_replicate_iff.mpr ⟨rfl, fun b hb => ?_⟩⟩
            exact (List.all_eq_true.mp hall) b hb
      have h0 : subsetPreimageVerifier.expectedAcceptProb D x w = 0 :=
        subsetPreimageVerifier.expectedAcceptProb_eq_of_forall_eq D x w fun s =>
          subsetPreimageVerifier_soundness_not_all_true (D.realize _ s) x hbad w
      rw [h0]
      norm_num

end Cslib.Complexity
