/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.NP.UniversalSearch
public import CslibFrontier.Computability.Complexity.ProofSystem.BenDavidHaleviBridge.Growth
import CslibFrontier.Computability.Complexity.Classes.EXP.Decidable
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Complexity.Classes.P.Complement
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolynomialPadding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Pointwise `Σ₂⁰`/`Π₁⁰` Encodings and Unconditional Levin-Search & Circuit Block-i.o. Cores

This module formalizes:
* Uniform machine-grounded `Σ₂⁰`/`Π₁⁰` encodings for `SAT ∈ P` (`levinSatCheck`, `levinSatForm`)
  and massive-interval `SAT` hardness (`satBlockHardCheck`, `satBlockHardPi1`), together with the
  unconditional algorithmic Levin-search block-i.o. core (`SAT_mem_blockIO_DTIME`,
  `SAT_mem_blockIO_DTIME_of_forall_not_pi1True_satBlockHard`) [Levin1973].
* Computability of slice De Morgan circuit complexity (`exists_isComputable_sliceComplexity_le`,
  via `MCSP ∈ NP ⊆ EXP`), uniform `Σ₂⁰`/`Π₁⁰` encodings for `L ∈ P/poly` (`circuitEasyCheck`,
  `circuitEasyForm`, `circuitBlockHardCheck`, `circuitBlockHardPi1`), and unconditional formula-
  level circuit block-i.o. `SIZE` and Natural Proofs usefulness cores [RazborovRudich1997].
-/

public section

namespace Cslib.Complexity.Independence

open Cslib Cslib.Circuits Cslib.Logic.PL Filter
open _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Uniform `SAT` Levin-search `Σ₂⁰` / `Π₁⁰` encodings -/

private theorem computableInPolyTime_ladnerWord_binary :
    ComputableInPolyTime Ladner.word encNat encBits := by
  have h : Ladner.word = fun j => (encNat (j + 1)).take ((encNat (j + 1)).length - 1) :=
    funext fun j => by simp [Ladner.word, encNat_apply, List.dropLast_eq_take]
  rw [h]
  have _ : ComputableInPolyTime (fun j : ℕ => encNat (j + 1)) encNat encBits :=
    encoding_comp (by polytime : ComputableInPolyTime (fun j : ℕ => j + 1) encNat encNat)
  polytime

/-- Uniform binary Boolean checker for Levin search on `SAT`: at `p = (c, n)`, decodes `n` into a
pair `(φ, w)` via `Ladner.word` and checks that `SAT.verifier (φ, w)` implies stage
`c * (|encCNF φ| + 1) ^ c` of `SAT.dovetailStage` succeeds. -/
def levinSatCheck (p : ℕ × ℕ) : Bool :=
  let u := Ladner.word p.2
  let φ := cnfDecoder.decode (undelimit u)
  let w := dropDelimited u
  !SAT.verifier (φ, w) || (SAT.dovetailStage φ (p.1 * ((encCNF φ).length + 1) ^ p.1)).isSome

/-- At `p = (0, 0)`, `levinSatCheck (0, 0) = false` (the empty CNF `[]` is satisfied by `[]`,
while `SAT.dovetailStage [] 0 = none`). -/
@[simp, scoped grind =]
theorem levinSatCheck_zero_zero : levinSatCheck (0, 0) = false := by
  have hdec : cnfDecoder.decode (Cslib.Encoding.undelimit (Ladner.word 0)) = [] :=
    cnfDecoder.decode_enc []
  simp [levinSatCheck, hdec, SAT.verifier, CNF.eval]

/-- Pointwise evaluation of `levinSatCheck` at an encoded CNF-witness pair `(φ, w)`: decodes
`Ladner.index (encProd encCNF encBits (φ, w))` back to `(φ, w)` and reduces to
`!SAT.verifier (φ, w) || (SAT.dovetailStage φ (c * (|encCNF φ| + 1) ^ c)).isSome`. -/
theorem levinSatCheck_index (c : ℕ) (φ : CNF ℕ) (w : List Bool) :
    levinSatCheck (c, Ladner.index (encProd encCNF encBits (φ, w))) =
      (!SAT.verifier (φ, w) ||
        (SAT.dovetailStage φ (c * ((encCNF φ).length + 1) ^ c)).isSome) := by
  simp only [levinSatCheck, Ladner.word_index, encProd_apply, encBits_apply,
    undelimit_delimit_append, dropDelimited_delimit_append, cnfDecoder.decode_enc]

private theorem isComputable_levinSatCheck :
    IsComputable levinSatCheck (encProd encNat encNat) encBool := by
  let encU := encProd encUnary encUnary
  let φ (p : ℕ × ℕ) := cnfDecoder.decode (undelimit (Ladner.word p.2))
  have _ := Ladner.computableInPolyTime_word
  have _ := cnfDecoder.computableInPolyTime
  have _ := SAT.computableInPolyTime_verifier
  have hφ : ComputableInPolyTime φ encU encCNF := by polytime [φ]
  have hver : ComputableInPolyTime
      (fun p : ℕ × ℕ => !SAT.verifier (φ p, dropDelimited (Ladner.word p.2))) encU encBool := by
    polytime
  have hKbin : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 * ((encCNF (φ p)).length + 1) ^ p.1)
      encU encNat := by polytime
  have hstage := (optionIsSome (Complexity.computableInPolyTime_dovetailStage
      SAT.computableInPolyTime_verifier)).isComputable.comp
    (hφ.isComputable.prod (enc := encProd encCNF encUnary)
      (isComputable_natToUnary.comp hKbin.isComputable))
  refine isComputable_of_unaryPair ?_
  unfold levinSatCheck
  simpa only [Function.comp_def, φ] using
    bool_or.isComputable.comp (hver.isComputable.prod (enc := encProd encBool encBool) hstage)

/-- For each degree parameter `c : ℕ`, `∀ n, levinSatCheck (c, n) = true` holds iff every
satisfiable CNF formula `φ ∈ SAT` succeeds at stage `c * (|encCNF φ| + 1) ^ c` of
`SAT.dovetailStage`. -/
theorem forall_levinSatCheck_eq_true_iff (c : ℕ) :
    (∀ n : ℕ, levinSatCheck (c, n) = true) ↔
      ∀ φ ∈ SAT, (SAT.dovetailStage φ (c * ((encCNF φ).length + 1) ^ c)).isSome = true := by
  refine ⟨fun hall φ hφ => ?_, fun hsat n => ?_⟩
  · obtain ⟨w, -, hw⟩ := (SAT.isVerifier φ).mp hφ
    simpa only [levinSatCheck_index, hw, Bool.not_true, Bool.false_or] using
      hall (Ladner.index (encProd encCNF encBits (φ, w)))
  · simp only [levinSatCheck, Bool.or_eq_true, Bool.not_eq_true']
    cases hv : SAT.verifier
        (cnfDecoder.decode (undelimit (Ladner.word n)), dropDelimited (Ladner.word n))
    · exact Or.inl rfl
    · exact Or.inr (hsat _ ⟨SAT.assignment _ _, hv⟩)

/-- Extensional semantic `Σ₂⁰` witness for `SAT ∈ P encCNF`: chosen from `levinSatCheck` via
`compileSigma2Form` (`Classical.choose`), retaining pointwise `Universal.runBool` soundness and
eventual completeness. First-order `PA`/`ZFC` instantiation requires a canonical,
`T`-provably-total/sound description rather than this `Classical.choose` witness. -/
noncomputable def levinSatForm : Sigma2Form :=
  compileSigma2Form isComputable_levinSatCheck

/-- Pointwise `Universal.runBool` soundness, eventual completeness, and non-empty-table certificate
for `levinSatForm.desc` against `levinSatCheck`. -/
theorem runBool_levinSatForm_spec :
    levinSatForm.desc.table ≠ [] ∧
      ComputesBool (encProd encNat encNat) levinSatForm.desc levinSatCheck :=
  runBool_compileSigma2Form_spec isComputable_levinSatCheck

/-- Fiber truth characterization for any `Sigma2Form` computing `levinSatCheck`: `s.FiberTrue c`
holds iff every `φ ∈ SAT` is solved by `SAT.dovetailStage` within stage budget
`c * (|encCNF φ| + 1) ^ c`. -/
theorem levinSat_fiberTrue_iff {s : Sigma2Form}
    (hs : ComputesBool (encProd encNat encNat) s.desc levinSatCheck) (c : ℕ) :
    s.FiberTrue c ↔
      ∀ φ ∈ SAT, (SAT.dovetailStage φ (c * ((encCNF φ).length + 1) ^ c)).isSome = true :=
  (hs.fiberTrue_iff c).trans (forall_levinSatCheck_eq_true_iff c)

/-- Uniform `Σ₂⁰` characterization of `SAT ∈ P encCNF` for any `Sigma2Form` computing
`levinSatCheck`: `s.Holds ↔ SAT ∈ P encCNF`. -/
theorem levinSat_holds_iff_SAT_mem_P {s : Sigma2Form}
    (hs : ComputesBool (encProd encNat encNat) s.desc levinSatCheck) :
    s.Holds ↔ SAT ∈ P encCNF := by
  rw [SAT_mem_P_iff, ← SAT.exists_poly_dovetailStage_iff]
  refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨p, hp⟩ => ?_⟩
  · rw [levinSat_fiberTrue_iff hs] at hc
    refine ⟨Polynomial.C c * (Polynomial.X + 1) ^ c, fun φ hφ => ?_⟩
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one] using hc φ hφ
  · obtain ⟨c₀, d₀, hle⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval p)
    refine ⟨max c₀ d₀, (levinSat_fiberTrue_iff hs _).mpr fun φ hφ => isSome_dovetailStage_mono ?_
      (hp φ hφ)⟩
    exact (hle _).trans (Nat.mul_le_mul (le_max_left c₀ d₀)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right c₀ d₀)))

private structure SatBlockParams where
  k : ℕ
  lo : ℕ
  hi : ℕ
  kMax : ℕ

private enc_structure encSatBlockParams : SatBlockParams where
  k : encUnary,
  lo : encUnary,
  hi : encUnary,
  kMax : encUnary

attribute [local fun_prop] encSatBlockParams_k_polyTime encSatBlockParams_lo_polyTime
  encSatBlockParams_hi_polyTime encSatBlockParams_kMax_polyTime encSatBlockParams_mk_polyTime

private def satWitnessAtIndex (q : SatBlockParams × ℕ) : Bool :=
  let u := Ladner.word q.2
  let φ := cnfDecoder.decode (undelimit u)
  let w := dropDelimited u
  let len := (encCNF φ).length
  let budget := min q.1.kMax (q.1.k * (len + 1) ^ q.1.k)
  decide (q.1.lo ≤ len) && decide (len ≤ q.1.hi) && SAT.verifier (φ, w) &&
    !(SAT.dovetailStage φ budget).isSome

private theorem computableInPolyTime_satWitnessAtIndex :
    ComputableInPolyTime satWitnessAtIndex (encProd encSatBlockParams encNat) encBool := by
  let encIn := encProd encSatBlockParams encNat
  let φ (q : SatBlockParams × ℕ) := cnfDecoder.decode (undelimit (Ladner.word q.2))
  let bud (q : SatBlockParams × ℕ) := min q.1.kMax (q.1.k * ((encCNF (φ q)).length + 1) ^ q.1.k)
  have _ := computableInPolyTime_ladnerWord_binary
  have _ := cnfDecoder.computableInPolyTime
  have _ := SAT.computableInPolyTime_verifier
  have _ : ComputableInPolyTime φ encIn encCNF := by polytime [φ]
  have _ : ComputableInPolyTime bud encIn encUnary :=
    binary_min_unary' (by polytime) (by polytime)
  have _ : ComputableInPolyTime
      (fun q => !(SAT.dovetailStage (φ q) (bud q)).isSome) encIn encBool :=
    bool_not.comp ((optionIsSome (Complexity.computableInPolyTime_dovetailStage
      SAT.computableInPolyTime_verifier)).comp (g := fun q => (φ q, bud q)) (by polytime))
  polytime [satWitnessAtIndex]

/-- Explicit Boolean checker for `SAT` interval hardness at threshold `M` and block index `k`:
returns `true` vacuously for `k < M`, and for `k ≥ M` scans all encoded pairs `(φ, w)` below
`2 ^ (3 * H̃ (H̃ k) + 2)` to test whether some satisfiable `φ` with `|encCNF φ| ∈ [H̃ k, H̃ (H̃ k)]`
fails `SAT.dovetailStage` at stage `k * (|encCNF φ| + 1) ^ k`. -/
noncomputable def satBlockHardCheck (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (M k : ℕ) : Bool :=
  if decide (M ≤ k) then
    let lo := clockedGrowth d_H htot k
    let hi := clockedGrowth d_H htot lo
    let kMax := k * (hi + 1) ^ k
    ((List.range (2 ^ (3 * hi + 2))).map
      fun i => satWitnessAtIndex (⟨k, lo, hi, kMax⟩, i)).any id
  else true

private theorem isComputable_satBlockHardCheck_pair (d_H : Universal.Desc)
    (htot : IsTotalGrowthDesc d_H) :
    IsComputable (fun p : ℕ × ℕ => satBlockHardCheck d_H htot p.1 p.2)
      (encProd encNat encNat) encBool := by
  let encP := encProd encUnary (encProd encUnary encUnary)
  have hscanP := isComputable_any_range_binary
    (by polytime : ComputableInPolyTime (fun p : SatBlockParams => 2 ^ (3 * p.hi + 2))
      encSatBlockParams encNat) computableInPolyTime_satWitnessAtIndex.isComputable
  have hkMaxBin : ComputableInPolyTime (fun t : ℕ × ℕ × ℕ => t.1 * (t.2.2 + 1) ^ t.1)
      encP encNat := by polytime
  have hmk : ComputableInPolyTime
      (fun q : (ℕ × ℕ × ℕ) × ℕ => SatBlockParams.mk q.1.1 q.1.2.1 q.1.2.2 q.2)
      (encProd encP encUnary) encSatBlockParams := by polytime
  exact isComputable_clockedBlock_check d_H htot (hscanP.comp (hmk.isComputable.comp
    ((isComputable_id encP).prod (enc := encProd encP encUnary)
      (isComputable_natToUnary.comp hkMaxBin.isComputable))))

/-- Pointwise characterization of `satBlockHardCheck d_H htot M k = true` at each `k : ℕ`. -/
theorem satBlockHardCheck_eq_true_iff (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (M k : ℕ) :
    satBlockHardCheck d_H htot M k = true ↔
      (M ≤ k → ∃ φ ∈ SAT,
        clockedGrowth d_H htot k ≤ (encCNF φ).length ∧
        (encCNF φ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) ∧
        (SAT.dovetailStage φ (k * ((encCNF φ).length + 1) ^ k)).isSome = false) := by
  by_cases hk : M ≤ k
  · simp only [satBlockHardCheck, hk, decide_true, ↓reduceIte, List.any_eq_true, List.mem_map,
      List.mem_range, id_eq, true_imp_iff]
    set hi := clockedGrowth d_H htot (clockedGrowth d_H htot k)
    have hmin_of : ∀ {m : ℕ}, m ≤ hi → min (k * (hi + 1) ^ k) (k * (m + 1) ^ k) = k * (m + 1) ^ k :=
      fun hm => Nat.min_eq_right
        (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (Nat.add_le_add_right hm 1) k))
    constructor
    · rintro ⟨_, ⟨i, -, rfl⟩, hsat⟩
      simp only [satWitnessAtIndex, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hsat
      obtain ⟨⟨⟨hlo_le, hhi_le⟩, hver⟩, hst⟩ := hsat
      rw [hmin_of hhi_le] at hst
      exact ⟨_, ⟨SAT.assignment _ _, hver⟩, hlo_le, hhi_le, hst⟩
    · rintro ⟨φ, hφ, hlo_le, hhi_le, hst⟩
      obtain ⟨w, hw_len, hw_ver⟩ := (SAT.isVerifier φ).mp hφ
      let z := encProd encCNF encBits (φ, w)
      have hz_len : z.length ≤ 3 * hi + 1 := by
        simp only [Polynomial.eval_X] at hw_len
        dsimp only [z]
        enc_len
      have hi_lt : Ladner.index z < 2 ^ (3 * hi + 2) := by
        have := Ladner.index_add_two_le z
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show z.length + 1 ≤ 3 * hi + 2 by omega)
        omega
      refine ⟨true, ⟨Ladner.index z, hi_lt, ?_⟩, rfl⟩
      simp only [satWitnessAtIndex, z, Ladner.word_index, encProd_apply, encBits_apply,
        undelimit_delimit_append, dropDelimited_delimit_append, cnfDecoder.decode_enc,
        hmin_of hhi_le, hlo_le, hhi_le, decide_true, hw_ver, hst, Bool.not_false, Bool.and_self]
  · simp [satBlockHardCheck, hk]

/-- Extensional semantic `Π₁⁰` interval-hardness witness for `SAT`: obtained uniformly and in
polynomial time in `M` via `hardwirePi1Family` (`Classical.choose`), retaining pointwise
`Universal.runBool` soundness and eventual completeness. First-order `PA`/`ZFC` instantiation
requires a canonical, `T`-provably-total/sound family rather than this `Classical.choose` witness.
-/
noncomputable def satBlockHardPi1 (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (M : ℕ) : Pi1Form :=
  hardwirePi1Family (isComputable_satBlockHardCheck_pair d_H htot) M

/-- `M ↦ satBlockHardPi1 d_H htot M` is computable in polynomial time. -/
theorem computableInPolyTime_satBlockHardPi1 (d_H : Universal.Desc)
    (htot : IsTotalGrowthDesc d_H) :
    ComputableInPolyTime (satBlockHardPi1 d_H htot) encNat Universal.eDesc :=
  computableInPolyTime_hardwirePi1Family (isComputable_satBlockHardCheck_pair d_H htot)

/-- Pointwise `Universal.runBool` soundness, eventual completeness, and non-empty-table certificate
for `satBlockHardPi1 d_H htot M` against `satBlockHardCheck d_H htot M`. -/
theorem runBool_satBlockHardPi1_spec (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (M : ℕ) :
    (satBlockHardPi1 d_H htot M).table ≠ [] ∧
      ComputesBool encNat (satBlockHardPi1 d_H htot M) (satBlockHardCheck d_H htot M) :=
  runBool_hardwirePi1Family_spec (isComputable_satBlockHardCheck_pair d_H htot) M

/-- For any `φ : Pi1Form` computing `satBlockHardCheck d_H htot M`, `Pi1True φ` holds iff for
every `k ≥ M`, some `ψ ∈ SAT` with `|encCNF ψ| ∈ [H̃ k, H̃ (H̃ k)]` defeats stage
`k * (|encCNF ψ| + 1) ^ k` of `SAT.dovetailStage`. -/
theorem pi1True_satBlockHard_iff {d_H : Universal.Desc} {htot : IsTotalGrowthDesc d_H}
    {M : ℕ} {φ : Pi1Form} (hφ : ComputesBool encNat φ (satBlockHardCheck d_H htot M)) :
    Pi1True φ ↔
      ∀ k ≥ M, ∃ ψ ∈ SAT,
        clockedGrowth d_H htot k ≤ (encCNF ψ).length ∧
        (encCNF ψ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) ∧
        (SAT.dovetailStage ψ (k * ((encCNF ψ).length + 1) ^ k)).isSome = false :=
  hφ.pi1True_iff.trans (forall_congr' fun k => satBlockHardCheck_eq_true_iff d_H htot M k)

/-- Semantic soundness of the `SAT` interval-hardness step (after Ben-David and Halevi 1992,
unrefereed Technion TR 714, locator not verified): for any `φ` computing
`satBlockHardCheck d_H htot M` and any `s` computing `levinSatCheck`, `Pi1True φ` unconditionally
implies `Pi2NegHolds s` in `ℕ`. -/
theorem pi2NegHolds_of_pi1True_satBlockHard {d_H : Universal.Desc}
    {htot : IsTotalGrowthDesc d_H} {M : ℕ} {φ : Pi1Form} {s : Sigma2Form}
    (hφ : ComputesBool encNat φ (satBlockHardCheck d_H htot M))
    (hs : ComputesBool (encProd encNat encNat) s.desc levinSatCheck)
    (hHard : Pi1True φ) :
    Pi2NegHolds s := fun c hc => by
  rw [levinSat_fiberTrue_iff hs] at hc
  obtain ⟨ψ, hψ, -, -, hfail⟩ :=
    (pi1True_satBlockHard_iff hφ).mp hHard (max c M) (le_max_right c M)
  have hle : c * ((encCNF ψ).length + 1) ^ c ≤ max c M * ((encCNF ψ).length + 1) ^ max c M :=
    Nat.mul_le_mul (le_max_left c M) (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left c M))
  exact absurd (isSome_dovetailStage_mono hle (hc ψ hψ)) (by simp [hfail])

private theorem levin_padding_time_bound (C₀ D h m : ℕ) (hm : 1 ≤ m) :
    C₀ * 2 ^ (D * ((h + 1) * Nat.size (m + 1))) * (m + 1) ^ D ≤
      (C₀ * 2 ^ D + 1) * (m + 1) ^ ((3 * D + 1) * (h + 1)) + (C₀ * 2 ^ D + 1) := by
  have hnu : 2 ^ ((h + 1) * Nat.size (m + 1)) ≤ (m + 1) ^ (2 * (h + 1)) :=
    (polynomialPaddingPower_bounds (h + 1) m).2.trans <|
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2 ≤ m + 1 by omega) _)).trans_eq
        (by rw [← pow_add, two_mul])
  have hD : 2 ^ (D * ((h + 1) * Nat.size (m + 1))) * (m + 1) ^ D ≤
      (m + 1) ^ ((3 * D + 1) * (h + 1)) := by
    rw [Nat.mul_comm D, pow_mul]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hnu D)).trans <| by
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by nlinarith)
  have hC0 : C₀ ≤ C₀ * 2 ^ D + 1 := by have := Nat.one_le_two_pow (n := D); nlinarith
  exact (show C₀ * 2 ^ (D * ((h + 1) * Nat.size (m + 1))) * (m + 1) ^ D =
      C₀ * (2 ^ (D * ((h + 1) * Nat.size (m + 1))) * (m + 1) ^ D) by ring) ▸
    (Nat.mul_le_mul hC0 hD).trans (Nat.le_add_right _ _)

@[local simp, local grind =]
private theorem length_encCNF_replicate_nil (n : ℕ) :
    (encCNF (List.replicate n ([] : Clause ℕ))).length = n := by
  simp [encCNF, Cslib.Encoding.delimit]

/-- **Unconditional algorithmic core of massive-interval Levin-search `DTIME` reflection** (after
Ben-David and Halevi 1992, unrefereed Technion TR 714; locator not verified): if on infinitely
many intervals `[H̃ k, H̃ (H̃ k)]`, stage `k * (|encCNF φ| + 1) ^ k` of `SAT.dovetailStage` solves
every satisfiable `φ` in that interval, then there exist a constant `C` (depending on `d_H`,
independent of `n, k, M`) and a subset `B ⊆ SAT` (zero false positives at any length) in
`DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1)))` agreeing with `SAT` on
infinitely many inhabited intervals `[H̃ k, H̃ (H̃ k)]` (witnessing `SAT ∈ BlockInfinitelyOften`).
Note that slow `d_H` (e.g. `H̃ k = k + 2`) yields trivial super-exponential time
`(n + 1) ^ (C * n)`, whereas exponential `d_H` (`exists_expGrowthDesc`) yields quasipolynomial
time `n ^ O(log n)`. -/
theorem SAT_mem_blockIO_DTIME
    (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (hEasy : ∀ M : ℕ, ∃ k ≥ M, ∀ φ ∈ SAT,
      clockedGrowth d_H htot k ≤ (encCNF φ).length →
      (encCNF φ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) →
      (SAT.dovetailStage φ (k * ((encCNF φ).length + 1) ^ k)).isSome = true) :
    ∃ (C : ℕ) (B : Set (CNF ℕ)),
      B ⊆ SAT ∧
      B ∈ DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1))) ∧
      (∀ M : ℕ, ∃ k ≥ M,
        M ≤ clockedGrowth d_H htot k ∧
        (∃ φ : CNF ℕ, clockedGrowth d_H htot k ≤ (encCNF φ).length ∧
          (encCNF φ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k)) ∧
        ∀ φ : CNF ℕ,
          clockedGrowth d_H htot k ≤ (encCNF φ).length →
          (encCNF φ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) →
          (φ ∈ SAT ↔ φ ∈ B)) ∧
      SAT ∈ BlockInfinitelyOften encCNF (clockedGrowth d_H htot)
        (DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1)))) := by
  let ν : CNF ℕ → ℕ := fun φ =>
    (slowInverse d_H (encCNF φ).length + 1) * Nat.size ((encCNF φ).length + 1)
  have hν : ComputableInPolyTime ν encCNF encUnary := by
    have _ := computableInPolyTime_slowInverse d_H
    have _ := encoding_length encCNF
    have _ : ComputableInPolyTime (fun φ : CNF ℕ => Nat.size ((encCNF φ).length + 1))
        encCNF encUnary := binary_size.comp (by polytime)
    polytime [ν]
  obtain ⟨C₀, D, hO⟩ := (optionIsSome (Complexity.computableInPolyTime_dovetailStage
    SAT.computableInPolyTime_verifier)).exists_computableInO_pad hν
  let B : Set (CNF ℕ) := {φ | (SAT.dovetailStage φ (2 ^ ν φ)).isSome = true}
  have hB_sub : B ⊆ SAT := fun φ hφ =>
    let ⟨w, hw⟩ := Option.isSome_iff_exists.mp hφ
    ⟨SAT.assignment φ w, verifier_of_dovetailStage_eq_some hw⟩
  have hB_DT : B ∈ DTIME encCNF (fun n => (n + 1) ^ ((3 * D + 1) * (slowInverse d_H n + 1))) := by
    refine DTIME_mono_of_le_mul_add (C := C₀ * 2 ^ D + 1) (fun n => ?_)
      (setOf_mem_DTIME_of_computableInO
        (t := fun n => C₀ * 2 ^ (D * ((slowInverse d_H n + 1) * Nat.size (n + 1))) * (n + 1) ^ D)
        hO fun _ => le_rfl)
    rcases n with _ | n
    · simp only [slowInverse_zero, zero_add, Nat.size_one, mul_one, one_pow]; omega
    · exact levin_padding_time_bound C₀ D (slowInverse d_H (n + 1)) (n + 1) (Nat.succ_pos n)
  suffices hblk : _ from ⟨3 * D + 1, B, hB_sub, hB_DT, hblk, B, hB_DT, hblk⟩
  intro M
  obtain ⟨k, hk, hall⟩ := hEasy M
  refine ⟨k, hk, by grind, ⟨List.replicate (clockedGrowth d_H htot k) [], by grind, by grind⟩,
    fun φ hlo hhi => ⟨fun hφ => isSome_dovetailStage_mono ?_ (hall φ hφ hlo hhi), (hB_sub ·)⟩⟩
  have hk_lt : k < slowInverse d_H (encCNF φ).length := by grind
  exact (show k * ((encCNF φ).length + 1) ^ k ≤
      ((encCNF φ).length + 1) ^ (slowInverse d_H (encCNF φ).length + 1) by
    rw [pow_succ']
    exact Nat.mul_le_mul (by grind) (Nat.pow_le_pow_right (Nat.succ_pos _) hk_lt.le)).trans
      (polynomialPaddingPower_bounds (slowInverse d_H (encCNF φ).length + 1) _).1

/-- Formula-level corollary of `SAT_mem_blockIO_DTIME`: for any caller-supplied family
`φ : ℕ → Pi1Form` computing `satBlockHardCheck d_H htot`, if every `φ M` fails in `ℕ`, then `SAT`
admits a zero-false-positive (`B ⊆ SAT`) native `DTIME((n + 1) ^ (C * (slowInverse d_H n + 1)))`
decider agreeing with `SAT` on infinitely many inhabited intervals `[H̃ k, H̃ (H̃ k)]`. -/
theorem SAT_mem_blockIO_DTIME_of_forall_not_pi1True_satBlockHard
    (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    {φ : ℕ → Pi1Form} (hφ : ∀ M, ComputesBool encNat (φ M) (satBlockHardCheck d_H htot M))
    (hNot : ∀ M : ℕ, ¬ Pi1True (φ M)) :
    ∃ (C : ℕ) (B : Set (CNF ℕ)),
      B ⊆ SAT ∧
      B ∈ DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1))) ∧
      (∀ M : ℕ, ∃ k ≥ M,
        M ≤ clockedGrowth d_H htot k ∧
        (∃ ψ : CNF ℕ, clockedGrowth d_H htot k ≤ (encCNF ψ).length ∧
          (encCNF ψ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k)) ∧
        ∀ ψ : CNF ℕ,
          clockedGrowth d_H htot k ≤ (encCNF ψ).length →
          (encCNF ψ).length ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) →
          (ψ ∈ SAT ↔ ψ ∈ B)) ∧
      SAT ∈ BlockInfinitelyOften encCNF (clockedGrowth d_H htot)
        (DTIME encCNF (fun n => (n + 1) ^ (C * (slowInverse d_H n + 1)))) := by
  refine SAT_mem_blockIO_DTIME d_H htot fun M => ?_
  have hM := hNot M
  rw [pi1True_satBlockHard_iff (hφ M)] at hM
  push Not at hM
  obtain ⟨k, hk, hall⟩ := hM
  exact ⟨k, hk, fun ψ hψ hlo hhi => Bool.eq_true_of_not_eq_false (hall ψ hψ hlo hhi)⟩

/-! ### Non-uniform circuit `Σ₂⁰` / `Π₁⁰` encodings via `MCSP ∈ NP ⊆ EXP` -/

private theorem ofFn_truthTable_eq_map_range (L : Language Bool) (f : List Bool → Bool)
    (hf : ∀ w, w ∈ L ↔ f w = true) (n : ℕ) :
    List.ofFn (MCSP.truthTable n (L.slice n)) =
      (List.range (2 ^ n)).map fun i => f ((List.range n).map fun j => i.testBit j) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  have hi' : i < 2 ^ n := by simpa using hi
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, MCSP.truthTable_apply]
  have hw : List.ofFn ((BitString.equivFin n).symm ⟨i, hi'⟩) =
      (List.range n).map fun j => i.testBit j :=
    List.ext_getElem (by simp) fun j _ _ => by simp [BitString.equivFin_symm_apply]
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff, hw, hf]

/-- Computability of slice circuit complexity: for any decidable language `L`, the predicate
`complexity interpretation (single (L.slice n)) ≤ s` is computable as a total function
`ℕ × ℕ → Bool` on `encProd encNat encNat` (via `MCSP.mem_NP`, `NP_subset_EXP`, and
`isDecidable_of_mem_EXP`). -/
theorem exists_isComputable_sliceComplexity_le (L : Language Bool)
    (hDec : IsDecidable L encBits) :
    ∃ g : ℕ × ℕ → Bool,
      IsComputable g (encProd encNat encNat) encBool ∧
      ∀ n s : ℕ,
        g (n, s) = true ↔
          Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
            (Cslib.Circuits.single (L.slice n)) ≤ s := by
  obtain ⟨f, hf_comp, hf_spec⟩ := hDec.exists_isComputable
  have hbits : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.1).map fun j => p.2.testBit j)
      (encProd encUnary encNat) encBits := by
    have _ : ComputableInPolyTime (fun p : ℕ × ℕ => (List.range p.1).map fun j => p.2.testBit j)
        (encProd encUnary encNat) (encList encBool) := by polytime
    exact listToBits.comp (by polytime)
  have htt : IsComputable (fun n : ℕ => List.ofFn (MCSP.truthTable n (L.slice n)))
      encNat encBits := by
    rw [show (fun n : ℕ => List.ofFn (MCSP.truthTable n (L.slice n))) =
        fun n => (List.range (2 ^ n)).map fun i => f ((List.range n).map fun j => i.testBit j) from
      funext (ofFn_truthTable_eq_map_range L f hf_spec)]
    exact (isComputable_map_range_binary binary_two_pow
      (hf_comp.comp hbits.isComputable)).comp isComputable_natToUnary
  obtain ⟨dM, hdM_comp, hdM_spec⟩ :=
    (isDecidable_of_mem_EXP (NP_subset_EXP MCSP.mem_NP)).exists_isComputable
  let mkInst : ℕ × ℕ → MCSP.Instance := fun p => ⟨p.1, MCSP.truthTable p.1 (L.slice p.1), p.2⟩
  have hmk : IsComputable mkInst (encProd encNat encNat) MCSP.encInstance :=
    isComputable_iff.mpr <| isComputable_iff.mp <|
      (htt.comp (fst encNat encNat).isComputable).prod (enc := encProd encBits encNat)
        (snd encNat encNat).isComputable
  exact ⟨dM ∘ mkInst, hdM_comp.comp hmk, fun n s => by
    simpa only [Function.comp_apply, mkInst, MCSP.mk_truthTable_mem_iff] using
      (hdM_spec (mkInst (n, s))).symm⟩

/-- Uniform binary Boolean checker for `L ∈ P/poly`: at `p = (c, n)`, tests whether `L.slice n` has
De Morgan circuit complexity at most `c * (n + 1) ^ c`. -/
noncomputable def circuitEasyCheck (L : Language Bool) (p : ℕ × ℕ) : Bool :=
  open Classical in
  decide (complexity Boolean.interpretation (single (L.slice p.2)) ≤ p.1 * (p.2 + 1) ^ p.1)

/-- Pointwise characterization of `circuitEasyCheck L (c, n) = true`. -/
@[scoped grind =]
theorem circuitEasyCheck_eq_true_iff (L : Language Bool) (c n : ℕ) :
    circuitEasyCheck L (c, n) = true ↔
      complexity Boolean.interpretation (single (L.slice n)) ≤ c * (n + 1) ^ c := by
  classical
  simp [circuitEasyCheck]

private theorem isComputable_circuitEasyCheck (L : Language Bool)
    (hDec : IsDecidable L encBits) :
    IsComputable (circuitEasyCheck L) (encProd encNat encNat) encBool := by
  obtain ⟨g, hg_comp, hg_spec⟩ := exists_isComputable_sliceComplexity_le L hDec
  have hfn := hg_comp.comp ((snd encNat encNat).isComputable.prod (enc := encProd encNat encNat)
    ((by polytime : ComputableInPolyTime (fun q : ℕ × ℕ => q.1 * (q.2 + 1) ^ q.1)
        (encProd encUnary encNat) encNat).isComputable.comp
      (isComputable_prodMap isComputable_natToUnary (isComputable_id encNat))))
  convert hfn using 1
  exact funext fun ⟨c, n⟩ => Bool.eq_iff_iff.mpr
    ((circuitEasyCheck_eq_true_iff L c n).trans (hg_spec n (c * (n + 1) ^ c)).symm)

/-- Extensional semantic `Σ₂⁰` witness for `L ∈ P/poly`: chosen from `circuitEasyCheck L` via
`compileSigma2Form` (`Classical.choose`), retaining pointwise `Universal.runBool` soundness and
eventual completeness. First-order `PA`/`ZFC` instantiation requires a canonical,
`T`-provably-total/sound description rather than this `Classical.choose` witness. -/
noncomputable def circuitEasyForm (L : Language Bool) (hDec : IsDecidable L encBits) :
    Sigma2Form :=
  compileSigma2Form (isComputable_circuitEasyCheck L hDec)

/-- Pointwise `Universal.runBool` soundness, eventual completeness, and non-empty-table certificate
for `(circuitEasyForm L hDec).desc` against `circuitEasyCheck L`. -/
theorem runBool_circuitEasyForm_spec (L : Language Bool) (hDec : IsDecidable L encBits) :
    (circuitEasyForm L hDec).desc.table ≠ [] ∧
      ComputesBool (encProd encNat encNat) (circuitEasyForm L hDec).desc (circuitEasyCheck L) :=
  runBool_compileSigma2Form_spec (isComputable_circuitEasyCheck L hDec)

/-- Fiber truth characterization for any `Sigma2Form` computing `circuitEasyCheck L`. -/
theorem circuitEasy_fiberTrue_iff {L : Language Bool} {s : Sigma2Form}
    (hs : ComputesBool (encProd encNat encNat) s.desc (circuitEasyCheck L)) (c : ℕ) :
    s.FiberTrue c ↔
      ∀ n : ℕ, complexity Boolean.interpretation (single (L.slice n)) ≤ c * (n + 1) ^ c :=
  (hs.fiberTrue_iff c).trans (forall_congr' fun n => circuitEasyCheck_eq_true_iff L c n)

/-- Uniform `Σ₂⁰` characterization of `L ∈ P/poly` for any `Sigma2Form` computing
`circuitEasyCheck L`. -/
theorem circuitEasy_holds_iff_mem_PPoly {L : Language Bool} {s : Sigma2Form}
    (hs : ComputesBool (encProd encNat encNat) s.desc (circuitEasyCheck L)) :
    s.Holds ↔ L ∈ Boolean.PPoly :=
  (exists_congr fun c => circuitEasy_fiberTrue_iff hs c).trans
    Boolean.mem_PPoly_iff_exists_mem_SIZE.symm

/-- Explicit Boolean checker for non-uniform circuit interval hardness of `L` at threshold `M` and
block index `k`: returns `true` vacuously for `k < M`, and for `k ≥ M` tests whether some slice
`n ∈ [H̃ k, H̃ (H̃ k)]` of `L` has De Morgan circuit complexity strictly greater than
`k * (n + 1) ^ k`. -/
noncomputable def circuitBlockHardCheck (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (L : Language Bool) (M k : ℕ) : Bool :=
  open Classical in
  if decide (M ≤ k) then
    ((List.range (clockedGrowth d_H htot (clockedGrowth d_H htot k) + 1)).map fun n =>
      decide (clockedGrowth d_H htot k ≤ n) &&
        decide (k * (n + 1) ^ k < complexity Boolean.interpretation (single (L.slice n)))).any id
  else true

/-- Pointwise characterization of `circuitBlockHardCheck d_H htot L M k = true` at each `k : ℕ`. -/
theorem circuitBlockHardCheck_eq_true_iff (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (L : Language Bool) (M k : ℕ) :
    circuitBlockHardCheck d_H htot L M k = true ↔
      (M ≤ k → ∃ n : ℕ,
        clockedGrowth d_H htot k ≤ n ∧
        n ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) ∧
        k * (n + 1) ^ k < complexity Boolean.interpretation (single (L.slice n))) := by
  classical
  by_cases hk : M ≤ k
  · simp only [circuitBlockHardCheck, hk, decide_true, ↓reduceIte, List.any_eq_true, List.mem_map,
      List.mem_range, Nat.lt_succ_iff, id_eq, true_imp_iff]
    refine ⟨fun ⟨_, ⟨n, hhi, h1⟩, h2⟩ => ?_, fun ⟨n, hlo, hhi, hlt⟩ =>
      ⟨true, ⟨n, hhi, by simp [hlo, hlt]⟩, rfl⟩⟩
    subst h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; exact ⟨n, h2.1, hhi, h2.2⟩
  · simp [circuitBlockHardCheck, hk]

private theorem isComputable_circuitBlockHardCheck_pair (d_H : Universal.Desc)
    (htot : IsTotalGrowthDesc d_H) (L : Language Bool) (hDec : IsDecidable L encBits) :
    IsComputable (fun p : ℕ × ℕ => circuitBlockHardCheck d_H htot L p.1 p.2)
      (encProd encNat encNat) encBool := by
  let encP := encProd encUnary (encProd encUnary encUnary)
  have hpred : IsComputable
      (fun q : (ℕ × ℕ × ℕ) × ℕ => decide (q.1.2.1 ≤ q.2) && !circuitEasyCheck L (q.1.1, q.2))
      (encProd encP encNat) encBool :=
    bool_and.isComputable.comp
      ((by polytime : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ => decide (q.1.2.1 ≤ q.2))
          (encProd encP encNat) encBool).isComputable.prod (enc := encProd encBool encBool)
        (bool_not.isComputable.comp ((isComputable_circuitEasyCheck L hDec).comp
          (by polytime : ComputableInPolyTime (fun q : (ℕ × ℕ × ℕ) × ℕ => (q.1.1, q.2))
            (encProd encP encNat) (encProd encNat encNat)).isComputable)))
  convert isComputable_clockedBlock_check d_H htot
    (isComputable_any_range_binary
      (by polytime : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2 + 1) encP encNat) hpred)
    using 1
  classical
  exact funext fun ⟨M, k⟩ => by
    simp only [circuitBlockHardCheck, circuitEasyCheck, ← _root_.decide_not, not_le]

/-- Extensional semantic `Π₁⁰` interval-hardness witness for `L ∉ P/poly`: obtained uniformly and
in polynomial time in `M` via `hardwirePi1Family` (`Classical.choose`), retaining pointwise
`Universal.runBool` soundness and eventual completeness. First-order `PA`/`ZFC` instantiation
requires a canonical, `T`-provably-total/sound family rather than this `Classical.choose` witness.
-/
noncomputable def circuitBlockHardPi1 (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (L : Language Bool) (hDec : IsDecidable L encBits) (M : ℕ) : Pi1Form :=
  hardwirePi1Family (isComputable_circuitBlockHardCheck_pair d_H htot L hDec) M

/-- `M ↦ circuitBlockHardPi1 d_H htot L hDec M` is computable in polynomial time. -/
theorem computableInPolyTime_circuitBlockHardPi1 (d_H : Universal.Desc)
    (htot : IsTotalGrowthDesc d_H) (L : Language Bool) (hDec : IsDecidable L encBits) :
    ComputableInPolyTime (circuitBlockHardPi1 d_H htot L hDec) encNat Universal.eDesc :=
  computableInPolyTime_hardwirePi1Family (isComputable_circuitBlockHardCheck_pair d_H htot L hDec)

/-- Pointwise `Universal.runBool` soundness, eventual completeness, and non-empty-table certificate
for `circuitBlockHardPi1 d_H htot L hDec M` against `circuitBlockHardCheck d_H htot L M`. -/
theorem runBool_circuitBlockHardPi1_spec (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H)
    (L : Language Bool) (hDec : IsDecidable L encBits) (M : ℕ) :
    (circuitBlockHardPi1 d_H htot L hDec M).table ≠ [] ∧
      ComputesBool encNat (circuitBlockHardPi1 d_H htot L hDec M)
        (circuitBlockHardCheck d_H htot L M) :=
  runBool_hardwirePi1Family_spec (isComputable_circuitBlockHardCheck_pair d_H htot L hDec) M

/-- For any `φ : Pi1Form` computing `circuitBlockHardCheck d_H htot L M`, `Pi1True φ` holds iff
for every `k ≥ M`, some slice `n ∈ [H̃ k, H̃ (H̃ k)]` of `L` requires strictly more than
`k * (n + 1) ^ k` De Morgan gates. -/
theorem pi1True_circuitBlockHard_iff {d_H : Universal.Desc} {htot : IsTotalGrowthDesc d_H}
    {L : Language Bool} {M : ℕ} {φ : Pi1Form}
    (hφ : ComputesBool encNat φ (circuitBlockHardCheck d_H htot L M)) :
    Pi1True φ ↔
      ∀ k ≥ M, ∃ n : ℕ,
        clockedGrowth d_H htot k ≤ n ∧
        n ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) ∧
        k * (n + 1) ^ k < complexity Boolean.interpretation (single (L.slice n)) :=
  hφ.pi1True_iff.trans (forall_congr' fun k => circuitBlockHardCheck_eq_true_iff d_H htot L M k)

/-- Semantic soundness of the circuit interval-hardness step (after Ben-David and Halevi 1992,
unrefereed Technion TR 714, locator not verified): for any `φ` computing
`circuitBlockHardCheck d_H htot L M` and any `s` computing `circuitEasyCheck L`, `Pi1True φ`
unconditionally implies `Pi2NegHolds s` (`L ∉ P/poly`). -/
theorem pi2NegHolds_of_pi1True_circuitBlockHard {d_H : Universal.Desc}
    {htot : IsTotalGrowthDesc d_H} {L : Language Bool} {M : ℕ} {φ : Pi1Form} {s : Sigma2Form}
    (hφ : ComputesBool encNat φ (circuitBlockHardCheck d_H htot L M))
    (hs : ComputesBool (encProd encNat encNat) s.desc (circuitEasyCheck L))
    (hHard : Pi1True φ) :
    Pi2NegHolds s := fun c hc => by
  rw [circuitEasy_fiberTrue_iff hs] at hc
  obtain ⟨n, -, -, hlt⟩ :=
    (pi1True_circuitBlockHard_iff hφ).mp hHard (max c M) (le_max_right c M)
  exact Nat.not_lt_of_ge ((hc n).trans (Nat.mul_le_mul (le_max_left c M)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left c M)))) hlt

/-- Formula-level circuit core (mirroring
`SAT_mem_blockIO_DTIME_of_forall_not_pi1True_satBlockHard`): for any caller-supplied family
`φ : ℕ → Pi1Form` computing `circuitBlockHardCheck d_H htot L`, if every `φ M` fails in `ℕ`, then
on infinitely many massive intervals `[H̃ k, H̃ (H̃ k)]`, every slice `L.slice n` has De Morgan
circuit complexity at most `slowInverse d_H n * (n + 1) ^ (slowInverse d_H n)`. -/
theorem circuit_blockIO_SIZE_of_forall_not_pi1True_circuitBlockHard
    (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H) (L : Language Bool)
    {φ : ℕ → Pi1Form} (hφ : ∀ M, ComputesBool encNat (φ M) (circuitBlockHardCheck d_H htot L M))
    (hNot : ∀ M : ℕ, ¬ Pi1True (φ M)) :
    ∀ M : ℕ, ∃ k ≥ M, ∀ n : ℕ,
      clockedGrowth d_H htot k ≤ n →
      n ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) →
      complexity Boolean.interpretation (single (L.slice n)) ≤
        slowInverse d_H n * (n + 1) ^ (slowInverse d_H n) := fun M => by
  have hM := hNot M
  rw [pi1True_circuitBlockHard_iff (hφ M)] at hM
  push Not at hM
  obtain ⟨k, hk, hall⟩ := hM
  refine ⟨k, hk, fun n hlo hhi => ?_⟩
  have hk_le : k ≤ slowInverse d_H n := by grind
  exact (hall n hlo hhi).trans (Nat.mul_le_mul hk_le (Nat.pow_le_pow_right (Nat.succ_pos n) hk_le))

/-- Formula-level circuit core phrasing
`circuit_blockIO_SIZE_of_forall_not_pi1True_circuitBlockHard`
directly in `BlockInfinitelyOften encBits (clockedGrowth d_H htot)` on
`Cslib.Circuits.Boolean.SIZE`. -/
theorem circuit_mem_blockIO_SIZE_of_forall_not_pi1True_circuitBlockHard
    (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H) (L : Language Bool)
    {φ : ℕ → Pi1Form} (hφ : ∀ M, ComputesBool encNat (φ M) (circuitBlockHardCheck d_H htot L M))
    (hNot : ∀ M : ℕ, ¬ Pi1True (φ M)) :
    (L : Set (List Bool)) ∈ BlockInfinitelyOften encBits (clockedGrowth d_H htot)
      (Boolean.SIZE (fun n => slowInverse d_H n * (n + 1) ^ (slowInverse d_H n) + 1)) := by
  classical
  let s (n : ℕ) := slowInverse d_H n * (n + 1) ^ (slowInverse d_H n)
  let B : Language Bool := Language.ofSlices fun n =>
    if complexity Boolean.interpretation (single (L.slice n)) ≤ s n
    then L.slice n else fun _ => false
  refine ⟨B, fun n => by
      rw [Language.slice_ofSlices]
      split_ifs with h
      · exact h.trans (Nat.le_succ _)
      · exact (Synthesis.const false).complexity_le.trans (Nat.le_add_left 1 (s n)),
    fun M => ?_⟩
  obtain ⟨k, hk, hblk⟩ :=
    circuit_blockIO_SIZE_of_forall_not_pi1True_circuitBlockHard d_H htot L hφ hNot M
  refine ⟨k, hk, by grind,
    ⟨List.replicate (clockedGrowth d_H htot k) false, by simp,
      by simp [clockedGrowth_le_self_comp]⟩, fun w hlo hhi => ?_⟩
  have hslice : B.slice w.length = L.slice w.length := by
    rw [Language.slice_ofSlices, ite_eq_left (hblk w.length hlo hhi)]
  have hmem (K : Language Bool) :
      w ∈ K ↔ K.slice w.length (fun i : Fin w.length => w[i.val]) = true := by
    rw [Language.slice_eq_true_iff, List.ofFn_getElem]
  exact (hmem L).trans (hslice ▸ (hmem B).symm)

/-- Formula-level Natural Proofs usefulness incompatibility across massive intervals: for any
caller-supplied family `φ : ℕ → Pi1Form` computing `circuitBlockHardCheck d_H htot L`, if every
`φ M` fails in `ℕ` and a Boolean-function property `C` is useful against
`SIZE (fun n => slowInverse d_H n * (n + 1) ^ (slowInverse d_H n) + 1)`, then
`L.slice n ∉ C n` across infinitely many massive intervals `[H̃ k, H̃ (H̃ k)]`. -/
theorem not_eventually_mem_useful_of_forall_not_pi1True_circuitBlockHard
    (d_H : Universal.Desc) (htot : IsTotalGrowthDesc d_H) (L : Language Bool)
    {φ : ℕ → Pi1Form} (hφ : ∀ M, ComputesBool encNat (φ M) (circuitBlockHardCheck d_H htot L M))
    (hNot : ∀ M : ℕ, ¬ Pi1True (φ M))
    {C : ∀ n, Set (Cslib.BooleanFunction n)}
    (hUse : Boolean.NaturalProof.IsUseful
      (Boolean.SIZE (fun n => slowInverse d_H n * (n + 1) ^ (slowInverse d_H n) + 1)) C) :
    ∀ M : ℕ, ∃ k ≥ M, ∀ n : ℕ,
      clockedGrowth d_H htot k ≤ n →
      n ≤ clockedGrowth d_H htot (clockedGrowth d_H htot k) →
      L.slice n ∉ C n := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hUse.eventually_lt_complexity
    (s := fun n => slowInverse d_H n * (n + 1) ^ (slowInverse d_H n) + 1)
    subset_rfl fun _ => Nat.le_add_left 1 _)
  intro M
  obtain ⟨k, hk, hblk⟩ :=
    circuit_blockIO_SIZE_of_forall_not_pi1True_circuitBlockHard d_H htot L hφ hNot (max M N₀)
  refine ⟨k, by grind, fun n hlo hhi hmem => ?_⟩
  have := hN₀ n (by grind) (L.slice n) hmem
  have := hblk n hlo hhi
  omega

end Cslib.Complexity.Independence
