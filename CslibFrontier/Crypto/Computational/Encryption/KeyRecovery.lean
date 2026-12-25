/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Computational.Encryption.Basic
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Init

import CslibFrontier.Computability.Probabilistic.Sampling -- shake: keep
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Exact Secret-Key Recovery from Chosen-Message Security

Defines the exact secret-key recovery experiment `keyRecoveryGame` for any word-level public-key
encryption scheme and proves that unrestricted `INDCPAOf` combined with a negligible
decryption-error bound on uniformly sampled challenge bitstrings implies negligible key-recovery
probability (`INDCPAOf.keyRecovery_negligible`).

The reduction samples a uniform `bitsLen κ`-bit challenge word via `Cslib.BitString.sampleList`
(reusing `BitString.uniformList_apply_le`, `BitString.length_of_mem_support_uniformList`, and
`ComputableInPolyTime.sampleList`), embeds it injectively into `Msg` via `ofBits`, submits
`(ofBits κ [], ofBits κ raw)` to the `INDCPAOf` challenger, invokes the key-recovery adversary `K`
on the saved public key, decrypts the challenge ciphertext with `decWord`, and checks equality
with `ofBits κ raw`.

## Scope

* Covers exact secret-key recovery (`sk' = sk`) for schemes whose `INDCPAOf` holds with respect to
  a message encoding `encMsg : Msg ↪ List Bool` with an injective bitstring embedding of length
  `bitsLen κ ≥ κ`.
* No hardness assumption is introduced. No theorem of a cited paper is claimed.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.Encryption.keyRecoveryGame`: exact secret-key recovery experiment for a word-level
  key generator `keyGen`.

## Main results

* `Cslib.Crypto.Encryption.INDCPAOf.keyRecovery_negligible`: unrestricted `INDCPAOf` together with
  negligible decryption error on uniform `bitsLen κ`-bit messages implies negligible exact
  key-recovery probability for every uniform strict PPT adversary.

## References

Background references only.

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 11.2, Attack Game 11.1, p. 436.
-/

public section

namespace Cslib.Crypto.Encryption

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- Exact secret-key recovery experiment for a word-level public-key scheme `keyGen`. -/
@[expose] noncomputable def keyRecoveryGame (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (K : ℕ → List Bool → ProbComp (List Bool)) (κ : ℕ) : Game :=
  ProbComp.eval do
    let (pk, sk) ← keyGen κ
    let sk' ← K κ pk
    return decide (sk' = sk)

private noncomputable def keyRecoveryAdv {Msg : Type} [DecidableEq Msg]
    (bitsLen : ℕ → ℕ) (ofBits : ℕ → List Bool → Msg)
    (decWord : ℕ → List Bool → List Bool → Msg)
    (K : ℕ → List Bool → ProbComp (List Bool)) : AdversaryOf Msg where
  choose κ pk := do
    let raw ← BitString.sampleList (bitsLen κ)
    return ⟨⟨ofBits κ [], ofBits κ raw⟩, encProd encBits encBits (pk, raw)⟩
  guess κ state ct := do
    let p := (Decoder.pair Decoder.bits Decoder.bits).decode state
    let sk' ← K κ p.1
    return decide (decWord κ sk' ct = ofBits κ p.2)

private theorem keyRecovery_false_le {Msg : Type} [DecidableEq Msg]
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (bitsLen : ℕ → ℕ) (ofBits : ℕ → List Bool → Msg)
    (decWord : ℕ → List Bool → List Bool → Msg)
    (hbits_ge : ∀ κ, κ ≤ bitsLen κ)
    (hinj : ∀ κ r₁ r₂, r₁.length = bitsLen κ → r₂.length = bitsLen κ →
      ofBits κ r₁ = ofBits κ r₂ → r₁ = r₂)
    (K : ℕ → List Bool → ProbComp (List Bool)) (κ : ℕ) :
    Game.succProbability (ProbComp.eval (game keyGen encrypt
      (keyRecoveryAdv bitsLen ofBits decWord K) false κ)) ≤ (1 / 2 : ℝ≥0) ^ κ := by
  have hswap : ProbComp.eval (game keyGen encrypt
      (keyRecoveryAdv bitsLen ofBits decWord K) false κ) =
    (ProbComp.eval (keyGen κ)).bind fun keys =>
      (ProbComp.eval (encrypt κ keys.1 (ofBits κ []))).bind fun ct =>
        (ProbComp.eval (K κ keys.1)).bind fun sk' =>
          (BitString.uniformList (bitsLen κ)).map fun raw =>
            decide (decWord κ sk' ct = ofBits κ raw) := by
    simp only [game, gameOn, keyRecoveryAdv, pmf_norm, BitString.eval_sampleList,
      Decoder.decode_enc, Bool.false_eq_true, ↓reduceIte]
    pmf_swap
  have hle_d : (ProbComp.eval (game keyGen encrypt
      (keyRecoveryAdv bitsLen ofBits decWord K) false κ)) true ≤
      (((1 / 2 : ℝ≥0) ^ bitsLen κ : ℝ≥0) : ℝ≥0∞) := by
    rw [← PMF.toOuterMeasure_apply_singleton, hswap]
    refine PMF.toOuterMeasure_bind_le _ _ _ fun keys =>
      PMF.toOuterMeasure_bind_le _ _ _ fun ct =>
        PMF.toOuterMeasure_bind_le _ _ _ fun sk' => ?_
    rw [← PMF.bind_pure_comp]
    let bad : Set (List Bool) := {r | r.length = bitsLen κ ∧ ofBits κ r = decWord κ sk' ct}
    refine (PMF.toOuterMeasure_bind_le_add _ _ bad {true} 0 fun raw hraw hne => by
      simp [show decWord κ sk' ct ≠ ofBits κ raw from fun h =>
        hne ⟨BitString.length_of_mem_support_uniformList hraw, h.symm⟩]).trans ?_
    rcases (show bad.Subsingleton from fun r₁ h1 r₂ h2 =>
      hinj κ r₁ r₂ h1.1 h2.1 (h1.2.trans h2.2.symm)).eq_empty_or_singleton with he | ⟨r₀, hr₀⟩
    · simp [he]
    · simpa [hr₀, PMF.toOuterMeasure_apply_singleton, ENNReal.inv_pow, one_div] using
        BitString.uniformList_apply_le (bitsLen κ) r₀
  exact (Game.succProbability_le_iff_apply_true_le.mpr hle_d).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hbits_ge κ))

private theorem keyRecovery_true_le {Msg : Type} [DecidableEq Msg]
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (bitsLen : ℕ → ℕ) (ofBits : ℕ → List Bool → Msg)
    (decWord : ℕ → List Bool → List Bool → Msg)
    (K : ℕ → List Bool → ProbComp (List Bool)) {ε : ℝ≥0} (κ : ℕ)
    (hε_le : ∀ raw : List Bool, raw.length = bitsLen κ →
      Game.succProbability (ProbComp.eval do
        let (pk, sk) ← keyGen κ
        let ct ← encrypt κ pk (ofBits κ raw)
        return decide (decWord κ sk ct ≠ ofBits κ raw)) ≤ ε) :
    (keyRecoveryGame keyGen K κ).succProbability ≤
      Game.succProbability (ProbComp.eval (game keyGen encrypt
        (keyRecoveryAdv bitsLen ofBits decWord K) true κ)) + ε := by
  let joint := (BitString.uniformList (bitsLen κ)).bind fun raw =>
    (ProbComp.eval (keyGen κ)).bind fun keys =>
      (ProbComp.eval (encrypt κ keys.1 (ofBits κ raw))).bind fun ct =>
        (ProbComp.eval (K κ keys.1)).map fun sk' => (raw, keys.2, ct, sk')
  have hkr_pmf : keyRecoveryGame keyGen K κ = joint.map fun z => decide (z.2.2.2 = z.2.1) := by
    trans (BitString.uniformList (bitsLen κ)).bind fun _ => keyRecoveryGame keyGen K κ
    · exact (PMF.bind_const _ _).symm
    · simp only [joint, keyRecoveryGame, pmf_norm, PMF.bind_const]
      pmf_swap
  have hswap : ProbComp.eval (game keyGen encrypt
      (keyRecoveryAdv bitsLen ofBits decWord K) true κ) =
      joint.map fun z => decide (decWord κ z.2.2.2 z.2.2.1 = ofBits κ z.1) := by
    simp only [game, gameOn, keyRecoveryAdv, joint, pmf_norm, BitString.eval_sampleList,
      Decoder.decode_enc, ↓reduceIte]
    pmf_swap
  have herr_le : joint.toOuterMeasure
      {z | decWord κ z.2.1 z.2.2.1 ≠ ofBits κ z.1} ≤ (ε : ℝ≥0∞) := by
    refine (PMF.toOuterMeasure_bind_le_add _ _ ∅ _ (ε : ℝ≥0∞) fun raw hraw _ => ?_).trans (by simp)
    have hstep := Game.succProbability_le_iff_apply_true_le.mp
      (hε_le raw (BitString.length_of_mem_support_uniformList hraw))
    simp only [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_map_apply, ProbComp.eval_bind, ProbComp.eval_pure] at hstep ⊢
    refine (tsum_le_tsum fun keys => ?_).trans hstep
    gcongr with ct
    by_cases hbad : decWord κ keys.2 ct = ofBits κ raw
    · simp [hbad, Set.preimage]
    · exact (MeasureTheory.measure_mono (Set.subset_univ _)).trans_eq
        (by simp [PMF.toOuterMeasure_apply, PMF.tsum_coe, hbad])
  have hsum : joint.toOuterMeasure {z | z.2.2.2 = z.2.1} ≤
      joint.toOuterMeasure {z | decWord κ z.2.2.2 z.2.2.1 = ofBits κ z.1} +
      joint.toOuterMeasure {z | decWord κ z.2.1 z.2.2.1 ≠ ofBits κ z.1} :=
    (MeasureTheory.measure_mono (μ := joint.toOuterMeasure) fun z hz =>
      if h : decWord κ z.2.1 z.2.2.1 = ofBits κ z.1 then
        Or.inl (show decWord κ z.2.2.2 z.2.2.1 = ofBits κ z.1 by rwa [show z.2.2.2 = z.2.1 from hz])
      else Or.inr h).trans (MeasureTheory.measure_union_le _ _)
  rw [← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    ← PMF.toOuterMeasure_apply_singleton, ENNReal.coe_add, Game.coe_succProbability_ennreal,
    ← PMF.toOuterMeasure_apply_singleton, hkr_pmf, hswap,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  simpa [Set.preimage] using hsum.trans (by gcongr)

/-- Unrestricted `INDCPAOf` implies negligible exact secret-key recovery probability whenever
`bitsLen κ ≥ κ` uniformly random challenge bits embed injectively in polynomial time into `Msg`
with negligible decryption-error probability. -/
theorem INDCPAOf.keyRecovery_negligible {Msg : Type} [DecidableEq Msg] {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hind : INDCPAOf encMsg keyGen encrypt)
    (bitsLen : ℕ → ℕ) (ofBits : ℕ → List Bool → Msg)
    (decWord : ℕ → List Bool → List Bool → Msg)
    (hbitsLen : ComputableInPolyTime bitsLen encUnary encUnary)
    (hofBits : ComputableInPolyTime (fun p : ℕ × List Bool => ofBits p.1 p.2)
      (encProd encUnary encBits) encMsg)
    (hdecWord : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => decWord p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encMsg)
    (hbits_ge : ∀ κ, κ ≤ bitsLen κ)
    (hinj : ∀ κ r₁ r₂, r₁.length = bitsLen κ → r₂.length = bitsLen κ →
      ofBits κ r₁ = ofBits κ r₂ → r₁ = r₂)
    (hfail : ∃ ε : ℕ → ℝ≥0, Negligible ε ∧ ∀ κ (raw : List Bool), raw.length = bitsLen κ →
      Game.succProbability (ProbComp.eval do
        let (pk, sk) ← keyGen κ
        let ct ← encrypt κ pk (ofBits κ raw)
        return decide (decWord κ sk ct ≠ ofBits κ raw)) ≤ ε κ)
    (K : ℕ → List Bool → ProbComp (List Bool))
    (hK : IsPPTOn (encProd encUnary encBits) encBits (fun p => K p.1 p.2)) :
    Negligible fun κ => (keyRecoveryGame keyGen K κ).succProbability := by
  let adv := keyRecoveryAdv bitsLen ofBits decWord K
  have hadv : adv.IsPPT encMsg := by
    have hraw := (hbitsLen.comp (ComputableInPolyTime.fst'
      (ComputableInPolyTime.id' (encIn := encProd encUnary encBits)))).sampleList
    refine ⟨?_, by realize_ppt [adv, keyRecoveryAdv]⟩
    exact (hraw.map_with
      (f := fun p raw => ChoiceOut.mk ⟨ofBits p.1 [], ofBits p.1 raw⟩
        (encProd encBits encBits (p.2, raw)))
      (encChoiceOut_mk_polyTime encMsg (by realize_ppt) (by realize_ppt))).congr
      fun _ => by simp only [adv, keyRecoveryAdv, bind_pure_comp, Function.comp_def]
  obtain ⟨ε, hε, hε_le⟩ := hfail
  let g (b : Bool) (κ : ℕ) := ProbComp.eval (game keyGen encrypt adv b κ)
  have hbound (κ : ℕ) : (keyRecoveryGame keyGen K κ).succProbability ≤
      Game.advantage (g false κ) (g true κ) + ε κ + (1 / 2 : ℝ≥0) ^ κ := by
    have hdiff := Game.succProbability_le_add_of_advantage_le (g₀ := g true κ) (g₁ := g false κ)
      le_rfl
    rw [Game.advantage_comm] at hdiff
    have h1 := keyRecovery_true_le keyGen encrypt bitsLen ofBits decWord K κ (hε_le κ)
    have h2 := keyRecovery_false_le keyGen encrypt bitsLen ofBits decWord hbits_ge hinj K κ
    exact (h1.trans (add_le_add (hdiff.trans (add_le_add h2 le_rfl)) le_rfl)).trans_eq (by ac_rfl)
  have hneg := hind adv hadv
  have hpow : Negligible (fun κ => (1 / 2 : ℝ≥0) ^ κ) := by
    simpa only [one_div_pow, one_pow] using negligible_one_div_two_pow
  negligible using hbound

-- Negative witness for `keyRecoveryGame`: a trivial constant key generator is broken with
-- probability `1` by the constant adversary.
private example (κ : ℕ) :
    (keyRecoveryGame (fun _ => pure ([], [])) (fun _ _ => pure []) κ).succProbability = 1 := by
  simp [keyRecoveryGame, Game.succProbability, PMF.pure_apply]

end Cslib.Crypto.Encryption
