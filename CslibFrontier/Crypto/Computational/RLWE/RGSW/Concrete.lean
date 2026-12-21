/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.RGSW.Concrete.Transfers

import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.List.Sections
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Security Breaks and Re-exported Transfers for RGSW

Re-exports `CslibFrontier.Crypto.Computational.RLWE.RGSW.Concrete.Transfers` (scaled CMux-tree
decryption margins, gadget-overflow necessity counterexamples, keyless bijective ciphertext shift,
and finite-control rank-1 `ModuleLWE` transfers) and proves sharp computational and statistical
breaks for base-`2^b` RGSW encryption over `Negacyclic (ZMod q) d`:

* **Strict-PPT noiseless even-modulus parity break** (`rgswNoiselessParityDistinguisher`,
  `isPPT_rgswNoiselessParityDistinguisher`, `succProbability_rgswNoiselessParity_zero`,
  `succProbability_rgswNoiselessParity_one`, `succProbability_rgswNoiselessParity_uniform_le`,
  `advantage_rgswNoiselessParity_zero_one`, `advantage_rgswNoiselessParity_uniform_ge`,
  `not_rgsw_controlWithin_of_noiseless`, `not_rgsw_indistinguishable_of_noiseless`): a uniform
  strict-PPT `ModuleLWE.evalMod2` (`X = 1 mod 2`) parity distinguisher breaks noiseless RGSW for
  even `q` (`2 ∣ q`) and `0 < d` with exact advantage `1 - (1 / 2) ^ (2 * ℓ)` between `0` and
  `1` (and advantage `≥ 1 - 2 * (1 / 2) ^ (2 * ℓ)` against `ModuleLWE.uniformEnsemble`), refuting
  `WithinDistinguisherControl` for an explicit `PolynomiallyBounded` `ControlProfile` and refuting
  asymptotic `ComputationallyIndistinguishable` whenever `∃ᶠ κ, 0 < d κ ∧ 0 < ℓ κ ∧ 2 ∣ q κ`.
* **Exhaustive-search bounded-noise statistical break** (`rgswSecretSearchDistinguisher`,
  `succProbability_rgswSecretSearch_eq_one`, `succProbability_rgswSecretSearch_uniform_le`,
  `advantage_rgswSecretSearch_ge`): a Lean-computable unbounded exhaustive-search distinguisher over
  `(ZMod q)^d` (without any TM/Word-RAM running-time bound) lower-bounds the statistical
  distinguishing advantage between `B_e`-bounded-error RGSW encryptions of `0` and
  `ModuleLWE.uniformEnsemble` by `1 - (((2 * B_e κ + 1) ^ (2 * ℓ κ)) / q κ ^ (2 * ℓ κ - 1)) ^ d κ`
  whenever `0 < ℓ κ`.

## Main definitions

* `Cslib.Crypto.RLWE.rgswNoiselessParityDistinguisher`: uniform strict-PPT noiseless
  even-modulus `X = 1 (mod 2)` parity distinguisher.
* `Cslib.Crypto.RLWE.rgswSecretSearchDistinguisher`: unbounded exhaustive-search bounded-noise
  secret-search distinguisher (no TM running-time bound is proved).

## Main results

* `Cslib.Crypto.RLWE.isPPT_rgswNoiselessParityDistinguisher`,
  `Cslib.Crypto.RLWE.succProbability_rgswNoiselessParity_zero`,
  `Cslib.Crypto.RLWE.succProbability_rgswNoiselessParity_one`,
  `Cslib.Crypto.RLWE.succProbability_rgswNoiselessParity_uniform_le`,
  `Cslib.Crypto.RLWE.advantage_rgswNoiselessParity_zero_one`,
  `Cslib.Crypto.RLWE.advantage_rgswNoiselessParity_uniform_ge`,
  `Cslib.Crypto.RLWE.not_rgsw_controlWithin_of_noiseless`,
  `Cslib.Crypto.RLWE.not_rgsw_indistinguishable_of_noiseless`: strict-PPT noiseless even-modulus
  breaks on RGSW.
* `Cslib.Crypto.RLWE.succProbability_rgswSecretSearch_eq_one`,
  `Cslib.Crypto.RLWE.succProbability_rgswSecretSearch_uniform_le`,
  `Cslib.Crypto.RLWE.advantage_rgswSecretSearch_ge`: exhaustive-search bounded-noise statistical
  lower bounds against `ModuleLWE.uniformEnsemble`.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Probability Probability.ControlTime Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix NNReal ENNReal

/-! ### Strict-PPT Noiseless Parity Break and Exhaustive Secret-Search Break -/

private def rgswParityWord (ℓ d : ℕ) (sw : List Bool) : Bool :=
  let p := ModuleLWE.sampleDecoder.decode sw
  let aRes := ModuleLWE.entryResidues (2 * ℓ) 1 d
    ((Decoder.list (Decoder.list Decoder.nat)).decode p.1)
  let bRes := ModuleLWE.chunkResidues (2 * ℓ) d p.2
  let oddSum (cs : List ℕ) : Bool := (cs.countP (fun v => decide (v % 2 = 1))) % 2 == 1
  let allZero := (List.range (2 * ℓ)).all fun k => !oddSum (bRes.getD k [])
  let allEq := (List.range (2 * ℓ)).all fun k =>
    oddSum (bRes.getD k []) == oddSum ((aRes.getD k []).getD 0 [])
  allZero || allEq

/-- Family-indexed strict-PPT RGSW parity distinguisher for noiseless even-modulus instances. -/
def rgswNoiselessParityDistinguisher (ℓ d : ℕ → ℕ) : Crypto.Distinguisher :=
  fun κ sw => pure (rgswParityWord (ℓ κ) (d κ) sw)

private theorem oddSum_polyResidues {d q : ℕ} [NeZero q] (hq2 : 2 ∣ q) (f : Fin d → ZMod q) :
    ((polyResidues f).countP (fun v => decide (v % 2 = 1)) % 2 == 1) =
      decide (ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs f) = 1) := by
  have hcount : ((polyResidues f).countP (fun v => decide (v % 2 = 1)) : ZMod 2) =
      ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs f) := by
    rw [polyResidues, List.countP_ofFn, Finset.card_filter, Nat.cast_sum, ModuleLWE.evalMod2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Negacyclic.coeffs_ofCoeffs,
      show ZMod.castHom hq2 (ZMod 2) (f i) = (((f i).val % 2 : ℕ) : ZMod 2) by
        rw [ZMod.natCast_mod, ← map_natCast (ZMod.castHom hq2 (ZMod 2)), ZMod.natCast_zmod_val]]
    rcases Nat.mod_two_eq_zero_or_one (f i).val with h | h <;> simp [h]
  rw [← hcount]
  rcases Nat.mod_two_eq_zero_or_one ((polyResidues f).countP (fun v => decide (v % 2 = 1)))
      with h | h <;>
    simp [h, ← ZMod.natCast_mod]

private theorem all_range_iff_forall_fin {m : ℕ} (P : ℕ → Bool) :
    (List.range m).all P = true ↔ ∀ k : Fin m, P k.val = true := by
  simp only [List.all_eq_true, List.mem_range]
  exact ⟨fun h k => h k.val k.isLt, fun h k hk => h ⟨k, hk⟩⟩

private theorem polyVecResidues_getD {d q m : ℕ} (v : Fin m → Fin d → ZMod q)
    {k : ℕ} (hk : k < m) :
    (polyVecResidues v).getD k [] = polyResidues (v ⟨k, hk⟩) := by
  simp [polyVecResidues, List.getD_eq_getElem?_getD, hk]

private theorem encodeMatrix_col0_getD {d q m : ℕ} (A : Matrix (Fin m) (Fin 1) (Fin d → ZMod q))
    {k : ℕ} (hk : k < m) :
    ((List.ofFn fun i : Fin m => polyVecResidues (A i)).getD k []).getD 0 [] =
      polyResidues (A ⟨k, hk⟩ 0) := by
  simp [List.getD_eq_getElem?_getD, hk, polyVecResidues]

private theorem rgswParityWord_encodeSample {d q ℓ : ℕ} [NeZero q] (hq2 : 2 ∣ q)
    (p : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q)) :
    rgswParityWord ℓ d (ModuleLWE.encodeSample p) =
      decide ((∀ k : Fin (2 * ℓ), ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (p.2 k)) = 0) ∨
        (∀ k : Fin (2 * ℓ), ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (p.2 k)) =
          ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (p.1 k 0)))) := by
  have h0 : ∀ x : ZMod 2, (!(decide (x = 1))) = decide (x = 0) := by decide
  have heq : ∀ x y : ZMod 2, (decide (x = 1) == decide (y = 1)) = decide (x = y) := by decide
  unfold rgswParityWord ModuleLWE.encodeSample
  dsimp only
  rw [ModuleLWE.sampleDecoder.decode_enc, ModuleLWE.entryResidues_encodeMatrix,
    ModuleLWE.chunkResidues_flattenPolyVec]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [Bool.or_eq_true, all_range_iff_forall_fin, polyVecResidues_getD _ (Fin.isLt _),
    encodeMatrix_col0_getD _ (Fin.isLt _), oddSum_polyResidues hq2, h0, heq, decide_eq_true_eq]

/-- `rgswNoiselessParityDistinguisher` is uniform strict PPT whenever `ℓ` and `d` are unary
polynomial-time computable. -/
theorem isPPT_rgswNoiselessParityDistinguisher {ℓ d : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    IsPPTOn (encProd encUnary encBits) encBool
      fun x => rgswNoiselessParityDistinguisher ℓ d x.1 x.2 := by
  have _ := ModuleLWE.sampleDecoder.computableInPolyTime
  have _ := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime
  have _ := hℓ.comp (ComputableInPolyTime.fst encUnary encBits)
  have _ := hd.comp (ComputableInPolyTime.fst encUnary encBits)
  have hword : ComputableInPolyTime (fun x : ℕ × List Bool => rgswParityWord (ℓ x.1) (d x.1) x.2)
      (encProd encUnary encBits) encBool := by
    realize_ppt [rgswParityWord]
  exact hword.isPPTOn

/-- On noiseless (`0` error) RGSW encryptions of `0` with an even modulus `2 ∣ q`,
`rgswNoiselessParityDistinguisher` accepts with probability `1`. -/
theorem succProbability_rgswNoiselessParity_zero (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    {κ : ℕ} (hq2 : 2 ∣ q κ) :
    Game.succProbability (distinguishingGame
      (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 0) κ)
      (rgswNoiselessParityDistinguisher ℓ d κ)) = 1 := by
  rw [Game.succProbability_eq_one_iff]
  simp only [distinguishingGame_eq_bind, rgswEncodedEnsemble, rgswCiphertextLaw,
    rgswNoiselessParityDistinguisher, ProbComp.eval_pure, pmf_norm, Pi.zero_apply, neg_zero,
    zero_mul, smul_zero, add_zero]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₀ _ =>
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ => ?_
  rw [encodeRGSW]
  set p := (pairToRGSWEquiv (d κ) (q κ) (ℓ κ)).symm
    ⟨fun j => ⟨a₀ j, a₀ j * s⟩, fun j => ⟨a₁ j, a₁ j * s⟩⟩
  rw [rgswParityWord_encodeSample hq2]
  have hm (k : Fin (2 * ℓ κ)) :
      Negacyclic.ofCoeffs (p.2 k) = Negacyclic.ofCoeffs (p.1 k 0) * s := by
    by_cases hk : k.val < ℓ κ <;> ext i <;> simp [p, pairToRGSWEquiv, hk, Negacyclic.coeffs_mul]
  rcases ZMod.eq_zero_or_one (ModuleLWE.evalMod2 (q κ) (d κ) hq2 s) with hs | hs <;>
    simp [hm, ModuleLWE.evalMod2_mul, hs]

private theorem prob_uniform_forall_eq {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    [DecidableEq ι] (P : ι → α → Bool) :
    ((PMF.uniformOfFintype (ι → α)).map fun w => decide (∀ i : ι, P i (w i) = true)) true =
      ∏ i : ι, ((PMF.uniformOfFintype α).map (P i)) true := by
  have hfun : (fun w : ι → α => decide (∀ i : ι, P i (w i) = true)) =
      (fun g : ι → Bool => decide (g = fun _ => true)) ∘ (fun w i => P i (w i)) :=
    funext fun w => by simp [funext_iff]
  rw [hfun, ← PMF.map_comp, Probability.PMF.map_decide_eq_apply_true,
    ← Probability.PMF.pi_uniformOfFintype, ← Probability.PMF.pi_map, Probability.PMF.pi_apply]

private theorem prob_evalMod2_uniform_eq_half {d q : ℕ} [NeZero q] (hd : 0 < d) (hq2 : 2 ∣ q)
    (target : ZMod 2) :
    ((PMF.uniformOfFintype (Fin d → ZMod q)).map fun f =>
      decide (ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs f) = target)) true = 1 / 2 := by
  suffices h : (PMF.uniformOfFintype (Fin d → ZMod q)).map
      (fun f => decide (ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs f) = target)) =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).map
        fun a => decide (ModuleLWE.evalMod2 q d hq2 a = 0) by
    rw [h]
    simpa [PMF.map] using ModuleLWE.uniform_evalMod2_zero_prob d q hd hq2
  rcases ZMod.eq_zero_or_one target with rfl | rfl
  · relabel_uniform Negacyclic.coeffsEquiv.symm
  · relabel_uniform (Negacyclic.coeffsEquiv.symm.trans (Equiv.addRight 1)) with f
    have h1 : ∀ x : ZMod 2, (x = 1 ↔ x + 1 = 0) := by decide
    rw [show (Negacyclic.coeffsEquiv.symm.trans (Equiv.addRight 1)) f = Negacyclic.ofCoeffs f + 1
        from rfl, ModuleLWE.evalMod2_add, ModuleLWE.evalMod2_one q d hd hq2]
    simp [h1]

private theorem prob_uniform_all_evalMod2_eq {d q m : ℕ} [NeZero q] (hd : 0 < d) (hq2 : 2 ∣ q)
    (g : Fin m → ZMod 2) :
    ((PMF.uniformOfFintype (Fin m → Fin d → ZMod q)).map fun v =>
      decide (∀ k : Fin m, ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (v k)) = g k)) true =
      (1 / 2 : ℝ≥0∞) ^ m := by
  have hfac := prob_uniform_forall_eq (fun k (f : Fin d → ZMod q) =>
    decide (ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs f) = g k))
  simp only [decide_eq_true_eq, prob_evalMod2_uniform_eq_half hd hq2] at hfac
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hfac

private theorem evalMod2_smul {d q : ℕ} (hq2 : 2 ∣ q) (c : ZMod q)
    (p : Negacyclic (ZMod q) d) :
    ModuleLWE.evalMod2 q d hq2 (c • p) =
      ZMod.castHom hq2 (ZMod 2) c * ModuleLWE.evalMod2 q d hq2 p := by
  simp only [ModuleLWE.evalMod2, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, map_mul,
    ← Finset.mul_sum]

private theorem rgswNoiselessOne_parity_body {d q b ℓ : ℕ} (hd : 0 < d) (hq2 : 2 ∣ q)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (s₀ : Negacyclic (ZMod q) d) (k : Fin (2 * ℓ)) :
    let C : RGSWCiphertext d q ℓ :=
      ⟨fun j => ⟨a₀ j, a₀ j * s₀ + (2 ^ (j.val * b) : ZMod q) • (-(1 : Negacyclic _ _) * s₀)⟩,
       fun j => ⟨a₁ j, a₁ j * s₀ + (2 ^ (j.val * b) : ZMod q) • (1 : Negacyclic _ _)⟩⟩
    ModuleLWE.evalMod2 q d hq2 (Negacyclic.ofCoeffs (((pairToRGSWEquiv d q ℓ).symm C).2 k)) =
      if h : k.val < ℓ then
        (ModuleLWE.evalMod2 q d hq2 (a₀ ⟨k.val, h⟩) +
          ZMod.castHom hq2 (ZMod 2) (2 ^ (k.val * b) : ZMod q)) *
            ModuleLWE.evalMod2 q d hq2 s₀
      else
        ModuleLWE.evalMod2 q d hq2 (a₁ ⟨k.val - ℓ, by omega⟩) *
            ModuleLWE.evalMod2 q d hq2 s₀ +
          ZMod.castHom hq2 (ZMod 2) (2 ^ ((k.val - ℓ) * b) : ZMod q) := by
  intro C
  have hneg (p : Negacyclic (ZMod q) d) :
      ModuleLWE.evalMod2 q d hq2 (-p) = ModuleLWE.evalMod2 q d hq2 p := by
    have hm1 : ZMod.castHom hq2 (ZMod 2) (-1 : ZMod q) = 1 := by
      rw [map_neg, map_one]
      decide
    simpa [hm1, neg_one_smul] using evalMod2_smul hq2 (-1 : ZMod q) p
  by_cases hk : k.val < ℓ
  · have hm : Negacyclic.ofCoeffs (((pairToRGSWEquiv d q ℓ).symm C).2 k) =
        a₀ ⟨k.val, hk⟩ * s₀ + (2 ^ (k.val * b) : ZMod q) • (-s₀) :=
      Negacyclic.ext (funext fun i => by simp [C, pairToRGSWEquiv, hk])
    simp [hm, hk, ModuleLWE.evalMod2_add, ModuleLWE.evalMod2_mul, evalMod2_smul hq2, hneg, add_mul]
  · have hm : Negacyclic.ofCoeffs (((pairToRGSWEquiv d q ℓ).symm C).2 k) =
        a₁ ⟨k.val - ℓ, by omega⟩ * s₀ + (2 ^ ((k.val - ℓ) * b) : ZMod q) • (1 : Negacyclic _ _) :=
      Negacyclic.ext (funext fun i => by simp [C, pairToRGSWEquiv, hk])
    simp [hm, hk, ModuleLWE.evalMod2_add, ModuleLWE.evalMod2_mul, evalMod2_smul hq2,
      ModuleLWE.evalMod2_one q d hd hq2]

private theorem rgswNoiselessOne_parity_event {d q b ℓ : ℕ} [NeZero q] (hd : 0 < d) (hq2 : 2 ∣ q)
    (a₀ a₁ : Fin ℓ → Negacyclic (ZMod q) d) (s₀ : Negacyclic (ZMod q) d) :
    let C : RGSWCiphertext d q ℓ :=
      ⟨fun j => ⟨a₀ j, a₀ j * s₀ + (2 ^ (j.val * b) : ZMod q) • (-(1 : Negacyclic _ _) * s₀)⟩,
       fun j => ⟨a₁ j, a₁ j * s₀ + (2 ^ (j.val * b) : ZMod q) • (1 : Negacyclic _ _)⟩⟩
    rgswParityWord ℓ d (encodeRGSW C) =
      decide (∀ k : Fin (2 * ℓ),
        ModuleLWE.evalMod2 q d hq2
            (Negacyclic.ofCoeffs ((rgswVecSplitEquiv d q ℓ).symm (a₀, a₁) k)) =
          if _ : k.val < ℓ then
            if ModuleLWE.evalMod2 q d hq2 s₀ = 0 then 0
            else ZMod.castHom hq2 (ZMod 2) (2 ^ (k.val * b) : ZMod q)
          else ZMod.castHom hq2 (ZMod 2) (2 ^ ((k.val - ℓ) * b) : ZMod q)) := by
  intro C
  rw [encodeRGSW]
  set p := (pairToRGSWEquiv d q ℓ).symm C
  rw [rgswParityWord_encodeSample hq2]
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp
  · have hp1 (k : Fin (2 * ℓ)) : Negacyclic.ofCoeffs (p.1 k 0) =
        Negacyclic.ofCoeffs ((rgswVecSplitEquiv d q ℓ).symm (a₀, a₁) k) := by
      by_cases hk : k.val < ℓ <;> simp [p, C, pairToRGSWEquiv, rgswVecSplitEquiv, hk]
    have hpow0 : ZMod.cast (1 : ZMod q) = (1 : ZMod 2) := by
      rw [← ZMod.castHom_apply (h := hq2) (1 : ZMod q), map_one]
    have h0iff : ∀ x y : ZMod 2, x + y = 0 ↔ x = y := by decide
    have h1ne : ∀ x : ZMod 2, x + 1 ≠ x := by decide
    refine Bool.eq_iff_iff.mpr ?_
    simp only [decide_eq_true_eq, hp1]
    dsimp only [p, C]
    simp only [rgswNoiselessOne_parity_body (b := b) hd hq2 a₀ a₁ s₀]
    rcases ZMod.eq_zero_or_one (ModuleLWE.evalMod2 q d hq2 s₀) with hσ | hσ
    · rw [or_iff_right fun hz =>
        (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [hσ, hpow0] using hz ⟨ℓ, by omega⟩)]
      simp only [hσ, ite_true]
      exact forall_congr' fun k => by
        by_cases hlt : k.val < ℓ <;> simp [rgswVecSplitEquiv, hlt, eq_comm]
    · rw [or_iff_left fun heq => h1ne (ModuleLWE.evalMod2 q d hq2 (a₀ ⟨0, hℓ⟩))
        (by simpa [rgswVecSplitEquiv, hℓ, hσ, hpow0] using heq ⟨0, by omega⟩)]
      simp only [hσ, ite_eq_right (by decide : (1 : ZMod 2) ≠ 0)]
      exact forall_congr' fun k => by
        by_cases hlt : k.val < ℓ <;> simp [rgswVecSplitEquiv, hlt, h0iff]

private theorem prob_rgswNoiselessOne_fixed_secret {d q b ℓ : ℕ} [NeZero q] (hd : 0 < d)
    (hq2 : 2 ∣ q) (s₀ : Negacyclic (ZMod q) d) :
    ((PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a₀ =>
      (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun a₁ =>
        PMF.pure (rgswParityWord ℓ d (encodeRGSW
          ⟨fun j => ⟨a₀ j, a₀ j * s₀ + (2 ^ (j.val * b) : ZMod q) •
              (-(1 : Negacyclic _ _) * s₀)⟩,
           fun j => ⟨a₁ j, a₁ j * s₀ + (2 ^ (j.val * b) : ZMod q) •
              (1 : Negacyclic _ _)⟩⟩))) true =
      (1 / 2 : ℝ≥0∞) ^ (2 * ℓ) := by
  rw [← prob_uniform_all_evalMod2_eq hd hq2 (fun k : Fin (2 * ℓ) =>
    if _ : k.val < ℓ then
      if ModuleLWE.evalMod2 q d hq2 s₀ = 0 then 0
      else ZMod.castHom hq2 (ZMod 2) (2 ^ (k.val * b) : ZMod q)
    else ZMod.castHom hq2 (ZMod 2) (2 ^ ((k.val - ℓ) * b) : ZMod q))]
  refine congrArg (fun μ : PMF Bool => μ true) ?_
  relabel_uniform (rgswVecSplitEquiv d q ℓ).symm with p
  exact congrArg PMF.pure (rgswNoiselessOne_parity_event (b := b) hd hq2 p.1 p.2 s₀)

/-- On noiseless (`0` error) RGSW encryptions of `1` with `0 < d` and an even modulus `2 ∣ q`,
`rgswNoiselessParityDistinguisher` accepts with exact probability `(1 / 2) ^ (2 * ℓ)` (and `1`
when `ℓ = 0`). -/
theorem succProbability_rgswNoiselessParity_one (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    {κ : ℕ} (hd : 0 < d κ) (hq2 : 2 ∣ q κ) :
    Game.succProbability (distinguishingGame
      (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 1) κ)
      (rgswNoiselessParityDistinguisher ℓ d κ)) = (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) := by
  rw [Game.succProbability_eq_iff_apply_true_eq]
  simp only [distinguishingGame_eq_bind, rgswEncodedEnsemble, rgswCiphertextLaw,
    rgswNoiselessParityDistinguisher, ProbComp.eval_pure, pmf_norm, Pi.zero_apply, add_zero]
  exact (Probability.PMF.bind_apply_of_forall _ fun s =>
    prob_rgswNoiselessOne_fixed_secret (b := b κ) hd hq2 s).trans (by
      simp only [ENNReal.coe_pow, ENNReal.coe_div two_ne_zero, ENNReal.coe_one, ENNReal.coe_ofNat])

/-- On `ModuleLWE.uniformEnsemble` with `0 < d` and an even modulus `2 ∣ q`,
`rgswNoiselessParityDistinguisher` accepts with probability at most `2 * (1 / 2) ^ (2 * ℓ)`. -/
theorem succProbability_rgswNoiselessParity_uniform_le (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {κ : ℕ} (hd : 0 < d κ) (hq2 : 2 ∣ q κ) :
    Game.succProbability (distinguishingGame
      (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ)
      (rgswNoiselessParityDistinguisher ℓ d κ)) ≤ 2 * (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) := by
  have hle :
      (distinguishingGame (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ)
        (rgswNoiselessParityDistinguisher ℓ d κ)) true ≤ 2 * (1 / 2 : ℝ≥0∞) ^ (2 * ℓ κ) := by
    let pairLaw := PMF.uniformOfFintype
      (Matrix (Fin (2 * ℓ κ)) (Fin 1) (Fin (d κ) → ZMod (q κ)) ×
        (Fin (2 * ℓ κ) → Fin (d κ) → ZMod (q κ)))
    have hbranch (g : _ → Fin (2 * ℓ κ) → ZMod 2) :
        (pairLaw.map fun p => decide (∀ k : Fin (2 * ℓ κ),
          ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.2 k)) = g p.1 k)) true =
          (1 / 2 : ℝ≥0∞) ^ (2 * ℓ κ) := by
      dsimp only [pairLaw]
      rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
      exact Probability.PMF.bind_apply_of_forall _ fun A => by
        rw [PMF.map_comp]
        exact prob_uniform_all_evalMod2_eq hd hq2 (g A)
    rw [distinguishingGame_eq_bind, ModuleLWE.uniformEnsemble]
    simp only [pmf_norm, rgswNoiselessParityDistinguisher, ProbComp.eval_pure,
      rgswParityWord_encodeSample hq2]
    refine (Cslib.Probability.PMF.map_true_le_add pairLaw
      (A := fun p => decide (∀ k : Fin (2 * ℓ κ),
        ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.2 k)) = 0))
      (B := fun p => decide (∀ k : Fin (2 * ℓ κ),
        ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.2 k)) =
          ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (p.1 k 0))))
      fun p _ hp => by simpa using hp).trans ?_
    rw [hbranch fun _ _ => 0, hbranch fun A k =>
      ModuleLWE.evalMod2 (q κ) (d κ) hq2 (Negacyclic.ofCoeffs (A k 0)), ← two_mul]
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Exact distinguishing advantage `1 - (1 / 2) ^ (2 * ℓ κ)` of
`rgswNoiselessParityDistinguisher` between noiseless encryptions of `0` and `1` for `0 < d κ`
and even modulus `2 ∣ q κ` (evaluating to `0` at `ℓ κ = 0`). -/
theorem advantage_rgswNoiselessParity_zero_one (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    {κ : ℕ} (hd : 0 < d κ) (hq2 : 2 ∣ q κ) :
    Game.advantage
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
            (fun _ => 0) κ)
          (rgswNoiselessParityDistinguisher ℓ d κ))
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
            (fun _ => 1) κ)
          (rgswNoiselessParityDistinguisher ℓ d κ)) =
      1 - (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) := by
  have h0 := succProbability_rgswNoiselessParity_zero d q b ℓ secret hq2
  have h1 := succProbability_rgswNoiselessParity_one d q b ℓ secret hd hq2
  rw [Game.succProbability_eq_one_iff] at h0
  rw [h0, Game.advantage_pure_true_left, Game.failProbability_eq, h1]

/-- Lower bound `1 - 2 * (1 / 2) ^ (2 * ℓ κ)` on the distinguishing advantage of
`rgswNoiselessParityDistinguisher` between noiseless encryptions of `0` and
`ModuleLWE.uniformEnsemble` (truncated to `0` in `ℝ≥0` when `ℓ κ = 0`). -/
theorem advantage_rgswNoiselessParity_uniform_ge (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    {κ : ℕ} (hd : 0 < d κ) (hq2 : 2 ∣ q κ) :
    1 - 2 * (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) ≤
      Game.advantage
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
            (fun _ => 0) κ)
          (rgswNoiselessParityDistinguisher ℓ d κ))
        (distinguishingGame
          (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ)
          (rgswNoiselessParityDistinguisher ℓ d κ)) := by
  have h0 := succProbability_rgswNoiselessParity_zero d q b ℓ secret hq2
  have hu := succProbability_rgswNoiselessParity_uniform_le d q ℓ hd hq2
  rw [Game.succProbability_eq_one_iff] at h0
  rw [h0, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left hu 1

/-- Single schedule-fixed polynomial `ControlProfile` refuting `WithinDistinguisherControl` on
noiseless RGSW encryptions of `0` vs `1` whenever `0 < d κ`, `2 ∣ q κ`, and
`ε κ B < 1 - (1 / 2) ^ (2 * ℓ κ)`. -/
theorem not_rgsw_controlWithin_of_noiseless {ℓ d : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (q b : ℕ → ℕ) [∀ κ, NeZero (q κ)]
        (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
        {κ : ℕ} (_hd_pos : 0 < d κ) (_hq2 : 2 ∣ q κ) {ε : ℕ → ControlProfile → ℝ≥0},
        ε κ B < 1 - (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) →
        ¬ Game.IndistinguishableWithin
          (fun D k => distinguishingGame
            (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
              (fun _ => 0) k) (D k))
          (fun D k => distinguishingGame
            (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
              (fun _ => 1) k) (D k))
          WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hw⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_rgswNoiselessParityDistinguisher hℓ hd)
  exact ⟨B, hB, fun q b _ secret κ hd_pos hq2 ε hε =>
    Game.IndistinguishableWithin.not_of_lt κ B (rgswNoiselessParityDistinguisher ℓ d)
      (hw κ) (by rwa [advantage_rgswNoiselessParity_zero_one d q b ℓ secret hd_pos hq2])⟩

/-- Asymptotic noiseless even-modulus RGSW refutation: for unary-polytime `ℓ` and `d` with
infinitely many `κ` satisfying `0 < d κ`, `0 < ℓ κ`, and `2 ∣ q κ`, noiseless RGSW encryptions of
`0` and `1` are not `ComputationallyIndistinguishable` (for any secret law). -/
theorem not_rgsw_indistinguishable_of_noiseless (d q b ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hfreq : ∃ᶠ κ in Filter.atTop, 0 < d κ ∧ 0 < ℓ κ ∧ 2 ∣ q κ) :
    ¬ ComputationallyIndistinguishable
      (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 0))
      (rgswEncodedEnsemble d q b ℓ secret (fun _ => PMF.pure 0) (fun _ => PMF.pure 0)
        (fun _ => 1)) := by
  intro hind
  refine not_negligible_of_frequently_ge (c := (3 / 4 : ℝ≥0)) (by norm_num)
    (hfreq.mono fun κ ⟨hd_pos, hℓ_pos, hqk⟩ => ?_)
    (hind _ (isPPT_rgswNoiselessParityDistinguisher hℓ hd))
  rw [advantage_rgswNoiselessParity_zero_one d q b ℓ secret hd_pos hqk]
  have hpow : (1 / 2 : ℝ≥0) ^ (2 * ℓ κ) ≤ 1 / 4 :=
    (pow_le_pow_of_le_one zero_le (by norm_num) (by omega : 2 ≤ 2 * ℓ κ)).trans_eq (by norm_num)
  have h34 : (1 : ℝ≥0) - 1 / 4 = 3 / 4 := NNReal.coe_injective (by
    rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by norm_num))]
    norm_num)
  exact h34 ▸ tsub_le_tsub_left hpow 1

private def inZModBall (B q : ℕ) (z : ZMod q) : Bool :=
  decide (|z.valMinAbs| ≤ B)

private theorem inZModBall_intCast {B q : ℕ} [NeZero q] {e : ℤ} (he : |e| ≤ B) :
    inZModBall B q (e : ZMod q) = true :=
  decide_eq_true ((ZMod.abs_valMinAbs_intCast_le e).trans he)

private theorem card_filter_inZModBall_le (B q : ℕ) [NeZero q] :
    (Finset.univ.filter fun z : ZMod q => inZModBall B q z = true).card ≤ 2 * B + 1 := by
  refine (Finset.card_le_card (t := (Finset.Icc (-(B : ℤ)) B).image (Int.cast : ℤ → ZMod q))
    fun z hz => ?_).trans (Finset.card_image_le.trans ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, inZModBall, decide_eq_true_eq] at hz
    exact Finset.mem_image.mpr
      ⟨z.valMinAbs, Finset.mem_Icc.mpr (abs_le.mp hz), ZMod.coe_valMinAbs z⟩
  · rw [Int.card_Icc]
    omega

private def matchesSecretRow (d q B_e : ℕ) (a b s : List ℕ) : Bool :=
  let diff := subResidues q b (negacyclicMulResidues d q a s)
  (List.range d).all fun i => decide (|valMinAbsResidue q (diff.getD i 0)| ≤ B_e)

private def rgswSecretSearchWord (ℓ d q B_e : ℕ) (sw : List Bool) : Bool :=
  let p := ModuleLWE.sampleDecoder.decode sw
  let aRes := ModuleLWE.entryResidues (2 * ℓ) 1 d
    ((Decoder.list (Decoder.list Decoder.nat)).decode p.1)
  let bRes := ModuleLWE.chunkResidues (2 * ℓ) d p.2
  (List.replicate d (List.range q)).sections.any fun s =>
    (List.range (2 * ℓ)).all fun k =>
      matchesSecretRow d q B_e ((aRes.getD k []).getD 0 []) (bRes.getD k []) s

/-- Unbounded exhaustive-search bounded-noise RGSW statistical distinguisher parameterized by
`(ℓ, d, q, B_e)` (no TM/Word-RAM running-time bound is proved). -/
def rgswSecretSearchDistinguisher (ℓ d q B_e : ℕ → ℕ) : Crypto.Distinguisher :=
  fun κ sw => pure (rgswSecretSearchWord (ℓ κ) (d κ) (q κ) (B_e κ) sw)

private theorem matchesSecretRow_polyResidues {d q B_e : ℕ} [NeZero q]
    (a v s : Fin d → ZMod q) :
    matchesSecretRow d q B_e (polyResidues a) (polyResidues v) (polyResidues s) =
      decide (∀ i : Fin d, inZModBall B_e q (v i - negacyclicMul a s i) = true) := by
  rw [matchesSecretRow]
  dsimp only
  rw [show negacyclicMulResidues d q (polyResidues a) (polyResidues s) =
      polyResidues (negacyclicMul a s) from negacyclicMulResidues_ofFn (NeZero.pos q) a s,
    subResidues_polyResidues]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [all_range_iff_forall_fin, polyResidues, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, Fin.isLt, ↓reduceDIte, Option.getD_some, Pi.sub_apply,
    valMinAbsResidue_val, inZModBall, decide_eq_true_eq]

private theorem rgswSecretSearchWord_encodeSample {d q ℓ B_e : ℕ} [NeZero q]
    (p : Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q)) :
    rgswSecretSearchWord ℓ d q B_e (ModuleLWE.encodeSample p) =
      decide (∃ s : Fin d → ZMod q, ∀ (k : Fin (2 * ℓ)) (i : Fin d),
        inZModBall B_e q (p.2 k i - negacyclicMul (p.1 k 0) s i) = true) := by
  unfold rgswSecretSearchWord ModuleLWE.encodeSample
  dsimp only
  rw [ModuleLWE.sampleDecoder.decode_enc, ModuleLWE.entryResidues_encodeMatrix,
    ModuleLWE.chunkResidues_flattenPolyVec]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.any_eq_true, all_range_iff_forall_fin, encodeMatrix_col0_getD _ (Fin.isLt _),
    polyVecResidues_getD _ (Fin.isLt _), decide_eq_true_eq,
    Cslib.ForMathlib.List.mem_sections_replicate, List.mem_range]
  constructor
  · rintro ⟨sL, ⟨hlen, hlt⟩, hall⟩
    let s : Fin d → ZMod q := fun i => (sL[i.val]'(by omega) : ZMod q)
    have hsRes : polyResidues s = sL :=
      List.ext_getElem (by simp [polyResidues, hlen]) fun i hi _ => by
        simpa [polyResidues, s] using ZMod.val_natCast_of_lt (hlt _ (List.getElem_mem _))
    refine ⟨s, fun k i => ?_⟩
    have hk := hall k
    rw [← hsRes, matchesSecretRow_polyResidues] at hk
    exact (of_decide_eq_true hk) i
  · rintro ⟨s, hs⟩
    refine ⟨polyResidues s, ⟨by simp [polyResidues], fun x hx => ?_⟩, fun k => by
      rw [matchesSecretRow_polyResidues]
      exact decide_eq_true (hs k)⟩
    rcases (by simpa [polyResidues] using hx : ∃ i, (s i).val = x) with ⟨i, rfl⟩
    exact ZMod.val_lt _

/-- On `B_e`-bounded-error RGSW encryptions of `0`, `rgswSecretSearchDistinguisher` accepts with
probability `1`. -/
theorem succProbability_rgswSecretSearch_eq_one (d q b ℓ B_e : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (errInt₀ errInt₁ : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic ℤ (d κ)))
    {κ : ℕ}
    (he₀ : ∀ e₀ ∈ (errInt₀ κ).support, ∀ j i, |(e₀ j).coeffs i| ≤ B_e κ)
    (he₁ : ∀ e₁ ∈ (errInt₁ κ).support, ∀ j i, |(e₁ j).coeffs i| ≤ B_e κ) :
    Game.succProbability (distinguishingGame
      (rgswEncodedEnsemble d q b ℓ secret
        (fun k => (errInt₀ k).map fun e j => castPoly (e j))
        (fun k => (errInt₁ k).map fun e j => castPoly (e j))
        (fun _ => 0) κ)
      (rgswSecretSearchDistinguisher ℓ d q B_e κ)) = 1 := by
  rw [Game.succProbability_eq_one_iff, distinguishingGame_eq_bind, rgswEncodedEnsemble,
    rgswCiphertextLaw_eq_rgswEncrypt]
  simp only [pmf_norm, rgswSecretSearchDistinguisher, ProbComp.eval_pure]
  refine Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
    Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₀ _ =>
      Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun a₁ _ =>
        Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₀ he0 =>
          Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun e₁ he1 => ?_
  set p := (pairToRGSWEquiv (d κ) (q κ) (ℓ κ)).symm
    (rgswEncrypt (b κ) s (0 : Negacyclic (ZMod (q κ)) (d κ)) a₀ a₁ e₀ e₁)
  rw [encodeRGSW, rgswSecretSearchWord_encodeSample]
  refine congrArg PMF.pure (decide_eq_true ⟨s.coeffs, fun k i => ?_⟩)
  by_cases hk : k.val < ℓ κ
  · simpa [p, pairToRGSWEquiv, hk, rgswEncrypt_maskPart, Negacyclic.coeffs_mul, castPoly] using
      inZModBall_intCast (q := q κ) (he₀ e₀ he0 ⟨k.val, hk⟩ i)
  · simpa [p, pairToRGSWEquiv, hk, rgswEncrypt_bodyPart, Negacyclic.coeffs_mul, castPoly] using
      inZModBall_intCast (q := q κ) (he₁ e₁ he1 ⟨k.val - ℓ κ, by omega⟩ i)

private theorem prob_uniform_inZModBall_le {q B_e : ℕ} [NeZero q] :
    ((PMF.uniformOfFintype (ZMod q)).map (inZModBall B_e q)) true ≤
      ((2 * B_e + 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞) := by
  rw [Probability.PMF.uniformOfFintype_map_apply, ZMod.card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  gcongr
  exact card_filter_inZModBall_le B_e q

private theorem prob_uniform_inZModBall_rows_le {d q ℓ B_e : ℕ} [NeZero q]
    (s : Fin d → ZMod q) :
    ((PMF.uniformOfFintype
        (Matrix (Fin (2 * ℓ)) (Fin 1) (Fin d → ZMod q) × (Fin (2 * ℓ) → Fin d → ZMod q))).map
      fun p => decide (∀ (k : Fin (2 * ℓ)) (i : Fin d),
        inZModBall B_e q (p.2 k i - negacyclicMul (p.1 k 0) s i) = true)) true ≤
      (((2 * B_e + 1 : ℕ) : ℝ≥0∞) / (q : ℝ≥0∞)) ^ (2 * ℓ * d) := by
  rw [← Probability.PMF.uniformOfFintype_prod, PMF.map_bind, PMF.bind_apply]
  refine Probability.PMF.tsum_mul_le_of_forall_le _ fun A => ?_
  rw [PMF.map_comp]
  calc _ = ((PMF.uniformOfFintype (Fin (2 * ℓ) × Fin d → ZMod q)).map fun w =>
          decide (∀ idx, inZModBall B_e q (w idx) = true)) true :=
        congrArg (fun μ : PMF Bool => μ true) (by
          relabel_uniform ((Equiv.subRight fun k i => negacyclicMul (A k 0) s i).trans
            (Equiv.curry (Fin (2 * ℓ)) (Fin d) (ZMod q)).symm) with v
          exact Bool.eq_iff_iff.mpr (by simp [Prod.forall]))
    _ = ∏ _ : Fin (2 * ℓ) × Fin d, ((PMF.uniformOfFintype (ZMod q)).map (inZModBall B_e q)) true :=
        prob_uniform_forall_eq _
    _ ≤ _ := (Finset.prod_le_prod fun _ _ => prob_uniform_inZModBall_le).trans_eq
        (by simp [Fintype.card_prod])

/-- On `ModuleLWE.uniformEnsemble`, `rgswSecretSearchDistinguisher` accepts with probability at
most `(q κ ^ d κ) * (((2 * B_e κ + 1) / q κ) ^ (2 * ℓ κ * d κ))`. -/
theorem succProbability_rgswSecretSearch_uniform_le (d q ℓ B_e : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) :
    Game.succProbability (distinguishingGame
      (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ)
      (rgswSecretSearchDistinguisher ℓ d q B_e κ)) ≤
      (q κ : ℝ≥0) ^ d κ * (((2 * B_e κ + 1 : ℕ) : ℝ≥0) / (q κ : ℝ≥0)) ^ (2 * ℓ κ * d κ) := by
  have hle :
      (distinguishingGame (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ)
        (rgswSecretSearchDistinguisher ℓ d q B_e κ)) true ≤
      ((q κ : ℝ≥0) ^ d κ : ℝ≥0∞) *
        ((((2 * B_e κ + 1 : ℕ) : ℝ≥0∞) / (q κ : ℝ≥0∞)) ^ (2 * ℓ κ * d κ)) := by
    rw [distinguishingGame_eq_bind, ModuleLWE.uniformEnsemble]
    simp only [pmf_norm, rgswSecretSearchDistinguisher, ProbComp.eval_pure,
      rgswSecretSearchWord_encodeSample]
    refine (Cslib.Probability.PMF.map_true_le_sum _ Finset.univ
      (F := fun s p => decide (∀ (k : Fin (2 * ℓ κ)) (i : Fin (d κ)),
        inZModBall (B_e κ) (q κ) (p.2 k i - negacyclicMul (p.1 k 0) s i) = true))
      fun p _ hp => by
        obtain ⟨s, hs⟩ := of_decide_eq_true hp
        exact ⟨s, Finset.mem_univ s, decide_eq_true hs⟩).trans ?_
    exact (Finset.sum_le_sum fun s _ => prob_uniform_inZModBall_rows_le s).trans_eq
      (by simp [ZMod.card])
  ennreal_to_nnreal [Game.succProbability] using hle

/-- Simplified exhaustive-search statistical advantage lower bound for `0 < ℓ κ`: the advantage
of `rgswSecretSearchDistinguisher` distinguishing `B_e`-bounded-error RGSW encryptions of `0`
against `ModuleLWE.uniformEnsemble` is at least
`1 - (((2 * B_e κ + 1) ^ (2 * ℓ κ)) / q κ ^ (2 * ℓ κ - 1)) ^ d κ`. -/
theorem advantage_rgswSecretSearch_ge (d q b ℓ B_e : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Negacyclic (ZMod (q κ)) (d κ)))
    (errInt₀ errInt₁ : (κ : ℕ) → PMF (Fin (ℓ κ) → Negacyclic ℤ (d κ)))
    {κ : ℕ} (hℓ : 0 < ℓ κ)
    (he₀ : ∀ e₀ ∈ (errInt₀ κ).support, ∀ j i, |(e₀ j).coeffs i| ≤ B_e κ)
    (he₁ : ∀ e₁ ∈ (errInt₁ κ).support, ∀ j i, |(e₁ j).coeffs i| ≤ B_e κ) :
    1 - (((2 * B_e κ + 1 : ℕ) : ℝ≥0) ^ (2 * ℓ κ) / (q κ : ℝ≥0) ^ (2 * ℓ κ - 1)) ^ d κ ≤
      Game.advantage
        (distinguishingGame
          (rgswEncodedEnsemble d q b ℓ secret
            (fun k => (errInt₀ k).map fun e j => castPoly (e j))
            (fun k => (errInt₁ k).map fun e j => castPoly (e j))
            (fun _ => 0) κ)
          (rgswSecretSearchDistinguisher ℓ d q B_e κ))
        (distinguishingGame
          (ModuleLWE.uniformEnsemble (fun k => 2 * ℓ k) (fun _ => 1) d q κ)
          (rgswSecretSearchDistinguisher ℓ d q B_e κ)) := by
  have h1 := succProbability_rgswSecretSearch_eq_one d q b ℓ B_e secret errInt₀ errInt₁ he₀ he₁
  have hu := succProbability_rgswSecretSearch_uniform_le d q ℓ B_e κ
  have hne : (q κ : ℝ≥0) ^ d κ ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne (q κ)))
  rw [div_pow, mul_comm ((q κ : ℝ≥0) ^ d κ),
    show (q κ : ℝ≥0) ^ (2 * ℓ κ * d κ) =
        (q κ : ℝ≥0) ^ ((2 * ℓ κ - 1) * d κ) * (q κ : ℝ≥0) ^ d κ by
      rw [← pow_add, ← Nat.add_one_mul, Nat.sub_add_cancel (by omega)],
    ← div_div, div_mul_cancel₀ _ hne, pow_mul _ (2 * ℓ κ) (d κ), pow_mul _ (2 * ℓ κ - 1) (d κ),
    ← div_pow] at hu
  rw [Game.succProbability_eq_one_iff] at h1
  rw [h1, Game.advantage_pure_true_left, Game.failProbability_eq]
  exact tsub_le_tsub_left hu 1

end Cslib.Crypto.RLWE
