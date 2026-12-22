/-
Copyright (c) 2026 Google LLC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING
public import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Pack

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Matrix.Binary
import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Security
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Tactic.Ring

/-!
# Query Privacy of InspiRING-Packed HintlessPIR

Original library composition proving fixed-index, single-query, uniform strict-PPT query privacy
for the InspiRING-packed HintlessPIR variant of
`CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Pack`, under exact secret and error
laws as in `HintlessPIR.Security`.

In the packed variant the server observes an augmented SimplePIR query matrix `[q_vec | A]`, an
InspiRING 2-KSK `KeyBundle`, and `n` scalar LWE encryptions of the scaled LWE secret coordinates
`(Q / 2^w) · (s k).val`. Because those plaintexts are random and correlated with the SimplePIR
query, the fixed-query theorems of `CslibFrontier.Crypto.Computational.RLWE.InspiRING` do not
apply. Its seeded statement does, with the serialized SimplePIR key pair as the seed, so the proof
has two explicit uniform strict-PPT steps:

1. **Key-bundle decoupling and inner LWE-to-RLWE secrecy**
   (`InspiRING.seededClientView_indistinguishable_uniform_of_automorphCircularSecure`, under
   `InspiRING.AutomorphCircularSecure`, novel to this library, and rank-1 `DecisionModuleLWEWith`):
   replaces the 2-KSK key bundle and the `n` scalar LWE encryptions of `(Q / 2^w) · (s k).val` by
   an independent uniform InspiRING view, even against a distinguisher that sees the SimplePIR key
   pair. Post-processing then keeps only the shifted SimplePIR query matrix of that key pair.
2. **Outer SimplePIR secrecy** (`DecisionLWE`): replaces the shifted SimplePIR query matrix
   `[A *ᵥ s + e + Δ · e_j | A]` with an independent uniform matrix, eliminating dependence on the
   queried column `j`.

## Scope

Proves deterministic-to-law equivalence (`hintlessPackedViewLaw_eq_hintlessPackedQuery`) with
`Pack.hintlessPackedQuery` and fixed-index, single-query, uniform strict-PPT query privacy for
poly-time computable column families `j κ : Fin (c κ)` using the three assumptions above (with
`InspiRING.AutomorphCircularSecure` novel to this library). (For the direct-RLWE variant, adaptive
multi-query privacy in the `OfflineOnlineCPIR` model is proved by
`isMultiQueryCompPrivate_hintlessPIROfflineOnline` in `OfflineOnline.HintlessPIR.Privacy`.) For the
packed variant, adaptive multi-query privacy in the `OfflineOnlineCPIR` model, a fair-coin
strict-PPT client sampler, sampled-noise failure probabilities, and honest-party runtime
certificates remain open under #12909. No primary-source internal theorem/section locators or
`register_result` entries are claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.HintlessPackedView`: server view record
  `(qMat, keyBundle, queries)` for one InspiRING-packed HintlessPIR query.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessPackedMsg`: scaled LWE-secret
  plaintext vector `(Q / 2^w) · (s k).val`.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessPackedViewLaw`,
  `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessPackedUniformViewLaw`: real and
  ideal index-independent uniform typed server-view distributions.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.encodeHintlessPackedView`,
  `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessPackedViewEnsemble`,
  `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessPackedUniformViewEnsemble`:
  injective word encoding (proved in `encodeHintlessPackedView_injective` under `[NeZero Q]`) and
  asymptotic real/uniform server-view ensembles.

## Main results

* `hintlessPackedViewLaw_eq_hintlessPackedQuery`: protocol bridge showing
  `Pack.hintlessPackedQuery` induces `hintlessPackedViewLaw`.
* `hintlessPackedPIR_query_indistinguishable_uniform_of_automorphCircularSecure`: asymptotic
  uniform strict-PPT indistinguishability of `hintlessPackedViewEnsemble` from
  `hintlessPackedUniformViewEnsemble` under `DecisionLWE`, rank-1 `DecisionModuleLWEWith`, and
  `InspiRING.AutomorphCircularSecure`.
* `hintlessPackedPIR_query_private_of_automorphCircularSecure`: fixed-index uniform strict-PPT
  query privacy for any two poly-time computable column families `j₀, j₁`.

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
* [A. Henzinger, M. M. Hong, H. Corrigan-Gibbs, S. Meiklejohn, and V. Vaikuntanathan, *One Server
  for the Price of Two: Simple and Fast Single-Server Private Information
  Retrieval*][HenzingerHongCorriganGibbsMeiklejohnVaikuntanathan2023], USENIX Security 2023.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.InspiRING
open Cslib.Crypto.Protocols.PIR.Computational
open Cslib.Probability Turing.MultiTapeTM
open scoped BigOperators _root_.Matrix ENNReal NNReal

/-- Server view of one InspiRING-packed HintlessPIR query. -/
structure HintlessPackedView (c n w d Q ℓ : ℕ) where
  /-- Augmented SimplePIR query matrix `[q_vec | A]`. -/
  qMat : _root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w))
  /-- InspiRING 2-KSK key bundle uploaded by the client. -/
  keyBundle : KeyBundle d Q ℓ
  /-- Scalar LWE encryptions of the scaled LWE secret. -/
  queries : LWEQueries n d Q

/-- Scaled LWE-secret plaintexts `msg k = (Q / 2^w) · (s k).val`. -/
@[expose] def hintlessPackedMsg {n w : ℕ} (Q : ℕ) (s : Fin n → ZMod (2 ^ w)) : Fin n → ZMod Q :=
  fun k => ((Q / 2 ^ w : ℕ) : ZMod Q) * ((s k).val : ZMod Q)

/-- Real typed server-view law. -/
@[expose] noncomputable def hintlessPackedViewLaw {c n m Q ℓ : ℕ} [NeZero Q] (w B η b : ℕ)
    (rlweSecretLaw : PMF (Fin 1 → Fin (2 ^ m) → ZMod Q))
    (kskErrorLaw : PMF (Negacyclic (ZMod Q) (2 ^ m)))
    (queryErrorLaw : PMF (Fin n → Fin (2 ^ m) → ZMod Q)) (j : Fin c) :
    PMF (HintlessPackedView c n w (2 ^ m) Q ℓ) := do
  let keys ← ProbComp.eval (LWE.keyGen n c w η)
  let view ← clientViewLaw b ℓ rlweSecretLaw kskErrorLaw queryErrorLaw
    (hintlessPackedMsg Q keys.2)
  return ⟨shiftCol0Matrix B j.val keys.1, view.1, view.2⟩

/-- Ideal uniform server-view law (independent of the queried column). -/
@[expose] noncomputable def hintlessPackedUniformViewLaw (c n w m Q ℓ : ℕ) [NeZero Q] :
    PMF (HintlessPackedView c n w (2 ^ m) Q ℓ) := do
  let qMat ← PMF.uniformOfFintype (_root_.Matrix (Fin c) (Fin (n + 1)) (ZMod (2 ^ w)))
  let view ← uniformViewLaw m n Q ℓ
  return ⟨qMat, view.1, view.2⟩

/-- Protocol bridge showing that sampling LWE inputs via `LWE.sampleKeyInputs`, the RLWE secret,
an InspiRING key bundle via `InspiRING.keyBundleLaw`, uniform scalar LWE masks, and query errors,
and then running `Pack.hintlessPackedQuery` with `s_int k = (s k).val` and
`e_lwe k = (e_r k 0).valMinAbs`, induces exactly `hintlessPackedViewLaw`. -/
theorem hintlessPackedViewLaw_eq_hintlessPackedQuery (P : HintlessPIRParams) [NeZero P.Q]
    {ℓ : ℕ} (η b : ℕ)
    (rlweSecretLaw : PMF (Fin 1 → Fin P.d → ZMod P.Q))
    (kskErrorLaw : PMF (Negacyclic (ZMod P.Q) P.d))
    (queryErrorLaw : PMF (Fin P.n → Fin P.d → ZMod P.Q)) (j : Fin P.c) :
    (do
      let inputs ← ProbComp.eval (LWE.sampleKeyInputs P.n P.c P.w η)
      let s_r ← rlweSecretLaw
      let kb ← keyBundleLaw (m := P.m) b ℓ kskErrorLaw (Negacyclic.ofCoeffs (s_r 0))
      let a ← PMF.uniformOfFintype (Fin P.n → Fin P.d → ZMod P.Q)
      let e_r ← queryErrorLaw
      let q := hintlessPackedQuery P inputs.publicPart inputs.secret
        (fun k => ((inputs.secret k).val : ℤ)) inputs.error j
        (Negacyclic.ofCoeffs (s_r 0)) a (fun k => (e_r k ⟨0, P.d_pos⟩).valMinAbs)
      return (⟨LWE.augmentedMatrix inputs.publicPart q.qVec, kb, ⟨q.aLWE, q.bLWE⟩⟩ :
        HintlessPackedView P.c P.n P.w P.d P.Q ℓ)) =
      hintlessPackedViewLaw (m := P.m) P.w P.B η b rlweSecretLaw kskErrorLaw queryErrorLaw j := by
  unfold hintlessPackedViewLaw clientViewLaw LWE.keyGen
  simp only [pmf_norm, hintlessPackedQuery, simplePIROnlineQuery, LWE.publicMatrixInt,
    LWE.publicMatrix_eq_augmentedMatrix, shiftCol0Matrix_augmentedMatrix]
  refine congrArg (PMF.bind _) (funext fun inputs =>
    congrArg (PMF.bind _) (funext fun s_r =>
      congrArg (PMF.bind _) (funext fun kb =>
        congrArg (PMF.bind _) (funext fun a =>
          congrArg (PMF.bind _) (funext fun e_r => ?_)))))
  refine congrArg PMF.pure (congrArg (HintlessPackedView.mk _ kb) ?_)
  refine LWEQueries.ext rfl (funext fun k => ?_)
  simp only [encryptLWEQueries, hintlessPackedMsg, HintlessPIRParams.rlweScale,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.coe_valMinAbs]
  ring

/-- Word encoding of a packed server view pairing `Cslib.Matrix.toBinary v.qMat` with
`encodeClientView (v.keyBundle, v.queries)` (injective for `[NeZero Q]`, see
`encodeHintlessPackedView_injective`). -/
@[expose] def encodeHintlessPackedView {c n w d Q ℓ : ℕ} (v : HintlessPackedView c n w d Q ℓ) :
    List Bool :=
  encProd encBits encBits (Cslib.Matrix.toBinary v.qMat, encodeClientView (v.keyBundle, v.queries))

/-- `encodeHintlessPackedView` is injective under `[NeZero Q]`. -/
theorem encodeHintlessPackedView_injective {c n w d Q ℓ : ℕ} [NeZero Q] :
    Function.Injective (encodeHintlessPackedView (c := c) (n := n) (w := w) (d := d) (Q := Q)
      (ℓ := ℓ)) := by
  rintro ⟨q₁, kb₁, qs₁⟩ ⟨q₂, kb₂, qs₂⟩ h
  simp only [encodeHintlessPackedView, encodeClientView, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq] at h
  obtain ⟨hq, hkb, hqs⟩ := h
  have hq' : q₁ = q₂ := by
    have := congrArg (Cslib.Matrix.ofBinary c (n + 1) w) hq
    simpa only [Cslib.Matrix.ofBinary_toBinary] using this
  rw [hq', encodeKeyBundle_injective hkb, encodeLWEQueries_injective hqs]

/-- Encoded real packed server-view ensemble. -/
@[expose] noncomputable def hintlessPackedViewEnsemble (c n w η B m Q b ℓ : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)]
    (rlweSecret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (Q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))
    (j : (κ : ℕ) → Fin (c κ)) (κ : ℕ) : PMF (List Bool) :=
  (hintlessPackedViewLaw (ℓ := ℓ κ) (w κ) (B κ) (η κ) (b κ) (rlweSecret κ) (kskError κ)
    (queryError κ) (j κ)).map encodeHintlessPackedView

/-- Encoded ideal uniform packed server-view ensemble. -/
@[expose] noncomputable def hintlessPackedUniformViewEnsemble (c n w m Q ℓ : ℕ → ℕ)
    [∀ κ, NeZero (Q κ)] (κ : ℕ) : PMF (List Bool) :=
  (hintlessPackedUniformViewLaw (c κ) (n κ) (w κ) (m κ) (Q κ) (ℓ κ)).map encodeHintlessPackedView

/-! ### Reduction to the Seeded InspiRING Statement -/

/-- Coefficient list of the scaled secret `hintlessPackedMsg Q (LWE.decodeSecret n w sWord)`, read
entrywise from the secret word. -/
private def hintlessPackedMsgCoeffs (n w Q : ℕ) (sWord : List Bool) : List ℕ :=
  (List.range n).map fun k => (Q / 2 ^ w * Cslib.Matrix.binaryEntry n w sWord 0 k) % Q

/-- `hintlessPackedMsgCoeffs` is the coefficient list of the scaled decoded secret. -/
private theorem msgCoeffs_hintlessPackedMsg_decodeSecret {n w Q : ℕ}
    (sWord : List Bool) :
    msgCoeffs (hintlessPackedMsg Q (LWE.decodeSecret n w sWord)) =
      hintlessPackedMsgCoeffs n w Q sWord := by
  unfold hintlessPackedMsgCoeffs msgCoeffs hintlessPackedMsg
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  have hkn : k < n := by simpa using hk
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  rw [LWE.val_decodeSecret n w sWord ⟨k, hkn⟩, ← Nat.cast_mul, ZMod.val_natCast]

/-- `hintlessPackedMsgCoeffs` is polynomial-time computable over any input encoding. -/
@[fun_prop]
private theorem computableInPolyTime_hintlessPackedMsgCoeffs
    {α : Type} {encIn : α ↪ List Bool} {n w Q : α → ℕ} {sWord : α → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary) (hw : ComputableInPolyTime w encIn encUnary)
    (hQ : ComputableInPolyTime Q encIn encNat) (hs : ComputableInPolyTime sWord encIn encBits) :
    ComputableInPolyTime (fun a => hintlessPackedMsgCoeffs (n a) (w a) (Q a) (sWord a))
      encIn (encList encNat) := by
  unfold hintlessPackedMsgCoeffs
  polytime

/-- Seed of the packed reduction: the serialized SimplePIR key pair
`(publicMatrixWord, secretWord)`. -/
private noncomputable def packedSeedSampler (c n w η : ℕ → ℕ) (κ : ℕ) : ProbComp (List Bool) :=
  encProd encBits encBits <$> LWE.keyGenSerialized (n κ) (c κ) (w κ) (η κ)

/-- Query plaintexts determined by a seed word: the scaled secret decoded from its secret half. -/
private def packedSeedMsg (n w Q : ℕ → ℕ) (κ : ℕ) (seed : List Bool) : Fin (n κ) → ZMod (Q κ) :=
  hintlessPackedMsg (Q κ)
    (LWE.decodeSecret (n κ) (w κ) ((Decoder.pair Decoder.bits Decoder.bits).decode seed).2)

/-- Post-processing of a seeded view word: replace the seed by the column-shifted SimplePIR query
word computed from its public half, discarding the secret half. -/
private def packedSeedPost (c n w B : ℕ → ℕ) (j : (κ : ℕ) → Fin (c κ)) (κ : ℕ)
    (word : List Bool) : List Bool :=
  let pr := (Decoder.pair Decoder.bits Decoder.bits).decode word
  encProd encBits encBits
    (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val
      ((Decoder.pair Decoder.bits Decoder.bits).decode pr.1).1, pr.2)

/-- Hybrid packed view: the real shifted SimplePIR query matrix paired with an independent uniform
InspiRING view. -/
private noncomputable def packedHybridEnsemble (c n w η B m Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (j : (κ : ℕ) → Fin (c κ)) (κ : ℕ) : PMF (List Bool) :=
  (ProbComp.eval (LWE.keyGen (n κ) (c κ) (w κ) (η κ))).bind fun keys =>
    (uniformViewLaw (m κ) (n κ) (Q κ) (ℓ κ)).map fun v =>
      encProd encBits encBits
        (Cslib.Matrix.toBinary (shiftCol0Matrix (B κ) (j κ).val keys.1), encodeClientView v)

/-- Post-processing the seeded real InspiRING view of the SimplePIR key pair gives the packed
server view. -/
private theorem seededClientViewEnsemble_map_packedSeedPost
    (c n w η B m Q b ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (rlweSecret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (Q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))
    (j : (κ : ℕ) → Fin (c κ)) :
    (fun κ => (seededClientViewEnsemble m n Q b ℓ rlweSecret kskError queryError
        (packedSeedSampler c n w η) (packedSeedMsg n w Q) κ).map (packedSeedPost c n w B j κ)) =
      hintlessPackedViewEnsemble c n w η B m Q b ℓ rlweSecret kskError queryError j := by
  funext κ
  simp only [seededClientViewEnsemble, packedSeedSampler, packedSeedMsg, packedSeedPost,
    hintlessPackedViewEnsemble, hintlessPackedViewLaw, encodeHintlessPackedView,
    LWE.eval_keyGenSerialized, LWE.serializePublicMatrix, Decoder.decode_enc,
    LWE.decode_serializeSecret, addScaleToCol0_toBinary, pmf_norm, PMF.map]

/-- Post-processing the seeded ideal InspiRING view of the SimplePIR key pair gives the hybrid
packed view. -/
private theorem seededUniformViewEnsemble_map_packedSeedPost
    (c n w η B m Q ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)] (j : (κ : ℕ) → Fin (c κ)) :
    (fun κ => (seededUniformViewEnsemble m n Q ℓ (packedSeedSampler c n w η) κ).map
        (packedSeedPost c n w B j κ)) =
      packedHybridEnsemble c n w η B m Q ℓ j := by
  funext κ
  simp only [seededUniformViewEnsemble, packedSeedSampler, packedSeedPost, packedHybridEnsemble,
    LWE.eval_keyGenSerialized, LWE.serializePublicMatrix, Decoder.decode_enc,
    addScaleToCol0_toBinary, pmf_norm, PMF.map]

/-! ### Hybrid Steps -/

section Hops

variable {c n w η B m Q ℓ : ℕ → ℕ} [∀ κ, NeZero (Q κ)] {j : (κ : ℕ) → Fin (c κ)}
  (hc : ComputableInPolyTime c encUnary encUnary)
  (hn : ComputableInPolyTime n encUnary encUnary)
  (hw : ComputableInPolyTime w encUnary encUnary)
  (hη : ComputableInPolyTime η encUnary encUnary)
  (hB : ComputableInPolyTime B encUnary encUnary)
  (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
  (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
  (hQ : ComputableInPolyTime Q encUnary encNat)
  (hj : ComputableInPolyTime (fun κ => (j κ).val) encUnary encNat)

include hc hn hw hη hB hd hℓ hQ hj in
/-- Key-bundle decoupling and inner LWE-to-RLWE secrecy: the seeded InspiRING statement, applied
with the serialized SimplePIR key pair as seed and post-processed by `packedSeedPost`, replaces the
key bundle and the encryptions of the scaled secret by an independent uniform InspiRING view. -/
private theorem packedView_indistinguishable_hybrid (b : ℕ → ℕ)
    (rlweSecret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (Q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))
    (hMLWE : DecisionModuleLWEWith n (fun _ => 1) (fun κ => 2 ^ m κ) Q rlweSecret queryError)
    (hcirc : AutomorphCircularSecure m n Q b ℓ rlweSecret kskError queryError) :
    ComputationallyIndistinguishable
      (hintlessPackedViewEnsemble c n w η B m Q b ℓ rlweSecret kskError queryError j)
      (packedHybridEnsemble c n w η B m Q ℓ j) := by
  have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
  have hsrc : IsPPTOn encUnary encBits (packedSeedSampler c n w η) := by
    realize_ppt [packedSeedSampler]
  have hmsg : ComputableInPolyTime
      (fun p : ℕ × List Bool => msgCoeffs (packedSeedMsg n w Q p.1 p.2))
      (encProd encUnary encBits) (encList encNat) := by
    simp only [packedSeedMsg, msgCoeffs_hintlessPackedMsg_decodeSecret]
    polytime
  have hpost : ComputableInPolyTime
      (fun p : ℕ × List Bool => packedSeedPost c n w B j p.1 p.2)
      (encProd encUnary encBits) encBits := by
    unfold packedSeedPost
    realize_ppt
  have h := (seededClientView_indistinguishable_uniform_of_automorphCircularSecure m n Q b ℓ
    rlweSecret kskError queryError (packedSeedSampler c n w η) (packedSeedMsg n w Q)
    hd hn hℓ hQ hsrc hmsg hcirc hMLWE).map (f := packedSeedPost c n w B j) hpost
  rwa [seededClientViewEnsemble_map_packedSeedPost,
    seededUniformViewEnsemble_map_packedSeedPost] at h

include hc hn hw hB hd hℓ hQ hj in
/-- Outer SimplePIR secrecy: `DecisionLWE` replaces the shifted SimplePIR query matrix by an
independent uniform matrix, with the uniform InspiRING view as efficiently samplable side
information. -/
private theorem packedHybrid_indistinguishable_uniform
    (hLWE : DecisionLWE n c w (fun κ => LWE.noiseLaw (w κ) (η κ))) :
    ComputationallyIndistinguishable
      (packedHybridEnsemble c n w η B m Q ℓ j)
      (hintlessPackedUniformViewEnsemble c n w m Q ℓ) := by
  let side κ := (uniformViewLaw (m κ) (n κ) (Q κ) (ℓ κ)).map encodeClientView
  have hside : StatisticallyIndistinguishable side
      (fun κ => ProbComp.eval (sampleApproxClientViewWord (2 ^ m κ) (n κ) (ℓ κ) (Q κ) κ)) :=
    ⟨_, by negligible, fun κ => closeTo_exact_approxClientViewWord (m κ) (n κ) (Q κ) (ℓ κ) κ⟩
  have hHop := simplePIRQueryWithSide_indistinguishable_uniform c n w η B j side _
    hc hn hw hB hj hside (isPPTOn_sampleApproxClientViewWord hd hn hℓ hQ) hLWE
  have hL : packedHybridEnsemble c n w η B m Q ℓ j =
      fun κ => (side κ).bind fun sW =>
        (LWE.realEnsemble n c w (fun k => LWE.noiseLaw (w k) (η k)) κ).map fun qW =>
          encProd encBits encBits (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val qW, sW) :=
    funext fun κ => by
      simp only [packedHybridEnsemble, side, LWE.realEnsemble,
        ← LWE.eval_keyGen_publicMatrix, addScaleToCol0_toBinary, pmf_norm, PMF.map]
      pmf_swap
  have hR : hintlessPackedUniformViewEnsemble c n w m Q ℓ =
      fun κ => (side κ).bind fun sW =>
        (LWE.uniformEnsemble n c w κ).map fun qW =>
          encProd encBits encBits (addScaleToCol0 (n κ) (c κ) (w κ) (B κ) (j κ).val qW, sW) :=
    funext fun κ => by
      simp only [hintlessPackedUniformViewEnsemble, hintlessPackedUniformViewLaw,
        encodeHintlessPackedView, side, pmf_norm, PMF.map]
      pmf_swap
      rename_i v
      have hsh := congrArg (PMF.map fun qW => encProd encBits encBits (qW, encodeClientView v))
        (map_addScaleToCol0_uniformEnsemble n c w B κ (j κ).val)
      simpa only [LWE.uniformEnsemble, pmf_norm, PMF.map] using hsh.symm
  rwa [← hL, ← hR] at hHop

end Hops

/-- Original fixed-index, single-query uniform strict-PPT pseudorandomness of InspiRING-packed
HintlessPIR queries under `DecisionLWE`, rank-1 `DecisionModuleLWEWith`, and the novel
`InspiRING.AutomorphCircularSecure` assumption (law-level model: RLWE secret, KSK error, and query
error are drawn from exact caller-supplied laws with exact uniform masks, with no fair-coin client
program; #12909): for any poly-time computable target column family `j κ : Fin (c κ)`, the encoded
real server-view ensemble `hintlessPackedViewEnsemble` is `ComputationallyIndistinguishable` from
the index-independent uniform ensemble `hintlessPackedUniformViewEnsemble`. -/
theorem hintlessPackedPIR_query_indistinguishable_uniform_of_automorphCircularSecure
    (c n w η B m Q b ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (rlweSecret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (Q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))
    (j : (κ : ℕ) → Fin (c κ))
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hj : ComputableInPolyTime (fun κ => (j κ).val) encUnary encNat)
    (hLWE : DecisionLWE n c w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hMLWE : DecisionModuleLWEWith n (fun _ => 1) (fun κ => 2 ^ m κ) Q rlweSecret queryError)
    (hcirc : AutomorphCircularSecure m n Q b ℓ rlweSecret kskError queryError) :
    ComputationallyIndistinguishable
      (hintlessPackedViewEnsemble c n w η B m Q b ℓ rlweSecret kskError queryError j)
      (hintlessPackedUniformViewEnsemble c n w m Q ℓ) :=
  (packedView_indistinguishable_hybrid hc hn hw hη hB hd hℓ hQ hj b rlweSecret kskError queryError
      hMLWE hcirc).trans
    (packedHybrid_indistinguishable_uniform hc hn hw hB hd hℓ hQ hj hLWE)

/-- Original fixed-index, single-query uniform strict-PPT query privacy of InspiRING-packed
HintlessPIR under `DecisionLWE`, rank-1 `DecisionModuleLWEWith`, and the novel
`InspiRING.AutomorphCircularSecure` assumption (law-level model: RLWE secret, KSK error, and query
error are drawn from exact caller-supplied laws with exact uniform masks, with no fair-coin client
program; #12909): any two poly-time computable target column families `j₀, j₁` induce
`ComputationallyIndistinguishable` packed server-view ensembles. -/
theorem hintlessPackedPIR_query_private_of_automorphCircularSecure
    (c n w η B m Q b ℓ : ℕ → ℕ) [∀ κ, NeZero (Q κ)]
    (rlweSecret : (κ : ℕ) → PMF (Fin 1 → Fin (2 ^ m κ) → ZMod (Q κ)))
    (kskError : (κ : ℕ) → PMF (Negacyclic (ZMod (Q κ)) (2 ^ m κ)))
    (queryError : (κ : ℕ) → PMF (Fin (n κ) → Fin (2 ^ m κ) → ZMod (Q κ)))
    (j₀ j₁ : (κ : ℕ) → Fin (c κ))
    (hc : ComputableInPolyTime c encUnary encUnary)
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hη : ComputableInPolyTime η encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary)
    (hd : ComputableInPolyTime (fun κ => 2 ^ m κ) encUnary encUnary)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hQ : ComputableInPolyTime Q encUnary encNat)
    (hj₀ : ComputableInPolyTime (fun κ => (j₀ κ).val) encUnary encNat)
    (hj₁ : ComputableInPolyTime (fun κ => (j₁ κ).val) encUnary encNat)
    (hLWE : DecisionLWE n c w (fun κ => LWE.noiseLaw (w κ) (η κ)))
    (hMLWE : DecisionModuleLWEWith n (fun _ => 1) (fun κ => 2 ^ m κ) Q rlweSecret queryError)
    (hcirc : AutomorphCircularSecure m n Q b ℓ rlweSecret kskError queryError) :
    ComputationallyIndistinguishable
      (hintlessPackedViewEnsemble c n w η B m Q b ℓ rlweSecret kskError queryError j₀)
      (hintlessPackedViewEnsemble c n w η B m Q b ℓ rlweSecret kskError queryError j₁) :=
  (hintlessPackedPIR_query_indistinguishable_uniform_of_automorphCircularSecure c n w η B m Q b ℓ
      rlweSecret kskError queryError j₀ hc hn hw hη hB hd hℓ hQ hj₀ hLWE hMLWE hcirc).trans
    (hintlessPackedPIR_query_indistinguishable_uniform_of_automorphCircularSecure c n w η B m Q b ℓ
      rlweSecret kskError queryError j₁ hc hn hw hη hB hd hℓ hQ hj₁ hLWE hMLWE hcirc).symm

end Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
