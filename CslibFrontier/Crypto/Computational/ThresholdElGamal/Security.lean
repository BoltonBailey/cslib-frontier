/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Computational.ElGamal.Decodable
public import CslibFrontier.Crypto.Computational.ThresholdElGamal.Scheme
public import CslibFrontier.Crypto.Protocols.Threshold.Coalition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Game.FourHop
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Data.List.GetD

/-!
# Static-Corruption IND-CPA Security of `(t, n)` Threshold ElGamal under `DDH`

This module formalizes static-corruption chosen-plaintext security (`Encryption.INDCPAOn`,
`Encryption.INDCPA`) for word-level trusted-dealer `(t, n)` threshold ElGamal encryption over any
prime-order group family `F : PrimeOrderGroupFamily`, assuming only `F.DDH`. While
[BonehShoup2023] Sections 11.5 (Exercise 11.5, p. 459), 22.1.1 (Lemma 22.1 and Corollary 22.2,
pp. 928–929), and 22.5.2 (pp. 977–978) supply the underlying ElGamal encryption and
Shamir/Lagrange-in-the-exponent building blocks, this trusted-dealer static-corruption
`Encryption.INDCPAOn` / `Encryption.INDCPA` reduction (without a partial-decryption oracle or DKG,
and distinct from [BonehShoup2023] Section 22.3 / Attack Game 22.5) is an original composition of
those components:

1. **Static-corruption view and strict-PPT scheme algorithms:**
   * `Cslib.Crypto.ThresholdElGamal.AdversaryView`,
     `Cslib.Crypto.ThresholdElGamal.encAdversaryView`: the adversary's Phase-1 input containing
     the full `PublicKey` (`desc`, `params`, joint key `α • g`, all `n` verification keys
     `sk_i • g`) together with the corrupted coalition's `PartyShare`s.
   * `Cslib.Crypto.ThresholdElGamal.thresholdElGamalKeyGenProb`,
     `Cslib.Crypto.ThresholdElGamal.thresholdElGamalEncryptProb`: strict-PPT (`IsPPTOn`)
     key-generation and encryption algorithms plugging directly into `Encryption.gameOn` and
     `Encryption.INDCPAOn`, together with support-level decryption correctness
     `Cslib.Crypto.ThresholdElGamal.thresholdDecryptWord_thresholdElGamalEncryptProb`.
2. **Exact share simulation and Lagrange verification-key interpolation:**
   * `Cslib.Crypto.ThresholdElGamal.simulateViewFromExps` (using
     `Cslib.Crypto.Protocols.Threshold.extendCorruptList`): extends any unauthorized `Nodup`
     corrupt coalition (`corrupt.length ≤ threshold - 1`) in polynomial time to `threshold - 1`
     parties, samples random scalar shares, and computes all `n` honest verification keys
     in the exponent via `F.lagrangeCombine` from `(0, u)` and those `threshold - 1` shares.
   * `Cslib.Crypto.ThresholdElGamal.map_restrict_fill_uniform`: exact uniformity (via
     `Shamir.uniformOfFintype_map_restrict_share`) of the restricted Shamir share vector proving
     the real keygen view and simulated view are identically distributed.
3. **Reduction to `DDH`, threshold break boundary, and fixed-group non-vacuity:**
   * `Cslib.Crypto.ThresholdElGamal.thresholdElGamalCPAGameOn`,
     `Cslib.Crypto.ThresholdElGamal.thresholdToDDHDistinguisher`: ideal-exponent threshold
     IND-CPA game and its certified uniform strict-PPT `DDH` distinguisher.
   * `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpaOn_thresholdElGamal`,
     `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpa_thresholdElGamalBit`: under `F.DDH`,
     static-corruption threshold ElGamal satisfies `Encryption.INDCPAOn` and `Encryption.INDCPA`.
   * `Cslib.Crypto.ThresholdElGamal.not_thresholdINDCPA_corruptThreshold`: when `threshold` or more
     valid distinct shares are corrupted, a uniform strict-PPT adversary decrypts using
     `partialDecryptWord` and `thresholdDecryptWord` with advantage `1`, refuting
     `Encryption.INDCPA`.
   * `Cslib.Crypto.ThresholdElGamal.not_thresholdINDCPA_const`: unconditional non-vacuity for any
     fixed group `d₀`.

## Main definitions

* `Cslib.Crypto.ThresholdElGamal.AdversaryView`,
  `Cslib.Crypto.ThresholdElGamal.encAdversaryView`
* `Cslib.Crypto.ThresholdElGamal.corruptPartyShares`,
  `Cslib.Crypto.ThresholdElGamal.extractJointKeyWord`
* `Cslib.Crypto.ThresholdElGamal.thresholdElGamalKeyGenProb`,
  `Cslib.Crypto.ThresholdElGamal.thresholdElGamalEncryptProb`
* `Cslib.Crypto.ThresholdElGamal.simulateViewFromExps`
* `Cslib.Crypto.ThresholdElGamal.AdmitsThresholdGroupElementsOn`,
  `Cslib.Crypto.ThresholdElGamal.thresholdElGamalCPAGameOn`,
  `Cslib.Crypto.ThresholdElGamal.thresholdToDDHDistinguisher`

## Ideal-sampling step

* `Cslib.Crypto.ThresholdElGamal.advantage_thresholdElGamalCPAGameOn_le_ideal`,
  `Cslib.Crypto.ThresholdElGamal.negligible_thresholdElGamalCPAGameOn_ideal`

## Main results

* `Cslib.Crypto.ThresholdElGamal.isPPTOn_thresholdElGamalKeyGenProb`,
  `Cslib.Crypto.ThresholdElGamal.isPPTOn_thresholdElGamalEncryptProb`,
  `Cslib.Crypto.ThresholdElGamal.thresholdDecryptWord_thresholdElGamalEncryptProb`
* `Cslib.Crypto.ThresholdElGamal.map_restrict_fill_uniform`
* `Cslib.Crypto.ThresholdElGamal.isPPT_thresholdToDDHDistinguisher`
* `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpaOn_thresholdElGamal`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.indcpa_thresholdElGamalBit`,
  `Cslib.Crypto.ThresholdElGamal.decodable_groupMsg_indcpaOn`
* `Cslib.Crypto.ThresholdElGamal.not_thresholdINDCPA_corruptThreshold`,
  `Cslib.Crypto.ThresholdElGamal.not_thresholdINDCPA_const`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 11.5 (p. 445, Exercise 11.5, p. 459), 22.1.1 (Lemma 22.1
  and Corollary 22.2, pp. 928–929), and 22.5.2 (pp. 977–978).
* [A. Shamir, *How to Share a Secret*][Shamir1979].
-/

public section

namespace Cslib.Crypto.ThresholdElGamal

open Cslib.Probability Turing.MultiTapeTM Cslib.Crypto.Encryption
open Cslib.Crypto.Protocols.SecretSharing Cslib.Crypto.Protocols.Threshold
open scoped ENNReal NNReal

/-! ## Static-corruption adversary view and word-level scheme algorithms -/

/-- Static-corruption adversary view for `(t, n)` threshold ElGamal: the public key
(`desc`, `params`, `jointKey`, `verifyKeys`) and the corrupt coalition's `PartyShare`s. -/
@[ext]
structure AdversaryView (Desc : Type) where
  /-- Public group parameters, `(t, n)` configuration, joint key, and verification keys. -/
  publicKey : PublicKey Desc
  /-- Secret shares held by the statically corrupted coalition. -/
  corruptShares : List PartyShare
  deriving DecidableEq

/-- Bit-string framing for `AdversaryView`. -/
enc_structure encAdversaryView (Desc : Type) (encDesc : Desc ↪ List Bool) :
    AdversaryView Desc where
  publicKey : (encPublicKey Desc encDesc), corruptShares : (encList encPartyShare)

/-- Extract the statically corrupted parties' `PartyShare`s from `shares` at `0`-based indices. -/
@[expose] def corruptPartyShares (shares : List PartyShare) (corrupt : List ℕ) :
    List PartyShare :=
  corrupt.map fun i => shares.getD i ⟨0, 0⟩

/-- `corruptPartyShares` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_corruptPartyShares {α : Type} {enc : α ↪ List Bool}
    {shares : α → List PartyShare} {corrupt : α → List ℕ}
    (hs : ComputableInPolyTime shares enc (encList encPartyShare))
    (hc : ComputableInPolyTime corrupt enc (encList encUnary)) :
    ComputableInPolyTime (fun a => corruptPartyShares (shares a) (corrupt a)) enc
      (encList encPartyShare) := by
  realize_ppt [corruptPartyShares]

/-- Extract the joint public-key word from an encoded `AdversaryView`. -/
@[expose] def extractJointKeyWord (viewWord : List Bool) : List Bool :=
  undelimit (dropDelimited (dropDelimited (undelimit viewWord)))

/-- On an encoded `AdversaryView`, `extractJointKeyWord` recovers `view.publicKey.jointKey`. -/
theorem extractJointKeyWord_encAdversaryView {Desc : Type} (encDesc : Desc ↪ List Bool)
    (view : AdversaryView Desc) :
    extractJointKeyWord (encAdversaryView Desc encDesc view) = view.publicKey.jointKey := by
  simp only [extractJointKeyWord, encAdversaryView_apply, encPublicKey_apply, encProd_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append]

/-- `extractJointKeyWord` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_extractJointKeyWord :
    ComputableInPolyTime extractJointKeyWord encBits encBits := by
  realize_ppt [extractJointKeyWord]

private def decodePartyShares (w : List Bool) : List PartyShare :=
  (frames w).map fun s => ⟨ofBits (undelimit s), ofBits (dropDelimited s)⟩

private theorem decodePartyShares_encList (shs : List PartyShare) :
    decodePartyShares (encList encPartyShare shs) = shs := by
  rw [decodePartyShares, frames_encList, List.map_map]
  conv_rhs => rw [← List.map_id shs]
  refine List.map_congr_left fun sh _ => ?_
  simp only [Function.comp_def, encPartyShare_apply, encProd_apply,
    undelimit_delimit_append, dropDelimited_delimit_append, ofBits_encNat, PartyShare.ext_iff]
  exact ⟨rfl, rfl⟩

@[local fun_prop, local program_certificate]
private theorem computableInPolyTime_decodePartyShares {α : Type} {enc : α ↪ List Bool}
    {w : α → List Bool} (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun a => decodePartyShares (w a)) enc (encList encPartyShare) := by
  have _ := computableInPolyTime_frames
  have _ := ComputableInPolyTime.bitsToNat
  realize_ppt [decodePartyShares]

/-- Word-level strict-PPT static-corruption threshold key generation, returning
`(encAdversaryView view, encKeyBundle bundle)` for `Encryption.gameOn`. -/
@[expose] noncomputable def thresholdElGamalKeyGenProb (F : PrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let bundle ← thresholdKeyGenWord F d params n
  let view : AdversaryView F.Desc :=
    ⟨bundle.publicKey, corruptPartyShares bundle.shares (corrupt n)⟩
  pure (encAdversaryView F.Desc F.encDesc view, encKeyBundle F.Desc F.encDesc bundle)

/-- `thresholdElGamalKeyGenProb` is uniform strict PPT when `d`, `params`, and `corrupt` are
computable in polynomial time. -/
theorem isPPTOn_thresholdElGamalKeyGenProb (F : PrimeOrderGroupFamily) {d : ℕ → F.Desc}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary)) :
    IsPPTOn encUnary (encProd encBits encBits)
      (thresholdElGamalKeyGenProb F d params corrupt) := by
  realize_ppt [thresholdElGamalKeyGenProb]

/-- Word-level strict-PPT threshold ElGamal encryption taking an encoded `AdversaryView` as the
public-key input of `Encryption.gameOn`. -/
@[expose] noncomputable def thresholdElGamalEncryptProb (F : PrimeOrderGroupFamily) {Msg : Type}
    (encodeMsg : F.Desc → Msg → List Bool) (d : ℕ → F.Desc) (n : ℕ) (viewWord : List Bool)
    (m : Msg) : ProbComp (List Bool) := do
  let b ← F.sampleExp n (d n)
  let p := F.encodeElGamalEncrypt (d n, extractJointKeyWord viewWord, encodeMsg (d n) m, b)
  pure (encCiphertext ⟨p.1, p.2⟩)

/-- `thresholdElGamalEncryptProb` is uniform strict PPT whenever `encodeMsg` and `d` are
computable in polynomial time. -/
theorem isPPTOn_thresholdElGamalEncryptProb (F : PrimeOrderGroupFamily) {Msg : Type}
    {encMsg : Msg ↪ List Bool} {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, viewWord, m⟩ => thresholdElGamalEncryptProb F encodeMsg d n viewWord m) := by
  have _ := F.computableInPolyTime_encodeElGamalEncrypt
  realize_ppt [thresholdElGamalEncryptProb]

/-! ## Constructive superset completion and share simulation -/

/-- Construct a simulated `AdversaryView` from joint key element `u : F.Carrier d` and scalar
shares `exps` evaluated at `extendCorruptList params.numParties (params.threshold - 1) corrupt`:
every verification key is interpolated in the exponent using `F.lagrangeCombine` from
`(0, u)` and the simulated party points. -/
@[expose] def simulateViewFromExps (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (corrupt : List ℕ) (u : F.Carrier d)
    (exps : List ℕ) : AdversaryView F.Desc :=
  let full := extendCorruptList params.numParties (params.threshold - 1) corrupt
  let pairs := full.zip exps
  let fullShares : List PartyShare := pairs.map fun q => ⟨q.1 + 1, q.2 % F.order d⟩
  let nodes : List (ℕ × F.Carrier d) :=
    (0, u) :: pairs.map fun q => (q.1 + 1, (q.2 : ZMod (F.order d)) • F.generator d)
  let vks := ((List.range params.numParties).map (· + 1)).map fun x =>
    F.encode d (F.lagrangeCombine d x nodes)
  ⟨⟨d, params, F.encode d u, vks⟩, fullShares.take corrupt.length⟩

private theorem simulateViewFromExps_congr_mod (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (corrupt : List ℕ) (u : F.Carrier d) (exps : List ℕ) :
    simulateViewFromExps F d params corrupt u exps =
      simulateViewFromExps F d params corrupt u (exps.map (· % F.order d)) := by
  apply AdversaryView.ext
  · refine PublicKey.ext rfl rfl rfl ?_
    simp only [simulateViewFromExps]
    congr 1; funext x
    congr 2; congr 1
    apply List.ext_getElem (by simp)
    intro k hk1 _
    simp only [List.getElem_map, List.getElem_zip, ZMod.natCast_mod]
  · simp only [simulateViewFromExps]
    congr 1
    apply List.ext_getElem (by simp)
    intro k hk1 _
    simp only [List.getElem_map, List.getElem_zip, Nat.mod_mod]

/-- Polynomial-time computability of `simulateViewFromExps` from polynomial-time schedules and
exponent lists. -/
theorem computableInPolyTime_simulateViewFromExps (F : PrimeOrderGroupFamily) {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {params : α → ThresholdParams}
    {corrupt : α → List ℕ} {u : (a : α) → F.Carrier (d a)} {exps : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hp : ComputableInPolyTime params enc encThresholdParams)
    (hc : ComputableInPolyTime corrupt enc (encList encUnary))
    (hu : ComputableInPolyTime (fun a => F.encode (d a) (u a)) enc encBits)
    (he : ComputableInPolyTime exps enc (encList encNat)) :
    ComputableInPolyTime
      (fun a => simulateViewFromExps F (d a) (params a) (corrupt a) (u a) (exps a)) enc
      (encAdversaryView F.Desc F.encDesc) := by
  let pairs (a : α) :=
    (extendCorruptList (params a).numParties ((params a).threshold - 1) (corrupt a)).zip (exps a)
  let nodes (a : α) : List (ℕ × F.Carrier (d a)) :=
    (0, u a) :: (pairs a).map fun q => (q.1 + 1, (q.2 : ZMod (F.order (d a))) • F.generator (d a))
  have hnodes : ComputableInPolyTime
      (fun q : α × ℕ => (nodes q.1).map fun s => (s.1, F.encode (d q.1) s.2))
      (encProd enc encNat) (encList (encProd encNat encBits)) := by
    have _ := F.computableInPolyTime_encodeElGamalPublicKey
    refine (by realize_ppt : ComputableInPolyTime
      (fun q : α × ℕ => (0, F.encode (d q.1) (u q.1)) :: (pairs q.1).map fun r =>
        (r.1 + 1, F.encodeElGamalPublicKey (d q.1, r.2)))
      (encProd enc encNat) (encList (encProd encNat encBits))).of_enc_eq fun q => by
        simp [nodes, F.encodeElGamalPublicKey_eq_encode, List.map_map, Function.comp_def]
  have hvks : ComputableInPolyTime
      (fun a => ((List.range (params a).numParties).map (· + 1)).map fun x =>
        F.encode (d a) (F.lagrangeCombine (d a) x (nodes a))) enc (encList encBits) :=
    ComputableInPolyTime.mapWith
      (F.computableInPolyTime_encode_lagrangeCombine (by realize_ppt) (.snd enc encNat) hnodes)
      .id' (by realize_ppt)
  have _ : ComputableInPolyTime
      (fun a =>
        (simulateViewFromExps F (d a) (params a) (corrupt a) (u a) (exps a)).publicKey.verifyKeys)
      enc (encList encBits) := hvks
  realize_ppt [simulateViewFromExps]

private theorem evalCoeffListMod_eq_share_val (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (α : ZMod (F.order d))
    (r : Shamir.Randomness (params.shamirParams F d h)) (i : Fin params.numParties) :
    Polynomial.evalCoeffListMod (F.order d) (i.val + 1) (α.val :: (List.ofFn r).map ZMod.val) =
      (Shamir.share (params.shamirParams F d h) r α i).val := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hlt := Polynomial.evalCoeffListMod_lt_modulus (p := F.order d) (i.val + 1)
    (α.val :: (List.ofFn r).map ZMod.val)
  have hlen : ((List.ofFn r).map ZMod.val).length = params.threshold - 1 := by
    simp [ThresholdParams.shamirParams, Shamir.zmodShamirParams]
  have hcast :=
    evalCoeffListMod_cast_eq_share F d params h α.val ((List.ofFn r).map ZMod.val) hlen i
  have heq : (Polynomial.evalCoeffListMod (F.order d) (i.val + 1)
      (α.val :: (List.ofFn r).map ZMod.val) : ZMod (F.order d)) =
      Shamir.share (params.shamirParams F d h) r α i := by
    simpa [ThresholdParams.shamirParams, Shamir.zmodShamirParams, ZMod.natCast_zmod_val] using hcast
  rw [← ZMod.val_natCast_of_lt hlt, heq]

/-- **Algebraic simulation identity**: the real `AdversaryView` dealt by `dealKeySharesWord` from
`(α, r)` equals `simulateViewFromExps` evaluated at `(α • g)` and the honest shares of `(α, r)` on
`extendCorruptList`. -/
private theorem view_dealKeySharesWord_eq (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (corrupt : List ℕ)
    (hnodup : corrupt.Nodup) (hbound : ∀ i ∈ corrupt, i < params.numParties)
    (hle : corrupt.length ≤ params.threshold - 1) (α : ZMod (F.order d))
    (r : Shamir.Randomness (params.shamirParams F d h)) :
    let bundle := dealKeySharesWord F d params (α.val :: (List.ofFn r).map ZMod.val)
    let full := extendCorruptList params.numParties (params.threshold - 1) corrupt
    let exps := full.map fun idx =>
      if hlt : idx < params.numParties then
        (Shamir.share (params.shamirParams F d h) r α ⟨idx, hlt⟩).val
      else 0
    (⟨bundle.publicKey, corruptPartyShares bundle.shares corrupt⟩ : AdversaryView F.Desc) =
      simulateViewFromExps F d params corrupt (α • F.generator d) exps := by
  intro bundle full exps
  let P := params.shamirParams F d h
  let f := Shamir.Polynomial.sharingPolynomial α (Shamir.Polynomial.tailPolynomial P.threshold r)
  have hfull_len : full.length = params.threshold - 1 :=
    extendCorruptList_length (by have := h.2.1; omega) hle
  have hfull_lt : ∀ i ∈ full, i < params.numParties := fun _ hi => extendCorruptList_lt hbound hi
  have hfdeg : f.degree < (0 :: full.map (· + 1)).length := by
    rw [List.length_cons, List.length_map, hfull_len]
    exact (_root_.Polynomial.degree_le_natDegree.trans <| WithBot.coe_le_coe.mpr <|
      Shamir.Polynomial.natDegree_sharingPolynomial_le α _
        (Shamir.Polynomial.tailPolynomial_degree_lt _ r)).trans_lt
      (WithBot.coe_lt_coe.mpr (by change params.threshold - 1 < params.threshold - 1 + 1; omega))
  have hnodes : ((0 :: full.map (· + 1)).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup := by
    rw [List.map_cons, List.nodup_cons, List.map_map]
    refine ⟨?_, (extendCorruptList_nodup hnodup).map_on fun i hi j hj hij =>
      Fin.val_eq_of_eq (P.point_injective (a₁ := ⟨i, hfull_lt i hi⟩) (a₂ := ⟨j, hfull_lt j hj⟩)
        hij)⟩
    simp only [List.mem_map, Function.comp_def, Nat.cast_zero]
    rintro ⟨j, hj, hz⟩
    exact P.point_nonzero ⟨j, hfull_lt j hj⟩ hz
  have hnodesEq :
      (0, α • F.generator d) :: (full.zip exps).map (fun q =>
        (q.1 + 1, (q.2 : ZMod (F.order d)) • F.generator d)) =
        (0 :: full.map (· + 1)).map fun (j : ℕ) =>
          (j, f.eval (j : ZMod (F.order d)) • F.generator d) := by
    simp only [List.map_cons]
    refine congrArg₂ List.cons (by simp [f, Shamir.Polynomial.sharingPolynomial_eval]) ?_
    refine List.ext_getElem (by simp [exps]) fun k hk _ => ?_
    have hlt : full[k]'(by simpa [exps] using hk) < params.numParties :=
      hfull_lt _ (List.getElem_mem _)
    simp [exps, hlt, Shamir.share, f, P, ThresholdParams.shamirParams, Shamir.zmodShamirParams]
  refine AdversaryView.ext (PublicKey.ext rfl rfl
    (by simp [bundle, dealKeySharesWord, simulateViewFromExps,
      F.encodeElGamalPublicKey_eq_encode]) ?_) ?_
  · refine List.ext_getElem (by simp [bundle, dealKeySharesWord, simulateViewFromExps])
      fun i hi _ => ?_
    have hi' : i < params.numParties := by simpa [bundle, dealKeySharesWord] using hi
    simp only [bundle, dealKeySharesWord, simulateViewFromExps, List.getElem_map,
      List.getElem_range, F.encodeElGamalPublicKey_eq_encode,
      evalCoeffListMod_eq_share_val F d params h α r ⟨i, hi'⟩, ZMod.natCast_zmod_val]
    rw [hnodesEq, F.lagrangeCombine_eval_smul d hnodes hfdeg (i + 1) (F.generator d)]
    simp only [Shamir.share, f, P, ThresholdParams.shamirParams, Shamir.point_zmodShamirParams]
  · refine List.ext_getElem ?_ fun k hk _ => ?_
    · dsimp only [full] at hfull_len
      simp only [corruptPartyShares, simulateViewFromExps, exps, full, List.length_map,
        List.length_take, List.length_zip, min_self, hfull_len]
      omega
    · have hk' : k < corrupt.length := by simpa [corruptPartyShares] using hk
      have hlt : corrupt[k] < params.numParties := hbound _ (List.getElem_mem hk')
      have hidx : full[k]'(lt_of_lt_of_le hk' (hle.trans hfull_len.ge)) = corrupt[k] :=
        List.getElem_append_left hk'
      dsimp only [full] at hidx
      simp only [corruptPartyShares, simulateViewFromExps, List.getElem_take, List.getElem_map,
        List.getElem_zip, exps]
      rw [List.getD_eq_getElem _ _ (by simp [bundle, dealKeySharesWord, hlt])]
      simp only [bundle, dealKeySharesWord, full, List.getElem_map, List.getElem_range,
        evalCoeffListMod_eq_share_val F d params h α r ⟨corrupt[k], hlt⟩, hidx, hlt, ↓reduceDIte,
        Nat.mod_eq_of_lt (ZMod.val_lt _)]

private theorem map_shamir_share_equiv (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (α : ZMod (F.order d))
    (s : Finset (Fin params.numParties))
    (hcard : s.card ≤ (params.shamirParams F d h).threshold)
    (e : Fin (params.threshold - 1) ≃ s) :
    (PMF.uniformOfFintype (Shamir.Randomness (params.shamirParams F d h))).map
      (fun r (k : Fin (params.threshold - 1)) =>
        Shamir.share (params.shamirParams F d h) r α (e k).val) =
      PMF.uniformOfFintype (Fin (params.threshold - 1) → ZMod (F.order d)) := by
  let ePi : (s → ZMod (F.order d)) ≃ (Fin (params.threshold - 1) → ZMod (F.order d)) :=
    Equiv.piCongrLeft' (fun _ => ZMod (F.order d)) e.symm
  let : Nonempty (ZMod (F.order d)) := ⟨0⟩
  have hsh := Shamir.uniformOfFintype_map_restrict_share (params.shamirParams F d h) s hcard α
  have h1 : (fun r (k : Fin (params.threshold - 1)) =>
      Shamir.share (params.shamirParams F d h) r α (e k).val) =
      ePi ∘ (fun r (i : s) => Shamir.share (params.shamirParams F d h) r α i.val) := by
    ext r k
    simp only [Function.comp_apply, ePi, Equiv.piCongrLeft'_apply, Equiv.symm_symm]
  rw [h1, ← PMF.map_comp, hsh, ← PMF.map_id (PMF.uniformOfFintype _)]
  relabel_uniform ePi

/-- **Exact share simulation distribution identity**: for any secret `α : ZMod (F.order d)` and
any unauthorized `Nodup` coalition, the Shamir shares on `extendCorruptList` induced by a
uniform `Randomness` vector have the exact uniform distribution `(Fin (t - 1) → ZMod q)`. -/
theorem map_restrict_fill_uniform (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (h : params.Valid F d) (corrupt : List ℕ)
    (hnodup : corrupt.Nodup) (hbound : ∀ i ∈ corrupt, i < params.numParties)
    (hle : corrupt.length ≤ params.threshold - 1) (α : ZMod (F.order d)) :
    (PMF.uniformOfFintype (Shamir.Randomness (params.shamirParams F d h))).map
      (fun r =>
        (extendCorruptList params.numParties (params.threshold - 1) corrupt).map fun idx =>
          if hlt : idx < params.numParties then
            (Shamir.share (params.shamirParams F d h) r α ⟨idx, hlt⟩).val
          else 0) =
      (PMF.uniformOfFintype (Fin (params.threshold - 1) → ZMod (F.order d))).map
        (fun y => List.ofFn fun k : Fin (params.threshold - 1) => (y k).val) := by
  let full := extendCorruptList params.numParties (params.threshold - 1) corrupt
  have hfull_len : full.length = params.threshold - 1 :=
    extendCorruptList_length (by have := h.2.1; omega) hle
  have hfull_nodup : full.Nodup := extendCorruptList_nodup hnodup
  have hfull_lt : ∀ i ∈ full, i < params.numParties := fun _ hi => extendCorruptList_lt hbound hi
  let fullFin : List (Fin params.numParties) :=
    full.attach.map fun ⟨i, hi⟩ => ⟨i, hfull_lt i hi⟩
  have hfin_len : fullFin.length = params.threshold - 1 := by simp [fullFin, hfull_len]
  have hfin_nodup : fullFin.Nodup :=
    (List.nodup_attach.mpr hfull_nodup).map_on fun _ _ _ _ hab => Subtype.ext (Fin.mk.inj hab)
  let e : Fin (params.threshold - 1) ≃ fullFin.toFinset :=
    { toFun := fun k => ⟨fullFin[k.val]'(by omega), List.mem_toFinset.mpr (List.getElem_mem _)⟩
      invFun := fun i =>
        ⟨fullFin.idxOf i.val,
          hfin_len ▸ List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp i.property)⟩
      left_inv := fun k => Fin.ext (hfin_nodup.idxOf_getElem k.val (by omega))
      right_inv := fun i => Subtype.ext (List.getElem_idxOf _) }
  let : Nonempty (ZMod (F.order d)) := ⟨0⟩
  have heVal := map_shamir_share_equiv F d params h α fullFin.toFinset
    (by rw [List.toFinset_card_of_nodup hfin_nodup, hfin_len]; exact le_rfl) e
  have hlist (r : Shamir.Randomness (params.shamirParams F d h)) :
      (full.map fun idx =>
        if hlt : idx < params.numParties then
          (Shamir.share (params.shamirParams F d h) r α ⟨idx, hlt⟩).val
        else 0) =
        List.ofFn fun k : Fin (params.threshold - 1) =>
          (Shamir.share (params.shamirParams F d h) r α (e k).val).val := by
    apply List.ext_getElem (by simp [hfull_len])
    intro k hk1 _
    have hk : k < full.length := by simpa using hk1
    simp only [List.getElem_map, List.getElem_ofFn, e, fullFin, List.getElem_attach,
      hfull_lt _ (List.getElem_mem hk), ↓reduceDIte]
    exact congrArg (fun p => (Shamir.share (params.shamirParams F d h) r α p).val) (Fin.ext rfl)
  dsimp only [full] at hlist
  simp_rw [hlist]
  change (PMF.uniformOfFintype (Shamir.Randomness (params.shamirParams F d h))).map
      ((fun y : Fin (params.threshold - 1) → ZMod (F.order d) =>
        List.ofFn fun k => (y k).val) ∘
       (fun r (k : Fin (params.threshold - 1)) =>
         Shamir.share (params.shamirParams F d h) r α (e k).val)) = _
  rw [← PMF.map_comp, heVal]

/-! ## Ideal IND-CPA game, certified DDH reduction, and `Encryption.INDCPAOn` -/

/-- The admissibility predicate `valid` admits only group elements under `encodeMsg` for every
threshold adversary view whose public group description lies in `(setup n).support`. -/
@[expose] def AdmitsThresholdGroupElementsOn (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    {Msg : Type} (encodeMsg : F.Desc → Msg → List Bool)
    (valid : ℕ → List Bool → Msg → Msg → Bool) : Prop :=
  ∀ n, ∀ d ∈ (setup n).support, ∀ (params : ThresholdParams) (jointKey : List Bool)
    (vks : List (List Bool)) (cs : List PartyShare) (m₀ m₁ : Msg),
    valid n (encAdversaryView F.Desc F.encDesc ⟨⟨d, params, jointKey, vks⟩, cs⟩) m₀ m₁ = true →
      (∃ x₀ : F.Carrier d, encodeMsg d m₀ = F.encode d x₀) ∧
        (∃ x₁ : F.Carrier d, encodeMsg d m₁ = F.encode d x₁)

/-- Every pair of bit messages encodes group elements via `F.encodeBit`, so the always-true
predicate satisfies `AdmitsThresholdGroupElementsOn`. -/
theorem admitsThresholdGroupElementsOn_encodeBit (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) :
    AdmitsThresholdGroupElementsOn F setup F.encodeBit (fun _ _ _ _ => true) :=
  fun _ d _ _ _ _ _ m₀ m₁ _ =>
    ⟨⟨F.bitElement d m₀, F.encodeBit_eq_encode_bitElement d m₀⟩,
     ⟨F.bitElement d m₁, F.encodeBit_eq_encode_bitElement d m₁⟩⟩

/-- Ideal-exponent static-corruption threshold IND-CPA experiment over `setup : ℕ → PMF F.Desc`
and `(params, corrupt)`. -/
@[expose] noncomputable def thresholdElGamalCPAGameOn (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let r ← PMF.uniformOfFintype (Fin ((params n).threshold - 1) → ZMod (F.order d))
  let coeffs := α.val :: (List.ofFn r).map ZMod.val
  let bundle := dealKeySharesWord F d (params n) coeffs
  let view : AdversaryView F.Desc :=
    ⟨bundle.publicKey, corruptPartyShares bundle.shares (corrupt n)⟩
  let viewWord := encAdversaryView F.Desc F.encDesc view
  let choice ← ProbComp.eval (adversary.choose n viewWord)
  if valid n viewWord choice.msg₀ choice.msg₁ then
    let β ← PMF.uniformOfFintype (ZMod (F.order d))
    let m := if bit then choice.msg₁ else choice.msg₀
    let ct : Ciphertext :=
      ⟨F.encode d (β • F.generator d),
        F.add (d, F.encode d ((α * β) • F.generator d), encodeMsg d m)⟩
    ProbComp.eval (adversary.guess n choice.state (encCiphertext ct))
  else
    PMF.pure false

/-- **Certified DDH distinguisher** from a static-corruption threshold ElGamal adversary: given
a DDH challenge `(d, u, v, w)`, it samples `(params n).threshold - 1` scalar shares, interpolates
all honest verification keys in the exponent via `F.lagrangeCombine`, passes the simulated
`AdversaryView` to `adversary.choose`, and masks the challenge message using `w`. -/
@[expose] noncomputable def thresholdToDDHDistinguisher (F : PrimeOrderGroupFamily)
    (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) : F.DDHDistinguisher :=
  fun n d u v w => do
    let exps ← OracleComp.replicate ((params n).threshold - 1) (F.sampleExp n d)
    let viewWord := encAdversaryView F.Desc F.encDesc
      (simulateViewFromExps F d (params n) (corrupt n) u exps)
    let choice ← adversary.choose n viewWord
    if valid n viewWord choice.msg₀ choice.msg₁ then
      let m := if bit then choice.msg₁ else choice.msg₀
      let ct : Ciphertext := ⟨F.encode d v, F.add (d, F.encode d w, encodeMsg d m)⟩
      adversary.guess n choice.state (encCiphertext ct)
    else
      pure false

/-- `thresholdToDDHDistinguisher` is uniform strict PPT whenever `params`, `corrupt`, `valid`,
`encodeMsg`, and `adversary` are efficient. -/
theorem isPPT_thresholdToDDHDistinguisher {F : PrimeOrderGroupFamily}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) (bit : Bool) :
    (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary bit).IsPPT := by
  have _ := hA.choose.on
  have _ := hA.guess
  have _ := @F.encDDHInput_secParam_polyTime
  have _ := @F.encDDHInput_groupParameters_polyTime
  have _ := @F.encDDHInput_leftPublic_polyTime
  have _ := @F.encDDHInput_rightPublic_polyTime
  have _ := @F.encDDHInput_candidateShared_polyTime
  have hsim : ComputableInPolyTime
      (fun q : F.DDHInput × List ℕ =>
        encAdversaryView F.Desc F.encDesc
          (simulateViewFromExps F q.1.groupParameters (params q.1.secParam) (corrupt q.1.secParam)
            q.1.leftPublic q.2))
      (encProd F.encDDHInput (encList encNat)) encBits :=
    (computableInPolyTime_simulateViewFromExps F (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt) (by realize_ppt)).encoding_comp
  have _ := hsim
  realize_ppt [PrimeOrderGroupFamily.DDHDistinguisher.IsPPT,
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith, thresholdToDDHDistinguisher]

private noncomputable def thresholdElGamalSimGame (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let y ← PMF.uniformOfFintype (Fin ((params n).threshold - 1) → ZMod (F.order d))
  let viewWord := encAdversaryView F.Desc F.encDesc
    (simulateViewFromExps F d (params n) (corrupt n) (α • F.generator d)
      (List.ofFn fun k => (y k).val))
  let choice ← ProbComp.eval (adversary.choose n viewWord)
  if valid n viewWord choice.msg₀ choice.msg₁ then
    let β ← PMF.uniformOfFintype (ZMod (F.order d))
    let m := if bit then choice.msg₁ else choice.msg₀
    let ct : Ciphertext :=
      ⟨F.encode d (β • F.generator d),
        F.add (d, F.encode d ((α * β) • F.generator d), encodeMsg d m)⟩
    ProbComp.eval (adversary.guess n choice.state (encCiphertext ct))
  else
    PMF.pure false

private theorem thresholdElGamalSimGame_eq_cpaGameOn (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, (params n).Valid F d) (hnodup : (corrupt n).Nodup)
    (hbound : ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : (corrupt n).length ≤ (params n).threshold - 1) :
    thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary bit n =
      thresholdElGamalSimGame F valid encodeMsg setup params corrupt adversary bit n := by
  simp only [thresholdElGamalCPAGameOn, thresholdElGamalSimGame, pmf_norm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  refine Probability.PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  let cont (v : AdversaryView F.Desc) : Game :=
    let viewWord := encAdversaryView F.Desc F.encDesc v
    (ProbComp.eval (adversary.choose n viewWord)).bind fun choice =>
      if valid n viewWord choice.msg₀ choice.msg₁ then
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun β =>
          let m := if bit then choice.msg₁ else choice.msg₀
          let ct : Ciphertext := ⟨F.encode d (β • F.generator d),
            F.add (d, F.encode d ((α * β) • F.generator d), encodeMsg d m)⟩
          ProbComp.eval (adversary.guess n choice.state (encCiphertext ct))
      else
        PMF.pure false
  let viewOfCoeffs (coeffs : List ℕ) : AdversaryView F.Desc :=
    let bundle := dealKeySharesWord F d (params n) coeffs
    ⟨bundle.publicKey, corruptPartyShares bundle.shares (corrupt n)⟩
  have h1 :
      (PMF.uniformOfFintype (Fin ((params n).threshold - 1) → ZMod (F.order d))).bind
        (fun r => cont (viewOfCoeffs (α.val :: (List.ofFn r).map ZMod.val))) =
        ((PMF.uniformOfFintype
          (Shamir.Randomness ((params n).shamirParams F d (hvalid d hd)))).map
          (fun r =>
            (extendCorruptList (params n).numParties ((params n).threshold - 1) (corrupt n)).map
              fun idx => if hlt : idx < (params n).numParties then
                (Shamir.share ((params n).shamirParams F d (hvalid d hd)) r α ⟨idx, hlt⟩).val
              else 0)).bind fun exps =>
          cont (simulateViewFromExps F d (params n) (corrupt n) (α • F.generator d) exps) := by
    rw [PMF.bind_map]
    change (PMF.uniformOfFintype
        (Shamir.Randomness ((params n).shamirParams F d (hvalid d hd)))).bind
        (fun r : Shamir.Randomness ((params n).shamirParams F d (hvalid d hd)) =>
          cont (viewOfCoeffs (α.val :: (List.ofFn r).map ZMod.val))) = _
    refine Probability.PMF.bind_congr_on_support _ _ _ fun r _ => ?_
    exact congrArg cont (view_dealKeySharesWord_eq F d (params n) (hvalid d hd)
      (corrupt n) hnodup hbound hle α r)
  rw [h1, map_restrict_fill_uniform F d (params n) (hvalid d hd) (corrupt n) hnodup hbound hle α,
    PMF.bind_map]
  rfl

private theorem advantage_ddhRealGame_thresholdElGamalSimGame_le (F : PrimeOrderGroupFamily)
    {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Game.advantage
      (F.ddhRealGame setup
        (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary bit) n)
      (thresholdElGamalSimGame F valid encodeMsg setup params corrupt adversary bit n) ≤
      (((params n).threshold - 1 : ℕ) : ℝ≥0) / 2 ^ n := by
  rw [F.ddhRealGame_eq]
  refine Game.advantage_bind_le_of_support (setup n) _ _ fun d _ => ?_
  let K (a : Fin ((params n).threshold - 1) → ZMod (F.order d)) : Game := do
    let α ← PMF.uniformOfFintype (ZMod (F.order d))
    let β ← PMF.uniformOfFintype (ZMod (F.order d))
    let viewWord := encAdversaryView F.Desc F.encDesc
      (simulateViewFromExps F d (params n) (corrupt n) (α • F.generator d)
        (List.ofFn fun k => (a k).val))
    let choice ← ProbComp.eval (adversary.choose n viewWord)
    if valid n viewWord choice.msg₀ choice.msg₁ then
      let m := if bit then choice.msg₁ else choice.msg₀
      let ct : Ciphertext := ⟨F.encode d (β • F.generator d),
        F.add (d, F.encode d ((α * β) • F.generator d), encodeMsg d m)⟩
      ProbComp.eval (adversary.guess n choice.state (encCiphertext ct))
    else
      PMF.pure false
  refine le_of_eq_of_le (congrArg₂ Game.advantage ?_ ?_)
    (F.advantage_bind_iid_sampleExp_le n d ((params n).threshold - 1) K)
  · simp only [eval_ddhRealExperiment, thresholdToDDHDistinguisher, pmf_norm,
      ProbComp.eval_replicate_iid]
    dsimp only [K]
    pmf_swap with e α β
    simp only [simulateViewFromExps_congr_mod F d (params n) (corrupt n)
      (α • F.generator d) (List.ofFn e), List.map_ofFn, Function.comp_def, ← ZMod.val_natCast,
      apply_ite ProbComp.eval, ProbComp.eval_pure, pmf_norm]
  · simp only [PMF.iid_uniformOfFintype, pmf_norm, K]
    pmf_swap with y α choice
    split_ifs <;> simp only [PMF.bind_const]

private theorem ddhRandomGame_thresholdToDDHDistinguisher_false_eq_true (F : PrimeOrderGroupFamily)
    {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : AdmitsThresholdGroupElementsOn F setup encodeMsg valid) :
    F.ddhRandomGame setup
        (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary false) n =
      F.ddhRandomGame setup
        (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary true) n := by
  simp only [PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup, eval_ddhRandomExperiment,
    thresholdToDDHDistinguisher, ProbComp.eval_bind,
    Bool.false_eq_true, ↓reduceIte, apply_ite ProbComp.eval, ProbComp.eval_pure]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  pmf_swap with α β exps choice
  let view := simulateViewFromExps F d (params n) (corrupt n) (α • F.generator d) exps
  let viewWord := encAdversaryView F.Desc F.encDesc view
  by_cases hv : valid n viewWord choice.msg₀ choice.msg₁ = true
  · obtain ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩ := hsound n d hd view.publicKey.params view.publicKey.jointKey
      view.publicKey.verifyKeys view.corruptShares choice.msg₀ choice.msg₁ hv
    dsimp only [viewWord, view] at hv
    simp only [hv, ↓reduceIte, hx₀, hx₁, F.add_encode]
    let k x := ProbComp.eval (adversary.guess n choice.state
      (encCiphertext ⟨F.encode d (β • F.generator d), F.encode d x⟩))
    exact (F.uniform_smul_generator_add d x₀ k).trans (F.uniform_smul_generator_add d x₁ k).symm
  · dsimp only [viewWord, view] at hv
    simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- Ideal-sampling step toward `DDH.indcpaOn_thresholdElGamal`, not the cited result: quantitative
DDH bound for the ideal-exponent threshold IND-CPA game `thresholdElGamalCPAGameOn`. -/
theorem advantage_thresholdElGamalCPAGameOn_le_ideal (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hvalid : ∀ d ∈ (setup n).support, (params n).Valid F d) (hnodup : (corrupt n).Nodup)
    (hbound : ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : (corrupt n).length ≤ (params n).threshold - 1)
    (hsound : AdmitsThresholdGroupElementsOn F setup encodeMsg valid) :
    Game.advantage
        (thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary false n)
        (thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary true n) ≤
      Game.advantage
        (F.ddhRealGame setup
          (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary false) n)
        (F.ddhRandomGame setup
          (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary false) n) +
      Game.advantage
        (F.ddhRealGame setup
          (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary true) n)
        (F.ddhRandomGame setup
          (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary true) n) +
      2 * ((((params n).threshold - 1 : ℕ) : ℝ≥0) / 2 ^ n) := by
  rw [thresholdElGamalSimGame_eq_cpaGameOn F valid encodeMsg setup params corrupt adversary false n
      hvalid hnodup hbound hle,
    thresholdElGamalSimGame_eq_cpaGameOn F valid encodeMsg setup params corrupt adversary true n
      hvalid hnodup hbound hle]
  let rF := F.ddhRealGame setup
    (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary false) n
  let rT := F.ddhRealGame setup
    (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary true) n
  let randF := F.ddhRandomGame setup
    (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary false) n
  let randT := F.ddhRandomGame setup
    (thresholdToDDHDistinguisher F params corrupt valid encodeMsg adversary true) n
  have h1 := advantage_ddhRealGame_thresholdElGamalSimGame_le F valid encodeMsg setup params corrupt
    adversary false n
  have h2 := advantage_ddhRealGame_thresholdElGamalSimGame_le F valid encodeMsg setup params corrupt
    adversary true n
  have hbound' :
      Game.advantage
          (thresholdElGamalSimGame F valid encodeMsg setup params corrupt adversary false n)
          (thresholdElGamalSimGame F valid encodeMsg setup params corrupt adversary true n) ≤
        Game.advantage rF randF + Game.advantage rT randT +
          (Game.advantage rF
            (thresholdElGamalSimGame F valid encodeMsg setup params corrupt adversary false n) +
           Game.advantage rT
            (thresholdElGamalSimGame F valid encodeMsg setup params corrupt adversary true n)) := by
    game_trans [rF, randF, randT, rT] using
      [by rw [Game.advantage_comm], le_rfl,
       ddhRandomGame_thresholdToDDHDistinguisher_false_eq_true F valid encodeMsg setup params
         corrupt adversary n hsound,
       le_rfl, le_rfl]
  calc Game.advantage _ _
      ≤ _ := hbound'
    _ ≤ Game.advantage rF randF + Game.advantage rT randT +
          ((((params n).threshold - 1 : ℕ) : ℝ≥0) / 2 ^ n +
           (((params n).threshold - 1 : ℕ) : ℝ≥0) / 2 ^ n) :=
        add_le_add le_rfl (add_le_add h1 h2)
    _ = _ := by ring

/-- Ideal-sampling step toward `DDH.indcpaOn_thresholdElGamal`, not the cited result: ideal-exponent
threshold ElGamal IND-CPA negligibility under `DDH` over an arbitrary setup law
`setup : ℕ → PMF F.Desc` and polynomial-time `(params, corrupt)` with at most `threshold - 1`
corruptions. -/
theorem negligible_thresholdElGamalCPAGameOn_ideal {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {encodeMsg : F.Desc → Msg → List Bool}
    (hDDH : F.DDH setup)
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hsound : AdmitsThresholdGroupElementsOn F setup encodeMsg valid)
    (hpValid : ∀ n, ∀ d ∈ (setup n).support, (params n).Valid F d)
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1)
    {adversary : Encryption.AdversaryOf Msg} (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) :
    Negligible fun n =>
      Game.advantage
        (thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary false n)
        (thresholdElGamalCPAGameOn F valid encodeMsg setup params corrupt adversary true n) := by
  have h0 := hDDH _ (isPPT_thresholdToDDHDistinguisher hp hc hvalid hencMsg hA false)
  have h1 := hDDH _ (isPPT_thresholdToDDHDistinguisher hp hc hvalid hencMsg hA true)
  have hpb := (ComputableInPolyTime.unary_sub'
    (encThresholdParams_threshold_polyTime hp) (ComputableInPolyTime.const 1)).polynomiallyBounded
  have herr : Negligible fun n => 2 * ((((params n).threshold - 1 : ℕ) : ℝ≥0) / 2 ^ n) :=
    hpb.negligible_div_two_pow.const_mul 2
  negligible using fun n =>
    advantage_thresholdElGamalCPAGameOn_le_ideal F valid encodeMsg setup params corrupt adversary n
      (hpValid n) (hnodup n) (hbound n) (hle n) hsound

private theorem dealKeySharesWord_congr_mod (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) (a₀ : ℕ) (cs : List ℕ) :
    dealKeySharesWord F d params (a₀ :: cs) =
      dealKeySharesWord F d params (a₀ % F.order d :: cs.map (· % F.order d)) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have heval (x : ℕ) :
      Polynomial.evalCoeffListMod (F.order d) x (a₀ :: cs) =
        Polynomial.evalCoeffListMod (F.order d) x (a₀ % F.order d :: cs.map (· % F.order d)) := by
    have hcast :
        (Polynomial.evalCoeffListMod (F.order d) x (a₀ :: cs) : ZMod (F.order d)) =
          (Polynomial.evalCoeffListMod (F.order d) x
            (a₀ % F.order d :: cs.map (· % F.order d)) : ZMod (F.order d)) := by
      rw [Polynomial.natCast_evalCoeffListMod, Polynomial.natCast_evalCoeffListMod]
      simp [List.map_map, Function.comp_def, ZMod.natCast_mod]
    exact (ZMod.val_natCast_of_lt
        (Polynomial.evalCoeffListMod_lt_modulus (p := F.order d) x _)).symm.trans
      ((congrArg ZMod.val hcast).trans
        (ZMod.val_natCast_of_lt (Polynomial.evalCoeffListMod_lt_modulus (p := F.order d) x _)))
  have hsh :
      ((List.range params.numParties).map (· + 1)).map
        (fun p => (⟨p, Polynomial.evalCoeffListMod (F.order d) p (a₀ :: cs)⟩ : PartyShare)) =
      ((List.range params.numParties).map (· + 1)).map
        (fun p => (⟨p, Polynomial.evalCoeffListMod (F.order d) p
          (a₀ % F.order d :: cs.map (· % F.order d))⟩ : PartyShare)) :=
    List.map_congr_left fun p _ => by simp [heval p]
  simp only [dealKeySharesWord, hsh, List.headD_cons, F.encodeElGamalPublicKey_eq_encode,
    ZMod.natCast_mod]

private theorem dealKeySharesWord_ofFn_cons (F : PrimeOrderGroupFamily) (d : F.Desc)
    (params : ThresholdParams) {m : ℕ} (a₀ : ℕ) (cs : Fin m → ℕ) :
    dealKeySharesWord F d params (List.ofFn (@Fin.cons m (fun _ => ℕ) a₀ cs)) =
      dealKeySharesWord F d params
        ((a₀ : ZMod (F.order d)).val ::
          (List.ofFn fun j : Fin m => (cs j : ZMod (F.order d))).map ZMod.val) := by
  rw [List.ofFn_succ, dealKeySharesWord_congr_mod]
  symm
  rw [dealKeySharesWord_congr_mod]
  simp only [List.map_ofFn, Function.comp_def, ZMod.val_natCast, Fin.cons_zero, Fin.cons_succ,
    Nat.mod_mod]

/-- The strict-PPT experiment `Encryption.gameOn` for
`(thresholdElGamalKeyGenProb, thresholdElGamalEncryptProb)` is within statistical distance
`((params n).threshold + 1) / 2 ^ n` of the ideal-exponent game `thresholdElGamalCPAGameOn`. -/
theorem advantage_gameOn_thresholdElGamal_le_ideal (F : PrimeOrderGroupFamily) {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (ht1 : 1 ≤ (params n).threshold) :
    Game.advantage
      (ProbComp.eval
        (gameOn valid (thresholdElGamalKeyGenProb F d params corrupt)
          (thresholdElGamalEncryptProb F encodeMsg d) adversary bit n))
      (thresholdElGamalCPAGameOn F valid encodeMsg (fun m => PMF.pure (d m)) params corrupt
        adversary bit n) ≤
      (((params n).threshold + 1 : ℕ) : ℝ≥0) / 2 ^ n := by
  let m := (params n).threshold - 1
  have hm : (params n).threshold = m + 1 := (Nat.sub_add_cancel ht1).symm
  have hm2 : (params n).threshold + 1 = m + 2 := by omega
  let K (v : Fin (m + 2) → ZMod (F.order (d n))) : Game :=
    let β := v 0
    let α := v (Fin.succ 0)
    let r : Fin m → ZMod (F.order (d n)) := fun j => v j.succ.succ
    let coeffs := α.val :: (List.ofFn r).map ZMod.val
    let bundle := dealKeySharesWord F (d n) (params n) coeffs
    let view : AdversaryView F.Desc :=
      ⟨bundle.publicKey, corruptPartyShares bundle.shares (corrupt n)⟩
    let viewWord := encAdversaryView F.Desc F.encDesc view
    (ProbComp.eval (adversary.choose n viewWord)).bind fun choice =>
      if valid n viewWord choice.msg₀ choice.msg₁ then
        let msg := if bit then choice.msg₁ else choice.msg₀
        let ct : Ciphertext := ⟨F.encode (d n) (β • F.generator (d n)),
          F.add (d n, F.encode (d n) ((α * β) • F.generator (d n)), encodeMsg (d n) msg)⟩
        ProbComp.eval (adversary.guess n choice.state (encCiphertext ct))
      else
        PMF.pure false
  rw [hm2]
  refine le_of_eq_of_le (congrArg₂ Game.advantage ?_ ?_)
    (F.advantage_bind_iid_sampleExp_le n (d n) (m + 2) K)
  · conv_lhs =>
      simp only [gameOn, thresholdElGamalKeyGenProb, thresholdKeyGenWord, hm,
        thresholdElGamalEncryptProb, pmf_norm, ProbComp.eval_replicate_iid,
        extractJointKeyWord_encAdversaryView]
      rw [PMF.iid]
      simp only [pmf_norm, PMF.bind_map, dealKeySharesWord_ofFn_cons]
    conv_rhs =>
      rw [PMF.iid, PMF.iid]
      simp only [pmf_norm, PMF.bind_map, Function.comp_def, K, Fin.cons_zero, Fin.cons_succ]
      rw [PMF.bind_comm]
    congr 1
    funext a₀
    pmf_swap with cs choice
    split_ifs <;> first
      | exact (PMF.bind_const _ _).symm
      | (simp only [pmf_norm]
         refine Probability.PMF.bind_congr_on_support _ _ _ fun b _ => ?_
         simp only [dealKeySharesWord, List.headD_cons,
           PrimeOrderGroupFamily.encodeElGamalPublicKey_eq_encode,
           PrimeOrderGroupFamily.encodeElGamalEncrypt, PrimeOrderGroupFamily.encRand,
           PrimeOrderGroupFamily.encPk, PrimeOrderGroupFamily.encMsg,
           PrimeOrderGroupFamily.smul_encode, ZMod.natCast_zmod_val, smul_smul]
         rw [mul_comm (b : ZMod (F.order (d n))) (a₀ : ZMod (F.order (d n)))])
  · conv_rhs =>
      rw [PMF.iid, PMF.iid]
      simp only [pmf_norm, PMF.bind_map, Function.comp_def, K, Fin.cons_zero, Fin.cons_succ]
      rw [PMF.bind_comm]
    simp only [thresholdElGamalCPAGameOn, pmf_norm, ← PMF.iid_uniformOfFintype]
    congr 1
    funext α
    pmf_swap with r choice
    split_ifs <;> first | rfl | exact (PMF.bind_const _ _).symm

end Cslib.Crypto.ThresholdElGamal

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Cslib.Probability Turing.MultiTapeTM Cslib.Crypto.Encryption
open Cslib.Crypto.ThresholdElGamal
open scoped NNReal

/-- **Computational static-corruption `(t, n)` threshold ElGamal IND-CPA security under `DDH`**:
for any group description schedule `d : ℕ → F.Desc`, polynomial-time parameters `params`,
polynomial-time corrupt coalition `corrupt` with `(corrupt n).Nodup`, entries `< numParties`, and
`(corrupt n).length ≤ threshold - 1`, polynomial-time `encodeMsg`, and polynomial-time `valid`
admitting only group elements on `d n`, `(thresholdElGamalKeyGenProb, thresholdElGamalEncryptProb)`
satisfies `Encryption.INDCPAOn valid encMsg` whenever `F.DDH (fun n => PMF.pure (d n))` holds. -/
theorem DDH.indcpaOn_thresholdElGamal {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hvalid : ComputableInPolyTime (fun ⟨n, vk, m₀, m₁⟩ => valid n vk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hsound : AdmitsThresholdGroupElementsOn F (fun n => PMF.pure (d n)) encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    (hpValid : ∀ n, (params n).Valid F (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    INDCPAOn valid encMsg
      (thresholdElGamalKeyGenProb F d params corrupt)
      (thresholdElGamalEncryptProb F encodeMsg d) := by
  intro adversary hA
  have hmid := negligible_thresholdElGamalCPAGameOn_ideal hDDH hp hc hvalid hencMsg hsound
    (fun n _ hd => by rw [PMF.mem_support_pure_iff] at hd; subst hd; exact hpValid n)
    hnodup hbound hle hA
  have hpb := (ComputableInPolyTime.unary_add'
    (encThresholdParams_threshold_polyTime hp) (ComputableInPolyTime.const 1)).polynomiallyBounded
  have herr := hpb.negligible_div_two_pow
  negligible using fun n => Game.advantage_four_hop_le
    (advantage_gameOn_thresholdElGamal_le_ideal F valid encodeMsg d params corrupt adversary false
      n (hpValid n).1)
    (advantage_gameOn_thresholdElGamal_le_ideal F valid encodeMsg d params corrupt adversary true
      n (hpValid n).1)

/-- **Bit-message specialization of `DDH.indcpaOn_thresholdElGamal`** (`Encryption.INDCPA` using
`F.encodeBit`). -/
theorem DDH.indcpa_thresholdElGamalBit {F : PrimeOrderGroupFamily}
    {d : ℕ → F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hpValid : ∀ n, (params n).Valid F (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    INDCPA
      (thresholdElGamalKeyGenProb F d params corrupt)
      (thresholdElGamalEncryptProb F F.encodeBit d) :=
  hDDH.indcpaOn_thresholdElGamal hp hc (ComputableInPolyTime.const true)
    (admitsThresholdGroupElementsOn_encodeBit F _) F.computableInPolyTime_encodeBit
    hpValid hnodup hbound hle

end Cslib.Crypto.PrimeOrderGroupFamily

namespace Cslib.Crypto.ThresholdElGamal

open Cslib.Probability Turing.MultiTapeTM Cslib.Crypto.Encryption
open Cslib.Crypto.Protocols.SecretSharing
open scoped ENNReal NNReal

/-- Any `DecodablePrimeOrderGroupFamily` satisfies `Encryption.INDCPAOn` over word-encoded group
elements (filtered by `F.elGamalGroupValid d`) whenever `F.DDH (fun n => PMF.pure (d n))` holds
and each `corrupt n` is an unauthorized `Nodup` subset of `0 .. (params n).numParties - 1`. -/
theorem decodable_groupMsg_indcpaOn (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hp : ComputableInPolyTime params encUnary encThresholdParams)
    (hc : ComputableInPolyTime corrupt encUnary (encList encUnary))
    (hDDH : F.DDH (fun n => PMF.pure (d n)))
    (hpValid : ∀ n, (params n).Valid F.toPrimeOrderGroupFamily (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hle : ∀ n, (corrupt n).length ≤ (params n).threshold - 1) :
    INDCPAOn (F.elGamalGroupValid d) encBits
      (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
      (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily (fun _ m => m) d) :=
  hDDH.indcpaOn_thresholdElGamal hp hc (F.computableInPolyTime_elGamalGroupValid hd)
    (fun n d' hd' _ _ _ _ m₀ m₁ hv =>
      F.admitsGroupElementsOn_elGamalGroupValid d n d' hd' [] m₀ m₁ hv)
    (by fun_prop) hpValid hnodup hbound hle

/-! ## Support-level decryption correctness, break boundary, and fixed-group non-vacuity -/

private theorem thresholdDecrypt_dealKeySharesWord_eq (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (params : ThresholdParams) (h : params.Valid F.toPrimeOrderGroupFamily d)
    (coalition : List ℕ) (hnodup : coalition.Nodup)
    (hbound : ∀ i ∈ coalition, i < params.numParties) (hge : params.threshold ≤ coalition.length)
    (coeffs : List ℕ) (hlen : coeffs.length = params.threshold) (m : F.Carrier d) (β : ℕ) :
    let bundle := dealKeySharesWord F.toPrimeOrderGroupFamily d params coeffs
    let ctWord := F.toPrimeOrderGroupFamily.encodeElGamalEncrypt
      (d, bundle.publicKey.jointKey, F.encode d m, β)
    let ct : Ciphertext := ⟨ctWord.1, ctWord.2⟩
    let dShares := (corruptPartyShares bundle.shares coalition).map fun sh =>
      partialDecryptWord F.toPrimeOrderGroupFamily d sh ct
    thresholdDecryptWord F d dShares ct = F.encode d m := by
  intro bundle ctWord ct dShares
  have ht1 : 1 ≤ params.threshold := h.1
  have hc_ne : coeffs ≠ [] := by
    intro hempty; simp [hempty] at hlen; omega
  rcases List.exists_cons_of_ne_nil hc_ne with ⟨sk, rList, rfl⟩
  have hrl : rList.length = params.threshold - 1 := by simp at hlen; omega
  let P := params.shamirParams F.toPrimeOrderGroupFamily d h
  let r : Shamir.Randomness P := fun j =>
    (rList[j.val]'(by
      dsimp only [P, ThresholdParams.shamirParams, Shamir.zmodShamirParams] at j
      exact lt_of_lt_of_eq j.isLt hrl.symm) :
      ZMod (F.order d))
  let skZ : ZMod (F.order d) := (sk : ZMod (F.order d))
  let sList : List (Fin params.numParties) :=
    coalition.attach.map fun ⟨i, hi⟩ => ⟨i, hbound i hi⟩
  have hs : sList.Nodup :=
    (List.nodup_attach.mpr hnodup).map_on fun _ _ _ _ hab => Subtype.ext (Fin.mk.inj hab)
  have hlenS : params.threshold ≤ sList.length := by simpa [sList] using hge
  let βZ : ZMod (F.order d) := (β : ZMod (F.order d))
  have hct_eq : ct =
      ⟨F.encode d (βZ • F.generator d), F.encode d (βZ • (skZ • F.generator d) + m)⟩ := by
    have hpk : bundle.publicKey.jointKey = F.encode d (skZ • F.generator d) := by
      simp [bundle, dealKeySharesWord, PrimeOrderGroupFamily.encodeElGamalPublicKey_eq_encode, skZ]
    simp only [ct, ctWord, hpk, PrimeOrderGroupFamily.encodeElGamalEncrypt_encode,
      PrimeOrderGroupFamily.elGamalEncrypt, ElGamal.encrypt, smul_smul, mul_comm βZ skZ, βZ, skZ]
  have hd_eq :
      dShares = sList.map fun i =>
        (⟨i.val + 1, F.encode d
          (Protocols.SecretSharing.ThresholdElGamal.partialDecrypt (Shamir.share P r skZ i)
            (βZ • F.generator d, βZ • (skZ • F.generator d) + m))⟩ : DecryptionShare) := by
    dsimp only [dShares]
    simp_rw [hct_eq]
    apply List.ext_getElem (by simp [corruptPartyShares, sList])
    intro k hk1 _
    have hk : k < coalition.length := by simpa [corruptPartyShares] using hk1
    have hlt : coalition[k] < params.numParties := hbound _ (List.getElem_mem hk)
    have hsh_len : bundle.shares.length = params.numParties := by simp [bundle, dealKeySharesWord]
    have hcast :
        ((Polynomial.evalCoeffListMod (F.order d) (coalition[k] + 1) (sk :: rList) : ℕ) :
            ZMod (F.order d)) =
          Shamir.share P r skZ ⟨coalition[k], hlt⟩ :=
      evalCoeffListMod_cast_eq_share F.toPrimeOrderGroupFamily d params h sk rList hrl
        ⟨coalition[k], hlt⟩
    simp only [corruptPartyShares, sList, List.getElem_map, List.getElem_attach]
    rw [List.getD_eq_getElem _ _ (hsh_len ▸ hlt)]
    simp only [bundle, dealKeySharesWord, List.getElem_map, List.getElem_range,
      partialDecryptWord_encode]
    congr 1
    simp only [Protocols.SecretSharing.ThresholdElGamal.partialDecrypt, hcast]
  rw [hd_eq, hct_eq]
  exact thresholdDecryptWord_smul F d params h r skZ m βZ hs hlenS

/-- **Threshold ElGamal decryption correctness on `ProbComp` outputs**: for any `(viewWord, skWord)`
in the support of `thresholdElGamalKeyGenProb`, any group element `m : F.Carrier (d n)`, any
ciphertext word in the support of `thresholdElGamalEncryptProb (fun _ x => x) d n viewWord
(F.encode (d n) m)`, and any authorized `Nodup` coalition of at least `(params n).threshold`
parties, `skWord` encodes a `KeyBundle` whose partial decryptions via `partialDecryptWord` and
`thresholdDecryptWord` recover `F.encode (d n) m`. -/
theorem thresholdDecryptWord_thresholdElGamalEncryptProb (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ) (n : ℕ)
    (hvalid : (params n).Valid F.toPrimeOrderGroupFamily (d n))
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval
      (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt n)).support)
    {coalition : List ℕ} (hnodup : coalition.Nodup)
    (hbound : ∀ i ∈ coalition, i < (params n).numParties)
    (hge : (params n).threshold ≤ coalition.length)
    (m : F.Carrier (d n)) {ctWord : List Bool}
    (hct : ctWord ∈ (ProbComp.eval (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily
      (fun _ x => x) d n keys.1 (F.encode (d n) m))).support) :
    ∃ bundle : KeyBundle F.Desc,
      keys.2 = encKeyBundle F.Desc F.encDesc bundle ∧
      let ct : Ciphertext := ⟨undelimit ctWord, dropDelimited ctWord⟩
      let dShares := (corruptPartyShares bundle.shares coalition).map fun sh =>
        partialDecryptWord F.toPrimeOrderGroupFamily (d n) sh ct
      thresholdDecryptWord F (d n) dShares ct = F.encode (d n) m := by
  supp_cases hkeys [thresholdElGamalKeyGenProb, thresholdKeyGenWord] with
    ⟨_, ⟨coeffs, hrep, rfl⟩, rfl⟩
  rw [ProbComp.mem_support_replicate_iff] at hrep
  supp_cases hct [thresholdElGamalEncryptProb] with ⟨β, _, rfl⟩
  refine ⟨dealKeySharesWord F.toPrimeOrderGroupFamily (d n) (params n) coeffs, rfl, ?_⟩
  simp only [extractJointKeyWord_encAdversaryView, encCiphertext_apply, encProd_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append]
  exact thresholdDecrypt_dealKeySharesWord_eq F (d n) (params n) hvalid coalition hnodup
    hbound hge coeffs hrep.1 m β

/-- Uniform strict-PPT adversary that takes `threshold` valid corrupted shares and decrypts the
challenge ciphertext using `partialDecryptWord` and `thresholdDecryptWord`. -/
def corruptCoalitionBitAdversary (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) : Encryption.Adversary where
  choose _ viewWord := pure ⟨⟨false, true⟩, viewWord⟩
  guess n viewWord ctWord :=
    let corruptShares := decodePartyShares (dropDelimited viewWord)
    let ct : Ciphertext := ⟨undelimit ctWord, dropDelimited ctWord⟩
    let dShares := corruptShares.map fun sh =>
      partialDecryptWord F.toPrimeOrderGroupFamily (d n) sh ct
    let decWord := thresholdDecryptWord F (d n) dShares ct
    pure (decWord == F.toPrimeOrderGroupFamily.encodeBit (d n) true)

/-- `corruptCoalitionBitAdversary` is uniform strict PPT whenever `d` is computable in polynomial
time. -/
theorem isPPT_corruptCoalitionBitAdversary (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} (hd : ComputableInPolyTime d encUnary F.encDesc) :
    (corruptCoalitionBitAdversary F d).IsPPT where
  choose := by realize_ppt [corruptCoalitionBitAdversary]
  guess := by
    have _ := F.toPrimeOrderGroupFamily.computableInPolyTime_encodeBit
    have hcs : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool => decodePartyShares (dropDelimited p.2.1))
        encGuessInput (encList encPartyShare) :=
      computableInPolyTime_decodePartyShares (by realize_ppt)
    have hdShares : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          (decodePartyShares (dropDelimited p.2.1)).map fun sh =>
            partialDecryptWord F.toPrimeOrderGroupFamily (d p.1) sh
              ⟨undelimit p.2.2, dropDelimited p.2.2⟩)
        encGuessInput (encList encDecryptionShare) :=
      ComputableInPolyTime.mapWith
        (encP := encProd F.encDesc encCiphertext) (encA := encPartyShare)
        (encB := encDecryptionShare)
        (f := fun q => partialDecryptWord F.toPrimeOrderGroupFamily q.1.1 q.2 q.1.2)
        (par := fun p => (d p.1, ⟨undelimit p.2.2, dropDelimited p.2.2⟩))
        (by realize_ppt) (by realize_ppt) hcs
    have _ := hdShares
    realize_ppt [corruptCoalitionBitAdversary]

/-- Whenever `corrupt n` contains at least `(params n).threshold` distinct valid party indices,
`corruptCoalitionBitAdversary` achieves IND-CPA advantage `1` at security parameter `n`. -/
theorem advantage_corruptCoalitionBitAdversary_eq_one (F : DecodablePrimeOrderGroupFamily)
    (d : ℕ → F.Desc) (params : ℕ → ThresholdParams) (corrupt : ℕ → List ℕ) (n : ℕ)
    (hvalid : (params n).Valid F.toPrimeOrderGroupFamily (d n))
    (hnodup : (corrupt n).Nodup)
    (hbound : ∀ i ∈ corrupt n, i < (params n).numParties)
    (hge : (params n).threshold ≤ (corrupt n).length) :
    Game.advantage
      (ProbComp.eval (gameOn (fun _ _ _ _ => true)
        (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
        (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily
          F.toPrimeOrderGroupFamily.encodeBit d)
        (corruptCoalitionBitAdversary F d) false n))
      (ProbComp.eval (gameOn (fun _ _ _ _ => true)
        (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
        (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily
          F.toPrimeOrderGroupFamily.encodeBit d)
        (corruptCoalitionBitAdversary F d) true n)) = 1 := by
  have hside (b : Bool) : ProbComp.eval (gameOn (fun _ _ _ _ => true)
      (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
      (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily
        F.toPrimeOrderGroupFamily.encodeBit d)
      (corruptCoalitionBitAdversary F d) b n) = PMF.pure b := by
    simp only [gameOn, corruptCoalitionBitAdversary, ite_true, pmf_norm]
    rw [← PMF.bind_const _ (PMF.pure b)]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
    supp_cases hkeys [thresholdElGamalKeyGenProb, thresholdKeyGenWord] with
      ⟨_, ⟨coeffs, hrep, rfl⟩, rfl⟩
    rw [ProbComp.mem_support_replicate_iff] at hrep
    have hdec (β : ℕ) :
        let bundle := dealKeySharesWord F.toPrimeOrderGroupFamily (d n) (params n) coeffs
        let ctWord := F.toPrimeOrderGroupFamily.encodeElGamalEncrypt
          (d n, bundle.publicKey.jointKey, F.toPrimeOrderGroupFamily.encodeBit (d n) b, β)
        let ct : Ciphertext := ⟨ctWord.1, ctWord.2⟩
        let dShares := (corruptPartyShares bundle.shares (corrupt n)).map fun sh =>
          partialDecryptWord F.toPrimeOrderGroupFamily (d n) sh ct
        thresholdDecryptWord F (d n) dShares ct =
          F.toPrimeOrderGroupFamily.encodeBit (d n) b := by
      simpa only [PrimeOrderGroupFamily.encodeBit_eq_encode_bitElement] using
        thresholdDecrypt_dealKeySharesWord_eq F (d n) (params n) hvalid (corrupt n)
          hnodup hbound hge coeffs hrep.1
          (F.toPrimeOrderGroupFamily.bitElement (d n) b) β
    simp only [thresholdElGamalEncryptProb, extractJointKeyWord_encAdversaryView, pmf_norm]
    simp only [encAdversaryView_apply, encProd_apply, dropDelimited_delimit_append,
      decodePartyShares_encList, encCiphertext_apply, undelimit_delimit_append, encBits_apply]
    rw [← PMF.bind_const _ (PMF.pure b)]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun β _ => ?_
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [show _ = F.toPrimeOrderGroupFamily.encodeBit (d n) false from hdec β, beq_false_of_ne]
      simp only [PrimeOrderGroupFamily.encodeBit_eq_encode_bitElement]
      exact fun heq => Bool.false_ne_true (F.toPrimeOrderGroupFamily.bitElement_injective (d n)
        (F.toPrimeOrderGroupFamily.encode_injective (d n) heq))
    · simp only [↓reduceIte]
      rw [show _ = F.toPrimeOrderGroupFamily.encodeBit (d n) true from hdec β, beq_self_eq_true]
  rw [hside false, hside true, Game.advantage_comm, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- **Threshold break boundary**: whenever `corrupt n` contains at least `(params n).threshold`
distinct valid party indices, an explicit uniform strict-PPT adversary distinguishes bit `false`
from bit `true` with advantage `1` at every security parameter, refuting `Encryption.INDCPA`. -/
theorem not_thresholdINDCPA_corruptThreshold (F : DecodablePrimeOrderGroupFamily)
    {d : ℕ → F.Desc} {params : ℕ → ThresholdParams} {corrupt : ℕ → List ℕ}
    (hd : ComputableInPolyTime d encUnary F.encDesc)
    (hvalid : ∀ n, (params n).Valid F.toPrimeOrderGroupFamily (d n))
    (hnodup : ∀ n, (corrupt n).Nodup)
    (hbound : ∀ n, ∀ i ∈ corrupt n, i < (params n).numParties)
    (hge : ∀ n, (params n).threshold ≤ (corrupt n).length) :
    ¬ Encryption.INDCPA
      (thresholdElGamalKeyGenProb F.toPrimeOrderGroupFamily d params corrupt)
      (thresholdElGamalEncryptProb F.toPrimeOrderGroupFamily
        F.toPrimeOrderGroupFamily.encodeBit d) := by
  intro hsec
  have hneg := hsec (corruptCoalitionBitAdversary F d) (isPPT_corruptCoalitionBitAdversary F hd)
  have hadv (n : ℕ) : _ = (1 : ℝ≥0) :=
    advantage_corruptCoalitionBitAdversary_eq_one F d params corrupt n
      (hvalid n) (hnodup n) (hbound n) (hge n)
  simp only [hadv] at hneg
  exact not_negligible_const one_ne_zero hneg

/-- Uniform strict-PPT adversary testing whether the joint public key on fixed group `d₀`
represents the identity element `0` (i.e., zero secret key). -/
def zeroSecretBitAdversary (F : PrimeOrderGroupFamily) (d₀ : F.Desc) :
    Encryption.Adversary where
  choose _ viewWord := pure ⟨⟨false, true⟩, extractJointKeyWord viewWord⟩
  guess _ jointKeyWord ctWord :=
    pure ((jointKeyWord == F.encode d₀ 0) && (dropDelimited ctWord == F.encodeBit d₀ true))

/-- `zeroSecretBitAdversary` is uniform strict PPT. -/
theorem isPPT_zeroSecretBitAdversary (F : PrimeOrderGroupFamily) (d₀ : F.Desc) :
    (zeroSecretBitAdversary F d₀).IsPPT where
  choose := by realize_ppt [zeroSecretBitAdversary]
  guess := by realize_ppt [zeroSecretBitAdversary]

/-- On challenge bit `false`, `zeroSecretBitAdversary` always outputs `false`. -/
private theorem eval_game_zeroSecret_false (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (params₀ : ThresholdParams) (corrupt₀ : List ℕ) (n : ℕ) :
    ProbComp.eval (gameOn (fun _ _ _ _ => true)
      (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
      (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
      (zeroSecretBitAdversary F d₀) false n) = PMF.pure false := by
  simp only [gameOn, zeroSecretBitAdversary, ite_true, pmf_norm]
  rw [← PMF.bind_const _ (PMF.pure false)]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  supp_cases hkeys [thresholdElGamalKeyGenProb, thresholdKeyGenWord] with ⟨_, ⟨coeffs, _, rfl⟩, rfl⟩
  simp only [thresholdElGamalEncryptProb, extractJointKeyWord_encAdversaryView, pmf_norm,
    encCiphertext_apply, encProd_apply, dropDelimited_delimit_append]
  rw [← PMF.bind_const _ (PMF.pure false)]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun β _ => ?_
  simp only [dealKeySharesWord, PrimeOrderGroupFamily.encodeElGamalPublicKey_eq_encode,
    PrimeOrderGroupFamily.encodeBit_eq_encode_bitElement,
    PrimeOrderGroupFamily.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
    ElGamal.encrypt, encBits_apply, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : (coeffs.headD 0 : ZMod (F.order d₀)) • F.generator d₀ = 0
  · rw [h0, smul_zero, zero_add, beq_false_of_ne fun he =>
      Bool.false_ne_true (F.bitElement_injective d₀ (F.encode_injective d₀ he)), Bool.and_false]
  · rw [beq_false_of_ne ((F.encode_injective d₀).ne h0), Bool.false_and]

/-- On challenge bit `true` when `1 ≤ params₀.threshold`, `zeroSecretBitAdversary` detects whether
the sampled secret scalar `a` vanishes modulo `F.order d₀`. -/
private theorem eval_game_zeroSecret_true (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (params₀ : ThresholdParams) (corrupt₀ : List ℕ) (ht1 : 1 ≤ params₀.threshold) (n : ℕ) :
    ProbComp.eval (gameOn (fun _ _ _ _ => true)
      (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
      (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
      (zeroSecretBitAdversary F d₀) true n) =
      (ProbComp.eval (F.sampleExp n d₀)).bind fun a =>
        PMF.pure (decide ((a : ZMod (F.order d₀)) = 0)) := by
  let m := params₀.threshold - 1
  have hm : params₀.threshold = m + 1 := (Nat.sub_add_cancel ht1).symm
  simp only [gameOn, thresholdElGamalKeyGenProb, thresholdKeyGenWord, hm,
    thresholdElGamalEncryptProb, zeroSecretBitAdversary, pmf_norm, ProbComp.eval_replicate_iid,
    extractJointKeyWord_encAdversaryView, encCiphertext_apply, encProd_apply]
  conv_lhs => enter [1]; rw [PMF.iid]
  simp only [pmf_norm, PMF.bind_map, Function.comp_def, dealKeySharesWord, List.ofFn_succ,
    List.headD_cons, Fin.cons_zero, PrimeOrderGroupFamily.encodeElGamalPublicKey_eq_encode,
    PrimeOrderGroupFamily.encodeBit_eq_encode_bitElement,
    PrimeOrderGroupFamily.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
    ElGamal.encrypt]
  congr 1; funext a₀
  by_cases hz : (a₀ : ZMod (F.order d₀)) = 0
  · simp only [hz, zero_smul, smul_zero, zero_add, beq_self_eq_true, Bool.true_and,
      encBits_apply, dropDelimited_delimit_append, ite_true, decide_true, pmf_norm, PMF.bind_const]
  · have hne : (F.encode d₀ ((a₀ : ZMod (F.order d₀)) • F.generator d₀) == F.encode d₀ 0) = false :=
      beq_false_of_ne ((F.encode_injective d₀).ne (smul_ne_zero hz (F.generator_ne_zero d₀)))
    simp only [hne, Bool.false_and, ite_true, hz, decide_false, pmf_norm, PMF.bind_const]

/-- When `params₀.threshold = 0`, `zeroSecretBitAdversary` achieves distinguishing advantage `1` at
every security parameter `n` because the shared key is always `0 • g = 0`. -/
private theorem advantage_zeroSecret_threshold_zero_eq_one (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (params₀ : ThresholdParams) (corrupt₀ : List ℕ) (ht0 : params₀.threshold = 0) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (gameOn (fun _ _ _ _ => true)
        (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
        (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
        (zeroSecretBitAdversary F d₀) false n))
      (ProbComp.eval (gameOn (fun _ _ _ _ => true)
        (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
        (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
        (zeroSecretBitAdversary F d₀) true n)) = 1 := by
  have hgf :
      ProbComp.eval (gameOn (fun _ _ _ _ => true)
        (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
        (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
        (zeroSecretBitAdversary F d₀) false n) = PMF.pure false :=
    eval_game_zeroSecret_false F d₀ params₀ corrupt₀ n
  have ht :
      ProbComp.eval (gameOn (fun _ _ _ _ => true)
        (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
        (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
        (zeroSecretBitAdversary F d₀) true n) = PMF.pure true := by
    simp only [gameOn, thresholdElGamalKeyGenProb, thresholdKeyGenWord, ht0,
      OracleComp.replicate_zero, thresholdElGamalEncryptProb, zeroSecretBitAdversary,
      dealKeySharesWord, ite_true, List.headD_nil,
      Nat.cast_zero, zero_smul, PrimeOrderGroupFamily.encodeElGamalPublicKey_eq_encode,
      PrimeOrderGroupFamily.encodeBit_eq_encode_bitElement,
      PrimeOrderGroupFamily.encodeElGamalEncrypt_encode, PrimeOrderGroupFamily.elGamalEncrypt,
      ElGamal.encrypt, extractJointKeyWord_encAdversaryView, encCiphertext_apply,
      encProd_apply, encBits_apply, dropDelimited_delimit_append, smul_zero, zero_add,
      beq_self_eq_true, Bool.true_and, pmf_norm, PMF.bind_const]
  rw [hgf, ht, Game.advantage_comm, Game.advantage_pure_false]
  simp [Game.succProbability]

/-- `zeroSecretBitAdversary` detects a vanishing secret scalar with advantage at least
`(F.order d₀ : ℝ≥0)⁻¹ - 1 / 2 ^ n` for every `params₀` (achieving advantage `1` when
`params₀.threshold = 0`). -/
theorem inv_order_le_advantage_zeroSecret_add (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (params₀ : ThresholdParams) (corrupt₀ : List ℕ) (n : ℕ) :
    (F.order d₀ : ℝ≥0)⁻¹ ≤
      Game.advantage
        (ProbComp.eval (gameOn (fun _ _ _ _ => true)
          (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
          (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
          (zeroSecretBitAdversary F d₀) false n))
        (ProbComp.eval (gameOn (fun _ _ _ _ => true)
          (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
          (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀))
          (zeroSecretBitAdversary F d₀) true n)) + (1 : ℝ≥0) / 2 ^ n := by
  rcases Nat.eq_zero_or_pos params₀.threshold with ht0 | ht1
  · rw [advantage_zeroSecret_threshold_zero_eq_one F d₀ params₀ corrupt₀ ht0 n]
    have h1 : (1 : ℝ≥0) ≤ F.order d₀ := by exact_mod_cast (F.prime_order d₀).one_lt.le
    exact (inv_le_one_of_one_le₀ h1).trans le_self_add
  · let idealZ : Game := (PMF.uniformOfFintype (ZMod (F.order d₀))).bind fun a =>
      PMF.pure (decide (a = 0))
    have hideal : Game.advantage (PMF.pure false) idealZ = (F.order d₀ : ℝ≥0)⁻¹ := by
      have h0 := PMF.uniformOfFintype_bind_decide_eq_apply_true (0 : ZMod (F.order d₀))
      rw [ZMod.card] at h0
      rw [Game.advantage_comm, Game.advantage_pure_false, Game.succProbability, ← ENNReal.coe_inj,
        ENNReal.coe_toNNReal (idealZ.apply_ne_top _),
        ENNReal.coe_inv (Nat.cast_ne_zero.mpr (F.prime_order d₀).ne_zero),
        ENNReal.coe_natCast, ← h0]
      exact congrArg (fun f => (PMF.uniformOfFintype (ZMod (F.order d₀))).bind f true)
        (funext fun x => by simp [eq_comm])
    rw [← hideal, ← eval_game_zeroSecret_false F d₀ params₀ corrupt₀ n]
    refine (Game.advantage_triangle _ _ idealZ).trans (add_le_add le_rfl ?_)
    rw [eval_game_zeroSecret_true F d₀ params₀ corrupt₀ ht1 n]
    exact F.advantage_bind_sampleExp_le n d₀ fun a => PMF.pure (decide (a = 0))

/-- **Unconditional fixed-group non-vacuity**: for every prime-order group family `F`, every fixed
group description `d₀`, and any constant `(params₀, corrupt₀)` (even `corrupt₀ = []` or
`params₀.threshold = 0`), static-corruption threshold ElGamal fails `Encryption.INDCPA`
unconditionally because the secret key is `0` modulo `F.order d₀` with probability `1` (when
`params₀.threshold = 0`) or `≈ 1 / F.order d₀` (when `1 ≤ params₀.threshold`). -/
theorem not_thresholdINDCPA_const (F : PrimeOrderGroupFamily) (d₀ : F.Desc)
    (params₀ : ThresholdParams) (corrupt₀ : List ℕ) :
    ¬ Encryption.INDCPA
      (thresholdElGamalKeyGenProb F (fun _ => d₀) (fun _ => params₀) (fun _ => corrupt₀))
      (thresholdElGamalEncryptProb F F.encodeBit (fun _ => d₀)) := by
  intro hsec
  have hneg := hsec (zeroSecretBitAdversary F d₀) (isPPT_zeroSecretBitAdversary F d₀)
  have hpow : Negligible fun n => (1 : ℝ≥0) / 2 ^ n := by simpa using negligible_inv_two_pow
  have hconst : Negligible fun _ : ℕ => (F.order d₀ : ℝ≥0)⁻¹ := by
    negligible using fun n =>
      inv_order_le_advantage_zeroSecret_add F d₀ params₀ corrupt₀ n
  exact not_negligible_const (inv_ne_zero (Nat.cast_ne_zero.mpr (F.prime_order d₀).ne_zero))
    hconst

end Cslib.Crypto.ThresholdElGamal
