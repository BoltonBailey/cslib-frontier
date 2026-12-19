/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BGWBroadcastEnc.BDHE
public import CslibFrontier.Crypto.Computational.BBGHIBE.Scheme
public import CslibFrontier.Crypto.Computational.Encryption.IdentityBased
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.Lipschitz
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Ring

/-!
# Certified selective-ID reduction for word-level BBG '05 HIBE to `DecisionBDHEHard`

This module defines the word-level selective-ID IND-sID-CPA experiment
(`bbgWordSelectiveExperiment`, `BBGWordSelectiveSecure`) for the Boneh–Boyen–Goh (`BBG '05`)
constant-size-ciphertext HIBE scheme (`CslibFrontier.Crypto.Computational.BBGHIBE.Scheme`),
constructs the explicit word-level selective-ID-to-`BGWBroadcastEnc.DecisionBDHEHard` reduction
(`bbgWordSelectiveToBDHE`) with a uniform strict-PPT certificate (`isPPT_bbgWordSelectiveToBDHE`),
and derives the intermediate selective-ID security step
`bbgWordHIBE_selective_of_decisionBDHEHard` under the novel asymmetric assumption
`BGWBroadcastEnc.DecisionBDHEHard` (not the cited [BonehBoyenGoh2005] symmetric `ℓ`-BDHE or
adaptive-ID theorem; supersedes the earlier fixed-group exact-`PMF` stand-in, with remaining gaps
tracked in `#5293` and `#5739`).

## Scope and deviations from [BonehBoyenGoh2005]

* This module establishes an intermediate selective-ID IND-sID-CPA step under the library-novel
  asymmetric assumption `BGWBroadcastEnc.DecisionBDHEHard`
  (`CslibFrontier.Crypto.Computational.BGWBroadcastEnc.BDHE`) over a Type-3 `PairingGroupFamily`
  `G₀ × G₁ → GT`; it is **not** the cited [BonehBoyenGoh2005] theorem (which uses symmetric
  `ℓ`-BDHE). Full adaptive-ID security and symmetric-pairing reduction remain open under `#5293`
  and `#5739`.
* Exponents are sampled by `PrimeOrderGroupFamily.sampleExp` (within statistical distance
  `1 / 2 ^ n` of uniform in `ZMod q`), yielding a negligible additive slack
  `(6 + 2 * depth n + 2 * (Q₁ n + Q₂ n)) / 2 ^ n` per challenge bit.
* Identities are canonical `encList encNat` words of length `≤ depth n` with every component in
  `{1, …, q - 1}` (`decodeValidBBGID`), and messages are words admitted by a polynomial-time
  `G_T` membership test `isElemT` that accepts only encoded `G_T` elements.
* The key oracle is memoryless (`Unit × List Bool → ProbComp (List Bool)`), rejecting prefix
  queries (`ids <+: targetID`) and malformed identity words directly by returning `[]`.

## Main definitions

* `Cslib.Crypto.BBGHIBE.bbgWordRealKeyOracle`, `Cslib.Crypto.BBGHIBE.bbgWordSelectiveExperiment`,
  `Cslib.Crypto.BBGHIBE.BBGWordSelectiveSecure`: word-level selective-ID IND-sID-CPA experiment
  and asymptotic security predicate over `Encryption.SelectiveIBEAdversaryOf (List Bool)`.
* `Cslib.Crypto.BBGHIBE.bbgWordSelectiveToBDHE`: explicit word-level selective-ID to
  `BGWBroadcastEnc.DecisionBDHEHard` distinguisher reduction.

## Main results

* `Cslib.Crypto.BBGHIBE.bbgWordMPKOfTyped_length_le`,
  `Cslib.Crypto.BBGHIBE.bbgWordCT_length_le`: encoded MPK and ciphertext length bounds.
* `Cslib.Crypto.BBGHIBE.isPPT_bbgWordSelectiveToBDHE`: uniform strict-PPT efficiency certificate
  for `bbgWordSelectiveToBDHE` from the adversary's `SelectiveIBEAdversaryOf.IsPPT` certificate.
* `Cslib.Crypto.BBGHIBE.bdheRandomGame_bbgWordSelectiveToBDHE_false_eq_true`: exact random-world
  challenge-bit independence for `bbgWordSelectiveToBDHE`.
* `Cslib.Crypto.BBGHIBE.advantage_bbgWord_bdheReal_le`,
  `Cslib.Crypto.BBGHIBE.exists_advantage_bbgWordHIBE_le`: pointwise and polynomial concrete
  selective-ID reduction bounds.
* `Cslib.Crypto.BBGHIBE.bbgWordHIBE_selective_of_decisionBDHEHard`: intermediate selective-ID
  IND-sID-CPA security step applying novel asymmetric `BGWBroadcastEnc.DecisionBDHEHard` through
  `isPPT_bbgWordSelectiveToBDHE`.

## References

* [D. Boneh, X. Boyen, and E.-J. Goh, *Hierarchical Identity Based Encryption with Constant Size
  Ciphertext*][BonehBoyenGoh2005], EUROCRYPT 2005, LNCS 3494, pp. 440–456.
-/

public section

namespace Cslib.Crypto.BBGHIBE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal Encryption BGWBroadcastEnc

attribute [local fun_prop] PairingGroupFamily.computableInPolyTime_pairEncoded

/-! ### Private identity-index and prefix poly-time helpers -/

/-- First index `j` where `ids` and `target` differ (in unary; equals `ids.length` if none). -/
private def firstDiffIdxNat (ids target : List ℕ) : ℕ :=
  (List.range ids.length).findIdx fun i => decide (ids.getD i 0 ≠ target.getD i 0)

private theorem firstDiffIdxNat_spec {ids target : List ℕ} (hpos : ∀ x ∈ ids, 0 < x)
    (hnp : ¬ (ids <+: target)) :
    firstDiffIdxNat ids target < ids.length ∧
      ids.getD (firstDiffIdxNat ids target) 0 ≠ target.getD (firstDiffIdxNat ids target) 0 := by
  set p : ℕ → Bool := fun i => decide (ids.getD i 0 ≠ target.getD i 0)
  have hex : ∃ i ∈ List.range ids.length, p i = true := by
    by_contra hall
    have heq (i : ℕ) (hi : i < ids.length) : ids.getD i 0 = target.getD i 0 := by
      have hp : p i ≠ true := fun h => hall ⟨i, List.mem_range.mpr hi, h⟩
      simpa [p] using hp
    by_cases hlen : ids.length ≤ target.length
    · refine hnp ⟨target.drop ids.length, List.ext_getElem (by simp [hlen]) fun i hi _ => ?_⟩
      by_cases h : i < ids.length
      · simpa [List.getElem_append_left h, List.getD_eq_getElem?_getD, h,
          lt_of_lt_of_le h hlen] using heq i h
      · simp [List.getElem_append_right (Nat.le_of_not_lt h),
          Nat.add_sub_cancel' (Nat.le_of_not_lt h)]
    · have htlt : target.length < ids.length := Nat.lt_of_not_le hlen
      have hz := heq target.length htlt
      simp only [List.getD_eq_getElem?_getD, htlt, getElem?_pos, Option.getD_some,
        List.getElem?_eq_none le_rfl, Option.getD_none] at hz
      exact Nat.ne_of_gt (hpos ids[target.length] (List.getElem_mem htlt)) hz
  have hlt : (List.range ids.length).findIdx p < (List.range ids.length).length :=
    List.findIdx_lt_length.mpr hex
  have hsat := List.findIdx_getElem (xs := List.range ids.length) (p := p) (w := hlt)
  simp only [List.length_range, List.getElem_range] at hlt hsat
  exact ⟨hlt, by simpa [firstDiffIdxNat, p] using hsat⟩

@[local fun_prop]
private theorem computableInPolyTime_firstDiffIdxNat {γ : Type} {encIn : γ ↪ List Bool}
    {ids target : γ → List ℕ} (hi : ComputableInPolyTime ids encIn (encList encNat))
    (ht : ComputableInPolyTime target encIn (encList encNat)) :
    ComputableInPolyTime (fun a => firstDiffIdxNat (ids a) (target a)) encIn encUnary := by
  have hrange :
      ComputableInPolyTime (fun a => List.range (ids a).length) encIn (encList encUnary) :=
    ComputableInPolyTime.range.comp (by fun_prop)
  have hpred : ComputableInPolyTime
      (fun p : γ × ℕ => decide ((ids p.1).getD p.2 0 ≠ (target p.1).getD p.2 0))
      (encProd encIn encUnary) encBool := by
    have _ : ComputableInPolyTime (fun p : γ × ℕ => (ids p.1).getD p.2 0)
        (encProd encIn encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (hi.comp (by fun_prop)) (by fun_prop) 0
    have _ : ComputableInPolyTime (fun p : γ × ℕ => (target p.1).getD p.2 0)
        (encProd encIn encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (ht.comp (by fun_prop)) (by fun_prop) 0
    realize_ppt
  exact ComputableInPolyTime.findIdxWithInput hrange hpred

@[local fun_prop]
private theorem computableInPolyTime_isPrefixOf_nat {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → List ℕ} (ha : ComputableInPolyTime a encIn (encList encNat))
    (hb : ComputableInPolyTime b encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (a x).isPrefixOf (b x)) encIn encBool := by
  have h : (fun x => (a x).isPrefixOf (b x)) = fun x => (b x).take (a x).length == a x :=
    funext fun x => by
      rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take, beq_iff_eq, eq_comm]
  rw [h]
  exact (ComputableInPolyTime.listTakeWithInput hb (by fun_prop)).beq ha

/-! ### Selective-ID experiment and word-level reduction -/

section Reduction

variable (P : PairingGroupFamily)

/-- Memoryless real word-level key-extraction oracle for BBG '05 selective-ID security: answers
every canonical valid identity `ids` that is not a prefix of `targetID` with `encBBGWordSK` of a
freshly randomized secret key, and returns `[]` otherwise. -/
@[expose] noncomputable def bbgWordRealKeyOracle (n : ℕ) (msk : BBGWordMSK P)
    (targetID : List ℕ) (req : Unit × List Bool) : ProbComp (List Bool) :=
  (decodeValidBBGID (P.G₀.order msk.desc) msk.hNats.length req.2).elim (pure []) fun ids =>
    if !ids.isPrefixOf targetID then
      (fun r => encBBGWordSK (bbgWordSecretKey P msk ids r)) <$> P.G₀.sampleExp n msk.desc
    else pure []

/-- Word-level selective-ID IND-sID-CPA experiment for BBG '05 over
`Encryption.SelectiveIBEAdversaryOf (List Bool)`: the adversary commits to `targetWord` before
setup, interacts with `bbgWordRealKeyOracle` before and after receiving the challenge ciphertext
for `m_bit`, and rejects (`false`) on invalid target identities or messages failing `isElemT`. -/
@[expose] noncomputable def bbgWordSelectiveExperiment (depth : ℕ → ℕ)
    (gen : ℕ → ProbComp P.G₀.Desc) (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp Bool := do
  let (targetWord, st₀) ← A.target n
  let (mpk, msk) ← bbgWordSetup P depth gen n
  (decodeValidBBGID (P.G₀.order mpk.desc) (depth n) targetWord).elim (return false)
    fun targetID => do
      let oracle := bbgWordRealKeyOracle P n msk targetID
      let out₁ ← (A.choose n st₀ (encBBGWordMPK P mpk)).run oracle
      if isElemT (mpk.desc, out₁.msg₀) && isElemT (mpk.desc, out₁.msg₁) then do
        let ct ← bbgWordEncrypt P n mpk targetID (if bit then out₁.msg₁ else out₁.msg₀)
        (A.guess n out₁.state (encBBGWordCT ct)).run oracle
      else return false

/-- Asymptotic word-level selective-ID IND-sID-CPA security of BBG '05 HIBE against uniform
strict (oracle) PPT selective adversaries (`Encryption.SelectiveIBEAdversaryOf.IsPPT encBits`). -/
@[expose] def BBGWordSelectiveSecure (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc)
    (isElemT : P.G₀.Desc × List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A false n))
    (fun A n => ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A true n))
    (Encryption.SelectiveIBEAdversaryOf.IsPPT encBits)

/-- Simulator context carried by the word-level selective-ID reduction. -/
private structure BBGSimCaller where
  secParam : ℕ
  groupParameters : P.G₀.Desc
  depthVal : ℕ
  g₁Powers : List (List Bool)
  mpk : BBGWordMPK P
  β' : ℕ
  δ' : ℕ
  γ : List ℕ
  targetID : List ℕ

private enc_structure encBBGSimCaller (P : PairingGroupFamily) : BBGSimCaller P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  depthVal : encUnary,
  g₁Powers : (encList encBits),
  mpk : (encBBGWordMPK P),
  β' : encNat,
  δ' : encNat,
  γ : (encList encNat),
  targetID : (encList encNat)

/-- Simulated word-level master public key from `(g₁Powers, g₂Powers)` and `(β', δ', γ)`. -/
private noncomputable def bbgSimMPKWord (d : P.G₀.Desc) (ℓ : ℕ)
    (g₁Powers g₂Powers : List (List Bool)) (β' δ' : ℕ) (γ targetID : List ℕ) :
    BBGWordMPK P :=
  let zero₀ := P.G₀.encode d 0
  let zero₁ := P.G₁.toFamily.encode d 0
  let g₀ := P.G₀.encode d (P.G₀.generator d)
  let g₁ := P.G₁.toFamily.encode d (P.G₁.toFamily.generator d)
  let sum₀ := P.G₀.cappedAddFold (P.G₀.elemLenBound d) d zero₀
    ((List.range ℓ).map fun i =>
      P.G₀.smul (d, targetID.getD i 0, g₁Powers.getD (ℓ - i) []))
  let sum₁ := P.G₁.toFamily.cappedAddFold (P.G₁.toFamily.elemLenBound d) d zero₁
    ((List.range ℓ).map fun i =>
      P.G₁.toFamily.smul (d, targetID.getD i 0, g₂Powers.getD (ℓ - i) []))
  { desc := d
    u₁ := g₂Powers.getD 1 []
    g₂ := P.G₀.add (d, g₁Powers.getD ℓ [], P.G₀.smul (d, β', g₀))
    h₀Zero := P.G₀.wordSub d (P.G₀.smul (d, δ', g₀)) sum₀
    hsZero := (List.range ℓ).map fun i =>
      P.G₀.add (d, P.G₀.smul (d, γ.getD i 0, g₀), g₁Powers.getD (ℓ - i) [])
    h₀One := P.G₁.toFamily.wordSub d (P.G₁.toFamily.smul (d, δ', g₁)) sum₁
    hsOne := (List.range ℓ).map fun i =>
      P.G₁.toFamily.add (d, P.G₁.toFamily.smul (d, γ.getD i 0, g₁),
        g₂Powers.getD (ℓ - i) []) }

/-- Simulated word-level challenge ciphertext from `caller` and `(hWord, candWord, m)`. -/
private def bbgSimCTWord (c : BBGSimCaller P) (hWord candWord m : List Bool) : BBGWordCT :=
  let d := c.groupParameters
  let q := P.G₀.order d
  let C := (c.δ' + PrimeOrderGroupFamily.dotProductNat q c.targetID c.γ) % q
  { c₀ := hWord
    c₁ := P.G₁.toFamily.smul (d, C, hWord)
    c₂ := P.GT.toFamily.add (d,
      P.GT.toFamily.add (d, candWord,
        P.GT.toFamily.smul (d, c.β',
          P.pairEncoded (d, c.g₁Powers.getD 1 [], hWord))), m) }

/-- Modular inverse of the first differing coordinate between `ids` and `targetID` modulo `q`. -/
private def bbgFirstDiffInv (q : ℕ) (ids targetID : List ℕ) : ℕ :=
  let j := firstDiffIdxNat ids targetID
  PrimeOrderGroupFamily.invModNat q
    (PrimeOrderGroupFamily.subModNat q (ids.getD j 0) (targetID.getD j 0))

/-- Simulated word-level secret key for a non-prefix identity `ids` with randomness `r'`. -/
private noncomputable def bbgSimKeyWord (c : BBGSimCaller P) (ids : List ℕ) (r' : ℕ) :
    BBGWordSK :=
  let d := c.groupParameters
  let q := P.G₀.order d
  let ℓ := c.depthVal
  let zero₀ := P.G₀.encode d 0
  let g₀ := P.G₀.encode d (P.G₀.generator d)
  let cap₀ := P.G₀.elemLenBound d
  let j := firstDiffIdxNat ids c.targetID
  let inv := bbgFirstDiffInv q ids c.targetID
  let C := (c.δ' + PrimeOrderGroupFamily.dotProductNat q ids c.γ) % q
  let yj := c.g₁Powers.getD (j + 1) []
  let hash₀ := P.G₀.cappedAddFold cap₀ d c.mpk.h₀Zero
    ((List.range ids.length).map fun i =>
      P.G₀.smul (d, ids.getD i 0, c.mpk.hsZero.getD i zero₀))
  let cross := P.G₀.cappedAddFold cap₀ d zero₀
    ((List.range ℓ).map fun i =>
      if i = j then zero₀
      else P.G₀.smul (d,
        (inv * PrimeOrderGroupFamily.subModNat q (ids.getD i 0) (c.targetID.getD i 0)) % q,
        c.g₁Powers.getD (ℓ - i + j + 1) []))
  let t₁ := P.G₀.smul (d, c.β', c.g₁Powers.getD 1 [])
  let t₂ := P.G₀.smul (d, r', hash₀)
  let t₃ := P.G₀.smul (d, (inv * C) % q, yj)
  { a₀ := P.G₀.wordSub d (P.G₀.wordSub d (P.G₀.add (d, t₁, t₂)) t₃) cross
    a₁ := P.G₀.wordSub d (P.G₀.smul (d, r', g₀)) (P.G₀.smul (d, inv, yj))
    bs := (List.range (ℓ - ids.length)).map fun m =>
      let k := ids.length + m
      let hTerm := P.G₀.smul (d, r', c.mpk.hsZero.getD k zero₀)
      let gTerm := P.G₀.smul (d, (inv * c.γ.getD k 0) % q, yj)
      let pTerm := P.G₀.smul (d, inv, c.g₁Powers.getD (ℓ - k + j + 1) [])
      P.G₀.wordSub d (P.G₀.wordSub d hTerm gTerm) pTerm }

/-- Memoryless simulated word-level key-extraction oracle used by `bbgWordSelectiveToBDHE`. -/
private noncomputable def bbgSimKeyOracleWord (c : BBGSimCaller P)
    (req : Unit × List Bool) : ProbComp (List Bool) :=
  (decodeValidBBGID (P.G₀.order c.groupParameters) c.depthVal req.2).elim (pure []) fun ids =>
    if !ids.isPrefixOf c.targetID then
      (fun r' => encBBGWordSK (bbgSimKeyWord P c ids r')) <$>
        P.G₀.sampleExp c.secParam c.groupParameters
    else pure []

/-- Post-sampling body of `bbgWordSelectiveToBDHE`, factored to keep the PPT certificate modular. -/
private noncomputable def bbgSimBody (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool)
    (caller : BBGSimCaller P) (st₀ hWord candWord : List Bool) : ProbComp Bool := do
  let oracle := bbgSimKeyOracleWord P caller
  let out₁ ← (A.choose caller.secParam st₀ (encBBGWordMPK P caller.mpk)).run oracle
  if isElemT (caller.groupParameters, out₁.msg₀) &&
      isElemT (caller.groupParameters, out₁.msg₁) then do
    let ct := bbgSimCTWord P caller hWord candWord (if bit then out₁.msg₁ else out₁.msg₀)
    (A.guess caller.secParam out₁.state (encBBGWordCT ct)).run oracle
  else return false

/-- Sampling and simulation phase of `bbgWordSelectiveToBDHE` once `targetID` is decoded. -/
private noncomputable def bbgSimSample (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool)
    (n : ℕ) (inp : BGWBroadcastEnc.BDHEInput P) (st₀ : List Bool) (targetID : List ℕ) :
    ProbComp Bool := do
  let ℓ := inp.g₂Powers.length - 1
  let β' ← P.G₀.sampleExp n inp.desc
  let δ' ← P.G₀.sampleExp n inp.desc
  let γ ← OracleComp.replicate ℓ (P.G₀.sampleExp n inp.desc)
  bbgSimBody P isElemT A bit
    ⟨n, inp.desc, ℓ, inp.g₁Powers,
      bbgSimMPKWord P inp.desc ℓ inp.g₁Powers inp.g₂Powers β' δ' γ targetID,
      β', δ', γ, targetID⟩
    st₀ inp.hWord inp.candWord

/-- Explicit word-level selective-ID-to-`BGWBroadcastEnc.DecisionBDHEHard` distinguisher reduction
for BBG '05 (challenge bit `bit`). -/
noncomputable def bbgWordSelectiveToBDHE (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) :
    BGWBroadcastEnc.BDHEAdversary P :=
  fun n inp =>
    let ℓ := inp.g₂Powers.length - 1
    if ℓ = 0 then return false
    else do
      let t ← A.target n
      (decodeValidBBGID (P.G₀.order inp.desc) ℓ t.1).elim (return false) fun targetID =>
        bbgSimSample P isElemT A bit n inp t.2 targetID

/-! #### Uniform strict-PPT certification of `bbgWordSelectiveToBDHE` -/

private theorem computableInPolyTime_bbgSimTerms (F : PrimeOrderGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {y : α → List (List Bool)} {ℓ : α → ℕ} {tgt : α → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hy : ComputableInPolyTime y encIn (encList encBits))
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (htgt : ComputableInPolyTime tgt encIn (encList encNat)) :
    ComputableInPolyTime
      (fun a => (List.range (ℓ a)).map fun i =>
        F.smul (d a, (tgt a).getD i 0, (y a).getD (ℓ a - i) []))
      encIn (encList encBits) :=
  ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hℓ) (by realize_ppt)

private theorem computableInPolyTime_bbgSimHsList (F : PrimeOrderGroupFamily)
    {α : Type} {encIn : α ↪ List Bool}
    {d : α → F.Desc} {y : α → List (List Bool)} {ℓ : α → ℕ} {γ : α → List ℕ}
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hy : ComputableInPolyTime y encIn (encList encBits))
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hγ : ComputableInPolyTime γ encIn (encList encNat)) :
    ComputableInPolyTime
      (fun a => (List.range (ℓ a)).map fun i =>
        F.add (d a, F.smul (d a, (γ a).getD i 0, F.encode (d a) (F.generator (d a))),
          (y a).getD (ℓ a - i) []))
      encIn (encList encBits) :=
  ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hℓ) (by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_bbgSimMPKWord {α : Type} {encIn : α ↪ List Bool}
    {d : α → P.G₀.Desc} {ℓ : α → ℕ} {g₁P g₂P : α → List (List Bool)} {β' δ' : α → ℕ}
    {γ tgt : α → List ℕ}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hg₁ : ComputableInPolyTime g₁P encIn (encList encBits))
    (hg₂ : ComputableInPolyTime g₂P encIn (encList encBits))
    (hβ : ComputableInPolyTime β' encIn encNat)
    (hδ : ComputableInPolyTime δ' encIn encNat)
    (hγ : ComputableInPolyTime γ encIn (encList encNat))
    (htgt : ComputableInPolyTime tgt encIn (encList encNat)) :
    ComputableInPolyTime
      (fun a => bbgSimMPKWord P (d a) (ℓ a) (g₁P a) (g₂P a) (β' a) (δ' a) (γ a) (tgt a))
      encIn (encBBGWordMPK P) := by
  have _ := computableInPolyTime_bbgSimTerms P.G₀ hd hg₁ hℓ htgt
  have _ := computableInPolyTime_bbgSimTerms P.G₁.toFamily hd hg₂ hℓ htgt
  have _ := computableInPolyTime_bbgSimHsList P.G₀ hd hg₁ hℓ hγ
  have _ := computableInPolyTime_bbgSimHsList P.G₁.toFamily hd hg₂ hℓ hγ
  realize_ppt [bbgSimMPKWord]

@[local fun_prop]
private theorem computableInPolyTime_bbgSimCTWord {α : Type} {encIn : α ↪ List Bool}
    {c : α → BBGSimCaller P} {hW cand m : α → List Bool}
    (hc : ComputableInPolyTime c encIn (encBBGSimCaller P))
    (hh : ComputableInPolyTime hW encIn encBits)
    (hcand : ComputableInPolyTime cand encIn encBits)
    (hm : ComputableInPolyTime m encIn encBits) :
    ComputableInPolyTime (fun a => bbgSimCTWord P (c a) (hW a) (cand a) (m a))
      encIn encBBGWordCT := by
  realize_ppt [bbgSimCTWord]

@[local fun_prop]
private theorem computableInPolyTime_bbgFirstDiffInv {α : Type} {encIn : α ↪ List Bool}
    {d : α → P.G₀.Desc} {ids tgt : α → List ℕ}
    (hd : ComputableInPolyTime d encIn P.G₀.encDesc)
    (hids : ComputableInPolyTime ids encIn (encList encNat))
    (htgt : ComputableInPolyTime tgt encIn (encList encNat)) :
    ComputableInPolyTime (fun a => bbgFirstDiffInv (P.G₀.order (d a)) (ids a) (tgt a))
      encIn encNat :=
  P.G₀.computableInPolyTime_invModNat hd (by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_bbgSimKeyWord {α : Type} {encIn : α ↪ List Bool}
    {c : α → BBGSimCaller P} {ids : α → List ℕ} {r' : α → ℕ}
    (hc : ComputableInPolyTime c encIn (encBBGSimCaller P))
    (hids : ComputableInPolyTime ids encIn (encList encNat))
    (hr' : ComputableInPolyTime r' encIn encNat) :
    ComputableInPolyTime (fun a => bbgSimKeyWord P (c a) (ids a) (r' a)) encIn encBBGWordSK := by
  have hhash : ComputableInPolyTime
      (fun a => (List.range (ids a).length).map fun i =>
        P.G₀.smul ((c a).groupParameters, (ids a).getD i 0,
          (c a).mpk.hsZero.getD i (P.G₀.encode (c a).groupParameters 0)))
      encIn (encList encBits) :=
    ComputableInPolyTime.mapWithInput (by realize_ppt)
      (by
        have _ := ComputableInPolyTime.listGetD_dyn (encIn := encProd encIn encUnary)
          (list := fun p : α × ℕ => (c p.1).mpk.hsZero) (index := fun p => p.2)
          (fallback := fun p => P.G₀.encode (c p.1).groupParameters 0)
          (by fun_prop) (by fun_prop) (by fun_prop)
        realize_ppt)
  have hcross : ComputableInPolyTime
      (fun a =>
        let d := (c a).groupParameters
        let q := P.G₀.order d
        let j := firstDiffIdxNat (ids a) (c a).targetID
        let inv := bbgFirstDiffInv q (ids a) (c a).targetID
        (List.range (c a).depthVal).map fun i =>
          if i = j then P.G₀.encode d 0
          else P.G₀.smul (d,
            (inv * PrimeOrderGroupFamily.subModNat q ((ids a).getD i 0)
              ((c a).targetID.getD i 0)) % q,
            (c a).g₁Powers.getD ((c a).depthVal - i + j + 1) []))
      encIn (encList encBits) :=
    ComputableInPolyTime.mapWithInput (by realize_ppt) (by realize_ppt)
  have hbs : ComputableInPolyTime
      (fun a =>
        let d := (c a).groupParameters
        let q := P.G₀.order d
        let ℓ := (c a).depthVal
        let zero₀ := P.G₀.encode d 0
        let j := firstDiffIdxNat (ids a) (c a).targetID
        let inv := bbgFirstDiffInv q (ids a) (c a).targetID
        let yj := (c a).g₁Powers.getD (j + 1) []
        (List.range (ℓ - (ids a).length)).map fun m =>
          let k := (ids a).length + m
          P.G₀.wordSub d (P.G₀.wordSub d
            (P.G₀.smul (d, r' a, (c a).mpk.hsZero.getD k zero₀))
            (P.G₀.smul (d, (inv * (c a).γ.getD k 0) % q, yj)))
            (P.G₀.smul (d, inv, (c a).g₁Powers.getD (ℓ - k + j + 1) [])))
      encIn (encList encBits) :=
    ComputableInPolyTime.mapWithInput (by realize_ppt)
      (by
        have _ := ComputableInPolyTime.listGetD_dyn (encIn := encProd encIn encUnary)
          (list := fun p : α × ℕ => (c p.1).mpk.hsZero)
          (index := fun p => (ids p.1).length + p.2)
          (fallback := fun p => P.G₀.encode (c p.1).groupParameters 0)
          (by fun_prop) (by realize_ppt) (by fun_prop)
        realize_ppt)
  refine encBBGWordSK_mk_polyTime ?_ ?_ hbs
  · realize_ppt
  · realize_ppt

private theorem isPPTOn_bbgSimKeyOracleWord :
    IsPPTOn (encProd (encBBGSimCaller P) (encProd encUnit encBits)) encBits
      (fun p => bbgSimKeyOracleWord P p.1 p.2) := by
  set E := encProd (encBBGSimCaller P) (encProd encUnit encBits)
  have hdec : ComputableInPolyTime
      (fun p : BBGSimCaller P × Unit × List Bool =>
        decodeValidBBGID (P.G₀.order p.1.groupParameters) p.1.depthVal p.2.2)
      E (encSilentOption (encList encNat)) := by fun_prop
  have hcond : ComputableInPolyTime
      (fun p : (BBGSimCaller P × Unit × List Bool) × List ℕ =>
        !p.2.isPrefixOf p.1.1.targetID)
      (encProd E (encList encNat)) encBool := by realize_ppt
  have hsamp : IsPPTOn (encProd E (encList encNat)) encNat
      (fun p : (BBGSimCaller P × Unit × List Bool) × List ℕ =>
        P.G₀.sampleExp p.1.1.secParam p.1.1.groupParameters) := by fun_prop
  have hskEnc : ComputableInPolyTime
      (fun p : ((BBGSimCaller P × Unit × List Bool) × List ℕ) × ℕ =>
        encBBGWordSK (bbgSimKeyWord P p.1.1.1 p.1.2 p.2))
      (encProd (encProd E (encList encNat)) encNat) encBits :=
    (computableInPolyTime_bbgSimKeyWord P (by fun_prop) (by fun_prop) (by fun_prop)).encoding_comp
  exact IsPPTOn.optionElim hdec (ComputableInPolyTime.const []).isPPTOn
    (IsPPTOn.cond hcond (hsamp.map_with hskEnc) (ComputableInPolyTime.const []).isPPTOn)

@[local program_certificate]
private theorem isPPTOn_bbgSimChoose {γ : Type} {encIn : γ ↪ List Bool}
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits)
    {caller : γ → BBGSimCaller P} {st : γ → List Bool}
    (hc : ComputableInPolyTime caller encIn (encBBGSimCaller P))
    (hst : ComputableInPolyTime st encIn encBits) :
    IsPPTOn encIn (Encryption.encChoiceOut encBits) fun a =>
      (A.choose (caller a).secParam (st a) (encBBGWordMPK P (caller a).mpk)).run
        (bbgSimKeyOracleWord P (caller a)) := by
  have _ := hA.choose
  have _ := isPPTOn_bbgSimKeyOracleWord P
  realize_oracle_ppt

@[local program_certificate]
private theorem isPPTOn_bbgSimGuess {γ : Type} {encIn : γ ↪ List Bool}
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits)
    {caller : γ → BBGSimCaller P} {st : γ → List Bool} {ct : γ → BBGWordCT}
    (hc : ComputableInPolyTime caller encIn (encBBGSimCaller P))
    (hst : ComputableInPolyTime st encIn encBits)
    (hct : ComputableInPolyTime ct encIn encBBGWordCT) :
    IsPPTOn encIn encBool fun a =>
      (A.guess (caller a).secParam (st a) (encBBGWordCT (ct a))).run
        (bbgSimKeyOracleWord P (caller a)) := by
  have _ := hA.guess
  have _ := isPPTOn_bbgSimKeyOracleWord P
  realize_oracle_ppt

@[local program_certificate]
private theorem isPPTOn_bbgSimBody {α : Type} {encIn : α ↪ List Bool}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (bit : Bool)
    {caller : α → BBGSimCaller P} {st₀ hWord candWord : α → List Bool}
    (hc : ComputableInPolyTime caller encIn (encBBGSimCaller P))
    (hst : ComputableInPolyTime st₀ encIn encBits)
    (hh : ComputableInPolyTime hWord encIn encBits)
    (hcand : ComputableInPolyTime candWord encIn encBits) :
    IsPPTOn encIn encBool fun a =>
      bbgSimBody P isElemT A bit (caller a) (st₀ a) (hWord a) (candWord a) := by
  refine IsPPTOn.bind_with (isPPTOn_bbgSimChoose P hA hc hst) ?_
  have hmsg : ComputableInPolyTime
      (fun q : α × Encryption.ChoiceOut (List Bool) => if bit then q.2.msg₁ else q.2.msg₀)
      (encProd encIn (Encryption.encChoiceOut encBits)) encBits := by
    cases bit <;> fun_prop
  have hguess := isPPTOn_bbgSimGuess P hA (caller := fun q => caller q.1)
    (st := fun q => q.2.state)
    (by fun_prop) (by fun_prop)
    (computableInPolyTime_bbgSimCTWord P (c := fun q => caller q.1) (hW := fun q => hWord q.1)
      (cand := fun q => candWord q.1) (by fun_prop) (by fun_prop) (by fun_prop) hmsg)
  exact IsPPTOn.cond (by realize_ppt) hguess (by realize_ppt)

private theorem isPPTOn_bbgSimSample {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (bit : Bool) :
    IsPPTOn
      (encProd (encProd encUnary (BGWBroadcastEnc.encBDHEInput P))
        (encProd encBits (encList encNat))) encBool
      fun q => bbgSimSample P isElemT A bit q.1.1 q.1.2 q.2.1 q.2.2 := by
  have _ := fun {α : Type} {encIn : α ↪ List Bool}
      {caller : α → BBGSimCaller P} {st₀ hWord candWord : α → List Bool}
      (hc : ComputableInPolyTime caller encIn (encBBGSimCaller P))
      (hst : ComputableInPolyTime st₀ encIn encBits)
      (hh : ComputableInPolyTime hWord encIn encBits)
      (hcand : ComputableInPolyTime candWord encIn encBits) =>
    isPPTOn_bbgSimBody P hT hA bit hc hst hh hcand
  realize_ppt [bbgSimSample]

/-- **Uniform strict-PPT certificate for `bbgWordSelectiveToBDHE`**: for a polynomial-time `G_T`
membership test `isElemT` and a uniform strict (oracle) PPT selective adversary `A`, the
`BGWBroadcastEnc.BDHEAdversary` reduction `bbgWordSelectiveToBDHE P isElemT A bit` is uniform
strict PPT. -/
theorem isPPT_bbgWordSelectiveToBDHE {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (bit : Bool) :
    (bbgWordSelectiveToBDHE P isElemT A bit).IsPPT := by
  have _ := hA.target
  have _ := isPPTOn_bbgSimSample P hT hA bit
  unfold BGWBroadcastEnc.BDHEAdversary.IsPPT
  realize_ppt [bbgWordSelectiveToBDHE]

end Reduction

/-! ### Algebraic simulation and hybrid security proof -/

section SecurityProof

variable (P : PairingGroupFamily)

private def bbgImplicitMSK {d : P.G₀.Desc} {ℓ : ℕ}
    (α β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID : List (ZMod (P.G₀.order d))) : BBGMSK P d ℓ where
  α := α
  β := α ^ ℓ + β'
  δ := δ' - ∑ i : Fin ℓ, bbgPadID ℓ targetID i * α ^ (ℓ - i.val)
  h i := γ i + α ^ (ℓ - i.val)

private theorem bbgIdSum_implicit {d : P.G₀.Desc} {ℓ : ℕ}
    (α β' δ' : ZMod (P.G₀.order d)) (γ : Fin ℓ → ZMod (P.G₀.order d))
    (targetID ID : List (ZMod (P.G₀.order d))) :
    let msk := bbgImplicitMSK P α β' δ' γ targetID
    bbgIdSum msk.δ msk.h ID =
      (δ' + ∑ i : Fin ℓ, bbgPadID ℓ ID i * γ i) +
        ∑ i : Fin ℓ, (bbgPadID ℓ ID i - bbgPadID ℓ targetID i) * α ^ (ℓ - i.val) := by
  sum_ring [bbgImplicitMSK, bbgIdSum_eq_sum_padID]

private theorem natCast_getD_eq_bbgPadID {q ℓ : ℕ} (l : List ℕ) (i : Fin ℓ) :
    (l.getD i.val 0 : ZMod q) = bbgPadID ℓ (l.map Nat.cast) i := by
  unfold bbgPadID
  by_cases h : i.val < l.length <;> simp [List.getD_eq_getElem?_getD, h]

private theorem natCast_subModNat {q : ℕ} [NeZero q] (a b : ℕ) :
    (PrimeOrderGroupFamily.subModNat q a b : ZMod q) = (a : ZMod q) - (b : ZMod q) := by
  rw [PrimeOrderGroupFamily.subModNat, ZMod.natCast_add_sub_mod_eq_sub, ZMod.natCast_mod]

private theorem cappedAddFold_range_encode (F : PrimeOrderGroupFamily) (d : F.Desc) {ℓ : ℕ}
    (w : ℕ → List Bool) (v : ℕ → F.Carrier d) (hw : ∀ i < ℓ, w i = F.encode d (v i)) :
    F.cappedAddFold (F.elemLenBound d) d (F.encode d 0) ((List.range ℓ).map w) =
      F.encode d (∑ i : Fin ℓ, v i.val) := by
  have hmap : (List.range ℓ).map w = ((List.range ℓ).map v).map (F.encode d) := by
    rw [List.map_map]
    exact List.map_congr_left fun i hi => hw i (List.mem_range.mp hi)
  rw [hmap, F.cappedAddFold_eq_encode _ d (F.length_encode_le_elemLenBound d), zero_add,
    List.map_range_eq_ofFn, List.sum_ofFn]

private theorem bbgSimMPK_hash_eq (F : PrimeOrderGroupFamily) (d : F.Desc) {ℓ : ℕ}
    (α : ZMod (F.order d)) (powWords : List (List Bool))
    (hpow : ∀ k, 1 ≤ k → k ≤ ℓ →
      powWords.getD k [] = F.encode d (α ^ k • F.generator d))
    (δ' : ℕ) (γ : List ℕ) (hγ : γ.length = ℓ) (targetID : List ℕ) :
    F.wordSub d (F.smul (d, δ', F.encode d (F.generator d)))
        (F.cappedAddFold (F.elemLenBound d) d (F.encode d 0)
          ((List.range ℓ).map fun i =>
            F.smul (d, targetID.getD i 0, powWords.getD (ℓ - i) []))) =
      F.encode d (((δ' : ZMod (F.order d)) -
        ∑ i : Fin ℓ, bbgPadID ℓ (targetID.map Nat.cast) i * α ^ (ℓ - i.val)) • F.generator d) ∧
    ((List.range ℓ).map fun i =>
      F.add (d, F.smul (d, γ.getD i 0, F.encode d (F.generator d)),
        powWords.getD (ℓ - i) [])) =
      List.ofFn fun i : Fin ℓ =>
        F.encode d (((γ[i.val]'(by omega) : ZMod (F.order d)) + α ^ (ℓ - i.val)) •
          F.generator d) := by
  refine ⟨?_, List.ext_getElem (by simp) fun i hi₁ _ => ?_⟩
  · rw [cappedAddFold_range_encode F d _
      (fun i => (targetID.getD i 0 : ZMod (F.order d)) • (α ^ (ℓ - i) • F.generator d))
      (fun i hi => by rw [hpow (ℓ - i) (by omega) (by omega), F.smul_encode]),
      F.smul_encode, F.wordSub_encode]
    congr 1
    simp only [sub_smul, Finset.sum_smul, smul_smul, natCast_getD_eq_bbgPadID]
  · simp only [List.length_map, List.length_range] at hi₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      hpow (ℓ - i) (by omega) (by omega)]
    simp only [List.getD_eq_getElem?_getD, show i < γ.length by omega, getElem?_pos,
      Option.getD_some, F.smul_encode, F.add_encode, add_smul]

private theorem bbgSimMPKWord_eq {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α : ZMod (P.G₀.order d)) (β' δ' : ℕ) (γ : List ℕ) (hγ : γ.length = ℓ)
    (targetID : List ℕ) :
    let γZ : Fin ℓ → ZMod (P.G₀.order d) := fun i => (γ[i.val]'(by omega) : ZMod (P.G₀.order d))
    let msk := bbgImplicitMSK P α (β' : ZMod (P.G₀.order d)) (δ' : ZMod (P.G₀.order d)) γZ
      (targetID.map Nat.cast)
    bbgSimMPKWord P d ℓ (BGWBroadcastEnc.bdheG₁Powers P d ℓ α) (P.G₁.toFamily.powerTable d ℓ α)
        β' δ' γ targetID =
      bbgWordMPKOfTyped P (bbgMPKOf P msk) := by
  intro γZ msk
  have ⟨hh₀₀, hhs₀⟩ := bbgSimMPK_hash_eq P.G₀ d α (BGWBroadcastEnc.bdheG₁Powers P d ℓ α)
    (fun k _ hk => BGWBroadcastEnc.getD_bdheG₁Powers P d ℓ α (by omega) (by omega))
    δ' γ hγ targetID
  have ⟨hh₀₁, hhs₁⟩ := bbgSimMPK_hash_eq P.G₁.toFamily d α (P.G₁.toFamily.powerTable d ℓ α)
    (fun k _ hk => P.G₁.toFamily.getD_powerTable d ℓ α hk) δ' γ hγ targetID
  refine BBGWordMPK.ext rfl ?_ ?_ hh₀₀ hhs₀ hh₀₁ hhs₁
  · simpa [bbgSimMPKWord, bbgWordMPKOfTyped, bbgMPKOf, msk, bbgImplicitMSK, pow_one] using
      P.G₁.toFamily.getD_powerTable d ℓ α hℓ
  · simp only [bbgSimMPKWord,
      BGWBroadcastEnc.getD_bdheG₁Powers P d ℓ α (k := ℓ) (by omega) (by omega),
      BGWBroadcastEnc.pkPow, P.G₀.smul_encode, P.G₀.add_encode, bbgWordMPKOfTyped, bbgMPKOf,
      msk, bbgImplicitMSK, add_smul]

private theorem bbgSimCTWord_eq {n : ℕ} {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α s : ZMod (P.G₀.order d)) (β' δ' : ℕ) (γ : List ℕ) (hγ : γ.length = ℓ)
    (targetID : List ℕ) (mpkW : BBGWordMPK P) (m : List Bool) :
    let γZ : Fin ℓ → ZMod (P.G₀.order d) := fun i => (γ[i.val]'(by omega) : ZMod (P.G₀.order d))
    let msk := bbgImplicitMSK P α (β' : ZMod (P.G₀.order d)) (δ' : ZMod (P.G₀.order d)) γZ
      (targetID.map Nat.cast)
    let c : BBGSimCaller P :=
      ⟨n, d, ℓ, BGWBroadcastEnc.bdheG₁Powers P d ℓ α, mpkW, β', δ', γ, targetID⟩
    bbgSimCTWord P c (P.G₁.encode d (s • P.G₁.generator d))
        (P.GT.encode d ((s * α ^ (ℓ + 1)) • P.GT.generator d)) m =
      ⟨P.G₁.encode d (s • P.G₁.generator d),
       P.G₁.encode d (s • bbgHash₁ P (bbgMPKOf P msk) (targetID.map Nat.cast)),
       P.GT.toFamily.add (d,
         P.GT.encode d (s • P.pair d (bbgMPKOf P msk).g₂ (bbgMPKOf P msk).u₁), m)⟩ := by
  subst hγ
  intro γZ msk c
  have hC : (((δ' + PrimeOrderGroupFamily.dotProductNat (P.G₀.order d) targetID γ) %
      P.G₀.order d : ℕ) : ZMod (P.G₀.order d)) =
      bbgIdSum msk.δ msk.h (targetID.map Nat.cast) := by
    rw [ZMod.natCast_mod, Nat.cast_add, natCast_add_dotProductNat_eq_bbgIdSum,
      bbgIdSum_eq_sum_padID, bbgIdSum_implicit P α _ _ γZ (targetID.map Nat.cast)
        (targetID.map Nat.cast)]
    simp only [sub_self, zero_mul, Finset.sum_const_zero, add_zero, γZ]
    rfl
  refine BBGWordCT.ext rfl ?_ ?_
  · simp only [bbgSimCTWord, c, PrimeOrderGroupFamily.Companion.toFamily, P.G₁.smul_encode, hC,
      bbgHash₁_mpkOf, smul_smul, mul_comm]
  · simp only [bbgSimCTWord, c,
      BGWBroadcastEnc.getD_bdheG₁Powers P d γ.length α (k := 1) (by omega) (by omega),
      BGWBroadcastEnc.pkPow, pow_one, P.pairEncoded_encode, P.pair_smul_generator_smul_generator,
      PrimeOrderGroupFamily.Companion.toFamily, P.GT.smul_encode, P.GT.add_encode,
      bbgMPKOf, msk, bbgImplicitMSK, smul_smul, ← add_smul]
    exact congrArg (fun x => P.GT.add (d, P.GT.encode d (x • P.GT.generator d), m)) (by ring)

private theorem natCast_modInv_firstDiff {q : ℕ} (hq : Nat.Prime q) {targetID ids : List ℕ}
    (ht : ∀ x ∈ targetID, 0 < x ∧ x < q) (hi : ∀ x ∈ ids, 0 < x ∧ x < q)
    (hnp : ¬ (ids <+: targetID)) :
    let j := firstDiffIdxNat ids targetID
    j < ids.length ∧
      (ids.getD j 0 : ZMod q) ≠ (targetID.getD j 0 : ZMod q) ∧
      (bbgFirstDiffInv q ids targetID : ZMod q) =
        ((ids.getD j 0 : ZMod q) - (targetID.getD j 0 : ZMod q))⁻¹ := by
  have : Fact q.Prime := ⟨hq⟩
  intro j
  have ⟨hj_lt, hdiff_nat⟩ := firstDiffIdxNat_spec (fun x hx => (hi x hx).1) hnp
  have hlt (l : List ℕ) (hl : ∀ x ∈ l, 0 < x ∧ x < q) : l.getD j 0 < q := by
    by_cases h : j < l.length
    · simpa [List.getD_eq_getElem?_getD, h] using (hl _ (List.getElem_mem h)).2
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), hq.pos]
  have hdiffZ : (ids.getD j 0 : ZMod q) ≠ (targetID.getD j 0 : ZMod q) := fun h =>
    hdiff_nat (by rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt ids hi),
      Nat.mod_eq_of_lt (hlt targetID ht)] at h)
  exact ⟨hj_lt, hdiffZ, by
    rw [bbgFirstDiffInv, PrimeOrderGroupFamily.invModNat_cast (by
      rw [natCast_subModNat]; exact sub_ne_zero.mpr hdiffZ), natCast_subModNat]⟩

private theorem bbgSimKeyWord_eq {n : ℕ} {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α : ZMod (P.G₀.order d)) (β' δ' : ℕ) (γ : List ℕ) (hγ : γ.length = ℓ)
    {targetID ids : List ℕ}
    (ht : ∀ x ∈ targetID, 0 < x ∧ x < P.G₀.order d)
    (hi_len : ids.length ≤ ℓ) (hi : ∀ x ∈ ids, 0 < x ∧ x < P.G₀.order d)
    (hnp : ¬ (ids <+: targetID)) (r' : ℕ) :
    let γZ : Fin ℓ → ZMod (P.G₀.order d) := fun i => (γ[i.val]'(by omega) : ZMod (P.G₀.order d))
    let msk := bbgImplicitMSK P α (β' : ZMod (P.G₀.order d)) (δ' : ZMod (P.G₀.order d)) γZ
      (targetID.map Nat.cast)
    let j := firstDiffIdxNat ids targetID
    let inv := ((ids.getD j 0 : ZMod (P.G₀.order d)) - (targetID.getD j 0 : ZMod (P.G₀.order d)))⁻¹
    let c : BBGSimCaller P :=
      ⟨n, d, ℓ, BGWBroadcastEnc.bdheG₁Powers P d ℓ α,
       bbgWordMPKOfTyped P (bbgMPKOf P msk), β', δ', γ, targetID⟩
    bbgSimKeyWord P c ids r' =
      bbgWordSKOfTyped P (bbgSecretKey P msk (ids.map Nat.cast)
        ((r' : ZMod (P.G₀.order d)) - inv * α ^ (j + 1))) := by
  subst hγ
  intro γZ msk j inv c
  obtain ⟨hj_lt, hdiffZ, hinv_cast⟩ := natCast_modInv_firstDiff (P.G₀.prime_order d) ht hi hnp
  have hjℓ : j < γ.length := lt_of_lt_of_le hj_lt hi_len
  let Δ (i : Fin γ.length) : ZMod (P.G₀.order d) :=
    bbgPadID γ.length (ids.map Nat.cast) i - bbgPadID γ.length (targetID.map Nat.cast) i
  have hpow (k : ℕ) : α ^ (j + 1) * α ^ (γ.length - k) = α ^ (γ.length - k + j + 1) := by
    rw [← pow_add, Nat.add_comm (j + 1), ← Nat.add_assoc]
  have hbdhe {k : ℕ} (hk : k ≤ 2 * γ.length) (hne : k ≠ γ.length + 1) :
      (BGWBroadcastEnc.bdheG₁Powers P d γ.length α).getD k [] =
        P.G₀.encode d (α ^ k • P.G₀.generator d) :=
    BGWBroadcastEnc.getD_bdheG₁Powers P d γ.length α hk hne
  have hyj := hbdhe (k := j + 1) (by omega) (by omega)
  refine BBGWordSK.ext ?_ ?_ ?_ <;> dsimp only [bbgSimKeyWord, bbgWordSKOfTyped, bbgSecretKey, c]
  · rw [hbdhe (k := 1) (by omega) (by omega), hyj, cappedAddFold_hash₀, bbgHash₀_mpkOf,
      cappedAddFold_range_encode P.G₀ d _
        (fun i => if hi : i < γ.length ∧ i ≠ j then
          ((inv * Δ ⟨i, hi.1⟩) * α ^ (γ.length - i + j + 1)) • P.G₀.generator d else 0)
        (fun i hi => by
          by_cases hij : i = j
          · simp [hij, j]
          · simp only [hi, hij, ne_eq, not_false_eq_true, and_self, ↓reduceDIte, ↓reduceIte,
              hbdhe (k := γ.length - i + j + 1) (by omega) (by omega), P.G₀.smul_encode,
              ZMod.natCast_mod, Nat.cast_mul, hinv_cast, natCast_subModNat, smul_smul,
              Δ, inv, j, ← natCast_getD_eq_bbgPadID]),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hjℓ⟩ : Fin γ.length)),
      Finset.sum_congr rfl (g := fun i : Fin γ.length =>
        ((inv * Δ i) * α ^ (γ.length - i.val + j + 1)) • P.G₀.generator d) fun i hi => by
        simp [i.isLt, show i.val ≠ j from fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)]]
    simp only [P.G₀.smul_encode, P.G₀.add_encode, P.G₀.wordSub_encode, ne_eq, not_true_eq_false,
      and_false, ↓reduceDIte, zero_add, ← Finset.sum_smul, ZMod.natCast_mod, Nat.cast_mul,
      hinv_cast, smul_smul, ← add_smul, ← sub_smul, pow_one]
    congr 2
    have hmulsum : inv * α ^ (j + 1) * (∑ i : Fin γ.length, Δ i * α ^ (γ.length - i.val)) =
        α ^ (γ.length + 1) + ∑ i ∈ Finset.univ.erase (⟨j, hjℓ⟩ : Fin γ.length),
          (inv * Δ i) * α ^ (γ.length - i.val + j + 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hjℓ⟩ : Fin γ.length)),
        show α ^ (γ.length + 1) = (inv * Δ ⟨j, hjℓ⟩) * (α ^ (j + 1) * α ^ (γ.length - j)) by
          simp only [Δ, inv, j, ← natCast_getD_eq_bbgPadID,
            inv_mul_cancel₀ (sub_ne_zero.mpr hdiffZ), one_mul, hpow,
            Nat.sub_add_cancel (le_of_lt hjℓ)]]
      sum_ring [← hpow]
    rw [bbgIdSum_implicit P α _ _ γZ (targetID.map Nat.cast) (ids.map Nat.cast), sub_mul,
      mul_add (inv * α ^ (j + 1)), hmulsum, Nat.cast_add,
      natCast_add_dotProductNat_eq_bbgIdSum, bbgIdSum_eq_sum_padID]
    simp only [msk, bbgImplicitMSK, γZ, inv, j, Fin.getElem_fin]
    ring
  · rw [hyj]
    simp only [P.G₀.smul_encode, P.G₀.wordSub_encode, hinv_cast, smul_smul, ← sub_smul, inv, j]
  · refine List.ext_getElem (by simp) fun m hm₁ _ => ?_
    have hkm : ids.length + m < γ.length := Nat.add_lt_of_lt_sub' (by simpa using hm₁)
    simp only [List.getElem_map, List.getElem_range, List.length_map, hkm, ↓reduceDIte]
    rw [hyj, hbdhe (k := γ.length - (ids.length + m) + j + 1) (by omega) (by omega),
      ← hpow (ids.length + m)]
    simp only [bbgWordMPKOfTyped, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, List.getElem?_eq_getElem hkm, hkm, ↓reduceDIte, Option.getD_some,
      P.G₀.smul_encode, P.G₀.wordSub_encode, ZMod.natCast_mod, Nat.cast_mul, hinv_cast, bbgMPKOf,
      msk, bbgImplicitMSK, γZ, inv, j, smul_smul, ← sub_smul]
    congr 2
    ring

/-! #### Shared selective-ID experiment form and hybrid chain -/

private noncomputable def bbgExp (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (d : P.G₀.Desc)
    (O : Unit × List Bool → ProbComp (List Bool)) (n : ℕ) (st₀ mpkWord : List Bool)
    (ctDist : List Bool → PMF BBGWordCT) (bit : Bool) : PMF Bool :=
  (ProbComp.eval ((A.choose n st₀ mpkWord).run O)).bind fun out₁ =>
    if isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁) then
      (ctDist (if bit then out₁.msg₁ else out₁.msg₀)).bind fun ct =>
        ProbComp.eval ((A.guess n out₁.state (encBBGWordCT ct)).run O)
    else PMF.pure false

private theorem closeTo_bbgExp_ct (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (d : P.G₀.Desc)
    (O : Unit × List Bool → ProbComp (List Bool)) (n : ℕ) (st₀ mpkWord : List Bool)
    {ct₁ ct₂ : List Bool → PMF BBGWordCT} {ε : ℝ≥0∞} (h : ∀ m, CloseTo (ct₁ m) (ct₂ m) ε)
    (bit : Bool) :
    CloseTo (bbgExp P isElemT A d O n st₀ mpkWord ct₁ bit)
      (bbgExp P isElemT A d O n st₀ mpkWord ct₂ bit) ε := by
  refine CloseTo.bind_right _ fun out₁ _ => ?_
  by_cases hv : (isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁)) = true
  · simp only [hv, ↓reduceIte]
    exact (h _).bind_left _
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact (CloseTo.refl _).mono zero_le

private theorem closeTo_bbgExp_oracle (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (d : P.G₀.Desc)
    {O₁ O₂ : Unit × List Bool → ProbComp (List Bool)} {ε : ℝ≥0∞}
    (h : ∀ q, CloseTo (ProbComp.eval (O₁ q)) (ProbComp.eval (O₂ q)) ε)
    (n : ℕ) (st₀ mpkWord : List Bool) (ctDist : List Bool → PMF BBGWordCT) (bit : Bool)
    {Q₁ Q₂ : ℕ} (hQ₁ : ProbOracleComp.IsQueryBounded (A.choose n st₀ mpkWord) Q₁)
    (hQ₂ : ∀ out₁ ∈ (ProbComp.eval ((A.choose n st₀ mpkWord).run O₁)).support,
      (isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁)) = true →
        ∀ ct ∈ (ctDist (if bit then out₁.msg₁ else out₁.msg₀)).support,
          ProbOracleComp.IsQueryBounded (A.guess n out₁.state (encBBGWordCT ct)) Q₂) :
    CloseTo (bbgExp P isElemT A d O₁ n st₀ mpkWord ctDist bit)
      (bbgExp P isElemT A d O₂ n st₀ mpkWord ctDist bit) ((Q₁ + Q₂ : ℕ) * ε) := by
  let cont (out₁ : Encryption.ChoiceOut (List Bool)) : PMF Bool :=
    if isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁) then
      (ctDist (if bit then out₁.msg₁ else out₁.msg₀)).bind fun ct =>
        ProbComp.eval ((A.guess n out₁.state (encBBGWordCT ct)).run O₂)
    else PMF.pure false
  have h₂ : CloseTo (bbgExp P isElemT A d O₁ n st₀ mpkWord ctDist bit)
      ((ProbComp.eval ((A.choose n st₀ mpkWord).run O₁)).bind cont) (Q₂ * ε) := by
    refine CloseTo.bind_right _ fun out₁ hout => ?_
    dsimp only [cont]
    by_cases hv : (isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁)) = true
    · simp only [hv, ↓reduceIte]
      exact CloseTo.bind_right _ fun ct hct =>
        ProbOracleComp.closeTo_run_of_isQueryBounded O₁ O₂ (hQ₂ out₁ hout hv ct hct) h
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact (CloseTo.refl _).mono zero_le
  have h₁ := (ProbOracleComp.closeTo_run_of_isQueryBounded O₁ O₂ hQ₁ h).bind_left cont
  refine (h₂.trans h₁).mono (le_of_eq ?_)
  push_cast
  ring

private theorem bbgExp_map_ct {Γ : Type} (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (d : P.G₀.Desc)
    (O : Unit × List Bool → ProbComp (List Bool)) (n : ℕ) (st₀ mpkWord : List Bool)
    (μ : PMF Γ) (F : Γ → List Bool → BBGWordCT) (bit : Bool) :
    bbgExp P isElemT A d O n st₀ mpkWord (fun m => μ.map fun γ => F γ m) bit =
      μ.bind fun γ => bbgExp P isElemT A d O n st₀ mpkWord (fun m => PMF.pure (F γ m)) bit := by
  simp only [bbgExp]
  pmf_swap with out₁
  by_cases hv : (isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁)) = true
  · simp only [hv, ↓reduceIte, Function.comp_def, PMF.bind_map, PMF.pure_bind]
  · simp [hv]

private theorem bbgExp_bit_eq (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (d : P.G₀.Desc)
    (O : Unit × List Bool → ProbComp (List Bool)) (n : ℕ) (st₀ mpkWord : List Bool)
    (ctDist : List Bool → PMF BBGWordCT)
    (h : ∀ m₀ m₁, (isElemT (d, m₀) && isElemT (d, m₁)) = true → ctDist m₀ = ctDist m₁) :
    bbgExp P isElemT A d O n st₀ mpkWord ctDist false =
      bbgExp P isElemT A d O n st₀ mpkWord ctDist true := by
  simp only [bbgExp]
  refine congrArg _ (funext fun out₁ => ?_)
  by_cases hv : (isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁)) = true
  · simp only [hv, ↓reduceIte, Bool.false_eq_true, h _ _ hv]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

private noncomputable def bbgRealOracleZ (n : ℕ) {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (targetID : List ℕ) (req : Unit × List Bool) : ProbComp (List Bool) :=
  (decodeValidBBGID (P.G₀.order d) ℓ req.2).elim (pure []) fun ids =>
    if !ids.isPrefixOf targetID then
      (fun r : ℕ => encBBGWordSK (bbgWordSKOfTyped P
        (bbgSecretKey P msk (ids.map Nat.cast) (r : ZMod (P.G₀.order d))))) <$>
        P.G₀.sampleExp n d
    else pure []

private noncomputable def bbgSimOracleZ (n : ℕ) {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (targetID : List ℕ) (req : Unit × List Bool) : ProbComp (List Bool) :=
  (decodeValidBBGID (P.G₀.order d) ℓ req.2).elim (pure []) fun ids =>
    if !ids.isPrefixOf targetID then
      let j := firstDiffIdxNat ids targetID
      let inv :=
        ((ids.getD j 0 : ZMod (P.G₀.order d)) - (targetID.getD j 0 : ZMod (P.G₀.order d)))⁻¹
      (fun r' : ℕ => encBBGWordSK (bbgWordSKOfTyped P
        (bbgSecretKey P msk (ids.map Nat.cast)
          ((r' : ZMod (P.G₀.order d)) - inv * msk.α ^ (j + 1))))) <$>
        P.G₀.sampleExp n d
    else pure []

private noncomputable def bbgWordCTOfScalar {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (targetID : List ℕ) (s : ZMod (P.G₀.order d)) (m : List Bool) : BBGWordCT :=
  ⟨P.G₁.encode d (s • P.G₁.generator d),
   P.G₁.encode d (s • bbgHash₁ P (bbgMPKOf P msk) (targetID.map Nat.cast)),
   P.GT.toFamily.add (d,
     P.GT.encode d (s • P.pair d (bbgMPKOf P msk).g₂ (bbgMPKOf P msk).u₁), m)⟩

private theorem closeTo_sampleExp_map {α : Type} (n : ℕ) (d : P.G₀.Desc)
    (f : ZMod (P.G₀.order d) → α) :
    CloseTo ((ProbComp.eval (P.G₀.sampleExp n d)).map fun r : ℕ => f r)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map f) ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  have h := (P.G₀.closeTo_map_uniform_sampleExp n d f).symm
  simpa only [ProbComp.eval_map, PMF.map_comp, one_div, Function.comp_def] using h

private theorem closeTo_replicate_sampleExp (n : ℕ) (d : P.G₀.Desc) (ℓ : ℕ)
    (k : (Fin ℓ → ZMod (P.G₀.order d)) → Game) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate ℓ (P.G₀.sampleExp n d))).bind fun hs =>
        k fun i : Fin ℓ => (hs.getD i.val 0 : ZMod (P.G₀.order d)))
      ((PMF.uniformOfFintype (Fin ℓ → ZMod (P.G₀.order d))).bind k)
      ((ℓ : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
  rw [ProbComp.eval_replicate_iid, PMF.bind_map]
  have hget (a : Fin ℓ → ℕ) :
      (fun i : Fin ℓ => ((List.ofFn a).getD i.val 0 : ZMod (P.G₀.order d))) =
        fun i : Fin ℓ => (a i : ZMod (P.G₀.order d)) := by
    funext i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  simp only [Function.comp_def, hget]
  have hiid : PMF.iid (PMF.uniformOfFintype (ZMod (P.G₀.order d))) ℓ =
      PMF.uniformOfFintype (Fin ℓ → ZMod (P.G₀.order d)) := by
    rw [PMF.iid_eq_pi, PMF.pi_uniformOfFintype]
  rw [← hiid]
  have h := Game.closeTo_iff_advantage_le.2 (P.G₀.advantage_bind_iid_sampleExp_le n d ℓ k)
  rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), ENNReal.coe_natCast, ENNReal.coe_pow,
    ENNReal.coe_ofNat, div_eq_mul_inv] at h
  exact h

private theorem closeTo_realOracleZ_simOracleZ (n : ℕ) {d : P.G₀.Desc} {ℓ : ℕ}
    (msk : BBGMSK P d ℓ) (targetID : List ℕ) (q : Unit × List Bool) :
    CloseTo (ProbComp.eval (bbgRealOracleZ P n msk targetID q))
      (ProbComp.eval (bbgSimOracleZ P n msk targetID q)) (2 * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
  unfold bbgRealOracleZ bbgSimOracleZ
  cases decodeValidBBGID (P.G₀.order d) ℓ q.2 with
  | none => exact (CloseTo.refl _).mono zero_le
  | some ids =>
    simp only [Option.elim_some]
    split_ifs
    · simp only [ProbComp.eval_map]
      let j := firstDiffIdxNat ids targetID
      let shift : ZMod (P.G₀.order d) :=
        ((ids.getD j 0 : ZMod (P.G₀.order d)) - (targetID.getD j 0 : ZMod (P.G₀.order d)))⁻¹ *
          msk.α ^ (j + 1)
      let f : ZMod (P.G₀.order d) → List Bool := fun x =>
        encBBGWordSK (bbgWordSKOfTyped P (bbgSecretKey P msk (ids.map Nat.cast) x))
      have hsub : (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (fun x => f (x - shift)) =
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map f := by
        relabel_uniform (Equiv.subRight shift) with x'
      exact ((closeTo_sampleExp_map P n d f).trans
        (hsub ▸ (closeTo_sampleExp_map P n d fun x => f (x - shift)).symm)).mono
        (le_of_eq (two_mul _).symm)
    · exact (CloseTo.refl _).mono zero_le

private theorem bbgWordCTZ_mask {n : ℕ} {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α s : ZMod (P.G₀.order d)) (mpkW : BBGWordMPK P) (β' δ' : ℕ) (γ targetID : List ℕ)
    (x : P.GT.Carrier d) :
    let c : BBGSimCaller P :=
      ⟨n, d, ℓ, BGWBroadcastEnc.bdheG₁Powers P d ℓ α, mpkW, β', δ', γ, targetID⟩
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun z =>
      bbgSimCTWord P c (P.G₁.encode d (s • P.G₁.generator d))
        (P.GT.encode d (z • P.GT.generator d)) (P.GT.encode d x)) =
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun z =>
      bbgSimCTWord P c (P.G₁.encode d (s • P.G₁.generator d))
        (P.GT.encode d (z • P.GT.generator d)) (P.GT.encode d 0) := by
  intro c
  set c₁ := P.G₁.toFamily.smul (d,
    (δ' + PrimeOrderGroupFamily.dotProductNat (P.G₀.order d) targetID γ) % P.G₀.order d,
    P.G₁.encode d (s • P.G₁.generator d))
  have hy1 := BGWBroadcastEnc.getD_bdheG₁Powers P d ℓ α (k := 1) (by omega) (by omega)
  simp only [bbgSimCTWord, c, hy1, BGWBroadcastEnc.pkPow, pow_one, P.pairEncoded_encode,
    PrimeOrderGroupFamily.Companion.toFamily, P.GT.smul_encode, P.GT.add_encode, add_zero,
    ← PMF.bind_pure_comp, Function.comp_def]
  set shift := (β' : ZMod (P.G₀.order d)) • P.pair d (α • P.G₀.generator d) (s • P.G₁.generator d)
  have h1 := P.GT.toFamily.uniform_smul_generator_add d (shift + x) fun y =>
    PMF.pure (BBGWordCT.mk (P.G₁.encode d (s • P.G₁.generator d)) c₁ (P.GT.encode d y))
  have h2 := P.GT.toFamily.uniform_smul_generator_add d shift fun y =>
    PMF.pure (BBGWordCT.mk (P.G₁.encode d (s • P.G₁.generator d)) c₁ (P.GT.encode d y))
  simpa only [add_assoc, c₁, c, PrimeOrderGroupFamily.Companion.toFamily] using h1.trans h2.symm

/-- Shared evaluated simulation run factoring the target/sampling wrapper of
`bbgWordSelectiveToBDHE` across the real and random BDHE worlds. -/
private noncomputable def bbgSimRun (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (ℓ : ℕ) (α : ZMod (P.G₀.order d)) (ctOf : BBGSimCaller P → List Bool → PMF BBGWordCT) : Game :=
  (ProbComp.eval (A.target n)).bind fun t =>
    (decodeValidBBGID (P.G₀.order d) ℓ t.1).elim (PMF.pure false) fun targetID =>
      (ProbComp.eval (P.G₀.sampleExp n d)).bind fun β' =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ' =>
          (ProbComp.eval (OracleComp.replicate ℓ (P.G₀.sampleExp n d))).bind fun γ =>
            let g₁P := BGWBroadcastEnc.bdheG₁Powers P d ℓ α
            let g₂P := P.G₁.toFamily.powerTable d ℓ α
            let mpk := bbgSimMPKWord P d ℓ g₁P g₂P β' δ' γ targetID
            let caller : BBGSimCaller P := ⟨n, d, ℓ, g₁P, mpk, β', δ', γ, targetID⟩
            bbgExp P isElemT A d (bbgSimKeyOracleWord P caller) n t.2 (encBBGWordMPK P mpk)
              (ctOf caller) bit

private theorem eval_bbgWordSelectiveToBDHE_eq {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (α : ZMod (P.G₀.order d)) (hWord candWord : List Bool) :
    ProbComp.eval (bbgWordSelectiveToBDHE P isElemT A bit n
      ⟨d, BGWBroadcastEnc.bdheG₁Powers P d ℓ α, P.G₁.toFamily.powerTable d ℓ α,
        hWord, candWord⟩) =
    bbgSimRun P isElemT A bit n d ℓ α fun c m =>
      PMF.pure (bbgSimCTWord P c hWord candWord m) := by
  have hne : ℓ ≠ 0 := by omega
  unfold bbgWordSelectiveToBDHE bbgSimSample bbgSimBody bbgSimRun
  simp only [PrimeOrderGroupFamily.length_powerTable, Nat.add_sub_cancel, hne, ↓reduceIte,
    ProbComp.eval_bind]
  peel_binds t
  cases decodeValidBBGID (P.G₀.order d) ℓ t.1 with
  | none => simp [Option.elim_none, ProbComp.eval_pure]
  | some targetID =>
    simp only [Option.elim_some, ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_pure]
    peel_binds β' δ' γ
    simp only [bbgExp, PMF.pure_bind]

/-- **Random-world bit independence for `bbgWordSelectiveToBDHE`**: in
`BGWBroadcastEnc.bdheRandomGame`, whenever `isElemT` admits only encoded `G_T` elements, the
uniform target challenge masks the challenge message perfectly (and depth `0` returns `false`
unconditionally) so challenge bits `false` and `true` induce identical output games. -/
theorem bdheRandomGame_bbgWordSelectiveToBDHE_false_eq_true
    {depth : ℕ → ℕ}
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (hT : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) :
    BGWBroadcastEnc.bdheRandomGame P depth setup (bbgWordSelectiveToBDHE P isElemT A false) n =
      BGWBroadcastEnc.bdheRandomGame P depth setup (bbgWordSelectiveToBDHE P isElemT A true) n := by
  by_cases h0 : depth n = 0
  · simp only [BGWBroadcastEnc.bdheRandomGame, PMF.monad_bind_eq_bind, bbgWordSelectiveToBDHE,
      PrimeOrderGroupFamily.length_powerTable, Nat.add_sub_cancel, h0, ↓reduceIte,
      ProbComp.eval_pure]
  · have hℓ : 1 ≤ depth n := Nat.pos_of_ne_zero h0
    simp only [BGWBroadcastEnc.bdheRandomGame, PMF.monad_bind_eq_bind,
      eval_bbgWordSelectiveToBDHE_eq P hℓ]
    peel_binds d α s
    have hpull (bit : Bool) :
        ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun z =>
          bbgSimRun P isElemT A bit n d (depth n) α fun c m =>
            PMF.pure (bbgSimCTWord P c (P.G₁.encode d (s • P.G₁.generator d))
              (P.GT.encode d (z • P.GT.generator d)) m)) =
        bbgSimRun P isElemT A bit n d (depth n) α fun c m =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun z =>
            bbgSimCTWord P c (P.G₁.encode d (s • P.G₁.generator d))
              (P.GT.encode d (z • P.GT.generator d)) m := by
      unfold bbgSimRun
      pmf_swap with t
      cases decodeValidBBGID (P.G₀.order d) (depth n) t.1 with
      | none => simp [PMF.bind_const]
      | some targetID =>
        simp only [Option.elim_some]
        pmf_swap with β' δ' γ
        exact (bbgExp_map_ct P isElemT A d _ n t.2 _ _ _ bit).symm
    refine (hpull false).trans (Eq.trans ?_ (hpull true).symm)
    unfold bbgSimRun
    peel_binds t
    cases decodeValidBBGID (P.G₀.order d) (depth n) t.1 with
    | none => rfl
    | some targetID =>
      simp only [Option.elim_some]
      peel_binds β' δ' γ
      refine bbgExp_bit_eq P isElemT A d _ n t.2 _ _ fun m₀ m₁ hv => ?_
      simp only [Bool.and_eq_true] at hv
      obtain ⟨x₀, hx₀⟩ := hT d m₀ hv.1
      obtain ⟨x₁, hx₁⟩ := hT d m₁ hv.2
      rw [← hx₀, ← hx₁, bbgWordCTZ_mask P hℓ α s _ β' δ' γ targetID x₀,
        bbgWordCTZ_mask P hℓ α s _ β' δ' γ targetID x₁]

private theorem bind_uniform_bbgImplicitMSK {d : P.G₀.Desc} {ℓ : ℕ}
    (targetID : List (ZMod (P.G₀.order d))) (f : BBGMSK P d ℓ → Game) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ =>
          (PMF.uniformOfFintype (Fin ℓ → ZMod (P.G₀.order d))).bind fun h => f ⟨α, β, δ, h⟩) =
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β' =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ' =>
          (PMF.uniformOfFintype (Fin ℓ → ZMod (P.G₀.order d))).bind fun γ =>
            f (bbgImplicitMSK P α β' δ' γ targetID)) := by
  peel_binds α
  relabel_uniform ← (Equiv.addLeft (α ^ ℓ)) with β'
  relabel_uniform ← (Equiv.subRight
    (∑ i : Fin ℓ, bbgPadID ℓ targetID i * α ^ (ℓ - i.val))) with δ'
  relabel_uniform ← (Equiv.addRight (fun i : Fin ℓ => α ^ (ℓ - i.val))) with γ

/-- Hybrid chain on typed `BBGMSK` for one fixed group `d`, depth `ℓ ≥ 1`, and valid `targetID`. -/
private theorem closeTo_bbgWord_target_core (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    {ℓ : ℕ} (st₀ : List Bool) (targetID : List ℕ) {Q₁ Q₂ : ℕ}
    (hQ₁ : ∀ msk : BBGMSK P d ℓ,
      ProbOracleComp.IsQueryBounded
        (A.choose n st₀ (encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk)))) Q₁)
    (hQ₂ : ∀ (msk : BBGMSK P d ℓ) (O : Unit × List Bool → ProbComp (List Bool)),
      ∀ out₁ ∈ (ProbComp.eval ((A.choose n st₀
          (encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk)))).run O)).support,
        (isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁)) = true → ∀ s : ZMod (P.G₀.order d),
          ProbOracleComp.IsQueryBounded
            (A.guess n out₁.state (encBBGWordCT
              (bbgWordCTOfScalar P msk targetID s (if bit then out₁.msg₁ else out₁.msg₀)))) Q₂) :
    let realBody (msk : BBGMSK P d ℓ) : Game :=
      bbgExp P isElemT A d (bbgRealOracleZ P n msk targetID) n st₀
        (encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk)))
        (fun m => (ProbComp.eval (P.G₀.sampleExp n d)).map fun s : ℕ =>
          bbgWordCTOfScalar P msk targetID s m) bit
    let simFixedBody (msk : BBGMSK P d ℓ) (s : ZMod (P.G₀.order d)) : Game :=
      bbgExp P isElemT A d (bbgSimOracleZ P n msk targetID) n st₀
        (encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk)))
        (fun m => PMF.pure (bbgWordCTOfScalar P msk targetID s m)) bit
    CloseTo
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun α =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun β =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
            (ProbComp.eval (OracleComp.replicate ℓ (P.G₀.sampleExp n d))).bind fun hs =>
              realBody ⟨α, β, δ, fun i : Fin ℓ => (hs.getD i.val 0 : ZMod (P.G₀.order d))⟩)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun β' =>
            (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ' =>
              (ProbComp.eval (OracleComp.replicate ℓ (P.G₀.sampleExp n d))).bind fun γ =>
                simFixedBody (bbgImplicitMSK P α β' δ'
                  (fun i : Fin ℓ => (γ.getD i.val 0 : ZMod (P.G₀.order d)))
                  (targetID.map Nat.cast)) s)
      ((6 + 2 * ℓ + 2 * (Q₁ + Q₂) : ℕ) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
  intro rb sb
  set U := PMF.uniformOfFintype (ZMod (P.G₀.order d))
  set Uℓ := PMF.uniformOfFintype (Fin ℓ → ZMod (P.G₀.order d))
  set Sℓ := ProbComp.eval (OracleComp.replicate ℓ (P.G₀.sampleExp n d))
  set ε : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ n)⁻¹
  let toFin (xs : List ℕ) : Fin ℓ → ZMod (P.G₀.order d) := fun i => (xs.getD i.val 0 : ZMod _)
  let imp α β' δ' γ : BBGMSK P d ℓ := bbgImplicitMSK P α β' δ' γ (targetID.map Nat.cast)
  let uBody (mkO : BBGMSK P d ℓ → Unit × List Bool → ProbComp (List Bool)) (msk : BBGMSK P d ℓ) :=
    bbgExp P isElemT A d (mkO msk) n st₀
      (encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk)))
      (fun m => U.map fun s => bbgWordCTOfScalar P msk targetID s m) bit
  let G1 := U.bind fun α => U.bind fun β => U.bind fun δ => Sℓ.bind fun hs => rb ⟨α, β, δ, toFin hs⟩
  let G2 := U.bind fun α => U.bind fun β => U.bind fun δ => Uℓ.bind fun h => rb ⟨α, β, δ, h⟩
  let G4 := U.bind fun α => U.bind fun β' => U.bind fun δ' =>
    Uℓ.bind fun γ => uBody (bbgRealOracleZ P n · targetID) (imp α β' δ' γ)
  let G6 := U.bind fun α => U.bind fun s => U.bind fun β' => U.bind fun δ' =>
    Uℓ.bind fun γ => sb (imp α β' δ' γ) s
  let G7 := U.bind fun α => U.bind fun s => U.bind fun β' => U.bind fun δ' =>
    Sℓ.bind fun γ => sb (imp α β' δ' (toFin γ)) s
  have h1 := Game.closeTo_iff_advantage_le.2 (P.G₀.advantage_bind_sampleExp_triple_le n d
    fun α β δ => Sℓ.bind fun hs => rb ⟨α, β, δ, toFin hs⟩)
  have h2 : CloseTo G1 G2 ((ℓ : ℝ≥0∞) * ε) := by
    peel_binds α β δ
    exact closeTo_replicate_sampleExp P n d ℓ fun h => rb ⟨α, β, δ, h⟩
  have h3 : CloseTo G2 G4 ε := by
    dsimp only [G2, G4, imp]
    rw [← bind_uniform_bbgImplicitMSK P]
    peel_binds α β δ h
    exact closeTo_bbgExp_ct P isElemT A d _ n st₀ _
      (fun m => closeTo_sampleExp_map P n d fun s => bbgWordCTOfScalar P ⟨α, β, δ, h⟩ targetID s m)
      bit
  have h5 : CloseTo G4 G6 (((Q₁ + Q₂ : ℕ) : ℝ≥0∞) * (2 * ε)) := by
    rw [show G6 = U.bind fun α => U.bind fun β' => U.bind fun δ' => Uℓ.bind fun γ =>
        uBody (bbgSimOracleZ P n · targetID) (imp α β' δ' γ) by
      peel_binds α
      simp only [uBody, sb, bbgExp_map_ct]
      pmf_swap]
    peel_binds α β' δ' γ
    exact closeTo_bbgExp_oracle P isElemT A d (closeTo_realOracleZ_simOracleZ P n _ targetID)
      n st₀ _ _ bit (hQ₁ _) fun out₁ hout hv ct hct => by
        obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hct
        exact hQ₂ _ _ out₁ hout hv s
  have h7 : CloseTo G6 G7 ((ℓ : ℝ≥0∞) * ε) := by
    peel_binds α s β' δ'
    exact (closeTo_replicate_sampleExp P n d ℓ fun γ => sb (imp α β' δ' γ) s).symm
  have h8 := CloseTo.bind_right U fun α _ => CloseTo.bind_right U fun s _ =>
    (Game.closeTo_iff_advantage_le.2 (P.G₀.advantage_bind_sampleExp_pair_le n d
      fun β' δ' => Sℓ.bind fun γ => sb (imp α β' δ' (toFin γ)) s)).symm
  game_trans using [h1, h2, h3, h5, h7, h8]
  refine le_of_eq ?_
  simp only [ε, div_eq_mul_inv]
  push_cast
  ring

/-- Encoded length bound for a word-level `BBGWordMPK` converted from a typed `BBGMPK`. -/
theorem bbgWordMPKOfTyped_length_le {d : P.G₀.Desc} {ℓ LD EL : ℕ}
    (hdesc : (P.G₀.encDesc d).length ≤ LD)
    (hE₀ : ∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ EL)
    (hE₁ : ∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ EL)
    (mpk : BBGMPK P d ℓ) :
    (encBBGWordMPK P (bbgWordMPKOfTyped P mpk)).length ≤
      2 * LD + 1 + (2 * EL + 1 + (2 * EL + 1 + (2 * EL + 1 +
        (2 * (ℓ * (2 * EL + 1)) + 1 + (2 * EL + 1 + ℓ * (2 * EL + 1)))))) := by
  have h1 := hE₁ mpk.u₁
  have h2 := hE₀ mpk.g₂
  have h3 := hE₀ mpk.h₀Zero
  have h4 := hE₁ mpk.h₀One
  have hlist {α : Type} (f : Fin ℓ → α) (e : α → List Bool) (he : ∀ x, (e x).length ≤ EL) :
      (encList encBits (List.ofFn fun i => e (f i))).length ≤ ℓ * (2 * EL + 1) := by
    simpa using length_encList_le encBits (List.ofFn fun i => e (f i)) fun w hw => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact he _
  have h5 := hlist mpk.hsZero (P.G₀.encode d) hE₀
  have h6 := hlist mpk.hsOne (P.G₁.encode d) hE₁
  rw [encBBGWordMPK_apply]
  dsimp only [bbgWordMPKOfTyped]
  enc_len

/-- Encoded length bound for a word-level `BBGWordCT` built from typed group elements. -/
theorem bbgWordCT_length_le {d : P.G₀.Desc} {EL : ℕ}
    (hE₁ : ∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ EL)
    (hET : ∀ x : P.GT.Carrier d, (P.GT.encode d x).length ≤ EL)
    (c₀ c₁ : P.G₁.Carrier d) (c₂ : P.GT.Carrier d) :
    (encBBGWordCT ⟨P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂⟩).length ≤
      2 * EL + 1 + (2 * EL + 1 + EL) := by
  have h1 := hE₁ c₀
  have h2 := hE₁ c₁
  have h3 := hET c₂
  rw [encBBGWordCT_apply]
  enc_len

private theorem eval_bbgWordRealBody_eq (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    {ℓ : ℕ} (α β δ : ℕ) (hs : List ℕ) (hlen : hs.length = ℓ) (st₀ : List Bool)
    (targetID : List ℕ) :
    let mskW : BBGWordMSK P := ⟨d, α, β, δ, hs⟩
    let mpkW := bbgWordMPKOf P d α β δ hs
    let msk : BBGMSK P d ℓ :=
      ⟨α, β, δ, fun i : Fin ℓ => (hs.getD i.val 0 : ZMod (P.G₀.order d))⟩
    bbgExp P isElemT A d (bbgWordRealKeyOracle P n mskW targetID) n st₀ (encBBGWordMPK P mpkW)
      (fun m => ProbComp.eval (bbgWordEncrypt P n mpkW targetID m)) bit =
    bbgExp P isElemT A d (bbgRealOracleZ P n msk targetID) n st₀
      (encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk)))
      (fun m => (ProbComp.eval (P.G₀.sampleExp n d)).map fun s : ℕ =>
        bbgWordCTOfScalar P msk targetID s m) bit := by
  subst hlen
  have hmskEq : bbgTypedMSKOf P ⟨d, α, β, δ, hs⟩ =
      ⟨α, β, δ, fun i : Fin hs.length => (hs.getD i.val 0 : ZMod (P.G₀.order d))⟩ := by
    unfold bbgTypedMSKOf
    congr 1
    funext i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  have hmpkEq : bbgWordMPKOf P d α β δ hs =
      bbgWordMPKOfTyped P (bbgMPKOf P ⟨α, β, δ,
        fun i : Fin hs.length => (hs.getD i.val 0 : ZMod (P.G₀.order d))⟩) := by
    rw [bbgWordMPKOf_eq, hmskEq]
  have horEq : bbgWordRealKeyOracle P n ⟨d, α, β, δ, hs⟩ targetID =
      bbgRealOracleZ P n ⟨α, β, δ,
        fun i : Fin hs.length => (hs.getD i.val 0 : ZMod (P.G₀.order d))⟩ targetID := by
    funext req
    simp only [bbgWordRealKeyOracle, bbgRealOracleZ, bbgWordSecretKey_eq, hmskEq]
  have hctEq (m : List Bool) :
      ProbComp.eval (bbgWordEncrypt P n (bbgWordMPKOf P d α β δ hs) targetID m) =
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun s : ℕ =>
        bbgWordCTOfScalar P ⟨α, β, δ,
          fun i : Fin hs.length => (hs.getD i.val 0 : ZMod (P.G₀.order d))⟩ targetID s m := by
    rw [hmpkEq]
    simp only [bbgWordEncrypt, ProbComp.eval_map, bbgWordEncryptDet]
    refine congrArg (fun f => (ProbComp.eval (P.G₀.sampleExp n d)).map f) (funext fun s => ?_)
    rw [show (bbgWordMPKOfTyped P _).desc = d from rfl, cappedAddFold_hash₁]
    simp only [bbgWordMPKOfTyped, P.pairEncoded_encode, PrimeOrderGroupFamily.Companion.toFamily,
      P.G₁.smul_encode, P.GT.smul_encode, bbgWordCTOfScalar]
  dsimp only
  rw [show (fun m => ProbComp.eval (bbgWordEncrypt P n (bbgWordMPKOf P d α β δ hs) targetID m)) = _
      from funext hctEq, hmpkEq, horEq]

private theorem eval_bbgWordSelectiveExperiment_eq {depth : ℕ → ℕ}
    (gen : ℕ → ProbComp P.G₀.Desc) (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A bit n) =
      (ProbComp.eval (gen n)).bind fun d => (ProbComp.eval (A.target n)).bind fun t =>
        (decodeValidBBGID (P.G₀.order d) (depth n) t.1).elim (PMF.pure false) fun targetID =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun α =>
            (ProbComp.eval (P.G₀.sampleExp n d)).bind fun β =>
              (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
                (ProbComp.eval (OracleComp.replicate (depth n) (P.G₀.sampleExp n d))).bind fun hs =>
                  let msk : BBGMSK P d (depth n) :=
                    ⟨α, β, δ, fun i : Fin (depth n) => (hs.getD i.val 0 : ZMod (P.G₀.order d))⟩
                  bbgExp P isElemT A d (bbgRealOracleZ P n msk targetID) n t.2
                    (encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk)))
                    (fun m => (ProbComp.eval (P.G₀.sampleExp n d)).map fun s : ℕ =>
                      bbgWordCTOfScalar P msk targetID s m) bit := by
  have hdesc (d : P.G₀.Desc) (α β δ : ℕ) (hs : List ℕ) : (bbgWordMPKOf P d α β δ hs).desc = d :=
    rfl
  simp only [bbgWordSelectiveExperiment, bbgWordSetup, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, hdesc]
  pmf_swap with d t
  cases decodeValidBBGID (P.G₀.order d) (depth n) t.1 with
  | none => simp [Option.elim_none, ProbComp.eval_pure, PMF.bind_const]
  | some targetID =>
    simp only [Option.elim_some, ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_pure]
    peel_binds α β δ
    refine PMF.bind_congr_on_support _ _ _ fun hs hhs => ?_
    exact eval_bbgWordRealBody_eq P isElemT A bit n d α β δ hs
      ((ProbComp.mem_support_replicate_iff _ _ _).mp hhs).1 t.2 targetID

private theorem bdheRealGame_bbgWordSelectiveToBDHE_eq {depth : ℕ → ℕ}
    (gen : ℕ → ProbComp P.G₀.Desc)
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ)
    (hdepth_pos : 1 ≤ depth n) :
    BGWBroadcastEnc.bdheRealGame P depth (fun n => ProbComp.eval (gen n))
        (bbgWordSelectiveToBDHE P isElemT A bit) n =
      (ProbComp.eval (gen n)).bind fun d => (ProbComp.eval (A.target n)).bind fun t =>
        (decodeValidBBGID (P.G₀.order d) (depth n) t.1).elim (PMF.pure false) fun targetID =>
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
            (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun s =>
              (ProbComp.eval (P.G₀.sampleExp n d)).bind fun β' =>
                (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ' =>
                  (ProbComp.eval (OracleComp.replicate (depth n) (P.G₀.sampleExp n d))).bind
                    fun γ =>
                      let msk := bbgImplicitMSK P α β' δ'
                        (fun i : Fin (depth n) => (γ.getD i.val 0 : ZMod (P.G₀.order d)))
                        (targetID.map Nat.cast)
                      bbgExp P isElemT A d (bbgSimOracleZ P n msk targetID) n t.2
                        (encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk)))
                        (fun m => PMF.pure (bbgWordCTOfScalar P msk targetID s m)) bit := by
  have hℓ := hdepth_pos
  simp only [BGWBroadcastEnc.bdheRealGame, BGWBroadcastEnc.sessionKey, P.pair_generator,
    PMF.monad_bind_eq_bind, eval_bbgWordSelectiveToBDHE_eq P hℓ, bbgSimRun]
  peel_binds d
  pmf_swap with t
  cases hdec : decodeValidBBGID (P.G₀.order d) (depth n) t.1 with
  | none => simp [PMF.bind_const]
  | some targetID =>
    obtain ⟨_, _, htRange⟩ := decodeValidBBGID_eq_some_iff.mp hdec
    simp only [Option.elim_some]
    peel_binds α s β' δ' γ
    have hlen : γ.length = depth n := ((ProbComp.mem_support_replicate_iff _ _ _).mp γ_mem).1
    have hγZ : (fun i : Fin (depth n) => (γ[i.val]'(by omega) : ZMod (P.G₀.order d))) =
        fun i : Fin (depth n) => (γ.getD i.val 0 : ZMod (P.G₀.order d)) := by
      funext i
      simp [List.getD_eq_getElem?_getD, show i.val < γ.length by omega]
    let g₁P := BGWBroadcastEnc.bdheG₁Powers P d (depth n) α
    let mpkW := bbgSimMPKWord P d (depth n) g₁P (P.G₁.toFamily.powerTable d (depth n) α)
      β' δ' γ targetID
    have hmpkEq := bbgSimMPKWord_eq P hℓ α β' δ' γ hlen targetID
    have hctEq (m : List Bool) := bbgSimCTWord_eq P (n := n) hℓ α s β' δ' γ hlen targetID mpkW m
    simp only [hγZ] at hmpkEq hctEq
    have horEq : bbgSimKeyOracleWord P ⟨n, d, depth n, g₁P, mpkW, β', δ', γ, targetID⟩ =
        bbgSimOracleZ P n (bbgImplicitMSK P α β' δ'
          (fun i : Fin (depth n) => (γ.getD i.val 0 : ZMod (P.G₀.order d)))
          (targetID.map Nat.cast)) targetID := by
      funext req
      simp only [bbgSimKeyOracleWord, bbgSimOracleZ]
      cases hq : decodeValidBBGID (P.G₀.order d) (depth n) req.2 with
      | none => rfl
      | some ids =>
        simp only [Option.elim_some]
        by_cases hnp : (!ids.isPrefixOf targetID) = true
        · have hnp' : ¬ (ids <+: targetID) := by
            simpa [← List.isPrefixOf_iff_prefix] using hnp
          have ⟨_, hidsLen, hidsRange⟩ := decodeValidBBGID_eq_some_iff.mp hq
          simp only [hnp, ↓reduceIte]
          congr 1
          funext r'
          have hk := bbgSimKeyWord_eq P (n := n) hℓ α β' δ' γ hlen htRange hidsLen hidsRange hnp' r'
          simp only [hγZ] at hk
          rw [show mpkW = _ from hmpkEq]
          exact congrArg encBBGWordSK hk
        · simp [hnp]
    dsimp only [g₁P, mpkW] at hctEq horEq
    simp only [horEq, hctEq]
    simp only [hmpkEq, bbgWordCTOfScalar]

/-- **Pointwise selective-to-BDHE distribution closeness bound** at fixed security parameter `n`,
challenge bit `bit`, and stage query caps `(Q₁, Q₂)`: whenever `A.choose` and valid `A.guess`
invocations on supported setup descriptors and encoded `BBG '05` master public keys / ciphertexts
stay within `Q₁` and `Q₂` queries respectively, the advantage between the selective experiment and
`BGWBroadcastEnc.bdheRealGame` of `bbgWordSelectiveToBDHE` is at most
`(6 + 2 * depth n + 2 * (Q₁ + Q₂)) / 2 ^ n`. -/
theorem advantage_bbgWord_bdheReal_le {depth : ℕ → ℕ}
    {gen : ℕ → ProbComp P.G₀.Desc} {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) (hdepth_pos : 1 ≤ depth n)
    (bit : Bool) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∀ t ∈ (ProbComp.eval (A.target n)).support,
      ∀ msk : BBGMSK P d (depth n),
        (A.choose n t.2
          (encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk)))).IsQueryBounded Q₁)
    (hQ₂ : ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∀ t ∈ (ProbComp.eval (A.target n)).support,
      ∀ (msk : BBGMSK P d (depth n))
        (O : Unit × List Bool → StateT Unit PMF (List Bool))
        (out₁ : Encryption.ChoiceOut (List Bool)),
        (out₁, ()) ∈ (ProbOracleComp.runWith O (A.choose n t.2
          (encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk)))) ()).support →
        isElemT (d, out₁.msg₀) = true → isElemT (d, out₁.msg₁) = true →
        ∀ (c₀ c₁ : P.G₁.Carrier d) (c₂ : P.GT.Carrier d),
          (A.guess n out₁.state
            (encBBGWordCT ⟨P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂⟩)).IsQueryBounded
            Q₂) :
    Game.advantage
      (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A bit n))
      (BGWBroadcastEnc.bdheRealGame P depth (fun n => ProbComp.eval (gen n))
        (bbgWordSelectiveToBDHE P isElemT A bit) n) ≤
      ((6 + 2 * depth n + 2 * (Q₁ + Q₂) : ℕ) : ℝ≥0) / 2 ^ n := by
  rw [← Game.closeTo_iff_advantage_le, eval_bbgWordSelectiveExperiment_eq,
    bdheRealGame_bbgWordSelectiveToBDHE_eq P gen isElemT A bit n hdepth_pos]
  peel_binds d t
  cases decodeValidBBGID (P.G₀.order d) (depth n) t.1 with
  | none => exact (CloseTo.refl _).mono zero_le
  | some targetID =>
    refine (closeTo_bbgWord_target_core P isElemT A bit n d t.2 targetID
      (fun msk => hQ₁ d d_mem t t_mem msk)
      (fun msk O out₁ hout hv s => by
        obtain ⟨x, hx⟩ : ∃ x, P.GT.encode d x = if bit then out₁.msg₁ else out₁.msg₀ := by
          cases bit <;> exact hTsound d _ (by simp_all)
        have hmem : (out₁, ()) ∈ (ProbOracleComp.runWith
            (fun q (s : Unit) => (ProbComp.eval (O q)).map (·, s))
            (A.choose n t.2 (encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk))))
              ()).support := by
          rw [ProbOracleComp.runWith_memoryless, OracleComp.evalWith_eq_interpret,
            ← ProbOracleComp.eval_run, PMF.mem_support_map_iff]
          exact ⟨out₁, hout, rfl⟩
        have hguess := hQ₂ d d_mem t t_mem msk _ out₁ hmem (by simp_all) (by simp_all)
          (s • P.G₁.generator d)
          (s • bbgHash₁ P (bbgMPKOf P msk) (targetID.map Nat.cast))
          (s • P.pair d (bbgMPKOf P msk).g₂ (bbgMPKOf P msk).u₁ + x)
        rw [← P.GT.add_encode, hx] at hguess
        exact hguess)).mono ?_
    rw [ENNReal.coe_div (pow_ne_zero _ two_ne_zero), div_eq_mul_inv]
    simp only [ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat, le_rfl]

private theorem exists_advantage_bbgWord_bdheReal_le {depth : ℕ → ℕ}
    (hdepth_pos : ∀ n, 1 ≤ depth n) (hdepth_poly : PolynomiallyBounded depth)
    {gen : ℕ → ProbComp P.G₀.Desc}
    (hgen : ∃ c k, ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n bit,
      Game.advantage
        (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A bit n))
        (BGWBroadcastEnc.bdheRealGame P depth (fun n => ProbComp.eval (gen n))
          (bbgWordSelectiveToBDHE P isElemT A bit) n) ≤
        (p n : ℝ≥0) / 2 ^ n := by
  obtain ⟨cG, kG, hG⟩ := hgen
  obtain ⟨cD, kD, hD⟩ := polynomiallyBounded_iff_le.mp hdepth_poly
  obtain ⟨c₀, k₀, hE₀⟩ := P.G₀.exists_length_encode_le
  obtain ⟨cE, kE, hE₁⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cF, kF, hET⟩ := P.GT.toFamily.exists_length_encode_le
  let LD (n : ℕ) := cG * (n + 1) ^ kG
  let Dp (n : ℕ) := cD * (n + 1) ^ kD
  let E (n : ℕ) := c₀ * (LD n + 1) ^ k₀ + cE * (LD n + 1) ^ kE + cF * (LD n + 1) ^ kF
  let MpkL (n : ℕ) := 2 * LD n + 1 + (2 * E n + 1 + (2 * E n + 1 + (2 * E n + 1 +
      (2 * (Dp n * (2 * E n + 1)) + 1 + (2 * E n + 1 + Dp n * (2 * E n + 1))))))
  let CtL (n : ℕ) := 2 * E n + 1 + (2 * E n + 1 + E n)
  obtain ⟨Q₁, Q₂, hQ₁p, hQ₂p, hQ⟩ :=
    hA.exists_poly_query_bounds (pkLen := MpkL) (ctLen := CtL) (by fun_prop) (by fun_prop)
  refine ⟨fun n => 6 + 2 * Dp n + 2 * (Q₁ n + Q₂ n), by fun_prop, fun n bit => ?_⟩
  have hEL {d : P.G₀.Desc} (hd : d ∈ (ProbComp.eval (gen n)).support) :
      (P.G₀.encDesc d).length ≤ LD n ∧
        (∀ x, (P.G₀.encode d x).length ≤ E n) ∧
        (∀ x, (P.G₁.encode d x).length ≤ E n) ∧
        (∀ x, (P.GT.encode d x).length ≤ E n) := by
    have hdesc : (P.G₀.encDesc d).length ≤ LD n := hG n d hd
    have hmono (c k : ℕ) : c * ((P.G₀.encDesc d).length + 1) ^ k ≤ c * (LD n + 1) ^ k := by gcongr
    refine ⟨hdesc, fun x => (hE₀ d x).trans ((hmono c₀ k₀).trans (by dsimp only [E]; omega)),
      fun x => (hE₁ d x).trans ((hmono cE kE).trans (by dsimp only [E]; omega)),
      fun x => (hET d x).trans ((hmono cF kF).trans (by dsimp only [E]; omega))⟩
  have hmpk {d : P.G₀.Desc} (hd : d ∈ (ProbComp.eval (gen n)).support)
      (msk : BBGMSK P d (depth n)) :
      (encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk))).length ≤ MpkL n := by
    obtain ⟨hdesc, h0, h1, -⟩ := hEL hd
    have hℓle : depth n ≤ Dp n := hD n
    refine (bbgWordMPKOfTyped_length_le P hdesc h0 h1 _).trans ?_
    dsimp only [MpkL]
    gcongr
  refine (advantage_bbgWord_bdheReal_le P hTsound A n (hdepth_pos n) bit (Q₁ n) (Q₂ n)
    (fun d hd t ht msk => (hQ n n le_rfl t ht _ (hmpk hd msk)).1)
    fun d hd t ht msk O out₁ hmem _ _ c₀ c₁ c₂ => by
      obtain ⟨-, -, h1, hT'⟩ := hEL hd
      exact (hQ n n le_rfl t ht _ (hmpk hd msk)).2 () O out₁ () hmem _
        (bbgWordCT_length_le P h1 hT' c₀ c₁ c₂)).trans ?_
  have hℓle : depth n ≤ Dp n := hD n
  dsimp only
  gcongr

/-- **Concrete selective-ID reduction bound for word-level BBG '05 HIBE**: an intermediate
selective-ID step targeting the novel asymmetric `BGWBroadcastEnc.DecisionBDHEHard` games (not
the cited [BonehBoyenGoh2005] symmetric `ℓ`-BDHE or adaptive-ID theorem; remaining gaps tracked in
`#5293` and `#5739`). For a PPT selective adversary `A`, a group generator `gen` with support-scoped
polynomially bounded descriptor length, and a polynomially bounded positive depth schedule `depth`,
the selective advantage of `A` against `bbgWordSelectiveExperiment` is at most the sum of the two
`BGWBroadcastEnc.DecisionBDHEHard` advantages of `bbgWordSelectiveToBDHE P isElemT A false` and
`… true`, plus `2 * p n / 2 ^ n` for a polynomially bounded `p`. -/
theorem exists_advantage_bbgWordHIBE_le {depth : ℕ → ℕ}
    (hdepth_pos : ∀ n, 1 ≤ depth n) (hdepth_poly : PolynomiallyBounded depth)
    {gen : ℕ → ProbComp P.G₀.Desc}
    (hgen : ∃ c k, ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k)
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
      Game.advantage
        (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A false n))
        (ProbComp.eval (bbgWordSelectiveExperiment P depth gen isElemT A true n)) ≤
      Game.advantage
          (BGWBroadcastEnc.bdheRealGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A false) n)
          (BGWBroadcastEnc.bdheRandomGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A false) n) +
        Game.advantage
          (BGWBroadcastEnc.bdheRealGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A true) n)
          (BGWBroadcastEnc.bdheRandomGame P depth (fun n => ProbComp.eval (gen n))
            (bbgWordSelectiveToBDHE P isElemT A true) n) +
        ((p n : ℝ≥0) / 2 ^ n + (p n : ℝ≥0) / 2 ^ n) := by
  obtain ⟨p, hp, hle⟩ :=
    exists_advantage_bbgWord_bdheReal_le P hdepth_pos hdepth_poly hgen hTsound hA
  refine ⟨p, hp, fun n => ?_⟩
  set setup : ℕ → PMF P.G₀.Desc := fun n => ProbComp.eval (gen n)
  set R : Bool → Game := fun bit =>
    BGWBroadcastEnc.bdheRealGame P depth setup (bbgWordSelectiveToBDHE P isElemT A bit) n
  set W : Bool → Game := fun bit =>
    BGWBroadcastEnc.bdheRandomGame P depth setup (bbgWordSelectiveToBDHE P isElemT A bit) n
  have hW : W false = W true :=
    bdheRandomGame_bbgWordSelectiveToBDHE_false_eq_true P isElemT hTsound A setup n
  game_trans [R false, W false, W true, R true] using
    [hle n false, le_rfl, hW, le_rfl, hle n true]

/-- Intermediate selective-ID IND-sID-CPA security step for word-level BBG '05 HIBE under the novel
asymmetric `BGWBroadcastEnc.DecisionBDHEHard` assumption — this is **not** the cited
[BonehBoyenGoh2005] theorem (which uses symmetric `ℓ`-BDHE; symmetric-pairing reduction and
adaptive-ID security remain open under `#5293` and `#5739`). For a group generator `gen` with
support-scoped polynomially bounded descriptor length and a positive polynomially bounded depth
schedule `depth` under which `BGWBroadcastEnc.DecisionBDHEHard P (fun n => ProbComp.eval (gen n))`
holds, and a polynomial-time `G_T` membership test `isElemT` admitting only encoded `G_T` elements,
`bbgWordSelectiveExperiment` is asymptotically IND-sID-CPA secure against all uniform strict
(oracle) PPT selective adversaries. -/
theorem bbgWordHIBE_selective_of_decisionBDHEHard {depth : ℕ → ℕ}
    (hdepth_pos : ∀ n, 1 ≤ depth n) (hdepth_poly : PolynomiallyBounded depth)
    {gen : ℕ → ProbComp P.G₀.Desc}
    (hgen : ∃ c k, ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      (P.G₀.encDesc d).length ≤ c * (n + 1) ^ k)
    (hBDHE : BGWBroadcastEnc.DecisionBDHEHard P fun n => ProbComp.eval (gen n))
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d)) :
    BBGWordSelectiveSecure P depth gen isElemT := by
  intro A hA
  obtain ⟨p, hp, hle⟩ :=
    exists_advantage_bbgWordHIBE_le P hdepth_pos hdepth_poly hgen hTsound hA
  have h₀ := hBDHE depth hdepth_poly hdepth_pos _ (isPPT_bbgWordSelectiveToBDHE P hT hA false)
  have h₁ := hBDHE depth hdepth_poly hdepth_pos _ (isPPT_bbgWordSelectiveToBDHE P hT hA true)
  negligible using hle

end SecurityProof

end Cslib.Crypto.BBGHIBE
