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
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.UniformRelabel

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
  have hex : ∃ i ∈ List.range ids.length, decide (ids.getD i 0 ≠ target.getD i 0) = true := by
    by_contra hall
    have heq {i} (hi : i < ids.length) : ids.getD i 0 = target.getD i 0 := by
      simpa using fun h => hall ⟨i, List.mem_range.mpr hi, h⟩
    by_cases hlen : ids.length ≤ target.length
    · refine hnp (List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp [hlen]) fun i hi _ => ?_))
      simpa [List.getD_eq_getElem?_getD, hi, lt_of_lt_of_le hi hlen] using heq hi
    · have htlt : target.length < ids.length := by omega
      have hz := heq htlt
      simp only [List.getD_eq_getElem?_getD, htlt, getElem?_pos, List.getElem?_eq_none le_rfl,
        Option.getD_some, Option.getD_none] at hz
      exact Nat.ne_of_gt (hpos _ (List.getElem_mem htlt)) hz
  have hlt := List.findIdx_lt_length.mpr hex
  exact ⟨by simpa [firstDiffIdxNat] using hlt,
    by simpa [firstDiffIdxNat] using List.findIdx_getElem (w := hlt)⟩

@[local fun_prop]
private theorem computableInPolyTime_firstDiffIdxNat {γ : Type} {encIn : γ ↪ List Bool}
    {ids target : γ → List ℕ} (hi : ComputableInPolyTime ids encIn (encList encNat))
    (ht : ComputableInPolyTime target encIn (encList encNat)) :
    ComputableInPolyTime (fun a => firstDiffIdxNat (ids a) (target a)) encIn encUnary :=
  ComputableInPolyTime.findIdxWithInput (by realize_ppt) (by realize_ppt)

@[local fun_prop]
private theorem computableInPolyTime_isPrefixOf_nat {γ : Type} {encIn : γ ↪ List Bool}
    {a b : γ → List ℕ} (ha : ComputableInPolyTime a encIn (encList encNat))
    (hb : ComputableInPolyTime b encIn (encList encNat)) :
    ComputableInPolyTime (fun x => (a x).isPrefixOf (b x)) encIn encBool := by
  rw [show (fun x => (a x).isPrefixOf (b x)) = fun x => (b x).take (a x).length == a x from
    funext fun x => by
      rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take, beq_iff_eq,
        eq_comm]]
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
        let ctOpt ← bbgWordEncrypt P n mpk targetID (if bit then out₁.msg₁ else out₁.msg₀)
        ctOpt.elim (return false) fun ct =>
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
  realize_ppt [bbgSimMPKWord]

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
  have hhs (idx : α × ℕ → ℕ) (hidx : ComputableInPolyTime idx (encProd encIn encUnary) encUnary) :=
    ComputableInPolyTime.listGetD_dyn (list := fun p : α × ℕ => (c p.1).mpk.hsZero) (index := idx)
      (fallback := fun p => P.G₀.encode (c p.1).groupParameters 0) (by fun_prop) hidx (by fun_prop)
  have : ComputableInPolyTime (fun a => (List.range (ids a).length).map fun i => P.G₀.smul
      ((c a).groupParameters, (ids a).getD i 0,
        (c a).mpk.hsZero.getD i (P.G₀.encode (c a).groupParameters 0)))
      encIn (encList encBits) :=
    ComputableInPolyTime.mapWithInput (by realize_ppt) (by
      have := hhs Prod.snd (by fun_prop)
      realize_ppt)
  exact encBBGWordSK_mk_polyTime (by realize_ppt) (by realize_ppt)
    (ComputableInPolyTime.mapWithInput (by realize_ppt) (by
      have := hhs (fun p => (ids p.1).length + p.2) (by realize_ppt)
      realize_ppt))

private theorem isPPTOn_bbgSimKeyOracleWord :
    IsPPTOn (encProd (encBBGSimCaller P) (encProd encUnit encBits)) encBits
      (fun p => bbgSimKeyOracleWord P p.1 p.2) := by
  realize_ppt [bbgSimKeyOracleWord]

/-- **Uniform strict-PPT certificate for `bbgWordSelectiveToBDHE`**: for a polynomial-time `G_T`
membership test `isElemT` and a uniform strict (oracle) PPT selective adversary `A`, the
`BGWBroadcastEnc.BDHEAdversary` reduction `bbgWordSelectiveToBDHE P isElemT A bit` is uniform
strict PPT. -/
theorem isPPT_bbgWordSelectiveToBDHE {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) (bit : Bool) :
    (bbgWordSelectiveToBDHE P isElemT A bit).IsPPT := by
  have := hA.target
  have := hA.choose
  have := hA.guess
  have := isPPTOn_bbgSimKeyOracleWord P
  let EBody := encProd (encProd (encBBGSimCaller P) encBits) (encProd encBits encBits)
  have hguess : IsPPTOn (encProd EBody (Encryption.encChoiceOut encBits)) encBool
      fun p => (A.guess p.1.1.1.secParam p.2.state (encBBGWordCT (bbgSimCTWord P p.1.1.1
        p.1.2.1 p.1.2.2 (if bit then p.2.msg₁ else p.2.msg₀)))).run
        (bbgSimKeyOracleWord P p.1.1.1) := by
    have : ComputableInPolyTime (fun p : _ × Encryption.ChoiceOut (List Bool) =>
        bbgSimCTWord P p.1.1.1 p.1.2.1 p.1.2.2 (if bit then p.2.msg₁ else p.2.msg₀))
        (encProd EBody (Encryption.encChoiceOut encBits)) encBBGWordCT := by
      cases bit <;> realize_ppt [bbgSimCTWord]
    realize_oracle_ppt
  have : IsPPTOn EBody encBool fun p => bbgSimBody P isElemT A bit p.1.1 p.1.2 p.2.1 p.2.2 :=
    (by realize_oracle_ppt : IsPPTOn EBody (Encryption.encChoiceOut encBits) fun p =>
      (A.choose p.1.1.secParam p.1.2 (encBBGWordMPK P p.1.1.mpk)).run
        (bbgSimKeyOracleWord P p.1.1)).bind_with
      (hguess.cond (by realize_ppt) (ComputableInPolyTime.const false).isPPTOn)
  realize_ppt [BGWBroadcastEnc.BDHEAdversary.IsPPT, bbgWordSelectiveToBDHE, bbgSimSample]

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

private noncomputable def bbgWordCTOfScalar {d : P.G₀.Desc} {ℓ : ℕ} (msk : BBGMSK P d ℓ)
    (targetID : List ℕ) (s : ZMod (P.G₀.order d)) (m : List Bool) : BBGWordCT :=
  ⟨P.G₁.encode d (s • P.G₁.generator d),
   P.G₁.encode d (s • bbgHash₁ P (bbgMPKOf P msk) (targetID.map Nat.cast)),
   P.GT.toFamily.add (d,
     P.GT.encode d (s • P.pair d (bbgMPKOf P msk).g₂ (bbgMPKOf P msk).u₁), m)⟩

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
    (w : ℕ → List Bool) (v : Fin ℓ → F.Carrier d) (hw : ∀ i : Fin ℓ, w i.val = F.encode d (v i)) :
    F.cappedAddFold (F.elemLenBound d) d (F.encode d 0) ((List.range ℓ).map w) =
      F.encode d (∑ i : Fin ℓ, v i) := by
  rw [List.map_range_eq_ofFn, show (List.ofFn fun i : Fin ℓ => w i.val) =
      (List.ofFn v).map (F.encode d) by simp [List.map_ofFn, Function.comp_def, hw],
    F.cappedAddFold_eq_encode _ d (F.length_encode_le_elemLenBound d), zero_add, List.sum_ofFn]

private theorem bbgSimMPK_hash_eq (F : PrimeOrderGroupFamily) (d : F.Desc) {ℓ : ℕ}
    (α : ZMod (F.order d)) (powWords : List (List Bool))
    (hpow : ∀ k, 1 ≤ k → k ≤ ℓ →
      powWords.getD k [] = F.encode d (α ^ k • F.generator d))
    (δ' : ℕ) (γ targetID : List ℕ) :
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
        F.encode d (((γ.getD i.val 0 : ZMod (F.order d)) + α ^ (ℓ - i.val)) •
          F.generator d) := by
  refine ⟨?_, List.ext_getElem (by simp) fun i hi₁ _ => ?_⟩
  · rw [cappedAddFold_range_encode F d _
      (fun i : Fin ℓ => (bbgPadID ℓ (targetID.map Nat.cast) i * α ^ (ℓ - i.val)) • F.generator d)
      (fun i => by
        rw [hpow (ℓ - i.val) (by omega) (by omega), F.smul_encode, smul_smul,
          natCast_getD_eq_bbgPadID]),
      F.smul_encode, F.wordSub_encode, ← Finset.sum_smul, ← sub_smul]
  · simp only [List.length_map, List.length_range] at hi₁
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn,
      hpow (ℓ - i) (by omega) (by omega), F.smul_encode, F.add_encode, add_smul]

private theorem bbgSimMPKWord_eq {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α : ZMod (P.G₀.order d)) (β' δ' : ℕ) (γ targetID : List ℕ) :
    bbgSimMPKWord P d ℓ (BGWBroadcastEnc.bdheG₁Powers P d ℓ α) (P.G₁.toFamily.powerTable d ℓ α)
        β' δ' γ targetID =
      bbgWordMPKOfTyped P (bbgMPKOf P (bbgImplicitMSK P α (β' : ZMod (P.G₀.order d))
        (δ' : ZMod (P.G₀.order d)) (fun i : Fin ℓ => (γ.getD i.val 0 : ZMod (P.G₀.order d)))
        (targetID.map Nat.cast))) := by
  have h₀ := bbgSimMPK_hash_eq P.G₀ d (ℓ := ℓ) α _
    (fun k _ hk => BGWBroadcastEnc.getD_bdheG₁Powers P d ℓ α (by omega) (by omega)) δ' γ targetID
  have h₁ := bbgSimMPK_hash_eq P.G₁.toFamily d (ℓ := ℓ) α _
    (fun k _ hk => P.G₁.toFamily.getD_powerTable d ℓ α hk) δ' γ targetID
  exact BBGWordMPK.ext rfl
    (by simpa [bbgSimMPKWord, bbgWordMPKOfTyped, bbgMPKOf, bbgImplicitMSK] using
      P.G₁.toFamily.getD_powerTable d ℓ α hℓ)
    (by simp only [bbgSimMPKWord,
      BGWBroadcastEnc.getD_bdheG₁Powers P d ℓ α (k := ℓ) (by omega) (by omega),
      BGWBroadcastEnc.pkPow, P.G₀.smul_encode, P.G₀.add_encode, bbgWordMPKOfTyped, bbgMPKOf,
      bbgImplicitMSK, add_smul])
    h₀.1 h₀.2 h₁.1 h₁.2

private theorem bbgSimCTWord_eq {n : ℕ} {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α s : ZMod (P.G₀.order d)) (β' δ' : ℕ) (γ : List ℕ) (hγ : γ.length = ℓ)
    (targetID : List ℕ) (mpkW : BBGWordMPK P) (m : List Bool) :
    bbgSimCTWord P ⟨n, d, ℓ, BGWBroadcastEnc.bdheG₁Powers P d ℓ α, mpkW, β', δ', γ, targetID⟩
        (P.G₁.encode d (s • P.G₁.generator d))
        (P.GT.encode d ((s * α ^ (ℓ + 1)) • P.GT.generator d)) m =
      bbgWordCTOfScalar P (bbgImplicitMSK P α (β' : ZMod (P.G₀.order d)) (δ' : ZMod (P.G₀.order d))
        (fun i : Fin ℓ => (γ.getD i.val 0 : ZMod (P.G₀.order d))) (targetID.map Nat.cast))
        targetID s m := by
  subst hγ
  let msk := bbgImplicitMSK P α (β' : ZMod (P.G₀.order d)) (δ' : ZMod (P.G₀.order d))
    (fun i : Fin γ.length => (γ.getD i.val 0 : ZMod (P.G₀.order d))) (targetID.map Nat.cast)
  refine BBGWordCT.ext rfl ?_ ?_
  · have hC : (((δ' + PrimeOrderGroupFamily.dotProductNat (P.G₀.order d) targetID γ) %
        P.G₀.order d : ℕ) : ZMod _) = bbgIdSum msk.δ msk.h (targetID.map Nat.cast) := by
      rw [ZMod.natCast_mod, Nat.cast_add, natCast_add_dotProductNat_eq_bbgIdSum,
        bbgIdSum_implicit, bbgIdSum_eq_sum_padID]
      simp [List.getD_eq_getElem?_getD]
    simp [bbgSimCTWord, bbgWordCTOfScalar, PrimeOrderGroupFamily.Companion.toFamily,
      P.G₁.smul_encode, hC, bbgHash₁_mpkOf, smul_smul, mul_comm, msk]
  · simp only [bbgSimCTWord, bbgWordCTOfScalar,
      BGWBroadcastEnc.getD_bdheG₁Powers P d γ.length α (k := 1) (by omega) (by omega),
      BGWBroadcastEnc.pkPow, pow_one, P.pairEncoded_encode, P.pair_smul_generator_smul_generator,
      PrimeOrderGroupFamily.Companion.toFamily, P.GT.smul_encode, P.GT.add_encode,
      bbgMPKOf, bbgImplicitMSK, smul_smul, ← add_smul]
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
    · simp [List.getD_eq_getElem?_getD, h, hq.pos]
  have hdiffZ : (ids.getD j 0 : ZMod q) ≠ (targetID.getD j 0 : ZMod q) := fun h =>
    hdiff_nat (by
      rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt ids hi),
        Nat.mod_eq_of_lt (hlt targetID ht)] at h)
  exact ⟨hj_lt, hdiffZ, by
    rw [bbgFirstDiffInv, PrimeOrderGroupFamily.invModNat_cast
      (by rw [natCast_subModNat]; exact sub_ne_zero.mpr hdiffZ), natCast_subModNat]⟩

private theorem bbgSimKeyWord_eq {n : ℕ} {d : P.G₀.Desc} {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (α : ZMod (P.G₀.order d)) (β' δ' : ℕ) (γ : List ℕ) (hγ : γ.length = ℓ)
    {targetID ids : List ℕ}
    (ht : ∀ x ∈ targetID, 0 < x ∧ x < P.G₀.order d)
    (hi_len : ids.length ≤ ℓ) (hi : ∀ x ∈ ids, 0 < x ∧ x < P.G₀.order d)
    (hnp : ¬ (ids <+: targetID)) (r' : ℕ) :
    let msk := bbgImplicitMSK P α (β' : ZMod (P.G₀.order d)) (δ' : ZMod (P.G₀.order d))
      (fun i : Fin ℓ => (γ.getD i.val 0 : ZMod (P.G₀.order d))) (targetID.map Nat.cast)
    let j := firstDiffIdxNat ids targetID
    let inv := ((ids.getD j 0 : ZMod (P.G₀.order d)) - (targetID.getD j 0 : ZMod (P.G₀.order d)))⁻¹
    let c : BBGSimCaller P :=
      ⟨n, d, ℓ, BGWBroadcastEnc.bdheG₁Powers P d ℓ α,
       bbgWordMPKOfTyped P (bbgMPKOf P msk), β', δ', γ, targetID⟩
    bbgSimKeyWord P c ids r' =
      bbgWordSKOfTyped P (bbgSecretKey P msk (ids.map Nat.cast)
        ((r' : ZMod (P.G₀.order d)) - inv * α ^ (j + 1))) := by
  subst hγ
  intro msk j inv c
  obtain ⟨hj_lt, hdiffZ, hinv_cast⟩ := natCast_modInv_firstDiff (P.G₀.prime_order d) ht hi hnp
  have hjℓ : j < γ.length := lt_of_lt_of_le hj_lt hi_len
  let Δ (i : Fin γ.length) : ZMod (P.G₀.order d) :=
    bbgPadID γ.length (ids.map Nat.cast) i - bbgPadID γ.length (targetID.map Nat.cast) i
  have hpow (k : ℕ) : α ^ (j + 1) * α ^ (γ.length - k) = α ^ (γ.length - k + j + 1) := by
    rw [← pow_add, Nat.add_comm (j + 1), ← Nat.add_assoc]
  have hbdhe {k} (hk : k ≤ 2 * γ.length) (hne : k ≠ γ.length + 1) :
      (BGWBroadcastEnc.bdheG₁Powers P d γ.length α).getD k [] =
        P.G₀.encode d (α ^ k • P.G₀.generator d) :=
    BGWBroadcastEnc.getD_bdheG₁Powers P d γ.length α hk hne
  have hyj := hbdhe (k := j + 1) (by omega) (by omega)
  refine BBGWordSK.ext ?_ ?_ ?_ <;> dsimp only [bbgSimKeyWord, bbgWordSKOfTyped, bbgSecretKey, c]
  · rw [hbdhe (k := 1) (by omega) (by omega), hyj, cappedAddFold_hash₀, bbgHash₀_mpkOf,
      cappedAddFold_range_encode P.G₀ d _
        (fun i : Fin γ.length => (if i.val = j then (0 : ZMod (P.G₀.order d))
          else inv * Δ i * α ^ (γ.length - i.val + j + 1)) • P.G₀.generator d)
        (fun i => by
          by_cases hij : i.val = j
          · simp [hij, j]
          · rw [hbdhe (k := γ.length - i.val + j + 1) (by omega) (by omega)]
            simp [hij, P.G₀.smul_encode, ZMod.natCast_mod, hinv_cast, natCast_subModNat, smul_smul,
              Δ, inv, j, ← natCast_getD_eq_bbgPadID])]
    have hcross : (∑ i : Fin γ.length, if i.val = j then (0 : ZMod (P.G₀.order d))
        else inv * Δ i * α ^ (γ.length - i.val + j + 1)) =
        inv * α ^ (j + 1) * (∑ i : Fin γ.length, Δ i * α ^ (γ.length - i.val)) -
          α ^ (γ.length + 1) := by
      rw [eq_sub_iff_add_eq, Finset.mul_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hjℓ⟩ : Fin γ.length)),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j, hjℓ⟩ : Fin γ.length))]
      simp only [↓reduceIte, zero_add]
      rw [add_comm, mul_mul_mul_comm, show inv * Δ ⟨j, hjℓ⟩ = 1 by
          simp only [Δ, inv, j, ← natCast_getD_eq_bbgPadID,
            inv_mul_cancel₀ (sub_ne_zero.mpr hdiffZ)],
        one_mul, hpow, Nat.sub_add_cancel hjℓ.le]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun i hi => by
        simp only [show i.val ≠ j from fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h),
          ↓reduceIte, ← hpow]
        ring)
    rw [← Finset.sum_smul, hcross]
    simp only [P.G₀.smul_encode, P.G₀.add_encode, P.G₀.wordSub_encode, ZMod.natCast_mod,
      Nat.cast_mul, hinv_cast, smul_smul, ← add_smul, ← sub_smul, pow_one, Nat.cast_add,
      natCast_add_dotProductNat_eq_bbgIdSum, bbgIdSum_eq_sum_padID, msk, bbgImplicitMSK,
      List.getD_eq_getElem?_getD, Fin.isLt, getElem?_pos, Option.getD_some, inv, j]
    congr 2
    sum_ring [Δ, Fin.getElem_fin]
  · rw [show firstDiffIdxNat ids targetID = j from rfl, hyj]
    simp [P.G₀.smul_encode, P.G₀.wordSub_encode, hinv_cast, smul_smul, ← sub_smul, inv, j]
  · refine List.ext_getElem (by simp) fun m hm₁ _ => ?_
    have hkm : ids.length + m < γ.length := Nat.add_lt_of_lt_sub' (by simpa using hm₁)
    simp only [List.getElem_map, List.getElem_range, List.length_map, hkm, ↓reduceDIte]
    rw [show firstDiffIdxNat ids targetID = j from rfl, hyj,
      hbdhe (k := γ.length - (ids.length + m) + j + 1) (by omega) (by omega),
      ← hpow (ids.length + m)]
    simp only [bbgWordMPKOfTyped, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hkm, ↓reduceDIte,
      Option.getD_some, P.G₀.smul_encode, P.G₀.wordSub_encode, ZMod.natCast_mod, Nat.cast_mul,
      hinv_cast, bbgMPKOf, msk, bbgImplicitMSK, inv, j, smul_smul, ← sub_smul]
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
      (bbgExp P isElemT A d O n st₀ mpkWord ct₂ bit) ε :=
  CloseTo.bind_right _ fun out₁ _ => by
    by_cases hv : (isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁)) = true <;>
      simp only [hv, Bool.false_eq_true, ↓reduceIte]
    · exact (h _).bind_left _
    · exact (CloseTo.refl _).mono zero_le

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
  refine (CloseTo.trans
    (CloseTo.bind_right _ fun out₁ hout => by
      by_cases hv : (isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁)) = true <;>
        simp only [hv, Bool.false_eq_true, ↓reduceIte]
      · exact CloseTo.bind_right _ fun ct hct =>
          ProbOracleComp.closeTo_run_of_isQueryBounded O₁ O₂ (hQ₂ out₁ hout hv ct hct) h
      · exact (CloseTo.refl _).mono zero_le)
    ((ProbOracleComp.closeTo_run_of_isQueryBounded O₁ O₂ hQ₁ h).bind_left _)).mono
      (le_of_eq (by push_cast; ring))

private theorem bbgExp_map_ct {Γ : Type} (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (d : P.G₀.Desc)
    (O : Unit × List Bool → ProbComp (List Bool)) (n : ℕ) (st₀ mpkWord : List Bool)
    (μ : PMF Γ) (F : Γ → List Bool → BBGWordCT) (bit : Bool) :
    bbgExp P isElemT A d O n st₀ mpkWord (fun m => μ.map fun γ => F γ m) bit =
      μ.bind fun γ => bbgExp P isElemT A d O n st₀ mpkWord (fun m => PMF.pure (F γ m)) bit := by
  simp only [bbgExp]
  pmf_swap with out₁
  split_ifs <;> simp [pmf_norm]

private theorem bbgExp_bit_eq (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (d : P.G₀.Desc)
    (O : Unit × List Bool → ProbComp (List Bool)) (n : ℕ) (st₀ mpkWord : List Bool)
    (ctDist : List Bool → PMF BBGWordCT)
    (h : ∀ m₀ m₁, (isElemT (d, m₀) && isElemT (d, m₁)) = true → ctDist m₀ = ctDist m₁) :
    bbgExp P isElemT A d O n st₀ mpkWord ctDist false =
      bbgExp P isElemT A d O n st₀ mpkWord ctDist true := by
  simp only [bbgExp]
  peel_binds out₁
  by_cases hv : (isElemT (d, out₁.msg₀) && isElemT (d, out₁.msg₁)) = true
  · simp [hv, h _ _ hv]
  · simp [hv]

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

private theorem closeTo_sampleExp_map {α : Type} (n : ℕ) (d : P.G₀.Desc)
    (f : ZMod (P.G₀.order d) → α) :
    CloseTo ((ProbComp.eval (P.G₀.sampleExp n d)).map fun r : ℕ => f r)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map f) ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  simpa only [ProbComp.eval_map, PMF.map_comp, one_div, Function.comp_def] using
    (P.G₀.closeTo_map_uniform_sampleExp n d f).symm

private theorem closeTo_replicate_sampleExp (n : ℕ) (d : P.G₀.Desc) (ℓ : ℕ)
    (k : (Fin ℓ → ZMod (P.G₀.order d)) → Game) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate ℓ (P.G₀.sampleExp n d))).bind fun hs =>
        k fun i : Fin ℓ => (hs.getD i.val 0 : ZMod (P.G₀.order d)))
      ((PMF.uniformOfFintype (Fin ℓ → ZMod (P.G₀.order d))).bind k)
      ((ℓ : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ n)⁻¹) := by
  rw [ProbComp.eval_replicate_iid, PMF.bind_map, ← PMF.pi_uniformOfFintype, ← PMF.iid_eq_pi]
  simpa only [Function.comp_def, List.getD_ofFn, div_eq_mul_inv, ENNReal.coe_mul,
    ENNReal.coe_inv (show (2 : ℝ≥0) ^ n ≠ 0 by positivity), ENNReal.coe_natCast,
    ENNReal.coe_pow, ENNReal.coe_ofNat] using
    Game.closeTo_iff_advantage_le.2 (P.G₀.advantage_bind_iid_sampleExp_le n d ℓ k)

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
      let f (x : ZMod (P.G₀.order d)) :=
        encBBGWordSK (bbgWordSKOfTyped P (bbgSecretKey P msk (ids.map Nat.cast) x))
      let j := firstDiffIdxNat ids targetID
      let sh : ZMod (P.G₀.order d) :=
        ((ids.getD j 0 : ZMod _) - (targetID.getD j 0 : ZMod _))⁻¹ * msk.α ^ (j + 1)
      have hsh : (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (fun x => f (x - sh)) =
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map f := by
        relabel_uniform (Equiv.subRight sh) with x'
      exact ((closeTo_sampleExp_map P n d f).trans
        (hsh ▸ (closeTo_sampleExp_map P n d fun x => f (x - sh)).symm)).mono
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
  simp only [bbgSimCTWord, c,
    BGWBroadcastEnc.getD_bdheG₁Powers P d ℓ α (k := 1) (by omega) (by omega),
    BGWBroadcastEnc.pkPow, pow_one, P.pairEncoded_encode, PrimeOrderGroupFamily.Companion.toFamily,
    P.GT.smul_encode, P.GT.add_encode, add_zero, ← PMF.bind_pure_comp, Function.comp_def, add_assoc]
  let k (y : P.GT.Carrier d) : PMF BBGWordCT :=
    PMF.pure ⟨P.G₁.encode d (s • P.G₁.generator d), P.G₁.toFamily.smul (d,
      (δ' + PrimeOrderGroupFamily.dotProductNat (P.G₀.order d) targetID γ) % P.G₀.order d,
      P.G₁.encode d (s • P.G₁.generator d)), P.GT.encode d y⟩
  exact (P.GT.toFamily.uniform_smul_generator_add d (_ + x) k).trans
    (P.GT.toFamily.uniform_smul_generator_add d _ k).symm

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
  simp only [bbgWordSelectiveToBDHE, bbgSimSample, bbgSimBody, bbgSimRun,
    PrimeOrderGroupFamily.length_powerTable, Nat.add_sub_cancel, show ℓ ≠ 0 by omega, ↓reduceIte,
    ProbComp.eval_bind]
  peel_binds t
  cases decodeValidBBGID (P.G₀.order d) ℓ t.1 <;>
    simp [bbgExp, ProbComp.eval_bind, ProbComp.eval_pure, apply_ite ProbComp.eval, PMF.pure_bind]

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
  · simp [BGWBroadcastEnc.bdheRandomGame, bbgWordSelectiveToBDHE, h0]
  · simp only [BGWBroadcastEnc.bdheRandomGame, PMF.monad_bind_eq_bind,
      eval_bbgWordSelectiveToBDHE_eq P (Nat.pos_of_ne_zero h0), bbgSimRun]
    peel_binds d α s
    simp only [PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
    peel_binds t
    cases decodeValidBBGID (P.G₀.order d) (depth n) t.1 with
    | none => simp [PMF.bind_const]
    | some targetID =>
      simp only [Option.elim_some, PMF.bind_comm (PMF.uniformOfFintype (ZMod (P.G₀.order d)))]
      peel_binds β' δ' γ
      rw [← bbgExp_map_ct, ← bbgExp_map_ct]
      refine bbgExp_bit_eq P isElemT A d _ n t.2 _ _ fun m₀ m₁ hv => ?_
      obtain ⟨x₀, rfl⟩ := hT d m₀ (Bool.and_eq_true _ _ |>.mp hv).1
      obtain ⟨x₁, rfl⟩ := hT d m₁ (Bool.and_eq_true _ _ |>.mp hv).2
      rw [bbgWordCTZ_mask P (Nat.pos_of_ne_zero h0) α s _ β' δ' γ targetID x₀,
        bbgWordCTZ_mask P (Nat.pos_of_ne_zero h0) α s _ β' δ' γ targetID x₁]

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
  let q := P.G₀.order d
  set U := PMF.uniformOfFintype (ZMod q)
  set Uℓ := PMF.uniformOfFintype (Fin ℓ → ZMod q)
  set Sℓ := ProbComp.eval (OracleComp.replicate ℓ (P.G₀.sampleExp n d))
  let toFin (xs : List ℕ) : Fin ℓ → ZMod q := fun i => (xs.getD i.val 0 : ZMod _)
  let imp α β' δ' γ : BBGMSK P d ℓ := bbgImplicitMSK P α β' δ' γ (targetID.map Nat.cast)
  let mpkW (msk : BBGMSK P d ℓ) := encBBGWordMPK P (bbgWordMPKOfTyped P (bbgMPKOf P msk))
  let ct (msk : BBGMSK P d ℓ) := bbgWordCTOfScalar P msk targetID
  let uBody (mkO : BBGMSK P d ℓ → Unit × List Bool → ProbComp (List Bool)) (msk : BBGMSK P d ℓ) :=
    bbgExp P isElemT A d (mkO msk) n st₀ (mpkW msk) (fun m => U.map fun s => ct msk s m) bit
  have hB2 {f g : ZMod q → ZMod q → Game} {e} (h : ∀ α s, CloseTo (f α s) (g α s) e) :=
    CloseTo.bind_right U fun α _ => CloseTo.bind_right U fun s _ => h α s
  have hB4 {f g : ZMod q → ZMod q → ZMod q → (Fin ℓ → ZMod q) → Game} {e}
      (h : ∀ α β δ h', CloseTo (f α β δ h') (g α β δ h') e) :=
    hB2 fun α β => CloseTo.bind_right U fun δ _ => CloseTo.bind_right Uℓ fun h' _ => h α β δ h'
  have h3 := hB4 fun α β δ h => closeTo_bbgExp_ct P isElemT A d
    (bbgRealOracleZ P n ⟨α, β, δ, h⟩ targetID) n st₀ (mpkW ⟨α, β, δ, h⟩)
    (fun m => closeTo_sampleExp_map P n d fun s => ct ⟨α, β, δ, h⟩ s m) bit
  rw [bind_uniform_bbgImplicitMSK P (targetID.map Nat.cast)
    (uBody (bbgRealOracleZ P n · targetID))] at h3
  have h5 := hB4 fun α β' δ' γ => closeTo_bbgExp_oracle P isElemT A d
    (closeTo_realOracleZ_simOracleZ P n (imp α β' δ' γ) targetID) n st₀ (mpkW (imp α β' δ' γ))
    (fun m => U.map fun s => ct (imp α β' δ' γ) s m) bit (hQ₁ _)
    fun out₁ hout hv ct hct => by
      obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hct
      exact hQ₂ _ _ out₁ hout hv s
  rw [show (U.bind fun α => U.bind fun β' => U.bind fun δ' => Uℓ.bind fun γ =>
        uBody (bbgSimOracleZ P n · targetID) (imp α β' δ' γ)) =
      U.bind fun α => U.bind fun s => U.bind fun β' => U.bind fun δ' => Uℓ.bind fun γ =>
        sb (imp α β' δ' γ) s by
    peel_binds α
    simp only [uBody, sb, mpkW, ct, bbgExp_map_ct]
    pmf_swap] at h5
  game_trans using
    [Game.closeTo_iff_advantage_le.2 (P.G₀.advantage_bind_sampleExp_triple_le n d fun α β δ =>
       Sℓ.bind fun hs => rb ⟨α, β, δ, toFin hs⟩),
     hB2 fun α β => CloseTo.bind_right U fun δ _ =>
       closeTo_replicate_sampleExp P n d ℓ fun h => rb ⟨α, β, δ, h⟩,
     h3, h5,
     hB2 fun α s => hB2 fun β' δ' =>
       (closeTo_replicate_sampleExp P n d ℓ fun γ => sb (imp α β' δ' γ) s).symm,
     hB2 fun α s => (Game.closeTo_iff_advantage_le.2
       (P.G₀.advantage_bind_sampleExp_pair_le n d fun β' δ' =>
         Sℓ.bind fun γ => sb (imp α β' δ' (toFin γ)) s)).symm]
  refine le_of_eq (by simp only [div_eq_mul_inv]; push_cast; ring)

/-- Encoded length bound for a word-level `BBGWordMPK` converted from a typed `BBGMPK`. -/
theorem bbgWordMPKOfTyped_length_le {d : P.G₀.Desc} {ℓ LD EL : ℕ}
    (hdesc : (P.G₀.encDesc d).length ≤ LD)
    (hE₀ : ∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ EL)
    (hE₁ : ∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ EL)
    (mpk : BBGMPK P d ℓ) :
    (encBBGWordMPK P (bbgWordMPKOfTyped P mpk)).length ≤
      2 * LD + 1 + (2 * EL + 1 + (2 * EL + 1 + (2 * EL + 1 +
        (2 * (ℓ * (2 * EL + 1)) + 1 + (2 * EL + 1 + ℓ * (2 * EL + 1)))))) := by
  have hlist {α : Type} (f : Fin ℓ → α) (e : α → List Bool) (he : ∀ x, (e x).length ≤ EL) :
      (encList encBits (List.ofFn fun i => e (f i))).length ≤ ℓ * (2 * EL + 1) := by
    simpa using length_encList_le encBits (List.ofFn fun i => e (f i)) fun w hw => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      exact he _
  have := hE₁ mpk.u₁
  have := hE₀ mpk.g₂
  have := hE₀ mpk.h₀Zero
  have := hE₁ mpk.h₀One
  have := hlist mpk.hsZero (P.G₀.encode d) hE₀
  have := hlist mpk.hsOne (P.G₁.encode d) hE₁
  enc_len [encBBGWordMPK_apply, bbgWordMPKOfTyped]

/-- Encoded length bound for a word-level `BBGWordCT` built from typed group elements. -/
theorem bbgWordCT_length_le {d : P.G₀.Desc} {EL : ℕ}
    (hE₁ : ∀ x : P.G₁.Carrier d, (P.G₁.encode d x).length ≤ EL)
    (hET : ∀ x : P.GT.Carrier d, (P.GT.encode d x).length ≤ EL)
    (c₀ c₁ : P.G₁.Carrier d) (c₂ : P.GT.Carrier d) :
    (encBBGWordCT ⟨P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂⟩).length ≤
      2 * EL + 1 + (2 * EL + 1 + EL) := by
  have := hE₁ c₀
  have := hE₁ c₁
  have := hET c₂
  enc_len [encBBGWordCT_apply]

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
  simp only [bbgWordSelectiveExperiment, bbgWordSetup, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, show ∀ d α β δ hs, (bbgWordMPKOf P d α β δ hs).desc = d from
      fun _ _ _ _ _ => rfl]
  pmf_swap with d t
  cases hdec : decodeValidBBGID (P.G₀.order d) (depth n) t.1 with
  | none => simp [ProbComp.eval_pure, PMF.bind_const]
  | some targetID =>
    obtain ⟨_, htLen, htRange⟩ := decodeValidBBGID_eq_some_iff.mp hdec
    simp only [Option.elim_some, ProbComp.eval_bind, apply_ite ProbComp.eval, ProbComp.eval_pure]
    generalize hℓ : depth n = ℓ at htLen ⊢
    peel_binds α β δ hs
    have hlen : hs.length = ℓ := ((ProbComp.mem_support_replicate_iff _ _ _).mp hs_mem).1
    subst hlen
    have htValid : bbgValidIDNat (P.G₀.order d) hs.length targetID = true :=
      bbgValidIDNat_eq_true_iff.mpr ⟨htLen, htRange⟩
    let msk : BBGMSK P d hs.length := ⟨α, β, δ, fun i => (hs.getD i.val 0 : ZMod (P.G₀.order d))⟩
    have hmskEq : bbgTypedMSKOf P ⟨d, α, β, δ, hs⟩ = msk :=
      congrArg (BBGMSK.mk _ _ _) (funext fun i => by simp [List.getD_eq_getElem?_getD, i.isLt])
    have hmpkEq : bbgWordMPKOf P d α β δ hs = bbgWordMPKOfTyped P (bbgMPKOf P msk) :=
      hmskEq ▸ bbgWordMPKOf_eq P d α β δ hs
    have hctEq (m) : ProbComp.eval (bbgWordEncrypt P n (bbgWordMPKOf P d α β δ hs) targetID m) =
        (ProbComp.eval (P.G₀.sampleExp n d)).map fun s : ℕ =>
          some (bbgWordCTOfScalar P msk targetID s m) := by
      rw [hmpkEq]
      refine (ProbComp.eval_map _ _).trans (congrArg _ (funext fun s => ?_))
      dsimp only [bbgWordEncryptDet]
      have hhs1 : (bbgWordMPKOfTyped P (bbgMPKOf P msk)).hsOne.length = hs.length := by
        simp [bbgWordMPKOfTyped]
      rw [show (bbgWordMPKOfTyped P (bbgMPKOf P msk)).desc = d from rfl, hhs1, htValid]
      simp only [↓reduceIte]
      rw [cappedAddFold_hash₁]
      simp [bbgWordMPKOfTyped, P.pairEncoded_encode, PrimeOrderGroupFamily.Companion.toFamily,
        P.G₁.smul_encode, P.GT.smul_encode, bbgWordCTOfScalar]
    have horEq : bbgWordRealKeyOracle P n ⟨d, α, β, δ, hs⟩ targetID =
        bbgRealOracleZ P n msk targetID :=
      funext fun req => by
        simp [bbgWordRealKeyOracle, bbgRealOracleZ, bbgWordSecretKey_eq, hmskEq, msk]
    simp only [bbgExp, hctEq, horEq, PMF.bind_map, Function.comp_def, Option.elim_some]
    simp only [hmpkEq, msk]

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
  simp only [BGWBroadcastEnc.bdheRealGame, BGWBroadcastEnc.sessionKey, P.pair_generator,
    PMF.monad_bind_eq_bind, eval_bbgWordSelectiveToBDHE_eq P hdepth_pos, bbgSimRun]
  peel_binds d
  pmf_swap with t
  cases hdec : decodeValidBBGID (P.G₀.order d) (depth n) t.1 with
  | none => simp [PMF.bind_const]
  | some targetID =>
    obtain ⟨_, _, htRange⟩ := decodeValidBBGID_eq_some_iff.mp hdec
    simp only [Option.elim_some]
    peel_binds α s β' δ' γ
    have hlen : γ.length = depth n := ((ProbComp.mem_support_replicate_iff _ _ _).mp γ_mem).1
    let g₁P := BGWBroadcastEnc.bdheG₁Powers P d (depth n) α
    let mpkS := bbgSimMPKWord P d (depth n) g₁P (P.G₁.toFamily.powerTable d (depth n) α)
      β' δ' γ targetID
    let msk := bbgImplicitMSK P α β' δ'
      (fun i : Fin (depth n) => (γ.getD i.val 0 : ZMod (P.G₀.order d))) (targetID.map Nat.cast)
    have hmpkEq : mpkS = _ := bbgSimMPKWord_eq P hdepth_pos α β' δ' γ targetID
    have hctEq (m) := bbgSimCTWord_eq P (n := n) hdepth_pos α s β' δ' γ hlen targetID mpkS m
    have horEq : bbgSimKeyOracleWord P ⟨n, d, depth n, g₁P, mpkS, β', δ', γ, targetID⟩ =
        bbgSimOracleZ P n msk targetID := funext fun req => by
      cases hq : decodeValidBBGID (P.G₀.order d) (depth n) req.2 with
      | none => simp [bbgSimKeyOracleWord, bbgSimOracleZ, hq]
      | some ids =>
        simp only [bbgSimKeyOracleWord, bbgSimOracleZ, hq, Option.elim_some]
        split_ifs with hnp
        · obtain ⟨_, hidsLen, hidsRange⟩ := decodeValidBBGID_eq_some_iff.mp hq
          exact congrArg (· <$> _) (funext fun r' => congrArg encBBGWordSK (by
            rw [hmpkEq]
            exact bbgSimKeyWord_eq P (n := n) hdepth_pos α β' δ' γ hlen htRange hidsLen hidsRange
              (by simpa [← List.isPrefixOf_iff_prefix] using hnp) r'))
        · rfl
    dsimp only [g₁P, mpkS] at horEq hctEq hmpkEq
    simp only [horEq, hctEq]
    simp only [hmpkEq, msk]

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
    refine (closeTo_bbgWord_target_core P isElemT A bit n d t.2 targetID (Q₂ := Q₂)
      (hQ₁ d d_mem t t_mem) fun msk O out₁ hout hv s => ?_).mono (by
        simp only [div_eq_mul_inv, ENNReal.coe_mul,
          ENNReal.coe_inv (show (2 : ℝ≥0) ^ n ≠ 0 by positivity),
          ENNReal.coe_natCast, ENNReal.coe_pow, ENNReal.coe_ofNat, le_rfl])
    obtain ⟨x, hx⟩ : ∃ x, P.GT.encode d x = if bit then out₁.msg₁ else out₁.msg₀ := by
      cases bit <;> exact hTsound d _ (by simp_all)
    have hmem := (PMF.mem_support_map_iff (·, ()) _ (out₁, ())).2 ⟨out₁, hout, rfl⟩
    rw [ProbOracleComp.eval_run, ← OracleComp.evalWith_eq_interpret,
      ← ProbOracleComp.runWith_memoryless] at hmem
    simpa only [bbgWordCTOfScalar, PrimeOrderGroupFamily.Companion.toFamily, ← hx,
      P.GT.add_encode] using
      hQ₂ d d_mem t t_mem msk _ out₁ hmem (by simp_all) (by simp_all)
        (s • P.G₁.generator d) (s • bbgHash₁ P (bbgMPKOf P msk) (targetID.map Nat.cast))
        (s • P.pair d (bbgMPKOf P msk).g₂ (bbgMPKOf P msk).u₁ + x)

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
  obtain ⟨Q₁, Q₂, hQ₁p, hQ₂p, hQ⟩ := hA.exists_poly_query_bounds (pkLen := MpkL)
    (ctLen := fun n => 2 * E n + 1 + (2 * E n + 1 + E n)) (by fun_prop) (by fun_prop)
  refine ⟨fun n => 6 + 2 * Dp n + 2 * (Q₁ n + Q₂ n), by fun_prop, fun n => ?_⟩
  have hDn := hD n
  have hEL {d} (hd : d ∈ (ProbComp.eval (gen n)).support) : (P.G₀.encDesc d).length ≤ LD n ∧
      (∀ x, (P.G₀.encode d x).length ≤ E n) ∧ (∀ x, (P.G₁.encode d x).length ≤ E n) ∧
      (∀ x, (P.GT.encode d x).length ≤ E n) := by
    have hm (c k) :=
      Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right (hG n d hd) 1) k)
    exact ⟨hG n d hd, fun x => (hE₀ d x).trans ((hm c₀ k₀).trans (by dsimp only [E, LD]; omega)),
      fun x => (hE₁ d x).trans ((hm cE kE).trans (by dsimp only [E, LD]; omega)),
      fun x => (hET d x).trans ((hm cF kF).trans (by dsimp only [E, LD]; omega))⟩
  have hmpk {d} (hd : d ∈ (ProbComp.eval (gen n)).support) (msk : BBGMSK P d (depth n)) :=
    (bbgWordMPKOfTyped_length_le P (hEL hd).1 (hEL hd).2.1 (hEL hd).2.2.1 (bbgMPKOf P msk)).trans
      (by
        dsimp only [MpkL]
        gcongr : _ ≤ MpkL n)
  have hle (bit : Bool) :=
    (advantage_bbgWord_bdheReal_le P hTsound A n (hdepth_pos n) bit (Q₁ n) (Q₂ n)
      (fun d hd t ht msk => (hQ n n le_rfl t ht _ (hmpk hd msk)).1)
      fun d hd t ht msk O out₁ hmem _ _ c₀ c₁ c₂ =>
        (hQ n n le_rfl t ht _ (hmpk hd msk)).2 () O out₁ () hmem _
          (bbgWordCT_length_le P (hEL hd).2.2.1 (hEL hd).2.2.2 c₀ c₁ c₂)).trans
      (by gcongr : _ ≤ ((6 + 2 * Dp n + 2 * (Q₁ n + Q₂ n) : ℕ) : ℝ≥0) / 2 ^ n)
  let S n := ProbComp.eval (gen n)
  let R b := BGWBroadcastEnc.bdheRealGame P depth S (bbgWordSelectiveToBDHE P isElemT A b) n
  let W b := BGWBroadcastEnc.bdheRandomGame P depth S (bbgWordSelectiveToBDHE P isElemT A b) n
  game_trans [R false, W false, W true, R true] using
    [hle false, le_rfl, bdheRandomGame_bbgWordSelectiveToBDHE_false_eq_true P isElemT hTsound A S n,
      le_rfl, hle true]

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
  obtain ⟨p, hp, hle⟩ := exists_advantage_bbgWordHIBE_le P hdepth_pos hdepth_poly hgen hTsound hA
  have := hBDHE depth hdepth_poly hdepth_pos _ (isPPT_bbgWordSelectiveToBDHE P hT hA false)
  have := hBDHE depth hdepth_poly hdepth_pos _ (isPPT_bbgWordSelectiveToBDHE P hT hA true)
  negligible using hle

end SecurityProof

end Cslib.Crypto.BBGHIBE
