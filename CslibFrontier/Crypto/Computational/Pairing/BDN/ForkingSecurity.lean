/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.BDN.ForkPass
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
import CslibFrontier.Computability.Interactive.Security.Oracle
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Foundations.Data.List.OfFnZip
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Memoize.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.SuppCases

/-!
# Exact law equality and asymptotic co-CDH security for plain-PK BDN multi-signatures

This module connects the uniform strict-PPT two-pass Coron + forking co-CDH adversary
`bdnForkCoCDHAdversary` (`CslibFrontier.Crypto.Computational.Pairing.BDN.ForkPass`) to the
fixed-group typed ROM reduction `BDN.forkCoCDHReduction`
(`CslibFrontier.Crypto.Computational.Pairing.BDN.Forking`) via exact `PMF` law equality
(`coCdhGame_bdnForkCoCDHAdversary_eq`), bounds the statistical distance between sampled and exact
uniform exponents using the lazy weight-oracle representation
(`RandomOracle.interpret_eq_memoize_map`, `OracleComp.IsCostBounded.closeTo_runWith`,
`Cslib.closeTo_memoize`), and proves the intermediate asymptotic plain-public-key unforgeability
step `CoCDH.plainWordEufCma_bdn` under `PrimeOrderGroupFamily.CoCDH` ([BonehShoup2023], Attack
Game 15.1 and Definition 15.3, p. 628; after [BonehDrijversNeven2018], Section 3.1).

## Model scope and deviations

`CoCDH.plainWordEufCma_bdn` is an unregistered intermediate asymptotic step after
[BonehDrijversNeven2018], Section 3.1, and [BonehShoup2023], Sections 13.4.1 and 15.5.1:

* **Forger input**: uniform strict oracle-PPT word forgers (`PlainWordForger.IsOraclePPT`) receive
  `(1ⁿ, d, pk)` framed via `encKoskWordInput` (matching `bdnForkCoCDHAdversary`, which receives `d`
  in `CoCDHInput.groupParameters`).
* **Duplicate-free key lists**: `plainWordVerify` (and typed `plainMultiVerify` in `BDN.Wins`)
  enforces `forged.pks ≠ []` and `forged.pks.Nodup` in addition to canonical `G₁`/`G₀` membership
  and the pairing equation, whereas the raw algebraic equation `BDN.multiVerify` alone does not
  check `L ≠ []` or `L.Nodup`.
* **Ordered-list `H₁` with full `ZMod q` weights**: `H₁` is keyed by the ordered list of decoded
  `G₁` elements with full `ZMod (P.G₀.order d)` codomain (including `0`), rather than
  [BonehDrijversNeven2018]'s short `l₁`-bit weights or set-keyed hash.
* **Deterministic group schedule**: fixes a deterministic per-parameter group description schedule
  `description : ℕ → P.G₀.Desc` (`PMF.pure (description n)`) with polynomially bounded encoding
  lengths, rather than a randomized group-generation setup algorithm.

## Main results

* `Cslib.Crypto.BDN.coCdhGame_bdnForkCoCDHAdversary_eq`: exact `PMF` law equality equating
  `P.G₀.coCdhGame` on `bdnForkCoCDHAdversary` with `BDN.forkCoCDHReduction` on
  `savedCoinPlainForger` under `sampleDyadicCoin` and `P.G₀.sampleExp`.
* `Cslib.Crypto.BDN.CoCDH.plainWordEufCma_bdn`: intermediate asymptotic plain-public-key BDN
  multi-signature unforgeability step (`PlainWordEUFCMA`) against `(1ⁿ, d, pk)`-aware word forgers
  under `PrimeOrderGroupFamily.CoCDH` for any deterministic group-description schedule with
  polynomially bounded encoding lengths.

## References

* [D. Boneh, M. Drijvers, G. Neven, *Compact Multi-Signatures for Smaller Blockchains*,
  ASIACRYPT 2018][BonehDrijversNeven2018], Section 3.1.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 13.4.1 and 15.5.1.
-/

public section

namespace Cslib.Crypto.BDN

open Cslib Cslib.Crypto Cslib.Probability Cslib.OracleComp
open Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.DecodablePairingGroupFamily
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Local normalization helpers -/

@[local simp]
private theorem encode₀_eq_iff (P : PairingGroupFamily) (d : P.G₀.Desc) (u v : P.G₀.Carrier d) :
    P.G₀.encode d u = P.G₀.encode d v ↔ u = v :=
  (P.G₀.encode_injective d).eq_iff

@[local simp]
private theorem encode₁_eq_iff (P : PairingGroupFamily) (d : P.G₀.Desc) (u v : P.G₁.Carrier d) :
    P.G₁.encode d u = P.G₁.encode d v ↔ u = v :=
  (P.G₁.encode_injective d).eq_iff

private theorem cleanG₁_encode (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (u : P.G₁.Carrier d) : cleanG₁ P d (P.G₁.encode d u) = P.G₁.encode d u := by
  rw [cleanG₁_eq_encode, P.decode₁_encode, Option.getD_some]

private theorem encode_decode₁_cleanG₁ (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w : List Bool) : P.G₁.encode d ((P.decode₁ d (cleanG₁ P d w)).getD 0) = cleanG₁ P d w := by
  rw [cleanG₁_eq_encode P d w, P.decode₁_encode, Option.getD_some]

private theorem map_cleanG₁_eq (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (l : List (List Bool)) :
    l.map (cleanG₁ P d) = (l.map fun w => (P.decode₁ d w).getD 0).map (P.G₁.encode d) := by
  simp [List.map_map, Function.comp_def, cleanG₁_eq_encode]

private theorem lookupTab₀_bdnStepTab₀_self (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₀Word v₀Word m : List Bool) (tab₀ : List BDNTab₀Entry) (s : BLSBankSample) :
    lookupTab₀ (bdnStepTab₀ P d u₀Word v₀Word m tab₀ s).2 m =
      some (bdnStepTab₀ P d u₀Word v₀Word m tab₀ s).1 := by
  dsimp only [bdnStepTab₀]
  cases hf : lookupTab₀ tab₀ m
  · simp [lookupTab₀, makeTab₀Entry]
  · exact hf

/-! ### Weight-oracle representation of the two-pass forking adversary -/

private abbrev WtKey (P : PairingGroupFamily) (d : P.G₀.Desc) (K : ℕ) : Type :=
  Fin K × P.G₁.Carrier d

private abbrev WtNatSpec (P : PairingGroupFamily) (d : P.G₀.Desc) (K : ℕ) :
    OracleSpec (WtKey P d K) :=
  fun _ => ℕ

private def wtKeyMap (P : PairingGroupFamily) (d : P.G₀.Desc) (K : ℕ) :
    WtKey P d K ↪ ℕ × List Bool where
  toFun k := (k.1.val, P.G₁.encode d k.2)
  inj' k₁ k₂ h := by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.ext h1) (P.G₁.encode_injective d h2)

private def toWtCache (c : List BDNWtEntry) : List ((ℕ × List Bool) × ℕ) :=
  c.map fun e => ((e.stepIdx, e.pkWord), e.val)

private theorem lookup_toWtCache (c : List BDNWtEntry) (stepIdx : ℕ) (pkWord : List Bool) :
    (toWtCache c).lookup (stepIdx, pkWord) = (lookupWt c stepIdx pkWord).map BDNWtEntry.val := by
  rw [toWtCache, List.lookup_eq_map_find?, List.find?_map, Option.map_map]
  rfl

private structure BDNForkPureState where
  tab₀ : List BDNTab₀Entry
  tab₁ : List BDNTab₁Entry
  signed : List (List Bool)
  aborted : Bool
  count : ℕ
  nq : ℕ
  remBank : List BLSBankSample
  remAns : List ℕ
  deriving DecidableEq

private def BDNForkPassState.toPure (st : BDNForkPassState) : BDNForkPureState :=
  ⟨st.tab₀, st.tab₁, st.signed, st.aborted, st.count, st.nq, st.remBank, st.remAns⟩

private def BDNForkPureState.toPass (st : BDNForkPureState) : BDNForkPassState :=
  ⟨st.tab₀, st.tab₁, st.signed, st.aborted, st.count, st.nq, st.remBank, st.remAns, []⟩

private structure BDNForkPureOut where
  forkIdx : Option ℕ
  pkWeight : ℕ
  exp : ℕ
  sigWord : List Bool
  deriving DecidableEq

private def BDNForkOutWord.toPure (o : BDNForkOutWord) : BDNForkPureOut :=
  ⟨o.forkIdx, o.pkWeight, o.exp, o.sigWord⟩

private abbrev bdnStepTab₁Pure (u₁Word : List Bool) (q bankLen ansLen : ℕ)
    (LCanon : List (List Bool)) (st : BDNForkPureState) :
    BDNTab₁Entry × List BDNTab₁Entry × ℕ × List ℕ :=
  bdnStepTab₁ u₁Word q bankLen ansLen LCanon st.toPass

private theorem bdnStepTab₁_nq_le (u₁Word : List Bool) (q bankLen ansLen : ℕ)
    (LCanon : List (List Bool)) (st : BDNForkPassState) :
    (bdnStepTab₁ u₁Word q bankLen ansLen LCanon st).2.2.1 ≤ st.nq + 1 := by
  dsimp only [bdnStepTab₁]
  cases lookupTab₁ st.tab₁ LCanon <;> dsimp only <;> (try split_ifs) <;> (try dsimp only) <;> omega

private def queryWtOracle (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (K : ℕ)
    (u₁Word : List Bool) (entry : BDNTab₁Entry) (pkCanon : List Bool) :
    OracleComp (WtNatSpec P.toPairingGroupFamily d K) ℕ :=
  if entry.forkIdx.isSome && (pkCanon == u₁Word) then
    pure entry.forkVal
  else if hlt : entry.stepIdx < K then
    OracleComp.query (spec := WtNatSpec P.toPairingGroupFamily d K)
      (⟨entry.stepIdx, hlt⟩, (P.decode₁ d pkCanon).getD 0)
  else
    pure 0

private theorem isQueryBounded_queryWtOracle (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (K : ℕ) (u₁Word : List Bool) (entry : BDNTab₁Entry) (pkCanon : List Bool) :
    (queryWtOracle P d K u₁Word entry pkCanon).IsQueryBounded 1 := by
  unfold queryWtOracle
  split_ifs
  · exact (IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
  · exact IsCostBounded.query _
  · exact (IsCostBounded.pure _ 0).mono (Nat.zero_le 1)

private def bdnStepTab₀Pure (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₀Word v₀Word : List Bool) (isSign : Bool) (m : List Bool) (st : BDNForkPureState) :
    List Bool × BDNForkPureState :=
  let r := bdnStepTab₀ P d u₀Word v₀Word m st.tab₀ (st.remBank.headD ⟨false, 0⟩)
  (if isSign then r.1.sigWord else r.1.hashWord,
    ⟨r.2, st.tab₁, if isSign then m :: st.signed else st.signed,
      if isSign then st.aborted || r.1.marked else st.aborted,
      st.count + 1, st.nq, st.remBank.tail, st.remAns⟩)

private def bdnStepWeightOracle (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (K Q : ℕ) (u₀Word u₁Word v₀Word : List Bool) (request : Bool × List Bool) :
    StateT BDNForkPureState (OracleComp (WtNatSpec P.toPairingGroupFamily d K)) (List Bool) :=
  fun st =>
  match request.1, request.2 with
  | false, m => pure (bdnStepTab₀Pure P.toPairingGroupFamily d u₀Word v₀Word true m st)
  | true, [] => pure ([], st)
  | true, false :: m => pure (bdnStepTab₀Pure P.toPairingGroupFamily d u₀Word v₀Word false m st)
  | true, true :: req => do
      let dec := (Decoder.bits.pair Decoder.bits.list).decode req
      let (entry, tab₁', nq', remAns') :=
        bdnStepTab₁Pure u₁Word (P.G₀.order d) K Q (dec.2.map (cleanG₁ P d)) st
      let w ← queryWtOracle P d K u₁Word entry (cleanG₁ P d dec.1)
      return (encNat w,
        ⟨st.tab₀, tab₁', st.signed, st.aborted, st.count + 1, nq', st.remBank.tail, remAns'⟩)

@[local simp]
private theorem run_bdnStepWeightOracle_sign (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (K Q : ℕ) (u₀Word u₁Word v₀Word m : List Bool) (st : BDNForkPureState) :
    (bdnStepWeightOracle P d K Q u₀Word u₁Word v₀Word (false, m)).run st =
      pure (bdnStepTab₀Pure P.toPairingGroupFamily d u₀Word v₀Word true m st) := rfl

@[local simp]
private theorem run_bdnStepWeightOracle_nil (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (K Q : ℕ) (u₀Word u₁Word v₀Word : List Bool) (st : BDNForkPureState) :
    (bdnStepWeightOracle P d K Q u₀Word u₁Word v₀Word (true, [])).run st = pure ([], st) := rfl

@[local simp]
private theorem run_bdnStepWeightOracle_H₀ (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (K Q : ℕ) (u₀Word u₁Word v₀Word m : List Bool) (st : BDNForkPureState) :
    (bdnStepWeightOracle P d K Q u₀Word u₁Word v₀Word (true, false :: m)).run st =
      pure (bdnStepTab₀Pure P.toPairingGroupFamily d u₀Word v₀Word false m st) := rfl

private theorem run_bdnStepWeightOracle_H₁ (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (K Q : ℕ) (u₀Word u₁Word v₀Word req : List Bool) (st : BDNForkPureState) :
    (bdnStepWeightOracle P d K Q u₀Word u₁Word v₀Word (true, true :: req)).run st =
      (do
        let dec := (Decoder.bits.pair Decoder.bits.list).decode req
        let (entry, tab₁', nq', remAns') :=
          bdnStepTab₁Pure u₁Word (P.G₀.order d) K Q (dec.2.map (cleanG₁ P d)) st
        let w ← queryWtOracle P d K u₁Word entry (cleanG₁ P d dec.1)
        return (encNat w,
          ⟨st.tab₀, tab₁', st.signed, st.aborted, st.count + 1, nq', st.remBank.tail,
            remAns'⟩)) := rfl

private def bdnAggWeightOracle (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (K : ℕ)
    (u₁Word : List Bool) (pksEntry : BDNTab₁Entry) :
    List (List Bool) → List Bool → OracleComp (WtNatSpec P.toPairingGroupFamily d K) (List Bool)
  | [], acc => pure acc
  | pkW :: rest, acc => do
      let pkClean := cleanG₁ P d pkW
      let w ← queryWtOracle P d K u₁Word pksEntry pkClean
      let term := P.G₁.smul (d, w, pkClean)
      bdnAggWeightOracle P d K u₁Word pksEntry rest (P.G₁.add (d, acc, term))

private theorem isQueryBounded_bdnAggWeightOracle (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (K : ℕ) (u₁Word : List Bool) (pksEntry : BDNTab₁Entry) :
    ∀ (l : List (List Bool)) (acc : List Bool),
      (bdnAggWeightOracle P d K u₁Word pksEntry l acc).IsQueryBounded l.length
  | [], acc => IsCostBounded.pure _ 0
  | pkW :: rest, acc => by
      simp only [bdnAggWeightOracle, List.length_cons]
      refine ((isQueryBounded_queryWtOracle P d K u₁Word pksEntry _).bind fun _ =>
        isQueryBounded_bdnAggWeightOracle P d K u₁Word pksEntry rest _).mono (by omega)

private abbrev forkK (c e keyC keyD n : ℕ) : ℕ :=
  savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n +
    savedCoinBudget c e keyC keyD n + 2

private abbrev forkQ (c e keyC keyD n : ℕ) : ℕ :=
  savedCoinBudget c e keyC keyD n + 1

private def bdnPassGateCond (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u₁Word v₀Word : List Bool) (budget nqFinal j : ℕ) (pksCanon : List (List Bool))
    (signed : List (List Bool)) (aborted : Bool) (msg : List Bool) (msgEntry : BDNTab₀Entry) :
    Bool :=
  decide (j < nqFinal) && decide (j < budget + 1) && decide (pksCanon.length ≤ budget) &&
    decide pksCanon.Nodup && pksCanon.contains u₁Word &&
    !signed.contains msg && !aborted &&
    (msgEntry.hashWord == P.G₀.smul (d, msgEntry.exp, v₀Word)) &&
    decide (msgEntry.exp % P.G₀.order d ≠ 0)

private abbrev bdnReplayProg {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (forgerInput s : List Bool) : OracleComp RawWordSpec (List Bool) :=
  savedRawWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    c e keyC keyD (n, forgerInput, s)

private def bdnPassWeightOracle (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (d : P.G₀.Desc) (u₀Word u₁Word v₀Word : List Bool)
    (s : List Bool) (bank : List BLSBankSample) (ans : List ℕ)
    (K Q : ℕ) : OracleComp (WtNatSpec P.toPairingGroupFamily d K) BDNForkPureOut := do
  let (rawOut, st₁) ← (OracleComp.interpret (bdnStepWeightOracle P d K Q u₀Word u₁Word v₀Word)
    (bdnReplayProg machine c e keyC keyD n
      (encProd P.G₀.encDesc encBits (d, u₁Word)) s)).run
      ⟨[], [], [], false, 0, 0, bank, ans⟩
  let q := P.G₀.order d
  let forged := decWordPlainForgery.decode rawOut
  let (msgEntry, tab₀₂) :=
    bdnStepTab₀ P.toPairingGroupFamily d u₀Word v₀Word forged.msg st₁.tab₀
      (st₁.remBank.headD ⟨false, 0⟩)
  let st₂ : BDNForkPureState :=
    ⟨tab₀₂, st₁.tab₁, st₁.signed, st₁.aborted,
      st₁.count + 1, st₁.nq, st₁.remBank.tail, st₁.remAns⟩
  let pksCanon := forged.pks.map (cleanG₁ P d)
  let (pksEntry, _, nqFinal, _) := bdnStepTab₁Pure u₁Word q K Q pksCanon st₂
  match pksEntry.forkIdx with
  | none => return ⟨none, 0, 0, P.G₀.encode d 0⟩
  | some j =>
      if bdnPassGateCond P.toPairingGroupFamily d u₁Word v₀Word (savedCoinBudget c e keyC keyD n)
          nqFinal j pksCanon st₂.signed st₂.aborted forged.msg msgEntry then
        let aggKeyWord ← bdnAggWeightOracle P d K u₁Word pksEntry pksCanon (P.G₁.encode d 0)
        let sigWord := P.elem₀OrZero d forged.sig
        if P.pairEncoded (d, sigWord, P.G₁.encode d (P.G₁.generator d)) ==
            P.pairEncoded (d, msgEntry.hashWord, aggKeyWord) then
          return ⟨some j, pksEntry.forkVal, msgEntry.exp, sigWord⟩
        else return ⟨none, 0, 0, P.G₀.encode d 0⟩
      else return ⟨none, 0, 0, P.G₀.encode d 0⟩

private def bdnTwoPassWeightOracle (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (s : List Bool) (bank : List BLSBankSample) (ans₁ ans₂ : List ℕ)
    (K Q : ℕ) : OracleComp (WtNatSpec P.toPairingGroupFamily d K) (P.G₀.Carrier d) :=
  if v₀ = 0 then pure 0
  else do
    let first ← bdnPassWeightOracle P machine c e keyC keyD n d
      (P.G₀.encode d u₀) (P.G₁.encode d u₁) (P.G₀.encode d v₀) s bank ans₁ K Q
    match first.forkIdx with
    | none => return 0
    | some j =>
        let second ← bdnPassWeightOracle P machine c e keyC keyD n d
          (P.G₀.encode d u₀) (P.G₁.encode d u₁) (P.G₀.encode d v₀) s bank
          (ans₁.take j ++ ans₂.drop j) K Q
        if second.forkIdx == some j &&
            decide (ans₁.getD j 0 % P.G₀.order d ≠ ans₂.getD j 0 % P.G₀.order d) then
          let outWord := forkExtractWord P d
            ⟨first.forkIdx, first.pkWeight, first.exp, first.sigWord, []⟩
            ⟨second.forkIdx, second.pkWeight, second.exp, second.sigWord, []⟩
          return (P.decode₀ d outWord).getD 0
        else return 0

private theorem isQueryBounded_bdnPassWeightOracle (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (d : P.G₀.Desc) (u₀Word u₁Word v₀Word : List Bool)
    (s : List Bool) (bank : List BLSBankSample) (ans : List ℕ) (K Q : ℕ) :
    (bdnPassWeightOracle P machine c e keyC keyD n d u₀Word u₁Word v₀Word
      s bank ans K Q).IsQueryBounded
      (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) := by
  unfold bdnPassWeightOracle
  have hstep : ∀ (q : Bool × List Bool) (st : BDNForkPureState),
      ((bdnStepWeightOracle P d K Q u₀Word u₁Word v₀Word q).run st).IsQueryBounded 1 := by
    rintro ⟨_ | _, _ | ⟨_ | _, _⟩⟩ st <;> try exact (IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
    simp only [bdnStepWeightOracle, StateT.run]
    exact ((isQueryBounded_queryWtOracle P d K u₁Word _ _).bind fun _ =>
      IsCostBounded.pure _ 0).mono (by omega)
  refine (IsCostBounded.run_interpret (cost := fun _ => 1) hstep
    (isQueryBounded_savedRawWordReplay machine _ (fun _ _ => IsCostBounded.query _)
      c e keyC keyD n (encProd P.G₀.encDesc encBits (d, u₁Word)) s) _).bind fun ⟨rawOut, st₁⟩ => ?_
  dsimp only
  split
  · exact (IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  · split_ifs with hcond
    · simp only [bdnPassGateCond, Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hlen : ((decWordPlainForgery.decode rawOut).pks.map (cleanG₁ P d)).length ≤
          savedCoinBudget c e keyC keyD n := hcond.1.1.1.1.1.1.2
      exact ((isQueryBounded_bdnAggWeightOracle P d K u₁Word _ _ _).bind fun _ => by
        split_ifs <;> exact IsCostBounded.pure _ 0).mono (by omega)
    · exact (IsCostBounded.pure _ 0).mono (Nat.zero_le _)

private theorem isQueryBounded_bdnTwoPassWeightOracle (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (d : P.G₀.Desc) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d)
    (v₀ : P.G₀.Carrier d) (s : List Bool) (bank : List BLSBankSample) (ans₁ ans₂ : List ℕ)
    (K Q : ℕ) : (bdnTwoPassWeightOracle P machine c e keyC keyD n d u₀ u₁ v₀ s bank ans₁ ans₂ K Q
      ).IsQueryBounded (4 * savedCoinBudget c e keyC keyD n) := by
  unfold bdnTwoPassWeightOracle
  split_ifs
  · exact (IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  · refine ((isQueryBounded_bdnPassWeightOracle P machine c e keyC keyD n d _ _ _ s bank ans₁ K Q
      ).bind (m := savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n)
      fun first => ?_).mono (by omega)
    cases first.forkIdx with
    | none => exact (IsCostBounded.pure _ 0).mono (Nat.zero_le _)
    | some j =>
        exact ((isQueryBounded_bdnPassWeightOracle P machine c e keyC keyD n d _ _ _ s bank _ K Q
          ).bind (m := 0) fun _ => by dsimp only; split_ifs <;> exact IsCostBounded.pure _ 0
        ).mono (by omega)

/-! ### Lemma 1: Word-level two-pass execution equals `RandomOracle.memoize` -/

private theorem eval_lookupOrSampleWt_eq_memoize (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (K : ℕ) (u₁Word : List Bool) (entry : BDNTab₁Entry) (pkRaw : List Bool)
    (wtCache : List BDNWtEntry) :
    let pkCanon := cleanG₁ P d pkRaw
    let sampleWt : ℕ × List Bool → PMF ℕ :=
      fun _ => (ProbComp.eval (P.G₀.sampleExp n d)).map (· % P.G₀.order d)
    (ProbComp.eval (lookupOrSampleWt P.toPairingGroupFamily n d u₁Word K entry pkCanon wtCache)).map
        (fun p => (p.1, toWtCache p.2)) =
      (OracleComp.interpret
        (fun key => memoize sampleWt (wtKeyMap P.toPairingGroupFamily d K key))
        (queryWtOracle P d K u₁Word entry pkCanon)).run (toWtCache wtCache) := by
  intro pkCanon sampleWt
  unfold lookupOrSampleWt queryWtOracle
  split_ifs with h1 h2
  · simp [interp_norm, pmf_norm]
  · have hkm : wtKeyMap P.toPairingGroupFamily d K
        (⟨entry.stepIdx, h2⟩, (P.decode₁ d pkCanon).getD 0) = (entry.stepIdx, pkCanon) :=
      Prod.ext rfl (encode_decode₁_cleanG₁ P d pkRaw)
    simp only [OracleComp.interpret_query, StateT.run, memoize, hkm, lookup_toWtCache]
    cases lookupWt wtCache entry.stepIdx pkCanon with
    | some e =>
        simp only [Option.map_some, ProbComp.eval_pure, PMF.pure_map, PMF.monad_pure_eq_pure]
    | none =>
        simp only [Option.map_none, ProbComp.eval_bind, ProbComp.eval_pure, sampleWt, PMF.bind_bind,
          PMF.pure_bind, toWtCache, List.map_cons, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
          PMF.map, Function.comp_def]
  · simp [interp_norm, pmf_norm]

private theorem eval_bdnAggLoop_eq_memoize (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) (K : ℕ) (u₁Word : List Bool) (pksEntry : BDNTab₁Entry) :
    let sampleWt : ℕ × List Bool → PMF ℕ :=
      fun _ => (ProbComp.eval (P.G₀.sampleExp n d)).map (· % P.G₀.order d)
    ∀ (inp : BDNAggLoopInput P.toPairingGroupFamily) (l : List (List Bool))
      (acc : List Bool) (wtCache : List BDNWtEntry),
      inp.secParam = n → inp.groupParameters = d → inp.leftOneWord = u₁Word →
      inp.bankLen = K → inp.pksEntry = pksEntry →
      (ProbComp.eval (OracleComp.iterate l.length (bdnAggStep P inp) ⟨l, acc, wtCache⟩)).map
          (fun st => (st.aggKeyWord, toWtCache st.wtCache)) =
        (OracleComp.interpret
          (fun key => memoize sampleWt (wtKeyMap P.toPairingGroupFamily d K key))
          (bdnAggWeightOracle P d K u₁Word pksEntry l acc)).run (toWtCache wtCache) := by
  intro sampleWt inp l
  induction l with
  | nil => intro acc wtCache _ _ _ _ _; simp [bdnAggWeightOracle, interp_norm, pmf_norm]
  | cons pkW rest ih =>
      intro acc wtCache h1 h2 h3 h4 h5
      subst h1 h2 h3 h4 h5
      simp only [List.length_cons, OracleComp.iterate_succ_bind, bdnAggStep, bdnAggWeightOracle,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons,
        interp_norm, StateT.run_bind, pmf_norm]
      rw [← eval_lookupOrSampleWt_eq_memoize P inp.secParam inp.groupParameters inp.bankLen
        inp.leftOneWord inp.pksEntry pkW wtCache, PMF.bind_map]
      exact PMF.bind_congr_on_support _ _ _ fun ⟨w, wtCache'⟩ _ => ih _ wtCache' rfl rfl rfl rfl rfl

private theorem eval_bdnForkWordStep_eq_memoize (P : BiDecodablePairingGroupFamily)
    (caller : BDNForkCaller P.toPairingGroupFamily) (req : Bool × List Bool)
    (st : BDNForkPassState) :
    let sampleWt : ℕ × List Bool → PMF ℕ :=
      fun _ => (ProbComp.eval (P.G₀.sampleExp caller.secParam caller.groupParameters)).map
        (· % P.G₀.order caller.groupParameters)
    let hMemo := fun key => memoize sampleWt
      (wtKeyMap P.toPairingGroupFamily caller.groupParameters caller.bank.length key)
    let hPure := bdnStepWeightOracle P caller.groupParameters caller.bank.length caller.ans.length
      caller.leftZeroWord caller.leftOneWord caller.rightZeroWord
    (ProbComp.eval (bdnForkWordStep P caller req st)).map
        (fun (a, s') => (a, s'.toPure, toWtCache s'.wtCache)) =
      ((OracleComp.interpret hMemo ((hPure req).run st.toPure)).run (toWtCache st.wtCache)).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c) := by
  rcases req with ⟨false | true, word⟩
  · simp [bdnForkWordStep, bdnStepTab₀Pure, interp_norm, pmf_norm, BDNForkPassState.toPure]
  · rcases word with _ | ⟨false | true, rest⟩
    · simp [bdnForkWordStep, interp_norm, pmf_norm, BDNForkPassState.toPure]
    · simp [bdnForkWordStep, bdnStepTab₀Pure, interp_norm, pmf_norm, BDNForkPassState.toPure]
    · simp only [bdnForkWordStep, run_bdnStepWeightOracle_H₁, Bool.not_true,
        Bool.false_eq_true, List.isEmpty_cons, List.headD_cons, List.tail_cons, ↓reduceIte,
        interp_norm, StateT.run_bind, StateT.run_pure, pmf_norm, BDNForkPureState.toPass,
        BDNForkPassState.toPure]
      rw [← eval_lookupOrSampleWt_eq_memoize P caller.secParam
        caller.groupParameters caller.bank.length caller.leftOneWord _ _ st.wtCache]
      simp only [pmf_norm, Function.comp_def]
      rfl

private theorem eval_bdnForkPass_eq_memoize (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (caller : BDNForkCaller P.toPairingGroupFamily)
    (K Q : ℕ) (hK : caller.bank.length = K) (hQ : caller.ans.length = Q) :
    let sampleWt : ℕ × List Bool → PMF ℕ :=
      fun _ => (ProbComp.eval (P.G₀.sampleExp caller.secParam caller.groupParameters)).map
        (· % P.G₀.order caller.groupParameters)
    (ProbComp.eval (bdnForkPass P machine c e keyC keyD caller)).map
        (fun o => (o.toPure, toWtCache o.wtCache)) =
      (OracleComp.interpret
        (fun key => memoize sampleWt
          (wtKeyMap P.toPairingGroupFamily caller.groupParameters K key))
        (bdnPassWeightOracle P machine c e keyC keyD caller.secParam caller.groupParameters
          caller.leftZeroWord caller.leftOneWord caller.rightZeroWord
          caller.forgerCoins caller.bank caller.ans K Q)).run
        (toWtCache caller.initWtCache) := by
  subst hK hQ
  intro sampleWt
  let hMemo := fun key => memoize sampleWt
    (wtKeyMap P.toPairingGroupFamily caller.groupParameters caller.bank.length key)
  let hPure := bdnStepWeightOracle P caller.groupParameters caller.bank.length caller.ans.length
    caller.leftZeroWord caller.leftOneWord caller.rightZeroWord
  let prog := bdnReplayProg machine c e keyC keyD caller.secParam
    (encProd P.G₀.encDesc encBits (caller.groupParameters, caller.leftOneWord))
    caller.forgerCoins
  have hrri := OracleComp.run_interpret_run_interpret hPure hMemo prog
    ⟨[], [], [], false, 0, 0, caller.bank, caller.ans⟩ (toWtCache caller.initWtCache)
  have hrep := (congrArg (PMF.map fun ⟨a, b, c⟩ => ((a, b), c))
    (OracleComp.run_interpret_map_state
      (fun req s => ProbComp.eval (bdnForkWordStep P caller req s))
      (fun req s => ((OracleComp.interpret hMemo ((hPure req).run s.1)).run s.2).map
        fun ⟨⟨a, b⟩, c⟩ => (a, b, c))
      (fun s => (s.toPure, toWtCache s.wtCache)) (eval_bdnForkWordStep_eq_memoize P caller) prog
      ⟨[], [], [], false, 0, 0, caller.bank, caller.ans, caller.initWtCache⟩)).trans
    (by simpa only [PMF.monad_map_eq_map, BDNForkPassState.toPure] using hrri.symm)
  rw [← OracleComp.map_run_interpret ProbComp.isMonadHom_eval, PMF.map_comp] at hrep
  dsimp only [Function.comp_def, hMemo, hPure, prog] at hrep
  dsimp only [bdnForkPass, bdnForkReplayPass, bdnPassWeightOracle]
  rw [ProbOracleComp.runState, interpret_sumHandler_savedRawWordReplay]
  simp only [interp_norm, StateT.run_bind, pmf_norm]
  rw [← hrep, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨rawOut, st₁⟩ _ => ?_
  simp only [Function.comp_def, BDNForkPassState.toPure, bdnForkPrepareAgg, bdnForkFinalize,
    bdnPassGateCond]
  set forged := decWordPlainForgery.decode rawOut
  set tab0Res := bdnStepTab₀ P.toPairingGroupFamily caller.groupParameters caller.leftZeroWord
    caller.rightZeroWord forged.msg st₁.tab₀ (st₁.remBank.headD ⟨false, 0⟩)
  set pksCanon := forged.pks.map (cleanG₁ P caller.groupParameters)
  set pksRes := bdnStepTab₁ caller.leftOneWord (P.G₀.order caller.groupParameters)
    caller.bank.length caller.ans.length pksCanon
    (⟨tab0Res.2, st₁.tab₁, st₁.signed, st₁.aborted, st₁.count + 1, st₁.nq,
      st₁.remBank.tail, st₁.remAns⟩ : BDNForkPureState).toPass
  rw [show bdnStepTab₁ caller.leftOneWord (P.G₀.order caller.groupParameters)
      caller.bank.length caller.ans.length pksCanon
      ⟨tab0Res.2, st₁.tab₁, st₁.signed, st₁.aborted, st₁.count + 1, st₁.nq,
        st₁.remBank.tail, st₁.remAns, st₁.wtCache⟩ = pksRes from rfl]
  cases hfi : pksRes.1.forkIdx with
  | none => simp [BDNForkOutWord.toPure, interp_norm, pmf_norm]
  | some j =>
      dsimp only
      split_ifs with hcond
      · simp only [interp_norm, pmf_norm, bdnAggLoop]
        rw [← eval_bdnAggLoop_eq_memoize P caller.secParam caller.groupParameters
          caller.bank.length caller.leftOneWord pksRes.1
          ⟨caller.secParam, caller.groupParameters, caller.leftOneWord, caller.bank.length,
            pksRes.1, pksCanon, st₁.wtCache⟩
          pksCanon (P.G₁.encode caller.groupParameters 0) st₁.wtCache rfl rfl rfl rfl rfl,
          PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun aggSt _ => ?_
        by_cases hpair : P.pairEncoded (caller.groupParameters,
            P.elem₀OrZero caller.groupParameters forged.sig,
            P.G₁.encode caller.groupParameters (P.G₁.generator caller.groupParameters)) =
            P.pairEncoded (caller.groupParameters, tab0Res.1.hashWord, aggSt.aggKeyWord) <;>
          simp [hpair, BDNForkOutWord.toPure, interp_norm, pmf_norm]
      · simp [BDNForkOutWord.toPure, interp_norm, pmf_norm]

private theorem forkIdx_lt_of_mem_support_bdnForkPass (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (caller : BDNForkCaller P.toPairingGroupFamily)
    {o : BDNForkOutWord} {j : ℕ}
    (ho : o ∈ (ProbComp.eval (bdnForkPass P machine c e keyC keyD caller)).support)
    (hj : o.forkIdx = some j) :
    j < savedCoinBudget c e keyC keyD caller.secParam + 1 := by
  unfold bdnForkPass at ho
  supp_cases ho with ⟨out, _, ho⟩
  cases hprep : bdnForkPrepareAgg P c e keyC keyD (caller, out) with
  | none => rw [hprep] at ho; supp_cases ho; cases hj
  | some plan =>
      rw [hprep] at ho
      supp_cases ho with ⟨aggSt, _, rfl⟩
      dsimp only [bdnForkFinalize] at hj
      split_ifs at hj
      simp only [Option.some.injEq] at hj
      subst hj
      dsimp only [bdnForkPrepareAgg] at hprep
      split at hprep
      · cases hprep
      · split_ifs at hprep with hcond
        simp only [Option.some.injEq] at hprep
        subst hprep
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond.1.1.1.1.1.1.1.2

private theorem eval_bdnTwoPass_eq_memoize (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (s : List Bool) (bank : List BLSBankSample) (ans₁ ans₂ : List ℕ)
    (hbank : bank.length = forkK c e keyC keyD n)
    (hans₁ : ans₁.length = forkQ c e keyC keyD n)
    (hans₂ : ans₂.length = forkQ c e keyC keyD n) :
    let K := forkK c e keyC keyD n
    let Q := forkQ c e keyC keyD n
    let sampleWt : ℕ × List Bool → PMF ℕ :=
      fun _ => (ProbComp.eval (P.G₀.sampleExp n d)).map (· % P.G₀.order d)
    ProbComp.eval (if P.G₀.encode d v₀ == P.G₀.encode d 0 then return (0 : P.G₀.Carrier d)
      else do
        let outWord ← bdnForkTwoPassesWord P machine c e keyC keyD
          (⟨n, d, u₀, u₁, v₀⟩, ⟨s, bank, ans₁, ans₂⟩)
        return (P.decode₀ d outWord).getD 0) =
      ((OracleComp.interpret
        (fun key => memoize sampleWt (wtKeyMap P.toPairingGroupFamily d K key))
        (bdnTwoPassWeightOracle P machine c e keyC keyD n d u₀ u₁ v₀ s bank ans₁ ans₂ K Q)).run
        []).map Prod.fst := by
  intro K Q sampleWt
  unfold bdnTwoPassWeightOracle bdnForkTwoPassesWord
  by_cases hv : v₀ = 0
  · subst hv
    simp [interp_norm, pmf_norm]
  · have hvW : (P.G₀.encode d v₀ == P.G₀.encode d 0) = false := by simp [beq_eq_false_iff_ne, hv]
    simp only [hvW, hv, Bool.false_eq_true, ↓reduceIte, interp_norm, StateT.run_bind, pmf_norm]
    have hp1 := eval_bdnForkPass_eq_memoize P machine c e keyC keyD
      ⟨n, d, P.G₀.encode d u₀, P.G₁.encode d u₁, P.G₀.encode d v₀, s, bank, ans₁, []⟩
      K Q hbank hans₁
    dsimp only at hp1
    rw [show toWtCache [] = [] from rfl] at hp1
    rw [← hp1, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun first hfirst => ?_
    cases hfi : first.forkIdx with
    | none => simp [BDNForkOutWord.toPure, hfi, interp_norm, pmf_norm, P.decode₀_encode]
    | some j =>
        have hjlt := forkIdx_lt_of_mem_support_bdnForkPass P machine c e keyC keyD _ hfirst hfi
        have hsplLen : (ans₁.take j ++ ans₂.drop j).length = Q := by
          simp only [List.length_append, List.length_take, List.length_drop, hans₁, hans₂]
          omega
        simp only [BDNForkOutWord.toPure, hfi, Function.comp_def, interp_norm, StateT.run_bind,
          pmf_norm]
        have hp2 := eval_bdnForkPass_eq_memoize P machine c e keyC keyD
          ⟨n, d, P.G₀.encode d u₀, P.G₁.encode d u₁, P.G₀.encode d v₀, s, bank,
            ans₁.take j ++ ans₂.drop j, first.wtCache⟩ K Q hbank hsplLen
        dsimp only at hp2 ⊢
        rw [← hp2, PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun second _ => ?_
        dsimp only [Function.comp_def, BDNForkOutWord.toPure]
        by_cases hc : (second.forkIdx == some j &&
            decide (ans₁.getD j 0 % P.G₀.order d ≠ ans₂.getD j 0 % P.G₀.order d)) = true
        · simp only [hc, ↓reduceIte, interp_norm, pmf_norm]
          rfl
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, interp_norm, pmf_norm, P.decode₀_encode,
            Option.getD_some]

/-! ### Lemma 2: Eager weight oracle equals `Forking.onTapes` of `BDN.forkProgram` -/

private theorem forkExtractWord_encode (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (w₁ r₁ w₂ r₂ : ℕ) (σ₁ σ₂ : P.G₀.Carrier d) (fi₁ fi₂ : Option ℕ) (c₁ c₂ : List BDNWtEntry) :
    (P.decode₀ d (forkExtractWord P d
        ⟨fi₁, w₁, r₁, P.G₀.encode d σ₁, c₁⟩
        ⟨fi₂, w₂, r₂, P.G₀.encode d σ₂, c₂⟩)).getD 0 =
      forkExtract (P := P.toPairingGroupFamily) (d := d)
        ⟨(w₁ : ZMod (P.G₀.order d)), (r₁ : ZMod (P.G₀.order d)), σ₁⟩
        ⟨(w₂ : ZMod (P.G₀.order d)), (r₂ : ZMod (P.G₀.order d)), σ₂⟩ := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have hinv (a : ℕ) : ((if a % P.G₀.order d = 0 then 0 else
      powMod (P.G₀.order d) (a % P.G₀.order d) (P.G₀.order d - 2) : ℕ) :
      ZMod (P.G₀.order d)) = (a : ZMod (P.G₀.order d))⁻¹ := by
    split_ifs with h0
    · rw [(ZMod.natCast_eq_zero_iff a (P.G₀.order d)).mpr (Nat.dvd_of_mod_eq_zero h0),
        inv_zero, Nat.cast_zero]
    · rw [← ZMod.val_natCast (P.G₀.order d) a]
      exact powMod_sub_two_zmod (a : ZMod (P.G₀.order d))
        (by rwa [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero])
  have hdiffW : (((w₁ % P.G₀.order d + (P.G₀.order d - w₂ % P.G₀.order d)) % P.G₀.order d : ℕ) :
      ZMod (P.G₀.order d)) = (w₁ : ZMod (P.G₀.order d)) - (w₂ : ZMod (P.G₀.order d)) := by
    rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg,
      sub_eq_add_neg]
  dsimp only [forkExtractWord, forkExtract]
  rw [P.elem₀OrZero_eq_encode, P.elem₀OrZero_eq_encode, P.decode₀_encode, P.decode₀_encode,
    Option.getD_some, Option.getD_some, P.G₀.smul_encode, P.G₀.smul_encode, P.G₀.smul_encode,
    P.G₀.add_encode, P.G₀.smul_encode, P.decode₀_encode, Option.getD_some,
    hinv r₁, hinv r₂, hinv, hdiffW, ZMod.natCast_self_sub_one, neg_one_smul, ← sub_eq_add_neg]

private def evalWtEntry (P : PairingGroupFamily) (d : P.G₀.Desc) (K : ℕ)
    (u₁ : P.G₁.Carrier d) (table : Fin K × P.G₁.Carrier d → ZMod (P.G₀.order d))
    (entry : BDNTab₁Entry) (u : P.G₁.Carrier d) : ℕ :=
  if entry.forkIdx.isSome && (P.G₁.encode d u == P.G₁.encode d u₁) then entry.forkVal
  else if hlt : entry.stepIdx < K then (table (⟨entry.stepIdx, hlt⟩, u)).val
  else 0

private theorem interpret_pure_queryWtOracle (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (K : ℕ) (u₁ : P.G₁.Carrier d) (table : Fin K × P.G₁.Carrier d → ZMod (P.G₀.order d))
    (entry : BDNTab₁Entry) (u : P.G₁.Carrier d) :
    OracleComp.interpret (fun key => PMF.pure (table key).val)
        (queryWtOracle P d K (P.G₁.encode d u₁) entry (P.G₁.encode d u)) =
      PMF.pure (evalWtEntry P.toPairingGroupFamily d K u₁ table entry u) := by
  unfold queryWtOracle evalWtEntry
  split_ifs <;> simp [interp_norm, P.decode₁_encode]

private theorem bdnAggWeightOracle_pure_eq (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (K : ℕ) (u₁ : P.G₁.Carrier d) (table : Fin K × P.G₁.Carrier d → ZMod (P.G₀.order d))
    (entry : BDNTab₁Entry) (w : P.G₁.Carrier d → ZMod (P.G₀.order d))
    (hw : ∀ u : P.G₁.Carrier d,
      evalWtEntry P.toPairingGroupFamily d K u₁ table entry u = (w u).val) :
    ∀ (pks : List (P.G₁.Carrier d)) (acc : P.G₁.Carrier d),
      OracleComp.interpret (fun key => PMF.pure (table key).val)
          (bdnAggWeightOracle P d K (P.G₁.encode d u₁) entry (pks.map (P.G₁.encode d))
            (P.G₁.encode d acc)) =
        PMF.pure (P.G₁.encode d (acc + keyAgg (fun pk' _ => w pk') pks)) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  intro pks
  induction pks with
  | nil => intro acc; simp [bdnAggWeightOracle, keyAgg]
  | cons pk rest ih =>
      intro acc
      simp only [List.map_cons, bdnAggWeightOracle, cleanG₁_encode, OracleComp.interpret_bind,
        PMF.monad_bind_eq_bind, interpret_pure_queryWtOracle, PMF.pure_bind, P.G₁.smul_encode,
        P.G₁.add_encode, hw pk, ZMod.natCast_zmod_val]
      rw [ih (acc + w pk • pk)]
      simp [keyAgg, add_assoc]

private def Tab₀EntryRel (P : PairingGroupFamily) (d : P.G₀.Desc)
    (eW : BDNTab₀Entry) (eT : ForkEntry P d) : Prop :=
  eW.hashWord = P.G₀.encode d eT.hash ∧
  eW.sigWord = P.G₀.encode d eT.sig ∧
  eW.marked = eT.marked ∧
  (eW.exp : ZMod (P.G₀.order d)) = eT.exp

private def Tab₁EntryRel (P : PairingGroupFamily) (d : P.G₀.Desc) (K : ℕ)
    (u₁ : P.G₁.Carrier d) (table : Fin K × P.G₁.Carrier d → ZMod (P.G₀.order d))
    (log : List (List (P.G₁.Carrier d) × ℕ)) (L : List (P.G₁.Carrier d))
    (eW : BDNTab₁Entry) (wT : P.G₁.Carrier d → ZMod (P.G₀.order d)) : Prop :=
  eW.forkIdx = log.lookup L ∧ (eW.forkIdx.isSome → u₁ ∈ L) ∧
  ∀ u : P.G₁.Carrier d, evalWtEntry P d K u₁ table eW u = (wT u).val

private def Tab₁TableRel (P : PairingGroupFamily) (d : P.G₀.Desc) (K : ℕ)
    (u₁ : P.G₁.Carrier d) (table : Fin K × P.G₁.Carrier d → ZMod (P.G₀.order d))
    (tab₁W : List BDNTab₁Entry)
    (tab₁T : List (List (P.G₁.Carrier d) × (P.G₁.Carrier d → ZMod (P.G₀.order d))))
    (log : List (List (P.G₁.Carrier d) × ℕ)) : Prop :=
  ∀ L : List (P.G₁.Carrier d),
    match lookupTab₁ tab₁W (L.map (P.G₁.encode d)), tab₁T.lookup L with
    | none, none => log.lookup L = none
    | some eW, some wT => Tab₁EntryRel P d K u₁ table log L eW wT
    | _, _ => False

private theorem tab₁TableRel_cons (P : PairingGroupFamily) (d : P.G₀.Desc) (K : ℕ)
    (u₁ : P.G₁.Carrier d) (table : Fin K × P.G₁.Carrier d → ZMod (P.G₀.order d))
    {tab₁W : List BDNTab₁Entry}
    {tab₁T : List (List (P.G₁.Carrier d) × (P.G₁.Carrier d → ZMod (P.G₀.order d)))}
    {log log' : List (List (P.G₁.Carrier d) × ℕ)} {L : List (P.G₁.Carrier d)}
    {eW : BDNTab₁Entry} {wT : P.G₁.Carrier d → ZMod (P.G₀.order d)}
    (htab1 : Tab₁TableRel P d K u₁ table tab₁W tab₁T log)
    (hpks : eW.pks = L.map (P.G₁.encode d))
    (hlog : ∀ L', L' ≠ L → log'.lookup L' = log.lookup L')
    (hthis : Tab₁EntryRel P d K u₁ table log' L eW wT) :
    Tab₁TableRel P d K u₁ table (eW :: tab₁W) ((L, wT) :: tab₁T) log' := by
  intro L'
  have hbeq : ((L'.map (P.G₁.encode d)) == (L.map (P.G₁.encode d))) = (L' == L) := by
    simp [(List.map_injective_iff.mpr (P.G₁.encode_injective d)).eq_iff]
  simp only [lookupTab₁, List.find?_cons, List.lookup_cons, hpks, hbeq]
  by_cases he : L' = L
  · subst he
    simpa only [beq_self_eq_true] using hthis
  · simp only [beq_eq_false_iff_ne.mpr he]
    simpa only [lookupTab₁, Tab₁EntryRel, hlog L' he] using htab1 L'

private def PassRel (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (K _Q : ℕ)
    (u₀ v₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d)
    (bank : List BLSBankSample) (ans : List ℕ)
    (table : Fin K × P.G₁.Carrier d → ZMod (P.G₀.order d))
    (stW : BDNForkPureState)
    (stT : ForkCoreState P.toPairingGroupFamily d)
    (tapeT : List (ForkEntry P.toPairingGroupFamily d))
    (queries : List (ForkQuery P.toPairingGroupFamily d)) : Prop :=
  stW.count = stT.count ∧
  stW.nq = stT.nq ∧
  stT.nq = queries.length ∧
  stW.signed = stT.signed ∧
  stW.aborted = stT.aborted ∧
  stW.remBank = bank.drop stT.count ∧
  tapeT = (List.ofFn fun t : Fin K =>
    forkProgEntry (P := P.toPairingGroupFamily) (d := d) u₀ v₀
      ⟨(bank.getD t.val ⟨false, 0⟩).coin,
       ((bank.getD t.val ⟨false, 0⟩).exponent : ZMod (P.G₀.order d)),
       fun pk => table (t, pk)⟩).drop stT.count ∧
  stW.remAns = ans.drop stT.nq ∧
  (∀ m : List Bool,
    match lookupTab₀ stW.tab₀ m, stT.tab₀.lookup m with
    | none, none => True
    | some eW, some (eT, _) => Tab₀EntryRel P.toPairingGroupFamily d eW eT
    | _, _ => False) ∧
  Tab₁TableRel P.toPairingGroupFamily d K u₁ table stW.tab₁ stT.tab₁ stT.log

private theorem passRel_step_H₀ (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (K Q : ℕ)
    (u₀ v₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d)
    (bank : List BLSBankSample) (ans : List ℕ) (hbank : bank.length = K)
    (table : Fin K × P.G₁.Carrier d → ZMod (P.G₀.order d))
    (isSign : Bool) (m : List Bool)
    (stW : BDNForkPureState) (stT : ForkCoreState P.toPairingGroupFamily d)
    (tapeT : List (ForkEntry P.toPairingGroupFamily d))
    (queries : List (ForkQuery P.toPairingGroupFamily d))
    (hrel : PassRel P d K Q u₀ v₀ u₁ bank ans table stW stT tapeT queries) :
    let ansT : List (ZMod (P.G₀.order d)) := ans.map Nat.cast
    let res := bdnStepTab₀Pure P.toPairingGroupFamily d (P.G₀.encode d u₀)
      (P.G₀.encode d v₀) isSign m stW
    match isSign with
    | true =>
        let rT := runWithAnswers (0 : ZMod (P.G₀.order d))
          ((withSampleList (forkDefaultEntry (P := P.toPairingGroupFamily) (d := d))
            (forkCoreStep u₁) (.inl m)).run (stT, tapeT)) (ansT.drop queries.length)
        res.1 = P.G₀.encode d rT.1.1 ∧
        PassRel P d K Q u₀ v₀ u₁ bank ans table res.2 rT.1.2.1 rT.1.2.2 (queries ++ rT.2)
    | false =>
        let rT := runWithAnswers (0 : ZMod (P.G₀.order d))
          ((withSampleList (forkDefaultEntry (P := P.toPairingGroupFamily) (d := d))
            (forkCoreStep u₁) (.inr (.inl m))).run (stT, tapeT)) (ansT.drop queries.length)
        res.1 = P.G₀.encode d rT.1.1 ∧
        PassRel P d K Q u₀ v₀ u₁ bank ans table res.2 rT.1.2.1 rT.1.2.2 (queries ++ rT.2) := by
  obtain ⟨hc, hnq, hql, hsig, hab, hremB, htape, hremA, htab0, htab1⟩ := hrel
  have hmkRel : Tab₀EntryRel P.toPairingGroupFamily d
      (makeTab₀Entry P.toPairingGroupFamily d (P.G₀.encode d u₀) (P.G₀.encode d v₀) m
        (stW.remBank.headD ⟨false, 0⟩)) (tapeT.headD forkDefaultEntry) := by
    simp only [hremB, htape, List.headD_eq_head?_getD, List.head?_drop,
      ← List.getD_eq_getElem?_getD, List.getD_ofFn_eq_dite]
    split_ifs with hlt
    · simp only [Tab₀EntryRel, makeTab₀Entry, forkProgEntry, forkCoronH]
      cases (bank.getD stT.count ⟨false, 0⟩).coin <;> simp [P.G₀.smul_encode]
    · simp [List.getElem?_eq_none (show bank.length ≤ stT.count by omega), Tab₀EntryRel,
        makeTab₀Entry, forkDefaultEntry, P.G₀.smul_encode]
  set found := lookupTab₀ stW.tab₀ m
  set mk := makeTab₀Entry P.toPairingGroupFamily d (P.G₀.encode d u₀) (P.G₀.encode d v₀) m
    (stW.remBank.headD ⟨false, 0⟩)
  set entry := found.getD mk
  have htabStep : Tab₀EntryRel P.toPairingGroupFamily d entry
      (forkEntryOf stT m (tapeT.headD forkDefaultEntry)).1 ∧
      ∀ m' : List Bool,
        match lookupTab₀ (if found.isSome then stW.tab₀ else entry :: stW.tab₀) m',
            (forkInsert₀ stT m (tapeT.headD forkDefaultEntry)).lookup m' with
        | none, none => True
        | some a, some (b, _) => Tab₀EntryRel P.toPairingGroupFamily d a b
        | _, _ => False := by
    have hm := htab0 m
    unfold forkEntryOf forkInsert₀
    cases hf : found <;> cases ht : stT.tab₀.lookup m
    · refine ⟨by simpa [entry, hf] using hmkRel, fun m' => ?_⟩
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, entry, hf, Option.getD_none,
        lookupTab₀, List.find?_cons, List.lookup_cons]
      by_cases hmm : m' = m
      · subst hmm; simpa only [mk, makeTab₀Entry, beq_self_eq_true] using hmkRel
      · simp only [mk, makeTab₀Entry, beq_eq_false_iff_ne.mpr hmm]; exact htab0 m'
    · simp [found, hf, ht] at hm
    · simp [found, hf, ht] at hm
    · exact ⟨by simpa [entry, found, hf, ht] using hm,
        fun m' => by simpa only [Option.isSome_some, ↓reduceIte] using htab0 m'⟩
  obtain ⟨hcur, htab0'⟩ := htabStep
  cases isSign <;>
    dsimp only [PassRel, bdnStepTab₀Pure, bdnStepTab₀, withSampleList, forkCoreStep, StateT.run] <;>
    simp only [map_pure, runWithAnswers_pure, List.append_nil, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨hcur.1, by omega, hnq, hql, hsig, hab, by rw [hremB, List.tail_drop],
      by rw [htape, List.tail_drop], hremA, htab0', htab1⟩
  · exact ⟨hcur.2.1, by omega, hnq, hql, by simp [hsig], by rw [hab, hcur.2.2.1],
      by rw [hremB, List.tail_drop], by rw [htape, List.tail_drop], hremA, htab0', htab1⟩

private theorem passRel_step_H₁ (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (K Q : ℕ)
    (u₀ v₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d)
    (bank : List BLSBankSample) (ans : List ℕ)
    (table : Fin K × P.G₁.Carrier d → ZMod (P.G₀.order d))
    (L : List (P.G₁.Carrier d)) (stW : BDNForkPureState)
    (hstCount : stW.count ≤ K) (hstNq : stW.nq < Q)
    (stT : ForkCoreState P.toPairingGroupFamily d)
    (tapeT : List (ForkEntry P.toPairingGroupFamily d))
    (queries : List (ForkQuery P.toPairingGroupFamily d))
    (hrel : PassRel P d K Q u₀ v₀ u₁ bank ans table stW stT tapeT queries) :
    let ansT : List (ZMod (P.G₀.order d)) := ans.map Nat.cast
    let (entry, tab₁', nq', remAns') :=
      bdnStepTab₁Pure (P.G₁.encode d u₁) (P.G₀.order d) K Q (L.map (P.G₁.encode d)) stW
    let stW' : BDNForkPureState :=
      ⟨stW.tab₀, tab₁', stW.signed, stW.aborted, stW.count + 1, nq', stW.remBank.tail, remAns'⟩
    let rT := runWithAnswers (0 : ZMod (P.G₀.order d))
      ((withSampleList (forkDefaultEntry (P := P.toPairingGroupFamily) (d := d))
        (forkCoreStep u₁) (.inr (.inr L))).run (stT, tapeT)) (ansT.drop queries.length)
    Tab₁EntryRel P.toPairingGroupFamily d K u₁ table rT.1.2.1.log L entry rT.1.1 ∧
    PassRel P d K Q u₀ v₀ u₁ bank ans table stW' rT.1.2.1 rT.1.2.2 (queries ++ rT.2) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  obtain ⟨hc, hnq, hql, hsig, hab, hremB, htape, hremA, htab0, htab1⟩ := hrel
  have hmemEnc : (L.map (P.G₁.encode d)).contains (P.G₁.encode d u₁) = decide (u₁ ∈ L) := by
    simp
  have hhdT : (tapeT.headD forkDefaultEntry).weights =
      fun u => if hlt : stT.count < K then table (⟨stT.count, hlt⟩, u) else 0 := by
    funext u
    simp only [htape, List.headD_eq_head?_getD, List.head?_drop,
      ← List.getD_eq_getElem?_getD, List.getD_ofFn_eq_dite]
    split_ifs <;> rfl
  have hwtDef (fi : Option ℕ) (fv : ℕ) (u : P.G₁.Carrier d)
      (hnot : (fi.isSome && (P.G₁.encode d u == P.G₁.encode d u₁)) = false) :
      evalWtEntry P.toPairingGroupFamily d K u₁ table
          ⟨L.map (P.G₁.encode d), min stW.count K, fi, fv⟩ u =
        ((tapeT.headD forkDefaultEntry).weights u).val := by
    simp only [evalWtEntry, hnot, Bool.false_eq_true, ↓reduceIte, hhdT,
      show min stW.count K = stT.count by omega]
    split_ifs <;> simp [ZMod.val_zero]
  have hLrel := htab1 L
  dsimp only [PassRel, bdnStepTab₁Pure, bdnStepTab₁, BDNForkPureState.toPass, withSampleList,
    forkCoreStep, StateT.run]
  cases hf : lookupTab₁ stW.tab₁ (L.map (P.G₁.encode d)) <;> cases ht : stT.tab₁.lookup L
  · simp only [hf, ht] at hLrel
    by_cases hu : u₁ ∈ L
    · have hhdAns : stW.remAns.headD 0 % P.G₀.order d =
          (((ans.map (Nat.cast : ℕ → ZMod (P.G₀.order d))).drop queries.length).headD 0).val := by
        simp only [hremA, ← hql, List.headD_eq_head?_getD, List.head?_drop, List.getElem?_map]
        cases ans[stT.nq]? <;> simp [ZMod.val_zero, ZMod.val_natCast]
      have hthis : Tab₁EntryRel P.toPairingGroupFamily d K u₁ table ((L, stT.nq) :: stT.log) L
          ⟨L.map (P.G₁.encode d), min stW.count K, some stW.nq, stW.remAns.headD 0 % P.G₀.order d⟩
          (Function.update (tapeT.headD forkDefaultEntry).weights u₁
            (((ans.map (Nat.cast : ℕ → ZMod (P.G₀.order d))).drop queries.length).headD 0)) := by
        refine ⟨by simp [hnq], fun _ => hu, fun u => ?_⟩
        by_cases huEq : u = u₁
        · subst huEq
          simpa [evalWtEntry, Function.update_self] using hhdAns
        · rw [Function.update_of_ne huEq]
          exact hwtDef _ _ u (by simp [beq_eq_false_iff_ne, huEq])
      simp only [hmemEnc, decide_eq_true hu, hstNq, ↓reduceIte, ite_eq_left hu,
        Functor.map_map, runWithAnswers_map_query]
      exact ⟨hthis, by omega, by omega, by simp [hql], hsig, hab,
        by rw [hremB, List.tail_drop], by rw [htape, List.tail_drop],
        by rw [hremA, List.tail_drop], htab0,
        tab₁TableRel_cons _ _ _ _ _ htab1 rfl
          (fun L' hne => by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne]) hthis⟩
    · have hthis : Tab₁EntryRel P.toPairingGroupFamily d K u₁ table stT.log L
          ⟨L.map (P.G₁.encode d), min stW.count K, none, 0⟩
          (tapeT.headD forkDefaultEntry).weights :=
        ⟨hLrel.symm, fun h => absurd h Bool.false_ne_true, fun u => hwtDef none 0 u rfl⟩
      simp only [hmemEnc, decide_eq_false hu, Bool.false_eq_true, ↓reduceIte, ite_eq_right hu,
        map_pure, runWithAnswers_pure, List.append_nil]
      exact ⟨hthis, by omega, hnq, hql, hsig, hab, by rw [hremB, List.tail_drop],
        by rw [htape, List.tail_drop], hremA, htab0,
        tab₁TableRel_cons _ _ _ _ _ htab1 rfl (fun _ _ => rfl) hthis⟩
  · simp [hf, ht] at hLrel
  · simp [hf, ht] at hLrel
  · simp only [hf, ht] at hLrel
    simp only [map_pure, runWithAnswers_pure, List.append_nil]
    exact ⟨hLrel, by omega, hnq, hql, hsig, hab, by rw [hremB, List.tail_drop],
      by rw [htape, List.tail_drop], hremA, htab0, htab1⟩

private theorem passRel_run (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (K Q : ℕ)
    (u₀ v₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d)
    (bank : List BLSBankSample) (ans : List ℕ) (hbank : bank.length = K)
    (table : Fin K × P.G₁.Carrier d → ZMod (P.G₀.order d)) :
    ∀ {β : Type} {m : ℕ} (prog : OracleComp RawWordSpec β), prog.IsQueryBounded m →
      ∀ (stW : BDNForkPureState) (stT : ForkCoreState P.toPairingGroupFamily d)
        (tapeT : List (ForkEntry P.toPairingGroupFamily d))
        (queries : List (ForkQuery P.toPairingGroupFamily d)),
      stW.count + m ≤ K → stW.nq + m ≤ Q →
      PassRel P d K Q u₀ v₀ u₁ bank ans table stW stT tapeT queries →
      let ansT : List (ZMod (P.G₀.order d)) := ans.map Nat.cast
      let rT := runWithAnswers (0 : ZMod (P.G₀.order d))
        ((OracleComp.interpret (withSampleList forkDefaultEntry (forkCoreStep u₁))
          (OracleComp.interpret (fun req => plainWordQuery P d req.1 req.2) prog)).run
          (stT, tapeT)) (ansT.drop queries.length)
      ∃ stW' : BDNForkPureState,
        OracleComp.interpret (fun key => PMF.pure (table key).val)
            ((OracleComp.interpret
              (bdnStepWeightOracle P d K Q (P.G₀.encode d u₀) (P.G₁.encode d u₁)
                (P.G₀.encode d v₀)) prog).run stW) =
          PMF.pure (rT.1.1, stW') ∧
        stW'.count ≤ stW.count + m ∧ stW'.nq ≤ stW.nq + m ∧
        PassRel P d K Q u₀ v₀ u₁ bank ans table stW' rT.1.2.1 rT.1.2.2 (queries ++ rT.2) := by
  intro β m prog hbd
  induction hbd with
  | pure a n => exact fun stW _ _ _ _ _ hrel =>
      ⟨stW, by simp [interp_norm, pmf_norm], Nat.le_add_right _ _, Nat.le_add_right _ _,
        by simpa using hrel⟩
  | liftBind req cont n _ ih =>
      intro stW stT tapeT queries hK hQ hrel
      set hW := bdnStepWeightOracle P d K Q (P.G₀.encode d u₀) (P.G₁.encode d u₁) (P.G₀.encode d v₀)
      set r1 := runWithAnswers (0 : ZMod (P.G₀.order d))
        ((OracleComp.interpret (withSampleList forkDefaultEntry (forkCoreStep u₁))
          (plainWordQuery P d req.1 req.2)).run (stT, tapeT))
        ((ans.map Nat.cast).drop queries.length)
      let StepGoal : Prop := ∃ stW₁ : BDNForkPureState,
        OracleComp.interpret (fun key => PMF.pure (table key).val) ((hW req).run stW) =
          PMF.pure (r1.1.1, stW₁) ∧
        stW₁.count ≤ stW.count + 1 ∧ stW₁.nq ≤ stW.nq + 1 ∧
        PassRel P d K Q u₀ v₀ u₁ bank ans table stW₁ r1.1.2.1 r1.1.2.2 (queries ++ r1.2)
      have hstep : StepGoal := by
        have htab₀ (isSign : Bool) (m : List Bool)
            (hreq : req = if isSign then (false, m) else (true, false :: m)) : StepGoal := by
          have hs := passRel_step_H₀ P d K Q u₀ v₀ u₁ bank ans hbank table isSign m
            stW stT tapeT queries hrel
          cases isSign <;> subst hreq <;>
          · refine ⟨(bdnStepTab₀Pure _ _ _ _ _ m stW).2, ?_, le_rfl, Nat.le_succ _,
              by simpa [r1, plainWordQuery, interp_norm, runWithAnswers_map] using hs.2⟩
            simpa [hW, r1, plainWordQuery, interp_norm, runWithAnswers_map, pmf_norm] using
              congrArg (fun x => PMF.pure (x, (bdnStepTab₀Pure _ _ _ _ _ m stW).2)) hs.1
        rcases req with ⟨false | true, word⟩
        · exact htab₀ true word rfl
        · rcases word with _ | ⟨false | true, rest⟩
          · exact ⟨stW, by simp only [hW, run_bdnStepWeightOracle_nil, r1, plainWordQuery,
              interp_norm, runWithAnswers_pure, pmf_norm], Nat.le_succ _, Nat.le_succ _,
              by simpa [r1, plainWordQuery, interp_norm, runWithAnswers_pure] using hrel⟩
          · exact htab₀ false rest rfl
          · set dec := (Decoder.bits.pair Decoder.bits.list).decode rest
            set pk' := (P.decode₁ d dec.1).getD 0
            set L := dec.2.map fun w => (P.decode₁ d w).getD 0
            have hs := passRel_step_H₁ P d K Q u₀ v₀ u₁ bank ans table L stW
              (by omega) (by omega) stT tapeT queries hrel
            dsimp only at hs
            set res1 := bdnStepTab₁Pure (P.G₁.encode d u₁) (P.G₀.order d) K Q
              (L.map (P.G₁.encode d)) stW
            refine ⟨⟨stW.tab₀, res1.2.1, stW.signed, stW.aborted, stW.count + 1, res1.2.2.1,
              stW.remBank.tail, res1.2.2.2⟩, ?_, le_rfl, bdnStepTab₁_nq_le ..,
              by simpa only [r1, plainWordQuery, interp_norm, runWithAnswers_map, dec, L, res1]
                using hs.2⟩
            simp only [hW, run_bdnStepWeightOracle_H₁, dec, map_cleanG₁_eq, cleanG₁_eq_encode,
              L, r1, plainWordQuery, interp_norm, runWithAnswers_map, pmf_norm,
              interpret_pure_queryWtOracle, res1]
            exact congrArg PMF.pure (Prod.ext (congrArg encNat (hs.1.2.2 pk')) rfl)
      obtain ⟨stW₁, h1eq, hc₁, hnq₁, hrel₁⟩ := hstep
      simp only [interp_norm, StateT.run_bind, runWithAnswers_bind, pmf_norm]
      rw [h1eq, PMF.pure_bind]
      obtain ⟨stW', heq, hc', hnq', hrel'⟩ := ih r1.1.1 stW₁ r1.1.2.1 r1.1.2.2 (queries ++ r1.2)
        (by omega) (by omega) hrel₁
      rw [List.length_append, ← List.drop_drop] at heq hrel'
      exact ⟨stW', heq, by omega, by omega, by simpa only [List.append_assoc] using hrel'⟩

private theorem length_output_savedRawWordReplay_uncond {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (pk coins : List Bool) {β : Type} (oracle : Bool × List Bool → StateT β PMF (List Bool))
    {w : List Bool} {s s' : β}
    (h : (w, s') ∈ ((OracleComp.interpret oracle
      (savedRawWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
        c e keyC keyD (n, pk, coins))).run s).support) :
    w.length ≤ savedCoinBudget c e keyC keyD n := by
  by_cases hpk : pk.length ≤ keyC * (n + 1) ^ keyD
  · exact length_of_mem_support_savedRawWordReplay machine oracle c e keyC keyD n hpk h
  · simp only [savedRawWordReplay, hpk, ↓reduceIte, OracleComp.interpret_pure, StateT.run_pure,
      PMF.monad_pure_eq_pure, PMF.support_pure, Set.mem_singleton_iff] at h
    obtain ⟨rfl, _⟩ := Prod.mk.inj h
    exact Nat.zero_le _

private theorem interpret_pure_bdnPass_post_eq (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (K budget nqFinal totalLen : ℕ)
    (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (table : Fin K × P.G₁.Carrier d → ZMod (P.G₀.order d))
    (forged : WordPlainForgery) (msgEntry : BDNTab₀Entry) (pksEntry : BDNTab₁Entry)
    (st₂W : BDNForkPureState) (stT : ForkCoreState P.toPairingGroupFamily d)
    (eT : ForkEntry P.toPairingGroupFamily d) (iT : ℕ)
    (hmsg : P.G₀.Carrier d) (wT : P.G₁.Carrier d → ZMod (P.G₀.order d))
    (qs : List (ForkQuery P.toPairingGroupFamily d))
    (hpksLen : (forged.pks.map (cleanG₁ P d)).length ≤ budget)
    (hnqFinal : nqFinal = totalLen) (hqLen : totalLen = qs.length)
    (hsig : st₂W.signed = stT.signed) (hab : st₂W.aborted = stT.aborted)
    (hlook₀ : stT.tab₀.lookup forged.msg = some (eT, iT))
    (hmsgRel : Tab₀EntryRel P.toPairingGroupFamily d msgEntry eT) (heTHash : eT.hash = hmsg)
    (htab₁Rel : Tab₁EntryRel P.toPairingGroupFamily d K u₁ table stT.log
      (forged.pks.map fun w => (P.decode₁ d w).getD 0) pksEntry wT) :
    let Q := budget + 1
    let typedPks := forged.pks.map fun w => (P.decode₁ d w).getD 0
    let pksCanon := typedPks.map (P.G₁.encode d)
    let fin := forkFinish u₁ v₀ (⟨decodePlainForgery P d forged, hmsg, wT⟩, stT)
    let alg : Option (Fin Q) × ((Option ℕ × ForkOut P.toPairingGroupFamily d) ×
        List (ForkQuery P.toPairingGroupFamily d)) :=
      (validIndex Q qs.length fin.1, (fin, qs))
    ∃ oW : BDNForkPureOut,
      OracleComp.interpret (fun key => PMF.pure (table key).val)
          (match pksEntry.forkIdx with
          | none => pure ⟨none, 0, 0, P.G₀.encode d 0⟩
          | some j =>
              if bdnPassGateCond P.toPairingGroupFamily d (P.G₁.encode d u₁) (P.G₀.encode d v₀)
                  budget nqFinal j pksCanon st₂W.signed st₂W.aborted forged.msg msgEntry then do
                let aggKeyWord ←
                  bdnAggWeightOracle P d K (P.G₁.encode d u₁) pksEntry pksCanon (P.G₁.encode d 0)
                let sigWord := P.elem₀OrZero d forged.sig
                let verOk :=
                  P.pairEncoded (d, sigWord, P.G₁.encode d (P.G₁.generator d)) ==
                    P.pairEncoded (d, msgEntry.hashWord, aggKeyWord)
                if verOk then pure ⟨some j, pksEntry.forkVal, msgEntry.exp, sigWord⟩
                else pure ⟨none, 0, 0, P.G₀.encode d 0⟩
              else pure ⟨none, 0, 0, P.G₀.encode d 0⟩) =
        PMF.pure oW ∧
      oW.forkIdx = alg.1.map Fin.val ∧
      (∀ j : Fin Q, alg.1 = some j →
        (oW.pkWeight : ZMod (P.G₀.order d)) = alg.2.1.2.pkWeight ∧
        (oW.exp : ZMod (P.G₀.order d)) = alg.2.1.2.exp ∧
        oW.sigWord = P.G₀.encode d alg.2.1.2.sig) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  intro Q typedPks pksCanon fin alg
  have hdec : decodePlainForgery P d forged =
      ⟨typedPks, forged.msg, (P.decode₀ d forged.sig).getD 0⟩ := rfl
  cases hfi : pksEntry.forkIdx with
  | none =>
      have hlog : stT.log.lookup typedPks = none := htab₁Rel.1.symm.trans hfi
      have halg : alg.1 = none := by simp [alg, fin, forkFinish, hdec, hlook₀, hlog, validIndex]
      exact ⟨_, OracleComp.interpret_pure _ _, by simp [halg], fun _ hj => by simp [halg] at hj⟩
  | some j =>
      have hlogSome : stT.log.lookup typedPks = some j := htab₁Rel.1.symm.trans hfi
      have hpksLen' : pksCanon.length ≤ budget := by
        simpa only [pksCanon, typedPks, ← map_cleanG₁_eq] using hpksLen
      have hexp : msgEntry.exp % P.G₀.order d ≠ 0 ↔ eT.exp ≠ 0 := by
        rw [← hmsgRel.2.2.2, ne_eq, ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
      have hcondIff :
          bdnPassGateCond P.toPairingGroupFamily d (P.G₁.encode d u₁) (P.G₀.encode d v₀)
            budget nqFinal j pksCanon st₂W.signed st₂W.aborted forged.msg msgEntry = true ↔
          (j < qs.length ∧ j < Q ∧ typedPks.Nodup ∧ u₁ ∈ typedPks ∧
            forged.msg ∉ stT.signed ∧ stT.aborted = false ∧ eT.hash = eT.exp • v₀ ∧
            eT.exp ≠ 0) := by
        simp only [bdnPassGateCond, Bool.and_eq_true, decide_eq_true_eq, pksCanon,
          List.nodup_map_iff (P.G₁.encode_injective d), Bool.not_eq_true', Bool.eq_false_iff,
          ne_eq, List.contains_iff_mem, List.mem_map, encode₁_eq_iff, exists_eq_right, hsig, hab,
          hmsgRel.1, P.G₀.smul_encode, hmsgRel.2.2.2, beq_iff_eq, encode₀_eq_iff, hexp,
          hnqFinal, hqLen, hpksLen']
        tauto
      have hpkW : (pksEntry.forkVal : ZMod (P.G₀.order d)) = wT u₁ := by
        simpa [evalWtEntry, hfi, ZMod.natCast_zmod_val] using
          congrArg (Nat.cast : ℕ → ZMod (P.G₀.order d)) (htab₁Rel.2.2 u₁)
      dsimp only
      split_ifs with hcond
      · have haggEq := bdnAggWeightOracle_pure_eq P d K u₁ table pksEntry wT htab₁Rel.2.2
          typedPks 0
        simp only [pksCanon, OracleComp.interpret_bind, PMF.monad_bind_eq_bind, haggEq,
          zero_add, PMF.pure_bind]
        obtain ⟨hjQs, hjQ, hnd, hmem, hfresh, habF, hhash, hexp'⟩ := hcondIff.mp hcond
        split_ifs with hver <;>
          simp only [P.elem₀OrZero_eq_encode, hmsgRel.1, heTHash, P.pairEncoded_encode,
            beq_iff_eq, (P.GT.encode_injective d).eq_iff] at hver
        · have hfinT : fin = (some j, ⟨wT u₁, eT.exp, (P.decode₀ d forged.sig).getD 0⟩) := by
            simp only [fin, forkFinish, hdec, hlook₀, hlogSome]
            exact ite_eq_left ⟨⟨hmem, hfresh, List.ne_nil_of_mem hmem, hnd, hver⟩,
              habF, hhash, hexp'⟩
          refine ⟨_, OracleComp.interpret_pure _ _,
            by simp [alg, hfinT, validIndex, hjQs, hjQ], fun _ _ => ?_⟩
          simp only [alg, hfinT]
          exact ⟨hpkW, hmsgRel.2.2.2, P.elem₀OrZero_eq_encode d _⟩
        · have halg : alg.1 = none := by
            simp only [alg, fin, forkFinish, hdec, hlook₀, hlogSome]
            rw [ite_eq_right fun hc => hver hc.1.2.2.2.2]
            rfl
          exact ⟨_, OracleComp.interpret_pure _ _, by simp [halg], fun _ hj => by simp [halg] at hj⟩
      · have halg : alg.1 = none := by
          simp only [alg, fin, forkFinish, hdec, hlook₀, hlogSome, validIndex]
          split_ifs with hf
          · exact dite_eq_right fun hv => hcond (hcondIff.mpr
              ⟨hv.2, hv.1, hf.1.2.2.2.1, hf.1.1, hf.1.2.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩)
          · rfl
        exact ⟨_, OracleComp.interpret_pure _ _, by simp [halg], fun _ hj => by simp [halg] at hj⟩

private theorem interpret_pure_bdnPassWeightOracle_eq (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (s : List Bool) (bank : List BLSBankSample) (ans : List ℕ)
    (hbank : bank.length = forkK c e keyC keyD n)
    (hans : ans.length = forkQ c e keyC keyD n)
    (table : Fin (forkK c e keyC keyD n) × P.G₁.Carrier d → ZMod (P.G₀.order d)) :
    let K := forkK c e keyC keyD n
    let Q := forkQ c e keyC keyD n
    let x : Fin K → ForkRaw P.toPairingGroupFamily d := fun t =>
      ⟨(bank.getD t.val ⟨false, 0⟩).coin,
       ((bank.getD t.val ⟨false, 0⟩).exponent : ZMod (P.G₀.order d)),
       fun pk => table (t, pk)⟩
    let h : Fin Q → ZMod (P.G₀.order d) := fun i => (ans.getD i.val 0 : ZMod (P.G₀.order d))
    let alg := forkingAlgorithm (H := ZMod (P.G₀.order d)) 0 Q
      (forkProgram (savedCoinPlainForger P d machine c e keyC keyD n) u₀ u₁ v₀) (s, x) h
    ∃ oW : BDNForkPureOut,
      OracleComp.interpret (fun key => PMF.pure (table key).val)
          (bdnPassWeightOracle P machine c e keyC keyD n d
            (P.G₀.encode d u₀) (P.G₁.encode d u₁) (P.G₀.encode d v₀) s bank ans K Q) =
        PMF.pure oW ∧
      oW.forkIdx = alg.1.map Fin.val ∧
      (∀ j : Fin Q, alg.1 = some j →
        (oW.pkWeight : ZMod (P.G₀.order d)) = alg.2.1.2.pkWeight ∧
        (oW.exp : ZMod (P.G₀.order d)) = alg.2.1.2.exp ∧
        oW.sigWord = P.G₀.encode d alg.2.1.2.sig) := by
  intro K Q x h alg
  let budget := savedCoinBudget c e keyC keyD n
  let inp := encProd P.G₀.encDesc encBits (d, P.G₁.encode d u₁)
  let hT := withSampleList (forkDefaultEntry (d := d)) (forkCoreStep u₁)
  let ansT : List (ZMod (P.G₀.order d)) := ans.map Nat.cast
  obtain ⟨st₁W, hrepEq, hc₁, hnq₁, hrel₁⟩ := passRel_run P d K Q u₀ v₀ u₁ bank ans hbank table
    _ (isQueryBounded_savedRawWordReplay machine _ (fun _ _ => IsCostBounded.query _)
      c e keyC keyD n inp s)
    ⟨[], [], [], false, 0, 0, bank, ans⟩ ForkCoreState.init
    (List.ofFn fun t : Fin K => forkProgEntry u₀ v₀ (x t)) []
    (by dsimp only [K, forkK, budget]; omega) (by dsimp only [Q, forkQ, budget]; omega)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, fun _ => rfl⟩
  simp only [List.length_nil, List.drop_zero] at hrepEq
  set r₀ := runWithAnswers (0 : ZMod (P.G₀.order d))
    ((OracleComp.interpret hT (OracleComp.interpret (fun req => plainWordQuery P d req.1 req.2)
      (bdnReplayProg machine c e keyC keyD n inp s))).run
      (ForkCoreState.init, List.ofFn fun t : Fin K => forkProgEntry u₀ v₀ (x t))) ansT
  have hrawLen : r₀.1.1.length ≤ budget :=
    length_output_savedRawWordReplay_uncond machine c e keyC keyD n inp s _ (by
      rw [(OracleComp.map_run_interpret
        (OracleComp.isMonadHom_evalWith (h := fun k => PMF.pure (table k).val)) ..).symm.trans
        (by simpa only [← OracleComp.evalWith_eq_interpret] using hrepEq), PMF.support_pure]
      exact Set.mem_singleton _)
  set forged := decWordPlainForgery.decode r₀.1.1
  set typedPks := forged.pks.map fun w => (P.decode₁ d w).getD 0
  set tab0Res := bdnStepTab₀ P.toPairingGroupFamily d (P.G₀.encode d u₀) (P.G₀.encode d v₀)
    forged.msg st₁W.tab₀ (st₁W.remBank.headD ⟨false, 0⟩)
  set st₂W : BDNForkPureState := ⟨tab0Res.2, st₁W.tab₁, st₁W.signed, st₁W.aborted,
    st₁W.count + 1, st₁W.nq, st₁W.remBank.tail, st₁W.remAns⟩
  have hstep₀ := passRel_step_H₀ P d K Q u₀ v₀ u₁ bank ans hbank table false forged.msg
    st₁W r₀.1.2.1 r₀.1.2.2 r₀.2 hrel₁
  set r₁ := runWithAnswers (0 : ZMod (P.G₀.order d))
    ((hT (.inr (.inl forged.msg))).run r₀.1.2) (ansT.drop r₀.2.length)
  have hstep₁ := passRel_step_H₁ P d K Q u₀ v₀ u₁ bank ans table typedPks st₂W
    (by dsimp only [st₂W, K, forkK, budget] at hc₁ ⊢; omega)
    (by dsimp only [st₂W, Q, forkQ, budget] at hnq₁ ⊢; omega)
    r₁.1.2.1 r₁.1.2.2 (r₀.2 ++ r₁.2) hstep₀.2
  set r₂ := runWithAnswers (0 : ZMod (P.G₀.order d))
    ((hT (.inr (.inr typedPks))).run r₁.1.2) (ansT.drop (r₀.2 ++ r₁.2).length)
  simp only [bdnPassWeightOracle, bdnReplayProg, interp_norm, pmf_norm]
  rw [hrepEq, PMF.pure_bind, map_cleanG₁_eq P d forged.pks]
  set pksRes := bdnStepTab₁Pure (P.G₁.encode d u₁) (P.G₀.order d) K Q
    (typedPks.map (P.G₁.encode d)) st₂W
  obtain ⟨_, hnq₂, hql₂, hsig₂, hab₂, _, _, _, htab₀₂, _⟩ := hstep₁.2
  have hlook₂ := htab₀₂ forged.msg
  rw [lookupTab₀_bdnStepTab₀_self] at hlook₂
  rcases htr : r₂.1.2.1.tab₀.lookup forged.msg with _ | ⟨eT, iT⟩ <;> rw [htr] at hlook₂
  · exact hlook₂.elim
  · let fin := forkFinish u₁ v₀ (⟨decodePlainForgery P d forged, r₁.1.1, r₂.1.1⟩, r₂.1.2.1)
    have hrunAlg : runWithAnswers (0 : ZMod (P.G₀.order d))
        (forkProgram (savedCoinPlainForger P d machine c e keyC keyD n) u₀ u₁ v₀ (s, x)) ansT =
        (fin, r₀.2 ++ r₁.2 ++ r₂.2) := by
      dsimp only [forkProgram, forkCoreRun, bdnRun, savedCoinPlainForger,
        fin, r₂, r₁, forged, typedPks, r₀, inp, hT, bdnReplayProg]
      rw [runWithAnswers_map, OracleComp.interpret_bind, StateT.run_bind, runWithAnswers_bind,
        OracleComp.interpret_map, StateT.run_map, runWithAnswers_map]
      simp only [interp_norm, StateT.run_bind, StateT.run_pure, runWithAnswers_bind,
        runWithAnswers_pure, List.drop_drop, ← List.length_append, List.append_nil,
        ← List.append_assoc, Function.comp_def, decodePlainForgery]
    have halg : alg = (validIndex Q (r₀.2 ++ r₁.2 ++ r₂.2).length fin.1,
        (fin, r₀.2 ++ r₁.2 ++ r₂.2)) := by
      dsimp only [alg, forkingAlgorithm]
      rw [List.ofFn_getD_eq_map_of_length (f := (Nat.cast : ℕ → ZMod (P.G₀.order d))) 0 hans,
        hrunAlg]
    rw [halg]
    clear_value r₀
    exact interpret_pure_bdnPass_post_eq P d K budget pksRes.2.2.1 (r₀.2 ++ r₁.2 ++ r₂.2).length
      u₁ v₀ table forged tab0Res.1 pksRes.1 st₂W r₂.1.2.1 eT iT r₁.1.1 r₂.1.1 _
      (by simpa only [List.length_map] using
        (decWordPlainForgery_pks_length_le r₀.1.1).trans hrawLen)
      (hnq₂.trans hql₂) rfl hsig₂ hab₂ htr hlook₂
      (P.G₀.encode_injective d (hlook₂.1.symm.trans hstep₀.1)) hstep₁.1

private theorem interpret_pure_bdnTwoPassWeightOracle_eq (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (d : P.G₀.Desc)
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (s : List Bool) (cs : Fin (forkK c e keyC keyD n) → Bool)
    (rhos : Fin (forkK c e keyC keyD n) → ℕ)
    (ans₁ ans₂ : Fin (forkQ c e keyC keyD n) → ℕ)
    (table : Fin (forkK c e keyC keyD n) × P.G₁.Carrier d → ZMod (P.G₀.order d)) :
    let K := forkK c e keyC keyD n
    let Q := forkQ c e keyC keyD n
    let bank := List.ofFn fun i : Fin K => BLSBankSample.mk (cs i) (rhos i)
    let x : Fin K → ForkRaw P.toPairingGroupFamily d := fun t =>
      ⟨cs t, (rhos t : ZMod (P.G₀.order d)), fun pk => table (t, pk)⟩
    let h₁ : Fin Q → ZMod (P.G₀.order d) := fun i => (ans₁ i : ZMod (P.G₀.order d))
    let h₂ : Fin Q → ZMod (P.G₀.order d) := fun i => (ans₂ i : ZMod (P.G₀.order d))
    OracleComp.interpret (fun key => PMF.pure (table key).val)
        (bdnTwoPassWeightOracle P machine c e keyC keyD n d u₀ u₁ v₀ s bank
          (List.ofFn ans₁) (List.ofFn ans₂) K Q) =
      PMF.pure (if v₀ = 0 then 0 else
        match Forking.onTapes
          (forkingAlgorithm (H := ZMod (P.G₀.order d)) 0 Q
            (forkProgram (savedCoinPlainForger P d machine c e keyC keyD n) u₀ u₁ v₀))
          (s, x) h₁ h₂ with
        | some (_, ⟨⟨_, o₁⟩, _⟩, ⟨⟨_, o₂⟩, _⟩) => forkExtract o₁ o₂
        | none => 0) := by
  intro K Q bank x h₁ h₂
  unfold bdnTwoPassWeightOracle
  by_cases hv : v₀ = 0
  · simp [hv, interp_norm]
  · simp only [hv, ↓reduceIte, OracleComp.interpret_bind, PMF.monad_bind_eq_bind]
    have hxEq : (fun t : Fin K =>
        (⟨(bank.getD t.val ⟨false, 0⟩).coin,
          ((bank.getD t.val ⟨false, 0⟩).exponent : ZMod (P.G₀.order d)),
          fun pk => table (t, pk)⟩ : ForkRaw P.toPairingGroupFamily d)) = x :=
      funext fun t => by simp only [bank, x, List.getD_ofFn_of_lt _ t.isLt]
    have hh₁Eq : (fun i : Fin Q => ((List.ofFn ans₁).getD i.val 0 : ZMod (P.G₀.order d))) = h₁ :=
      funext fun i => by simp only [h₁, List.getD_ofFn_of_lt _ i.isLt]
    obtain ⟨o₁, ho₁Eq, ho₁Idx, ho₁Data⟩ := interpret_pure_bdnPassWeightOracle_eq P machine c e keyC
      keyD n d u₀ u₁ v₀ s bank (List.ofFn ans₁) (by simp [bank, K]) (by simp) table
    rw [hxEq, hh₁Eq] at ho₁Idx ho₁Data
    rw [ho₁Eq, PMF.pure_bind]
    set alg₁ := forkingAlgorithm (H := ZMod (P.G₀.order d)) 0 Q
      (forkProgram (savedCoinPlainForger P d machine c e keyC keyD n) u₀ u₁ v₀) (s, x) h₁
    unfold Forking.onTapes
    dsimp only
    cases h1 : alg₁.1 with
    | none => simp [show o₁.forkIdx = none by simp [ho₁Idx, h1], interp_norm]
    | some j =>
        rw [show o₁.forkIdx = some j.val by simp [ho₁Idx, h1]]
        dsimp only
        have hsplLen : ((List.ofFn ans₁).take j.val ++ (List.ofFn ans₂).drop j.val).length = Q := by
          simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn]
          omega
        have hsplEq : (fun i : Fin Q =>
            (((List.ofFn ans₁).take j.val ++ (List.ofFn ans₂).drop j.val).getD i.val 0 :
              ZMod (P.G₀.order d))) = Forking.splice j h₁ h₂ := funext fun i => by
          rw [← Forking.ofFn_splice j ans₁ ans₂, List.getD_ofFn_of_lt _ i.isLt]
          simp only [Forking.splice, h₁, h₂]
          split_ifs <;> rfl
        obtain ⟨o₂, ho₂Eq, ho₂Idx, ho₂Data⟩ := interpret_pure_bdnPassWeightOracle_eq P machine c e
          keyC keyD n d u₀ u₁ v₀ s bank
          ((List.ofFn ans₁).take j.val ++ (List.ofFn ans₂).drop j.val)
          (by simp [bank, K]) hsplLen table
        rw [hxEq, hsplEq] at ho₂Idx ho₂Data
        simp only [OracleComp.interpret_bind, PMF.monad_bind_eq_bind]
        rw [ho₂Eq, PMF.pure_bind]
        set alg₂ := forkingAlgorithm (H := ZMod (P.G₀.order d)) 0 Q
          (forkProgram (savedCoinPlainForger P d machine c e keyC keyD n) u₀ u₁ v₀)
          (s, x) (Forking.splice j h₁ h₂)
        have hcIff : (o₂.forkIdx == some j.val &&
            decide ((List.ofFn ans₁).getD j.val 0 % P.G₀.order d ≠
              (List.ofFn ans₂).getD j.val 0 % P.G₀.order d)) = true ↔
            alg₂.1 = some j ∧ h₁ j ≠ h₂ j := by
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ho₂Idx,
            List.getD_ofFn_of_lt _ j.isLt, h₁, h₂, ne_eq, ZMod.natCast_eq_natCast_iff']
          cases alg₂.1 <;> simp [Fin.ext_iff]
        by_cases hc : alg₂.1 = some j ∧ h₁ j ≠ h₂ j
        · rw [ite_eq_left (hcIff.mpr hc), ite_eq_left hc]
          obtain ⟨hw₁, hr₁, hσ₁⟩ := ho₁Data j h1
          obtain ⟨hw₂, hr₂, hσ₂⟩ := ho₂Data j hc.1
          simp only [OracleComp.interpret_pure]
          exact congrArg PMF.pure (by rw [hσ₁, hσ₂, forkExtractWord_encode, hw₁, hr₁, hw₂, hr₂])
        · rw [ite_eq_right (mt hcIff.mp hc), ite_eq_right hc]
          simp [interp_norm]

/-! ### Exact `PMF` law equality and `CloseTo` sampling bound -/

private theorem pi_forkRawSrc_split (P : PairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₁.Carrier d)] (K : ℕ) (coin : PMF Bool)
    (expLaw : PMF (ZMod (P.G₀.order d))) :
    PMF.iid (forkRawSrc P d coin expLaw) K =
      (PMF.iid coin K).bind fun cs =>
        (PMF.iid expLaw K).bind fun rhos =>
          (PMF.pi (fun _ : WtKey P d K => expLaw)).map fun table t =>
            ⟨cs t, rhos t, fun pk => table (t, pk)⟩ := by
  have hpi :
      PMF.iid (PMF.pi (fun _ : P.G₁.Carrier d => expLaw)) K =
        (PMF.pi (fun _ : WtKey P d K => expLaw)).map (fun table t pk => table (t, pk)) := by
    rw [Cslib.Probability.PMF.iid_eq_pi]; ext f
    rw [PMF.pi_apply, PMF.map_apply, tsum_eq_single (fun p : WtKey P d K => f p.1 p.2)]
    · rw [ite_eq_left rfl, PMF.pi_apply, Fintype.prod_prod_type]
      exact Finset.prod_congr rfl fun t _ => (PMF.pi_apply _ _).symm
    · exact fun g hg => ite_eq_right fun h =>
        hg (funext fun ⟨t, pk⟩ => congrFun (congrFun h.symm t) pk)
  have h1 :
      PMF.iid (forkRawSrc P d coin expLaw) K =
        (PMF.iid coin K).bind fun cs => (PMF.iid expLaw K).bind fun rhos =>
          (PMF.iid (PMF.pi (fun _ : P.G₁.Carrier d => expLaw)) K).map fun ws t =>
            ⟨cs t, rhos t, ws t⟩ := by
    unfold forkRawSrc
    rw [← Cslib.Probability.PMF.piFin_const, ← Cslib.Probability.PMF.piFin_bind,
      ← Cslib.Probability.PMF.piFin_const]
    refine congrArg _ (funext fun cs => ?_)
    rw [← Cslib.Probability.PMF.piFin_bind, ← Cslib.Probability.PMF.piFin_const]
    refine congrArg _ (funext fun rhos => ?_)
    rw [Cslib.Probability.PMF.piFin_map, Cslib.Probability.PMF.piFin_const]
  rw [h1]
  refine congrArg _ (funext fun cs => congrArg _ (funext fun rhos => ?_))
  rw [hpi, PMF.map_comp]; rfl

private theorem forkCoCDHReduction_eq_memoize (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₁.Carrier d)]
    (coin : PMF Bool) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (rawLaw : PMF ℕ) :
    let budget := savedCoinBudget c e keyC keyD n
    let K := forkK c e keyC keyD n
    let Q := forkQ c e keyC keyD n
    let expLaw : PMF (ZMod (P.G₀.order d)) := rawLaw.map Nat.cast
    let memoLaw : PMF ℕ := rawLaw.map (· % P.G₀.order d)
    forkCoCDHReduction (P := P.toPairingGroupFamily) (d := d)
      (savedCoinPlainForger P d machine c e keyC keyD n) K Q coin u₀ u₁ v₀ expLaw =
      (BitString.uniformList budget).bind fun s =>
        (PMF.iid coin K).bind fun cs =>
          (PMF.iid rawLaw K).bind fun rhos =>
            (PMF.iid rawLaw Q).bind fun ans₁ =>
              (PMF.iid rawLaw Q).bind fun ans₂ =>
                ((OracleComp.interpret
                  (fun key => memoize (fun _ => memoLaw)
                    (wtKeyMap P.toPairingGroupFamily d K key))
                  (bdnTwoPassWeightOracle P machine c e keyC keyD n d u₀ u₁ v₀ s
                    (List.ofFn fun i : Fin K => BLSBankSample.mk (cs i) (rhos i))
                    (List.ofFn ans₁) (List.ofFn ans₂) K Q)).run []).map Prod.fst := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  intro budget K Q expLaw memoLaw
  by_cases hv : v₀ = 0
  · subst hv
    simp only [forkCoCDHReduction, bdnTwoPassWeightOracle, ↓reduceIte, OracleComp.interpret_pure,
      StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map, PMF.bind_const]
  · simp only [forkCoCDHReduction, hv, ↓reduceIte, pi_forkRawSrc_split, pmf_norm, PMF.iid_map,
      Function.comp_def, expLaw]
    refine PMF.bind_congr_on_support _ _ _ fun s _ =>
      PMF.bind_congr_on_support _ _ _ fun cs _ =>
        PMF.bind_congr_on_support _ _ _ fun rhos _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun ans₁ _ => ?_
    simp only [PMF.map, Function.comp_def]; rw [PMF.bind_comm]
    refine PMF.bind_congr_on_support _ _ _ fun ans₂ _ => ?_
    refine Eq.trans ?_ (RandomOracle.interpret_eq_memoize_map (wtKeyMap P.toPairingGroupFamily d K)
      (ZMod.val : ZMod (P.G₀.order d) → ℕ) (fun _ : WtKey P.toPairingGroupFamily d K => expLaw)
      (fun _ : ℕ × List Bool => memoLaw)
      (fun _ => by simp [expLaw, memoLaw, PMF.map_comp, Function.comp_def, ZMod.val_natCast])
      (bdnTwoPassWeightOracle P machine c e keyC keyD n d u₀ u₁ v₀ s
        (List.ofFn fun i : Fin K => BLSBankSample.mk (cs i) (rhos i))
        (List.ofFn ans₁) (List.ofFn ans₂) K Q))
    refine PMF.bind_congr_on_support _ _ _ fun table _ => ?_
    have hp := interpret_pure_bdnTwoPassWeightOracle_eq P machine c e keyC keyD n d u₀ u₁ v₀
      s cs rhos ans₁ ans₂ table
    dsimp only [K, Q, budget] at hp ⊢; rw [ite_eq_right hv] at hp; rw [hp]; congr 1
    cases Forking.onTapes
        (forkingAlgorithm (H := ZMod (P.G₀.order d)) 0 (forkQ c e keyC keyD n)
          (forkProgram (savedCoinPlainForger P d machine c e keyC keyD n) u₀ u₁ v₀))
        (s, fun t => ForkRaw.mk (cs t) (rhos t : ZMod (P.G₀.order d)) fun pk => table (t, pk))
        (fun i => (ans₁ i : ZMod (P.G₀.order d))) (fun i => (ans₂ i : ZMod (P.G₀.order d))) <;>
      rfl

/-- Exact `PMF` law equality linking `P.G₀.coCdhGame` on `bdnForkCoCDHAdversary` to
`BDN.forkCoCDHReduction` on `savedCoinPlainForger` with `sampleDyadicCoin` and `P.G₀.sampleExp`. -/
theorem coCdhGame_bdnForkCoCDHAdversary_eq (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₁.Carrier (description n))]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) :
    P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
        (bdnForkCoCDHAdversary P machine c e keyC keyD) n =
      (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order (description n)))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order (description n)))
        let z ← forkCoCDHReduction (P := P.toPairingGroupFamily) (d := description n)
          (savedCoinPlainForger P (description n) machine c e keyC keyD n)
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n +
            savedCoinBudget c e keyC keyD n + 2)
          (savedCoinBudget c e keyC keyD n + 1)
          (ProbComp.eval (ProbComp.sampleDyadicCoin (savedCoinBudget c e keyC keyD n) 1))
          (α • P.G₀.generator (description n)) (α • P.G₁.generator (description n))
          (β • P.G₀.generator (description n))
          ((ProbComp.eval (P.G₀.sampleExp n (description n))).map
            (Nat.cast : ℕ → ZMod (P.G₀.order (description n))))
        return decide (z = (α * β) • P.G₀.generator (description n))) := by
  dsimp only [PrimeOrderGroupFamily.coCdhGame, Game.withSetup, coCdhExperiment]
  simp only [PMF.pure_bind, pmf_norm, ProbComp.eval_uniform]
  set d := description n
  set budget := savedCoinBudget c e keyC keyD n
  set K := forkK c e keyC keyD n
  set Q := forkQ c e keyC keyD n
  let coin := ProbComp.eval (ProbComp.sampleDyadicCoin budget 1)
  refine PMF.bind_congr_on_support _ _ _ fun α _ =>
    PMF.bind_congr_on_support _ _ _ fun β _ => ?_
  rw [forkCoCDHReduction_eq_memoize P machine c e keyC keyD n d coin
    (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
    (ProbComp.eval (P.G₀.sampleExp n d))]
  refine congrArg (PMF.bind · _) ?_
  dsimp only [bdnForkCoCDHAdversary, bdnForkSampleBundle]
  by_cases hv : β • P.G₀.generator d = 0
  · simp only [bdnTwoPassWeightOracle, hv, beq_self_eq_true, ↓reduceIte, ProbComp.eval_pure,
      OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map,
      PMF.bind_const, d]
  · have hvW : (P.G₀.encode d (β • P.G₀.generator d) == P.G₀.encode d 0) = false := by
      simp [beq_eq_false_iff_ne, hv]
    simp only [hvW, Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList,
      ProbComp.eval_replicate_iid, Function.comp_def, d]
    refine PMF.bind_congr_on_support _ _ _ fun s _ =>
      PMF.bind_congr_on_support _ _ _ fun cs _ =>
        PMF.bind_congr_on_support _ _ _ fun rhos _ =>
          PMF.bind_congr_on_support _ _ _ fun ans₁ _ =>
            PMF.bind_congr_on_support _ _ _ fun ans₂ _ => ?_
    rw [Cslib.ForMathlib.List.zip_ofFn, List.map_ofFn]
    have h2p := eval_bdnTwoPass_eq_memoize P machine c e keyC keyD n d
      (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) s
      (List.ofFn fun i : Fin K => BLSBankSample.mk (cs i) (rhos i))
      (List.ofFn ans₁) (List.ofFn ans₂) (by simp [K]) (by simp) (by simp)
    simpa only [hvW, Bool.false_eq_true, ↓reduceIte, pmf_norm, Function.comp_def] using h2p

private noncomputable def bdnIdealForkCoCdhGame (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) [Fintype (P.G₁.Carrier d)]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) : Game := do
  let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
  let z ← forkCoCDHReduction (P := P.toPairingGroupFamily) (d := d)
    (savedCoinPlainForger P d machine c e keyC keyD n)
    (forkK c e keyC keyD n) (forkQ c e keyC keyD n)
    (ProbComp.eval (ProbComp.sampleDyadicCoin (savedCoinBudget c e keyC keyD n) 1))
    (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
  return decide (z = (α * β) • P.G₀.generator d)

private theorem closeTo_coCdhGame_bdnForkCoCDHAdversary_uniform
    (P : BiDecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₁.Carrier (description n))]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) :
    let budget := savedCoinBudget c e keyC keyD n
    CloseTo (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
        (bdnForkCoCDHAdversary P machine c e keyC keyD) n)
      (bdnIdealForkCoCdhGame P (description n) machine c e keyC keyD n)
      (((9 * budget + 4 : ℕ) : ℝ≥0∞) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  intro budget
  let K := forkK c e keyC keyD n
  let Q := forkQ c e keyC keyD n
  set d := description n
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let coin := ProbComp.eval (ProbComp.sampleDyadicCoin budget 1)
  let natSample : PMF ℕ := (ProbComp.eval (P.G₀.sampleExp n d)).map (· % P.G₀.order d)
  let natUnif : PMF ℕ := (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map ZMod.val
  have hcloseNat : CloseTo natSample natUnif (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simpa only [natSample, natUnif, PMF.map_comp, Function.comp_def, ZMod.val_natCast] using
      (P.G₀.closeTo_uniform_sampleExp n d).symm.map (ZMod.val : ZMod (P.G₀.order d) → ℕ)
  have hcastS : natSample.map (Nat.cast : ℕ → ZMod (P.G₀.order d)) =
      (ProbComp.eval (P.G₀.sampleExp n d)).map Nat.cast := by
    simp only [natSample, PMF.map_comp, Function.comp_def, ZMod.natCast_mod]
  have hcastU : natUnif.map (Nat.cast : ℕ → ZMod (P.G₀.order d)) =
      PMF.uniformOfFintype (ZMod (P.G₀.order d)) := by
    simp [natUnif, PMF.map_comp, Function.comp_def, PMF.map_id']
  rw [coCdhGame_bdnForkCoCDHAdversary_eq P description machine c e keyC keyD n]
  dsimp only [bdnIdealForkCoCdhGame]
  peel_binds α β
  refine CloseTo.bind_left ?_ _
  rw [← hcastS, forkCoCDHReduction_eq_memoize P machine c e keyC keyD n d coin _ _ _ natSample,
      ← hcastU, forkCoCDHReduction_eq_memoize P machine c e keyC keyD n d coin _ _ _ natUnif]
  peel_binds s cs
  refine ((CloseTo.iid hcloseNat K).bind fun rhos _ =>
    (CloseTo.iid hcloseNat Q).bind fun ans₁ _ =>
      (CloseTo.iid hcloseNat Q).bind
        (δ := (((4 * budget : ℕ) : ℝ≥0∞) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞))) fun ans₂ _ => ?_
    ).mono (by dsimp only [K, Q, forkK, forkQ, budget]; push_cast; exact le_of_eq (by ring))
  have hrun := (isQueryBounded_bdnTwoPassWeightOracle P machine c e keyC keyD n d
    (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) s
    (List.ofFn fun i : Fin K => BLSBankSample.mk (cs i) (rhos i))
    (List.ofFn ans₁) (List.ofFn ans₂) K Q).closeTo_runWith
      (left := fun key => memoize (fun _ => natSample.map (· % P.G₀.order d))
        (wtKeyMap P.toPairingGroupFamily d K key))
      (right := fun key => memoize (fun _ => natUnif.map (· % P.G₀.order d))
        (wtKeyMap P.toPairingGroupFamily d K key))
      (fun key cache => by
        simpa only [Nat.cast_one, one_mul] using
          closeTo_memoize (fun _ => natSample.map (· % P.G₀.order d))
            (fun _ => natUnif.map (· % P.G₀.order d))
            (wtKeyMap P.toPairingGroupFamily d K key) cache (hcloseNat.map (· % P.G₀.order d))) []
  simpa only [OracleComp.runWith_eq_run_interpret] using hrun.map Prod.fst

/-! ### Asymptotic plain-public-key BDN unforgeability from co-CDH -/

private theorem exists_descKeyLenBound_G₁ (P : PairingGroupFamily) (description : ℕ → P.G₀.Desc)
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    ∃ keyC keyD : ℕ, ∀ n (u : P.G₁.Carrier (description n)),
      (encProd P.G₀.encDesc encBits (description n, P.G₁.encode (description n) u)).length ≤
        keyC * (n + 1) ^ keyD := by
  obtain ⟨c₁, d₁, hpk⟩ := exists_keyLenBound_G₁ P description hdescription
  obtain ⟨c₀, d₀, hdesc⟩ := polynomiallyBounded_iff_le.mp hdescription
  obtain ⟨keyC, keyD, hbound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n => 2 * (c₀ * (n + 1) ^ d₀) + 2 + c₁ * (n + 1) ^ d₁ by fun_prop)
  exact ⟨keyC, keyD, fun n u =>
    (by have := hdesc n; have := hpk n u; enc_len :
      (encProd P.G₀.encDesc encBits (description n, P.G₁.encode (description n) u)).length ≤
        2 * (c₀ * (n + 1) ^ d₀) + 2 + c₁ * (n + 1) ^ d₁).trans (hbound n)⟩

/-- Intermediate asymptotic step toward plain-public-key BDN multi-signature unforgeability from
co-CDH (unregistered step after [BonehDrijversNeven2018], Section 3.1, and [BonehShoup2023],
Sections 13.4.1 and 15.5.1): over any `BiDecodablePairingGroupFamily`, if
`P.G₀.CoCDH P.G₁ (fun n => PMF.pure (description n))` holds for a deterministic group schedule
with polynomially bounded encoding lengths, then `PlainWordEUFCMA P description` holds against
every uniform strict oracle-PPT word forger receiving `(1ⁿ, d, pk)` via `encKoskWordInput`.
Proved via the certified strict-PPT two-pass Coron + forking co-CDH adversary
`bdnForkCoCDHAdversary` (`isPPT_bdnForkCoCDHAdversary`), exact `PMF` law equality
`coCdhGame_bdnForkCoCDHAdversary_eq` with `BDN.forkCoCDHReduction`, and
`BDN.succProbability_eufCmaGame_le_coCdh_of_coin`.

Model scope and deviations from [BonehDrijversNeven2018], Section 3.1:
1. `plainWordVerify` (and typed `plainMultiVerify` in `BDN.Wins`) enforces `forged.pks ≠ []` and
   `forged.pks.Nodup` (whereas raw `BDN.multiVerify` does not).
2. `H₁` is keyed by the ordered list of decoded `G₁` elements with full `ZMod (P.G₀.order d)`
   weights (including `0`), rather than short `l₁`-bit weights or set-keyed hashing.
3. The group description is a deterministic schedule `PMF.pure (description n)` rather than a
   randomized group-generation setup algorithm. -/
theorem CoCDH.plainWordEufCma_bdn (P : BiDecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    [∀ n, Fintype (P.G₁.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    PlainWordEUFCMA P description := by
  obtain ⟨keyC, keyD, hkey⟩ :=
    exists_descKeyLenBound_G₁ P.toPairingGroupFamily description hdescription
  let invOrd (n : ℕ) : ℝ≥0 := (P.G₀.order (description n) : ℝ≥0)⁻¹
  have hinvOrder : Negligible invOrd := hCoCDH.cdh.negligible_inv_order
  refine Game.Indistinguishable.of_negligible_succProbability fun A hA => ?_
  obtain ⟨k, Control, _, machine, c, e, -, hrun⟩ := hA.exists_savedCoins
  let pAdv (n : ℕ) : ℝ≥0 := Game.succProbability
    (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
      (bdnForkCoCDHAdversary P machine c e keyC keyD) n)
  have hbreak : Negligible pAdv :=
    hCoCDH _ (isPPT_bdnForkCoCDHAdversary P machine c e keyC keyD)
  let budget := savedCoinBudget c e keyC keyD
  have hbudget : PolynomiallyBounded budget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hle (n : ℕ) :
      (Game.succProbability (plainWordEufCmaGame P n (description n) (A n)) : ℝ) ≤
        2.72 * ((2 * (budget n + 1) : ℕ) : ℝ) *
          (((budget n + 1 : ℕ) : ℝ) * (invOrd n : ℝ) +
            Real.sqrt (((budget n + 1 : ℕ) : ℝ) *
              ((pAdv n : ℝ) + ((9 * budget n + 4 : ℕ) : ℝ) / 2 ^ n))) +
          ((3 * budget n + 2 : ℕ) : ℝ) * (invOrd n : ℝ) + 1 / 2 ^ n := by
    let d := description n
    let coin := ProbComp.eval (ProbComp.sampleDyadicCoin (budget n) 1)
    have hword := succProbability_plainWordEufCmaGame_le_eufCmaGame P n d A machine c e keyC keyD
      (hkey n) (fun pk hpk Store handler s => by
        rw [show (encWordPlainForgery <$> A n d pk) = _ from rfl, hrun ⟨n, d, pk⟩ Store handler s,
          show encKoskWordInput P.toPairingGroupFamily ⟨n, d, pk⟩ =
            encProd encUnary encBits (n, encProd P.G₀.encDesc encBits (d, pk)) from rfl,
          ← BitString.uniformList_take (clock_le_savedCoinBudget c e keyC keyD n hpk), PMF.bind_map]
        exact PMF.bind_congr_on_support _ _ _ fun coins _ => by
          simp only [savedRawWordReplay, ite_eq_left hpk, Function.comp_def])
    have hfork := succProbability_eufCmaGame_le_coCdh_of_coin
      (savedCoinPlainForger P d machine c e keyC keyD n)
      (callBounded_savedCoinPlainForger P d machine c e keyC keyD n)
      coin (a := (dyadicSize (budget n) : ℝ))
      (by simp [coin, ProbComp.eval_sampleDyadicCoin_true_toReal,
        Nat.min_eq_right (dyadicSize_pos (budget n)), one_div])
      (by exact_mod_cast Nat.succ_le_of_lt (lt_dyadicSize (budget n)))
    have hadv : (Game.succProbability (bdnIdealForkCoCdhGame P d machine c e keyC keyD n) : ℝ) ≤
        (pAdv n : ℝ) + ((9 * budget n + 4 : ℕ) : ℝ) / 2 ^ n := by
      have hcl :=
        closeTo_coCdhGame_bdnForkCoCDHAdversary_uniform P description machine c e keyC keyD n
      refine (Game.coe_succProbability_le_add_of_advantage_le
        (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hcl.symm))).trans (le_of_eq ?_)
      dsimp only [pAdv, budget]
      push_cast
      ring
    have hdy : (dyadicSize (budget n) : ℝ) ≤ (2 * (budget n + 1) : ℕ) :=
      mod_cast dyadicSize_le (budget n)
    dsimp only [bdnIdealForkCoCdhGame, forkK, forkQ] at hadv
    refine hword.trans ((add_le_add hfork le_rfl).trans ?_)
    rw [div_eq_mul_inv, div_eq_mul_inv,
      show (budget n + budget n + budget n + 2 : ℝ) = ((3 * budget n + 2 : ℕ) : ℝ) by
        push_cast; ring,
      show (budget n + 1 : ℝ) = ((budget n + 1 : ℕ) : ℝ) by push_cast; ring]
    simp only [invOrd, NNReal.coe_inv, NNReal.coe_natCast]
    gcongr
  negligible using hle

end Cslib.Crypto.BDN
