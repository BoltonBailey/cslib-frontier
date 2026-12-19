/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.BDN.ForkPass
public import CslibFrontier.Crypto.Computational.Pairing.Assumptions
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Probability.StatisticalDistance.Product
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
(`RandomOracle.interpret_eq_memoize_map`,
`OracleComp.closeTo_run_interpret_simulation`), and proves the intermediate asymptotic
plain-public-key unforgeability step `CoCDH.plainWordEufCma_bdn` under
`PrimeOrderGroupFamily.CoCDH` ([BonehShoup2023], Attack Game 15.1 and Definition 15.3, p. 628;
after [BonehDrijversNeven2018], Section 3.1).

## Main results

* `Cslib.Crypto.BDN.coCdhGame_bdnForkCoCDHAdversary_eq`: exact `PMF` law equality equating
  `P.G₀.coCdhGame` on `bdnForkCoCDHAdversary` with `BDN.forkCoCDHReduction` on
  `savedCoinPlainForger` under `sampleDyadicCoin` and `P.G₀.sampleExp`.
* `Cslib.Crypto.BDN.CoCDH.plainWordEufCma_bdn`: intermediate asymptotic plain-public-key BDN
  multi-signature unforgeability step (`PlainWordEUFCMA`) under `PrimeOrderGroupFamily.CoCDH`
  for any deterministic group-description schedule with polynomially bounded encoding lengths.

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
  induction c with
  | nil => rfl
  | cons e es ih =>
      simp only [toWtCache, List.map_cons, List.lookup_cons, lookupWt, List.find?_cons]
      rw [show ((stepIdx, pkWord) == (e.stepIdx, e.pkWord)) =
        (stepIdx == e.stepIdx && pkWord == e.pkWord) from rfl]
      cases (stepIdx == e.stepIdx && pkWord == e.pkWord) <;> [exact ih; rfl]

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

private structure BDNForkPureOut where
  forkIdx : Option ℕ
  pkWeight : ℕ
  exp : ℕ
  sigWord : List Bool
  deriving DecidableEq

private def BDNForkOutWord.toPure (o : BDNForkOutWord) : BDNForkPureOut :=
  ⟨o.forkIdx, o.pkWeight, o.exp, o.sigWord⟩

private def bdnStepTab₁Pure (u₁Word : List Bool) (q bankLen ansLen : ℕ)
    (LCanon : List (List Bool)) (st : BDNForkPureState) :
    BDNTab₁Entry × List BDNTab₁Entry × ℕ × List ℕ :=
  match lookupTab₁ st.tab₁ LCanon with
  | some entry => (entry, st.tab₁, st.nq, st.remAns)
  | none =>
      let idx := min st.count bankLen
      if LCanon.contains u₁Word then
        let val := st.remAns.headD 0 % q
        let fIdx := if st.nq < ansLen then some st.nq else none
        let entry : BDNTab₁Entry := ⟨LCanon, idx, fIdx, val⟩
        (entry, entry :: st.tab₁, st.nq + 1, st.remAns.tail)
      else
        let entry : BDNTab₁Entry := ⟨LCanon, idx, none, 0⟩
        (entry, entry :: st.tab₁, st.nq, st.remAns)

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
  let (entry, tab₀') := bdnStepTab₀ P d u₀Word v₀Word m st.tab₀ (st.remBank.headD ⟨false, 0⟩)
  (if isSign then entry.sigWord else entry.hashWord,
    ⟨tab₀', st.tab₁, if isSign then m :: st.signed else st.signed,
      if isSign then st.aborted || entry.marked else st.aborted,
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
    (c e keyC keyD n : ℕ) (u₁Word s : List Bool) : OracleComp RawWordSpec (List Bool) :=
  savedRawWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    c e keyC keyD (n, u₁Word, s)

private def bdnPassWeightOracle (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (d : P.G₀.Desc) (u₀Word u₁Word v₀Word : List Bool)
    (s : List Bool) (bank : List BLSBankSample) (ans : List ℕ)
    (K Q : ℕ) : OracleComp (WtNatSpec P.toPairingGroupFamily d K) BDNForkPureOut := do
  let (rawOut, st₁) ← (OracleComp.interpret (bdnStepWeightOracle P d K Q u₀Word u₁Word v₀Word)
    (bdnReplayProg machine c e keyC keyD n u₁Word s)).run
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
  have hrep : (bdnReplayProg machine c e keyC keyD n u₁Word s).IsQueryBounded
      (savedCoinBudget c e keyC keyD n) :=
    isQueryBounded_savedRawWordReplay machine _ (fun _ _ => IsCostBounded.query _)
      c e keyC keyD n u₁Word s
  have hstep : ∀ (q : Bool × List Bool) (st : BDNForkPureState),
      ((bdnStepWeightOracle P d K Q u₀Word u₁Word v₀Word q).run st).IsQueryBounded 1 := by
    rintro ⟨_ | _, _ | ⟨_ | _, _⟩⟩ st <;> try exact (IsCostBounded.pure _ 0).mono (Nat.zero_le 1)
    simp only [bdnStepWeightOracle, StateT.run]
    exact ((isQueryBounded_queryWtOracle P d K u₁Word _ _).bind fun _ =>
      IsCostBounded.pure _ 0).mono (by omega)
  have h1 : ((OracleComp.interpret (bdnStepWeightOracle P d K Q u₀Word u₁Word v₀Word)
      (bdnReplayProg machine c e keyC keyD n u₁Word s)).run
        ⟨[], [], [], false, 0, 0, bank, ans⟩).IsQueryBounded (savedCoinBudget c e keyC keyD n) :=
    IsCostBounded.run_interpret (cost := fun _ => 1) hstep hrep _
  refine h1.bind fun ⟨rawOut, st₁⟩ => ?_
  dsimp only; split
  · exact (IsCostBounded.pure _ 0).mono (Nat.zero_le _)
  · rename_i j _
    set forged := decWordPlainForgery.decode rawOut
    set pksCanon := forged.pks.map (cleanG₁ P d)
    set tab0Res := bdnStepTab₀ P.toPairingGroupFamily d u₀Word v₀Word forged.msg st₁.tab₀
      (st₁.remBank.headD ⟨false, 0⟩)
    set st₂ : BDNForkPureState :=
      ⟨tab0Res.2, st₁.tab₁, st₁.signed, st₁.aborted, st₁.count + 1, st₁.nq,
        st₁.remBank.tail, st₁.remAns⟩
    by_cases hcond : bdnPassGateCond P.toPairingGroupFamily d u₁Word v₀Word
        (savedCoinBudget c e keyC keyD n)
        (bdnStepTab₁Pure u₁Word (P.G₀.order d) K Q pksCanon st₂).2.2.1 j pksCanon
        st₂.signed st₂.aborted forged.msg tab0Res.1 = true
    · rw [ite_eq_left hcond]
      simp only [bdnPassGateCond, Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hlen : pksCanon.length ≤ savedCoinBudget c e keyC keyD n := hcond.1.1.1.1.1.1.2
      exact ((isQueryBounded_bdnAggWeightOracle P d K u₁Word _ pksCanon _).bind fun _ => by
        split_ifs <;> exact IsCostBounded.pure _ 0).mono (by omega)
    · rw [ite_eq_right hcond]; exact (IsCostBounded.pure _ 0).mono (Nat.zero_le _)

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
  have hpk : P.G₁.encode d ((P.decode₁ d pkCanon).getD 0) = pkCanon := by
    change P.G₁.encode d ((P.decode₁ d (cleanG₁ P d pkRaw)).getD 0) = cleanG₁ P d pkRaw
    rw [cleanG₁_eq_encode P d pkRaw, P.decode₁_encode, Option.getD_some]
  unfold lookupOrSampleWt queryWtOracle
  split_ifs with h1 h2
  · simp [interp_norm, pmf_norm]
  · have hkm : wtKeyMap P.toPairingGroupFamily d K
        (⟨entry.stepIdx, h2⟩, (P.decode₁ d pkCanon).getD 0) = (entry.stepIdx, pkCanon) := by
      change (entry.stepIdx, P.G₁.encode d ((P.decode₁ d pkCanon).getD 0)) = _; rw [hpk]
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
  let hWord : (q : Bool × List Bool) → StateT BDNForkPassState ProbComp (RawWordSpec q) :=
    fun req s => bdnForkWordStep P caller req s
  let hPure := bdnStepWeightOracle P caller.groupParameters caller.bank.length caller.ans.length
    caller.leftZeroWord caller.leftOneWord caller.rightZeroWord
  have hrep : ∀ {β : Type} (prog : OracleComp RawWordSpec β) (st : BDNForkPassState),
      (ProbComp.eval ((OracleComp.interpret (m := StateT BDNForkPassState ProbComp)
          hWord prog).run st)).map (fun r => ((r.1, r.2.toPure), toWtCache r.2.wtCache)) =
        (OracleComp.interpret
          (fun key => memoize sampleWt
            (wtKeyMap P.toPairingGroupFamily caller.groupParameters caller.bank.length key))
          ((OracleComp.interpret hPure prog).run st.toPure)).run (toWtCache st.wtCache) := by
    intro β prog
    induction prog using OracleComp.induction with
    | pure a => intro st; simp [interp_norm, pmf_norm, BDNForkPassState.toPure]
    | query_bind req cont ih =>
        intro st
        rw [PFunctor.FreeM.bind_eq_bind, OracleComp.interpret_bind, OracleComp.interpret_query,
          StateT.run_bind, show (hWord req).run st = bdnForkWordStep P caller req st from rfl,
          OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind,
          show (hPure req).run st.toPure = bdnStepWeightOracle P caller.groupParameters
            caller.bank.length caller.ans.length caller.leftZeroWord caller.leftOneWord
            caller.rightZeroWord req st.toPure from rfl]
        simp only [interp_norm, StateT.run_bind, pmf_norm]
        rcases req with ⟨false | true, word⟩
        · simp only [bdnForkWordStep, bdnStepWeightOracle, bdnStepTab₀Pure, Bool.not_false,
            ↓reduceIte, interp_norm, StateT.run_pure, pmf_norm]
          exact ih _ _
        · rcases word with _ | ⟨false | true, rest⟩
          · simp only [bdnForkWordStep, bdnStepWeightOracle, Bool.not_true, Bool.false_eq_true,
              List.isEmpty_nil, ↓reduceIte, interp_norm, StateT.run_pure, pmf_norm]
            exact ih _ _
          · simp only [bdnForkWordStep, bdnStepWeightOracle, bdnStepTab₀Pure, Bool.not_true,
              Bool.false_eq_true, List.isEmpty_cons, List.headD_cons, Bool.not_false,
              List.tail_cons, ↓reduceIte, interp_norm, StateT.run_pure, pmf_norm]
            exact ih _ _
          · simp only [bdnForkWordStep, bdnStepWeightOracle, Bool.not_true, Bool.false_eq_true,
              List.isEmpty_cons, List.headD_cons, List.tail_cons, ↓reduceIte,
              interp_norm, StateT.run_bind, StateT.run_pure, pmf_norm]
            have hq := eval_lookupOrSampleWt_eq_memoize P caller.secParam caller.groupParameters
              caller.bank.length caller.leftOneWord
              (bdnStepTab₁Pure caller.leftOneWord (P.G₀.order caller.groupParameters)
                caller.bank.length caller.ans.length
                (((Decoder.bits.pair Decoder.bits.list).decode rest).2.map
                  (cleanG₁ P caller.groupParameters)) st.toPure).1
              ((Decoder.bits.pair Decoder.bits.list).decode rest).1 st.wtCache
            dsimp only [sampleWt]
            rw [show bdnStepTab₁ caller.leftOneWord (P.G₀.order caller.groupParameters)
                caller.bank.length caller.ans.length _ st =
              bdnStepTab₁Pure caller.leftOneWord (P.G₀.order caller.groupParameters)
                caller.bank.length caller.ans.length _ st.toPure from rfl, ← hq, PMF.bind_map]
            exact PMF.bind_congr_on_support _ _ _ fun ⟨w, wtCache'⟩ _ => ih _ _
  dsimp only [bdnForkPass, bdnForkReplayPass, bdnPassWeightOracle]
  rw [ProbOracleComp.runState, interpret_sumHandler_savedRawWordReplay]
  simp only [interp_norm, StateT.run_bind, pmf_norm]
  have hrep0 := hrep (bdnReplayProg machine c e keyC keyD caller.secParam
      caller.leftOneWord caller.forgerCoins)
    ⟨[], [], [], false, 0, 0, caller.bank, caller.ans, caller.initWtCache⟩
  dsimp only [hWord, hPure, BDNForkPassState.toPure] at hrep0
  rw [← hrep0, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨rawOut, st₁⟩ _ => ?_
  simp only [Function.comp_def, bdnForkPrepareAgg, bdnForkFinalize, bdnPassGateCond]
  set forged := decWordPlainForgery.decode rawOut
  set tab0Res := bdnStepTab₀ P.toPairingGroupFamily caller.groupParameters caller.leftZeroWord
    caller.rightZeroWord forged.msg st₁.tab₀ (st₁.remBank.headD ⟨false, 0⟩)
  set pksCanon := forged.pks.map (cleanG₁ P caller.groupParameters)
  set pksRes := bdnStepTab₁Pure caller.leftOneWord (P.G₀.order caller.groupParameters)
    caller.bank.length caller.ans.length pksCanon
    ⟨tab0Res.2, st₁.tab₁, st₁.signed, st₁.aborted, st₁.count + 1, st₁.nq,
      st₁.remBank.tail, st₁.remAns⟩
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
        have hagg := eval_bdnAggLoop_eq_memoize P caller.secParam caller.groupParameters
          caller.bank.length caller.leftOneWord pksRes.1
          ⟨caller.secParam, caller.groupParameters, caller.leftOneWord, caller.bank.length,
            pksRes.1, pksCanon, st₁.wtCache⟩
          pksCanon (P.G₁.encode caller.groupParameters 0) st₁.wtCache rfl rfl rfl rfl rfl
        dsimp only [sampleWt] at hagg ⊢
        rw [← hagg, PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun aggSt _ => ?_
        dsimp only [Function.comp_def]
        cases (P.pairEncoded (caller.groupParameters,
            P.elem₀OrZero caller.groupParameters forged.sig,
            P.G₁.encode caller.groupParameters (P.G₁.generator caller.groupParameters)) ==
            P.pairEncoded (caller.groupParameters, tab0Res.1.hashWord, aggSt.aggKeyWord)) <;>
          simp [BDNForkOutWord.toPure, interp_norm, pmf_norm]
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
  | none =>
      rw [hprep] at ho
      supp_cases ho
      cases hj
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
  have hvEq : (P.G₀.encode d v₀ == P.G₀.encode d 0) = decide (v₀ = 0) := by
    by_cases hv : v₀ = 0
    · subst hv
      simp
    · have hne : P.G₀.encode d v₀ ≠ P.G₀.encode d 0 := fun h => hv (P.G₀.encode_injective d h)
      simp [hv, beq_eq_false_iff_ne.mpr hne]
  unfold bdnTwoPassWeightOracle bdnForkTwoPassesWord
  by_cases hv : v₀ = 0
  · subst hv
    simp [interp_norm, pmf_norm]
  · simp only [hvEq, hv, decide_false, Bool.false_eq_true, ↓reduceIte, interp_norm,
      StateT.run_bind, pmf_norm]
    have hp1 := eval_bdnForkPass_eq_memoize P machine c e keyC keyD
      ⟨n, d, P.G₀.encode d u₀, P.G₁.encode d u₁, P.G₀.encode d v₀, s, bank, ans₁, []⟩
      K Q hbank hans₁
    dsimp only at hp1
    rw [show toWtCache [] = [] from rfl] at hp1
    rw [← hp1, PMF.bind_map]
    refine PMF.bind_congr_on_support _ _ _ fun first hfirst => ?_
    cases hfi : first.forkIdx with
    | none =>
        simp [BDNForkOutWord.toPure, hfi, interp_norm, pmf_norm, P.decode₀_encode]
    | some j =>
        have hjlt : j < Q :=
          forkIdx_lt_of_mem_support_bdnForkPass P machine c e keyC keyD _ hfirst hfi
        have hsplLen : (ans₁.take j ++ ans₂.drop j).length = Q := by
          simp only [List.length_append, List.length_take, List.length_drop, hans₁, hans₂]
          omega
        simp only [BDNForkOutWord.toPure, hfi, Function.comp_def, interp_norm, StateT.run_bind,
          pmf_norm]
        dsimp only [sampleWt]
        have hp2 := eval_bdnForkPass_eq_memoize P machine c e keyC keyD
          ⟨n, d, P.G₀.encode d u₀, P.G₁.encode d u₁, P.G₀.encode d v₀, s, bank,
            ans₁.take j ++ ans₂.drop j, first.wtCache⟩ K Q hbank hsplLen
        dsimp only at hp2 ⊢
        rw [← hp2, PMF.bind_map]
        refine PMF.bind_congr_on_support _ _ _ fun second _ => ?_
        dsimp only [Function.comp_def]
        have hcond : ((second.toPure, toWtCache second.wtCache).1.forkIdx == some j &&
            decide (ans₁.getD j 0 % P.G₀.order d ≠ ans₂.getD j 0 % P.G₀.order d)) =
            (second.forkIdx == some j &&
              decide (ans₁.getD j 0 % P.G₀.order d ≠ ans₂.getD j 0 % P.G₀.order d)) := rfl
        by_cases hc : (second.forkIdx == some j &&
            decide (ans₁.getD j 0 % P.G₀.order d ≠ ans₂.getD j 0 % P.G₀.order d)) = true
        · rw [ite_eq_left hc, ite_eq_left (hcond.trans hc)]
          simp only [interp_norm, StateT.run_pure, pmf_norm]
          rfl
        · rw [ite_eq_right hc, ite_eq_right (by rw [hcond]; exact hc)]
          simp [interp_norm, StateT.run_pure, pmf_norm, P.decode₀_encode]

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

private theorem bdnAggWeightOracle_pure_eq (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (K : ℕ) (u₁ : P.G₁.Carrier d) (table : Fin K × P.G₁.Carrier d → ZMod (P.G₀.order d))
    (entry : BDNTab₁Entry) (w : P.G₁.Carrier d → ZMod (P.G₀.order d))
    (hw : ∀ u : P.G₁.Carrier d,
      ((if entry.forkIdx.isSome && (P.G₁.encode d u == P.G₁.encode d u₁) then entry.forkVal
        else if hlt : entry.stepIdx < K then (table (⟨entry.stepIdx, hlt⟩, u)).val
        else 0 : ℕ) : ZMod (P.G₀.order d)) = w u) :
    ∀ (pks : List (P.G₁.Carrier d)) (acc : P.G₁.Carrier d),
      OracleComp.interpret (fun key => PMF.pure (table key).val)
          (bdnAggWeightOracle P d K (P.G₁.encode d u₁) entry (pks.map (P.G₁.encode d))
            (P.G₁.encode d acc)) =
        PMF.pure (P.G₁.encode d (acc + keyAgg (fun pk' _ => w pk') pks)) := by
  intro pks; induction pks with
  | nil => intro acc; simp [bdnAggWeightOracle, keyAgg]
  | cons pk rest ih =>
      intro acc
      have hclean : cleanG₁ P d (P.G₁.encode d pk) = P.G₁.encode d pk := by
        rw [cleanG₁_eq_encode, P.decode₁_encode, Option.getD_some]
      have hq : OracleComp.interpret (fun key => PMF.pure (table key).val)
          (queryWtOracle P d K (P.G₁.encode d u₁) entry (P.G₁.encode d pk)) =
          PMF.pure (if entry.forkIdx.isSome && (P.G₁.encode d pk == P.G₁.encode d u₁) then
              entry.forkVal
            else if hlt : entry.stepIdx < K then
              (table (⟨entry.stepIdx, hlt⟩, pk)).val
            else 0) := by
        unfold queryWtOracle; split_ifs <;> simp [interp_norm, P.decode₁_encode]
      simp only [List.map_cons, bdnAggWeightOracle, hclean, OracleComp.interpret_bind,
        PMF.monad_bind_eq_bind, hq, PMF.pure_bind, P.G₁.smul_encode, P.G₁.add_encode]
      rw [hw pk, ih (acc + w pk • pk)]; simp [keyAgg, add_assoc]

private def Tab₁EntryRel (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (K : ℕ)
    (u₁ : P.G₁.Carrier d) (table : Fin K × P.G₁.Carrier d → ZMod (P.G₀.order d))
    (log : List (List (P.G₁.Carrier d) × ℕ)) (L : List (P.G₁.Carrier d))
    (eW : BDNTab₁Entry) (wT : P.G₁.Carrier d → ZMod (P.G₀.order d)) : Prop :=
  eW.forkIdx = log.lookup L ∧ (eW.forkIdx.isSome → u₁ ∈ L) ∧
  ∀ u : P.G₁.Carrier d,
    (if eW.forkIdx.isSome && (P.G₁.encode d u == P.G₁.encode d u₁) then eW.forkVal
     else if hlt : eW.stepIdx < K then (table (⟨eW.stepIdx, hlt⟩, u)).val else 0) = (wT u).val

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
    | some eW, some (eT, _) =>
        eW.hashWord = P.G₀.encode d eT.hash ∧
        eW.sigWord = P.G₀.encode d eT.sig ∧
        eW.marked = eT.marked ∧
        (eW.exp : ZMod (P.G₀.order d)) = eT.exp
    | _, _ => False) ∧
  (∀ L : List (P.G₁.Carrier d),
    match lookupTab₁ stW.tab₁ (L.map (P.G₁.encode d)), stT.tab₁.lookup L with
    | none, none => stT.log.lookup L = none
    | some eW, some wT => Tab₁EntryRel P d K u₁ table stT.log L eW wT
    | _, _ => False)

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
  have hhdB : stW.remBank.headD ⟨false, 0⟩ = bank.getD stT.count ⟨false, 0⟩ := by
    rw [hremB, List.headD_eq_head?_getD, List.head?_drop, ← List.getD_eq_getElem?_getD]
  have hhdT : tapeT.headD forkDefaultEntry =
      if hlt : stT.count < K then
        forkProgEntry (P := P.toPairingGroupFamily) (d := d) u₀ v₀
          ⟨(bank.getD stT.count ⟨false, 0⟩).coin,
           ((bank.getD stT.count ⟨false, 0⟩).exponent : ZMod (P.G₀.order d)),
           fun pk => table (⟨stT.count, hlt⟩, pk)⟩
      else forkDefaultEntry := by
    rw [htape, List.headD_eq_head?_getD, List.head?_drop, ← List.getD_eq_getElem?_getD]
    by_cases hlt : stT.count < K
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
        Option.getD_some]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hlt),
        Option.getD_none, dite_eq_right hlt]
  have hmkRel :
      let eW := makeTab₀Entry P.toPairingGroupFamily d (P.G₀.encode d u₀) (P.G₀.encode d v₀) m
        (stW.remBank.headD ⟨false, 0⟩)
      let eT := tapeT.headD forkDefaultEntry
      eW.hashWord = P.G₀.encode d eT.hash ∧ eW.sigWord = P.G₀.encode d eT.sig ∧
      eW.marked = eT.marked ∧ (eW.exp : ZMod (P.G₀.order d)) = eT.exp := by
    dsimp only
    rw [hhdB, hhdT]
    by_cases hlt : stT.count < K
    · simp only [hlt, ↓reduceDIte, makeTab₀Entry, forkProgEntry, forkCoronH]
      cases (bank.getD stT.count ⟨false, 0⟩).coin <;> simp [P.G₀.smul_encode]
    · have hbankD : bank.getD stT.count ⟨false, 0⟩ = ⟨false, 0⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [hbankD]
      simp [hlt, makeTab₀Entry, forkDefaultEntry, P.G₀.smul_encode]
  set found := lookupTab₀ stW.tab₀ m
  set mk := makeTab₀Entry P.toPairingGroupFamily d (P.G₀.encode d u₀) (P.G₀.encode d v₀) m
    (stW.remBank.headD ⟨false, 0⟩)
  set entry := found.getD mk
  have hcur :
      let eT := (forkEntryOf stT m (tapeT.headD forkDefaultEntry)).1
      entry.hashWord = P.G₀.encode d eT.hash ∧ entry.sigWord = P.G₀.encode d eT.sig ∧
      entry.marked = eT.marked ∧ (entry.exp : ZMod (P.G₀.order d)) = eT.exp := by
    have hm := htab0 m
    unfold forkEntryOf
    cases hf : found <;> cases ht : stT.tab₀.lookup m
    · simpa [entry, hf] using hmkRel
    · simp [found, hf, ht] at hm
    · simp [found, hf, ht] at hm
    · simpa [entry, found, hf, ht] using hm
  have htab0' : ∀ m' : List Bool,
      let tab₀W' := if found.isSome then stW.tab₀ else entry :: stW.tab₀
      let tab₀T' := forkInsert₀ stT m (tapeT.headD forkDefaultEntry)
      match lookupTab₀ tab₀W' m', tab₀T'.lookup m' with
      | none, none => True
      | some a, some (b, _) =>
          a.hashWord = P.G₀.encode d b.hash ∧ a.sigWord = P.G₀.encode d b.sig ∧
          a.marked = b.marked ∧ (a.exp : ZMod (P.G₀.order d)) = b.exp
      | _, _ => False := fun m' => by
    dsimp only
    unfold forkInsert₀
    have hm := htab0 m
    cases hf : found <;> cases ht : stT.tab₀.lookup m
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, entry, hf, Option.getD_none,
        lookupTab₀, List.find?_cons, List.lookup_cons, mk, makeTab₀Entry]
      by_cases hmm : m' = m
      · subst hmm
        simp only [beq_self_eq_true]
        exact hmkRel
      · simp only [beq_eq_false_iff_ne.mpr hmm]
        exact htab0 m'
    · simp [found, hf, ht] at hm
    · simp [found, hf, ht] at hm
    · simpa only [Option.isSome_some, ↓reduceIte] using htab0 m'
  dsimp only at hcur
  cases isSign
  · dsimp only [PassRel, bdnStepTab₀Pure, bdnStepTab₀, withSampleList, forkCoreStep, StateT.run]
    simp only [map_pure, runWithAnswers_pure, List.append_nil, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hcur.1, by omega, hnq, hql, hsig, hab, by rw [hremB, List.tail_drop],
      by rw [htape, List.tail_drop], hremA, htab0', htab1⟩
  · dsimp only [PassRel, bdnStepTab₀Pure, bdnStepTab₀, withSampleList, forkCoreStep, StateT.run]
    simp only [map_pure, runWithAnswers_pure, List.append_nil, ↓reduceIte]
    exact ⟨hcur.2.1, by omega, hnq, hql, by simp [hsig], by rw [hab, hcur.2.2.1],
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
    Tab₁EntryRel P d K u₁ table rT.1.2.1.log L entry rT.1.1 ∧
    PassRel P d K Q u₀ v₀ u₁ bank ans table stW' rT.1.2.1 rT.1.2.2 (queries ++ rT.2) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  obtain ⟨hc, hnq, hql, hsig, hab, hremB, htape, hremA, htab0, htab1⟩ := hrel
  have hmemEnc : (L.map (P.G₁.encode d)).contains (P.G₁.encode d u₁) = decide (u₁ ∈ L) := by
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.mem_map, decide_eq_true_iff]
    exact ⟨fun ⟨x, hx, heq⟩ => P.G₁.encode_injective d heq ▸ hx, fun hu => ⟨u₁, hu, rfl⟩⟩
  have hhdT : (tapeT.headD forkDefaultEntry).weights =
      fun u => if hlt : stT.count < K then table (⟨stT.count, hlt⟩, u) else 0 := by
    funext u
    rw [htape, List.headD_eq_head?_getD, List.head?_drop, ← List.getD_eq_getElem?_getD]
    by_cases hlt : stT.count < K
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hlt, ↓reduceDIte,
        Option.getD_some, forkProgEntry]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hlt), Option.getD_none]
      simp [hlt, forkDefaultEntry]
  have hmin : min stW.count K = stT.count := by omega
  have hLrel := htab1 L
  have hconsTab1 (eW : BDNTab₁Entry) (wT : P.G₁.Carrier d → ZMod (P.G₀.order d))
      (log' : List (List (P.G₁.Carrier d) × ℕ)) (hpks : eW.pks = L.map (P.G₁.encode d))
      (hlog : ∀ L', L' ≠ L → log'.lookup L' = stT.log.lookup L')
      (hthis : Tab₁EntryRel P d K u₁ table log' L eW wT) (L' : List (P.G₁.Carrier d)) :
      match lookupTab₁ (eW :: stW.tab₁) (L'.map (P.G₁.encode d)),
          ((L, wT) :: stT.tab₁).lookup L' with
      | none, none => log'.lookup L' = none
      | some eW', some wT' => Tab₁EntryRel P d K u₁ table log' L' eW' wT'
      | _, _ => False := by
    have hbeq : ((L'.map (P.G₁.encode d)) == (L.map (P.G₁.encode d))) = (L' == L) := by
      simp [(List.map_injective_iff.mpr (P.G₁.encode_injective d)).eq_iff]
    simp only [lookupTab₁, List.find?_cons, List.lookup_cons, hpks, hbeq]
    by_cases he : L' = L
    · subst he
      simpa only [beq_self_eq_true] using hthis
    · simp only [beq_eq_false_iff_ne.mpr he]
      simpa only [lookupTab₁, Tab₁EntryRel, hlog L' he] using htab1 L'
  dsimp only [PassRel, bdnStepTab₁Pure, withSampleList, forkCoreStep, StateT.run]
  cases hf : lookupTab₁ stW.tab₁ (L.map (P.G₁.encode d)) <;> cases ht : stT.tab₁.lookup L
  · simp only [hf, ht] at hLrel
    by_cases hu : u₁ ∈ L
    · have hcont : (L.map (P.G₁.encode d)).contains (P.G₁.encode d u₁) = true := by
        rw [hmemEnc, decide_eq_true hu]
      have hhdAns : stW.remAns.headD 0 % P.G₀.order d =
          (((ans.map (Nat.cast : ℕ → ZMod (P.G₀.order d))).drop queries.length).headD 0).val := by
        rw [hremA, ← hql, List.headD_eq_head?_getD, List.headD_eq_head?_getD,
          List.head?_drop, List.head?_drop, List.getElem?_map]
        cases ans[stT.nq]? <;> simp [ZMod.val_zero, ZMod.val_natCast]
      have hthis : Tab₁EntryRel P d K u₁ table ((L, stT.nq) :: stT.log) L
          ⟨L.map (P.G₁.encode d), min stW.count K, some stW.nq, stW.remAns.headD 0 % P.G₀.order d⟩
          (Function.update (tapeT.headD forkDefaultEntry).weights u₁
            (((ans.map (Nat.cast : ℕ → ZMod (P.G₀.order d))).drop queries.length).headD 0)) := by
        refine ⟨by simp [hnq], fun _ => hu, fun u => ?_⟩
        by_cases huEq : u = u₁
        · subst huEq
          simpa only [Option.isSome_some, beq_self_eq_true, Bool.and_self, ↓reduceIte,
            Function.update_self] using hhdAns
        · have hne : (P.G₁.encode d u == P.G₁.encode d u₁) = false :=
            beq_eq_false_iff_ne.mpr fun h => huEq (P.G₁.encode_injective d h)
          simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            Function.update_of_ne huEq, hhdT, hmin]
          split_ifs <;> simp [ZMod.val_zero]
      simp only [hcont, ite_eq_left hstNq, ↓reduceIte, ite_eq_left hu, Functor.map_map,
        runWithAnswers_map_query]
      exact ⟨hthis, by omega, by omega, by simp [hql], hsig, hab,
        by rw [hremB, List.tail_drop], by rw [htape, List.tail_drop],
        by rw [hremA, List.tail_drop], htab0,
        hconsTab1 _ _ _ rfl (fun L' hne => by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne])
          hthis⟩
    · have hcont : (L.map (P.G₁.encode d)).contains (P.G₁.encode d u₁) = false := by
        rw [hmemEnc, decide_eq_false hu]
      have hthis : Tab₁EntryRel P d K u₁ table stT.log L
          ⟨L.map (P.G₁.encode d), min stW.count K, none, 0⟩
          (tapeT.headD forkDefaultEntry).weights := by
        refine ⟨hLrel.symm, fun h => absurd h Bool.false_ne_true, fun u => ?_⟩
        simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hhdT, hmin]
        split_ifs <;> simp [ZMod.val_zero]
      simp only [hcont, Bool.false_eq_true, ↓reduceIte, ite_eq_right hu, map_pure,
        runWithAnswers_pure, List.append_nil]
      exact ⟨hthis, by omega, hnq, hql, hsig, hab, by rw [hremB, List.tail_drop],
        by rw [htape, List.tail_drop], hremA, htab0, hconsTab1 _ _ _ rfl (fun _ _ => rfl) hthis⟩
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
      let fW {α} := OracleComp.interpret (α := α)
        (fun key : Fin K × P.G₁.Carrier d => PMF.pure (table key).val)
      let runT {α} (p : OracleComp (Spec P.toPairingGroupFamily d) α) stT' tapeT' q' :=
        runWithAnswers (0 : ZMod (P.G₀.order d))
          ((OracleComp.interpret (withSampleList forkDefaultEntry (forkCoreStep u₁)) p).run
            (stT', tapeT')) ((ans.map Nat.cast).drop q')
      simp only [interp_norm, StateT.run_bind, runWithAnswers_bind, pmf_norm]
      have htab0Arm (isSign : Bool) (msg : List Bool)
          (hq : plainWordQuery P d req.1 req.2 = match isSign with
            | true => P.G₀.encode d <$>
                OracleComp.query (spec := Spec P.toPairingGroupFamily d) (.inl msg)
            | false => P.G₀.encode d <$>
                OracleComp.query (spec := Spec P.toPairingGroupFamily d) (.inr (.inl msg)))
          (hs : (hW req).run stW = pure (bdnStepTab₀Pure P.toPairingGroupFamily d
            (P.G₀.encode d u₀) (P.G₀.encode d v₀) isSign msg stW)) :
          let r1 := runT (plainWordQuery P d req.1 req.2) stT tapeT queries.length
          let r2 := runT (OracleComp.interpret (fun r => plainWordQuery P d r.1 r.2) (cont r1.1.1))
            r1.1.2.1 r1.1.2.2 (queries.length + r1.2.length)
          ∃ stW', (fW ((hW req).run stW)).bind (fun x =>
              fW ((OracleComp.interpret hW (cont x.1)).run x.2)) = PMF.pure (r2.1.1, stW') ∧
            stW'.count ≤ stW.count + (n + 1) ∧ stW'.nq ≤ stW.nq + (n + 1) ∧
            PassRel P d K Q u₀ v₀ u₁ bank ans table stW' r2.1.2.1 r2.1.2.2
              (queries ++ (r1.2 ++ r2.2)) := by
        have hstep := passRel_step_H₀ P d K Q u₀ v₀ u₁ bank ans hbank table isSign msg
          stW stT tapeT queries hrel
        set res := bdnStepTab₀Pure P.toPairingGroupFamily d (P.G₀.encode d u₀)
          (P.G₀.encode d v₀) isSign msg stW
        simp only [fW, runT, hq, hs]
        cases isSign <;> (
          dsimp only at hstep ⊢
          simp only [interp_norm, StateT.run_map, runWithAnswers_map, pmf_norm]
          set r1 := runWithAnswers (0 : ZMod (P.G₀.order d))
            ((withSampleList forkDefaultEntry (forkCoreStep u₁) _).run (stT, tapeT))
            ((ans.map Nat.cast).drop queries.length)
          obtain ⟨stW', heq, hc', hnq', hrel'⟩ := ih res.1 res.2 r1.1.2.1 r1.1.2.2
            (queries ++ r1.2) (by dsimp only [res, bdnStepTab₀Pure]; omega)
            (by dsimp only [res, bdnStepTab₀Pure]; omega) hstep.2
          simp only [hstep.1, show r1.2 = [] from rfl, List.append_nil, List.length_nil,
            Nat.add_zero, List.nil_append] at heq hrel' ⊢
          exact ⟨stW', heq, by dsimp only [res, bdnStepTab₀Pure] at hc'; omega,
            by dsimp only [res, bdnStepTab₀Pure] at hnq'; omega, hrel'⟩)
      rcases req with ⟨false | true, word⟩
      · simpa only [fW, runT, List.drop_drop] using htab0Arm true word rfl rfl
      · rcases word with _ | ⟨false | true, rest⟩
        · rw [show plainWordQuery P d true [] = pure [] from rfl,
            show (hW (true, [])).run stW = pure ([], stW) from rfl]
          simp only [interp_norm, StateT.run_pure, runWithAnswers_pure, List.length_nil,
            List.drop_zero, List.nil_append, pmf_norm]
          obtain ⟨stW', heq, hc', hnq', hrel'⟩ := ih [] stW stT tapeT queries
            (by omega) (by omega) hrel
          exact ⟨stW', heq, by omega, by omega, hrel'⟩
        · simpa only [fW, runT, List.drop_drop] using htab0Arm false rest rfl rfl
        · set dec := (Decoder.bits.pair Decoder.bits.list).decode rest
          set pk' := (P.decode₁ d dec.1).getD 0
          set L := dec.2.map fun w => (P.decode₁ d w).getD 0
          have hLmap : dec.2.map (cleanG₁ P d) = L.map (P.G₁.encode d) := by
            simp [L, cleanG₁_eq_encode]
          have hstep := passRel_step_H₁ P d K Q u₀ v₀ u₁ bank ans table L stW
            (by omega) (by omega) stT tapeT queries hrel
          dsimp only at hstep
          set res1 := bdnStepTab₁Pure (P.G₁.encode d u₁) (P.G₀.order d) K Q
            (L.map (P.G₁.encode d)) stW
          let stW₁ : BDNForkPureState := ⟨stW.tab₀, res1.2.1, stW.signed, stW.aborted,
            stW.count + 1, res1.2.2.1, stW.remBank.tail, res1.2.2.2⟩
          rw [show plainWordQuery P d true (true :: rest) = (fun w => encNat (w pk').val) <$>
              OracleComp.query (spec := Spec P.toPairingGroupFamily d) (.inr (.inr L)) from rfl,
            show (hW (true, true :: rest)).run stW =
              (do let w ← queryWtOracle P d K (P.G₁.encode d u₁) res1.1 (P.G₁.encode d pk')
                  return (encNat w, stW₁)) by
              simp only [hW, bdnStepWeightOracle, StateT.run, dec, hLmap, cleanG₁_eq_encode,
                pk', res1, stW₁]]
          simp only [interp_norm, StateT.run_map, runWithAnswers_map, pmf_norm]
          set r1 := runWithAnswers (0 : ZMod (P.G₀.order d))
            ((withSampleList forkDefaultEntry (forkCoreStep u₁) (.inr (.inr L))).run (stT, tapeT))
            ((ans.map Nat.cast).drop queries.length)
          rw [show OracleComp.interpret (fun key => PMF.pure (table key).val)
                (queryWtOracle P d K (P.G₁.encode d u₁) res1.1 (P.G₁.encode d pk')) =
              PMF.pure (r1.1.1 pk').val by
            rw [← hstep.1.2.2 pk']
            unfold queryWtOracle
            split_ifs <;> simp [interp_norm, P.decode₁_encode], PMF.pure_bind]
          have hnqLe : res1.2.2.1 ≤ stW.nq + 1 := by
            dsimp only [res1, bdnStepTab₁Pure]
            cases lookupTab₁ stW.tab₁ (L.map (P.G₁.encode d)) <;> dsimp only <;>
              (try split_ifs) <;> (try dsimp only) <;> omega
          obtain ⟨stW', heq, hc', hnq', hrel'⟩ := ih (encNat (r1.1.1 pk').val) stW₁
            r1.1.2.1 r1.1.2.2 (queries ++ r1.2)
            (show stW.count + 1 + n ≤ K by omega) (show res1.2.2.1 + n ≤ Q by omega) hstep.2
          rw [List.length_append, ← List.drop_drop] at heq hrel'
          exact ⟨stW', heq, hc'.trans (show stW.count + 1 + n ≤ _ by omega),
            hnq'.trans (show res1.2.2.1 + n ≤ _ by omega),
            by simpa only [List.append_assoc] using hrel'⟩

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
    (hmsgHash : msgEntry.hashWord = P.G₀.encode d eT.hash)
    (hmsgExp : (msgEntry.exp : ZMod (P.G₀.order d)) = eT.exp) (heTHash : eT.hash = hmsg)
    (hlog : pksEntry.forkIdx = stT.log.lookup (forged.pks.map fun w => (P.decode₁ d w).getD 0))
    (hval : ∀ u : P.G₁.Carrier d,
      ((if pksEntry.forkIdx.isSome && (P.G₁.encode d u == P.G₁.encode d u₁) then pksEntry.forkVal
        else if hlt : pksEntry.stepIdx < K then (table (⟨pksEntry.stepIdx, hlt⟩, u)).val
        else 0 : ℕ) : ZMod (P.G₀.order d)) = wT u) :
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
  have hpksCanon : forged.pks.map (cleanG₁ P d) = pksCanon := by
    simp [pksCanon, typedPks, List.map_map, Function.comp_def, cleanG₁_eq_encode]
  have hpksF : (decodePlainForgery P d forged).pks = typedPks := rfl
  have hmsgF : (decodePlainForgery P d forged).msg = forged.msg := rfl
  have hsigF : (decodePlainForgery P d forged).sig = (P.decode₀ d forged.sig).getD 0 := rfl
  cases hfi : pksEntry.forkIdx with
  | none =>
      have hlogNone : stT.log.lookup typedPks = none := hlog.symm.trans hfi
      refine ⟨⟨none, 0, 0, P.G₀.encode d 0⟩, by simp [interp_norm], ?_, fun j hj => ?_⟩
      · simp [alg, fin, forkFinish, hpksF, hmsgF, hlook₀, hlogNone, validIndex]
      · simp [alg, fin, forkFinish, hpksF, hmsgF, hlook₀, hlogNone, validIndex] at hj
  | some j =>
      have hlogSome : stT.log.lookup typedPks = some j := hlog.symm.trans hfi
      have hcondIff :
          bdnPassGateCond P.toPairingGroupFamily d (P.G₁.encode d u₁) (P.G₀.encode d v₀)
            budget nqFinal j pksCanon st₂W.signed st₂W.aborted forged.msg msgEntry = true ↔
          (j < qs.length ∧ j < Q ∧ typedPks.Nodup ∧ u₁ ∈ typedPks ∧
            forged.msg ∉ stT.signed ∧ stT.aborted = false ∧ eT.hash = eT.exp • v₀ ∧
            eT.exp ≠ 0) := by
        have hnd : decide pksCanon.Nodup = true ↔ typedPks.Nodup := by
          rw [decide_eq_true_eq, List.nodup_map_iff (P.G₁.encode_injective d)]
        have hmem : pksCanon.contains (P.G₁.encode d u₁) = true ↔ u₁ ∈ typedPks := by
          rw [List.contains_iff_mem, List.mem_map]
          exact ⟨fun ⟨u, hu, heq⟩ => P.G₁.encode_injective d heq ▸ hu, fun h => ⟨u₁, h, rfl⟩⟩
        have hhash : (msgEntry.hashWord == P.G₀.smul (d, msgEntry.exp, P.G₀.encode d v₀)) = true ↔
            eT.hash = eT.exp • v₀ := by
          rw [hmsgHash, P.G₀.smul_encode, hmsgExp, beq_iff_eq, (P.G₀.encode_injective d).eq_iff]
        have hexp : (msgEntry.exp % P.G₀.order d ≠ 0) ↔ eT.exp ≠ 0 := by
          rw [← hmsgExp, ne_eq, ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
        simp only [bdnPassGateCond, Bool.and_eq_true, decide_eq_true_eq, hnd, hmem, hsig, hab,
          Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.contains_iff_mem, hhash, hexp,
          hnqFinal, hqLen, show pksCanon.length ≤ budget from hpksCanon ▸ hpksLen, and_true]
        tauto
      have hpkW : (pksEntry.forkVal : ZMod (P.G₀.order d)) = wT u₁ := by simpa [hfi] using hval u₁
      dsimp only
      split_ifs with hcond
      · have haggEq := bdnAggWeightOracle_pure_eq P d K u₁ table pksEntry wT hval typedPks 0
        simp only [zero_add] at haggEq
        simp only [OracleComp.interpret_bind, PMF.monad_bind_eq_bind]
        rw [haggEq, PMF.pure_bind]
        have hverIff :
            (P.pairEncoded (d, P.elem₀OrZero d forged.sig, P.G₁.encode d (P.G₁.generator d)) ==
              P.pairEncoded (d, msgEntry.hashWord,
                P.G₁.encode d (keyAgg (fun pk' _ => wT pk') typedPks))) = true ↔
            multiVerify (P.pair d) (P.G₁.generator d) (fun pk' _ => wT pk') typedPks hmsg
              ((P.decode₀ d forged.sig).getD 0) := by
          rw [P.elem₀OrZero_eq_encode, hmsgHash, heTHash, P.pairEncoded_encode,
            P.pairEncoded_encode, beq_iff_eq, (P.GT.encode_injective d).eq_iff]
          rfl
        obtain ⟨hjQs, hjQ, hnd, hmem, hfresh, habF, hhash, hexp⟩ := hcondIff.mp hcond
        split_ifs with hver
        · have hfinT : fin = (some j, ⟨wT u₁, eT.exp, (P.decode₀ d forged.sig).getD 0⟩) := by
            simp only [fin, forkFinish, hpksF, hmsgF, hsigF, hlook₀, hlogSome]
            rw [ite_eq_left ⟨⟨hnd, hmem, hfresh, hverIff.mp hver⟩, habF, hhash, hexp⟩]
          refine ⟨_, OracleComp.interpret_pure _ _,
            by simp [alg, hfinT, validIndex, hjQs, hjQ], fun _ _ => ?_⟩
          simp only [alg, hfinT]
          exact ⟨hpkW, hmsgExp, P.elem₀OrZero_eq_encode d _⟩
        · have hfinT : fin.1 = none := by
            simp only [fin, forkFinish, hpksF, hmsgF, hsigF, hlook₀, hlogSome]
            rw [ite_eq_right fun hc => hver (hverIff.mpr hc.1.2.2.2)]
          exact ⟨_, OracleComp.interpret_pure _ _, by simp [alg, hfinT, validIndex],
            fun _ hj' => by simp [alg, hfinT, validIndex] at hj'⟩
      · have halgNone : alg.1 = none := by
          simp only [alg, fin, forkFinish, hpksF, hmsgF, hsigF, hlook₀, hlogSome]
          split_ifs with hf
          · simp only [validIndex, Option.bind_some]
            split_ifs with hv
            · exact absurd (hcondIff.mpr ⟨hv.2, hv.1, hf.1.1, hf.1.2.1, hf.1.2.2.1,
                hf.2.1, hf.2.2.1, hf.2.2.2⟩) hcond
            · rfl
          · simp [validIndex]
        exact ⟨_, OracleComp.interpret_pure _ _, by simp [halgNone],
          fun _ hj' => by simp [halgNone] at hj'⟩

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
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  intro K Q x h alg
  let budget := savedCoinBudget c e keyC keyD n
  have hofFn : List.ofFn h = ans.map (Nat.cast : ℕ → ZMod (P.G₀.order d)) :=
    List.ext_getElem (by simp [hans, Q]) fun i hi _ => by
      simp only [List.getElem_ofFn, List.getElem_map, h, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show i < ans.length by simpa [Q, hans] using hi),
        Option.getD_some]
  obtain ⟨st₁W, hrepEq, hc₁, hnq₁, hrel₁⟩ := passRel_run P d K Q u₀ v₀ u₁ bank ans hbank table
    _ (isQueryBounded_savedRawWordReplay machine _ (fun _ _ => IsCostBounded.query _)
      c e keyC keyD n (P.G₁.encode d u₁) s)
    ⟨[], [], [], false, 0, 0, bank, ans⟩ ForkCoreState.init
    (List.ofFn fun t : Fin K => forkProgEntry u₀ v₀ (x t)) []
    (by dsimp only [K, forkK, budget]; omega)
    (by dsimp only [Q, forkQ, budget]; omega)
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => trivial, fun _ => rfl⟩
  simp only [List.length_nil, List.drop_zero] at hrepEq
  set r₀ := runWithAnswers (0 : ZMod (P.G₀.order d))
    ((OracleComp.interpret (withSampleList forkDefaultEntry (forkCoreStep u₁))
      (OracleComp.interpret (fun req => plainWordQuery P d req.1 req.2)
        (bdnReplayProg machine c e keyC keyD n (P.G₁.encode d u₁) s))).run
      (ForkCoreState.init, List.ofFn fun t : Fin K => forkProgEntry u₀ v₀ (x t)))
    (ans.map Nat.cast)
  have hrawLen : r₀.1.1.length ≤ budget := by
    let f := IsMonadHom.mk' (f := fun {α} p =>
      OracleComp.interpret (fun k => PMF.pure (table k).val) p)
      (fun _ => OracleComp.interpret_pure _ _) (fun _ _ => OracleComp.interpret_bind _ _ _)
    have hmem := (OracleComp.map_run_interpret f ..).symm.trans hrepEq
    exact length_output_savedRawWordReplay_uncond machine c e keyC keyD n (P.G₁.encode d u₁) s
      _ (by rw [hmem, PMF.support_pure]; exact Set.mem_singleton _)
  set forged := decWordPlainForgery.decode r₀.1.1
  set typedPks := forged.pks.map fun w => (P.decode₁ d w).getD 0
  have hpksCanon : forged.pks.map (cleanG₁ P d) = typedPks.map (P.G₁.encode d) := by
    simp [typedPks, List.map_map, Function.comp_def, cleanG₁_eq_encode]
  have hpksLen : (forged.pks.map (cleanG₁ P d)).length ≤ budget := by
    simpa only [List.length_map] using (decWordPlainForgery_pks_length_le r₀.1.1).trans hrawLen
  set tab0Res := bdnStepTab₀ P.toPairingGroupFamily d (P.G₀.encode d u₀) (P.G₀.encode d v₀)
    forged.msg st₁W.tab₀ (st₁W.remBank.headD ⟨false, 0⟩)
  set st₂W : BDNForkPureState := ⟨tab0Res.2, st₁W.tab₁, st₁W.signed, st₁W.aborted,
    st₁W.count + 1, st₁W.nq, st₁W.remBank.tail, st₁W.remAns⟩
  have hstep₀ := passRel_step_H₀ P d K Q u₀ v₀ u₁ bank ans hbank table false forged.msg
    st₁W r₀.1.2.1 r₀.1.2.2 r₀.2 hrel₁
  set r₁ := runWithAnswers (0 : ZMod (P.G₀.order d))
    ((withSampleList forkDefaultEntry (forkCoreStep u₁) (.inr (.inl forged.msg))).run r₀.1.2)
    ((ans.map Nat.cast).drop r₀.2.length)
  have hstep₁ := passRel_step_H₁ P d K Q u₀ v₀ u₁ bank ans table typedPks st₂W
    (by dsimp only [st₂W, K, forkK, budget] at hc₁ ⊢; omega)
    (by dsimp only [st₂W, Q, forkQ, budget] at hnq₁ ⊢; omega)
    r₁.1.2.1 r₁.1.2.2 (r₀.2 ++ r₁.2) hstep₀.2
  set r₂ := runWithAnswers (0 : ZMod (P.G₀.order d))
    ((withSampleList forkDefaultEntry (forkCoreStep u₁) (.inr (.inr typedPks))).run r₁.1.2)
    ((ans.map Nat.cast).drop (r₀.2 ++ r₁.2).length)
  have halgRun :
      runWithAnswers (0 : ZMod (P.G₀.order d))
        (forkProgram (savedCoinPlainForger P d machine c e keyC keyD n) u₀ u₁ v₀ (s, x))
        (List.ofFn h) =
      (forkFinish u₁ v₀ (⟨decodePlainForgery P d forged, r₁.1.1, r₂.1.1⟩, r₂.1.2.1),
        r₀.2 ++ r₁.2 ++ r₂.2) := by
    rw [hofFn]
    dsimp only [forkProgram, forkCoreRun, bdnRun, savedCoinPlainForger]
    rw [runWithAnswers_map, OracleComp.interpret_bind, StateT.run_bind, runWithAnswers_bind,
      OracleComp.interpret_map, StateT.run_map, runWithAnswers_map]
    simp only [interp_norm, StateT.run_bind, StateT.run_pure, runWithAnswers_bind,
      runWithAnswers_pure, List.drop_drop, ← List.length_append, List.append_nil,
      ← List.append_assoc, Function.comp_def, decodePlainForgery, r₀, r₁, r₂, forged, typedPks,
      bdnReplayProg]
  simp only [bdnPassWeightOracle, interp_norm, pmf_norm]
  rw [hrepEq, PMF.pure_bind]
  rw [show (decWordPlainForgery.decode r₀.1.1).pks.map (cleanG₁ P d) =
    typedPks.map (P.G₁.encode d) from hpksCanon]
  set pksRes := bdnStepTab₁Pure (P.G₁.encode d u₁) (P.G₀.order d) K Q
    (typedPks.map (P.G₁.encode d)) st₂W
  obtain ⟨_, hnq₂, hql₂, hsig₂, hab₂, _, _, _, htab₀₂, _⟩ := hstep₁.2
  have hlook₂ := htab₀₂ forged.msg
  have hlookW : lookupTab₀ st₂W.tab₀ forged.msg = some tab0Res.1 := by
    dsimp only [st₂W, tab0Res, bdnStepTab₀]
    cases hf : lookupTab₀ st₁W.tab₀ forged.msg
    · simp [lookupTab₀, makeTab₀Entry]
    · exact hf
  rw [hlookW] at hlook₂
  rcases htr : r₂.1.2.1.tab₀.lookup forged.msg with _ | ⟨eT, iT⟩
  · rw [htr] at hlook₂
    exact False.elim hlook₂
  · rw [htr] at hlook₂
    have hvalW : ∀ u : P.G₁.Carrier d,
        ((if pksRes.1.forkIdx.isSome && (P.G₁.encode d u == P.G₁.encode d u₁) then
            pksRes.1.forkVal
          else if hlt : pksRes.1.stepIdx < K then (table (⟨pksRes.1.stepIdx, hlt⟩, u)).val
          else 0 : ℕ) : ZMod (P.G₀.order d)) = r₂.1.1 u := fun u => by
      rw [← ZMod.natCast_zmod_val (r₂.1.1 u)]
      exact congrArg (Nat.cast : ℕ → ZMod (P.G₀.order d)) (hstep₁.1.2.2 u)
    rw [show alg = (validIndex Q (r₀.2 ++ r₁.2 ++ r₂.2).length
        (forkFinish u₁ v₀ (⟨decodePlainForgery P d forged, r₁.1.1, r₂.1.1⟩, r₂.1.2.1)).1,
        (forkFinish u₁ v₀ (⟨decodePlainForgery P d forged, r₁.1.1, r₂.1.1⟩, r₂.1.2.1),
          r₀.2 ++ r₁.2 ++ r₂.2)) by simp only [alg, forkingAlgorithm, halgRun]]
    exact interpret_pure_bdnPass_post_eq P d K budget pksRes.2.2.1 (r₀.2 ++ r₁.2 ++ r₂.2).length
      u₁ v₀ table forged tab0Res.1 pksRes.1 st₂W r₂.1.2.1 eT iT r₁.1.1 r₂.1.1
      (r₀.2 ++ r₁.2 ++ r₂.2) hpksLen (hnq₂.trans hql₂) rfl hsig₂ hab₂ htr hlook₂.1
      hlook₂.2.2.2 (P.G₀.encode_injective d (hlook₂.1.symm.trans hstep₀.1)) hstep₁.1.1 hvalW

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
    have hbankLen : bank.length = K := by simp [bank, K]
    have hxEq : (fun t : Fin K =>
        (⟨(bank.getD t.val ⟨false, 0⟩).coin,
          ((bank.getD t.val ⟨false, 0⟩).exponent : ZMod (P.G₀.order d)),
          fun pk => table (t, pk)⟩ : ForkRaw P.toPairingGroupFamily d)) = x :=
      funext fun t => by simp only [bank, x, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        t.isLt, ↓reduceDIte, Option.getD_some]
    have hh₁Eq : (fun i : Fin Q => ((List.ofFn ans₁).getD i.val 0 : ZMod (P.G₀.order d))) = h₁ :=
      funext fun i => by
        have hi : i.val < savedCoinBudget c e keyC keyD n + 1 := i.isLt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hi, ↓reduceDIte,
          Option.getD_some, Fin.eta, h₁]
    obtain ⟨o₁, ho₁Eq, ho₁Idx, ho₁Data⟩ := interpret_pure_bdnPassWeightOracle_eq P machine c e keyC
      keyD n d u₀ u₁ v₀ s bank (List.ofFn ans₁) hbankLen (by simp) table
    rw [hxEq, hh₁Eq] at ho₁Idx ho₁Data; rw [ho₁Eq, PMF.pure_bind]
    set alg₁ := forkingAlgorithm (H := ZMod (P.G₀.order d)) 0 Q
      (forkProgram (savedCoinPlainForger P d machine c e keyC keyD n) u₀ u₁ v₀) (s, x) h₁
    unfold Forking.onTapes; dsimp only
    cases h1 : alg₁.1 with
    | none => simp [show o₁.forkIdx = none by simp [ho₁Idx, h1], interp_norm]
    | some j =>
        rw [show o₁.forkIdx = some j.val by simp [ho₁Idx, h1]]; dsimp only
        have hsplLen : ((List.ofFn ans₁).take j.val ++ (List.ofFn ans₂).drop j.val).length = Q := by
          simp only [List.length_append, List.length_take, List.length_drop, List.length_ofFn]
          omega
        have hsplEq : (fun i : Fin Q =>
            (((List.ofFn ans₁).take j.val ++ (List.ofFn ans₂).drop j.val).getD i.val 0 :
              ZMod (P.G₀.order d))) = Forking.splice j h₁ h₂ := funext fun i => by
          rw [(Forking.ofFn_splice j ans₁ ans₂).symm]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, ↓reduceDIte,
            Option.getD_some, Forking.splice, h₁, h₂]
          split_ifs <;> rfl
        obtain ⟨o₂, ho₂Eq, ho₂Idx, ho₂Data⟩ := interpret_pure_bdnPassWeightOracle_eq P machine c e
          keyC keyD n d u₀ u₁ v₀ s bank
          ((List.ofFn ans₁).take j.val ++ (List.ofFn ans₂).drop j.val) hbankLen hsplLen table
        rw [hxEq, hsplEq] at ho₂Idx ho₂Data
        simp only [OracleComp.interpret_bind, PMF.monad_bind_eq_bind]; rw [ho₂Eq, PMF.pure_bind]
        set alg₂ := forkingAlgorithm (H := ZMod (P.G₀.order d)) 0 Q
          (forkProgram (savedCoinPlainForger P d machine c e keyC keyD n) u₀ u₁ v₀)
          (s, x) (Forking.splice j h₁ h₂)
        have hneIff : ((List.ofFn ans₁).getD j.val 0 % P.G₀.order d ≠
            (List.ofFn ans₂).getD j.val 0 % P.G₀.order d) ↔ h₁ j ≠ h₂ j := by
          have hj : j.val < savedCoinBudget c e keyC keyD n + 1 := j.isLt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hj, ↓reduceDIte,
            Option.getD_some, Fin.eta, h₁, h₂, ne_eq, ZMod.natCast_eq_natCast_iff']
        have hidxIff : (o₂.forkIdx == some j.val) = true ↔ alg₂.1 = some j := by
          rw [ho₂Idx, beq_iff_eq]
          cases alg₂.1 <;> simp [Fin.ext_iff]
        split_ifs with hc1 hc2 hc2'
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
          obtain ⟨hw₁, hr₁, hσ₁⟩ := ho₁Data j h1
          obtain ⟨hw₂, hr₂, hσ₂⟩ := ho₂Data j (hidxIff.mp hc1.1)
          simp only [OracleComp.interpret_pure]
          exact congrArg PMF.pure (by rw [hσ₁, hσ₂, forkExtractWord_encode, hw₁, hr₁, hw₂, hr₂])
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1
          exact absurd ⟨hidxIff.mp hc1.1, hneIff.mp hc1.2⟩ hc2
        · exact absurd (Bool.and_eq_true _ _ |>.mpr
            ⟨hidxIff.mpr hc2'.1, decide_eq_true (hneIff.mpr hc2'.2)⟩) hc1
        · simp [interp_norm]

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

private theorem map_val_cast_eq {q : ℕ} (natLaw : PMF ℕ)
    (hmod : ∀ r ∈ natLaw.support, r < q) :
    (natLaw.map (Nat.cast : ℕ → ZMod q)).map ZMod.val = natLaw := by
  rw [PMF.map_comp]
  exact (PMF.map_congr_on_support _ _ _ fun r hr => by
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (hmod r hr)]).trans (PMF.map_id natLaw)

private theorem forkCoCDHReduction_eq_memoize (P : BiDecodablePairingGroupFamily)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₁.Carrier d)]
    (coin : PMF Bool) (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (natLaw : PMF ℕ) (hmod : ∀ r ∈ natLaw.support, r < P.G₀.order d) :
    let budget := savedCoinBudget c e keyC keyD n
    let K := forkK c e keyC keyD n
    let Q := forkQ c e keyC keyD n
    let expLaw : PMF (ZMod (P.G₀.order d)) := natLaw.map Nat.cast
    forkCoCDHReduction (P := P.toPairingGroupFamily) (d := d)
      (savedCoinPlainForger P d machine c e keyC keyD n) K Q coin u₀ u₁ v₀ expLaw =
      (BitString.uniformList budget).bind fun s =>
        (PMF.iid coin K).bind fun cs =>
          (PMF.iid natLaw K).bind fun rhos =>
            (PMF.iid natLaw Q).bind fun ans₁ =>
              (PMF.iid natLaw Q).bind fun ans₂ =>
                ((OracleComp.interpret
                  (fun key => memoize (fun _ => natLaw)
                    (wtKeyMap P.toPairingGroupFamily d K key))
                  (bdnTwoPassWeightOracle P machine c e keyC keyD n d u₀ u₁ v₀ s
                    (List.ofFn fun i : Fin K => BLSBankSample.mk (cs i) (rhos i))
                    (List.ofFn ans₁) (List.ofFn ans₂) K Q)).run []).map Prod.fst := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  intro budget K Q expLaw
  have hvalEq : expLaw.map ZMod.val = natLaw := map_val_cast_eq natLaw hmod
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
      (fun _ : ℕ × List Bool => natLaw) (fun _ => hvalEq.symm)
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

private theorem mem_support_sampleExp_mod_lt (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    {r : ℕ} (hr : r ∈ ((ProbComp.eval (P.G₀.sampleExp n d)).map (· % P.G₀.order d)).support) :
    r < P.G₀.order d := by
  simp only [PMF.support_map, Set.mem_image] at hr
  obtain ⟨x, _, rfl⟩ := hr
  exact Nat.mod_lt x (P.G₀.prime_order d).pos

private theorem map_natCast_sampleExp_mod (P : PairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) :
    ((ProbComp.eval (P.G₀.sampleExp n d)).map (· % P.G₀.order d)).map
        (Nat.cast : ℕ → ZMod (P.G₀.order d)) =
      (ProbComp.eval (P.G₀.sampleExp n d)).map Nat.cast := by
  simp only [PMF.map_comp, Function.comp_def, ZMod.natCast_mod]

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
  let natLaw : PMF ℕ := (ProbComp.eval (P.G₀.sampleExp n d)).map (· % P.G₀.order d)
  have hmod : ∀ r ∈ natLaw.support, r < P.G₀.order d :=
    fun _ hr => mem_support_sampleExp_mod_lt P.toPairingGroupFamily n d hr
  refine PMF.bind_congr_on_support _ _ _ fun α _ =>
    PMF.bind_congr_on_support _ _ _ fun β _ => ?_
  have hred := forkCoCDHReduction_eq_memoize P machine c e keyC keyD n d coin
    (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) natLaw hmod
  rw [map_natCast_sampleExp_mod P.toPairingGroupFamily n d] at hred
  rw [hred]
  refine congrArg (PMF.bind · _) ?_
  dsimp only [bdnForkCoCDHAdversary, bdnForkSampleBundle]
  by_cases hv : β • P.G₀.generator (description n) = 0
  · simp only [bdnTwoPassWeightOracle, hv, beq_self_eq_true, ↓reduceIte, ProbComp.eval_pure,
      OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map,
      PMF.bind_const, d]
  · have hvW : (P.G₀.encode (description n) (β • P.G₀.generator (description n)) ==
        P.G₀.encode (description n) 0) = false :=
      beq_eq_false_iff_ne.mpr fun h => hv (P.G₀.encode_injective (description n) h)
    simp only [hvW, Bool.false_eq_true, ↓reduceIte, pmf_norm, BitString.eval_sampleList,
      ProbComp.eval_replicate_iid, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun s _ =>
      PMF.bind_congr_on_support _ _ _ fun cs _ => ?_
    have hmod_inv : ∀ (rhos : Fin K → ℕ) (ans₁ ans₂ : Fin Q → ℕ),
        ((OracleComp.interpret (fun key => memoize (fun _ => natLaw)
            (wtKeyMap P.toPairingGroupFamily d K key))
          (bdnTwoPassWeightOracle P machine c e keyC keyD n d
            (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) s
            (List.ofFn fun i : Fin K => BLSBankSample.mk (cs i) (rhos i))
            (List.ofFn ans₁) (List.ofFn ans₂) K Q)).run []).map Prod.fst =
        ((OracleComp.interpret (fun key => memoize (fun _ => natLaw)
            (wtKeyMap P.toPairingGroupFamily d K key))
          (bdnTwoPassWeightOracle P machine c e keyC keyD n d
            (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) s
            (List.ofFn fun i : Fin K => BLSBankSample.mk (cs i) (rhos i % P.G₀.order d))
            (List.ofFn fun i => ans₁ i % P.G₀.order d)
            (List.ofFn fun i => ans₂ i % P.G₀.order d) K Q)).run []).map Prod.fst := by
      intro rhos ans₁ ans₂
      have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
      have hvalEq := map_val_cast_eq natLaw hmod
      rw [← RandomOracle.interpret_eq_memoize_map (wtKeyMap P.toPairingGroupFamily d K) ZMod.val
        (fun _ => natLaw.map Nat.cast) (fun _ => natLaw) (fun _ => hvalEq.symm),
        ← RandomOracle.interpret_eq_memoize_map (wtKeyMap P.toPairingGroupFamily d K) ZMod.val
        (fun _ => natLaw.map Nat.cast) (fun _ => natLaw) (fun _ => hvalEq.symm)]
      refine PMF.bind_congr_on_support _ _ _ fun table _ => ?_
      rw [interpret_pure_bdnTwoPassWeightOracle_eq, interpret_pure_bdnTwoPassWeightOracle_eq]
      simp only [ZMod.natCast_mod]
    simp only [natLaw, PMF.iid_map, PMF.bind_map, Function.comp_def]
    refine PMF.bind_congr_on_support _ _ _ fun rhos _ =>
      PMF.bind_congr_on_support _ _ _ fun ans₁ _ =>
        PMF.bind_congr_on_support _ _ _ fun ans₂ _ => ?_
    have hzip : ((List.ofFn cs).zip (List.ofFn rhos)).map (fun p => BLSBankSample.mk p.1 p.2) =
        List.ofFn fun i : Fin K => BLSBankSample.mk (cs i) (rhos i) :=
      List.ext_getElem
        (by simp only [List.length_map, List.length_zip, List.length_ofFn, min_self]; rfl)
        fun i _ _ => by simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    rw [hzip]
    have h2p := eval_bdnTwoPass_eq_memoize P machine c e keyC keyD n d
      (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) s
      (List.ofFn fun i : Fin K => BLSBankSample.mk (cs i) (rhos i))
      (List.ofFn ans₁) (List.ofFn ans₂) (by simp only [List.length_ofFn]; rfl) (by simp) (by simp)
    dsimp only [d, K, Q, budget, natLaw] at h2p hmod_inv ⊢
    rw [hvW] at h2p
    simp only [Bool.false_eq_true, ↓reduceIte, pmf_norm] at h2p
    exact h2p.trans (hmod_inv rhos ans₁ ans₂)

private theorem closeTo_run_interpret_memoize {Key Key' Value α : Type} [BEq Key']
    (keyMap : Key → Key') (d₁ d₂ : PMF Value) {ε : ℝ≥0∞} (hclose : CloseTo d₁ d₂ ε)
    (prog : OracleComp (fun _ : Key => Value) α) {M : ℕ} (hM : prog.IsQueryBounded M) :
    CloseTo
      (((OracleComp.interpret (fun k => memoize (fun _ => d₁) (keyMap k)) prog).run []).map
        Prod.fst)
      (((OracleComp.interpret (fun k => memoize (fun _ => d₂) (keyMap k)) prog).run []).map
        Prod.fst)
      (M * ε) := by
  have hsim := OracleComp.closeTo_run_interpret_simulation (cost := fun _ : Key => 1)
    (oracle := fun k => memoize (fun _ => d₁) (keyMap k))
    (oracle' := fun k => memoize (fun _ => d₂) (keyMap k)) (relate := PMF.pure) (ε := ε)
    (fun k cache => by
      simp only [Nat.cast_one, one_mul, PMF.pure_bind, memoize]
      cases cache.lookup (keyMap k) with
      | some v =>
          simp only [PMF.monad_pure_eq_pure, PMF.pure_bind, PMF.pure_map]
          exact (CloseTo.refl _).mono zero_le
      | none =>
          simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
            PMF.pure_map]
          exact hclose.bind_left _) prog hM []
  have hbind : ∀ (p : PMF (α × List (Key' × Value))),
      (p.bind fun x => (PMF.pure x.2).map (x.1, ·)) = p := fun p => by
    simp only [PMF.pure_map, Prod.mk.eta, PMF.bind_pure]
  rw [hbind, PMF.pure_bind] at hsim; exact hsim.map Prod.fst

private theorem closeTo_coCdhGame_bdnForkCoCDHAdversary_uniform
    (P : BiDecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₁.Carrier (description n))]
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) :
    let d := description n; let budget := savedCoinBudget c e keyC keyD n
    let K := forkK c e keyC keyD n; let Q := forkQ c e keyC keyD n
    let coin := ProbComp.eval (ProbComp.sampleDyadicCoin budget 1)
    CloseTo (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
        (bdnForkCoCDHAdversary P machine c e keyC keyD) n)
      (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← forkCoCDHReduction (P := P.toPairingGroupFamily) (d := d)
          (savedCoinPlainForger P d machine c e keyC keyD n) K Q coin
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d))
      (((K + Q + Q + 4 * budget : ℕ) : ℝ≥0∞) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  intro d budget K Q coin
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  let natSample : PMF ℕ := (ProbComp.eval (P.G₀.sampleExp n d)).map (· % P.G₀.order d)
  let natUnif : PMF ℕ := (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map ZMod.val
  have hmodS : ∀ r ∈ natSample.support, r < P.G₀.order d :=
    fun _ hr => mem_support_sampleExp_mod_lt P.toPairingGroupFamily n d hr
  have hmodU : ∀ r ∈ natUnif.support, r < P.G₀.order d := fun r hr => by
    simp only [natUnif, PMF.support_map, Set.mem_image] at hr
    obtain ⟨x, _, rfl⟩ := hr
    exact x.val_lt
  have hcloseNat : CloseTo natSample natUnif (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simpa only [natSample, natUnif, PMF.map_comp, Function.comp_def, ZMod.val_natCast] using
      (P.G₀.closeTo_uniform_sampleExp n d).symm.map (ZMod.val : ZMod (P.G₀.order d) → ℕ)
  have hcastU : natUnif.map (Nat.cast : ℕ → ZMod (P.G₀.order d)) =
      PMF.uniformOfFintype (ZMod (P.G₀.order d)) := by
    simp only [natUnif, PMF.map_comp, Function.comp_def, ZMod.natCast_zmod_val, PMF.map_id']
  rw [coCdhGame_bdnForkCoCDHAdversary_eq P description machine c e keyC keyD n]
  peel_binds α β
  refine CloseTo.bind_left ?_ _
  rw [← map_natCast_sampleExp_mod P.toPairingGroupFamily n d,
      forkCoCDHReduction_eq_memoize P machine c e keyC keyD n d coin _ _ _ natSample hmodS,
      ← hcastU,
      forkCoCDHReduction_eq_memoize P machine c e keyC keyD n d coin _ _ _ natUnif hmodU]
  peel_binds s cs
  let runW (L : PMF ℕ) (rhos : Fin K → ℕ) (ans₁ ans₂ : Fin Q → ℕ) : PMF (P.G₀.Carrier d) :=
    ((OracleComp.interpret
      (fun key => memoize (fun _ => L) (wtKeyMap P.toPairingGroupFamily d K key))
      (bdnTwoPassWeightOracle P machine c e keyC keyD n d
        (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) s
        (List.ofFn fun i : Fin K => BLSBankSample.mk (cs i) (rhos i))
        (List.ofFn ans₁) (List.ofFn ans₂) K Q)).run []).map Prod.fst
  have hstep1 := (CloseTo.iid hcloseNat K).bind_left fun rhos =>
    (PMF.iid natSample Q).bind fun ans₁ => (PMF.iid natSample Q).bind (runW natSample rhos ans₁)
  have hstep2 := CloseTo.bind_right (PMF.iid natUnif K) fun rhos _ =>
    (CloseTo.iid hcloseNat Q).bind_left fun ans₁ =>
      (PMF.iid natSample Q).bind (runW natSample rhos ans₁)
  have hstep3 := CloseTo.bind_right (PMF.iid natUnif K) fun rhos _ =>
    CloseTo.bind_right (PMF.iid natUnif Q) fun ans₁ _ =>
      (CloseTo.iid hcloseNat Q).bind_left (runW natSample rhos ans₁)
  have hstep4 : CloseTo
      ((PMF.iid natUnif K).bind fun rhos =>
        (PMF.iid natUnif Q).bind fun ans₁ => (PMF.iid natUnif Q).bind (runW natSample rhos ans₁))
      ((PMF.iid natUnif K).bind fun rhos =>
        (PMF.iid natUnif Q).bind fun ans₁ => (PMF.iid natUnif Q).bind (runW natUnif rhos ans₁))
      (((4 * budget : ℕ) : ℝ≥0∞) * (((1 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
    peel_binds rhos ans₁ ans₂
    exact closeTo_run_interpret_memoize (wtKeyMap P.toPairingGroupFamily d K) natSample natUnif
      hcloseNat _ (isQueryBounded_bdnTwoPassWeightOracle P machine c e keyC keyD n d
        (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) s
        (List.ofFn fun i : Fin K => BLSBankSample.mk (cs i) (rhos i))
        (List.ofFn ans₁) (List.ofFn ans₂) K Q)
  change CloseTo
    ((PMF.iid natSample K).bind fun rhos =>
      (PMF.iid natSample Q).bind fun ans₁ => (PMF.iid natSample Q).bind (runW natSample rhos ans₁))
    ((PMF.iid natUnif K).bind fun rhos =>
      (PMF.iid natUnif Q).bind fun ans₁ => (PMF.iid natUnif Q).bind (runW natUnif rhos ans₁)) _
  game_trans using [hstep1, hstep2, hstep3, hstep4]
  push_cast
  exact le_of_eq (by ring)

/-! ### Asymptotic plain-public-key BDN unforgeability from co-CDH -/

/-- Intermediate asymptotic step toward plain-public-key BDN multi-signature unforgeability from
co-CDH (unregistered step after [BonehDrijversNeven2018], Section 3.1, and [BonehShoup2023],
Sections 13.4.1 and 15.5.1): over any `BiDecodablePairingGroupFamily`, if
`P.G₀.CoCDH P.G₁ (fun n => PMF.pure (description n))` holds for a deterministic group schedule
with polynomially bounded encoding lengths, then `PlainWordEUFCMA P description` holds against
every uniform strict oracle-PPT word forger. Proved via the certified strict-PPT two-pass Coron +
forking co-CDH adversary `bdnForkCoCDHAdversary` (`isPPT_bdnForkCoCDHAdversary`), exact `PMF` law
equality `coCdhGame_bdnForkCoCDHAdversary_eq` with `BDN.forkCoCDHReduction`, and
`BDN.succProbability_eufCmaGame_le_coCdh_of_coin`. -/
theorem CoCDH.plainWordEufCma_bdn (P : BiDecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    [∀ n, Fintype (P.G₁.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    PlainWordEUFCMA P description := by
  obtain ⟨keyC, keyD, hkey⟩ := exists_keyLenBound_G₁ P.toPairingGroupFamily description hdescription
  have hinvOrder : Negligible fun n => (P.G₀.order (description n) : ℝ≥0)⁻¹ :=
    hCoCDH.cdh.negligible_inv_order
  refine Game.Indistinguishable.of_negligible_succProbability fun A hA => ?_
  obtain ⟨k, Control, _, machine, c, e, _, _, hrun⟩ :=
    hA.exists_savedCoins_of_length_le keyC keyD
  let adv := bdnForkCoCDHAdversary P machine c e keyC keyD
  have hbreak : Negligible fun n =>
      Game.succProbability (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) :=
    hCoCDH adv (isPPT_bdnForkCoCDHAdversary P machine c e keyC keyD)
  let budget := savedCoinBudget c e keyC keyD
  have hbudget : PolynomiallyBounded budget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hle (n : ℕ) :
      (Game.succProbability (plainWordEufCmaGame P n (description n) (A n)) : ℝ) ≤
        2.72 * ((2 * (budget n + 1) : ℕ) : ℝ) *
          (((budget n + 1 : ℕ) : ℝ) * ((P.G₀.order (description n) : ℝ≥0)⁻¹ : ℝ) +
            Real.sqrt (((budget n + 1 : ℕ) : ℝ) *
              ((Game.succProbability
                (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
                ((9 * budget n + 4 : ℕ) : ℝ) / 2 ^ n))) +
          ((3 * budget n + 2 : ℕ) : ℝ) * ((P.G₀.order (description n) : ℝ≥0)⁻¹ : ℝ) +
          1 / 2 ^ n := by
    let d := description n
    let K := budget n + budget n + budget n + 2
    let Q := budget n + 1
    let coin := ProbComp.eval (ProbComp.sampleDyadicCoin (budget n) 1)
    have hword := succProbability_plainWordEufCmaGame_le_eufCmaGame P n d A machine c e keyC keyD
      (hkey n) (fun pk hpk Store handler s => by
        rw [hrun n pk hpk Store handler s]
        refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
        simp only [savedRawWordReplay, ite_eq_left hpk])
    have hfork := succProbability_eufCmaGame_le_coCdh_of_coin
      (savedCoinPlainForger P d machine c e keyC keyD n)
      (callBounded_savedCoinPlainForger P d machine c e keyC keyD n)
      coin (a := (dyadicSize (budget n) : ℝ))
      (by simp [coin, ProbComp.eval_sampleDyadicCoin_true_toReal,
        Nat.min_eq_right (dyadicSize_pos (budget n)), one_div])
      (by exact_mod_cast Nat.succ_le_of_lt (lt_dyadicSize (budget n)))
    let redGame : PMF Bool := do
      let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
      let z ← forkCoCDHReduction (P := P.toPairingGroupFamily) (d := d)
        (savedCoinPlainForger P d machine c e keyC keyD n) K Q coin
        (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
      return decide (z = (α * β) • P.G₀.generator d)
    have hcl :=
      closeTo_coCdhGame_bdnForkCoCDHAdversary_uniform P description machine c e keyC keyD n
    have hadv : (Game.succProbability redGame : ℝ) ≤
        (Game.succProbability
          (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
          ((9 * budget n + 4 : ℕ) : ℝ) / 2 ^ n := by
      refine (Game.coe_succProbability_le_add_of_advantage_le
        (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp hcl.symm))).trans (le_of_eq ?_)
      have hcnt : K + Q + Q + 4 * budget n = 9 * budget n + 4 := by omega
      push_cast [hcnt]; ring
    have hdy : (dyadicSize (budget n) : ℝ) ≤ (2 * (budget n + 1) : ℕ) := by
      exact_mod_cast dyadicSize_le (budget n)
    have hKeq : (budget n + budget n + budget n + 2 : ℝ) = ((3 * budget n + 2 : ℕ) : ℝ) := by
      push_cast; ring
    have hQeq : (budget n + 1 : ℝ) = ((budget n + 1 : ℕ) : ℝ) := by push_cast; ring
    have hsqrt : Real.sqrt ((budget n + 1 : ℝ) * (Game.succProbability redGame : ℝ)) ≤
        Real.sqrt (((budget n + 1 : ℕ) : ℝ) *
          ((Game.succProbability
            (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
            ((9 * budget n + 4 : ℕ) : ℝ) / 2 ^ n)) := by
      rw [hQeq]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hadv (Nat.cast_nonneg _))
    calc (Game.succProbability (plainWordEufCmaGame P n d (A n)) : ℝ)
        ≤ (Game.succProbability (eufCmaGame P.toPairingGroupFamily d
            (savedCoinPlainForger P d machine c e keyC keyD n)) : ℝ) + 1 / 2 ^ n := hword
      _ ≤ 2.72 * (dyadicSize (budget n) : ℝ) *
            (((budget n + 1 : ℝ) / P.G₀.order d) +
              Real.sqrt ((budget n + 1 : ℝ) * Game.succProbability redGame)) +
            ((budget n + budget n + budget n + 2 : ℝ) / P.G₀.order d) + 1 / 2 ^ n :=
          add_le_add hfork le_rfl
      _ ≤ _ := by
          rw [div_eq_mul_inv, div_eq_mul_inv, hQeq, hKeq]; simp only [NNReal.coe_natCast]; gcongr
  negligible using hle

end Cslib.Crypto.BDN
