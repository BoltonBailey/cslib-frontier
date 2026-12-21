/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ProxySignature.Scheme
public import CslibFrontier.Crypto.Computational.SchnorrSignature.ForkPass
public import CslibFrontier.Crypto.Computational.SchnorrEavesdrop
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# One native pass of the proxy-signature two-order forking reduction

This module implements one strict-PPT execution pass (`proxyForkPass`) for the malicious-proxy
warrant EUF-CMA reduction on `proxyWarrantNativeROMScheme`, reusing `SchnorrForkState`,
`SchnorrForkBanks`, `forkIndexCode`, and `ForkingReduction.handler`.

Because a proxy forgery involves two distinct random-oracle queries (`proxyHwPoint` on
`(warrant, pkP, commitK)` and `proxyHmPoint` on `(warrant, commitK, msg, sigR)`), the final
check resolves both query positions sequentially and records `(tagW, tagM)` alongside
`(chalW, chalM, sigS)`. `eval_proxyForkPass` certifies exact agreement with the typed program
`typedProxyProgram`, and `runWithAnswers_typedProxyProgram` certifies disjoint valid query
positions whenever the candidate wins.

## Main definitions

* `Cslib.Crypto.ProxySignature.ProxyForkPassInput`, `ProxyForkOut`: pass input and two-tag output
  with `enc_structure` encodings.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.proxyForkPass`: complete native pass.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.ProxyOutcome`, `typedProxyProgram`,
  `proxyForkOutWords`: typed program over the shared hash oracle.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_proxyForkPass`: strict-PPT certificate for
  the native pass.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.eval_proxyForkPass`: exact agreement between the
  native pass and `typedProxyProgram`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isQueryBounded_typedProxyProgram`,
  `runWithAnswers_typedProxyProgram`, `typedProxyWarrantEufCmaGame_le_sampled`: query-index
  extraction invariants and statistical reduction from `typedProxyWarrantEufCmaGame` to
  `typedProxyProgram`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM Protocols Protocols.SigmaProtocol Protocols.ROMSignature
  OracleComp
open scoped ENNReal NNReal

namespace ProxySignature

/-- Input of one native pass of the proxy-signature forking reduction. -/
structure ProxyForkPassInput where
  /-- The security parameter. -/
  secParam : ℕ
  /-- The encoded `(pkO, pkP, skP)` bundle passed to the forger. -/
  keysWord : List Bool
  /-- The forger's saved coin tape. -/
  tape : List Bool
  /-- Presampled delegation transcripts and hash-oracle answers. -/
  banks : PrimeOrderGroupFamily.SchnorrForkBanks

/-- Encoding of `ProxyForkPassInput`. -/
enc_structure encProxyForkPassInput : ProxyForkPassInput where
  secParam : encUnary, keysWord : encBits, tape : encBits,
  banks : PrimeOrderGroupFamily.encSchnorrForkBanks

/-- Output of one native pass: validated tags `tagW` and `tagM` (`0` if absent/invalid, `j + 1`
for query index `j`), the two resolved challenge words, and the proxy signature response `sigS`. -/
@[ext]
structure ProxyForkOut where
  /-- `0` when invalid or absent, or `iW + 1` for the `Hw` query position `iW`. -/
  tagW : ℕ
  /-- `0` when invalid or absent, or `iM + 1` for the `Hm` query position `iM`. -/
  tagM : ℕ
  /-- Resolved challenge word at `proxyHwPoint (sig.warrant, pkP, sig.commitK)`. -/
  chalW : List Bool
  /-- Resolved challenge word at `proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR)`. -/
  chalM : List Bool
  /-- Proxy signature scalar word `sig.sigS`. -/
  sigS : List Bool
  deriving DecidableEq

/-- Encoding of `ProxyForkOut`. -/
enc_structure encProxyForkOut : ProxyForkOut where
  tagW : encUnary, tagM : encUnary, chalW : encBits, chalM : encBits, sigS : encBits

end ProxySignature

namespace DecodablePrimeOrderGroupFamily

open Cslib.Crypto.ProxySignature
open Cslib.Crypto.PrimeOrderGroupFamily

/-! ### Native step, final check, and runtime certificate -/

/-- Delegation-branch word projection `(reply, point, challenge)` for `wordForkStep`. -/
private def proxySignFrom (pkP : List Bool) (word : List Bool)
    (tr : List Bool × List Bool × List Bool) : List Bool × List Bool × List Bool :=
  (encWordDelegation ⟨word, tr.1, tr.2.2⟩, proxyHwPoint (word, pkP, tr.1), tr.2.1)

variable (F : DecodablePrimeOrderGroupFamily)

/-- Final check of one proxy-signature forking pass on `(msg, sigWord)` and final state. Resolves
`ptW = proxyHwPoint (sig.warrant, pkP, sig.commitK)` and `ptM = proxyHmPoint (sig.warrant,
sig.commitK, msg, sig.sigR)` sequentially, returning validated tags `(tagW, tagM)`, challenges
`(cW, eM)`, and response word `sig.sigS`. -/
private def proxyForkFinish (d : F.Desc) (pkO pkP : List Bool) (answers : List (List Bool))
    (out : (List Bool × List Bool) × SchnorrForkState) : ProxyForkOut :=
  let ((msg, sigWord), state) := out
  let sig := decodeWordProxySig.decode sigWord
  let rW := forkLookupChallenge answers (proxyHwPoint (sig.warrant, pkP, sig.commitK))
    state.table state.count
  let rM := forkLookupChallenge answers (proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR))
    state.table rW.2.2
  let won := F.proxyVerifyWord (d, pkO, pkP, sig, rW.1, rM.1) && !state.log.contains sig.warrant
  let valid (t : ℕ) :=
    won && decide (0 < t) && decide (t ≤ answers.length) && decide (t ≤ rM.2.2)
  ⟨if valid rW.2.1 then rW.2.1 else 0, if valid rM.2.1 then rM.2.1 else 0, rW.1, rM.1, sig.sigS⟩

/-- **One native pass of the proxy-signature forking reduction.** -/
noncomputable def proxyForkPass {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) (d : F.Desc)
    (input : ProxyForkPassInput) : ProbComp ProxyForkOut :=
  let keys := decodeProxyWarrantKeys.decode input.keysWord
  F.proxyForkFinish d keys.pkO keys.pkP input.banks.answers <$>
    wordForkRun machine c e keyC keyD
      (wordForkStep input.banks.answers input.banks.transcripts ([], [], [])
        (proxySignFrom keys.pkP))
      (input.secParam, input.keysWord, input.tape)

/-- **One native proxy-signature forking pass is uniformly strict PPT** in its full input. -/
theorem isPPTOn_proxyForkPass {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn (encProd F.encDesc encProxyForkPassInput) encProxyForkOut
      (fun (d, input) => F.proxyForkPass machine c e keyC keyD d input) := by
  let encIn := encProd F.encDesc encProxyForkPassInput
  let encTr := encProd encBits (encProd encBits encBits)
  have hsign : ComputableInPolyTime
      (fun x : (F.Desc × ProxyForkPassInput) × List Bool × (List Bool × List Bool × List Bool) =>
        proxySignFrom (decodeProxyWarrantKeys.decode x.1.2.keysWord).pkP x.2.1 x.2.2)
      (encProd encIn (encProd encBits encTr)) encTr := by
    have _ : ComputableInPolyTime
        (fun x : (F.Desc × ProxyForkPassInput) × List Bool × (List Bool × List Bool × List Bool) =>
          (encWordDelegation ⟨x.2.1, x.2.2.1, x.2.2.2.2⟩ : List Bool))
        (encProd encIn (encProd encBits encTr)) encBits := by
      unfold encWordDelegation
      fun_prop
    have _ := computableInPolyTime_proxyHwPoint (encIn := encProd encIn (encProd encBits encTr))
      (w := fun x => x.2.1) (pkP := fun x => (decodeProxyWarrantKeys.decode x.1.2.keysWord).pkP)
      (commitK := fun x => x.2.2.1) (by fun_prop) (by fun_prop) (by fun_prop)
    realize_ppt [proxySignFrom]
  have hfin : ComputableInPolyTime
      (fun x : (F.Desc × ProxyForkPassInput) × ((List Bool × List Bool) × SchnorrForkState) =>
        let keys := decodeProxyWarrantKeys.decode x.1.2.keysWord
        F.proxyForkFinish x.1.1 keys.pkO keys.pkP x.1.2.banks.answers x.2)
      (encProd encIn (encProd (encProd encBits encBits) encSchnorrForkState)) encProxyForkOut := by
    have _ := computableInPolyTime_proxyHwPoint
      (encIn := encProd encIn (encProd (encProd encBits encBits) encSchnorrForkState))
      (w := fun x => (decodeWordProxySig.decode x.2.1.2).warrant)
      (pkP := fun x => (decodeProxyWarrantKeys.decode x.1.2.keysWord).pkP)
      (commitK := fun x => (decodeWordProxySig.decode x.2.1.2).commitK)
      (by fun_prop) (by fun_prop) (by fun_prop)
    have _ := computableInPolyTime_proxyHmPoint
      (encIn := encProd encIn (encProd (encProd encBits encBits) encSchnorrForkState))
      (w := fun x => (decodeWordProxySig.decode x.2.1.2).warrant)
      (commitK := fun x => (decodeWordProxySig.decode x.2.1.2).commitK)
      (msg := fun x => x.2.1.1)
      (sigR := fun x => (decodeWordProxySig.decode x.2.1.2).sigR)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    realize_ppt [proxyForkFinish]
  exact (isPPTOn_wordForkPass encTr machine c e keyC keyD
    (fun x : F.Desc × ProxyForkPassInput => (x.2.secParam, x.2.keysWord, x.2.tape))
    (fun x => x.2.banks.answers) (fun x => x.2.banks.transcripts) ([], [], [])
    (fun x => proxySignFrom (decodeProxyWarrantKeys.decode x.2.keysWord).pkP)
    (fun x =>
      let keys := decodeProxyWarrantKeys.decode x.2.keysWord
      F.proxyForkFinish x.1 keys.pkO keys.pkP x.2.banks.answers)
    (by fun_prop) (by fun_prop) (by fun_prop) hsign hfin).congr fun _ => rfl

/-! ### Typed forking program and exact agreement -/

/-- Simulated delegation signer for `ForkingReduction.handler`: answers `Delegate(w)` using the
next presampled transcript `(t, cW, z)`, returning `encWordDelegation ⟨w, t, z⟩`, programming
`proxyHwPoint (w, pkP, t)` with `cW`, and logging `w`. -/
private def proxySigner (m : ℕ) (pkP : List Bool) :
    ForkingReduction.Signer (List Bool) (List Bool) (List Bool) (BitString m)
      (List Bool) (List Bool × BitString m × List Bool) where
  fallback := ([], fun _ => false, [])
  step tr w :=
    let (t, cW, z) := tr
    (encWordDelegation ⟨w, t, z⟩, some (proxyHwPoint (w, pkP, t), cW, w))

/-- Outcome of running the typed proxy-signature forking program. -/
structure ProxyOutcome (m : ℕ) where
  /-- Whether verification accepted on a fresh (non-delegated) warrant. -/
  won : Bool
  /-- Query index of `ptW = proxyHwPoint (sig.warrant, pkP, sig.commitK)`. -/
  posW : Option ℕ
  /-- Query index of `ptM = proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR)`. -/
  posM : Option ℕ
  /-- Forged warrant. -/
  warrant : List Bool
  /-- Forged message. -/
  msg : List Bool
  /-- Forged delegation commitment `sig.commitK`. -/
  commitK : List Bool
  /-- Resolved `Hw` challenge bit string. -/
  chalW : BitString m
  /-- Forged signing commitment `sig.sigR`. -/
  sigR : List Bool
  /-- Resolved `Hm` challenge bit string. -/
  chalM : BitString m
  /-- Forged signature scalar word `sig.sigS`. -/
  sigS : List Bool

/-- Typed final check for `proxyWarrantWordROMScheme`, querying `ptW` then `ptM` as needed and
recording both query indices and resolved challenges. -/
private noncomputable def typedProxyFinish (d : F.Desc) (uO uP : F.Carrier d) (m : ℕ)
    (cand : (List Bool × List Bool) ×
      ForkingReduction.State (List Bool) (BitString m) (List Bool)
        (List Bool × BitString m × List Bool)) :
    OracleComp (fun _ : List Bool => BitString m) (ProxyOutcome m) := do
  let ((msg, sigWord), st) := cand
  let sig := decodeWordProxySig.decode sigWord
  let pkO := F.encode d uO
  let pkP := F.encode d uP
  let ptW := proxyHwPoint (sig.warrant, pkP, sig.commitK)
  let ptM := proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR)
  let (cW, posW, count₁) ←
    match st.table.lookup ptW with
    | some entry => pure (entry.1, entry.2, st.count)
    | none => (fun c => (c, some st.count, st.count + 1)) <$> OracleComp.query ptW
  let (eM, posM) ←
    match st.table.lookup ptM with
    | some entry => pure (entry.1, entry.2)
    | none => (fun c => (c, some count₁)) <$> OracleComp.query ptM
  let won := F.proxyVerifyWord (d, pkO, pkP, sig, List.ofFn cW, List.ofFn eM) &&
    !st.log.contains sig.warrant
  return ⟨won, posW, posM, sig.warrant, msg, sig.commitK, cW, sig.sigR, eM, sig.sigS⟩

/-- Complete typed oracle program simulating `Delegate` via `proxySigner` and checking the
forgery via `typedProxyFinish`. -/
noncomputable def typedProxyProgram (d : F.Desc) (m : ℕ)
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d))
    (coins : A.Coins) (samples : List (List Bool × BitString m × List Bool)) :
    OracleComp (fun _ : List Bool => BitString m) (ProxyOutcome m) :=
  let (uO, uP, _) := keys
  ((OracleComp.interpret (ForkingReduction.handler (proxySigner m (F.encode d uP)))
    (A.forge keys coins)).run ⟨[], [], 0, samples⟩) >>= F.typedProxyFinish d uO uP m

/-- Native pass view of a typed execution: validated tags `(tagW, tagM)`, challenges, and
`sigS`. -/
@[expose] def proxyForkOutWords (q : ℕ) {m : ℕ} (r : ProxyOutcome m × List (List Bool)) :
    ProxyForkOut :=
  let (out, queries) := r
  let iW := validIndex q queries.length (if out.won then out.posW else none)
  let iM := validIndex q queries.length (if out.won then out.posM else none)
  ⟨forkIndexCode iW, forkIndexCode iM, List.ofFn out.chalW, List.ofFn out.chalM, out.sigS⟩

section Agreement

variable {m : ℕ}

private abbrev TypedProxyState (m : ℕ) :=
  ForkingReduction.State (List Bool) (BitString m) (List Bool) (List Bool × BitString m × List Bool)

private theorem lookup_instBEqOfDecidableEq_eq {β : Type} (x : List Bool)
    (t : List (List Bool × β)) :
    @List.lookup _ _ instBEqOfDecidableEq x t = t.lookup x := by
  induction t with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨a, b⟩ := hd
    simp only [List.lookup_cons]
    have hbeq : @BEq.beq _ instBEqOfDecidableEq x a = (x == a) :=
      Bool.eq_iff_iff.mpr (by simp)
    rw [hbeq, ih]

private theorem memoize_instBEq_eq {β : Type} {m : Type → Type} [Monad m]
    (f : List Bool → m β) (x : List Bool) (cache : List (List Bool × β)) :
    @memoize _ _ m _ instBEqOfDecidableEq f x cache = memoize f x cache := by
  simp only [memoize, lookup_instBEqOfDecidableEq_eq]

private theorem proxyForkFinish_nativeState (d : F.Desc) (uO uP : F.Carrier d)
    (answers : List (BitString m)) (default : BitString m) (msg sigWord : List Bool)
    (st : TypedProxyState m) (used : ℕ) (queries : List (List Bool))
    (hcount : st.count = queries.length) (hlt : st.count + 1 < answers.length) :
    let fin := OracleComp.runWithAnswers default (F.typedProxyFinish d uO uP m
        ((msg, sigWord), st)) (answers.drop queries.length)
    F.proxyForkFinish d (F.encode d uO) (F.encode d uP) (answers.map List.ofFn)
        ((msg, sigWord), forkNativeState st used) =
      proxyForkOutWords answers.length (fin.1, queries ++ fin.2) := by
  have hgetAt (idx : ℕ) (hidx : idx < answers.length) :
      ∃ a, answers[idx]? = some a ∧ (answers.drop idx).headD default = a ∧
        (answers.map List.ofFn).getD idx [] = List.ofFn a := by
    have ha : answers[idx]? = some answers[idx] := List.getElem?_eq_getElem hidx
    exact ⟨answers[idx], ha, by rw [List.headD_eq_head?_getD, List.head?_drop, ha]; rfl,
      by rw [List.getD_eq_getElem?_getD, List.getElem?_map, ha]; rfl⟩
  set sig := decodeWordProxySig.decode sigWord
  set ptW := proxyHwPoint (sig.warrant, F.encode d uP, sig.commitK)
  set ptM := proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR)
  simp only [proxyForkFinish, forkLookupChallenge, typedProxyFinish, forkNativeState,
    find?_forkNativeTable, lookup_instBEqOfDecidableEq_eq]
  cases hluW : st.table.lookup ptW with
  | some eW =>
    obtain ⟨cW, pW⟩ := eW
    cases hluM : st.table.lookup ptM with
    | some eM =>
      obtain ⟨cM, pM⟩ := eM
      simp only [Option.map_some, Option.elim_some, forkNativeEntry, pure_bind,
        OracleComp.runWithAnswers_pure, List.append_nil, proxyForkOutWords, ← hcount,
        List.length_map, forkPositionTag, forkIndexCode_validIndex_option]
      rcases pW with _ | jW <;> rcases pM with _ | jM <;> simp only [ite_self] <;> rfl
    | none =>
      obtain ⟨aM, _, hdropM, hgetM⟩ := hgetAt st.count (by omega)
      simp only [Option.map_some, Option.elim_some, Option.map_none, Option.elim_none,
        forkNativeEntry, pure_bind, OracleComp.runWithAnswers_bind,
        OracleComp.runWithAnswers_map_query, OracleComp.runWithAnswers_pure, List.append_nil,
        ← hcount, hdropM, hgetM, proxyForkOutWords, List.length_append, List.length_singleton,
        List.length_map, forkPositionTag, forkIndexCode_validIndex_option]
      rcases pW with _ | jW <;> simp only [ite_self]
  | none =>
    obtain ⟨aW, _, hdropW, hgetW⟩ := hgetAt st.count (by omega)
    cases hluM : st.table.lookup ptM with
    | some eM =>
      obtain ⟨cM, pM⟩ := eM
      simp only [Option.map_none, Option.elim_none, Option.map_some, Option.elim_some,
        forkNativeEntry, pure_bind, OracleComp.runWithAnswers_bind,
        OracleComp.runWithAnswers_map_query, OracleComp.runWithAnswers_pure, List.append_nil,
        ← hcount, hdropW, hgetW, List.length_append, List.length_singleton, List.length_map,
        proxyForkOutWords, forkPositionTag, forkIndexCode_validIndex_option]
      rcases pM with _ | jM <;> simp only [ite_self]
    | none =>
      obtain ⟨aM, _, hdropM, hgetM⟩ := hgetAt (st.count + 1) hlt
      simp only [Option.map_none, Option.elim_none, forkNativeEntry, OracleComp.runWithAnswers_bind,
        OracleComp.runWithAnswers_map_query, OracleComp.runWithAnswers_pure, List.append_nil,
        List.length_singleton, List.drop_drop, ← hcount, hdropW, hgetW, hdropM, hgetM,
        List.length_append, List.length_map, Nat.add_assoc, proxyForkOutWords, forkPositionTag,
        forkIndexCode_validIndex_option]

end Agreement

/-- **Exact agreement of one native pass with the typed forking program** on canonical keys, at
least `B` transcripts, and `B + 2` answers (where `B = savedCoinBudget c e keyC keyD n`). -/
theorem eval_proxyForkPass {m k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (uO uP : F.Carrier d) (xP : ZMod (F.order d)) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 2) → BitString m) (default : BitString m) :
    let keysWord := encProxyWarrantKeys
      ⟨F.encode d uO, F.encode d uP, F.toPrimeOrderGroupFamily.encScalar d xP⟩
    ProbComp.eval (F.proxyForkPass machine c e keyC keyD d
        ⟨n, keysWord, coins, ⟨trs.map transcriptWords, (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (proxyForkOutWords (savedCoinBudget c e keyC keyD n + 2)
        (OracleComp.runWithAnswers default
          (F.typedProxyProgram d m (F.proxyWarrantDecodedForger d
            (savedCoinForger machine (encBitString m) c e keyC keyD n))
            (uO, uP, xP) coins trs) (List.ofFn answers))) := by
  intro keysWord
  have hdec : decodeProxyWarrantKeys.decode keysWord =
      ⟨F.encode d uO, F.encode d uP, F.toPrimeOrderGroupFamily.encScalar d xP⟩ :=
    decodeProxyWarrantKeys.decode_enc _
  have hR := isQueryBounded_savedWordReplay machine
    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    (fun _ _ => OracleComp.IsCostBounded.query _) c e keyC keyD n keysWord coins
  have hstepEq : wordTypedRawStep (ForkingReduction.handler (proxySigner m (F.encode d uP))) id =
      fun req => interpret (ForkingReduction.handler (proxySigner m (F.encode d uP)))
        (wordQuery (encBitString m) req.1 req.2) := by
    funext ⟨op, word⟩
    cases op with
    | false => simp only [wordTypedRawStep_false, wordQuery, interp_norm, id_map]
    | true =>
      simp only [wordTypedRawStep_true, wordQuery, interp_norm]
      rfl
  have hpass := eval_forkPass_gen forkNativeState ForkingReduction.State.samples
    ForkingReduction.State.count trs ⟨[], [], 0, trs⟩ ⟨[], [], 0, 0⟩ rfl rfl rfl htrs
    ((interpret (ForkingReduction.handler (proxySigner m (F.encode d uP)))
        ((F.proxyWarrantDecodedForger d
          (savedCoinForger machine (encBitString m) c e keyC keyD n)).forge (uO, uP, xP)
          coins)).run ⟨[], [], 0, trs⟩)
    (F.typedProxyFinish d uO uP m) id
    (wordForkStep ((List.ofFn answers).map List.ofFn) (trs.map transcriptWords) ([], [], [])
      (proxySignFrom (F.encode d uP)))
    (wordTypedRawStep (ForkingReduction.handler (proxySigner m (F.encode d uP))) id)
    (F.proxyForkFinish d (F.encode d uO) (F.encode d uP) ((List.ofFn answers).map List.ofFn))
    (proxyForkOutWords (savedCoinBudget c e keyC keyD n + 2))
    (List.ofFn answers) (List.length_ofFn.symm ▸ Nat.le_add_right _ 2) default
    (savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
      c e keyC keyD (n, keysWord, coins))
    hR
    (wordForkStep_nativeState (proxySigner m (F.encode d uP)) id transcriptWords ([], [], [])
      (proxySignFrom (F.encode d uP)) trs
      (fun ⟨t, ch, z⟩ _ word => ⟨encWordDelegation ⟨word, t, z⟩,
        proxyHwPoint (word, F.encode d uP, t), ch, rfl, rfl⟩)
      (List.ofFn answers) default)
    (by
      simp only [proxyWarrantDecodedForger, savedCoinForger, Prod.map_id, id_map, hstepEq]
      rw [savedWordReplay_eq_interpret, interpret_interpret])
    (fun ⟨msg, sig⟩ st used queries hcount hlen => by
      have hlt : st.count + 1 < (List.ofFn answers).length := by
        rw [List.length_ofFn]
        omega
      simpa only [List.length_ofFn, id] using
        F.proxyForkFinish_nativeState d uO uP (List.ofFn answers) default msg sig st used queries
          hcount hlt)
  simpa only [proxyForkPass, wordForkRun, hdec, interpret_sumHandler_savedWordReplay,
    forkNativeHandler, typedProxyProgram] using hpass

/-! ### Query bounds, extraction invariants, and statistical bridge for `typedProxyProgram` -/

/-- `typedProxyProgram` makes at most `Qro + 2` hash queries when `A` makes at most `Qro`. -/
theorem isQueryBounded_typedProxyProgram (d : F.Desc) (m : ℕ)
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool)) :
    (F.typedProxyProgram d m A keys coins samples).IsQueryBounded (Qro + 2) := by
  have hhandler : ∀ (q : List Bool ⊕ List Bool) (st : TypedProxyState m),
      IsCostBounded (fun _ : List Bool => 1)
        ((ForkingReduction.handler (proxySigner m (F.encode d keys.2.1)) q).run st)
        (hashCost q) := by
    intro q st
    cases q with
    | inl w =>
      simp only [ForkingReduction.handler, StateT.run, proxySigner, hashCost]
      exact IsCostBounded.pure _ 0
    | inr x =>
      cases hl : st.table.lookup x <;>
        simp only [ForkingReduction.handler, StateT.run, lookup_instBEqOfDecidableEq_eq, hl,
          hashCost]
      · exact (IsCostBounded.liftBind x _ 0 fun _ => .pure _ 0).mono (by omega)
      · exact IsCostBounded.pure _ 1
  suffices hfin : ∀ p : (List Bool × List Bool) × TypedProxyState m,
      (F.typedProxyFinish d keys.1 keys.2.1 m p).IsQueryBounded 2 by
    exact ((hA keys coins).2.run_interpret hhandler ⟨[], [], 0, samples⟩).bind hfin
  rintro ⟨⟨msg, sigWord⟩, st⟩
  dsimp only [typedProxyFinish]
  split
  · simp only [pure_bind]
    split
    · exact (IsCostBounded.pure _ 0).mono (by decide)
    · exact (IsCostBounded.bind
        ((IsCostBounded.liftBind _ _ 0 fun _ => .pure _ 0).mono (by decide) :
          IsQueryBounded _ 1)
        fun _ => .pure _ 0).mono (by decide)
  · refine (IsCostBounded.bind (m := 1)
      ((IsCostBounded.liftBind _ _ 0 fun _ => .pure _ 0).mono (by decide) :
        IsQueryBounded _ 1) ?_).mono (by decide)
    rintro ⟨cW, posW, count₁⟩
    dsimp only
    split
    · exact (IsCostBounded.pure _ 0).mono (by decide)
    · exact (IsCostBounded.bind
        ((IsCostBounded.liftBind _ _ 0 fun _ => .pure _ 0).mono (by decide) :
          IsQueryBounded _ 1)
        fun _ => .pure _ 0).mono (by decide)

private def ProxyConsistent {m : ℕ} (default : BitString m) (answers : List (BitString m))
    (pkP : List Bool) (st : TypedProxyState m) (queries : List (List Bool)) : Prop :=
  st.count = queries.length ∧
    (∀ x c i, (x, c, some i) ∈ st.table →
      queries[i]? = some x ∧ answers.getD i default = c) ∧
    ∀ x c, (x, c, none) ∈ st.table →
      ∃ t : List Bool × List Bool, x = proxyHwPoint (t.1, pkP, t.2) ∧ t.1 ∈ st.log

private theorem proxyConsistent_step {m : ℕ} (default : BitString m) (answers : List (BitString m))
    (pkP : List Bool) (q : List Bool ⊕ List Bool) (st : TypedProxyState m)
    (queries : List (List Bool)) (h : ProxyConsistent default answers pkP st queries) :
    ProxyConsistent default answers pkP
      (runWithAnswers default ((ForkingReduction.handler (proxySigner m pkP) q).run st)
        (answers.drop queries.length)).1.2
      (queries ++ (runWithAnswers default
        ((ForkingReduction.handler (proxySigner m pkP) q).run st)
        (answers.drop queries.length)).2) := by
  obtain ⟨hcount, hpos, hprog⟩ := h
  cases q with
  | inl w =>
    simp only [ForkingReduction.handler, StateT.run, runWithAnswers_pure, List.append_nil,
      proxySigner, ForkingReduction.State.record]
    refine ⟨hcount, fun x' c' i hx => hpos x' c' i (by simpa using hx), fun x' c' hx => ?_⟩
    simp only [List.mem_cons, Prod.mk.injEq] at hx
    rcases hx with ⟨rfl, rfl, -⟩ | hx
    · exact ⟨(w, (st.samples.headD (proxySigner m pkP).fallback).1), rfl, List.mem_cons_self⟩
    · obtain ⟨t, rfl, ht⟩ := hprog x' c' hx
      exact ⟨t, rfl, List.mem_cons_of_mem _ ht⟩
  | inr x =>
    simp only [ForkingReduction.handler, StateT.run, lookup_instBEqOfDecidableEq_eq]
    cases hl : st.table.lookup x with
    | some e =>
      simp only [runWithAnswers_pure, List.append_nil]
      exact ⟨hcount, hpos, hprog⟩
    | none =>
      simp only [runWithAnswers_map_query]
      refine ⟨by simp [hcount], fun x' c i hx => ?_, fun x' c hx => hprog x' c (by simpa using hx)⟩
      simp only [List.mem_cons, Prod.mk.injEq, Option.some.injEq] at hx
      rcases hx with ⟨rfl, rfl, rfl⟩ | hx
      · rw [hcount, List.getElem?_concat_length, List.getD_eq_getElem?_getD,
          List.headD_eq_head?_getD, List.head?_drop]
        exact ⟨rfl, rfl⟩
      · obtain ⟨hq, hc⟩ := hpos x' c i hx
        exact ⟨by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hq).1, hq], hc⟩

/-- Whenever `typedProxyProgram` outputs `won = true` on any answer list, both query indices
`posW` and `posM` are defined, distinct, in-bounds of the query list, and record the exact
`proxyHwPoint` and `proxyHmPoint` queries with matching challenges and passing verification. -/
private theorem typedProxyFinish_not_log {d : F.Desc} {m : ℕ} (default : BitString m)
    (uO uP : F.Carrier d) (msg sigWord : List Bool) (st : TypedProxyState m)
    (rem : List (BitString m)) {out : ProxyOutcome m}
    (hout : (runWithAnswers default (F.typedProxyFinish d uO uP m ((msg, sigWord), st)) rem).1 =
      out) (hwon : out.won = true) :
    ¬st.log.contains (decodeWordProxySig.decode sigWord).warrant := by
  dsimp only [typedProxyFinish] at hout
  rcases hlW : st.table.lookup (proxyHwPoint ((decodeWordProxySig.decode sigWord).warrant,
      F.encode d uP, (decodeWordProxySig.decode sigWord).commitK)) with _ | ⟨cW, pW⟩ <;>
    rcases hlM : st.table.lookup (proxyHmPoint ((decodeWordProxySig.decode sigWord).warrant,
      (decodeWordProxySig.decode sigWord).commitK, msg,
      (decodeWordProxySig.decode sigWord).sigR)) with _ | ⟨cM, pM⟩ <;>
    simp only [hlW, hlM, pure_bind, runWithAnswers_bind, runWithAnswers_map_query,
      runWithAnswers_pure] at hout <;>
    (subst hout; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hwon;
      exact Bool.eq_false_iff.mp hwon.2)

private theorem typedProxyFinish_resolve_queries (d : F.Desc) {m : ℕ} (default : BitString m)
    (answers : List (BitString m)) (qs₀ : List (List Bool)) (st : TypedProxyState m)
    (msg sigWord : List Bool) (uP : F.Carrier d)
    (hfresh : ¬st.log.contains (decodeWordProxySig.decode sigWord).warrant)
    (hpos : ∀ x c i, (x, c, some i) ∈ st.table → qs₀[i]? = some x ∧ answers.getD i default = c)
    (hprog : ∀ x c, (x, c, none) ∈ st.table →
      ∃ t : List Bool × List Bool, x = proxyHwPoint (t.1, F.encode d uP, t.2) ∧ t.1 ∈ st.log) :
    let sig := decodeWordProxySig.decode sigWord
    (∀ cW pW, st.table.lookup (proxyHwPoint (sig.warrant, F.encode d uP, sig.commitK)) =
        some (cW, pW) →
      ∃ iW, pW = some iW ∧
        qs₀[iW]? = some (proxyHwPoint (sig.warrant, F.encode d uP, sig.commitK)) ∧
        answers.getD iW default = cW) ∧
    (∀ cM pM, st.table.lookup (proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR)) =
        some (cM, pM) →
      ∃ iM, pM = some iM ∧
        qs₀[iM]? = some (proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR)) ∧
        answers.getD iM default = cM) := by
  have hmem_of_lu {p : List Bool} {e} (hl : st.table.lookup p = some e) : (p, e) ∈ st.table := by
    obtain ⟨_, _, htable, -⟩ := List.lookup_eq_some_iff.mp hl
    exact htable ▸ List.mem_append_right _ List.mem_cons_self
  refine ⟨fun cW pW hlW => ?_, fun cM pM hlM => ?_⟩
  · cases pW with
    | none =>
      obtain ⟨t, ht, hlog⟩ := hprog _ _ (hmem_of_lu hlW)
      have hweq : (decodeWordProxySig.decode sigWord).warrant = t.1 :=
        (Prod.mk.inj (proxyHwPoint.injective ht)).1
      exact absurd (by simp [hweq ▸ hlog]) hfresh
    | some iW => exact ⟨iW, rfl, hpos _ _ _ (hmem_of_lu hlW)⟩
  · cases pM with
    | none =>
      obtain ⟨t, ht, _⟩ := hprog _ _ (hmem_of_lu hlM)
      exact absurd ht.symm (proxyHwPoint_ne_proxyHmPoint _ _)
    | some iM => exact ⟨iM, rfl, hpos _ _ _ (hmem_of_lu hlM)⟩

private theorem resolve_proxy_finish_step {m : ℕ} (default : BitString m)
    (answers : List (BitString m)) (qs : List (List Bool)) (pt : List Bool)
    (lu : Option (BitString m × Option ℕ))
    (hres : ∀ c p, lu = some (c, p) →
      ∃ i, p = some i ∧ qs[i]? = some pt ∧ answers.getD i default = c) :
    let prog : OracleComp (fun _ : List Bool => BitString m) (BitString m × Option ℕ × ℕ) :=
      lu.elim ((fun c => (c, some qs.length, qs.length + 1)) <$> OracleComp.query pt)
        fun entry => pure (entry.1, entry.2, qs.length)
    let r := runWithAnswers default prog (answers.drop qs.length)
    ∃ i, r.1.2.1 = some i ∧ i < (qs ++ r.2).length ∧ (qs ++ r.2)[i]? = some pt ∧
      answers.getD i default = r.1.1 ∧ r.1.2.2 = (qs ++ r.2).length := by
  cases lu with
  | none =>
    refine ⟨qs.length, rfl, by simp, ?_, ?_, by simp⟩
    · simp [runWithAnswers_map_query]
    · simp [runWithAnswers_map_query, List.getD_eq_getElem?_getD,
        List.headD_eq_head?_getD, List.head?_drop]
  | some entry =>
    obtain ⟨c, p⟩ := entry
    obtain ⟨i, rfl, hq, hc⟩ := hres c p rfl
    refine ⟨i, rfl, by simpa [runWithAnswers_pure] using (List.getElem?_eq_some_iff.mp hq).1,
      by simpa [runWithAnswers_pure] using hq, by simpa [runWithAnswers_pure] using hc,
      by simp [runWithAnswers_pure]⟩

private theorem typedProxyFinish_extract (d : F.Desc) {m : ℕ} (default : BitString m)
    (answers : List (BitString m)) (qs₀ : List (List Bool)) (st : TypedProxyState m)
    (msg sigWord : List Bool) (uO uP : F.Carrier d)
    {out : ProxyOutcome m} {qs : List (List Bool)}
    (hcount : st.count = qs₀.length)
    (hfresh : ¬st.log.contains (decodeWordProxySig.decode sigWord).warrant)
    (hpos : ∀ x c i, (x, c, some i) ∈ st.table → qs₀[i]? = some x ∧ answers.getD i default = c)
    (hprog : ∀ x c, (x, c, none) ∈ st.table →
      ∃ t : List Bool × List Bool, x = proxyHwPoint (t.1, F.encode d uP, t.2) ∧ t.1 ∈ st.log)
    (hout : ((runWithAnswers default (F.typedProxyFinish d uO uP m ((msg, sigWord), st))
        (answers.drop qs₀.length)).1,
      qs₀ ++ (runWithAnswers default (F.typedProxyFinish d uO uP m ((msg, sigWord), st))
        (answers.drop qs₀.length)).2) = (out, qs))
    (hwon : out.won = true) :
    ∃ iW iM : ℕ, out.posW = some iW ∧ out.posM = some iM ∧ iW ≠ iM ∧
      iW < qs.length ∧ iM < qs.length ∧
      qs[iW]? = some (proxyHwPoint (out.warrant, F.encode d uP, out.commitK)) ∧
      qs[iM]? = some (proxyHmPoint (out.warrant, out.commitK, out.msg, out.sigR)) ∧
      answers.getD iW default = out.chalW ∧ answers.getD iM default = out.chalM ∧
      F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
        ⟨out.warrant, out.commitK, out.sigR, out.sigS⟩,
        List.ofFn out.chalW, List.ofFn out.chalM) = true := by
  obtain ⟨hresolveW, hresolveM⟩ :=
    F.typedProxyFinish_resolve_queries d default answers qs₀ st msg sigWord uP hfresh hpos hprog
  set sig := decodeWordProxySig.decode sigWord
  set ptW := proxyHwPoint (sig.warrant, F.encode d uP, sig.commitK)
  set ptM := proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR)
  set mkOut : BitString m → Option ℕ → BitString m → Option ℕ → ProxyOutcome m :=
    fun cW pW eM pM => ⟨F.proxyVerifyWord (d, F.encode d uO, F.encode d uP, sig,
      List.ofFn cW, List.ofFn eM) && !st.log.contains sig.warrant,
      pW, pM, sig.warrant, msg, sig.commitK, cW, sig.sigR, eM, sig.sigS⟩
  set pW : OracleComp (fun _ : List Bool => BitString m) (BitString m × Option ℕ × ℕ) :=
    (st.table.lookup ptW).elim
      ((fun c => (c, some qs₀.length, qs₀.length + 1)) <$> OracleComp.query ptW)
      fun e => pure (e.1, e.2, qs₀.length)
  set pM : ℕ → OracleComp (fun _ : List Bool => BitString m) (BitString m × Option ℕ × ℕ) :=
    fun c₁ => (st.table.lookup ptM).elim
      ((fun c => (c, some c₁, c₁ + 1)) <$> OracleComp.query ptM)
      fun e => pure (e.1, e.2, c₁)
  have hfin : F.typedProxyFinish d uO uP m ((msg, sigWord), st) =
      pW >>= fun w => pM w.2.2 >>= fun m' => pure (mkOut w.1 w.2.1 m'.1 m'.2.1) := by
    simp only [typedProxyFinish, hcount, pW, pM, mkOut]
    cases st.table.lookup ptW <;> cases st.table.lookup ptM <;> simp [Option.elim, sig, ptW, ptM]
  rw [hfin, runWithAnswers_bind] at hout
  set rW := runWithAnswers default pW (answers.drop qs₀.length)
  obtain ⟨iW, hposW, hiWlt, hqW, hcW, hcnt₁⟩ :=
    resolve_proxy_finish_step default answers qs₀ ptW (st.table.lookup ptW) hresolveW
  set qs₁ := qs₀ ++ rW.2
  have hresM₁ : ∀ c p, st.table.lookup ptM = some (c, p) →
      ∃ i, p = some i ∧ qs₁[i]? = some ptM ∧ answers.getD i default = c := by
    intro c p hlM
    obtain ⟨i, rfl, hq, hc⟩ := hresolveM c p hlM
    exact ⟨i, rfl, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hq).1, hq], hc⟩
  set rM := runWithAnswers default (pM qs₁.length) (answers.drop qs₁.length)
  obtain ⟨iM, hposM, hiMlt, hqM, hcM, -⟩ :=
    resolve_proxy_finish_step default answers qs₁ ptM (st.table.lookup ptM) hresM₁
  rw [List.drop_drop, ← List.length_append, hcnt₁, runWithAnswers_bind, runWithAnswers_pure,
    List.append_nil, ← List.append_assoc, Prod.mk.injEq] at hout
  obtain ⟨rfl, rfl⟩ := hout
  simp only [mkOut, Bool.and_eq_true] at hwon
  have hqW' : (qs₁ ++ rM.2)[iW]? = some ptW := by
    rw [List.getElem?_append_left hiWlt, hqW]
  have hne : iW ≠ iM := fun h => by
    subst h
    exact proxyHwPoint_ne_proxyHmPoint _ _ (Option.some.inj (hqW'.symm.trans hqM))
  exact ⟨iW, iM, hposW, hposM, hne,
    hiWlt.trans_le (by simp [qs₁]),
    hiMlt, hqW', hqM, hcW, hcM, hwon.1⟩

/-- Query-index extraction invariant for `typedProxyProgram` on any fixed answer list. -/
theorem runWithAnswers_typedProxyProgram (d : F.Desc) {m : ℕ} (default : BitString m)
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    (keys : F.Carrier d × F.Carrier d × ZMod (F.order d)) (coins : A.Coins)
    (samples : List (List Bool × BitString m × List Bool)) (answers : List (BitString m))
    {out : ProxyOutcome m} {qs : List (List Bool)}
    (hout : runWithAnswers default (F.typedProxyProgram d m A keys coins samples) answers =
      (out, qs)) (hwon : out.won = true) :
    let (uO, uP, _) := keys
    ∃ iW iM : ℕ, out.posW = some iW ∧ out.posM = some iM ∧ iW ≠ iM ∧
      iW < qs.length ∧ iM < qs.length ∧
      qs[iW]? = some (proxyHwPoint (out.warrant, F.encode d uP, out.commitK)) ∧
      qs[iM]? = some (proxyHmPoint (out.warrant, out.commitK, out.msg, out.sigR)) ∧
      answers.getD iW default = out.chalW ∧
      answers.getD iM default = out.chalM ∧
      F.proxyVerifyWord (d, F.encode d uO, F.encode d uP,
        ⟨out.warrant, out.commitK, out.sigR, out.sigS⟩,
        List.ofFn out.chalW, List.ofFn out.chalM) = true := by
  have hinv := runWithAnswers_run_interpret_invariant default
    (ForkingReduction.handler (proxySigner m (F.encode d keys.2.1))) answers
    (ProxyConsistent default answers (F.encode d keys.2.1))
    (proxyConsistent_step default answers (F.encode d keys.2.1))
    (A.forge keys coins) ⟨[], [], 0, samples⟩ [] ⟨rfl, by simp, by simp⟩
  simp only [List.length_nil, List.drop_zero, List.nil_append] at hinv
  rw [typedProxyProgram, runWithAnswers_bind] at hout
  generalize hr : runWithAnswers default
    ((interpret (ForkingReduction.handler (proxySigner m (F.encode d keys.2.1)))
      (A.forge keys coins)).run ⟨[], [], 0, samples⟩) answers = r at hinv hout
  obtain ⟨⟨⟨msg, sigWord⟩, st⟩, qs₀⟩ := r
  dsimp only at hinv
  obtain ⟨hcount, hpos, hprog⟩ := hinv
  dsimp only [runWithAnswersState, runWithAnswersOutput] at hcount hpos hprog
  have hfresh := F.typedProxyFinish_not_log default keys.1 keys.2.1 msg sigWord st _
    (show (runWithAnswers default (F.typedProxyFinish d keys.1 keys.2.1 m
      ((msg, sigWord), st)) (answers.drop qs₀.length)).1 = out from congrArg Prod.fst hout)
    hwon
  exact F.typedProxyFinish_extract d default answers qs₀ st msg sigWord keys.1 keys.2.1
    hcount hfresh hpos hprog hout hwon

private noncomputable def proxyLazyHandler (d : F.Desc) (m : ℕ) (xO : ZMod (F.order d))
    (pkP : List Bool) :=
  RandomOracle.lazyProgramHandler (Reply := fun _ : List Bool => List Bool)
    (PMF.uniformOfFintype (BitString m)) (fun _ => true) (fun _ h _ => Bool.noConfusion h)
    (fun _ => (PMF.uniformOfFintype (ZMod (F.order d))).map fun k =>
      (F.encode d (k • F.generator d), k))
    (fun w ts => proxyHwPoint (w, pkP, ts.1))
    (fun w ts c signed =>
      (encWordDelegation ⟨w, ts.1,
        F.toPrimeOrderGroupFamily.encScalar d
          (ts.2 + (ofBits (List.ofFn c) : ZMod (F.order d)) * xO)⟩,
        w :: signed))

private noncomputable def proxyOverwriteHandler (d : F.Desc) (m : ℕ) (xO : ZMod (F.order d))
    (pkP : List Bool) :=
  RandomOracle.overwriteProgramHandler (Reply := fun _ : List Bool => List Bool)
    (PMF.uniformOfFintype (BitString m)) (fun _ => true) (fun _ h _ => Bool.noConfusion h)
    (fun _ => (PMF.uniformOfFintype (ZMod (F.order d))).map fun k =>
      (F.encode d (k • F.generator d), k))
    (fun w ts => proxyHwPoint (w, pkP, ts.1))
    (fun w ts c signed =>
      (encWordDelegation ⟨w, ts.1,
        F.toPrimeOrderGroupFamily.encScalar d
          (ts.2 + (ofBits (List.ofFn c) : ZMod (F.order d)) * xO)⟩,
        w :: signed))

private theorem handler_proxyWarrantWord_eq_lazyHandler (d : F.Desc) (m : ℕ)
    (xO : ZMod (F.order d)) (uP : F.Carrier d) :
    handler (F.proxyWarrantWordROMScheme d m) (xO, uP) =
      proxyLazyHandler F d m xO (F.encode d uP) := by
  funext q ⟨cache, signed⟩
  cases q with
  | inl w =>
    simp only [pmf_norm, handler, proxyWarrantWordROMScheme, proxyLazyHandler,
      RandomOracle.lazyProgramHandler, ↓reduceDIte]
    simp only [interpret_map, interpret_query]
    simp only [oracle, memoize_instBEq_eq, StateT.run, StateT.map, Functor.map,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
  | inr pt =>
    simp only [pmf_norm, handler, proxyLazyHandler, RandomOracle.lazyProgramHandler, oracle,
      memoize_instBEq_eq]
    rw [← PMF.bind_pure_comp]
    rfl

private theorem proxyOverwriteHandler_eq_gameHandler (d : F.Desc) {m : ℕ}
    (xO : ZMod (F.order d)) (uP : F.Carrier d) :
    proxyOverwriteHandler F d m xO (F.encode d uP) =
      fun q st => (simulateConversation (F.schnorrWordSimulate d) (xO • F.generator d)).bind
        fun v => ForkingReduction.gameHandler (proxySigner m (F.encode d uP)) v q st := by
  funext q ⟨cache, signed⟩
  cases q with
  | inl w =>
    simp only [pmf_norm, proxyOverwriteHandler, RandomOracle.overwriteProgramHandler, ↓reduceDIte,
      ForkingReduction.gameHandler, proxySigner, ForkingReduction.recordGame, simulateConversation,
      (F.toPrimeOrderGroupFamily.schnorrWordSigma_specialHVZK d m).transcript_eq xO
        (xO • F.generator d) rfl,
      SigmaProtocol.transcript, schnorrWordSigma]
    pmf_swap
  | inr pt =>
    simp only [proxyOverwriteHandler, RandomOracle.overwriteProgramHandler,
      ForkingReduction.gameHandler, PMF.bind_const, oracle, memoize_instBEq_eq]

private noncomputable def proxyWordVerifyFinish (d : F.Desc) (uO uP : F.Carrier d) (m : ℕ)
    (cand : (List Bool × List Bool) × (List (List Bool × BitString m) × List (List Bool))) :
    PMF Bool :=
  ((interpret (oracle (BitString m)) (do
    let sig := decodeWordProxySig.decode cand.1.2
    let cW ← OracleComp.query (proxyHwPoint (sig.warrant, F.encode d uP, sig.commitK))
    let eM ← OracleComp.query (proxyHmPoint (sig.warrant, sig.commitK, cand.1.1, sig.sigR))
    return F.proxyVerifyWord (d, F.encode d uO, F.encode d uP, sig,
      List.ofFn cW, List.ofFn eM))).run cand.2.1).map fun r =>
    r.1 && !cand.2.2.contains (decodeWordProxySig.decode cand.1.2).warrant

private theorem lookup_map_snd_fst {α β γ : Type} [BEq α]
    {t : List (α × β × γ)} {k : α} {v : Option (β × γ)} (h : t.lookup k = v) :
    (t.map fun e => (e.1, e.2.1)).lookup k = v.map Prod.fst := by
  rw [List.lookup_map_snd, h]

private theorem interp_typedProxyFinish_none (d : F.Desc) (uO uP : F.Carrier d) (m : ℕ)
    (msg sigWord : List Bool) (st : TypedProxyState m) (k : ℕ)
    (hlW : st.table.lookup (proxyHwPoint ((decodeWordProxySig.decode sigWord).warrant,
      F.encode d uP, (decodeWordProxySig.decode sigWord).commitK)) = none) :
    ((interpret countingUniform (F.typedProxyFinish d uO uP m ((msg, sigWord), st))).run k).map
        (fun x => x.1.won) =
      ((interpret (oracle (BitString m)) (do
          let sig := decodeWordProxySig.decode sigWord
          let cW ← OracleComp.query (proxyHwPoint (sig.warrant, F.encode d uP, sig.commitK))
          let eM ← OracleComp.query (proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR))
          return F.proxyVerifyWord (d, F.encode d uO, F.encode d uP, sig,
            List.ofFn cW, List.ofFn eM))).run
        (st.table.map fun e => (e.1, e.2.1))).map
          fun r => r.1 && !st.log.contains (decodeWordProxySig.decode sigWord).warrant := by
  dsimp only [typedProxyFinish]
  have hpt' : proxyHmPoint ((decodeWordProxySig.decode sigWord).warrant,
      (decodeWordProxySig.decode sigWord).commitK, msg, (decodeWordProxySig.decode sigWord).sigR) ≠
      proxyHwPoint ((decodeWordProxySig.decode sigWord).warrant, F.encode d uP,
        (decodeWordProxySig.decode sigWord).commitK) :=
    (proxyHwPoint_ne_proxyHmPoint _ _).symm
  have hcw := lookup_map_snd_fst hlW
  cases hlM : st.table.lookup (proxyHmPoint ((decodeWordProxySig.decode sigWord).warrant,
      (decodeWordProxySig.decode sigWord).commitK, msg, (decodeWordProxySig.decode sigWord).sigR))
  · have hcm : ∀ c : BitString m,
        ((proxyHwPoint ((decodeWordProxySig.decode sigWord).warrant, F.encode d uP,
          (decodeWordProxySig.decode sigWord).commitK), c) ::
          st.table.map fun e => (e.1, e.2.1)).lookup
            (proxyHmPoint ((decodeWordProxySig.decode sigWord).warrant,
              (decodeWordProxySig.decode sigWord).commitK, msg,
              (decodeWordProxySig.decode sigWord).sigR)) = none := fun c => by
      simp [List.lookup_cons, beq_false_of_ne hpt', List.lookup_map_snd, hlM]
    simp only [hlW, interp_norm]
    simp only [StateT.run, oracle, memoize_instBEq_eq, memoize_of_none _ _ _ hcw,
      memoize_of_none _ _ _ (hcm _), Functor.map, OracleComp.countingUniform,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, ← PMF.bind_pure_comp,
      PMF.pure_bind, Function.comp_def, pmf_norm]
  · rename_i eM
    have hcm : ∀ c : BitString m,
        ((proxyHwPoint ((decodeWordProxySig.decode sigWord).warrant, F.encode d uP,
          (decodeWordProxySig.decode sigWord).commitK), c) ::
          st.table.map fun e => (e.1, e.2.1)).lookup
            (proxyHmPoint ((decodeWordProxySig.decode sigWord).warrant,
              (decodeWordProxySig.decode sigWord).commitK, msg,
              (decodeWordProxySig.decode sigWord).sigR)) = some eM.1 := fun c => by
      simp [List.lookup_cons, beq_false_of_ne hpt', List.lookup_map_snd, hlM]
    simp only [hlW, interp_norm]
    simp only [StateT.run, oracle, memoize_instBEq_eq, memoize_of_none _ _ _ hcw,
      memoize_of_some _ _ _ _ (hcm _), Functor.map, OracleComp.countingUniform,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, ← PMF.bind_pure_comp,
      PMF.pure_bind, Function.comp_def, pmf_norm]

private theorem interp_typedProxyFinish_some (d : F.Desc) (uO uP : F.Carrier d) (m : ℕ)
    (msg sigWord : List Bool) (st : TypedProxyState m) (k : ℕ) {eW : BitString m × Option ℕ}
    (hlW : st.table.lookup (proxyHwPoint ((decodeWordProxySig.decode sigWord).warrant,
      F.encode d uP, (decodeWordProxySig.decode sigWord).commitK)) = some eW) :
    ((interpret countingUniform (F.typedProxyFinish d uO uP m ((msg, sigWord), st))).run k).map
        (fun x => x.1.won) =
      ((interpret (oracle (BitString m)) (do
          let sig := decodeWordProxySig.decode sigWord
          let cW ← OracleComp.query (proxyHwPoint (sig.warrant, F.encode d uP, sig.commitK))
          let eM ← OracleComp.query (proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR))
          return F.proxyVerifyWord (d, F.encode d uO, F.encode d uP, sig,
            List.ofFn cW, List.ofFn eM))).run
        (st.table.map fun e => (e.1, e.2.1))).map
          fun r => r.1 && !st.log.contains (decodeWordProxySig.decode sigWord).warrant := by
  dsimp only [typedProxyFinish]
  have hcw := lookup_map_snd_fst hlW
  cases hlM : st.table.lookup (proxyHmPoint ((decodeWordProxySig.decode sigWord).warrant,
      (decodeWordProxySig.decode sigWord).commitK, msg, (decodeWordProxySig.decode sigWord).sigR))
  · have hcm := lookup_map_snd_fst hlM
    simp only [hlW, Option.map_none] at hcw hcm ⊢
    simp only [interp_norm]
    simp only [StateT.run, oracle, memoize_instBEq_eq, memoize_of_some _ _ _ _ hcw,
      memoize_of_none _ _ _ hcm, Functor.map, OracleComp.countingUniform,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, ← PMF.bind_pure_comp,
      PMF.pure_bind, Function.comp_def, pmf_norm]
  · rename_i eM
    have hcm := lookup_map_snd_fst hlM
    simp only [hlW, Option.map_some] at hcw hcm ⊢
    simp only [interp_norm]
    simp only [StateT.run, oracle, memoize_instBEq_eq, memoize_of_some _ _ _ _ hcw,
      memoize_of_some _ _ _ _ hcm, Pure.pure, pmf_norm]

private theorem interp_typedProxyFinish (d : F.Desc) (uO uP : F.Carrier d) (m : ℕ)
    (msg sigWord : List Bool) (st : TypedProxyState m) (k : ℕ) :
    ((interpret countingUniform (F.typedProxyFinish d uO uP m ((msg, sigWord), st))).run k).map
        (fun x => x.1.won) =
      ((interpret (oracle (BitString m)) (do
          let sig := decodeWordProxySig.decode sigWord
          let cW ← OracleComp.query (proxyHwPoint (sig.warrant, F.encode d uP, sig.commitK))
          let eM ← OracleComp.query (proxyHmPoint (sig.warrant, sig.commitK, msg, sig.sigR))
          return F.proxyVerifyWord (d, F.encode d uO, F.encode d uP, sig,
            List.ofFn cW, List.ofFn eM))).run
        (st.table.map fun e => (e.1, e.2.1))).map
          fun r => r.1 && !st.log.contains (decodeWordProxySig.decode sigWord).warrant := by
  cases hlW : st.table.lookup (proxyHwPoint ((decodeWordProxySig.decode sigWord).warrant,
      F.encode d uP, (decodeWordProxySig.decode sigWord).commitK))
  · exact F.interp_typedProxyFinish_none d uO uP m msg sigWord st k hlW
  · exact F.interp_typedProxyFinish_some d uO uP m msg sigWord st k hlW

private theorem map_run_typedProxyProgram_eq (d : F.Desc) {m : ℕ} (uO uP : F.Carrier d)
    (A : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m))
      (List Bool × List Bool))
    (samples : List (List Bool × BitString m × List Bool)) :
    ((interpret countingUniform
      (((interpret (ForkingReduction.handler (proxySigner m (F.encode d uP))) A).run
        ⟨[], [], 0, samples⟩) >>= F.typedProxyFinish d uO uP m)).run 0).map
      (fun (out, _) => out.won) =
    ((interpret (withSampleList (proxySigner m (F.encode d uP)).fallback
        (ForkingReduction.gameHandler (proxySigner m (F.encode d uP)))) A).run
      (([], []), samples)).bind fun (cand, game, _) =>
      proxyWordVerifyFinish F d uO uP m (cand, game) := by
  let toGame : TypedProxyState m × ℕ → (List (List Bool × BitString m) × List (List Bool)) ×
      List (List Bool × BitString m × List Bool) :=
    fun s => ((s.1.table.map fun e => (e.1, e.2.1), s.1.log), s.1.samples)
  have hstep : ∀ (q : List Bool ⊕ List Bool) (s : TypedProxyState m × ℕ),
      ((fun result => (result.1.1, result.1.2, result.2)) <$>
        (interpret countingUniform ((ForkingReduction.handler (proxySigner m (F.encode d uP)) q).run
          s.1)).run s.2).map (fun x => (x.1, toGame x.2)) =
        withSampleList (proxySigner m (F.encode d uP)).fallback
          (ForkingReduction.gameHandler (proxySigner m (F.encode d uP))) q (toGame s) := by
    intro q ⟨st, k⟩
    cases q with
    | inl w =>
      simp only [ForkingReduction.handler, StateT.run, withSampleList,
        ForkingReduction.gameHandler, toGame, proxySigner, ForkingReduction.State.record,
        ForkingReduction.recordGame]
      rw [interpret_pure]
      simp only [StateT.pure, Pure.pure, pmf_norm, PMF.pure_map]
      rfl
    | inr x =>
      simp only [ForkingReduction.handler, StateT.run, lookup_instBEqOfDecidableEq_eq]
      cases hl : st.table.lookup x with
      | some e =>
        have hcache : (toGame (st, k)).1.1.lookup x = some e.1 := by
          simp [toGame, List.lookup_map_snd, hl]
        simp only [withSampleList, ForkingReduction.gameHandler, oracle, memoize_instBEq_eq,
          memoize_of_some _ _ _ _ hcache]
        rw [interpret_pure]
        simp only [StateT.pure, Pure.pure, toGame, PMF.pure_map, pmf_norm]
      | none =>
        have hcache : (toGame (st, k)).1.1.lookup x = none := by
          simp [toGame, List.lookup_map_snd, hl]
        simp only [withSampleList, ForkingReduction.gameHandler, oracle, memoize_instBEq_eq,
          memoize_of_none _ _ _ hcache]
        rw [interpret_map, interpret_query]
        simp only [StateT.map, Functor.map, OracleComp.countingUniform, ← PMF.bind_pure_comp,
          PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
          toGame, Function.comp_def]
        rfl
  have hsim := run_interpret_map_state _
    (withSampleList (proxySigner m (F.encode d uP)).fallback
      (ForkingReduction.gameHandler (proxySigner m (F.encode d uP))))
    toGame hstep A (⟨[], [], 0, samples⟩, 0)
  rw [interpret_bind, StateT.run_bind, run_interpret_run_interpret]
  erw [← hsim]
  simp only [pmf_norm]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨msg, sigWord⟩, st, k⟩ => ?_)
  change PMF.map (fun x => x.1.won)
      ((interpret countingUniform (F.typedProxyFinish d uO uP m ((msg, sigWord), st))).run k) =
    proxyWordVerifyFinish F d uO uP m ((msg, sigWord), (toGame (st, k)).1)
  rw [interp_typedProxyFinish]
  rfl

private theorem proxyCommit_map_fst_le (d : F.Desc) (t : List Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))).map
      fun k : ZMod (F.order d) => (F.encode d (k • F.generator d), k)).map Prod.fst t ≤
      (F.order d : ℝ≥0∞)⁻¹ := by
  rw [PMF.map_comp, PMF.map_apply]
  classical
  by_cases ht : ∃ k : ZMod (F.order d), F.encode d (k • F.generator d) = t
  · obtain ⟨k, rfl⟩ := ht
    have hinj : Function.Injective fun x : ZMod (F.order d) => F.encode d (x • F.generator d) :=
      fun a b h => by
        have hg := F.encode_injective d h
        rw [← sub_eq_zero, ← sub_smul] at hg
        rcases smul_eq_zero.mp hg with hsub | h0
        · exact sub_eq_zero.mp hsub
        · exact absurd h0 (F.generator_ne_zero d)
    have hinjEq : ∀ a : ZMod (F.order d),
        (F.encode d (k • F.generator d) = F.encode d (a • F.generator d)) ↔ a = k :=
      fun a => ⟨fun h => (hinj h).symm, fun h => h ▸ rfl⟩
    simp only [Function.comp_def, hinjEq, PMF.uniformOfFintype_apply,
      Fintype.card_eq_nat_card, Nat.card_zmod, tsum_ite_eq]
    exact le_rfl
  · have hne : ∀ a : ZMod (F.order d), ¬ t = F.encode d (a • F.generator d) :=
      fun a h => ht ⟨a, h.symm⟩
    simp only [Function.comp_def, hne, ↓reduceIte, tsum_zero, zero_le]

private theorem typedProxyEufCma_key_le_idealSim (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    (xO xP : ZMod (F.order d)) (c : A.Coins) :
    ((interpret (handler (F.proxyWarrantWordROMScheme d m) (xO, xP • F.generator d))
        (A.forge (xO • F.generator d, xP • F.generator d, xP) c)).run ([], [])).bind
      (proxyWordVerifyFinish F d (xO • F.generator d) (xP • F.generator d) m) true ≤
      ((PMF.iid (simulateConversation (F.schnorrWordSimulate d)
          (xO • F.generator d)) (Qs + Qro)).map List.ofFn).bind (fun trs =>
        ((interpret countingUniform
          (F.typedProxyProgram d m A (xO • F.generator d, xP • F.generator d, xP) c trs)).run
          0).map fun r => r.1.won) true +
      (Qs * (Qs + Qro) : ℕ) * (F.order d : ℝ≥0∞)⁻¹ := by
  have hrhs := congrArg (fun h => ((interpret h
      (A.forge (xO • F.generator d, xP • F.generator d, xP) c)).run ([], [])).bind
      (proxyWordVerifyFinish F d (xO • F.generator d) (xP • F.generator d) m))
    (proxyOverwriteHandler_eq_gameHandler F d xO (xP • F.generator d))
  rw [← (hA.isQueryBounded _ c).run_interpret_presample
      (simulateConversation (F.schnorrWordSimulate d) (xO • F.generator d))
      (proxySigner m (F.encode d (xP • F.generator d))).fallback
      (ForkingReduction.gameHandler (proxySigner m (F.encode d (xP • F.generator d)))) ([], []),
    PMF.bind_bind] at hrhs
  rw [handler_proxyWarrantWord_eq_lazyHandler]
  refine le_trans ?_ (le_of_eq (congrArg (· + (Qs * (Qs + Qro) : ℕ) * (F.order d : ℝ≥0∞)⁻¹)
    (congrArg (fun p : PMF Bool => p true) (hrhs.trans (by
      simp only [PMF.bind_map, Function.comp_def]
      refine congrArg (PMF.bind _) <| funext fun _ => ?_
      rw [typedProxyProgram, map_run_typedProxyProgram_eq])))))
  dsimp only [proxyLazyHandler, proxyOverwriteHandler]
  ro_reprogram using [
    fun w _ q => by
      have hinj : Function.Injective fun t : List Bool =>
          proxyHwPoint (w, F.encode d (xP • F.generator d), t) :=
        fun _ _ h => (Prod.mk.inj (Prod.mk.inj (proxyHwPoint.injective h)).2).2
      simpa only [Function.comp_def] using
        RandomOracle.map_comp_apply_le_of_injective hinj (proxyCommit_map_fst_le F d) q,
    (hA (xO • F.generator d, xP • F.generator d, xP) c).1.of_le fun q => by cases q <;> rfl,
    hA.isQueryBounded (xO • F.generator d, xP • F.generator d, xP) c]

private theorem typedProxyEufCma_key_le_sampled (n : ℕ) (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro)
    (xO xP : ZMod (F.order d)) (c : A.Coins) :
    ((interpret (handler (F.proxyWarrantWordROMScheme d m) (xO, xP • F.generator d))
        (A.forge (xO • F.generator d, xP • F.generator d, xP) c)).run ([], [])).bind
      (proxyWordVerifyFinish F d (xO • F.generator d) (xP • F.generator d) m) true ≤
      ((PMF.iid (simulateConversation (schnorrSampledSimulate n d (m := m))
          (xO • F.generator d)) (Qs + Qro)).map List.ofFn).bind (fun trs =>
        ((interpret countingUniform
          (F.typedProxyProgram d m A (xO • F.generator d, xP • F.generator d, xP) c trs)).run
          0).map fun r => r.1.won) true +
      ((Qs * (Qs + Qro) : ℕ) * (F.order d : ℝ≥0∞)⁻¹ +
        (Qs + Qro : ℕ) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have h1 := F.typedProxyEufCma_key_le_idealSim d A hA xO xP c
  have hsim := ((show CloseTo
      (simulateConversation (F.schnorrWordSimulate d) (xO • F.generator d))
      (simulateConversation (schnorrSampledSimulate n d (m := m)) (xO • F.generator d))
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) from by
    unfold simulateConversation
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine CloseTo.bind_right _ fun ch _ => CloseTo.bind_left ?_ _
    have h := (F.toPrimeOrderGroupFamily.closeTo_uniform_sampleExp n d).map
      fun z : ZMod (F.order d) =>
        (F.encode d (z • F.generator d -
          (ofBits (List.ofFn ch) : ZMod (F.order d)) •
            (xO • F.generator d)), z.val.bits)
    simpa only [schnorrWordSimulate, schnorrSampledSimulate, PMF.map_comp,
      Function.comp_def, PrimeOrderGroupFamily.encScalar,
      Function.Embedding.coeFn_mk, encNat_apply, Prod.map_apply, id_eq] using
        h).iid (Qs + Qro) |>.map
        List.ofFn).bind_left
      (fun trs => ((interpret countingUniform
        (F.typedProxyProgram d m A (xO • F.generator d, xP • F.generator d, xP) c trs)).run
        0).map fun r => r.1.won) {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at hsim
  calc _ ≤ ((PMF.iid (simulateConversation (F.schnorrWordSimulate d)
        (xO • F.generator d)) (Qs + Qro)).map List.ofFn).bind (fun trs =>
      ((interpret countingUniform
        (F.typedProxyProgram d m A (xO • F.generator d, xP • F.generator d, xP) c trs)).run
        0).map fun r => r.1.won) true + (Qs * (Qs + Qro) : ℕ) * (F.order d : ℝ≥0∞)⁻¹ := h1
    _ ≤ _ := by
      have := add_le_add_right hsim ((Qs * (Qs + Qro) : ℕ) * (F.order d : ℝ≥0∞)⁻¹)
      simpa only [add_assoc, add_comm ((Qs * (Qs + Qro) : ℕ) * (F.order d : ℝ≥0∞)⁻¹)] using this

/-- **Statistical bound from the typed warrant-EUF-CMA game to `typedProxyProgram`** using
`schnorrSampledSimulate`: pays `Qs * (Qs + Qro) / q` for fresh-commitment collision avoidance plus
`(Qs + Qro) / 2 ^ n` for replacing the ideal HVZK simulator with the strict-PPT simulator. -/
theorem typedProxyWarrantEufCmaGame_le_sampled (n : ℕ) (d : F.Desc) {m : ℕ}
    (A : Forger (F.Carrier d × F.Carrier d × ZMod (F.order d))
      (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    typedProxyWarrantEufCmaGame (F.proxyWarrantWordROMScheme d m) A true ≤
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun xO =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun xP =>
        A.coins.bind fun coins =>
        ((PMF.iid (simulateConversation (schnorrSampledSimulate n d (m := m))
          (xO • F.generator d)) (Qs + Qro)).map List.ofFn).bind fun trs =>
        ((interpret countingUniform
          (F.typedProxyProgram d m A (xO • F.generator d, xP • F.generator d, xP) coins trs)).run
          0).map fun r => r.1.won) true +
      ((Qs * (Qs + Qro) : ℕ) * (F.order d : ℝ≥0∞)⁻¹ +
        (Qs + Qro : ℕ) * ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞)) := by
  have heq : typedProxyWarrantEufCmaGame (F.proxyWarrantWordROMScheme d m) A =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun xO =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun xP =>
        A.coins.bind fun coins =>
        ((interpret (handler (F.proxyWarrantWordROMScheme d m) (xO, xP • F.generator d)))
          (A.forge (xO • F.generator d, xP • F.generator d, xP) coins)).run ([], []) |>.bind
          (proxyWordVerifyFinish F d (xO • F.generator d) (xP • F.generator d) m) := by
    simp only [typedProxyWarrantEufCmaGame, proxyWarrantWordROMScheme,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun xO => congrArg _ (funext fun xP => congrArg _ (funext fun coins =>
      congrArg _ (funext fun forged => ?_))))
    simp only [proxyWordVerifyFinish, ← PMF.bind_pure_comp, pmf_norm]
  rw [heq]
  refine Probability.PMF.bind_apply_le_add_const_on_support _ _ fun xO _ =>
    Probability.PMF.bind_apply_le_add_const_on_support _ _ fun xP _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ _ fun coins _ =>
        F.typedProxyEufCma_key_le_sampled n d A hA xO xP coins

end DecodablePrimeOrderGroupFamily
end Cslib.Crypto
