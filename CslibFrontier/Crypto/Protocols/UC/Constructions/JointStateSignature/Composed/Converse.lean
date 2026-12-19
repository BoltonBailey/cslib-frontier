/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.ConcreteCalls
public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Composed.Realize
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Guard
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Protocols.UC.Constructions.UCSignature.Converse
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Per-session tagged EUF-CMA converse for `jucSigPlainProtocol`

Library infrastructure and converse theorems (original formalization in this library's word-port
UC model, not cited ITM-UC theorems) establishing per-session tagged EUF-CMA necessity for the
plain-model composed joint-state signature protocol
`jucSigPlainProtocol m S = UC.compose (jucSigHybrid m) (sigProtocol S)` against
`fsig.multiSession (Fin m)`.

**Model boundaries.** Results hold for a fixed number of sessions `m ≥ 1` (`[NeZero m]` for word
ports and PPT/emulation theorems), two parties `{0, 1}` (signer `0`, verifier `1`), static
corruption, pull-based execution (#8377), profile-restricted uniform strict-PPT word-port UC
(#5293, #6043), and local lowered-step simulator certificates. Notice also that
`eufCmaOnTagged_of_jucSigPlain_emulatesOn` establishes **per-session** tagged EUF-CMA (all
signing oracle queries and the final forgery target the same fixed session `j : Fin m`), not
cross-session tagged EUF-CMA where signing queries span `j' ≠ j`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.tagForger`: session-`j` wrapper lifting any single-session `Forger`
  to tagged words `tagSession j msg`.
* `Cslib.Crypto.Protocols.UC.jucPlainForgerEnv`: explicit session-`j` forging environment for
  `jucSigPlainProtocol m S`.

## Main results

* `Cslib.Crypto.Protocols.UC.isOraclePPT_tagForger`: `tagForger j` preserves `IsOraclePPT`.
* `Cslib.Crypto.Protocols.UC.jucPlainForgerEnv_isQueryBounded`: `4 * q + 9` UC query upper bound
  for any `q`-call `forger`.
* `Cslib.Crypto.Protocols.UC.eval_exec_jucSigPlain_jucPlainForgerEnv`,
  `Cslib.Crypto.Protocols.UC.eval_exec_multiSig_jucPlainForgerEnv`,
  `Cslib.Crypto.Protocols.UC.advantage_jucSigPlain_jucPlainForgerEnv`: exact `S.eufCmaGame`
  success probability on `tagForger j forger` versus `0` (`PMF.pure false`) for **every**
  (even computationally unbounded) simulator `sim` on `fsig.multiSession (Fin m)` at `C = ∅`.
* `Cslib.Crypto.Protocols.UC.isPPT_jucPlainForgerEnv`,
  `Cslib.Crypto.Protocols.UC.jucPlainForgerEnv_protocolCap`,
  `Cslib.Crypto.Protocols.UC.eufCmaOnTagged_of_jucSigPlain_emulatesOn`: computational necessity —
  plain-model emulation on `jucSigPlainSource m S (jucSigPlainNetPort m)` forces `S` to satisfy
  per-session EUF-CMA on `tagSession j msg` for every fixed `j : Fin m`.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729.
* [R. Canetti, *Universally Composable Signature, Certification, and Authentication*][Canetti2004],
  Cryptology ePrint Archive 2003/239, August 15, 2004 revision (preliminary version in CSFW 2004).
* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), 2020.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Crypto
open Cslib.Crypto.Protocols.UC.Computational
open Cslib.Probability
open Turing.MultiTapeTM
open scoped NNReal

/-- Transform any single-session `Forger` into a forger targeting session-`j` tagged messages:
every signing oracle query `((), msg)` becomes `((), tagSession j msg)`, and the final output
`(msg, sig)` becomes `(tagSession j msg, sig)`. -/
@[expose] def tagForger {m : ℕ} (j : Fin m) (forger : Forger) : Forger :=
  fun κ pk => do
    let out ← ProbOracleComp.simulate
      (fun req : Unit × List Bool =>
        ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
          ((), tagSession j req.2))
      (forger κ pk)
    return (tagSession j out.1, out.2)

/-- `tagForger j forger` preserves `IsOraclePPT`. -/
theorem isOraclePPT_tagForger {m : ℕ} (j : Fin m) {forger : Forger}
    (hf : IsOraclePPT (encProd encBits encBits) forger) :
    IsOraclePPT (encProd encBits encBits) (tagForger j forger) := by
  have hguard := hf.on.simulate_guardedQueries (operationEncoding := encUnit)
    (valid := fun _ => true) (encode := fun p => ((), tagSession j p.2.2))
    (ComputableInPolyTime.const true) (by realize_ppt)
  have hmap := hguard.map (output := encProd encBits encBits)
    (f := fun out => (tagSession j out.1, out.2)) (by realize_ppt)
  refine hmap.of_eq fun p => ?_
  simp [tagForger]

private def jucPlainForgerSignHandler (m : ℕ) (j : Fin m) :
    Unit × List Bool →
      StateT (List (List Bool))
        (ProbOracleComp (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
          (JucPlainRoutedQ m) JucPlainRoutedR)) (List Bool) :=
  fun req log => do
    let _ ← queryParty 0 ⟨j, .sign req.2⟩
    let _ ← queryAdv (.inr (.inl (.submit 0 j)))
    let _ ← queryAdv (.inr (.inr (.inr .tickSign)))
    let sigReply ← queryParty 0 ⟨j, .pollSign⟩
    let sig := match sigReply with | some (.signature s) => s | _ => []
    return (sig, req.2 :: log)

private def jucPlainForgerVerifyStep (m : ℕ) (j : Fin m) (pk msg sig : List Bool) :
    ProbOracleComp (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR) Bool := do
  let _ ← queryParty 1 ⟨j, .verify pk msg sig⟩
  let _ ← queryAdv (.inr (.inl (.submit 1 j)))
  let _ ← queryAdv (.inr (.inr (.inr .tickVerify)))
  let verReply ← queryParty 1 ⟨j, .pollVerify⟩
  return match verReply with | some (.verified ok) => ok | _ => false

/-- Forging environment for `jucSigPlainProtocol m S` targeting session `j : Fin m`: runs
session-`j` key generation (`5` UC queries), runs `forger` answering signing queries via session
`j` (`4` UC queries per query), and checks whether `forger` outputs a fresh forgery on session `j`
(`4` UC queries). Total UC calls are at most `4 * q + 9` for any `q`-call forger. -/
def jucPlainForgerEnv (m : ℕ) (j : Fin m) (forger : Forger) :
    Environment 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR := fun κ _ => do
  let _ ← queryParty 0 ⟨j, .keyGen⟩
  let _ ← queryAdv (.inr (.inl (.key j)))
  let _ ← queryAdv (.inr (.inr (.inr .tickKeyGen)))
  let _ ← queryAdv (.inr (.inl (.key j)))
  let keyReply ← queryParty 0 ⟨j, .pollKey⟩
  match keyReply with
  | some (.key pk) =>
    let ((msg, sig), log) ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (jucPlainForgerSignHandler m j))
      (forger κ pk)).run []
    if log.contains msg then return false
    else jucPlainForgerVerifyStep m j pk msg sig
  | _ => return false

/-- `4 * q + 9` UC query upper bound for `jucPlainForgerEnv m j forger`: key generation uses `5`
queries, each signing query uses `4` queries, and final verification uses `4` queries. -/
theorem jucPlainForgerEnv_isQueryBounded (m : ℕ) (j : Fin m) (forger : Forger) (κ q : ℕ)
    (hf : ∀ pk, (forger κ pk).IsQueryBounded q) (z : List Bool) :
    (jucPlainForgerEnv m j forger κ z).IsQueryBounded (4 * q + 9) := by
  dsimp only [jucPlainForgerEnv]
  refine ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
    ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
      ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
        ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
          ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun keyReply => ?_
  cases keyReply with
  | none => exact OracleComp.IsCostBounded.pure _ _
  | some kout =>
    cases kout with
    | signature _ | verified _ => exact OracleComp.IsCostBounded.pure _ _
    | key pk =>
      have hmul : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 4))
          (forger κ pk) (4 * q) := by
        rw [Nat.mul_comm]
        exact (hf pk).mul_of_le (cost' := Sum.elim (fun _ => 0) (fun _ => 4)) fun x => by
          cases x <;> simp
      have hhandler : ∀ req log, (jucPlainForgerSignHandler m j req log).IsQueryBounded 4 :=
        fun _ _ =>
          ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
            ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
              ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
                ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
                  OracleComp.IsCostBounded.pure _ 0
      have hloop : ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (jucPlainForgerSignHandler m j)) (forger κ pk)).run []).IsQueryBounded (4 * q) :=
        ProbOracleComp.IsCostBounded.run_interpret (cost := fun _ => 4) (cost' := fun _ => 1)
          hhandler hmul []
      refine hloop.bind (m := 4) fun out => ?_
      split_ifs
      · exact OracleComp.IsCostBounded.pure _ _
      · exact ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
          ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
            ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
              ProbOracleComp.isCostBounded_query_bind (cost := fun _ => 1) fun _ =>
                OracleComp.IsCostBounded.pure _ 0

section ConverseStepHelpers

private abbrev SigChildSpec : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ → Type :=
  protocolSpec 2 SigInput SigOutput (RoutedNetQ 2 SigInput SigNetQ) (RoutedNetR SigOutput Unit)

private theorem sigStep_party {κ : ℕ} (S : WordSignatureScheme) (sl : SigSlots)
    (pk sk : List Bool) (reg : Bool) (i : Fin 2) (inp : SigInput) :
    ((corruptRouter ∅ (sigProtocol S κ ∅)).handle (.inl (i, inp))).run (sl, (pk, sk), reg) =
      pure ((sl.onInput (if reg then some pk else none) i inp).1,
        ((sl.onInput (if reg then some pk else none) i inp).2, (pk, sk), reg)) := by
  simp [corruptRouter, sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
    sigHybrid, sigResource, Machine.comp, Machine.runFrom_query, Equiv.prodAssoc, StateT.run]
  rfl

private theorem sigStep_tickKeyGen {κ : ℕ} (S : WordSignatureScheme) (pk sk : List Bool) :
    ((corruptRouter ∅ (sigProtocol S κ ∅)).handle (.inr (.inr .tickKeyGen))).run
        ({ keyGenPending := true }, (pk, sk), false) =
      pure (.inr (), ({}, (pk, sk), true)) := by
  simp [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
    HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, Equiv.prodAssoc,
    StateT.run]
  rfl

private theorem sigStep_tickVerify {κ : ℕ} (S : WordSignatureScheme)
    (pk sk pk' m' s' : List Bool) (so : Option (List Bool) := none) (reg : Bool := true) :
    ((corruptRouter ∅ (sigProtocol S κ ∅)).handle (.inr (.inr .tickVerify))).run
        ({ sigOut := so, pendingVerify := some (pk', m', s') }, (pk, sk), reg) =
      pure (.inr (),
        ({ sigOut := so, verifyOut := some (S.verify pk' m' s') }, (pk, sk), reg)) := by
  simp [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
    HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, Equiv.prodAssoc,
    StateT.run]
  rfl

private theorem sigStep_tickSign {κ : ℕ} (S : WordSignatureScheme) (pk sk msg : List Bool) :
    ((corruptRouter ∅ (sigProtocol S κ ∅)).handle (.inr (.inr .tickSign))).run
        ({ pendingSign := some msg }, (pk, sk), true) =
      ProbOracleComp.sample (S.sign sk msg) >>= fun sig =>
        pure (.inr (), ({ sigOut := some sig }, (pk, sk), true)) := by
  simp only [corruptRouter, routeNet, sigProtocol, HybridFunctionality.close,
    HybridFunctionality.toMachine, sigHybrid, sigResource, Machine.comp, StateT.run_map]
  simp only [Machine.runFrom_bind, Machine.runFrom_query, Machine.runFrom_pure, Equiv.prodAssoc,
    StateT.run, ↓reduceIte, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_def]
  rfl

private theorem jucHybrid_handle_party {m κ : ℕ} (i : Fin 2)
    (req : SubSessionInput (Fin m) SigInput) (s : JucState m) :
    ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).handle
        ((.inl (i, req)) :
          (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)).run s =
      ProbOracleComp.query (spec := SigChildSpec) (.inl (i, sigPoll i)) >>= fun r =>
        pure (s.onParty r i req) := by
  simp [routeCorrupt, hybridWrap, jucSigHybrid, liftParty, StateT.run]

private theorem jucHybrid_handle_key {m κ : ℕ} (j : Fin m) (s : JucState m) :
    ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).handle
        ((.inr (.inr (.inl (.key j)))) :
          (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)).run s =
      ProbOracleComp.query (spec := SigChildSpec) (.inl (0, sigPoll 0)) >>= fun r =>
        if (((s.side 0).collect r).slots j).keyGenPending then
          ProbOracleComp.query (.inl (0, .keyGen)) >>= fun _ =>
          ProbOracleComp.query (.inl (0, .pollKey)) >>= fun k =>
          pure ((.inr (.inl ()) : JucPlainRoutedR), s.fetchKey r j (sigKeyOf k))
        else
          pure ((.inr (.inl ()) : JucPlainRoutedR),
            { s with side := Function.update s.side 0 ((s.side 0).collect r) }) := by
  simp only [routeCorrupt, routeNet, hybridWrap, jucSigHybrid, liftParty, StateT.run_map]
  simp only [StateT.run, map_eq_bind_pure_comp, queryParty, OracleComp.interpret_bind, bind_assoc]
  refine bind_congr fun r => ?_
  split_ifs <;> simp [OracleComp.interpret_bind, OracleComp.interpret_pure]

private theorem jucHybrid_handle_submit {m κ : ℕ} (i : Fin 2) (j : Fin m) (s : JucState m) :
    ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).handle
        ((.inr (.inr (.inl (.submit i j)))) :
          (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)).run s =
      ProbOracleComp.query (spec := SigChildSpec) (.inl (i, sigPoll i)) >>= fun r =>
        match ((s.side i).collect r).next i j with
        | some x =>
          ProbOracleComp.query (.inl (i, x)) >>= fun _ =>
          pure ((.inr (.inl ()) : JucPlainRoutedR),
            { s with side := (Function.update s.side i
                { (s.side i).collect r with active := some j }) })
        | none =>
          pure ((.inr (.inl ()) : JucPlainRoutedR),
            { s with side := Function.update s.side i ((s.side i).collect r) }) := by
  simp only [routeCorrupt, routeNet, hybridWrap, jucSigHybrid, liftParty, StateT.run_map]
  simp only [StateT.run, map_eq_bind_pure_comp, queryParty, OracleComp.interpret_bind, bind_assoc]
  refine bind_congr fun r => ?_
  rcases h : ((s.side i).collect r).next i j with _ | x <;>
    simp [OracleComp.interpret_pure]

private theorem jucHybrid_handle_tick {m κ : ℕ} (tk : SigNetQ) (s : JucState m) :
    ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).handle
        ((.inr (.inr (.inr (.inr tk)))) :
          (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)).run s =
      ProbOracleComp.query (spec := SigChildSpec) (.inr (.inr tk)) >>= fun r =>
        pure ((.inr (.inr r) : JucPlainRoutedR), s) := by
  simp [routeCorrupt, routeNet, hybridWrap, jucSigHybrid, queryAdv,
    StateT.run_bind, StateT.run_lift, StateT.run_pure, map_eq_bind_pure_comp, bind_assoc,
    pure_bind]

end ConverseStepHelpers

attribute [local uc_norm] sigStep_party sigStep_tickKeyGen sigStep_tickVerify sigStep_tickSign
  jucHybrid_handle_party jucHybrid_handle_key jucHybrid_handle_submit jucHybrid_handle_tick
  multi_router_net

section ConverseReal

private abbrev PlainRealState (m : ℕ) : Type :=
  JucState m × SigSlots × (List Bool × List Bool) × Bool

private noncomputable def plainRealStep (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)
    (st : PlainRealState m) :
    PMF (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR q × PlainRealState m) :=
  Machine.closeEval
    (((corruptRouter ∅ (jucSigPlainProtocol m S κ ∅)).handle q).run st)

private def jucCleanKey (m : ℕ) (j : Fin m) (pk : List Bool) : JucState m :=
  { keys := Function.update (fun _ => none) j (some pk) }

private def jucCleanSig (m : ℕ) (j : Fin m) (pk : List Bool)
    (so : Option (List Bool)) : JucState m :=
  { side := Function.update (fun _ => {}) 0
      { slots := Function.update (fun _ => {}) j { sigOut := so } }
    keys := Function.update (fun _ => none) j (some pk) }

private theorem jucCleanSig_none (m : ℕ) (j : Fin m) (pk : List Bool) :
    jucCleanSig m j pk none = jucCleanKey m j pk := by
  simp [jucCleanSig, jucCleanKey, Function.update_eq_self]

private theorem plainRealStep_unfold (m : ℕ) (S : WordSignatureScheme) (κ : ℕ)
    (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)
    (js : JucState m) (cs : SigSlots × (List Bool × List Bool) × Bool) :
    plainRealStep m S κ q (js, cs) =
      (Machine.closeEval
        ((corruptRouter ∅ (sigProtocol S κ ∅)).runFrom
          (((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).handle q).run js) cs)).map
        (Equiv.prodAssoc _ _ _) := by
  rcases q with ⟨i, req⟩ | qn
  · uc_norm [plainRealStep, corruptRouter, jucSigPlainProtocol, compose, Finset.notMem_empty,
      ↓reduceIte, Machine.comp, routeCorrupt, StateT.run]
  · cases qn with
    | inl p =>
      simp only [plainRealStep, corruptRouter, routeNet, jucSigPlainProtocol, compose,
        Finset.notMem_empty, ↓reduceIte, Machine.comp, routeCorrupt]
      uc_norm
    | inr qs =>
      rcases qs with j | (ij | tk) <;>
        · uc_norm [plainRealStep, corruptRouter_handle_inr_inr, jucSigPlainProtocol, compose,
            Machine.comp, routeCorrupt, routeNet]
          dsimp only [StateT.run]
          uc_norm

attribute [local uc_norm] plainRealStep_unfold

private theorem plainRealStep_party {m : ℕ} (S : WordSignatureScheme) (κ : ℕ)
    (i : Fin 2) (req : SubSessionInput (Fin m) SigInput) (js : JucState m)
    (sl : SigSlots) (keys : List Bool × List Bool) (reg : Bool) :
    plainRealStep m S κ (.inl (i, req)) (js, sl, keys, reg) =
      let r0 := sl.onInput (if reg then some keys.1 else none) i (sigPoll i)
      let p1 := js.onParty r0.1 i req
      PMF.pure (p1.1, (p1.2, r0.2, keys, reg)) := by
  uc_norm

private theorem plainRealStep_keyNet {m : ℕ} (j : Fin m) (S : WordSignatureScheme) (κ : ℕ)
    (js : JucState m) (sl : SigSlots) (keys : List Bool × List Bool) (reg : Bool) :
    plainRealStep m S κ (.inr (.inr (.inl (.key j)))) (js, sl, keys, reg) =
      let r0 := sl.onInput (if reg then some keys.1 else none) 0 (sigPoll 0)
      if ((js.side 0).collect r0.1).slots j |>.keyGenPending then
        let r1 := r0.2.onInput (if reg then some keys.1 else none) 0 .keyGen
        let r2 := r1.2.onInput (if reg then some keys.1 else none) 0 .pollKey
        PMF.pure ((.inr (.inl ()) : JucPlainRoutedR),
          (js.fetchKey r0.1 j (sigKeyOf r2.1), r2.2, keys, reg))
      else
        PMF.pure ((.inr (.inl ()) : JucPlainRoutedR),
          ({ js with side := Function.update js.side 0 ((js.side 0).collect r0.1) },
            r0.2, keys, reg)) := by
  uc_norm
  by_cases hkg : (((js.side 0).collect (sl.onInput (if reg then some keys.1 else none)
      0 (sigPoll 0)).1).slots j).keyGenPending = true <;>
    uc_norm [hkg, ↓reduceIte, Bool.false_eq_true]

private theorem plainRealStep_submitNet {m : ℕ} (S : WordSignatureScheme) (κ : ℕ)
    (i : Fin 2) (j : Fin m) (js : JucState m) (sl : SigSlots)
    (keys : List Bool × List Bool) (reg : Bool) :
    plainRealStep m S κ (.inr (.inr (.inl (.submit i j)))) (js, sl, keys, reg) =
      let r0 := sl.onInput (if reg then some keys.1 else none) i (sigPoll i)
      match ((js.side i).collect r0.1).next i j with
      | some x =>
        let r1 := r0.2.onInput (if reg then some keys.1 else none) i x
        let sd' := { (js.side i).collect r0.1 with active := some j }
        PMF.pure ((.inr (.inl ()) : JucPlainRoutedR),
          ({ js with side := Function.update js.side i sd' }, r1.2, keys, reg))
      | none =>
        PMF.pure ((.inr (.inl ()) : JucPlainRoutedR),
          ({ js with side := Function.update js.side i ((js.side i).collect r0.1) },
            r0.2, keys, reg)) := by
  uc_norm
  rcases h : ((js.side i).collect
    (sl.onInput (if reg then some keys.1 else none) i (sigPoll i)).1).next i j with _ | x <;>
    uc_norm [h]

private theorem plainRealStep_tickKeyGen {m : ℕ} (S : WordSignatureScheme) (κ : ℕ)
    (js : JucState m) (keys : List Bool × List Bool) :
    plainRealStep m S κ (.inr (.inr (.inr (.inr .tickKeyGen))))
        (js, { keyGenPending := true }, keys, false) =
      PMF.pure ((.inr (.inr (.inr ())) : JucPlainRoutedR), (js, {}, keys, true)) := by
  uc_norm

private theorem plainRealStep_tickSign {m : ℕ} (S : WordSignatureScheme) (κ : ℕ)
    (js : JucState m) (msg : List Bool) (keys : List Bool × List Bool) :
    plainRealStep m S κ (.inr (.inr (.inr (.inr .tickSign))))
        (js, { pendingSign := some msg }, keys, true) =
      (S.sign keys.2 msg).eval.map fun sig =>
        ((.inr (.inr (.inr ())) : JucPlainRoutedR), (js, { sigOut := some sig }, keys, true)) := by
  uc_norm

private theorem plainRealStep_tickVerify {m : ℕ} (S : WordSignatureScheme) (κ : ℕ)
    (js : JucState m) (pk' msg sig : List Bool) (keys : List Bool × List Bool) (reg : Bool)
    (so : Option (List Bool) := none) :
    plainRealStep m S κ (.inr (.inr (.inr (.inr .tickVerify))))
        (js, { sigOut := so, pendingVerify := some (pk', msg, sig) }, keys, reg) =
      PMF.pure ((.inr (.inr (.inr ())) : JucPlainRoutedR),
        (js, { sigOut := so, verifyOut := some (S.verify pk' msg sig) }, keys, reg)) := by
  uc_norm

private theorem plainRealStep_keyPhase {m : ℕ} (j : Fin m) (S : WordSignatureScheme) (κ : ℕ)
    (pk sk : List Bool) :
    (plainRealStep m S κ (.inl (0, ⟨j, .keyGen⟩)) ({}, {}, (pk, sk), false)).bind
      (fun p1 => (plainRealStep m S κ (.inr (.inr (.inl (.key j)))) p1.2).bind
      (fun p2 => (plainRealStep m S κ (.inr (.inr (.inr (.inr .tickKeyGen)))) p2.2).bind
      (fun p3 => (plainRealStep m S κ (.inr (.inr (.inl (.key j)))) p3.2).bind
      (fun p4 => plainRealStep m S κ (.inl (0, ⟨j, .pollKey⟩)) p4.2)))) =
      PMF.pure (some (.key pk), (jucCleanKey m j pk, {}, (pk, sk), true)) := by
  let j1 := (({} : JucState m).onParty none 0 ⟨j, .keyGen⟩).2
  have hj1 : ((j1.side 0).slots j).keyGenPending = true := by
    simp [j1, JucState.onParty, SigSlots.onInput, SigSlots.onSigner]
  let j2 := j1.fetchKey none j none
  have hj2 : ((j2.side 0).slots j).keyGenPending = true := by
    simpa [j2] using hj1
  have hclean : j2.fetchKey none j (some pk) = jucCleanKey m j pk := by
    simp [j2, j1, JucState.onParty, SigSlots.onInput, SigSlots.onSigner, jucCleanKey,
      Function.update_idem, Function.update_eq_self]
  dsimp only [j1, j2] at hj1 hj2 hclean
  rw [plainRealStep_party]
  simp only [PMF.pure_bind]
  rw [plainRealStep_keyNet]
  simp only [sigPoll, Option.map, SigSlots.onInput, SigSlots.onSigner, JucSide.collect, hj1,
    ↓reduceIte, Bool.not_false, Option.isNone_none, Bool.true_and, Bool.false_eq_true,
    PMF.pure_bind]
  rw [plainRealStep_tickKeyGen, PMF.pure_bind, plainRealStep_keyNet]
  simp only [sigPoll, Option.map, SigSlots.onInput, SigSlots.onSigner, JucSide.collect, hj2,
    ↓reduceIte, sigKeyOf, hclean, PMF.pure_bind]
  rw [plainRealStep_party]
  simp [jucCleanKey, JucState.onParty, JucSide.collect, SigSlots.onInput, SigSlots.onSigner,
    sigPoll]

private theorem plainRealStep_signPhase {m : ℕ} (j : Fin m) (S : WordSignatureScheme) (κ : ℕ)
    (pk sk msg : List Bool) (so : Option (List Bool)) :
    (plainRealStep m S κ (.inl (0, ⟨j, .sign msg⟩))
        (jucCleanSig m j pk so, { sigOut := so }, (pk, sk), true)).bind
      (fun p1 => (plainRealStep m S κ (.inr (.inr (.inl (.submit 0 j)))) p1.2).bind
      (fun p2 => (plainRealStep m S κ (.inr (.inr (.inr (.inr .tickSign)))) p2.2).bind
      (fun p3 => plainRealStep m S κ (.inl (0, ⟨j, .pollSign⟩)) p3.2))) =
      (S.sign sk (tagSession j msg)).eval.map fun sig =>
        (some (SigOutput.signature sig),
          (jucCleanSig m j pk (some sig), { sigOut := some sig }, (pk, sk), true)) := by
  let js0 := jucCleanSig m j pk so
  let js1 := (js0.onParty (so.map SigOutput.signature) 0 ⟨j, .sign msg⟩).2
  have hc1 : (js1.side 0).collect (so.map SigOutput.signature) = js1.side 0 := by
    cases so <;> simp [js1, js0, jucCleanSig, JucState.onParty, JucSide.collect]
  have hnext : (js1.side 0).next 0 j = some (.sign (tagSession j msg)) := by
    cases so <;> simp [js1, js0, jucCleanSig, JucSide.next, JucState.onParty, JucSide.collect,
      SigSlots.onInput, SigSlots.onSigner, SigSlots.unanswered, tagInput]
  let js2 : JucState m :=
    { js1 with side := Function.update js1.side 0 { js1.side 0 with active := some j } }
  have hclean : ∀ sig : List Bool,
      (js2.onParty (some (SigOutput.signature sig)) 0 ⟨j, .pollSign⟩).2 =
        jucCleanSig m j pk (some sig) := fun sig => by
    dsimp only [js2, js1, js0, jucCleanSig, JucState.onParty, JucSide.collect,
      SigSlots.onInput, SigSlots.onSigner, SigSlots.deliver]
    cases so <;> simp [↓reduceIte, Function.update_self, Function.update_idem]
  dsimp only [js0, js1, js2] at hc1 hnext hclean
  rw [plainRealStep_party]
  simp only [sigPoll, ↓reduceIte, SigSlots.onInput, SigSlots.onSigner, PMF.pure_bind]
  rw [plainRealStep_submitNet]
  simp only [sigPoll, ↓reduceIte, SigSlots.onInput, SigSlots.onSigner, hc1, hnext,
    Option.isSome_some, Option.isNone_none, Bool.true_and, PMF.pure_bind]
  rw [plainRealStep_tickSign, PMF.bind_map, ← PMF.bind_pure_comp]
  refine congrArg (PMF.bind _) (funext fun sig => ?_)
  dsimp only [Function.comp_def]
  rw [plainRealStep_party]
  simp only [sigPoll_zero, ↓reduceIte, SigSlots.onInput, SigSlots.onSigner, Option.map_some]
  rw [hclean sig]
  cases so <;> simp [jucCleanSig, JucState.onParty, SigSlots.onInput, SigSlots.onSigner,
    Function.update_self]

private theorem plainRealStep_verifyPhase {m : ℕ} (j : Fin m) (S : WordSignatureScheme) (κ : ℕ)
    (pk sk msg sig : List Bool) (so : Option (List Bool)) :
    ((plainRealStep m S κ (.inl (1, ⟨j, .verify pk msg sig⟩))
        (jucCleanSig m j pk so, { sigOut := so }, (pk, sk), true)).bind fun p1 =>
      (plainRealStep m S κ (.inr (.inr (.inl (.submit 1 j)))) p1.2).bind fun p2 =>
      (plainRealStep m S κ (.inr (.inr (.inr (.inr .tickVerify)))) p2.2).bind fun p3 =>
      plainRealStep m S κ (.inl (1, ⟨j, .pollVerify⟩)) p3.2).map
        (fun x => match x.1 with | some (.verified ok) => ok | _ => false) =
      PMF.pure (S.verify pk (tagSession j msg) sig) := by
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hnext : (((jucCleanSig m j pk so).onParty none 1 ⟨j, .verify pk msg sig⟩).2.side 1).next
      1 j = some (.verify pk (tagSession j msg) sig) := by
    simp [jucCleanSig, JucSide.next, JucState.onParty, JucSide.collect, SigSlots.onInput,
      SigSlots.onVerifier, SigSlots.unanswered, tagInput]
  rw [plainRealStep_party]
  simp only [PMF.pure_bind]
  rw [plainRealStep_submitNet]
  simp only [sigPoll, hne, ↓reduceIte, Option.map, SigSlots.onInput, SigSlots.onVerifier,
    JucSide.collect, hnext, Option.isNone_none, PMF.pure_bind]
  rw [plainRealStep_tickVerify S κ _ pk (tagSession j msg) sig (pk, sk) true so, PMF.pure_bind,
    plainRealStep_party]
  simp [jucCleanSig, JucState.onParty, JucSide.collect, SigSlots.onInput, SigSlots.onVerifier,
    SigSlots.deliver, sigPoll, PMF.pure_map]

private theorem runWith_tagForger_eq {m : ℕ} (j : Fin m) (S : WordSignatureScheme)
    (sk : List Bool) {α : Type} (prog : FunctionOracleComp Unit α) (l : List (List Bool)) :
    ProbOracleComp.runWith (fun q st => (S.signingOracle sk q st).eval)
        (ProbOracleComp.simulate
          (fun req : Unit × List Bool =>
            ProbOracleComp.query (spec := fun _ : Unit × List Bool => List Bool)
              ((), tagSession j req.2))
          prog) l =
      ProbOracleComp.runWith
        (fun (q : Unit × List Bool) st => (S.signingOracle sk ((), tagSession j q.2) st).eval)
        prog l := by
  rw [ProbOracleComp.runWith_simulate]
  congr 1 with q st
  rw [ProbOracleComp.runWith_query]

private theorem runWith_jucPlainForgerSignHandler (m : ℕ) (j : Fin m)
    (S : WordSignatureScheme) (κ : ℕ) (pk sk : List Bool) (req : Unit × List Bool)
    (log : List (List Bool)) (so : Option (List Bool)) :
    ProbOracleComp.runWith (plainRealStep m S κ) (jucPlainForgerSignHandler m j req log)
        (jucCleanSig m j pk so, { sigOut := so }, (pk, sk), true) =
      (S.sign sk (tagSession j req.2)).eval.map fun sig =>
        ((sig, req.2 :: log), jucCleanSig m j pk (some sig), { sigOut := some sig },
          (pk, sk), true) := by
  have hsp := congrArg (fun d : PMF (Option SigOutput × PlainRealState m) =>
    d.bind fun x => PMF.pure ((match x.1 with | some (.signature s) => s | _ => [],
      req.2 :: log), x.2)) (plainRealStep_signPhase j S κ pk sk req.2 so)
  simp only [pmf_norm] at hsp
  simp only [jucPlainForgerSignHandler, queryParty, queryAdv, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
  exact hsp

private noncomputable def jucPlainSignOracle (m : ℕ) (j : Fin m) (S : WordSignatureScheme)
    (κ : ℕ) : Unit × List Bool → StateT (List (List Bool) × PlainRealState m) PMF (List Bool) :=
  fun req st =>
    (ProbOracleComp.runWith (plainRealStep m S κ)
      (jucPlainForgerSignHandler m j req st.1) st.2).map fun x => (x.1.1, (x.1.2, x.2))

private theorem jucPlainSignOracle_preserves (m : ℕ) (j : Fin m) (S : WordSignatureScheme)
    (κ : ℕ) (pk sk : List Bool) :
    let stClean : Option (List Bool) → PlainRealState m := fun so =>
      (jucCleanSig m j pk so, { sigOut := so }, (pk, sk), true)
    ∀ req st, (∃ so, st.2 = stClean so) → ∀ a st',
      (a, st') ∈ (jucPlainSignOracle m j S κ req st).support → ∃ so', st'.2 = stClean so' := by
  rintro stClean req ⟨log, _⟩ ⟨so, rfl⟩ a st' hmem
  supp_cases hmem [jucPlainSignOracle, stClean, runWith_jucPlainForgerSignHandler, PMF.map_comp]
    with ⟨sig, -, -, rfl⟩
  exact ⟨some sig, rfl⟩

private theorem signLoop_interp_eq (m : ℕ) (j : Fin m) (S : WordSignatureScheme)
    (forger : Forger) (κ : ℕ) (pk sk : List Bool) :
    let stClean : Option (List Bool) → PlainRealState m := fun so =>
      (jucCleanSig m j pk so, { sigOut := so }, (pk, sk), true)
    (ProbOracleComp.runWith (jucPlainSignOracle m j S κ) (forger κ pk) ([], stClean none)).map
        (fun x => (x.1, x.2.1.map (tagSession j))) =
      ProbOracleComp.runWith
        (fun (q : Unit × List Bool) l => (S.signingOracle sk ((), tagSession j q.2) l).eval)
        (forger κ pk) [] := by
  intro stClean
  have hstep : ∀ req st, (∃ so, st.2 = stClean so) →
      (jucPlainSignOracle m j S κ req st).map
        (fun (a, st') => (a, st'.1.map (tagSession j))) =
        (S.signingOracle sk ((), tagSession j req.2) (st.1.map (tagSession j))).eval := by
    rintro req ⟨log, _⟩ ⟨so, rfl⟩
    simp only [jucPlainSignOracle, stClean, runWith_jucPlainForgerSignHandler,
      WordSignatureScheme.signingOracle, SignatureScheme.signingOracleOf,
      SignatureScheme.signingOracleOn, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.map_comp, Function.comp_def, List.map_cons]
    rw [← PMF.bind_pure_comp]
    rfl
  exact ProbOracleComp.runWith_map_state_of_invariant (jucPlainSignOracle m j S κ)
    (fun (q : Unit × List Bool) (l : List (List Bool)) =>
      (S.signingOracle sk ((), tagSession j q.2) l).eval)
    (fun st => st.1.map (tagSession j)) (fun st => ∃ so, st.2 = stClean so)
    (jucPlainSignOracle_preserves m j S κ pk sk) hstep (forger κ pk) ([], stClean none)
    ⟨none, rfl⟩

private theorem eval_exec_jucSigPlain_signLoop (m : ℕ) (j : Fin m) (S : WordSignatureScheme)
    (forger : Forger) (κ : ℕ) (pk sk : List Bool) :
    let stClean : Option (List Bool) → PlainRealState m := fun so =>
      (jucCleanSig m j pk so, { sigOut := so }, (pk, sk), true)
    (ProbOracleComp.runWith (plainRealStep m S κ)
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (jucPlainForgerSignHandler m j))
        (forger κ pk)).run []) (stClean none)).bind (fun out =>
      (if out.1.2.contains out.1.1.1 then PMF.pure (false, out.2)
       else ProbOracleComp.runWith (plainRealStep m S κ)
         (jucPlainForgerVerifyStep m j pk out.1.1.1 out.1.1.2) out.2).map Prod.fst) =
      (ProbOracleComp.runWith
          (fun (q : Unit × List Bool) l => (S.signingOracle sk ((), tagSession j q.2) l).eval)
          (forger κ pk) []).bind fun out =>
        PMF.pure (!out.2.contains (tagSession j out.1.1) &&
          S.verify pk (tagSession j out.1.1) out.1.2) := by
  intro stClean
  have hinterp := signLoop_interp_eq m j S forger κ pk sk
  rw [ProbOracleComp.runWith_run_interpret, ← hinterp, PMF.bind_map, PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  rcases x with ⟨⟨msg, sig⟩, log, st⟩
  dsimp only [Function.comp_def]
  obtain ⟨so, rfl⟩ := ProbOracleComp.runWith_invariant (jucPlainSignOracle m j S κ)
    (fun st => ∃ so, st.2 = stClean so) (jucPlainSignOracle_preserves m j S κ pk sk)
    (forger κ pk) ([], stClean none) ⟨none, rfl⟩ (msg, sig) (log, st) hx
  have htagCont : (log.map (tagSession j)).contains (tagSession j msg) = log.contains msg := by
    simp
  rw [htagCont]
  cases hmem : log.contains msg
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and,
      jucPlainForgerVerifyStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure]
    dsimp only [stClean]
    rw [← plainRealStep_verifyPhase j S κ pk sk msg sig so, PMF.map_bind]
    simp only [PMF.map_bind, PMF.pure_map]
    refine congrArg (PMF.bind _) (funext fun p1 => congrArg (PMF.bind _) (funext fun p2 =>
      congrArg (PMF.bind _) (funext fun p3 => ?_)))
    rw [← PMF.bind_pure_comp]
    refine congrArg (PMF.bind _) (funext fun p4 => by
      rcases p4 with ⟨r, _⟩
      cases r with
      | none => rfl
      | some v => cases v <;> rfl)
  · simp

end ConverseReal

/-- In the real execution of `jucSigPlainProtocol m S` with `dummyAdversary` and `C = ∅`,
`jucPlainForgerEnv m j forger` reproduces the exact output distribution of
`S.eufCmaGame (tagForger j forger) κ`. -/
theorem eval_exec_jucSigPlain_jucPlainForgerEnv (m : ℕ) (j : Fin m) (S : WordSignatureScheme)
    (forger : Forger) (κ : ℕ) (z : List Bool) :
    (exec (jucSigPlainProtocol m S) (dummyAdversary 2 _ _) ∅
        (jucPlainForgerEnv m j forger) κ z).eval =
      ProbComp.eval (S.eufCmaGame (tagForger j forger) κ) := by
  rw [exec_dummyAdversary, SSP.eval_run_eq_runWith]
  have hinit : ((corruptRouter ∅ (jucSigPlainProtocol m S κ ∅)).init.eval :
        PMF (PlainRealState m)) =
      (S.keyGen κ).eval.bind fun keys => PMF.pure ({}, {}, keys, false) := by
    dsimp only [corruptRouter, jucSigPlainProtocol, compose, hybridWrap, jucSigHybrid,
      sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine, sigHybrid,
      sigResource, Machine.comp]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  change ((corruptRouter ∅ (jucSigPlainProtocol m S κ ∅)).init.eval : PMF (PlainRealState m)).bind
      (fun st0 => (ProbOracleComp.runWith (plainRealStep m S κ)
        (jucPlainForgerEnv m j forger κ z) st0).map Prod.fst) = _
  uc_norm [hinit, WordSignatureScheme.eufCmaGame]
  refine congrArg (PMF.bind _) (funext fun ⟨pk, sk⟩ => ?_)
  let stClean : PlainRealState m := (jucCleanSig m j pk none, { sigOut := none }, (pk, sk), true)
  have hkey : ProbOracleComp.runWith (plainRealStep m S κ)
      (jucPlainForgerEnv m j forger κ z) ({}, {}, (pk, sk), false) =
      (ProbOracleComp.runWith (plainRealStep m S κ)
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (jucPlainForgerSignHandler m j))
          (forger κ pk)).run []) stClean).bind fun out =>
        if out.1.2.contains out.1.1.1 then PMF.pure (false, out.2)
        else ProbOracleComp.runWith (plainRealStep m S κ)
          (jucPlainForgerVerifyStep m j pk out.1.1.1 out.1.1.2) out.2 := by
    dsimp only [jucPlainForgerEnv]
    rw [← bind_assoc, ← bind_assoc, ← bind_assoc, ← bind_assoc, ProbOracleComp.runWith_bind]
    conv_lhs =>
      arg 1
      simp only [queryParty, queryAdv, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, PMF.bind_bind]
      rw [plainRealStep_keyPhase]
    rw [PMF.pure_bind, ← jucCleanSig_none m j pk, ProbOracleComp.runWith_bind]
    dsimp only [stClean, jucPlainForgerVerifyStep]
    refine congrArg (PMF.bind _) (funext fun out => ?_)
    split_ifs
    · simp [ProbOracleComp.runWith_pure]
    · rfl
  refine (congrArg (PMF.map Prod.fst) hkey).trans ?_
  rw [PMF.map_bind]
  simpa only [Function.comp_def] using
    (eval_exec_jucSigPlain_signLoop m j S forger κ pk sk).trans (by
      dsimp only [tagForger]
      rw [ProbOracleComp.eval_run_interpret_eq_runWith]
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.bind_bind,
        PMF.pure_bind, runWith_tagForger_eq])

section ConverseIdeal

private noncomputable def idealMultiEnvStep (m : ℕ)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (κ : ℕ) (q : (Fin 2 × SubSessionInput (Fin m) SigInput) ⊕ JucPlainRoutedQ m)
    (st : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State) :
    PMF (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
        (JucPlainRoutedQ m) JucPlainRoutedR q ×
      (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State) :=
  Machine.closeEval
    (((execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).handle q).run st)

private theorem multiSig_backdoor_preserves (m : ℕ) (j : Fin m)
    (P : Option SigState → Prop) (hnone : P none → P (some { signerCorrupt := false }))
    (hback : ∀ q s, P (some s) → P (some (fsigOnBackdoor q s).2)) (κ : ℕ)
    (j' : Fin m) (sq : SigBackQ) (fs : MultiSessionState 2 (Fin m) SigState)
    (hc : fs.corrupted = ∅) (hfs : P (fs.sessions j))
    {b : RoutedNetR SigOutput SigBackR} {fs' : MultiSessionState 2 (Fin m) SigState}
    (hstep : (b, fs') ∈ (Machine.closeEval
      (((corruptRouter ∅ ((fsig.multiSession (Fin m)).toProtocol κ ∅)).handle
        (.inr (.inr ⟨j', sq⟩))).run fs)).support) :
    fs'.corrupted = ∅ ∧ P (fs'.sessions j) := by
  uc_norm at hstep
  supp_cases hstep
  refine ⟨hc, ?_⟩
  by_cases hj : j' = j
  · subst hj
    simp only [Function.update_self]
    rcases hopt : fs.sessions j' with _ | s
    · rw [hopt] at hfs
      simpa [jucCopy_of_none hopt, hc] using hback sq { signerCorrupt := false } (hnone hfs)
    · rw [hopt] at hfs
      simpa [jucCopy_of_some hopt] using hback sq s hfs
  · simp only [Function.update_of_ne (Ne.symm hj), hfs]

private theorem runWith_liftNet_multiFsig_preserves (m : ℕ) (j : Fin m) {α : Type}
    (P : Option SigState → Prop) (hnone : P none → P (some { signerCorrupt := false }))
    (hback : ∀ q s, P (some s) → P (some (fsigOnBackdoor q s).2)) (κ : ℕ)
    (prog : ProbOracleComp (netSpec (JucIdealQ m) (RoutedNetR SigOutput SigBackR)) α)
    (fs : MultiSessionState 2 (Fin m) SigState) (hc : fs.corrupted = ∅) (hfs : P (fs.sessions j)) :
    ∀ x ∈ (ProbOracleComp.runWith
        (fun q t => Machine.closeEval
          (((corruptRouter ∅ ((fsig.multiSession (Fin m)).toProtocol κ ∅)).handle (.inr q)).run t))
        prog fs).support,
      x.2.corrupted = ∅ ∧ P (x.2.sessions j) := by
  intro x hx
  refine ProbOracleComp.runWith_invariant
    (fun q t => Machine.closeEval
      (((corruptRouter ∅ ((fsig.multiSession (Fin m)).toProtocol κ ∅)).handle (.inr q)).run t))
    (fun t => t.corrupted = ∅ ∧ P (t.sessions j))
    (fun q t ⟨htc, htp⟩ a t' hmem => ?_) prog fs ⟨hc, hfs⟩ x.1 x.2 hx
  cases q with
  | inl p =>
    uc_norm at hmem
    supp_cases hmem [jucMultiNet_inl]
    exact ⟨htc, htp⟩
  | inr bq =>
    rcases bq with ⟨j', sq⟩
    exact multiSig_backdoor_preserves m j P hnone hback κ j' sq t htc htp hmem

private theorem idealMultiEnvStep_inr_preserves (m : ℕ) (j : Fin m) (P : Option SigState → Prop)
    (hnone : P none → P (some { signerCorrupt := false }))
    (hback : ∀ q s, P (some s) → P (some (fsigOnBackdoor q s).2))
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (κ : ℕ) (q : JucPlainRoutedQ m)
    (st : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State)
    (hc : st.2.corrupted = ∅) (hfs : P (st.2.sessions j))
    {x : JucPlainRoutedR × (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State}
    (hx : x ∈ (idealMultiEnvStep m sim κ (.inr q) st).support) :
    x.2.2.corrupted = ∅ ∧ P (x.2.2.sessions j) := by
  rw [idealMultiEnvStep, execMachine_handle_inr, Machine.closeEval_map] at hx
  supp_cases hx with ⟨y, hy, rfl⟩
  rw [closeEval_runFrom_liftNet] at hy
  exact runWith_liftNet_multiFsig_preserves m j P hnone hback κ (((sim κ ∅).handle q).run st.1)
    st.2 hc hfs y hy

private theorem idealMultiEnvStep_inl (m : ℕ)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (κ : ℕ) (i : Fin 2) (req : SubSessionInput (Fin m) SigInput)
    (st : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State)
    (hc : st.2.corrupted = ∅) :
    idealMultiEnvStep m sim κ (.inl (i, req)) st =
      let s0 := (st.2.sessions req.ssid).getD { signerCorrupt := false }
      let res := fsigOnInput i req.input s0
      PMF.pure (res.1, (st.1, { st.2 with
        sessions := Function.update st.2.sessions req.ssid (some res.2) })) := by
  rw [idealMultiEnvStep, execMachine_handle_inl_of_notMem _ _ _ _ (Finset.notMem_empty i)]
  have hrun := multi_onInput_run m i req st.2
  have hhandle :
      (((fsig.multiSession (Fin m)).toProtocol κ ∅).handle (.inl (i, req))).run st.2 =
        pure (jucMultiInput i req st.2) := by
    change ProbOracleComp.sample (((fsig.multiSession (Fin m)).onInput i req).run st.2) = _
    rw [hrun]
    rfl
  rw [hhandle]
  rcases hopt : st.2.sessions req.ssid with _ | s0 <;>
    uc_norm [jucMultiInput, jucCopy, hopt, hc]

private noncomputable def jucIdealSignOracle (m : ℕ) (j : Fin m)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (κ : ℕ) :
    Unit × List Bool →
      StateT (List (List Bool) ×
        (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State) PMF (List Bool) :=
  fun req st =>
    (ProbOracleComp.runWith (idealMultiEnvStep m sim κ)
      (jucPlainForgerSignHandler m j req st.1) st.2).map fun x => (x.1.1, (x.1.2, x.2))

private def jucIdealSignInv (m : ℕ) (j : Fin m)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (κ : ℕ) (pk : List Bool) :
    List (List Bool) × (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State → Prop :=
  fun st => st.2.2.corrupted = ∅ ∧
    ∃ s, st.2.2.sessions j = some s ∧ s.vk = some pk ∧ IdealLogInv st.1 s

private theorem multiSig_signOracle_pres (m : ℕ) (j : Fin m)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (κ : ℕ) (pk : List Bool) :
    ∀ req st, jucIdealSignInv m j sim κ pk st → ∀ a st',
      (a, st') ∈ (jucIdealSignOracle m j sim κ req st).support →
        jucIdealSignInv m j sim κ pk st' := by
  rintro req ⟨log, st⟩ hinv a ⟨log', st'⟩ hmem
  obtain ⟨hc, sj, hsome, hvk, hml⟩ := hinv
  dsimp only at hc hsome hml
  supp_cases hmem [jucIdealSignOracle] with ⟨⟨_, _⟩, hstep, -, rfl, rfl⟩
  simp only [jucPlainForgerSignHandler, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure] at hstep
  rw [idealMultiEnvStep_inl m sim κ 0 ⟨j, .sign req.2⟩ st hc] at hstep
  uc_norm [hsome] at hstep
  supp_cases hstep with ⟨⟨_, st2⟩, h2', hstep⟩
  dsimp only [Option.getD] at h2'
  let s1 := (fsigOnInput 0 (.sign req.2) sj).2
  have hs1Vk : s1.vk = some pk := by
    simp only [s1, fsigOnInput, SigSlots.onInput, ↓reduceIte, SigSlots.onSigner, hvk]
  have hs1Log : IdealLogInv (req.2 :: log) s1 := by
    obtain ⟨hcs, hpend, hpairs, hvp⟩ := hml
    have hp' : ∀ p ∈ sj.signedPairs, p.2 ∈ req.2 :: log :=
      fun p hp => List.mem_cons_of_mem _ (hpairs p hp)
    simp only [s1, fsigOnInput, SigSlots.onInput, ↓reduceIte, SigSlots.onSigner]
    split_ifs
    · exact ⟨hcs, fun _ hm => by cases hm; exact List.mem_cons_self, hp', hvp⟩
    · exact ⟨hcs, fun m' hm => List.mem_cons_of_mem _ (hpend m' hm), hp', hvp⟩
  let P2 : Option SigState → Prop :=
    fun opt => ∃ s, opt = some s ∧ s.vk = some pk ∧ IdealLogInv (req.2 :: log) s
  have hback2 : ∀ q s, P2 (some s) → P2 (some (fsigOnBackdoor q s).2) := by
    rintro q s ⟨s', hs', hsvk, hslog⟩
    cases hs'
    refine ⟨_, rfl, ?_, idealLogInv_onBackdoor _ q s hslog⟩
    exact (fsigOnBackdoor_vk_eq_or q s).elim (fun h => h.trans hsvk)
      fun ⟨_, hnone, _⟩ => absurd (hsvk.symm.trans hnone) (Option.some_ne_none pk)
  let st1' : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State :=
    (st.1, { st.2 with sessions := Function.update st.2.sessions j (some s1) })
  have ⟨hc2', hP2⟩ := idealMultiEnvStep_inr_preserves m j P2 (fun ⟨_, h, _⟩ => by cases h)
    hback2 sim κ (.inr (.inl (.submit 0 j))) st1' hc
    (by dsimp only [st1']; rw [Function.update_self]; exact ⟨s1, rfl, hs1Vk, hs1Log⟩) h2'
  rcases hstep with ⟨⟨_, st3⟩, h3', ⟨_, st4⟩, h4', heq1, hstEq⟩
  have ⟨hc3', hP3⟩ := idealMultiEnvStep_inr_preserves m j P2 (fun ⟨_, h, _⟩ => by cases h)
    hback2 sim κ (.inr (.inr (.inr .tickSign))) st2 hc2' hP2 h3'
  rw [idealMultiEnvStep_inl m sim κ 0 ⟨j, .pollSign⟩ st3 hc3'] at h4'
  supp_cases h4'
  rw [hstEq]
  rcases hP3 with ⟨s3, hs3, hs3vk, hs3log⟩
  have hget3 : (st3.2.sessions j).getD { signerCorrupt := false } = s3 := by
    rw [show st3.2.sessions j = some s3 from hs3]; rfl
  refine ⟨hc3', _, Function.update_self .., ?_, ?_⟩
  · rw [hget3]; exact hs3vk
  · rw [heq1, hget3]; exact hs3log

private theorem multiSig_verifyPhase_false (m : ℕ) (j : Fin m)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (κ : ℕ) (pk m0 s0' : List Bool) (l0 : List (List Bool))
    (st0 : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State)
    (sj0 : SigState) (hc0 : st0.2.corrupted = ∅) (hsj0 : st0.2.sessions j = some sj0)
    (hvk0 : sj0.vk = some pk) (hlog0 : IdealLogInv l0 sj0) (stEnd : _)
    (hmem : l0.contains m0 = false) :
    (true, stEnd) ∉ (ProbOracleComp.runWith (idealMultiEnvStep m sim κ)
      (jucPlainForgerVerifyStep m j pk m0 s0') st0).support := by
  intro hver
  simp only [jucPlainForgerVerifyStep, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure] at hver
  rw [idealMultiEnvStep_inl m sim κ 1 ⟨j, .verify pk m0 s0'⟩ st0 hc0] at hver
  uc_norm [hsj0] at hver
  supp_cases hver with ⟨⟨_, st5⟩, h5, ⟨_, st6⟩, h6, ⟨verReply, stEnd'⟩, h7, hvr, rfl⟩
  obtain ⟨hcs0, hpend0, hpairs0, hvp0⟩ := hlog0
  have hnotmem : m0 ∉ l0 := fun hm => Bool.noConfusion (hmem ▸ List.contains_iff_mem.mpr hm)
  have hns0 : hasSignedMsg sj0.signedPairs m0 = false := Bool.eq_false_iff.mpr fun h => by
    obtain ⟨p, hp, he⟩ := List.any_eq_true.mp h
    exact hnotmem (beq_iff_eq.mp he ▸ hpairs0 p hp)
  let fsVerify : SigState := (fsigOnInput 1 (.verify pk m0 s0') sj0).2
  have hpre5 : IdealVerifyInv pk m0 fsVerify := by
    simp only [fsVerify, fsigOnInput_one, SigSlots.onVerifier, hvp0, Option.isNone_none, ↓reduceIte]
    refine ⟨hcs0, hvk0, hns0, fun hm => hnotmem (hpend0 m0 hm), ?_, by simp⟩
    intro pk' m' s' he
    simp only [Option.some.injEq, Prod.mk.injEq] at he
    exact ⟨he.1.symm, he.2.1.symm⟩
  let Pver : Option SigState → Prop := fun opt => ∃ s, opt = some s ∧ IdealVerifyInv pk m0 s
  have hbackV : ∀ q s, Pver (some s) → Pver (some (fsigOnBackdoor q s).2) := by
    rintro q s ⟨s', hs', hs⟩
    cases hs'
    exact ⟨_, rfl, idealVerifyInv_onBackdoor pk m0 q s hs⟩
  let stV : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State :=
    (st0.1, { st0.2 with sessions := Function.update st0.2.sessions j (some fsVerify) })
  have ⟨hc5, hP5⟩ := idealMultiEnvStep_inr_preserves m j Pver (fun ⟨_, h, _⟩ => by cases h)
    hbackV sim κ (.inr (.inl (.submit 1 j))) stV hc0
    (by dsimp only [stV]; rw [Function.update_self]; exact ⟨fsVerify, rfl, hpre5⟩) h5
  have ⟨hc6, hP6⟩ := idealMultiEnvStep_inr_preserves m j Pver (fun ⟨_, h, _⟩ => by cases h)
    hbackV sim κ (.inr (.inr (.inr .tickVerify))) st5 hc5 hP5 h6
  rw [idealMultiEnvStep_inl m sim κ 1 ⟨j, .pollVerify⟩ st6 hc6] at h7
  supp_cases h7 with ⟨hv_eq, -⟩
  rw [hv_eq] at hvr
  have hok := hvr.symm
  rcases hP6 with ⟨s6, hs6, hmv6⟩
  dsimp only at hs6
  dsimp only [fsigOnInput, SigSlots.onInput, SigSlots.onVerifier] at hok
  rw [hs6] at hok
  dsimp only [Option.getD] at hok
  cases hres : s6.verifyOut with
  | none => simp [hres] at hok
  | some ok =>
    cases ok <;> simp [hres] at hok
    exact hmv6.2.2.2.2.2 hres

private def jucPlainForgerVerify (m : ℕ) (j : Fin m) (forger : Forger) (κ : ℕ)
    (pk : List Bool) : ProbOracleComp (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (JucPlainRoutedQ m) JucPlainRoutedR) Bool := do
  let out ← (OracleComp.interpret (OracleComp.sumHandler
    (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
    (jucPlainForgerSignHandler m j)) (forger κ pk)).run []
  if out.2.contains out.1.1 then return false
  else jucPlainForgerVerifyStep m j pk out.1.1 out.1.2

private theorem multiSig_keyPhase_step {m : ℕ} (j : Fin m)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (forger : Forger) (κ : ℕ) (z : List Bool) (sA0 : (sim κ ∅).State) (stEnd : _) :
    let fsInit : MultiSessionState 2 (Fin m) SigState :=
      { secParam := κ, corrupted := ∅, sessions := fun _ => none }
    (true, stEnd) ∈ (ProbOracleComp.runWith (idealMultiEnvStep m sim κ)
      (jucPlainForgerEnv m j forger κ z) (sA0, fsInit)).support →
    ∃ st4 : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State,
      (true, stEnd) ∈ (ProbOracleComp.runWith (idealMultiEnvStep m sim κ) (do
        let keyReply ← queryParty 0 ⟨j, .pollKey⟩
        match keyReply with
        | some (.key pk) => jucPlainForgerVerify m j forger κ pk
        | _ => return false) st4).support ∧
      st4.2.corrupted = ∅ ∧ ∀ s, st4.2.sessions j = some s → IdealLogInv [] s := by
  intro fsInit hsupp
  let sKey := (fsigOnInput 0 .keyGen { signerCorrupt := false }).2
  let st1 : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State :=
    (sA0, { fsInit with sessions := Function.update fsInit.sessions j (some sKey) })
  have hstep1 : ProbOracleComp.runWith (idealMultiEnvStep m sim κ)
      (jucPlainForgerEnv m j forger κ z) (sA0, fsInit) =
      (idealMultiEnvStep m sim κ (.inr (.inr (.inl (.key j)))) st1).bind fun p2 =>
      (idealMultiEnvStep m sim κ (.inr (.inr (.inr (.inr .tickKeyGen)))) p2.2).bind fun p3 =>
      (idealMultiEnvStep m sim κ (.inr (.inr (.inl (.key j)))) p3.2).bind fun p4 =>
        ProbOracleComp.runWith (idealMultiEnvStep m sim κ) (do
          let keyReply ← queryParty 0 ⟨j, .pollKey⟩
          match keyReply with
          | some (.key pk) => jucPlainForgerVerify m j forger κ pk
          | _ => return false) p4.2 := by
    uc_norm [jucPlainForgerEnv, jucPlainForgerVerify, queryParty, queryAdv,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
    change (idealMultiEnvStep m sim κ (.inl (0, ⟨j, .keyGen⟩)) (sA0, fsInit)).bind _ = _
    rw [idealMultiEnvStep_inl m sim κ 0 ⟨j, .keyGen⟩ (sA0, fsInit) rfl]
    uc_norm [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, Option.getD_none,
      fsInit, st1, sKey]
  supp_cases hsupp [hstep1] with ⟨⟨_, st2⟩, h2, ⟨_, st3⟩, h3, ⟨_, st4⟩, h4, hsupp⟩
  let Plog : Option SigState → Prop := fun opt => ∀ s, opt = some s → IdealLogInv [] s
  have hnoneLog : Plog none → Plog (some { signerCorrupt := false }) := fun _ _ h => by
    cases h; simp [IdealLogInv]
  have hbackLog : ∀ q s, Plog (some s) → Plog (some (fsigOnBackdoor q s).2) := fun q s hs _ h => by
    cases h; exact idealLogInv_onBackdoor [] q s (hs s rfl)
  have hlogInit : IdealLogInv [] sKey := by
    simp [sKey, IdealLogInv, fsigOnInput_zero, SigSlots.onSigner]
  have ⟨hc2, hlog2⟩ := idealMultiEnvStep_inr_preserves m j Plog hnoneLog hbackLog sim κ _ _ rfl
    (fun _ hs => by
      have hst1 : st1.2.sessions j = some sKey := Function.update_self j (some sKey) fsInit.sessions
      rw [hst1] at hs
      cases hs
      exact hlogInit)
    h2
  have ⟨hc3, hlog3⟩ := idealMultiEnvStep_inr_preserves m j Plog hnoneLog hbackLog
    sim κ _ st2 hc2 hlog2 h3
  have ⟨hc4, hlog4⟩ := idealMultiEnvStep_inr_preserves m j Plog hnoneLog hbackLog
    sim κ _ st3 hc3 hlog3 h4
  exact ⟨st4, hsupp, hc4, hlog4⟩

private theorem multiSig_keyPhase_false {m : ℕ} (j : Fin m)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (forger : Forger) (κ : ℕ) (z : List Bool) (sA0 : (sim κ ∅).State) (stEnd : _) :
    let fsInit : MultiSessionState 2 (Fin m) SigState :=
      { secParam := κ, corrupted := ∅, sessions := fun _ => none }
    (true, stEnd) ∈ (ProbOracleComp.runWith (idealMultiEnvStep m sim κ)
      (jucPlainForgerEnv m j forger κ z) (sA0, fsInit)).support →
    ∃ (pk : List Bool) (fsPoll : SigState)
      (st4' : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State),
      st4'.2.corrupted = ∅ ∧
      st4'.2.sessions j = some (fsigOnInput 0 .pollKey fsPoll).2 ∧
      (fsigOnInput 0 .pollKey fsPoll).2.vk = some pk ∧
      IdealLogInv [] (fsigOnInput 0 .pollKey fsPoll).2 ∧
      (true, stEnd) ∈ (ProbOracleComp.runWith (idealMultiEnvStep m sim κ)
        (jucPlainForgerVerify m j forger κ pk) st4').support := by
  intro fsInit hsupp
  obtain ⟨st4, hsupp, hc4, hlog4⟩ := multiSig_keyPhase_step j sim forger κ z sA0 stEnd hsupp
  rcases st4 with ⟨st4a, st4b⟩
  uc_norm [queryParty, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hsupp
  change (true, stEnd) ∈ ((idealMultiEnvStep m sim κ (.inl (0, ⟨j, .pollKey⟩))
    (st4a, st4b)).bind _).support at hsupp
  rw [idealMultiEnvStep_inl m sim κ 0 ⟨j, .pollKey⟩ (st4a, st4b) hc4] at hsupp
  dsimp only at hsupp
  uc_norm [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure] at hsupp
  let fsPoll := st4b.sessions j |>.getD { signerCorrupt := false }
  have hlogPoll : IdealLogInv [] fsPoll := by
    rcases hopt : st4b.sessions j with _ | s4
    · simp [fsPoll, hopt, Option.getD, IdealLogInv]
    · simpa [fsPoll, hopt, Option.getD] using hlog4 s4 hopt
  have hvkEq : (fsigOnInput 0 .pollKey fsPoll).1 = fsPoll.vk.map SigOutput.key := rfl
  rw [hvkEq] at hsupp
  rcases hvk1 : fsPoll.vk with _ | pk
  · simp only [hvk1, Option.map_none] at hsupp
    change (true, stEnd) ∈ (PMF.pure (false, _)).support at hsupp
    supp_cases hsupp
  · rw [hvk1, Option.map_some] at hsupp
    let upd := Function.update st4b.sessions j (some (fsigOnInput 0 .pollKey fsPoll).2)
    let st4' : (execMachine (fsig.multiSession (Fin m)).toProtocol sim κ ∅).State :=
      (st4a, { st4b with sessions := upd })
    refine ⟨pk, fsPoll, st4', hc4, Function.update_self .., hvk1, ?_, hsupp⟩
    exact ⟨hlogPoll.1, fun _ hm => hlogPoll.2.1 _ hm, fun _ hp => hlogPoll.2.2.1 _ hp,
      hlogPoll.2.2.2⟩

end ConverseIdeal

/-- In the ideal execution of `fsig.multiSession (Fin m)` against **any** simulator `sim` (no
efficiency assumption) at `C = ∅`, `jucPlainForgerEnv m j forger` outputs `false` with probability
`1`. -/
theorem eval_exec_multiSig_jucPlainForgerEnv (m : ℕ) (j : Fin m)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (forger : Forger) (κ : ℕ) (z : List Bool) :
    (exec (fsig.multiSession (Fin m)).toProtocol sim ∅
        (jucPlainForgerEnv m j forger) κ z).eval = PMF.pure false := by
  suffices hnt : true ∉ (exec (fsig.multiSession (Fin m)).toProtocol sim ∅
      (jucPlainForgerEnv m j forger) κ z).eval.support by
    apply Probability.PMF.ext_bool
    rw [PMF.pure_apply]
    simpa [PMF.mem_support_iff] using hnt
  rw [exec, SSP.eval_run_eq_runWith]
  intro htrue
  supp_cases htrue with ⟨⟨sA0, fs0⟩, hinit, ⟨b, stEnd⟩, hsupp, hb⟩
  supp_cases hinit [execMachine, Machine.comp, liftAdversary, Machine.liftRight, corruptRouter,
    IdealFunctionality.toProtocol, IdealFunctionality.multiSession]
  subst hb
  obtain ⟨pk, fsPoll, st4', hc4', hs4', hvk4', hlog4', hloop⟩ :=
    multiSig_keyPhase_false j sim forger κ z sA0 stEnd hsupp
  dsimp only [jucPlainForgerVerify] at hloop
  rw [ProbOracleComp.runWith_bind] at hloop
  supp_cases hloop with ⟨⟨⟨⟨m0, s0'⟩, _⟩, _⟩, hf, hver⟩
  have hf' := ProbOracleComp.runWith_run_interpret (Hidden := List (List Bool))
    (jucPlainForgerSignHandler m j) (idealMultiEnvStep m sim κ) (forger κ pk) [] st4' ▸ hf
  supp_cases hf' with ⟨⟨⟨_, _⟩, l0, st0⟩, hf0, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
  have hinv4' : jucIdealSignInv m j sim κ pk ([], st4') :=
    ⟨hc4', (fsigOnInput 0 .pollKey fsPoll).2, hs4', hvk4', hlog4'⟩
  obtain ⟨hc0, sj0, hsj0, hvk0, hlog0⟩ := ProbOracleComp.runWith_invariant
    (jucIdealSignOracle m j sim κ) (jucIdealSignInv m j sim κ pk)
    (multiSig_signOracle_pres m j sim κ pk) (forger κ pk) ([], st4') hinv4' (m0, s0') (l0, st0) hf0
  dsimp only at hver
  rcases hmem : l0.contains m0 with _ | _
  · simp only [hmem, Bool.false_eq_true, ↓reduceIte] at hver
    exact multiSig_verifyPhase_false m j sim κ pk m0 s0' l0 st0 sj0 hc0 hsj0 hvk0 hlog0 stEnd
      hmem hver
  · simp only [hmem, ↓reduceIte, ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff] at hver
    cases hver

/-- Exact distinguishing advantage equality: for every simulator `sim` on
`fsig.multiSession (Fin m)`, `jucPlainForgerEnv m j forger` achieves distinguishing advantage
against `jucSigPlainProtocol m S` equal to
`Game.succProbability (ProbComp.eval (S.eufCmaGame (tagForger j forger) κ))`. -/
theorem advantage_jucSigPlain_jucPlainForgerEnv (m : ℕ) (j : Fin m) (S : WordSignatureScheme)
    (sim : ExecAdversary 2 (SubSessionInput (Fin m) SigInput) SigOutput
      (SubSessionBackdoor (Fin m) SigBackQ) SigBackR (JucPlainRoutedQ m) JucPlainRoutedR)
    (forger : Forger) (κ : ℕ) (z : List Bool) :
    Game.advantage
      (ucDummyGame (jucSigPlainProtocol m S) ⟨∅, jucPlainForgerEnv m j forger, z⟩ κ)
      (ucGame (fsig.multiSession (Fin m)).toProtocol sim
        ⟨∅, jucPlainForgerEnv m j forger, z⟩ κ) =
      Game.succProbability (ProbComp.eval (S.eufCmaGame (tagForger j forger) κ)) := by
  simp only [ucDummyGame, ucGame, eval_exec_jucSigPlain_jucPlainForgerEnv,
    eval_exec_multiSig_jucPlainForgerEnv, Game.advantage_pure_false]

section ConversePPT

private abbrev jucEnvPartyCall (m : ℕ) [NeZero m] (limit : ℕ)
    (q : Fin 2 × SubSessionInput (Fin m) SigInput) :
    FunctionOracleComp (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)).Channel
      (Option SigOutput) :=
  (jucPartyPort m).replyDecoder.decode <$>
    (List.take limit <$> ProbOracleComp.query (Sum.inl (), (jucPartyPort m).query q))

private abbrev jucEnvNetCall (m : ℕ) [NeZero m] (limit : ℕ) (q : JucPlainRoutedQ m) :
    FunctionOracleComp (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)).Channel
      JucPlainRoutedR :=
  (jucSigPlainNetPort m).replyDecoder.decode <$>
    (List.take limit <$> ProbOracleComp.query (Sum.inr (), (jucSigPlainNetPort m).query q))

@[local fun_prop]
private theorem computable_jucReplyHasKey (m : ℕ) [NeZero m] :
    ComputableInPolyTime replyHasKey (jucPartyPort m).reply encBool :=
  computable_replyHasKey.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_jucReplyGetKey (m : ℕ) [NeZero m] :
    ComputableInPolyTime replyGetKey (jucPartyPort m).reply encBits :=
  computable_replyGetKey.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_jucReplyGetSig (m : ℕ) [NeZero m] :
    ComputableInPolyTime replyGetSig (jucPartyPort m).reply encBits :=
  computable_replyGetSig.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_jucReplyGetVer (m : ℕ) [NeZero m] :
    ComputableInPolyTime replyGetVer (jucPartyPort m).reply encBool :=
  computable_replyGetVer.of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_jucSignQuery (m : ℕ) [NeZero m] (j : Fin m) :
    ComputableInPolyTime
      (fun msg : List Bool =>
        ((0 : Fin 2), (⟨j, SigInput.sign msg⟩ : SubSessionInput (Fin m) SigInput)))
      encBits (jucPartyPort m).query := by
  change ComputableInPolyTime _ encBits (encProd (encFinEnum (Fin 2)) (jucIOPort m).query)
  refine (show ComputableInPolyTime
      (fun msg : List Bool => ((0 : Fin 2), (j, SigInput.sign msg)))
      encBits (encProd (encFinEnum (Fin 2)) (encProd (encFinEnum (Fin m)) encSigInput)) by
    realize_ppt).of_enc_eq fun _ => rfl

@[local fun_prop]
private theorem computable_jucVerifyQuery (m : ℕ) [NeZero m] (j : Fin m) :
    ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool =>
        ((1 : Fin 2), (⟨j, SigInput.verify t.1 t.2.1 t.2.2⟩ : SubSessionInput (Fin m) SigInput)))
      (encProd encBits (encProd encBits encBits)) (jucPartyPort m).query := by
  change ComputableInPolyTime _ (encProd encBits (encProd encBits encBits))
    (encProd (encFinEnum (Fin 2)) (jucIOPort m).query)
  refine (show ComputableInPolyTime
      (fun t : List Bool × List Bool × List Bool =>
        ((1 : Fin 2), (j, SigInput.verify t.1 t.2.1 t.2.2)))
      _ (encProd (encFinEnum (Fin 2)) (encProd (encFinEnum (Fin m)) encSigInput)) by
    realize_ppt).of_enc_eq fun _ => rfl

private theorem isOraclePPTOn_jucPartyConst (m : ℕ) [NeZero m] {α : Type} {encIn : α ↪ List Bool}
    (lim : α → ℕ) (hlim : ComputableInPolyTime lim encIn encUnary)
    (q : Fin 2 × SubSessionInput (Fin m) SigInput) :
    IsOraclePPTOn encIn (jucPartyPort m).reply (fun a => jucEnvPartyCall m (lim a) q) :=
  (IsOraclePPTOn.query_take (Sum.inl ()) (ComputableInPolyTime.const _) hlim).map
    (jucPartyPort m).replyDecoder.computableInPolyTime

private theorem isOraclePPTOn_jucNetConst (m : ℕ) [NeZero m] {α : Type} {encIn : α ↪ List Bool}
    (lim : α → ℕ) (hlim : ComputableInPolyTime lim encIn encUnary)
    (q : JucPlainRoutedQ m) :
    IsOraclePPTOn encIn (jucSigPlainNetPort m).reply (fun a => jucEnvNetCall m (lim a) q) :=
  (IsOraclePPTOn.query_take (Sum.inr ()) (ComputableInPolyTime.const _) hlim).map
    (jucSigPlainNetPort m).replyDecoder.computableInPolyTime

private def envJucSignWord (m : ℕ) [NeZero m] (j : Fin m) (limit : ℕ)
    (req : Unit × List Bool) (log : List (List Bool)) :
    FunctionOracleComp (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)).Channel
      (List Bool × List (List Bool)) :=
  (fun sigReply => (replyGetSig sigReply, req.2 :: log)) <$>
    (jucEnvPartyCall m limit (0, ⟨j, .sign req.2⟩) >>= fun _ =>
     jucEnvNetCall m limit (.inr (.inl (.submit 0 j))) >>= fun _ =>
     jucEnvNetCall m limit (.inr (.inr (.inr .tickSign))) >>= fun _ =>
     jucEnvPartyCall m limit (0, ⟨j, .pollSign⟩))

@[local fun_prop]
private theorem isOraclePPTOn_envJucSignWord (m : ℕ) [NeZero m] (j : Fin m) :
    IsOraclePPTOn
      (encHandlerCall (encProd encEnvParam encBits) (encFinite Unit) (encList encBits))
      (encProd encBits (encList encBits))
      (fun x : (EnvParam × List Bool) × (Unit × List Bool) × List (List Bool) =>
        envJucSignWord m j x.1.1.replyBound x.2.1 x.2.2) := by
  let EIn := encHandlerCall (encProd encEnvParam encBits) (encFinite Unit) (encList encBits)
  let hid := ComputableInPolyTime.id' (encIn := EIn)
  have hlim : ComputableInPolyTime
      (fun x : (EnvParam × List Bool) × (Unit × List Bool) × List (List Bool) =>
        x.1.1.replyBound) EIn encUnary := by
    dsimp only [EIn]
    realize_ppt
  have hqSign : ComputableInPolyTime
      (fun x : (EnvParam × List Bool) × (Unit × List Bool) × List (List Bool) =>
        (jucPartyPort m).query (0, ⟨j, .sign x.2.1.2⟩)) EIn encBits :=
    ((computable_jucSignQuery m j).comp hid.snd'.fst'.snd').encoding_comp
  have hp1 : IsOraclePPTOn EIn (jucPartyPort m).reply
      (fun x => jucEnvPartyCall m x.1.1.replyBound (0, ⟨j, .sign x.2.1.2⟩)) :=
    (IsOraclePPTOn.query_take (Sum.inl ()) hqSign hlim).map
      (jucPartyPort m).replyDecoder.computableInPolyTime
  have hn1 := isOraclePPTOn_jucNetConst m _ hlim (.inr (.inl (.submit 0 j)))
  have hn2 := isOraclePPTOn_jucNetConst m _ hlim (.inr (.inr (.inr .tickSign)))
  have hp2 := isOraclePPTOn_jucPartyConst m _ hlim (0, ⟨j, .pollSign⟩)
  have hsigGet := computable_jucReplyGetSig m
  have hsignQ := computable_jucSignQuery m j
  realize_ppt [envJucSignWord, encHandlerCall]

@[local fun_prop]
private theorem isOraclePPTOn_envJucRun (m : ℕ) [NeZero m] (j : Fin m) {forger : Forger}
    (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    IsOraclePPTOn (encProd encEnvParam encBits)
      (encProd (encProd encBits encBits) (encList encBits))
      (fun a : EnvParam × List Bool =>
        (OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (envJucSignWord m j a.1.replyBound)) (forger a.1.secParam a.2)).run []) := by
  refine IsOraclePPTOn.run_interpret_preprocess_open_of_cons_le hforger.on
    (entryEncoding := encBits) (operationEncoding := encFinite Unit)
    (prepare := fun a : EnvParam × List Bool => (a.1.secParam, a.2))
    (initial := fun _ => ([] : List (List Bool))) (entryBound := fun _ w => w.length)
    (by realize_ppt) (isOraclePPTOn_envJucSignWord m j) (ComputableInPolyTime.const [])
    (by growth_poly) fun _ req _ _ hres => ?_
  rw [envJucSignWord, OracleComp.mem_supportWith_map_iff] at hres
  obtain ⟨_, _, rfl⟩ := hres
  exact Or.inr ⟨req.2, rfl, le_rfl⟩

private def envJucPost (m : ℕ) [NeZero m] (j : Fin m)
    (p : (EnvParam × List Bool) × (List Bool × List Bool) × List (List Bool)) :
    FunctionOracleComp (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)).Channel Bool :=
  let ((msg, sig), log) := p.2
  if log.contains msg then pure false
  else replyGetVer <$>
    (jucEnvPartyCall m p.1.1.replyBound (1, ⟨j, .verify p.1.2 msg sig⟩) >>= fun _ =>
     jucEnvNetCall m p.1.1.replyBound (.inr (.inl (.submit 1 j))) >>= fun _ =>
     jucEnvNetCall m p.1.1.replyBound (.inr (.inr (.inr .tickVerify))) >>= fun _ =>
     jucEnvPartyCall m p.1.1.replyBound (1, ⟨j, .pollVerify⟩))

@[local fun_prop]
private theorem isOraclePPTOn_envJucPost (m : ℕ) [NeZero m] (j : Fin m) :
    IsOraclePPTOn
      (encProd (encProd encEnvParam encBits) (encProd (encProd encBits encBits) (encList encBits)))
      encBool (envJucPost m j) := by
  let EIn := encProd (encProd encEnvParam encBits)
    (encProd (encProd encBits encBits) (encList encBits))
  have hverQ := computable_jucVerifyQuery m j
  have hlim : ComputableInPolyTime
      (fun p : (EnvParam × List Bool) × (List Bool × List Bool) × List (List Bool) =>
        p.1.1.replyBound) EIn encUnary := by
    dsimp only [EIn]
    realize_ppt
  have hp1 : IsOraclePPTOn EIn (jucPartyPort m).reply
      (fun p : (EnvParam × List Bool) × (List Bool × List Bool) × List (List Bool) =>
        jucEnvPartyCall m p.1.1.replyBound (1, ⟨j, .verify p.1.2 p.2.1.1 p.2.1.2⟩)) :=
    (IsOraclePPTOn.query_take (Sum.inl ()) (by dsimp only [EIn]; realize_ppt) hlim).map
      (jucPartyPort m).replyDecoder.computableInPolyTime
  have hn1 := isOraclePPTOn_jucNetConst m _ hlim (.inr (.inl (.submit 1 j)))
  have hn2 := isOraclePPTOn_jucNetConst m _ hlim (.inr (.inr (.inr .tickVerify)))
  have hp2 := isOraclePPTOn_jucPartyConst m _ hlim (1, ⟨j, .pollVerify⟩)
  have hbranch := (((hp1.seq hn1).seq hn2).seq hp2).map (computable_jucReplyGetVer m)
  exact IsOraclePPTOn.cond (by realize_ppt)
    ((ComputableInPolyTime.const false).isPPTOn.isOraclePPTOn) hbranch

private def envJucWord (m : ℕ) [NeZero m] (j : Fin m) (forger : Forger) (e : EnvParam) :
    FunctionOracleComp (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)).Channel Bool :=
  jucEnvPartyCall m e.replyBound (0, ⟨j, .keyGen⟩) >>= fun _ =>
  jucEnvNetCall m e.replyBound (.inr (.inl (.key j))) >>= fun _ =>
  jucEnvNetCall m e.replyBound (.inr (.inr (.inr .tickKeyGen))) >>= fun _ =>
  jucEnvNetCall m e.replyBound (.inr (.inl (.key j))) >>= fun _ =>
  jucEnvPartyCall m e.replyBound (0, ⟨j, .pollKey⟩) >>= fun kr =>
    if replyHasKey kr then
      ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (envJucSignWord m j e.replyBound)) (forger e.secParam (replyGetKey kr))).run []) >>=
          fun out => envJucPost m j ((e, replyGetKey kr), out)
    else pure false

end ConversePPT

/-- Reduction efficiency witness: `jucPlainForgerEnv m j forger` is a uniform strict-PPT UC
environment at `(jucPartyPort m, jucSigPlainNetPort m)` whenever `forger` is uniform strict oracle
PPT. -/
theorem isPPT_jucPlainForgerEnv (m : ℕ) [NeZero m] (j : Fin m) {forger : Forger}
    (hf : IsOraclePPT (encProd encBits encBits) forger) :
    (jucPlainForgerEnv m j forger).IsPPT (jucPartyPort m) (jucSigPlainNetPort m) := by
  have hrun := isOraclePPTOn_envJucRun m j hf
  have hpost := isOraclePPTOn_envJucPost m j
  have hhas := computable_jucReplyHasKey m
  have hget := computable_jucReplyGetKey m
  have hlim : ComputableInPolyTime (fun e : EnvParam => e.replyBound) encEnvParam encUnary := by
    realize_ppt
  have hp1 := isOraclePPTOn_jucPartyConst m _ hlim (0, ⟨j, .keyGen⟩)
  have hn1 := isOraclePPTOn_jucNetConst m _ hlim (.inr (.inl (.key j)))
  have hn2 := isOraclePPTOn_jucNetConst m _ hlim (.inr (.inr (.inr .tickKeyGen)))
  have hp2 := isOraclePPTOn_jucPartyConst m _ hlim (0, ⟨j, .pollKey⟩)
  have hword : IsOraclePPTOn encEnvParam encBool (envJucWord m j forger) := by
    realize_ppt [envJucWord]
  refine hword.of_eq fun e => ?_
  have hql : ∀ limit i req, ProbOracleComp.lowerWith
      (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)) limit (queryParty i req) =
      jucEnvPartyCall m limit (i, req) := fun _ _ _ => rfl
  have hqn : ∀ limit q, ProbOracleComp.lowerWith
      (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)) limit (queryAdv q) =
      jucEnvNetCall m limit q := fun _ _ => rfl
  have hsignEq : (fun req st => ProbOracleComp.lowerWith
      (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)) e.replyBound
      (jucPlainForgerSignHandler m j req st)) = envJucSignWord m j e.replyBound := by
    funext req st
    simp only [jucPlainForgerSignHandler, envJucSignWord, map_eq_bind_pure_comp,
      Function.comp_def, ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure, hql, hqn,
      bind_assoc]
    congr 1
  simp only [jucPlainForgerEnv, jucPlainForgerVerifyStep, ProbOracleComp.lowerWith_bind, hqn]
  refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => bind_congr fun _ =>
    bind_congr fun kr => ?_
  rcases kr with _ | (pk | _ | _)
  · rfl
  · simp only [replyHasKey, replyGetKey, ↓reduceIte, envJucPost,
      ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_ite, ProbOracleComp.lowerWith_pure,
      lowerWith_run_interpret, hql, hqn, hsignEq]
    congr 1
  · rfl
  · rfl

section ConverseReplyFit

private theorem sigStep_tickSign_support (S : WordSignatureScheme) (κ b : ℕ)
    (pk sk msg : List Bool) {r s'}
    (hx : (r, s') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
      (((corruptRouter ∅ (sigProtocol S κ ∅)).handle (.inr (.inr .tickSign))).run
        ({ pendingSign := some msg }, (pk, sk), true)))) :
    ∃ sig ∈ (S.sign sk msg).eval.support,
      r = .inr () ∧ s' = ({ sigOut := some sig }, (pk, sk), true) := by
  rw [sigStep_tickSign] at hx
  let s'' : SigSlots × (List Bool × List Bool) × Bool := s'
  change (r, s'') ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty b
    (ProbOracleComp.sample (S.sign sk msg) >>= fun sig =>
      pure (.inr (), ({ sigOut := some sig }, (pk, sk), true)))) at hx
  supp_cases hx [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_sample,
    ProbOracleComp.lowerWith_pure, ProbOracleComp.support_sample] with ⟨sig, hsig, rfl, hseq⟩
  exact ⟨sig, hsig, rfl, hseq⟩

private abbrev JucHybridSpec (m : ℕ) :=
  protocolSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput
    (RoutedNetQ 2 (SubSessionInput (Fin m) SigInput)
      (JucNetQ m ⊕ RoutedNetQ 2 SigInput SigNetQ))
    (RoutedNetR SigOutput (Unit ⊕ RoutedNetR SigOutput Unit))

private theorem rf_juc_party {α β State : Type} {m κ b cap : ℕ} {S : WordSignatureScheme}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {sO : State} (i : Fin 2) (req : SubSessionInput (Fin m) SigInput) (js : JucState m)
    (sl : SigSlots) (pk sk : List Bool) (reg : Bool)
    (rest : Option SigOutput → ProbOracleComp (JucHybridSpec m) α)
    (cont : α × JucState m → ProbOracleComp _ β)
    (hcap : (sigPartyPort.reply (sl.onInput (if reg then some pk else none) i
      (sigPoll i)).1).length ≤ cap)
    (hk : let r := sl.onInput (if reg then some pk else none) i (sigPoll i)
      let p := js.onParty r.1 i req
      RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
        ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom (rest p.1) p.2 >>= cont)
        (r.2, (pk, sk), reg) sO) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom
        (queryParty i req >>= rest) js >>= cont) (sl, (pk, sk), reg) sO := by
  uc_norm [queryParty]
  exact RepliesFitOn.query_of_run_eq_pure _ _ _ (sigStep_party S sl pk sk reg i (sigPoll i))
    hcap hk

private theorem rf_juc_submit {α β State : Type} {m κ b cap : ℕ} {S : WordSignatureScheme}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {sO : State} (i : Fin 2) (j : Fin m) (js : JucState m)
    (sl : SigSlots) (pk sk : List Bool) (reg : Bool) (x : SigInput)
    (rest : JucPlainRoutedR → ProbOracleComp (JucHybridSpec m) α)
    (cont : α × JucState m → ProbOracleComp _ β)
    (hnext : ((js.side i).collect (sl.onInput (if reg then some pk else none) i
      (sigPoll i)).1).next i j = some x)
    (hpollCap : (sigPartyPort.reply (sl.onInput (if reg then some pk else none) i
      (sigPoll i)).1).length ≤ cap)
    (hxCap : (sigPartyPort.reply ((sl.onInput (if reg then some pk else none) i
      (sigPoll i)).2.onInput (if reg then some pk else none) i x).1).length ≤ cap)
    (hk : let r0 := sl.onInput (if reg then some pk else none) i (sigPoll i)
      let r1 := r0.2.onInput (if reg then some pk else none) i x
      let sd' := { (js.side i).collect r0.1 with active := some j }
      RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
        (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
        ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom (rest (.inr (.inl ())))
          { js with side := Function.update js.side i sd' } >>= cont)
        (r1.2, (pk, sk), reg) sO) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom
        (queryAdv (.inr (.inl (.submit i j))) >>= rest) js >>= cont)
      (sl, (pk, sk), reg) sO := by
  uc_norm [queryAdv]
  refine RepliesFitOn.query_of_run_eq_pure _ _ _ (sigStep_party S sl pk sk reg i (sigPoll i))
    hpollCap ?_
  uc_norm [PFunctor.FreeM.bind_eq_bind, hnext]
  exact RepliesFitOn.query_of_run_eq_pure _ _ _ (sigStep_party S _ pk sk reg i x) hxCap hk

private theorem rf_juc_tick {α β State : Type} {m κ b cap : ℕ} {S : WordSignatureScheme}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {sO : State} (tk : SigNetQ) (js : JucState m)
    (cs : (corruptRouter ∅ (sigProtocol S κ ∅)).State)
    (rest : JucPlainRoutedR → ProbOracleComp (JucHybridSpec m) α)
    (cont : α × JucState m → ProbOracleComp _ β)
    (hstep : RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      (ProbOracleComp.query (spec := SigChildSpec) (.inr (.inr tk)) >>= fun r =>
        (routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom (rest (.inr (.inr r))) js >>=
          cont)
      cs sO) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom
        (queryAdv (.inr (.inr (.inr tk))) >>= rest) js >>= cont) cs sO := by
  uc_norm [queryAdv]
  exact hstep

private theorem repliesFitOn_juc_sign_step {β State : Type} (m : ℕ) (j : Fin m)
    (S : WordSignatureScheme) (κ b cap L : ℕ) (pk sk msg : List Bool)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State) (hsigLen : ∀ sig ∈ (S.sign sk (tagSession j msg)).eval.support, sig.length ≤ L)
    (hbound : L + 4 ≤ cap ∧ 8 ≤ cap) (so : Option (List Bool))
    (hso : ∀ s', so = some s' → s'.length ≤ L)
    (k : List Bool → JucState m → ProbOracleComp _ β)
    (hk : ∀ sig, sig ∈ (S.sign sk (tagSession j msg)).eval.support →
      RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
        WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort)
        b cap oracle (k sig (jucCleanSig m j pk (some sig)))
        ({ sigOut := some sig }, (pk, sk), true) sO) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom
        (jucPlainForgerSignHandler m j ((), msg) [] >>= fun p => pure p.1)
        (jucCleanSig m j pk so) >>= fun x => k x.1 x.2)
      ({ sigOut := so }, (pk, sk), true) sO := by
  have hnone : (sigPartyPort.reply none).length ≤ cap := by simp only [juc_simps]; omega
  have hsigReplyCap : ∀ s' : List Bool, s'.length ≤ L →
      (sigPartyPort.reply (some (.signature s'))).length ≤ cap := fun s' hs' => by
    simp only [juc_simps]; omega
  have hsoCap : (sigPartyPort.reply (so.map SigOutput.signature)).length ≤ cap := by
    cases so with | none => exact hnone | some s' => exact hsigReplyCap s' (hso s' rfl)
  simp only [jucPlainForgerSignHandler, bind_assoc, pure_bind]
  refine rf_juc_party 0 ⟨j, .sign msg⟩ _ { sigOut := so } pk sk true _ _ hsoCap ?_
  dsimp only
  let js1 := ((jucCleanSig m j pk so).onParty (so.map SigOutput.signature) 0 ⟨j, .sign msg⟩).2
  refine rf_juc_submit 0 j js1 { sigOut := so } pk sk true (.sign (tagSession j msg)) _ _
    (by cases so <;> simp [js1, jucCleanSig, JucState.onParty, SigSlots.onInput, SigSlots.onSigner])
    hsoCap (by simpa [SigSlots.onInput, SigSlots.onSigner] using hnone) ?_
  simp only [sigPoll_zero, SigSlots.onInput, SigSlots.onSigner, Option.isSome_some,
    Option.isNone_none, Bool.true_and, ↓reduceIte]
  refine rf_juc_tick .tickSign _ _ _ _ ?_
  refine RepliesFitOn.query
    (q := (.inr (.inr .tickSign) : (Fin 2 × SigInput) ⊕ RoutedNetQ 2 SigInput SigNetQ))
    (fun ⟨⟨r, s'⟩, _⟩ hx => by
      obtain ⟨sig, _, rfl, rfl⟩ := sigStep_tickSign_support S κ b pk sk (tagSession j msg)
        (ProbOracleComp.mem_support_of_mem oracle hx)
      simp only [WordInterface.exec, WordInterface.sum, WordInterface.net, juc_simps]; omega)
    fun ⟨⟨r, s'⟩, sO'⟩ hx => by
      have hsO : sO' = sO := by
        have hx' := hx
        rw [runWith_lowerWith_empty, PMF.mem_support_map_iff] at hx'
        obtain ⟨_, -, hEq⟩ := hx'
        exact (Prod.mk.inj hEq).2.symm
      subst hsO
      obtain ⟨sig, hsig, rfl, rfl⟩ := sigStep_tickSign_support S κ b pk sk (tagSession j msg)
        (ProbOracleComp.mem_support_of_mem oracle hx)
      refine rf_juc_party 0 ⟨j, .pollSign⟩ _ { sigOut := some sig } pk sk true _ _
        (hsigReplyCap sig (hsigLen sig hsig)) ?_
      have hpoll : ({ js1 with side := (Function.update js1.side 0
            { (js1.side 0).collect (so.map SigOutput.signature) with active := some j }) } :
              JucState m).onParty (some (.signature sig)) 0 ⟨j, .pollSign⟩ =
          (some (.signature sig), jucCleanSig m j pk (some sig)) := by
        dsimp only [js1, jucCleanSig, JucState.onParty]
        cases so <;> simp [SigSlots.onInput, SigSlots.onSigner, Function.update_self,
          Function.update_idem]
      simp only [sigPoll_zero, ↓reduceIte, Option.map_some, SigSlots.onInput, SigSlots.onSigner]
      uc_norm
      simpa only [hpoll] using hk sig hsig

private theorem repliesFitOn_juc_forger_loop {α β State : Type} (m : ℕ) (j : Fin m)
    (S : WordSignatureScheme) (κ b cap M L : ℕ) (pk sk : List Bool)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State) (hsigCap : ∀ msg, msg.length ≤ M →
      ∀ sig ∈ (S.sign sk (tagSession j msg)).eval.support, sig.length ≤ L)
    (hbound : L + 4 ≤ cap ∧ 8 ≤ cap)
    (prog : FunctionOracleComp Unit α) (hq : prog.QueriesSatisfy fun req => req.2.length ≤ M)
    (cont : α × List (List Bool) → JucState m → ProbOracleComp _ β)
    (hcont : ∀ (out : α × List (List Bool)) (so : Option (List Bool)),
      (∀ s', so = some s' → s'.length ≤ L) →
      RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
        WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
        (cont out (jucCleanSig m j pk so)) ({ sigOut := so }, (pk, sk), true) sO)
    (log : List (List Bool)) (so : Option (List Bool))
    (hso : ∀ s', so = some s' → s'.length ≤ L) :
    let H := routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      (H.runFrom ((OracleComp.interpret (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (jucPlainForgerSignHandler m j)) prog).run log) (jucCleanSig m j pk so) >>= fun x =>
        cont x.1 x.2) ({ sigOut := so }, (pk, sk), true) sO := by
  induction prog generalizing log so with
  | pure a => exact hcont (a, log) so hso
  | liftBind op cont' ih =>
    rw [ProbOracleComp.QueriesSatisfy, OracleComp.QueriesSatisfy.liftBind_iff] at hq
    cases op with
    | inl k =>
      have heq : PFunctor.FreeM.liftBind (Sum.inl k : ℕ ⊕ Unit × List Bool) cont' =
          (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont') := rfl
      rw [heq]
      simp only [OracleComp.interpret_bind, StateT.run_bind, ProbOracleComp.interpret_sample,
        ProbComp.unifFin, OracleComp.interpret_query, StateT.run_lift, bind_assoc]
      exact RepliesFitOn.coin fun a => ih a (hq.2 a) log so hso
    | inr req =>
      let interp : List Bool → StateT (List (List Bool)) (ProbOracleComp _) α :=
        fun sig => OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (jucPlainForgerSignHandler m j)) (cont' sig)
      have heq : PFunctor.FreeM.liftBind (Sum.inr req : ℕ ⊕ Unit × List Bool) cont' =
          (ProbOracleComp.query req >>= cont') := rfl
      rw [heq]
      simp only [ProbOracleComp.query, OracleComp.interpret_bind, StateT.run_bind,
        OracleComp.interpret_query, OracleComp.sumHandler]
      have hrun : (routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom
            ((jucPlainForgerSignHandler m j req).run log >>= fun p => (interp p.1).run p.2)
            (jucCleanSig m j pk so) >>= (fun x => cont x.1 x.2) =
          ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom
            (jucPlainForgerSignHandler m j ((), req.2) [] >>= fun p => pure p.1)
            (jucCleanSig m j pk so) >>= fun x =>
              (routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom
                ((interp x.1).run (req.2 :: log)) x.2 >>= fun y => cont y.1 y.2) := by
        uc_norm [jucPlainForgerSignHandler, StateT.run]
      exact hrun ▸ repliesFitOn_juc_sign_step m j S κ b cap L pk sk req.2 oracle sO
        (hsigCap req.2 hq.1) hbound so hso
        (fun sig js => (routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom
          ((interp sig).run (req.2 :: log)) js >>= fun x => cont x.1 x.2)
        fun sig hsig =>
          ih sig (hq.2 sig) (req.2 :: log) (some sig) fun _ hs' => by
            cases hs'
            exact hsigCap req.2 hq.1 sig hsig

private theorem jucPlainForgerEnv_capVerifyPhase {State : Type} (m : ℕ) (j : Fin m)
    (S : WordSignatureScheme) (κ b cap : ℕ) (pk sk : List Bool)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State) (h8 : 8 ≤ cap) (out : (List Bool × List Bool) × List (List Bool))
    (so : Option (List Bool)) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom (if out.2.contains out.1.1 then
        pure false else jucPlainForgerVerifyStep m j pk out.1.1 out.1.2)
        (jucCleanSig m j pk so) >>= fun x => pure x.1) ({ sigOut := so }, (pk, sk), true) sO := by
  have hnone : (sigPartyPort.reply none).length ≤ cap := by simp only [juc_simps]; omega
  have hunit : (sigRealNetPort.reply (.inr ())).length ≤ cap := by simp only [juc_simps]; omega
  have hverCap : ∀ vb : Bool, (sigPartyPort.reply (some (.verified vb))).length ≤ cap :=
    fun vb => by simp only [juc_simps]; omega
  cases out.2.contains out.1.1
  · simp only [Bool.false_eq_true, ↓reduceIte, jucPlainForgerVerifyStep]
    refine rf_juc_party 1 ⟨j, .verify pk out.1.1 out.1.2⟩ _ { sigOut := so } pk sk true _ _
      hnone ?_
    dsimp only
    refine rf_juc_submit 1 j _ { sigOut := so } pk sk true
      (.verify pk (tagSession j out.1.1) out.1.2) _ _
      (by simp [jucCleanSig, JucState.onParty, SigSlots.onInput, SigSlots.onVerifier]) hnone
      (by simpa [SigSlots.onInput, SigSlots.onVerifier] using hnone) ?_
    simp only [sigPoll_one, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Option.map_none,
      SigSlots.onInput, SigSlots.onVerifier, Option.isNone_none]
    refine rf_juc_tick .tickVerify _ _ _ _ ?_
    refine RepliesFitOn.query_of_run_eq_pure _ _ _
      (sigStep_tickVerify S pk sk pk (tagSession j out.1.1) out.1.2 so) hunit ?_
    refine rf_juc_party 1 ⟨j, .pollVerify⟩ _ { sigOut := so, verifyOut := some (S.verify pk
      (tagSession j out.1.1) out.1.2) } pk sk true _ _ (hverCap _) ?_
    simp only [sigPoll_one, SigSlots.onInput, SigSlots.onVerifier]
    uc_norm
    exact RepliesFitOn.pure _ _ _
  · simp only [↓reduceIte]
    uc_norm
    exact RepliesFitOn.pure false _ _

private theorem rf_juc_key {State : Type} {m κ b cap : ℕ} {S : WordSignatureScheme}
    {oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool)}
    {sO : State} (j : Fin m) (js : JucState m) (pk sk : List Bool) (reg : Bool)
    (rest : JucPlainRoutedR → ProbOracleComp (JucHybridSpec m) Bool)
    (hjs : ((js.side 0).slots j).keyGenPending = true)
    (hnone : (sigPartyPort.reply none).length ≤ cap)
    (hresCap : (sigPartyPort.reply (if reg then some (.key pk) else none)).length ≤ cap)
    (hk : RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom (rest (.inr (.inl ())))
        (js.fetchKey none j (if reg then some pk else none)) >>= fun x => pure x.1)
      ({ keyGenPending := !reg }, (pk, sk), reg) sO) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅)) WordInterface.empty
      (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom
        (queryAdv (.inr (.inl (.key j))) >>= rest) js >>= fun x => pure x.1)
      ({}, (pk, sk), reg) sO := by
  uc_norm [queryAdv]
  refine RepliesFitOn.query_of_run_eq_pure _ _ _ (sigStep_party S {} pk sk reg 0 (sigPoll 0))
    hnone ?_
  cases reg <;>
    simp only [sigPoll_zero, ↓reduceIte, Option.map_none,
      SigSlots.onInput, SigSlots.onSigner, JucSide.collect_none, hjs]
  · refine RepliesFitOn.query_of_run_eq_pure _ _ _ (sigStep_party S {} pk sk false 0 .keyGen)
      hnone ?_
    refine RepliesFitOn.query_of_run_eq_pure _ _ _
      (sigStep_party S { keyGenPending := true } pk sk false 0 .pollKey) hnone ?_
    uc_norm [PFunctor.FreeM.bind_eq_bind, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      Option.map_none, sigKeyOf_none, SigSlots.onInput, SigSlots.onSigner]
    exact hk
  · refine RepliesFitOn.query_of_run_eq_pure _ _ _ (sigStep_party S {} pk sk true 0 .keyGen)
      hnone ?_
    refine RepliesFitOn.query_of_run_eq_pure _ _ _ (sigStep_party S {} pk sk true 0 .pollKey)
      hresCap ?_
    uc_norm [PFunctor.FreeM.bind_eq_bind, Bool.not_true, ↓reduceIte, Option.map_some,
      sigKeyOf_some_key, SigSlots.onInput, SigSlots.onSigner]
    exact hk

private theorem jucPlainForgerEnv_capKeyPhase {State : Type} (m : ℕ) (j : Fin m)
    (S : WordSignatureScheme) (κ b cap : ℕ) (pk sk : List Bool)
    (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
    (sO : State) (hpkCap : (sigPartyPort.reply (some (.key pk))).length ≤ cap) (h8 : 8 ≤ cap)
    (rest : Option SigOutput → ProbOracleComp _ Bool)
    (hcont : RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort)
      b cap oracle
      ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom (rest (some (.key pk)))
        (jucCleanSig m j pk none) >>= fun x => pure x.1) ({}, (pk, sk), true) sO) :
    RepliesFitOn (corruptRouter ∅ (sigProtocol S κ ∅))
      WordInterface.empty (WordInterface.exec sigPartyPort sigRealNetPort) b cap oracle
      ((routeCorrupt ∅ (hybridWrap (jucSigHybrid m κ ∅))).runFrom (queryParty 0 ⟨j, .keyGen⟩ >>=
        fun _ => queryAdv (.inr (.inl (.key j))) >>= fun _ =>
        queryAdv (.inr (.inr (.inr .tickKeyGen))) >>= fun _ =>
        queryAdv (.inr (.inl (.key j))) >>= fun _ => queryParty 0 ⟨j, .pollKey⟩ >>= rest) {} >>=
        fun x => pure x.1) ({}, (pk, sk), false) sO := by
  have hnone : (sigPartyPort.reply none).length ≤ cap := by simp only [juc_simps]; omega
  have hunit : (sigRealNetPort.reply (.inr ())).length ≤ cap := by simp only [juc_simps]; omega
  refine rf_juc_party 0 ⟨j, .keyGen⟩ _ {} pk sk false _ _ hnone ?_
  dsimp only
  simp only [sigPoll_zero, SigSlots.onInput, SigSlots.onSigner]
  let js1 := (({} : JucState m).onParty none 0 ⟨j, .keyGen⟩).2
  have hjs1 : ((js1.side 0).slots j).keyGenPending = true := by
    simp [js1, JucState.onParty, SigSlots.onInput, SigSlots.onSigner]
  refine rf_juc_key j js1 pk sk false _ hjs1 hnone hnone ?_
  let js2 := js1.fetchKey none j none
  refine rf_juc_tick .tickKeyGen js2 ({ keyGenPending := true }, (pk, sk), false) _ _ ?_
  refine RepliesFitOn.query_of_run_eq_pure _ _ _ (sigStep_tickKeyGen S pk sk) hunit ?_
  refine rf_juc_key j js2 pk sk true _
    (by simpa [js2] using hjs1) hnone hpkCap ?_
  simp only [↓reduceIte, show js2.fetchKey none j (some pk) = jucCleanKey m j pk by
    simp [js2, js1, JucState.onParty, SigSlots.onInput, SigSlots.onSigner, jucCleanKey,
      Function.update_idem, Function.update_eq_self]]
  refine rf_juc_party 0 ⟨j, .pollKey⟩ _ {} pk sk true _ _ hnone ?_
  have hpollOut : ((jucCleanKey m j pk).onParty none 0 ⟨j, .pollKey⟩) =
      (some (.key pk), jucCleanKey m j pk) := by
    simp [JucState.onParty, jucCleanKey, SigSlots.onInput, SigSlots.onSigner]
  simp only [sigPoll_zero, ↓reduceIte, Option.map_none, SigSlots.onInput, SigSlots.onSigner]
  rw [hpollOut, ← jucCleanSig_none m j pk]
  exact hcont

end ConverseReplyFit

/-- Child `sigProtocol S` reachable reply-length cap for
`innerTester (jucSigHybrid m) ∅ (dummyAdversary 2 _ _) (jucPlainForgerEnv m j forger)`. -/
theorem jucPlainForgerEnv_protocolCap (m : ℕ) (j : Fin m) (S : WordSignatureScheme)
    {forger : Forger} (hforger : IsOraclePPT (encProd encBits encBits) forger) :
    Computational.ReplyCap (fun k set => corruptRouter set (sigProtocol S k set))
      WordInterface.empty sigPartyPort sigRealNetPort ∅
      (Computational.innerTester (jucSigHybrid m) ∅ (dummyAdversary 2 _ _)
        (jucPlainForgerEnv m j forger)) := by
  dsimp only [Computational.innerTester]
  rw [absorbAdversary_dummy]
  obtain ⟨cq, dq, hqBound⟩ := hforger.query_bounds
  obtain ⟨cs, ds, hsigLen⟩ := S.sign_ppt.length_le
  let K := JucPlainInternal.keyBound S
  let M : ℕ → ℕ := fun κ => cq * (κ + K κ + 2) ^ dq
  let L : ℕ → ℕ := fun κ => cs * (2 * K κ + (m + M κ) + 2) ^ ds
  let cap : EnvParam → ℕ := fun e => K e.secParam + L e.secParam + 8
  have hkb := JucPlainInternal.computable_keyBound S
  refine ⟨cap, by dsimp only [cap, L, M, K]; realize_ppt, fun e State oracle sO s0 hs0 => ?_⟩
  have hinitEq : ((corruptRouter ∅ (sigProtocol S e.secParam ∅)).init.eval :
      PMF (SigSlots × (List Bool × List Bool) × Bool)) =
      (S.keyGen e.secParam).eval.bind fun keys => PMF.pure ({}, keys, false) := by
    simp [corruptRouter, sigProtocol, HybridFunctionality.close, HybridFunctionality.toMachine,
      sigHybrid, sigResource, Machine.comp]
    rfl
  supp_cases hs0 [hinitEq] with ⟨⟨pk, sk⟩, hkeys, rfl⟩
  have ⟨hpk, hsk⟩ := JucPlainInternal.keyGen_le_keyBound S hkeys
  have hsat : (forger e.secParam pk).QueriesSatisfy fun req => req.2.length ≤ M e.secParam :=
    (hqBound e.secParam pk).2.mono fun _ hlen => hlen.trans
      (Nat.mul_le_mul_left cq (Nat.pow_le_pow_left (by dsimp only [K] at hpk ⊢; omega) dq))
  have hsigCap : ∀ msg, msg.length ≤ M e.secParam →
      ∀ sig ∈ (S.sign sk (tagSession j msg)).eval.support, sig.length ≤ L e.secParam := by
    intro msg hmsg sig hsig
    have hs := hsigLen (sk, tagSession j msg) sig hsig
    simp only [length_encProd, encBits_apply] at hs
    exact hs.trans (Nat.mul_le_mul_left cs
      (Nat.pow_le_pow_left (by dsimp only [K] at hsk ⊢; grind) ds))
  have h8 : 8 ≤ cap e := Nat.le_add_left 8 _
  have hpkCap : (sigPartyPort.reply (some (.key pk))).length ≤ cap e := by
    dsimp only [cap, K] at hpk ⊢
    simp only [juc_simps]
    omega
  have hinitH : (routeCorrupt ∅ (hybridWrap (NQ := RoutedNetQ 2 SigInput SigNetQ)
      (NR := RoutedNetR SigOutput Unit) (jucSigHybrid m e.secParam ∅))).init = pure {} := rfl
  uc_norm [absorbHybrid, Machine.link, hinitH, map_eq_bind_pure_comp]
  dsimp only [Function.comp_def, jucPlainForgerEnv]
  refine jucPlainForgerEnv_capKeyPhase m j S e.secParam e.replyBound (cap e) pk sk oracle sO
    hpkCap h8 _ ?_
  dsimp only
  uc_norm
  refine repliesFitOn_juc_forger_loop m j S e.secParam e.replyBound (cap e) (M e.secParam)
    (L e.secParam) pk sk oracle sO hsigCap ⟨by dsimp only [cap]; omega, h8⟩
    (forger e.secParam pk) hsat
    (fun out js => (routeCorrupt ∅ (hybridWrap (jucSigHybrid m e.secParam ∅))).runFrom
      (if out.2.contains out.1.1 then pure false else
        jucPlainForgerVerifyStep m j pk out.1.1 out.1.2) js >>= fun y => pure y.1)
    (fun out so _ => jucPlainForgerEnv_capVerifyPhase m j S e.secParam e.replyBound (cap e) pk sk
      oracle sO h8 out so) [] none (fun _ h => by cases h)

/-- **Per-session converse necessity (`jucSigPlainProtocol m S` → per-session tagged EUF-CMA):**
if `jucSigPlainProtocol m S` computationally emulates `(fsig.multiSession (Fin m)).toProtocol` on
`jucSigPlainSource m S (jucSigPlainNetPort m)` (indeed even just against `dummyAdversary` at
`C = ∅`), then for every fixed session `j : Fin m` and every uniform oracle-PPT `forger`
whose signing queries target that same session `j`, `S` has negligible forging probability on
`tagForger j forger`. This per-session statement does not assert cross-session EUF-CMA across
different sessions `j' ≠ j`. -/
theorem eufCmaOnTagged_of_jucSigPlain_emulatesOn (m : ℕ) [NeZero m] (S : WordSignatureScheme)
    (h : Computational.EmulatesOn (jucPartyPort m) (jucSigPlainNetPort m)
      (jucSigPlainSource m S (jucSigPlainNetPort m)) (jucSigTarget m _ _)
      (jucSigPlainProtocol m S) (fsig.multiSession (Fin m)).toProtocol) :
    ∀ (j : Fin m) (forger : Forger), IsOraclePPT (encProd encBits encBits) forger →
      Negligible (fun κ =>
        Game.succProbability (ProbComp.eval (S.eufCmaGame (tagForger j forger) κ))) := by
  obtain ⟨sim, hw⟩ := h (dummyAdversary 2 _ _)
    ⟨Adversary.isPPT_dummyAdversary 2 (jucSigPlainNetPort m),
      steadyAdversaryAdmissible_dummy 2 (jucSigPlainNetPort m)⟩
  intro j forger hforger
  have hdummyCap : Computational.AdversaryCap (jucPartyPort m) (jucSigPlainNetPort m)
      (jucSigPlainNetPort m) (dummyAdversary 2 _ _) ∅ (jucPlainForgerEnv m j forger) := by
    apply Computational.ReplyCap.of_global
    simpa only [dummyAdversary, liftAdversary, Machine.liftRight_id] using
      (Machine.isReplyBounded_id (n := 2)
        (WordInterface.exec (jucPartyPort m) (jucSigPlainNetPort m)))
  simpa only [Computational.sampled, ProbComp.eval_pure, PMF.pure_bind,
    eval_exec_jucSigPlain_jucPlainForgerEnv, eval_exec_multiSig_jucPlainForgerEnv,
    Game.advantage_pure_false] using hw.close ∅ (jucPlainForgerEnv m j forger)
    ⟨isPPT_jucPlainForgerEnv m j hforger, hdummyCap, jucPlainForgerEnv_protocolCap m j S hforger⟩
    (fun _ => pure [])
    (ComputableInPolyTime.const (encIn := encUnary) (encOut := encBits) []).isPPTOn

end Cslib.Crypto.Protocols.UC
