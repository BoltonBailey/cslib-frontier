/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCAttestation.ForgerCertificate
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Computational UC Closeness for Platform Quote-Signing (`piAttest` vs `fplatQuote`)

The concrete security coupling `closeTo_exec_piAttest_of_notMem` in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation.lean` bounds honest-platform
(`0 ∉ C`) executions of `piAttest S H` and `fplatQuote` by the probability that
`attestForgeMachine` latches a fresh verifying quote under `attestQuoteOracle`. Its word-level
counterpart `attestCutForger`
(`CslibFrontier/Crypto/Protocols/UC/Constructions/UCAttestation/ForgerCertificate.lean`) reads
external quote-oracle replies up to a cut and protocol replies to the environment up to a cap, and
carries a uniform strict oracle-PPT certificate (`isOraclePPT_attestCutForger`).

This module proves the concrete honest-platform (`0 ∉ C`) UC distinguishing advantage bound
`advantage_piAttest_le_quoteForge` directly in terms of the certified cut forger `attestCutForger`
whenever the encoded replies of `corruptRouter C (piAttest S H)` fit the cap along the run
(`RepliesFitOn`, as supplied by `Computational.ProtocolCap`), and combines it with
`quoteUnforgeable_of_eufCma_collisionResistant` to establish computational UC closeness
`attest_close` from `S.EUFCMA` and `CollisionResistant H`.

## Main results

* `Cslib.Crypto.Protocols.UC.Attestation.advantage_piAttest_le_quoteForge`: honest-platform
  (`0 ∉ C`) concrete UC distinguishing advantage bound reducing `piAttest S H` vs `fplatQuote`
  directly to the certified cut forger `attestCutForger` under `RepliesFitOn`.
* `Cslib.Crypto.Protocols.UC.Attestation.attest_close`: for an `EUF-CMA` signature scheme `S`, a
  polynomial-time collision-resistant hash `H`, and any `(A, C, Z)` whose absorbed environment
  `absorbAdversary C A Z` is strict-PPT with `Computational.ProtocolCap`, the real execution
  `exec (piAttest S H) A C Z` and ideal execution
  `exec fplatQuote.toProtocol (compSim (attestSim S H) A) C Z` are computationally close
  (`Computational.Close`).

## Scope

This module is an original library construction in `cslib-frontier`'s pull-based, static-corruption
word-port UC model for the local, non-executing platform quote-signing functionality `fplatQuote`
(see `CslibFrontier/Crypto/Protocols/UC/Functionality/Attestation.lean` for deviations from PST17
`G_att`). Profile-level `UC.Computational.EmulatesOn` (requiring a `PPTCertificate` for
`attestSim`) and Byzantine secret-key exposure remain tracked in #5293 and #8377.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and computational
  closeness.
* Background context: R. Pass, E. Shi, and F. Tramèr, *Formal Abstractions for Attested Execution
  Secure Processors*, EUROCRYPT 2017.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Attestation

open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Probability Turing.MultiTapeTM

/-! ### Routed scheduling machine and cut quotes -/

private abbrev AttestExecQ : Type := (Fin 2 × AttestInput) ⊕ RoutedNetQ 2 AttestInput AttestNetQ

private abbrev attestExecSpec : AttestExecQ → Type :=
  protocolSpec 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
    (RoutedNetR AttestOutput AttestNetR)

private abbrev attestRouted (κ : ℕ) (C : Finset (Fin 2)) :
    Machine attestResSpec attestExecSpec :=
  routeCorrupt C (attestHybrid.toMachine κ C)

private def hybAct (κ : ℕ) (C : Finset (Fin 2)) (q : AttestExecQ) (p : AttestSlots) :
    ProbOracleComp attestResSpec (attestExecSpec q × AttestSlots) :=
  ((attestRouted κ C).handle q).run p

private def cutRes (b : ℕ) : (rq : AttestResQ) → attestResSpec rq → attestResSpec rq
  | .getParams => id
  | .sign _ => Option.map (List.take b)
  | .verify .. => id

private def cutOut (b : ℕ) : AttestOutput → AttestOutput
  | .quote sig => .quote (sig.take b)
  | out => out

private def cutReply (b : ℕ) : (q : AttestExecQ) → attestExecSpec q → attestExecSpec q
  | .inl _ => Option.map (cutOut b)
  | .inr _ => Sum.map (Option.map (cutOut b)) id

private def cutSlots (b : ℕ) (p : AttestSlots) : AttestSlots :=
  { p with quoteOut := p.quoteOut.map (List.take b) }

private theorem onInput_cutSlots (b : ℕ) (i : Fin 2) (x : AttestInput) (p : AttestSlots) :
    (cutSlots b p).onInput true i x =
      ((p.onInput true i x).1.map (cutOut b), cutSlots b (p.onInput true i x).2) := by
  obtain ⟨enc, pa, qo, pv, vo, sb⟩ := p
  by_cases hi : i = 0
  · subst hi
    simp only [AttestSlots.onInput_zero]
    cases x with
    | install eid prog =>
      simp only [AttestSlots.onHost, AttestSlots.getEnclave, AttestSlots.setEnclave, cutSlots]
      cases enc.lookup eid <;> rfl
    | attest eid inp out =>
      simp only [AttestSlots.onHost, AttestSlots.getEnclave, cutSlots]
      cases enc.lookup eid
      · rfl
      · cases pa <;> rfl
    | pollQuote =>
      simp only [AttestSlots.onHost, cutSlots]
      cases qo <;> rfl
    | sealState eid payload =>
      simp only [AttestSlots.onHost, AttestSlots.getEnclave, AttestSlots.setEnclave, cutSlots]
      cases enc.lookup eid <;> rfl
    | unsealState eid blob =>
      simp only [AttestSlots.onHost, AttestSlots.getEnclave, cutSlots]
      cases enc.lookup eid with
      | none => rfl
      | some r =>
        dsimp only
        by_cases hc : (sb.contains blob && blob.eid == eid && blob.prog == r.prog &&
            (!true || blob.epoch == r.epoch)) = true <;>
          simp only [hc, ↓reduceIte] <;> rfl
    | verify _ _ | pollVerify => rfl
  · have h1 : i = 1 := by omega
    subst h1
    simp only [AttestSlots.onInput_one]
    cases x with
    | verify stmt quote =>
      simp only [AttestSlots.onVerifier, cutSlots]
      cases pv <;> rfl
    | pollVerify =>
      simp only [AttestSlots.onVerifier, cutSlots]
      cases vo <;> rfl
    | install _ _ | attest _ _ _ | pollQuote | sealState _ _ | unsealState _ _ => rfl

private theorem hybAct_step (κ : ℕ) (C : Finset (Fin 2)) (b : ℕ) (q : AttestExecQ)
    (p : AttestSlots) :
    (∃ x, hybAct κ C q p = pure x ∧
        hybAct κ C q (cutSlots b p) = pure (cutReply b q x.1, cutSlots b x.2)) ∨
      ∃ (rq : AttestResQ) (f f' : attestResSpec rq → attestExecSpec q × AttestSlots),
        hybAct κ C q p =
          (ProbOracleComp.query (spec := attestResSpec) rq >>= fun r => pure (f r)) ∧
        hybAct κ C q (cutSlots b p) =
          (ProbOracleComp.query (spec := attestResSpec) rq >>= fun r => pure (f' r)) ∧
        ∀ r, f' (cutRes b rq r) = (cutReply b q (f r).1, cutSlots b (f r).2) := by
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | nq
  · by_cases hi : i ∈ C
    · refine Or.inl ⟨(none, p), ?_, ?_⟩ <;>
        simp only [hybAct, attestRouted, routeCorrupt, hi, ↓reduceIte] <;> rfl
    · refine Or.inl ⟨p.onInput true i x, ?_, ?_⟩
      · simp only [hybAct, attestRouted, routeCorrupt, hi, ↓reduceIte]; rfl
      · simp only [hybAct, attestRouted, routeCorrupt, hi, ↓reduceIte,
          HybridFunctionality.toMachine, attestHybrid, StateT.run, cutReply, onInput_cutSlots]
  · by_cases hi : i ∈ C
    · refine Or.inl ⟨(.inl (p.onInput true i x).1, (p.onInput true i x).2), ?_, ?_⟩
      · simp only [hybAct, attestRouted, routeCorrupt, routeNet, HybridFunctionality.toMachine,
          attestHybrid, hi, ↓reduceIte, StateT.run, Functor.map, StateT.map, pure_bind]
      · simp only [hybAct, attestRouted, routeCorrupt, routeNet, HybridFunctionality.toMachine,
          attestHybrid, hi, ↓reduceIte, StateT.run, Functor.map, StateT.map, pure_bind, cutReply,
          Sum.map_inl, onInput_cutSlots]
    · refine Or.inl ⟨(.inl none, p), ?_, ?_⟩ <;>
        simp only [hybAct, attestRouted, routeCorrupt, routeNet, hi, ↓reduceIte] <;> rfl
  · obtain ⟨enc, pa, qo, pv, vo, sb⟩ := p
    cases nq with
    | getParams =>
      exact Or.inr ⟨.getParams, fun pk => (.inr (.params pk.1 pk.2), ⟨enc, pa, qo, pv, vo, sb⟩),
        fun pk => (.inr (.params pk.1 pk.2), cutSlots b ⟨enc, pa, qo, pv, vo, sb⟩),
        rfl, rfl, fun _ => rfl⟩
    | listEnclaves =>
      exact Or.inl ⟨(.inr (.enclaveList (AttestSlots.mk enc pa qo pv vo sb).enclaveViews),
        ⟨enc, pa, qo, pv, vo, sb⟩), rfl, rfl⟩
    | tickAttest =>
      rcases pa with _ | stmt
      · exact Or.inl ⟨(.inr .ack, ⟨enc, none, qo, pv, vo, sb⟩), rfl, rfl⟩
      · refine Or.inr ⟨.sign stmt,
          fun r => (.inr .ack, match r with
            | some sig => ⟨enc, none, some sig, pv, vo, sb⟩
            | none => ⟨enc, some stmt, qo, pv, vo, sb⟩),
          fun r => (.inr .ack, match r with
            | some sig => ⟨enc, none, some sig, pv, vo, sb⟩
            | none => ⟨enc, some stmt, qo.map (List.take b), pv, vo, sb⟩),
          ?_, ?_, fun r => by cases r <;> rfl⟩ <;>
          simp only [hybAct, attestRouted, routeCorrupt, routeNet, HybridFunctionality.toMachine,
            attestHybrid, StateT.run, Functor.map, StateT.map, cutSlots, bind_assoc, pure_bind] <;>
          exact congrArg (ProbOracleComp.query _ >>= ·) (funext fun r => by cases r <;> rfl)
    | tickVerify =>
      rcases pv with _ | ⟨stmt, quote⟩
      · exact Or.inl ⟨(.inr .ack, ⟨enc, pa, qo, none, vo, sb⟩), rfl, rfl⟩
      · refine Or.inr ⟨.verify stmt quote,
          fun ok => (.inr .ack, ⟨enc, pa, qo, none, some ok, sb⟩),
          fun ok => (.inr .ack, ⟨enc, pa, qo.map (List.take b), none, some ok, sb⟩),
          ?_, ?_, fun _ => rfl⟩ <;>
          simp only [hybAct, attestRouted, routeCorrupt, routeNet, HybridFunctionality.toMachine,
            attestHybrid, StateT.run, Functor.map, StateT.map, cutSlots, bind_assoc, pure_bind]

/-! ### Forger and real resources -/

private def forgeRes (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (rq : AttestResQ) (s : (List Bool × List Bool) × AttestForgeState) :
    ProbOracleComp (fun _ : Unit × List Bool => List Bool)
      (attestResSpec rq × ((List Bool × List Bool) × AttestForgeState)) :=
  ((attestForgeResource S H).handle rq).run s

private noncomputable def realRes (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (rq : AttestResQ) (keys : AttestKeys) :
    ProbOracleComp OracleSpec.empty (attestResSpec rq × AttestKeys) :=
  ((attestResource S H κ).handle rq).run keys

private theorem lowerWith_forgeRes (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (b : ℕ) (rq : AttestResQ)
    (s : (List Bool × List Bool) × AttestForgeState) :
    ProbOracleComp.lowerWith WordInterface.unitBits b (forgeRes S H rq s) =
      (fun y => (cutRes b rq y.1, y.2)) <$> forgeRes S H rq s := by
  obtain ⟨⟨pk, hk⟩, ⟨quoted, latch⟩⟩ := s
  rcases latch with _ | l <;> rcases rq with _ | stmt | ⟨stmt, quote⟩ <;>
    simp only [forgeRes, attestForgeResource, attestForgeMachine, cutRes, StateT.run,
      Option.isSome_none, Option.isSome_some, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, WordInterface.lowerQuery,
      WordInterface.unitBits, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def] <;> rfl

private theorem forgeRes_frozen (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (rq : AttestResQ) (pub : List Bool × List Bool) (f : AttestForgeState)
    (hf : f.latch.isSome) :
    forgeRes S H rq (pub, f) = pure (attestResDefault rq, (pub, f)) := by
  obtain ⟨pk, hk⟩ := pub
  rcases rq with _ | stmt | ⟨stmt, quote⟩ <;>
    simp only [forgeRes, attestForgeResource, attestForgeMachine, attestResDefault, StateT.run,
      hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_pure]

private abbrev quoteCall (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (hk sk : List Bool) (q : Unit × List Bool) :
    ProbOracleComp OracleSpec.empty (List Bool) :=
  ProbOracleComp.sample (attestSign S H hk sk (decQuoteClaim.decode q.2))

private theorem simulate_quote_forgeRes (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (sk : List Bool) (rq : AttestResQ)
    (pk hk : List Bool) (f : AttestForgeState) (hf : f.latch = none) :
    (fun y => (y.1, ({ pk := y.2.1.1, hk := y.2.1.2, sk := sk } : AttestKeys))) <$>
        ProbOracleComp.simulate (quoteCall S H hk sk) (forgeRes S H rq ((pk, hk), f)) =
      realRes S H κ rq { pk := pk, hk := hk, sk := sk } := by
  obtain ⟨quoted, latch⟩ := f
  obtain rfl : latch = none := hf
  rcases rq with _ | stmt | ⟨stmt, quote⟩ <;>
    simp only [forgeRes, realRes, attestForgeResource, attestForgeMachine, attestResource,
      quoteCall, StateT.run, Option.isSome_none, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.simulate_pure, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query,
      decQuoteClaim.decode_enc, map_eq_bind_pure_comp, bind_assoc, pure_bind,
      Function.comp_def]

/-! ### Activations of `attestRouted` over the forger and real resources -/

private def forgeAct (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool) (κ : ℕ)
    (C : Finset (Fin 2)) (q : AttestExecQ)
    (s : AttestSlots × ((List Bool × List Bool) × AttestForgeState)) :
    ProbOracleComp (fun _ : Unit × List Bool => List Bool)
      (attestExecSpec q × (AttestSlots × ((List Bool × List Bool) × AttestForgeState))) :=
  ((routeCorrupt C (attestForgeFamily S H κ C)).handle q).run s

private noncomputable def realAct (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (q : AttestExecQ)
    (s : AttestSlots × AttestKeys) :
    ProbOracleComp OracleSpec.empty (attestExecSpec q × (AttestSlots × AttestKeys)) :=
  ((corruptRouter C (piAttest S H κ C)).handle q).run s

private theorem forgeAct_eq (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (C : Finset (Fin 2)) (q : AttestExecQ) (p : AttestSlots)
    (sP : (List Bool × List Bool) × AttestForgeState) :
    forgeAct S H κ C q (p, sP) =
      (((attestRouted κ C).comp (attestForgeResource S H)).handle q).run (p, sP) :=
  routeCorrupt_comp_handle C (attestHybrid.toMachine κ C) (attestForgeResource S H) q (p, sP)

private theorem realAct_eq (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (C : Finset (Fin 2)) (q : AttestExecQ) (p : AttestSlots) (keys : AttestKeys) :
    realAct S H κ C q (p, keys) =
      (((attestRouted κ C).comp (attestResource S H κ)).handle q).run (p, keys) :=
  routeCorrupt_comp_handle C (attestHybrid.toMachine κ C) (attestResource S H κ) q (p, keys)

private theorem forgeAct_of_pure (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (C : Finset (Fin 2)) {q : AttestExecQ} {p : AttestSlots}
    {x : attestExecSpec q × AttestSlots} (h : hybAct κ C q p = pure x)
    (sP : (List Bool × List Bool) × AttestForgeState) :
    forgeAct S H κ C q (p, sP) = pure (x.1, (x.2, sP)) :=
  (forgeAct_eq S H κ C q p sP).trans
    (Machine.comp_handle_of_pure (attestRouted κ C) (attestForgeResource S H) h sP)

private theorem forgeAct_of_query (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (C : Finset (Fin 2)) {q : AttestExecQ} {p : AttestSlots} {rq : AttestResQ}
    {f : attestResSpec rq → attestExecSpec q × AttestSlots}
    (h : hybAct κ C q p = ProbOracleComp.query (spec := attestResSpec) rq >>= fun r => pure (f r))
    (sP : (List Bool × List Bool) × AttestForgeState) :
    forgeAct S H κ C q (p, sP) =
      forgeRes S H rq sP >>= fun y => pure ((f y.1).1, ((f y.1).2, y.2)) :=
  (forgeAct_eq S H κ C q p sP).trans
    (Machine.comp_handle_of_query (attestRouted κ C) (attestForgeResource S H) h sP)

private theorem realAct_of_pure (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (C : Finset (Fin 2)) {q : AttestExecQ} {p : AttestSlots}
    {x : attestExecSpec q × AttestSlots} (h : hybAct κ C q p = pure x) (keys : AttestKeys) :
    realAct S H κ C q (p, keys) = pure (x.1, (x.2, keys)) :=
  (realAct_eq S H κ C q p keys).trans
    (Machine.comp_handle_of_pure (attestRouted κ C) (attestResource S H κ) h keys)

private theorem realAct_of_query (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (C : Finset (Fin 2)) {q : AttestExecQ} {p : AttestSlots} {rq : AttestResQ}
    {f : attestResSpec rq → attestExecSpec q × AttestSlots}
    (h : hybAct κ C q p = ProbOracleComp.query (spec := attestResSpec) rq >>= fun r => pure (f r))
    (keys : AttestKeys) :
    realAct S H κ C q (p, keys) =
      realRes S H κ rq keys >>= fun y => pure ((f y.1).1, ((f y.1).2, y.2)) :=
  (realAct_eq S H κ C q p keys).trans
    (Machine.comp_handle_of_query (attestRouted κ C) (attestResource S H κ) h keys)

private theorem forgeAct_frozen (S : WordSignatureScheme) (H : List Bool → List Bool → List Bool)
    (κ : ℕ) (C : Finset (Fin 2)) (q : AttestExecQ) (p : AttestSlots)
    (pub : List Bool × List Bool) (f : AttestForgeState) (hf : f.latch.isSome) :
    ∃ x : attestExecSpec q × AttestSlots,
      forgeAct S H κ C q (p, (pub, f)) = pure (x.1, (x.2, (pub, f))) := by
  rcases hybAct_step κ C 0 q p with ⟨x, hx, -⟩ | ⟨rq, g, -, hg, -, -⟩
  · exact ⟨x, forgeAct_of_pure S H κ C hx _⟩
  · refine ⟨g (attestResDefault rq), ?_⟩
    rw [forgeAct_of_query S H κ C hg, forgeRes_frozen S H rq pub f hf, pure_bind]

private theorem simulate_quote_forgeAct (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (sk : List Bool)
    (q : AttestExecQ) (p : AttestSlots) (pk hk : List Bool) (f : AttestForgeState)
    (hf : f.latch = none) :
    (fun y : attestExecSpec q × (AttestSlots × ((List Bool × List Bool) × AttestForgeState)) =>
        let (r, slots, (pk', hk'), _) := y
        (r, (slots, ({ pk := pk', hk := hk', sk := sk } : AttestKeys)))) <$>
        ProbOracleComp.simulate (quoteCall S H hk sk) (forgeAct S H κ C q (p, ((pk, hk), f))) =
      realAct S H κ C q (p, { pk := pk, hk := hk, sk := sk }) := by
  rcases hybAct_step κ C 0 q p with ⟨x, hx, -⟩ | ⟨rq, g, -, hg, -, -⟩
  · uc_norm [forgeAct_of_pure S H κ C hx, realAct_of_pure S H κ C hx,
      ProbOracleComp.simulate_pure]
  · uc_norm [forgeAct_of_query S H κ C hg, realAct_of_query S H κ C hg,
      ← simulate_quote_forgeRes S H κ sk rq pk hk f hf, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_pure]

private theorem lowerWith_forgeAct (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (b : ℕ)
    (q : AttestExecQ) (p : AttestSlots) (sP : (List Bool × List Bool) × AttestForgeState) :
    ProbOracleComp.lowerWith WordInterface.unitBits b (forgeAct S H κ C q (cutSlots b p, sP)) =
      (fun y => (cutReply b q y.1, (cutSlots b y.2.1, y.2.2))) <$>
        forgeAct S H κ C q (p, sP) := by
  rcases hybAct_step κ C b q p with ⟨x, hx, hx'⟩ | ⟨rq, g, g', hg, hg', hcut⟩
  · uc_norm [forgeAct_of_pure S H κ C hx, forgeAct_of_pure S H κ C hx',
      ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure]
  · rw [forgeAct_of_query S H κ C hg, forgeAct_of_query S H κ C hg', ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_bind, ← ProbOracleComp.lowerWith, lowerWith_forgeRes]
    uc_norm [ProbOracleComp.simulate_pure, hcut]

/-! ### Joint step functions on `(AttestSlots, (pk, hk), AttestForgeState, queryLog)` -/

private abbrev attestExecInterface : WordInterface attestExecSpec :=
  WordInterface.exec attestPartyPort attestRealNetPort

private structure ForgeRun : Type where
  slots : AttestSlots
  pk : List Bool
  hk : List Bool
  forge : AttestForgeState
  log : List (List Bool)

private def ForgeRun.machineState (t : ForgeRun) :
    AttestSlots × ((List Bool × List Bool) × AttestForgeState) :=
  (t.slots, ((t.pk, t.hk), t.forge))

private def ForgeRun.ofStep
    (ms : AttestSlots × ((List Bool × List Bool) × AttestForgeState))
    (log : List (List Bool)) : ForgeRun :=
  let (slots, (pk, hk), forge) := ms
  { slots := slots, pk := pk, hk := hk, forge := forge, log := log }

private def ForgeRun.cut (b : ℕ) (t : ForgeRun) : ForgeRun :=
  { t with slots := cutSlots b t.slots }

private def toReal (sk : List Bool) (t : ForgeRun) : AttestSlots × AttestKeys :=
  (t.slots, { pk := t.pk, hk := t.hk, sk := sk })

private def forgeInit (pk hk : List Bool) : ForgeRun :=
  { slots := {}, pk := pk, hk := hk, forge := {}, log := [] }

private noncomputable def attestQuoteStep (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (hk sk : List Bool) (q : Unit × List Bool)
    (l : List (List Bool)) : PMF (List Bool × List (List Bool)) :=
  (attestQuoteOracle S H hk sk q l).eval

private theorem map_attestQuoteStep (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (hk sk : List Bool) {σ : Type} (u : σ)
    (m : Unit × List Bool) (l : List (List Bool)) :
    (attestQuoteStep S H hk sk m l).map (fun x => (x.1, u)) =
      (attestSign S H hk sk (decQuoteClaim.decode m.2)).eval.map (·, u) := by
  uc_norm [attestQuoteStep, attestQuoteOracle]

private noncomputable def forgeStep (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (hk sk : List Bool)
    (q : AttestExecQ) (t : ForgeRun) : PMF (attestExecSpec q × ForgeRun) :=
  (ProbOracleComp.runWith (attestQuoteStep S H hk sk)
      (forgeAct S H κ C q t.machineState) t.log).map
    fun ⟨⟨r, ms⟩, log⟩ => (r, ForgeRun.ofStep ms log)

private theorem forgeStep_frozen (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (hk sk : List Bool)
    (q : AttestExecQ) (t : ForgeRun) (ht : t.forge.latch.isSome) (a : attestExecSpec q)
    (t' : ForgeRun) (h : (a, t') ∈ (forgeStep S H κ C hk sk q t).support) :
    t'.pk = t.pk ∧ t'.hk = t.hk ∧ t'.forge = t.forge ∧ t'.log = t.log := by
  obtain ⟨p, pk, hk', f, l⟩ := t
  obtain ⟨x, hx⟩ := forgeAct_frozen S H κ C q p (pk, hk') f ht
  uc_norm [forgeStep, ForgeRun.machineState, hx, runWith_norm, PMF.support_pure,
    Set.mem_singleton_iff] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj h
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem mem_support_realAct_of_forgeStep (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (hk sk : List Bool)
    {σ : Type} (b : ℕ)
    (oracle : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool))
    (q : AttestExecQ) (t : ForgeRun) (hhk : t.hk = hk) (ht : t.forge.latch = none)
    (r : attestExecSpec q) (t' : ForgeRun) (sO : σ)
    (h : (r, t') ∈ (forgeStep S H κ C hk sk q t).support) :
    ((r, toReal sk t'), sO) ∈ (ProbOracleComp.runWith oracle
      (ProbOracleComp.lowerWith WordInterface.empty b (realAct S H κ C q (toReal sk t)))
      sO).support := by
  obtain ⟨p, pk, hk', f, l⟩ := t
  dsimp only at hhk ht
  subst hhk
  supp_cases h [forgeStep, ForgeRun.machineState] with ⟨⟨⟨res, ms⟩, l'⟩, hx, rfl, rfl⟩
  have hrun : ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith WordInterface.empty b
        (realAct S H κ C q (p, { pk := pk, hk := hk', sk := sk }))) sO =
      (ProbOracleComp.runWith (attestQuoteStep S H hk' sk)
        (forgeAct S H κ C q (p, ((pk, hk'), f))) l).map
        (fun ⟨⟨res, slots, ⟨pk', hk''⟩, _⟩, _⟩ =>
          ((res, (slots, ({ pk := pk', hk := hk'', sk := sk } : AttestKeys))), sO)) := by
    rw [← simulate_quote_forgeAct S H κ C sk q p pk hk' f ht, ProbOracleComp.lowerWith,
      ProbOracleComp.simulate_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate,
      ProbOracleComp.runWith_simulate]
    have ho : (fun q => ProbOracleComp.runWith
        (fun q => ProbOracleComp.runWith oracle (WordInterface.empty.lowerQuery b q))
        (quoteCall S H hk' sk q)) = _ :=
      funext fun _ => funext fun _ => ProbOracleComp.runWith_sample _ _ _
    rw [ho, ← ProbOracleComp.runWith_map_state (attestQuoteStep S H hk' sk) _ (fun _ => sO)
      (fun m l' => map_attestQuoteStep S H hk' sk sO m l')
      (forgeAct S H κ C q (p, ((pk, hk'), f))) l, PMF.map_comp]
    rfl
  change ((res, toReal sk (ForgeRun.ofStep ms l')), sO) ∈
    (ProbOracleComp.runWith oracle (ProbOracleComp.lowerWith WordInterface.empty b
      (realAct S H κ C q (p, { pk := pk, hk := hk', sk := sk }))) sO).support
  rw [hrun]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨((res, ms), l'), hx, rfl⟩

/-! ### The reply window does not observe the cut -/

private theorem take_partyReply_cut (b : ℕ) {n : ℕ} (hn : n ≤ b + 3) (o : Option AttestOutput) :
    (attestPartyPort.reply (o.map (cutOut b))).take n = (attestPartyPort.reply o).take n := by
  cases o with
  | none => rfl
  | some out =>
    cases out with
    | quote sig =>
      change (true :: true :: false :: sig.take b).take n = (true :: true :: false :: sig).take n
      rcases n with _ | _ | _ | k
      · rfl
      · rfl
      · rfl
      · simp only [List.take_succ_cons, List.take_take, Nat.min_eq_left (by omega : k ≤ b)]
    | installed _ | sealed _ | unsealed _ | verified _ => rfl

private theorem take_reply_cutReply {b L : ℕ} (hL : L ≤ b + 3) (q : AttestExecQ)
    (r : attestExecSpec q) :
    (attestExecInterface.reply q (cutReply b q r)).take L =
      (attestExecInterface.reply q r).take L := by
  rcases q with q | q
  · exact take_partyReply_cut b hL r
  · rcases r with o | nr
    · change (false :: attestPartyPort.reply (o.map (cutOut b))).take L =
        (false :: attestPartyPort.reply o).take L
      rcases L with _ | L
      · rfl
      · rw [List.take_succ_cons, List.take_succ_cons, take_partyReply_cut b (by omega) o]
    · rfl

private noncomputable def cutStep (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (hk sk : List Bool)
    (b L : ℕ) (q : AttestExecQ) (t : ForgeRun) : PMF (attestExecSpec q × ForgeRun) :=
  (ProbOracleComp.runWith (attestQuoteStep S H hk sk)
      (ProbOracleComp.lowerWith WordInterface.unitBits b (forgeAct S H κ C q t.machineState))
      t.log).map
    fun ⟨⟨r, ms⟩, log⟩ =>
      (attestExecInterface.decodeReply q ((attestExecInterface.reply q r).take L),
        ForgeRun.ofStep ms log)

private theorem cutStep_cutSlots (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (hk sk : List Bool)
    {b L : ℕ} (hL : L ≤ b + 3) (q : AttestExecQ) (t : ForgeRun) :
    ((forgeStep S H κ C hk sk q t).map fun x =>
        (attestExecInterface.decodeReply q ((attestExecInterface.reply q x.1).take L), x.2)).map
        (fun x => (x.1, x.2.cut b)) =
      cutStep S H κ C hk sk b L q (t.cut b) := by
  obtain ⟨p, pk, hk', f, l⟩ := t
  uc_norm [forgeStep, cutStep, ForgeRun.cut, ForgeRun.machineState, lowerWith_forgeAct,
    runWith_norm]
  refine congrArg (fun g => PMF.map g _) (funext fun ⟨⟨r, slots, pub, f'⟩, l'⟩ => ?_)
  exact Prod.ext
    (congrArg (attestExecInterface.decodeReply q) (take_reply_cutReply hL q r).symm) rfl

/-! ### Relating `attestCutForger` and `attestForgeMachine` to step-function runs -/

private theorem runWith_wordRunFrom_attestForge (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (C : Finset (Fin 2))
    (Z : Environment 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR))
    (cut cap : EnvParam → ℕ) (e : EnvParam) (hk sk : List Bool) (t : ForgeRun) :
    ProbOracleComp.runWith (attestQuoteStep S H hk sk)
        (wordRunFrom (fun κ C => routeCorrupt C (attestForgeFamily S H κ C))
          WordInterface.unitBits attestPartyPort attestRealNetPort
          (fun _ _ => attestForgeCodec) Z
          (fun e => ⟨e.secParam, cut e, C⟩) (fun e => ⟨e.secParam, cap e, e.aux⟩) e
          (attestForgeCodec.enc t.machineState)) t.log =
      (ProbOracleComp.runWith (cutStep S H e.secParam C hk sk (cut e) (cap e))
        (Z e.secParam e.aux) t).map
        fun x => ((x.1, attestForgeCodec.enc x.2.machineState), x.2.log) := by
  have step : ∀ (q : AttestExecQ) (u : ForgeRun),
      (cutStep S H e.secParam C hk sk (cut e) (cap e) q u).map
          (fun x => (x.1, (attestForgeCodec.enc x.2.machineState, x.2.log))) =
        ProbOracleComp.runWith
          (fun (cw : attestExecInterface.Channel × List Bool)
              (st : List Bool × List (List Bool)) =>
            (ProbOracleComp.runWith (attestQuoteStep S H hk sk)
              (wordHandle (fun κ C => routeCorrupt C (attestForgeFamily S H κ C))
                WordInterface.unitBits attestExecInterface (fun _ _ => attestForgeCodec)
                ⟨e.secParam, cut e, C⟩ cw st.1)
              st.2).map fun ⟨⟨r, s'⟩, l'⟩ => (r, (s', l')))
          (attestExecInterface.lowerQuery (cap e) q)
          (attestForgeCodec.enc u.machineState, u.log) := by
    intro q u
    have hw : wordHandle (fun κ C => routeCorrupt C (attestForgeFamily S H κ C))
          WordInterface.unitBits attestExecInterface (fun _ _ => attestForgeCodec)
          ⟨e.secParam, cut e, C⟩ (attestExecInterface.channel q, attestExecInterface.request q)
          (attestForgeCodec.enc u.machineState) =
        (fun res : attestExecSpec q ×
              (AttestSlots × ((List Bool × List Bool) × AttestForgeState)) =>
            (attestExecInterface.reply q res.1, attestForgeCodec.enc res.2)) <$>
          ProbOracleComp.lowerWith WordInterface.unitBits (cut e)
            (forgeAct S H e.secParam C q u.machineState) :=
      wordHandle_canonical (fun κ C => routeCorrupt C (attestForgeFamily S H κ C))
        WordInterface.unitBits attestExecInterface (fun _ _ => attestForgeCodec)
        ⟨e.secParam, cut e, C⟩ q u.machineState
    uc_norm [WordInterface.lowerQuery, runWith_norm, hw, cutStep]
  refine (ProbOracleComp.runWith_run_interpret
    (wordHandle (fun κ C => routeCorrupt C (attestForgeFamily S H κ C))
      WordInterface.unitBits attestExecInterface (fun _ _ => attestForgeCodec)
      ⟨e.secParam, cut e, C⟩)
    (attestQuoteStep S H hk sk)
    (ProbOracleComp.simulate (attestExecInterface.lowerQuery (cap e)) (Z e.secParam e.aux))
    (attestForgeCodec.enc t.machineState) t.log).trans ?_
  rw [ProbOracleComp.runWith_simulate]
  exact (congrArg (PMF.map _) (ProbOracleComp.runWith_map_state
    (cutStep S H e.secParam C hk sk (cut e) (cap e)) _
    (fun u : ForgeRun => (attestForgeCodec.enc u.machineState, u.log)) step
    (Z e.secParam e.aux) t).symm).trans (PMF.map_comp _ _ _)

private theorem map_runWith_link_attestForgeMachine (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (C : Finset (Fin 2)) (κ : ℕ)
    (pk hk sk : List Bool) (prog : ProbOracleComp attestExecSpec Bool) :
    (ProbOracleComp.runWith (attestQuoteStep S H hk sk)
        ((attestForgeMachine S H pk hk).runFrom
          ((routeCorrupt C (attestHybrid.toMachine κ C)).link prog)
          ({} : AttestForgeState)) []).map (fun ⟨⟨_, f⟩, log⟩ => (f.latch, log)) =
      (ProbOracleComp.runWith (forgeStep S H κ C hk sk) prog (forgeInit pk hk)).map
        (fun x => (x.2.forge.latch, x.2.log)) := by
  have hF : (routeCorrupt C (attestForgeFamily S H κ C)).runFrom prog
        (({} : AttestSlots), ((pk, hk), ({} : AttestForgeState))) =
      (fun ⟨⟨b, sl⟩, fs⟩ => (b, (sl, ((pk, hk), fs)))) <$>
        (attestForgeMachine S H pk hk).runFrom ((attestRouted κ C).runFrom prog {}) {} :=
    ((Machine.runFrom_map_state (routeCorrupt C (attestForgeFamily S H κ C))
      ((attestRouted κ C).comp (attestForgeMachine S H pk hk))
      (Prod.map id fun fs => ((pk, hk), fs))
      (fun q s => (routeCorrupt_comp_handle C (attestHybrid.toMachine κ C)
        (attestForgeResource S H) q _).trans
        (Machine.comp_handle_map_state (attestRouted κ C) (attestForgeResource S H)
          (attestForgeMachine S H pk hk) (fun fs => ((pk, hk), fs)) (fun _ _ => rfl) q s))
      prog ({}, {})).trans
      (congrArg (Functor.map _) (Machine.runFrom_comp (attestRouted κ C)
        (attestForgeMachine S H pk hk) prog {} {}))).trans (Functor.map_map _ _ _)
  have hstep : ProbOracleComp.runWith (attestQuoteStep S H hk sk)
        ((routeCorrupt C (attestForgeFamily S H κ C)).runFrom prog
          (({} : AttestSlots), ((pk, hk), ({} : AttestForgeState)))) [] =
      (ProbOracleComp.runWith (forgeStep S H κ C hk sk) prog (forgeInit pk hk)).map
        fun x => ((x.1, x.2.machineState), x.2.log) :=
    (ProbOracleComp.runWith_run_interpret _ _ prog _ []).trans
      ((congrArg (PMF.map _) (ProbOracleComp.runWith_map_state (forgeStep S H κ C hk sk) _
        (fun u : ForgeRun => (u.machineState, u.log)) (fun q u => by uc_norm [forgeStep]) prog
        (forgeInit pk hk)).symm).trans (PMF.map_comp _ _ _))
  rw [hF] at hstep
  have hstep' := congrArg (PMF.map fun ⟨⟨_, _, _, f⟩, log⟩ => (f.latch, log)) hstep
  uc_norm! [ProbOracleComp.runWith_map, runWith_norm] at hstep'
  uc_norm [Machine.link, routeCorrupt, HybridFunctionality.toMachine, attestHybrid, runWith_norm]
  exact hstep'

/-! ### Comparison and computational UC closeness -/

private theorem toReal_forgeInit_mem_support (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2))
    {keys : AttestKeys} (hkeys : keys ∈ (attestKeyGen S κ).eval.support) :
    toReal keys.sk (forgeInit keys.pk keys.hk) ∈
      (corruptRouter C (piAttest S H κ C)).init.eval.support := by
  have h : (corruptRouter C (piAttest S H κ C)).init.eval =
      (attestKeyGen S κ).eval.map fun k => (({} : AttestSlots), k) := by
    uc_norm [corruptRouter, piAttest, HybridFunctionality.close, HybridFunctionality.toMachine,
      Machine.comp, attestHybrid, attestResource]
  rw [h]
  exact (PMF.mem_support_map_iff _ _ _).mpr ⟨keys, hkeys, rfl⟩

private theorem forgeRes_pub_eq (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (hk sk : List Bool) (rq : AttestResQ)
    (pub : List Bool × List Bool) (f : AttestForgeState) (l : List (List Bool))
    {res : attestResSpec rq} {pub' : List Bool × List Bool} {f' : AttestForgeState}
    {l' : List (List Bool)}
    (hx : ((res, (pub', f')), l') ∈
      (ProbOracleComp.runWith (attestQuoteStep S H hk sk) (forgeRes S H rq (pub, f)) l).support) :
    pub' = pub := by
  obtain ⟨pk, hk0⟩ := pub
  obtain ⟨quoted, _ | lf⟩ := f <;> rcases rq with _ | stmt | ⟨stmt, quote⟩ <;>
    simp only [forgeRes, attestForgeResource, attestForgeMachine, StateT.run,
      Option.isSome_none, Option.isSome_some, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, ProbOracleComp.runWith_pure,
      ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query] at hx <;>
    supp_cases hx <;> rfl

private theorem forgeStep_hk_eq (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (κ : ℕ) (C : Finset (Fin 2)) (hk sk : List Bool)
    (q : AttestExecQ) (t : ForgeRun) {a : attestExecSpec q} {t' : ForgeRun}
    (h : (a, t') ∈ (forgeStep S H κ C hk sk q t).support) :
    t'.hk = t.hk := by
  obtain ⟨p, pk, hk', f, l⟩ := t
  rcases hybAct_step κ C 0 q p with ⟨x, hx, -⟩ | ⟨rq, g, -, hg, -, -⟩
  · supp_cases h [forgeStep, ForgeRun.machineState, forgeAct_of_pure S H κ C hx, runWith_norm]
    rfl
  · supp_cases h [forgeStep, ForgeRun.machineState] with ⟨⟨⟨r, ms⟩, l'⟩, hmem, -, rfl⟩
    supp_cases hmem [forgeAct_of_query S H κ C hg, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_pure] with ⟨⟨⟨res, pub', f'⟩, l''⟩, hr, ⟨-, rfl⟩, -⟩
    have hpub : pub' = (pk, hk') := forgeRes_pub_eq S H hk sk rq (pk, hk') f l hr
    subst hpub
    rfl

private theorem map_runWith_cutStep (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (C : Finset (Fin 2)) (κ : ℕ)
    (keys : AttestKeys) {b L : ℕ} {σ : Type}
    {oracle : WordInterface.empty.Channel × List Bool → StateT σ PMF (List Bool)} {sO : σ}
    {prog : ProbOracleComp attestExecSpec Bool}
    (hfit : RepliesFitOn (corruptRouter C (piAttest S H κ C)) WordInterface.empty
      attestExecInterface b L oracle prog (toReal keys.sk (forgeInit keys.pk keys.hk)) sO) :
    (ProbOracleComp.runWith (cutStep S H κ C keys.hk keys.sk L L) prog
        (forgeInit keys.pk keys.hk)).map (fun x => (x.2.forge.latch, x.2.log)) =
      (ProbOracleComp.runWith (forgeStep S H κ C keys.hk keys.sk) prog
        (forgeInit keys.pk keys.hk)).map (fun x => (x.2.forge.latch, x.2.log)) := by
  have hcut : _ = ProbOracleComp.runWith (cutStep S H κ C keys.hk keys.sk L L) prog
        (forgeInit keys.pk keys.hk) :=
    ProbOracleComp.runWith_map_state
      (fun q t => (forgeStep S H κ C keys.hk keys.sk q t).map fun x =>
        (attestExecInterface.decodeReply q ((attestExecInterface.reply q x.1).take L), x.2))
      (cutStep S H κ C keys.hk keys.sk L L) (ForgeRun.cut L)
      (fun q t => cutStep_cutSlots S H κ C keys.hk keys.sk (Nat.le_add_right L 3) q t) prog
      (forgeInit keys.pk keys.hk)
  rw [← hcut, PMF.map_comp]
  exact hfit.map_runWith_window_of_frozen attestExecInterface (forgeStep S H κ C keys.hk keys.sk)
    (fun t => t.hk = keys.hk) (fun t => t.forge.latch = none) (toReal keys.sk)
    (fun t => (t.forge.latch, t.log))
    (fun q t hhk _ _ h => (forgeStep_hk_eq S H κ C keys.hk keys.sk q t h).trans hhk)
    (fun q t hhk hl r t' sO' h =>
      mem_support_realAct_of_forgeStep S H κ C keys.hk keys.sk b oracle q t hhk hl r t' sO' h)
    (fun q t hl r t' h => by
      obtain ⟨_, _, hf', hl'⟩ :=
        forgeStep_frozen S H κ C keys.hk keys.sk q t (Option.ne_none_iff_isSome.mp hl) r t' h
      rw [hf', hl']
      exact ⟨hl, rfl⟩)
    (forgeInit keys.pk keys.hk) rfl rfl rfl

private theorem runWith_attestCutForger (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) (C : Finset (Fin 2))
    (Z : Environment 2 AttestInput AttestOutput (RoutedNetQ 2 AttestInput AttestNetQ)
      (RoutedNetR AttestOutput AttestNetR))
    (draw : Computational.Sampler) (cap : EnvParam → ℕ) (κ : ℕ) (keys : AttestKeys) :
    ProbOracleComp.runWith (attestQuoteStep S H keys.hk keys.sk)
        (attestCutForger S H C Z draw cap cap κ (encAttestPubKey (keys.pk, keys.hk))) [] =
      (draw κ).eval.bind fun z =>
        (ProbOracleComp.runWith (cutStep S H κ C keys.hk keys.sk (cap ⟨κ, 0, z⟩) (cap ⟨κ, 0, z⟩))
          (Z κ z) (forgeInit keys.pk keys.hk)).map fun x =>
            (x.2.forge.latch.getD ({ eid := [], prog := [], inp := [], out := [] }, []),
              x.2.log) := by
  dsimp only [attestCutForger]
  rw [decAttestPubKey.decode_enc]
  uc_norm [runWith_norm]
  refine congrArg _ (funext fun z => ?_)
  have hr := runWith_wordRunFrom_attestForge S H C Z cap cap ⟨κ, 0, z⟩ keys.hk keys.sk
    (forgeInit keys.pk keys.hk)
  dsimp only [ForgeRun.machineState, forgeInit] at hr
  rw [hr]
  uc_norm [attestForgeCodec.decode_enc]

/-- **Honest-platform (`0 ∉ C`) concrete UC advantage bound:** for every adversary `A`,
environment `Z`, auxiliary-input sampler `draw`, corruption set `C` with `0 ∉ C`, and reply cap
`cap` covering the encoded replies of `corruptRouter C (piAttest S H)` along
`absorbAdversary C A Z` (`RepliesFitOn`, as supplied by `Computational.ProtocolCap`), the
distinguishing advantage between `piAttest S H` and `fplatQuote` with `compSim (attestSim S H) A`
is at most the winning probability of the strict oracle-PPT cut forger `attestCutForger` in
`quoteForgeGame S H`. -/
theorem advantage_piAttest_le_quoteForge (S : WordSignatureScheme)
    (H : List Bool → List Bool → List Bool) {AdvQ AdvR : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR AdvQ AdvR)
    {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∉ C)
    (Z : Environment 2 AttestInput AttestOutput AdvQ AdvR)
    (draw : Computational.Sampler) (cap : EnvParam → ℕ)
    (hfit : ∀ (e : EnvParam) (State : Type)
      (oracle : WordInterface.empty.Channel × List Bool → StateT State PMF (List Bool))
      (sO : State) (s0 : (corruptRouter C (piAttest S H e.secParam C)).State),
      s0 ∈ (corruptRouter C (piAttest S H e.secParam C)).init.eval.support →
      RepliesFitOn (corruptRouter C (piAttest S H e.secParam C)) WordInterface.empty
        (WordInterface.exec attestPartyPort attestRealNetPort) e.replyBound (cap e) oracle
        (absorbAdversary C A Z e.secParam e.aux) s0 sO)
    (κ : ℕ) :
    Game.advantage (Computational.sampled (exec (piAttest S H) A C Z) draw κ)
        (Computational.sampled
          (exec fplatQuote.toProtocol (compSim (attestSim S H) A) C Z) draw κ) ≤
      Game.succProbability (quoteForgeGame S H
        (attestCutForger S H C (absorbAdversary C A Z) draw cap cap) κ).eval := by
  refine ENNReal.coe_le_coe.mp ?_
  rw [Game.coe_succProbability_ennreal, ← Game.closeTo_iff_coe_advantage_le]
  refine (CloseTo.bind_right_tsum (draw κ).eval fun z _ =>
    closeTo_exec_piAttest_of_notMem S H A h0 Z κ z).mono (le_of_eq ?_)
  rw [← PMF.bind_apply]
  refine congrArg (fun p : PMF Bool => p true) (Eq.symm ?_)
  simp only [quoteForgeGame, runAttestQuoteOracle, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  refine (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_).trans (by pmf_swap with z; rfl)
  let evalCand (a : (QuoteClaim × List Bool) × List (List Bool)) : Bool :=
    !a.2.any (fun raw => decQuoteClaim.decode raw == a.1.1) &&
      attestVerify S H keys.hk keys.pk a.1.1 a.1.2
  change (ProbOracleComp.runWith (attestQuoteStep S H keys.hk keys.sk) _ []).map evalCand = _
  rw [runWith_attestCutForger, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun z => ?_)
  have hcore := (map_runWith_cutStep S H C κ keys (b := 0) (L := cap ⟨κ, 0, z⟩)
    (hfit ⟨κ, 0, z⟩ Unit (fun _ _ => PMF.pure ([], ())) () _
      (toReal_forgeInit_mem_support S H κ C hkeys))).trans
    (map_runWith_link_attestForgeMachine S H C κ keys.pk keys.hk keys.sk _).symm
  let check (y : Option (QuoteClaim × List Bool) × List (List Bool)) :=
    evalCand (y.1.getD ({ eid := [], prog := [], inp := [], out := [] }, []), y.2)
  exact (PMF.map_comp _ _ _).trans ((PMF.map_comp (fun x : Bool × ForgeRun =>
    (x.2.forge.latch, x.2.log)) _ check).symm.trans
    ((congrArg (PMF.map check) hcore).trans (PMF.map_comp _ _ _)))

/-- **Computational UC closeness (`piAttest S H` vs `fplatQuote`):** under signature `EUF-CMA` and
polynomial-time collision resistance of `H`, the real execution `exec (piAttest S H) A C Z` and the
ideal execution `exec fplatQuote.toProtocol (compSim (attestSim S H) A) C Z` are computationally
close whenever `absorbAdversary C A Z` is strict-PPT (`hZ`) and has capped protocol replies
(`Computational.ProtocolCap`).

When the platform is corrupted (`0 ∈ C`), the two executions have identical output distributions
(`eval_exec_piAttest_of_mem`); when the platform is honest (`0 ∉ C`), the advantage is bounded
directly by the strict oracle-PPT cut forger `attestCutForger` (`advantage_piAttest_le_quoteForge`,
`isOraclePPT_attestCutForger`), and is therefore negligible by
`quoteUnforgeable_of_eufCma_collisionResistant`. -/
theorem attest_close (S : WordSignatureScheme) (hS : S.EUFCMA)
    (H : List Bool → List Bool → List Bool) (hCR : CollisionResistant H)
    (hH : ComputableInPolyTime (fun p : List Bool × List Bool => H p.1 p.2)
      (encProd encBits encBits) encBits)
    {Q R : Type}
    (A : ExecAdversary 2 AttestInput AttestOutput AttestNetQ AttestNetR Q R)
    (C : Finset (Fin 2))
    (Z : Environment 2 AttestInput AttestOutput Q R)
    (hZ : (absorbAdversary C A Z).IsPPT attestPartyPort attestRealNetPort)
    (hfit : Computational.ProtocolCap attestPartyPort attestNetPort (piAttest S H) A C Z) :
    Computational.Close (exec (piAttest S H) A C Z)
      (exec fplatQuote.toProtocol (compSim (attestSim S H) A) C Z) := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact Computational.Close.of_eval_eq (eval_exec_piAttest_of_mem S H A h0 Z)
  · obtain ⟨cap, hcap, fit⟩ := hfit
    have hq := quoteUnforgeable_of_eufCma_collisionResistant hS hCR hH
    intro draw hdraw
    have hneg : Negligible fun κ =>
        Game.succProbability (quoteForgeGame S H
          (attestCutForger S H C (absorbAdversary C A Z) draw cap cap) κ).eval := by
      simpa only [Game.advantage_pure_false] using
        hq (attestCutForger S H C (absorbAdversary C A Z) draw cap cap)
          (isOraclePPT_attestCutForger S H hH C hZ hdraw hcap hcap)
    exact negligible_of_le hneg fun κ =>
      advantage_piAttest_le_quoteForge S H A h0 Z draw cap fit κ

end Cslib.Crypto.Protocols.UC.Attestation
