/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCVOPRF.IdealModel
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCOPRF.Unified
public import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.GhostKernel
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Unified Flagged Execution Model & Ideal Coupling for Verifiable `2HashDH` UC VOPRF

This module defines the shared flagged transition kernel
`OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k isReal)` over `VOPRFUnifiedState F d`
for all static corruption sets `C : Finset (Fin 2)` and couples the function-table ideal execution
`voprfIdealFnHandler` (`IdealModel.lean`) to its ideal (`isReal = false`) branch:

* `VOPRFUnifiedState`, `voprfInitUnifiedState`, `IsForgingChal`, `stepVHChalFlagged`,
  `voprfUnifiedROStep`, `voprfUnifiedStep`, `voprfUnifiedUnflagged`: unified state and flagged
  transition kernel parameterizing both real (`isReal = true`) and ideal (`isReal = false`)
  executions. The `stepBad` flag captures three explicit bad events:
  1. **Corrupted-server Fiat–Shamir DLEQ forgery (`0 ∈ C ∧ 1 ∉ C`):** a fresh `H_chal(d, tr)`
     query returns the unique forging challenge satisfying `IsForgingChal F d tr cz`, or a
     `deliverToClient` query passes verification with `unblindWord F d (.ofUnit rSim) b ≠ pk`.
  2. **Honest-server DLEQ ZK programming collision (`0 ∉ C`):** `deliverToServer` samples a
     prover commitment `r` whose transcript `dleqCommitTranscript F d pk a b r` was already
     present in `s.hChal`.
  3. **Honest-server DH `H₂` query (`0 ∉ C`):** a fresh `H₂(x, u)` query hits
     `u = (k * t) • g` when either `1 ∉ C` or `s.allowed ≤ s.used`.
* `isForgingChal_subsingleton` & `isForgingChal_of_unblind_ne`: algebraic soundness bridges
  connecting `IsForgingChal` directly to `dleq_false_statement_unique_chal` (`Protocol.lean`).
* `voprfUnifiedStep_eq_of_bothCorrupt`: when both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`), the
  real and ideal unified kernels coincide identically.
* `voprfUnified_identicalUntilBad`: for every `C`, `withBadFlag (voprfUnifiedStep ... true)` and
  `withBadFlag (voprfUnifiedStep ... false)` satisfy `ProbOracleComp.IdenticalUntilBad` up to
  `OracleComp.FlagBad`.
* `eval_voprfIdealFn_eq_unified`: for every `C`, `d`, and `k`, `voprfIdealFnHandler` has the exact
  same output distribution as `withBadFlag (voprfUnifiedStep F outBits κ C d k false)`.

These definitions and couplings are original proof-engineering constructions in the local
call-bounded, pull-based, static-corruption, programmable-RO UC model (adapted to the
[BonehShoup2023] Theorem 4.7 game-hopping interface; no cited theorem is claimed). The real-side
coupling (`eval_voprfRealFn_eq_unified`) and concrete UC security bounds (`advantage_voprf_le_bad`,
corrupted-server Fiat–Shamir DLEQ soundness, and honest-server ZK collision) are proved in
`CslibFrontier/Crypto/Protocols/UC/Constructions/UCVOPRF/Security.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.VOPRF.VOPRFUnifiedState`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfInitUnifiedState`,
  `Cslib.Crypto.Protocols.UC.VOPRF.IsForgingChal`,
  `Cslib.Crypto.Protocols.UC.VOPRF.stepVHChalFlagged`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfUnifiedROStep`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfUnifiedStep`,
  `Cslib.Crypto.Protocols.UC.VOPRF.voprfUnifiedUnflagged`.

## Main results

* `Cslib.Crypto.Protocols.UC.VOPRF.isForgingChal_subsingleton`
* `Cslib.Crypto.Protocols.UC.VOPRF.isForgingChal_of_unblind_ne`
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfUnifiedStep_eq_of_bothCorrupt`
* `Cslib.Crypto.Protocols.UC.VOPRF.voprfUnified_identicalUntilBad`
* `Cslib.Crypto.Protocols.UC.VOPRF.eval_voprfIdealFn_eq_unified`

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Theorem 4.7 (`IdenticalUntilBad`), Section 11.6.3 (pp. 454–456), and Section 19.5.2 (pp. 777–778).
* [D. Chaum, T. P. Pedersen, *Wallet Databases with Observers*][ChaumPedersen1992] (locator not
  verified): DLEQ proof of equality of discrete logarithms.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: static-corruption UC execution.
* IETF RFC 9497 (2023), mode `0x01` (VOPRF; locator not verified): protocol background.
-/

public section

namespace Cslib.Crypto.Protocols.UC.VOPRF

open Probability
open Cslib.Crypto Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.OPRF

/-! ### Unified state and DLEQ forgery predicate -/

/-- Shared function-table state for real (`isReal = true`) and ideal (`isReal = false`) executions
of the verifiable `2HashDH` VOPRF protocol across all static corruption sets `C`. -/
structure VOPRFUnifiedState (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  /-- Committed server public key (`some (k • g)` from init when `0 ∉ C`; write-once when
  `0 ∈ C`). -/
  committedKey : Option (List Bool) := none
  /-- Server-authorized tickets. -/
  allowed : ℕ := 0
  /-- Ideal VOPRF ticket counter (tracks consumed client evaluations when `C = {1}`). -/
  used : ℕ := 0
  /-- Number of blinded requests answered by the honest server (`deliverToServer`). -/
  serverUsed : ℕ := 0
  /-- Pending honest-client session `(input, r_sim)`. -/
  pending : Option (List Bool × (ZMod (F.order d))ˣ) := none
  /-- Pending honest-server outgoing response `(b, π)`. -/
  resp : Option VOPRFServerResp := none
  /-- Ready honest-client digest. -/
  ready : Option ℕ := none
  /-- Trapdoor `H₁(d, x)` unit table (`H₁(d, x) = t • g`). -/
  h1 : List Bool → Option (ZMod (F.order d))ˣ := fun _ => none
  /-- Direct adversary / corrupted-party `H₂(x, u)` cache. -/
  h2 : List Bool × List Bool → Option ℕ := fun _ => none
  /-- Programmable `H_chal(d, tr)` challenge table. -/
  hChal : DLEQTranscript → Option (ZMod (F.order d)) := fun _ => none
  /-- Lazy `H₁(d', x)` / `H_chal(d', tr)` table for `d' ≠ d`. -/
  roOther : VOPRFROQuery F → Option VOPRFROValue := fun _ => none
  /-- Lazy `fvoprf` random-function table `(keyTag?, x) ↦ digest`. -/
  table : Option (List Bool) × List Bool → Option ℕ := fun _ => none

/-- Componentwise extensionality for `VOPRFUnifiedState F d`. -/
theorem VOPRFUnifiedState.ext {F : DecodablePrimeOrderGroupFamily} {d : F.Desc}
    {s₁ s₂ : VOPRFUnifiedState F d} (h₁ : s₁.committedKey = s₂.committedKey)
    (h₂ : s₁.allowed = s₂.allowed) (h₃ : s₁.used = s₂.used)
    (h₄ : s₁.serverUsed = s₂.serverUsed) (h₅ : s₁.pending = s₂.pending)
    (h₆ : s₁.resp = s₂.resp) (h₇ : s₁.ready = s₂.ready) (h₈ : s₁.h1 = s₂.h1)
    (h₉ : s₁.h2 = s₂.h2) (h₁₀ : s₁.hChal = s₂.hChal) (h₁₁ : s₁.roOther = s₂.roOther)
    (h₁₂ : s₁.table = s₂.table) : s₁ = s₂ := by
  cases s₁; cases s₂
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂; rfl

/-- Initial `VOPRFUnifiedState` for corruption set `C`, group `d`, and server secret `k`. -/
@[expose] def voprfInitUnifiedState (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) : VOPRFUnifiedState F d :=
  if (0 : Fin 2) ∈ C then {} else { committedKey := some (F.encode d (k • F.generator d)) }

/-- A Fiat–Shamir challenge `c : ZMod (F.order d)` is a **forging challenge** for transcript `tr`
if `tr` encodes valid group elements `(PK, A, B, T₁, T₂)` for a **false** DLEQ statement
(`B ≠ dlog_g(PK) • A`) yet admits a response `s` satisfying `s • g + c • PK = T₁` and
`s • A + c • B = T₂`. -/
@[expose] def IsForgingChal (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (tr : DLEQTranscript) (c : ZMod (F.order d)) : Prop :=
  ∃ PK A B T₁ T₂ : F.Carrier d,
    tr.pk = F.encode d PK ∧ tr.blinded = F.encode d A ∧ tr.evaluated = F.encode d B ∧
    tr.commitG = F.encode d T₁ ∧ tr.commitA = F.encode d T₂ ∧
    B ≠ dlogCarrier F d PK • A ∧
    ∃ s : ZMod (F.order d), s • F.generator d + c • PK = T₁ ∧ s • A + c • B = T₂

/-- **Algebraic uniqueness of forging challenges:** for every fixed transcript `tr`, at most one
challenge `c : ZMod (F.order d)` satisfies `IsForgingChal F d tr c`. -/
theorem isForgingChal_subsingleton (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (tr : DLEQTranscript) : {c : ZMod (F.order d) | IsForgingChal F d tr c}.Subsingleton := by
  rintro c₁ ⟨PK₁, A₁, B₁, T₁₁, T₂₁, hpk₁, ha₁, hb₁, ht₁₁, ht₂₁, hfalse₁, s₁, h1a, h1b⟩
  rintro c₂ ⟨PK₂, A₂, B₂, T₁₂, T₂₂, hpk₂, ha₂, hb₂, ht₁₂, ht₂₂, _, s₂, h2a, h2b⟩
  have hPK : PK₁ = PK₂ := F.encode_injective d (hpk₁.symm.trans hpk₂)
  have hA : A₁ = A₂ := F.encode_injective d (ha₁.symm.trans ha₂)
  have hB : B₁ = B₂ := F.encode_injective d (hb₁.symm.trans hb₂)
  have hT1 : T₁₁ = T₁₂ := F.encode_injective d (ht₁₁.symm.trans ht₁₂)
  have hT2 : T₂₁ = T₂₂ := F.encode_injective d (ht₂₁.symm.trans ht₂₂)
  subst hPK hA hB hT1 hT2
  have hsk : dlogCarrier F d PK₁ • F.generator d = PK₁ := dlogCarrier_smul_eq F d PK₁
  exact dleq_false_statement_unique_chal F d hfalse₁
    ⟨by simpa only [hsk] using h1a, h1b⟩ ⟨by simpa only [hsk] using h2a, h2b⟩

/-- If an adversary supplies a valid group-element response `resp` for valid `pk` and blinded word
`rSim • g` whose unblinded key `rSim⁻¹ • resp.evalElem` disagrees with `pk`, then any challenge
`cz` matching `resp.proof.chal` on `dleqVerifyTranscript` must satisfy `IsForgingChal`. -/
theorem isForgingChal_of_unblind_ne (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    {pk : List Bool} (hpk : F.isElem (d, pk) = true) (rSim : (ZMod (F.order d))ˣ)
    {resp : VOPRFServerResp} (hb : F.isElem (d, resp.evalElem) = true)
    {cz : ZMod (F.order d)} (hch : cz.val = resp.proof.chal)
    (hne : unblindWord F d (.ofUnit rSim) resp.evalElem ≠ pk) :
    IsForgingChal F d
      (dleqVerifyTranscript F d pk (F.encode d (rSim • F.generator d)) resp.evalElem resp.proof)
      cz := by
  obtain ⟨PK, -, rfl⟩ := F.exists_decode_eq_some_of_isElem hpk
  obtain ⟨B, -, hBenc⟩ := F.exists_decode_eq_some_of_isElem hb
  let A : F.Carrier d := rSim • F.generator d
  let s : ZMod (F.order d) := (resp.proof.resp : ZMod (F.order d))
  refine ⟨PK, A, B, s • F.generator d + cz • PK, s • A + cz • B, rfl, rfl, hBenc.symm, ?_, ?_, ?_,
    s, rfl, rfl⟩
  · simp only [dleqVerifyTranscript, ← hch, F.smul_encode, F.add_encode, ZMod.natCast_zmod_val, s]
  · simp only [dleqVerifyTranscript, ← hch, ← hBenc, F.smul_encode, F.add_encode,
      ZMod.natCast_zmod_val, A, s]
  · intro heq
    apply hne
    have hB : B = (rSim : ZMod (F.order d)) • PK := by
      calc B = dlogCarrier F d PK • ((rSim : ZMod (F.order d)) • F.generator d) := by
                simpa only [A, Units.smul_def] using heq
        _ = (dlogCarrier F d PK * (rSim : ZMod (F.order d))) • F.generator d := by rw [smul_smul]
        _ = ((rSim : ZMod (F.order d)) * dlogCarrier F d PK) • F.generator d := by rw [mul_comm]
        _ = (rSim : ZMod (F.order d)) • (dlogCarrier F d PK • F.generator d) := by rw [smul_smul]
        _ = (rSim : ZMod (F.order d)) • PK := by rw [dlogCarrier_smul_eq]
    rw [← hBenc, hB, unblindWord_ofUnit_encode, Units.smul_def, smul_smul, Units.inv_mul,
      one_smul]

/-! ### Unified flagged transition kernel (`voprfUnifiedStep`) -/

open Classical in
/-- Flagged lazy `H_chal(d, tr)` lookup/sampling step: returns `((cz, hChal'), stepBad)` where
`stepBad` fires when a fresh sample hits a forging challenge under corrupted server (`0 ∈ C ∧
1 ∉ C`). -/
@[expose] noncomputable def stepVHChalFlagged (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (tr : DLEQTranscript)
    (hChal : DLEQTranscript → Option (ZMod (F.order d))) :
    PMF ((ZMod (F.order d) × (DLEQTranscript → Option (ZMod (F.order d)))) × Bool) :=
  match hChal tr with
  | some cz => PMF.pure ((cz, hChal), false)
  | none => (PMF.uniformOfFintype (ZMod (F.order d))).map fun cz =>
      ((cz, Function.update hChal tr (some cz)),
        decide ((0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C ∧ IsForgingChal F d tr cz))

open Classical in
/-- Forgetting the bad flag of `stepVHChalFlagged` recovers `stepVHChalFn`. -/
theorem stepVHChalFlagged_map_fst (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (tr : DLEQTranscript) (hChal : DLEQTranscript → Option (ZMod (F.order d))) :
    (stepVHChalFlagged F C d tr hChal).map Prod.fst = stepVHChalFn F d tr hChal := by
  unfold stepVHChalFlagged stepVHChalFn
  cases h : hChal tr with
  | some cz => simp [RandomOracle.answer, h]
  | none =>
    rw [RandomOracle.answer_of_none _ _ tr h, PMF.map_comp]
    rfl

open Classical in
/-- Unified random-oracle transition kernel returning `(reply, (nextState, stepBad))`. -/
@[expose] noncomputable def voprfUnifiedROStep (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (isReal : Bool) (roQ : VOPRFROQuery F) (s : VOPRFUnifiedState F d) :
    PMF (VOPRFROValue × (VOPRFUnifiedState F d × Bool)) :=
  match roQ with
  | .hashGroup d' x =>
    if F.encDesc d' == F.encDesc d then
      (stepH1Fn F d x s.h1).map fun (t, h1') =>
        (.groupElem (F.encode d (t • F.generator d)), ({ s with h1 := h1' }, false))
    else
      (stepVROOtherFn F outBits κ (.hashGroup d' x) s.roOther).map fun (v, ro') =>
        (v, ({ s with roOther := ro' }, false))
  | .hashChal d' tr =>
    if F.encDesc d' == F.encDesc d then
      (stepVHChalFlagged F C d tr s.hChal).map fun ((cz, hChal'), bad) =>
        (.chal cz.val, ({ s with hChal := hChal' }, bad))
    else
      (stepVROOtherFn F outBits κ (.hashChal d' tr) s.roOther).map fun (v, ro') =>
        (v, ({ s with roOther := ro' }, false))
  | .hashOut x u => match s.h2 (x, u) with
    | some y => PMF.pure (.digest y, (s, false))
    | none =>
      if (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C then
        if F.isElem (d, u) then
          (stepH1Fn F d x s.h1).bind fun (t, h1') =>
            (stepTableFn outBits κ (some (unblindWord F d (.ofUnit t) u), x) s.table).map
              fun (y, tab') => (.digest y, ({ s with
                h1 := h1', table := tab', h2 := Function.update s.h2 (x, u) (some y) }, false))
        else
          (dyadicSample outBits κ).eval.map fun y =>
            (.digest y, ({ s with h2 := Function.update s.h2 (x, u) (some y) }, false))
      else if (0 : Fin 2) ∉ C then
        (stepH1Fn F d x s.h1).bind fun (t, h1') =>
          if u == F.encode d ((k * t) • F.generator d) then
            if (1 : Fin 2) ∈ C ∧ s.used < s.allowed then
              (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
                (.digest y, ({ s with
                  used := s.used + 1, h1 := h1', table := tab',
                  h2 := Function.update s.h2 (x, u) (some y) }, false))
            else if isReal then
              (stepTableFn outBits κ (none, x) s.table).map fun (y, tab') =>
                (.digest y, ({ s with
                  h1 := h1', table := tab', h2 := Function.update s.h2 (x, u) (some y) }, true))
            else
              (dyadicSample outBits κ).eval.map fun y =>
                (.digest y, ({ s with
                  h1 := h1', h2 := Function.update s.h2 (x, u) (some y) }, true))
          else
            (dyadicSample outBits κ).eval.map fun y =>
              (.digest y, ({ s with
                h1 := h1', h2 := Function.update s.h2 (x, u) (some y) }, false))
      else
        (dyadicSample outBits κ).eval.map fun y =>
          (.digest y, ({ s with h2 := Function.update s.h2 (x, u) (some y) }, false))

open Classical in
/-- Unified execution transition kernel for `withBadFlag` across all corruption sets `C`. -/
@[expose] noncomputable def voprfUnifiedStep (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (isReal : Bool) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      VOPRFUnifiedState F d → PMF (VOPRFExecSpec F q × (VOPRFUnifiedState F d × Bool))
  | .inl (i, x), s =>
    if i ∈ C then PMF.pure (none, (s, false))
    else if i = 0 then match x with
      | .params => PMF.pure (s.committedKey.map (.params d), (s, false))
      | .allow => PMF.pure (none, ({ s with allowed := s.allowed + 1 }, false))
      | .serverEval inp =>
        (stepH1Fn F d inp s.h1).bind fun (_, h1') =>
          (stepTableFn outBits κ (none, inp) s.table).map fun (y, tab') =>
            (some (.value y), ({ s with h1 := h1', table := tab' }, false))
      | .eval _ | .poll => PMF.pure (none, (s, false))
    else match x with
      | .params => PMF.pure (s.committedKey.map (.params d), (s, false))
      | .eval inp => match s.pending with
        | none =>
          (stepH1Fn F d inp s.h1).bind fun (_, h1') =>
            (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim =>
              (none, ({ s with h1 := h1', pending := some (inp, rSim), ready := none }, false))
        | some _ => PMF.pure (none, (s, false))
      | .poll => PMF.pure (s.ready.map .value, (s, false))
      | .serverEval _ | .allow => PMF.pure (none, (s, false))
  | .inr (.inl _), s => PMF.pure (.inl none, (s, false))
  | .inr (.inr (.inl netQ)), s => match netQ with
    | .readParams => PMF.pure (.inr (.inl (.params d s.committedKey)), (s, false))
    | .registerKey pk =>
      if (0 : Fin 2) ∈ C ∧ s.committedKey.isNone ∧ F.isElem (d, pk) = true then
        PMF.pure (.inr (.inl .ack), ({ s with committedKey := some pk }, false))
      else PMF.pure (.inr (.inl .ack), (s, false))
    | .readBlinded =>
      PMF.pure (.inr (.inl (.blinded (s.pending.map fun p => F.encode d (p.2 • F.generator d)))),
        (s, false))
    | .readResponse => PMF.pure (.inr (.inl (.response s.resp)), (s, false))
    | .deliverToServer a => match s.committedKey with
      | none => PMF.pure (.inr (.inl .ack), (s, false))
      | some pk =>
        if allowVDeliverToServer F C d s.serverUsed s.allowed s.resp
            (s.pending.map fun p => F.encode d (p.2 • F.generator d)) a then
          let b := F.smul (d, k.val, a)
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
            let tr := dleqCommitTranscript F d pk a b r
            match s.hChal tr with
            | none =>
              (PMF.uniformOfFintype (ZMod (F.order d))).map fun cz =>
                let π : DLEQProof := { chal := cz.val, resp := dleqRespond F d r cz k }
                (.inr (.inl .ack), ({ s with
                  hChal := Function.update s.hChal tr (some cz)
                  resp := some { evalElem := b, proof := π }
                  serverUsed := s.serverUsed + 1 }, false))
            | some cz₀ =>
              if isReal then
                let π : DLEQProof := { chal := cz₀.val, resp := dleqRespond F d r cz₀ k }
                PMF.pure (.inr (.inl .ack), ({ s with
                  resp := some { evalElem := b, proof := π }
                  serverUsed := s.serverUsed + 1 }, true))
              else
                (PMF.uniformOfFintype (ZMod (F.order d))).map fun cz =>
                  let π : DLEQProof := { chal := cz.val, resp := dleqRespond F d r cz k }
                  (.inr (.inl .ack), ({ s with
                    resp := some { evalElem := b, proof := π }
                    serverUsed := s.serverUsed + 1 }, true))
        else PMF.pure (.inr (.inl .ack), (s, false))
    | .deliverToClient resp => match s.committedKey, s.pending with
      | some pk, some (inp, rSim) =>
        if allowVDeliverToClient F C d s.resp resp then
          let tr := dleqVerifyTranscript F d pk (F.encode d (rSim • F.generator d))
            resp.evalElem resp.proof
          (stepVHChalFlagged F C d tr s.hChal).bind fun ((cz, hChal'), badH) =>
            let s₁ := { s with hChal := hChal' }
            if cz.val == resp.proof.chal then
              if (0 : Fin 2) ∈ C then
                if unblindWord F d (.ofUnit rSim) resp.evalElem == pk then
                  (stepTableFn outBits κ (some pk, inp) s.table).map fun (y, tab') =>
                    (.inr (.inl .ack), ({ s₁ with
                      pending := none, ready := some y, table := tab' }, badH))
                else if isReal then
                  let w := unblindWord F d (.ofUnit rSim) resp.evalElem
                  (stepTableFn outBits κ (some w, inp) s.table).map fun (y, tab') =>
                    (.inr (.inl .ack), ({ s₁ with
                      pending := none, ready := some y, table := tab' }, true))
                else
                  PMF.pure (.inr (.inl .ack), (s₁, true))
              else
                (stepTableFn outBits κ (none, inp) s.table).map fun (y, tab') =>
                  (.inr (.inl .ack), ({ s₁ with
                    pending := none, resp := none, ready := some y, table := tab' }, badH))
            else PMF.pure (.inr (.inl .ack), (s₁, badH))
        else PMF.pure (.inr (.inl .ack), (s, false))
      | _, _ => PMF.pure (.inr (.inl .ack), (s, false))
  | .inr (.inr (.inr (.inl (i, roQ)))), s =>
    if i ∈ C then
      (voprfUnifiedROStep F outBits κ C d k isReal roQ s).map fun (v, sb) =>
        (.inr (.inr (.inl (some v))), sb)
    else PMF.pure (.inr (.inr (.inl none)), (s, false))
  | .inr (.inr (.inr (.inr roQ))), s =>
    (voprfUnifiedROStep F outBits κ C d k isReal roQ s).map fun (v, sb) =>
      (.inr (.inr (.inr v)), sb)

/-- Flag-forgetting unflagged `StateT` view of `voprfUnifiedStep`. -/
@[expose] noncomputable def voprfUnifiedUnflagged (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (isReal : Bool) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT (VOPRFUnifiedState F d) PMF (VOPRFExecSpec F q) :=
  fun q s => (voprfUnifiedStep F outBits κ C d k isReal q s).map (Prod.map id Prod.fst)

/-! ### Both-corrupt equality and universal `IdenticalUntilBad` -/

/-- Whenever both parties are corrupted (`0 ∈ C ∧ 1 ∈ C`), the real and ideal unified steps
coincide identically. -/
theorem voprfUnifiedStep_eq_of_bothCorrupt (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C) (h1 : (1 : Fin 2) ∈ C) (d : F.Desc)
    (k : ZMod (F.order d))
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (s : VOPRFUnifiedState F d) :
    voprfUnifiedStep F outBits κ C d k true q s = voprfUnifiedStep F outBits κ C d k false q s := by
  have hro : ∀ roQ, voprfUnifiedROStep F outBits κ C d k true roQ s =
      voprfUnifiedROStep F outBits κ C d k false roQ s := fun roQ => by
    cases roQ with
    | hashGroup _ _ | hashChal _ _ => rfl
    | hashOut x u =>
      simp only [voprfUnifiedROStep]
      cases s.h2 (x, u) with
      | some _ => rfl
      | none => simp [h0, h1]
  rcases q with ⟨_, _⟩ | (⟨_, _⟩ | (netQ | (⟨i, roQ⟩ | roQ))) <;> try rfl
  · cases netQ with
    | readParams | registerKey _ | readBlinded | readResponse => rfl
    | deliverToServer a =>
      simp only [voprfUnifiedStep]
      cases s.committedKey with
      | none => rfl
      | some pk => simp [allowVDeliverToServer, h0]
    | deliverToClient resp =>
      cases s.committedKey <;> cases s.pending <;>
        simp [voprfUnifiedStep, allowVDeliverToClient, h1]
  · by_cases hi : i ∈ C <;> simp [voprfUnifiedStep, hi, hro]
  · simp [voprfUnifiedStep, hro]

private theorem map_apply_false_eq {α β γ : Type*} {μ ν : PMF (α × (β × Bool))} (f : α → γ)
    (h : ∀ x s', μ (x, (s', false)) = ν (x, (s', false))) (a : γ) (s' : β) :
    (μ.map fun (v, sb) => (f v, sb)) (a, (s', false)) =
      (ν.map fun (v, sb) => (f v, sb)) (a, (s', false)) := by
  simp only [PMF.map_apply]
  refine tsum_congr fun ⟨v, s₁, b₁⟩ => ?_
  by_cases heq : (a, (s', false)) = (f v, (s₁, b₁))
  · rcases Prod.mk.inj heq with ⟨rfl, hsb⟩
    rcases Prod.mk.inj hsb with ⟨rfl, rfl⟩
    simp [h v s']
  · simp [heq]

private theorem voprfUnifiedROStep_apply_false (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (roQ : VOPRFROQuery F) (s s' : VOPRFUnifiedState F d) (v : VOPRFROValue) :
    voprfUnifiedROStep F outBits κ C d k true roQ s (v, (s', false)) =
      voprfUnifiedROStep F outBits κ C d k false roQ s (v, (s', false)) := by
  cases roQ with
  | hashGroup _ _ | hashChal _ _ => rfl
  | hashOut x u =>
    simp only [voprfUnifiedROStep]
    cases s.h2 (x, u) with
    | some _ => rfl
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · simp [h01]
      · by_cases h0 : (0 : Fin 2) ∉ C
        · simp only [h0, ↓reduceIte]
          refine tsum_congr fun ⟨t, h1'⟩ => congrArg (_ * ·) ?_
          by_cases hu : (u == F.encode d ((k * t) • F.generator d)) = true
          · by_cases hc : (1 : Fin 2) ∈ C ∧ s.used < s.allowed <;> simp [hu, hc, PMF.map_apply]
          · simp [hu]
        · simp [h01, h0]

/-- For every corruption set `C`, the flagged real and ideal unified handlers are identical until
`OracleComp.FlagBad`. -/
theorem voprfUnified_identicalUntilBad (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) :
    ProbOracleComp.IdenticalUntilBad
      (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k true))
      (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false)) OracleComp.FlagBad := by
  refine ProbOracleComp.identicalUntilBad_withBadFlag _ _ fun q s a s' => ?_
  rcases q with ⟨_, _⟩ | (⟨_, _⟩ | (netQ | (⟨i, roQ⟩ | roQ))) <;> try rfl
  · cases netQ with
    | readParams | registerKey _ | readBlinded | readResponse => rfl
    | deliverToServer aIn =>
      simp only [voprfUnifiedStep]
      cases s.committedKey with
      | none => rfl
      | some pk =>
        by_cases ha : allowVDeliverToServer F C d s.serverUsed s.allowed s.resp
            (s.pending.map fun p => F.encode d (p.2 • F.generator d)) aIn = true
        · simp only [ha, ↓reduceIte, PMF.bind_apply]
          refine tsum_congr fun r => congrArg (_ * ·) ?_
          cases s.hChal (dleqCommitTranscript F d pk aIn (F.smul (d, k.val, aIn)) r) with
          | none => rfl
          | some cz₀ => simp [PMF.map_apply]
        · simp [ha]
    | deliverToClient resp =>
      simp only [voprfUnifiedStep]
      cases s.committedKey with
      | none => rfl
      | some pk =>
        cases s.pending with
        | none => rfl
        | some p =>
          by_cases ha : allowVDeliverToClient F C d s.resp resp = true
          · simp only [ha, ↓reduceIte, PMF.bind_apply]
            refine tsum_congr fun ⟨⟨cz, hChal'⟩, badH⟩ => congrArg (_ * ·) ?_
            by_cases hch : (cz.val == resp.proof.chal) = true
            · by_cases h0 : (0 : Fin 2) ∈ C
              · by_cases hu : (unblindWord F d (.ofUnit p.2) resp.evalElem == pk) = true
                · simp [hch, h0, hu]
                · simp [hch, h0, hu, PMF.map_apply]
              · simp [hch, h0]
            · simp [hch]
          · simp [ha]
  · by_cases hi : i ∈ C
    · simpa only [voprfUnifiedStep, hi, ↓reduceIte] using
        map_apply_false_eq (fun v => (.inr (.inr (.inl (some v))) :
          RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))
          (fun v s₁ => voprfUnifiedROStep_apply_false F outBits κ C d k roQ s s₁ v) a s'
    · simp [voprfUnifiedStep, hi]
  · simpa only [voprfUnifiedStep] using
      map_apply_false_eq (fun v => (.inr (.inr (.inr v)) :
        RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))
        (fun v s₁ => voprfUnifiedROStep_apply_false F outBits κ C d k roQ s s₁ v) a s'

/-! ### Zero-knowledge DLEQ transcript relabeling for `deliverToServer` -/

open Classical in
/-- Under `pk = k • g`, `F.isElem (d, a) = true`, and `b = k • a`, the unflagged projection of the
flagged honest prover's `(r, cz)` distribution matches the ZK simulator's `(cz, sz)` distribution.
-/
private theorem deliverToServer_zk_relabel {α γ : Type} (F : DecodablePrimeOrderGroupFamily)
    (d : F.Desc) (k : ZMod (F.order d)) {a : List Bool} (ha : F.isElem (d, a) = true)
    (hChal : DLEQTranscript → Option (ZMod (F.order d))) (out : α)
    (mkSt : (DLEQTranscript → Option (ZMod (F.order d))) → VOPRFServerResp → γ) :
    let pk := F.encode d (k • F.generator d)
    let b := F.smul (d, k.val, a)
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun r =>
      let tr := dleqCommitTranscript F d pk a b r
      match hChal tr with
      | none =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun cz =>
          (out,
            (mkSt (Function.update hChal tr (some cz))
              { evalElem := b, proof := { chal := cz.val, resp := dleqRespond F d r cz k } },
              false))
      | some _ =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun cz =>
          (out,
            (mkSt hChal
              { evalElem := b, proof := { chal := cz.val, resp := dleqRespond F d r cz k } },
              true))).map (Prod.map id Prod.fst) =
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun cz =>
        (PMF.uniformOfFintype (ZMod (F.order d))).map fun sz =>
          let π : DLEQProof := { chal := cz.val, resp := sz.val }
          let tr := dleqVerifyTranscript F d pk a b π
          (out,
            mkSt
              (match hChal tr with | some _ => hChal | none => Function.update hChal tr (some cz))
              { evalElem := b, proof := π }) := by
  intro pk b
  have hmerge : ∀ r : ZMod (F.order d),
      PMF.map (Prod.map id Prod.fst)
        (match hChal (dleqCommitTranscript F d pk a b r) with
          | none =>
            (PMF.uniformOfFintype (ZMod (F.order d))).map fun cz =>
              (out,
                (mkSt (Function.update hChal (dleqCommitTranscript F d pk a b r) (some cz))
                  { evalElem := b, proof := { chal := cz.val, resp := dleqRespond F d r cz k } },
                  false))
          | some _ =>
            (PMF.uniformOfFintype (ZMod (F.order d))).map fun cz =>
              (out,
                (mkSt hChal
                  { evalElem := b, proof := { chal := cz.val, resp := dleqRespond F d r cz k } },
                  true))) =
      (PMF.uniformOfFintype (ZMod (F.order d))).map fun cz =>
        let tr := dleqCommitTranscript F d pk a b r
        (out,
          mkSt (match hChal tr with | some _ => hChal | none => Function.update hChal tr (some cz))
            { evalElem := b, proof := { chal := cz.val, resp := dleqRespond F d r cz k } }) :=
    fun r => by
      cases h : hChal (dleqCommitTranscript F d pk a b r) <;>
        simp [h, PMF.map_comp, Function.comp_def]
  rw [PMF.map_bind]
  simp_rw [hmerge]
  simp only [← PMF.bind_pure_comp, Function.comp_def]
  rw [PMF.bind_comm]
  congr 1; funext cz
  relabel_uniform (Equiv.subRight (cz * k)) with r
  have htr : dleqCommitTranscript F d pk a b r =
      dleqVerifyTranscript F d pk a b { chal := cz.val, resp := (Equiv.subRight (cz * k) r).val } :=
    (dleqVerifyTranscript_eq_commitTranscript F d k r cz ha).symm
  simp only [← htr]
  rfl

/-! ### Lifting `voprfIdealFnHandler` to `voprfUnifiedUnflagged ... false` for all `C` -/

private structure VIdealGhost (F : DecodablePrimeOrderGroupFamily) (d : F.Desc) : Type where
  st : VOPRFIdealFnState F d := {}
  evalXs : List (List Bool) := []

private noncomputable def vIdealGhostHandler (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) :
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F)) →
      StateT (VIdealGhost F d) PMF (VOPRFExecSpec F q) :=
  fun q g => (voprfIdealFnHandler F outBits κ C d q g.st).map fun (r, st') =>
    let xs' := match q with
      | .inl (i, .serverEval inp) => if i = 0 ∧ i ∉ C then inp :: g.evalXs else g.evalXs
      | .inl (i, .eval inp) =>
        if i = 1 ∧ i ∉ C ∧ g.st.pending.isNone then inp :: g.evalXs else g.evalXs
      | .inr (.inr (.inr (.inr (.hashOut x u)))) =>
        if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧ (g.st.h2 (x, u)).isNone then x :: g.evalXs
        else g.evalXs
      | _ => g.evalXs
    (r, { st := st', evalXs := xs' })

private structure VIdealUInv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (st : VOPRFIdealFnState F d) : Prop where
  honest_pk : (0 : Fin 2) ∉ C → st.committedKey = some (F.encode d (k • F.generator d))
  clientCorrupt_pending : (1 : Fin 2) ∈ C → st.pending = none
  honest_resp : ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C) →
    (st.simResp = none → st.used = st.serverUsed) ∧
    ∀ resp, st.simResp = some resp →
      st.used + 1 = st.serverUsed ∧ st.serverUsed ≤ st.allowed ∧
      st.pending.isSome = true ∧ st.simBlinded.isSome = true
  simBlinded_prop : ∀ sb, st.simBlinded = some sb →
    st.pending.isSome = true ∧ sb.blindedMsg = F.encode d (sb.blind • F.generator d)

private theorem VIdealUInv.simBlinded_eq_none {F : DecodablePrimeOrderGroupFamily}
    {C : Finset (Fin 2)} {d : F.Desc} {k : ZMod (F.order d)} {st : VOPRFIdealFnState F d}
    (hinv : VIdealUInv F C d k st) (hp : st.pending = none) : st.simBlinded = none := by
  cases hb : st.simBlinded with
  | none => rfl
  | some sb => have := (hinv.simBlinded_prop sb hb).1; simp [hp] at this

private noncomputable def vPendingDist (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (st : VOPRFIdealFnState F d) : PMF (Option (List Bool × (ZMod (F.order d))ˣ)) :=
  match st.pending with
  | none => PMF.pure none
  | some inp => match st.simBlinded with
    | some sb => PMF.pure (some (inp, sb.blind))
    | none => (PMF.uniformOfFintype (ZMod (F.order d))ˣ).map fun rSim => some (inp, rSim)

private noncomputable def vIdealUKernel (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : VIdealGhost F d) : PMF (VOPRFUnifiedState F d) :=
  (vPendingDist F d g.st).bind fun p =>
    (preH1 F d g.evalXs g.st.h1).map fun h1' => {
      committedKey := g.st.committedKey
      allowed := g.st.allowed
      used := if (1 : Fin 2) ∈ C then g.st.used else 0
      serverUsed := g.st.serverUsed
      pending := p
      resp := g.st.simResp
      ready := g.st.ready
      h1 := h1'
      h2 := g.st.h2
      hChal := g.st.hChal
      roOther := g.st.roOther
      table := g.st.table }

private theorem vIdealUKernel_sync (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : VIdealGhost F d) :
    ((voprfIdealFnSync F C d g.st).bind fun st₁ => vIdealUKernel F C d { g with st := st₁ }) =
      vIdealUKernel F C d g := by
  unfold voprfIdealFnSync vIdealUKernel
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    cases hp : g.st.pending with
    | none => simp [vPendingDist, hp]
    | some inp =>
      simp only [Option.isSome_some, ↓reduceIte]
      cases hb : g.st.simBlinded with
      | some _ => simp [vPendingDist, hp, hb]
      | none =>
        simp only [vPendingDist, hp, hb, sampleUnitElem, ProbComp.eval_uniform, pmf_norm]

private theorem vIdealU_sync_inv (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (k : ZMod (F.order d)) (st : VOPRFIdealFnState F d)
    (hinv : VIdealUInv F C d k st) {st₁ : VOPRFIdealFnState F d}
    (hm : st₁ ∈ (voprfIdealFnSync F C d st).support) :
    VIdealUInv F C d k st₁ ∧ (st₁.pending.isSome = true → st₁.simBlinded.isSome = true) ∧
      st₁.h2 = st.h2 := by
  by_cases h1 : (1 : Fin 2) ∈ C
  · supp_cases hm [voprfIdealFnSync, h1]
    exact ⟨hinv, fun hp => by simp [hinv.clientCorrupt_pending h1] at hp, rfl⟩
  · cases hp : st.pending with
    | none =>
      supp_cases hm [voprfIdealFnSync, h1, hp]
      exact ⟨⟨hinv.honest_pk, fun h => absurd h h1,
        fun h01 => ⟨(hinv.honest_resp h01).1, fun resp hr => by
          obtain ⟨_, _, hpend, _⟩ := (hinv.honest_resp h01).2 resp hr
          simp [hp] at hpend⟩,
        fun _ h => nomatch h⟩, fun h => by simp at h, rfl⟩
    | some inp =>
      cases hb : st.simBlinded with
      | some sb =>
        supp_cases hm [voprfIdealFnSync, h1, hp, hb, Option.isSome_some, ↓reduceIte]
        exact ⟨hinv, fun _ => by simp [hb], rfl⟩
      | none =>
        supp_cases hm [voprfIdealFnSync, h1, hp, hb, Option.isSome_some, ↓reduceIte] with
          ⟨⟨r, w⟩, hrw, rfl⟩
        supp_cases hrw [sampleUnitElem] with ⟨r', rfl, rfl⟩
        exact ⟨⟨hinv.honest_pk, fun h => absurd h h1,
          fun h01 => ⟨(hinv.honest_resp h01).1, fun resp hr => by
            obtain ⟨_, _, _, hsim⟩ := (hinv.honest_resp h01).2 resp hr
            simp [hb] at hsim⟩,
          fun sb hsb => by cases hsb; exact ⟨by simp, rfl⟩⟩, fun _ => by simp, rfl⟩

private theorem vIdealUKernel_of_synced (F : DecodablePrimeOrderGroupFamily) (C : Finset (Fin 2))
    (d : F.Desc) (g : VIdealGhost F d)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    vIdealUKernel F C d g = (preH1 F d g.evalXs g.st.h1).map fun h1' => {
      committedKey := g.st.committedKey
      allowed := g.st.allowed
      used := if (1 : Fin 2) ∈ C then g.st.used else 0
      serverUsed := g.st.serverUsed
      pending := g.st.pending.bind fun inp => g.st.simBlinded.map fun sb => (inp, sb.blind)
      resp := g.st.simResp
      ready := g.st.ready
      h1 := h1'
      h2 := g.st.h2
      hChal := g.st.hChal
      roOther := g.st.roOther
      table := g.st.table } := by
  unfold vIdealUKernel vPendingDist
  cases hp : g.st.pending with
  | none => simp
  | some inp =>
    have := hsb (by simp [hp])
    cases hb : g.st.simBlinded with
    | none => simp [hb] at this
    | some sb => simp

private theorem bind_pure_eq_vIdealUKernel_map {R : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (g : VIdealGhost F d)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) (r : R)
    (f : (List Bool → Option (ZMod (F.order d))ˣ) → VOPRFUnifiedState F d)
    (hf : ∀ h1', f h1' = {
      committedKey := g.st.committedKey
      allowed := g.st.allowed
      used := if (1 : Fin 2) ∈ C then g.st.used else 0
      serverUsed := g.st.serverUsed
      pending := g.st.pending.bind fun inp => g.st.simBlinded.map fun sb => (inp, sb.blind)
      resp := g.st.simResp
      ready := g.st.ready
      h1 := h1'
      h2 := g.st.h2
      hChal := g.st.hChal
      roOther := g.st.roOther
      table := g.st.table }) :
    (preH1 F d g.evalXs g.st.h1).bind (fun h1' => PMF.pure (r, f h1')) =
      (vIdealUKernel F C d g).map fun e' => (r, e') := by
  rw [vIdealUKernel_of_synced F C d g hsb, PMF.map_comp, ← PMF.bind_pure_comp]
  congr 1; funext h1'; simp [hf h1']

private theorem bind_map_eq_bind_vIdealUKernel {γ β : Type*} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (μ : PMF γ) (v : γ → β)
    (st : γ → VOPRFIdealFnState F d) (evalXs : List (List Bool))
    (h1₀ : List Bool → Option (ZMod (F.order d))ˣ) (hh1 : ∀ z, (st z).h1 = h1₀)
    (hsb : ∀ z, (st z).pending.isSome = true → (st z).simBlinded.isSome = true)
    (u : γ → ℕ) (hu : ∀ z, u z = if (1 : Fin 2) ∈ C then (st z).used else 0) :
    (preH1 F d evalXs h1₀).bind (fun h1' => μ.map fun z => (v z, ({
      committedKey := (st z).committedKey
      allowed := (st z).allowed
      used := u z
      serverUsed := (st z).serverUsed
      pending := (st z).pending.bind fun inp => (st z).simBlinded.map fun sb => (inp, sb.blind)
      resp := (st z).simResp
      ready := (st z).ready
      h1 := h1'
      h2 := (st z).h2
      hChal := (st z).hChal
      roOther := (st z).roOther
      table := (st z).table } : VOPRFUnifiedState F d))) =
      μ.bind fun z =>
        (vIdealUKernel F C d { st := st z, evalXs := evalXs }).map fun e' => (v z, e') := by
  conv_rhs =>
    arg 2
    ext z
    rw [vIdealUKernel_of_synced F C d { st := st z, evalXs := evalXs } (hsb z), hh1 z, ← hu z,
      PMF.map_comp]
  pmf_swap

private theorem vIdealU_step_ro_hashOut_c0 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : VIdealGhost F d) (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (h2 : g.st.h2 (x, u) = none) (h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C) :
    (vIdealUKernel F C d g).bind (fun e =>
        (voprfUnifiedROStep F outBits κ C d k false (.hashOut x u) e).map
          (Prod.map id Prod.fst)) =
      (voprfIdealFnROStep F outBits κ C d (.hashOut x u) g.st).bind fun (v, st') =>
        (vIdealUKernel F C d { g with st := st' }).map fun e' => (v, e') := by
  rw [vIdealUKernel_of_synced F C d g hsb, PMF.bind_map]
  simp only [Function.comp_def, voprfUnifiedROStep, voprfIdealFnROStep, h2, h01, not_false_eq_true,
    and_self, ↓reduceIte]
  by_cases he : F.isElem (d, u) = true
  · simp only [he, ↓reduceIte, stepH1Fn, PMF.map_bind, PMF.map_comp, Function.comp_def,
      Prod.map, id_eq, PMF.bind_bind]
    rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
    refine congrArg (PMF.bind _) (funext fun ⟨t, h1'⟩ => ?_)
    simp only [PMF.bind_map, Function.comp_def]
    exact bind_map_eq_bind_vIdealUKernel F C d _ (fun p : ℕ × _ => VOPRFROValue.digest p.1)
      (fun p : ℕ × _ => { g.st with
        table := p.2, h1 := h1', h2 := Function.update g.st.h2 (x, u) (some p.1) })
      g.evalXs h1' (fun _ => rfl) (fun _ => hsb) (fun _ => 0) (fun _ => by simp [h01.2])
  · simp only [he, Bool.false_eq_true, ↓reduceIte, voprfIdealFnSampleH2, PMF.map_comp,
      Function.comp_def, Prod.map, id_eq, PMF.bind_map]
    exact bind_map_eq_bind_vIdealUKernel F C d _ (fun y => VOPRFROValue.digest y)
      (fun y => { g.st with h2 := Function.update g.st.h2 (x, u) (some y) })
      g.evalXs g.st.h1 (fun _ => rfl) (fun _ => hsb) (fun _ => 0) (fun _ => by simp [h01.2])

private theorem vIdealU_step_ro_hashOut_c1 (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (x u : List Bool)
    (g : VIdealGhost F d) (hinv : VIdealUInv F C d k g.st)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (h2 : g.st.h2 (x, u) = none) (h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C) :
    (vIdealUKernel F C d g).bind (fun e =>
        (voprfUnifiedROStep F outBits κ C d k false (.hashOut x u) e).map
          (Prod.map id Prod.fst)) =
      (voprfIdealFnROStep F outBits κ C d (.hashOut x u) g.st).bind fun (v, st') =>
        (vIdealUKernel F C d { g with st := st' }).map fun e' => (v, e') := by
  have hpk := hinv.honest_pk h10.1
  rw [vIdealUKernel_of_synced F C d g hsb, PMF.bind_map]
  simp only [Function.comp_def, voprfUnifiedROStep, voprfIdealFnROStep, h2, h10, hpk, false_and,
    not_false_eq_true, and_self, ↓reduceIte, stepH1Fn, PMF.map_bind, PMF.bind_bind]
  rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨t, h1'⟩ => ?_)
  have hbw : blindWord F d (.ofUnit t) (F.encode d (k • F.generator d)) =
      F.encode d ((k * (t : ZMod (F.order d))) • F.generator d) := by
    rw [blindWord_ofUnit_encode, Units.smul_def, smul_smul, mul_comm]
  rw [hbw, PMF.bind_map]
  simp only [Function.comp_def]
  by_cases hcond : (u == F.encode d ((k * (t : ZMod (F.order d))) • F.generator d)) = true ∧
      g.st.used < g.st.allowed
  · simp only [hcond.1, hcond.2, true_and, ↓reduceIte, PMF.map_comp, Function.comp_def,
      Prod.map, id_eq, PMF.bind_map]
    exact bind_map_eq_bind_vIdealUKernel F C d _ (fun p : ℕ × _ => VOPRFROValue.digest p.1)
      (fun p : ℕ × _ => { g.st with
        committedKey := some (F.encode d (k • F.generator d)),
        used := g.st.used + 1, table := p.2, h1 := h1',
        h2 := Function.update g.st.h2 (x, u) (some p.1) })
      g.evalXs h1' (fun _ => rfl) (fun _ => hsb) (fun _ => g.st.used + 1)
      (fun _ => by simp [h10.2])
  · have hite : ∀ {α : Type} (p q : Prop) [Decidable p] [Decidable q] (a b : α),
        ¬ (p ∧ q) → (if p then if q then a else b else b) = b := fun p q _ _ a b h => by
      by_cases hp : p
      · simp [hp, show ¬ q from fun hq => h ⟨hp, hq⟩]
      · simp [hp]
    simp only [apply_ite (PMF.map (Prod.map id Prod.fst)), PMF.map_comp, Function.comp_def,
      Prod.map, id_eq, Bool.false_eq_true, ↓reduceIte, true_and]
    simp_rw [hite _ _ _ _ hcond]
    simp only [voprfIdealFnSampleH2, PMF.bind_map, Function.comp_def]
    exact bind_map_eq_bind_vIdealUKernel F C d _ (fun y => VOPRFROValue.digest y)
      (fun y => { g.st with
        committedKey := some (F.encode d (k • F.generator d)),
        h1 := h1', h2 := Function.update g.st.h2 (x, u) (some y) })
      g.evalXs h1' (fun _ => rfl) (fun _ => hsb) (fun _ => g.st.used) (fun _ => by simp [h10.2])

private theorem map_stepVHChalFlagged {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (tr : DLEQTranscript)
    (hChal : DLEQTranscript → Option (ZMod (F.order d)))
    (f : (ZMod (F.order d) × (DLEQTranscript → Option (ZMod (F.order d)))) × Bool → β)
    (hind : ∀ p b, f (p, b) = f (p, false)) :
    (stepVHChalFlagged F C d tr hChal).map f =
      (stepVHChalFn F d tr hChal).map fun p => f (p, false) := by
  rw [← stepVHChalFlagged_map_fst F C d tr hChal, PMF.map_comp, ← PMF.bind_pure_comp,
    ← PMF.bind_pure_comp]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨p, b⟩ _ => congrArg PMF.pure (hind p b)

private theorem bind_stepVHChalFlagged {β : Type} (F : DecodablePrimeOrderGroupFamily)
    (C : Finset (Fin 2)) (d : F.Desc) (tr : DLEQTranscript)
    (hChal : DLEQTranscript → Option (ZMod (F.order d)))
    (f : (ZMod (F.order d) × (DLEQTranscript → Option (ZMod (F.order d)))) × Bool → PMF β)
    (hind : ∀ p b, f (p, b) = f (p, false)) :
    (stepVHChalFlagged F C d tr hChal).bind f =
      (stepVHChalFn F d tr hChal).bind fun p => f (p, false) := by
  rw [← stepVHChalFlagged_map_fst F C d tr hChal, PMF.bind_map]
  exact Probability.PMF.bind_congr_on_support _ _ _ fun ⟨p, b⟩ _ => hind p b

private theorem vIdealU_step_ro_common (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (roQ : VOPRFROQuery F)
    (g : VIdealGhost F d) (hinv : VIdealUInv F C d k g.st)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (hxs : ∀ x u, roQ = .hashOut x u → g.st.h2 (x, u) = none →
      (0 : Fin 2) ∉ C → (1 : Fin 2) ∉ C → False) :
    (vIdealUKernel F C d g).bind (fun e =>
        (voprfUnifiedROStep F outBits κ C d k false roQ e).map (Prod.map id Prod.fst)) =
      (voprfIdealFnROStep F outBits κ C d roQ g.st).bind fun (v, st') =>
        (vIdealUKernel F C d { g with st := st' }).map fun e' => (v, e') := by
  have hother : ∀ q,
      (preH1 F d g.evalXs g.st.h1).bind (fun h1' =>
        (stepVROOtherFn F outBits κ q g.st.roOther).map fun p =>
          (p.1, ({
            committedKey := g.st.committedKey
            allowed := g.st.allowed
            used := if (1 : Fin 2) ∈ C then g.st.used else 0
            serverUsed := g.st.serverUsed
            pending := g.st.pending.bind fun inp => g.st.simBlinded.map fun sb => (inp, sb.blind)
            resp := g.st.simResp
            ready := g.st.ready
            h1 := h1'
            h2 := g.st.h2
            hChal := g.st.hChal
            roOther := p.2
            table := g.st.table } : VOPRFUnifiedState F d))) =
        (stepVROOtherFn F outBits κ q g.st.roOther).bind fun p =>
          (vIdealUKernel F C d { g with st := { g.st with roOther := p.2 } }).map
            fun e' => (p.1, e') := fun q =>
    bind_map_eq_bind_vIdealUKernel F C d _ (fun p : VOPRFROValue × _ => p.1)
      (fun p : VOPRFROValue × _ => { g.st with roOther := p.2 }) g.evalXs g.st.h1
      (fun _ => rfl) (fun _ => hsb) (fun _ => if (1 : Fin 2) ∈ C then g.st.used else 0)
      (fun _ => rfl)
  cases roQ with
  | hashGroup d' x =>
    rw [vIdealUKernel_of_synced F C d g hsb, PMF.bind_map]
    cases hdd : F.encDesc d' == F.encDesc d with
    | true =>
      have heq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
      subst heq
      simp only [Function.comp_def, voprfUnifiedROStep, voprfIdealFnROStep, hdd, ↓reduceIte,
        stepH1Fn, PMF.map_comp, Prod.map, id_eq, PMF.bind_map]
      rw [← PMF.map_bind, RandomOracle.answerList_bind_answer, PMF.map_bind]
      congr 1; funext ⟨t, h1₁⟩
      rw [vIdealUKernel_of_synced F C d' { g with st := { g.st with h1 := h1₁ } } hsb]
      simp only [preH1, PMF.map_comp, Function.comp_def]
    | false =>
      simp only [Function.comp_def, voprfUnifiedROStep, voprfIdealFnROStep, hdd, Bool.false_eq_true,
        ↓reduceIte, PMF.map_comp, Prod.map, id_eq, PMF.bind_map]
      exact hother (.hashGroup d' x)
  | hashChal d' tr =>
    rw [vIdealUKernel_of_synced F C d g hsb, PMF.bind_map]
    cases hdd : F.encDesc d' == F.encDesc d with
    | true =>
      have heq : d' = d := F.encDesc.injective (beq_iff_eq.mp hdd)
      subst heq
      simp only [Function.comp_def, voprfUnifiedROStep, voprfIdealFnROStep, hdd, ↓reduceIte,
        PMF.map_comp, Prod.map, id_eq, PMF.bind_map]
      conv_lhs =>
        arg 2
        ext h1'
        rw [map_stepVHChalFlagged]
        · skip
        · tactic => exact fun _ _ => rfl
      exact bind_map_eq_bind_vIdealUKernel F C d' _
        (fun p : ZMod (F.order d') × _ => VOPRFROValue.chal p.1.val)
        (fun p : ZMod (F.order d') × _ => { g.st with hChal := p.2 }) g.evalXs g.st.h1
        (fun _ => rfl) (fun _ => hsb) (fun _ => if (1 : Fin 2) ∈ C then g.st.used else 0)
        (fun _ => rfl)
    | false =>
      simp only [Function.comp_def, voprfUnifiedROStep, voprfIdealFnROStep, hdd, Bool.false_eq_true,
        ↓reduceIte, PMF.map_comp, Prod.map, id_eq, PMF.bind_map]
      exact hother (.hashChal d' tr)
  | hashOut x u =>
    cases h2 : g.st.h2 (x, u) with
    | some y =>
      rw [vIdealUKernel_of_synced F C d g hsb, PMF.bind_map]
      simp only [Function.comp_def, voprfUnifiedROStep, voprfIdealFnROStep, h2, PMF.pure_map,
        PMF.pure_bind, Prod.map, id_eq]
      exact bind_pure_eq_vIdealUKernel_map F C d g hsb _ _ fun _ => rfl
    | none =>
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · exact vIdealU_step_ro_hashOut_c0 F outBits κ C d k x u g hsb h2 h01
      · by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · exact vIdealU_step_ro_hashOut_c1 F outBits κ C d k x u g hinv hsb h2 h10
        · have h0 : (0 : Fin 2) ∈ C := by
            by_contra h0n; exact hxs x u rfl h2 h0n fun h1m => h10 ⟨h0n, h1m⟩
          have h1 : (1 : Fin 2) ∈ C := by by_contra h1n; exact h01 ⟨h0, h1n⟩
          rw [vIdealUKernel_of_synced F C d g hsb, PMF.bind_map]
          simp only [Function.comp_def, voprfUnifiedROStep, voprfIdealFnROStep, h2, h0, h1,
            not_true_eq_false, false_and, and_false, ↓reduceIte, voprfIdealFnSampleH2, PMF.map_comp,
            Prod.map, id_eq, PMF.bind_map]
          exact bind_map_eq_bind_vIdealUKernel F C d _ (fun y => VOPRFROValue.digest y)
            (fun y => { g.st with h2 := Function.update g.st.h2 (x, u) (some y) })
            g.evalXs g.st.h1 (fun _ => rfl) (fun _ => hsb)
            (fun _ => g.st.used) (fun _ => by simp [h1])

private theorem vIdealU_step_ro_backdoor (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (roQ : VOPRFROQuery F)
    (g : VIdealGhost F d) (hinv : VIdealUInv F C d k g.st)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (vIdealUKernel F C d g).bind (fun e =>
        (voprfUnifiedROStep F outBits κ C d k false roQ e).map (Prod.map id Prod.fst)) =
      (voprfIdealFnROStep F outBits κ C d roQ g.st).bind fun (v, st') =>
        let xs' := match roQ with
          | .hashOut x u =>
            if (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧ (g.st.h2 (x, u)).isNone then x :: g.evalXs
            else g.evalXs
          | _ => g.evalXs
        (vIdealUKernel F C d { st := st', evalXs := xs' }).map fun e' => (v, e') := by
  by_cases h00 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C
  · cases roQ with
    | hashGroup _ _ | hashChal _ _ =>
      exact vIdealU_step_ro_common F outBits κ C d k _ g hinv hsb fun _ _ h => by cases h
    | hashOut x u =>
      cases h2 : g.st.h2 (x, u) with
      | some y =>
        simpa only [h2, Option.isNone_some, Bool.false_eq_true, and_false, ↓reduceIte] using
          vIdealU_step_ro_common F outBits κ C d k (.hashOut x u) g hinv hsb
            fun _ _ heq h => by cases heq; simp [h2] at h
      | none =>
        rw [vIdealUKernel_of_synced F C d g hsb, PMF.bind_map]
        simp only [Function.comp_def, voprfUnifiedROStep, voprfIdealFnROStep, h2, h00.1, h00.2,
          not_false_eq_true, false_and, and_false, and_self, Option.isNone_none,
          Bool.false_eq_true, ↓reduceIte, stepH1Fn, voprfIdealFnSampleH2, PMF.map_bind,
          apply_ite (PMF.map (Prod.map id Prod.fst)), PMF.map_comp, Prod.map, id_eq, ite_self,
          PMF.bind_map]
        have hpre : ((preH1 F d g.evalXs g.st.h1).bind fun h1' =>
            (RandomOracle.answer (fun _ => PMF.uniformOfFintype (ZMod (F.order d))ˣ) x h1').map
              Prod.snd) = preH1 F d (x :: g.evalXs) g.st.h1 := by
          rw [← PMF.map_bind, RandomOracle.answerList_bind_answer]
          simp only [preH1, RandomOracle.answerList_cons, PMF.map_bind, PMF.map_comp,
            Function.comp_def]
          congr 1; funext p; exact PMF.map_id _
        rw [← bind_map_eq_bind_vIdealUKernel F C d _ (fun y => VOPRFROValue.digest y)
          (fun y => { g.st with h2 := Function.update g.st.h2 (x, u) (some y) })
          (x :: g.evalXs) g.st.h1 (fun _ => rfl) (fun _ => hsb) (fun _ => 0)
          (fun _ => by simp [h00.2]), ← hpre, PMF.bind_bind]
        congr 1; funext h1'; rw [PMF.bind_map]; rfl
  · have hno : ∀ x u, ¬ ((0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∉ C ∧ (g.st.h2 (x, u)).isNone = true) :=
      fun _ _ h => h00 ⟨h.1, h.2.1⟩
    cases roQ <;>
      simpa only [hno, ↓reduceIte] using
        vIdealU_step_ro_common F outBits κ C d k _ g hinv hsb fun _ _ _ _ h0 h1 => h00 ⟨h0, h1⟩

open Classical in
private theorem vIdealU_step_net_deliverServer (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (a : List Bool) (g : VIdealGhost F d) (hinv : VIdealUInv F C d k g.st)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true)
    (hmap : Option.map (fun p : List Bool × (ZMod (F.order d))ˣ => F.encode d (p.2 • F.generator d))
        (g.st.pending.bind fun inp => g.st.simBlinded.map fun sb => (inp, sb.blind)) =
      Option.map (·.blindedMsg) g.st.simBlinded) :
    (vIdealUKernel F C d g).bind (fun e => voprfUnifiedUnflagged F outBits κ C d k false
        (.inr (.inr (.inl (.deliverToServer a)))) e) =
      (voprfIdealFnNetStep F outBits κ C d (.deliverToServer a) g.st).bind fun (r, st') =>
        (vIdealUKernel F C d { g with st := st' }).map fun e' => (.inr (.inl r), e') := by
  rw [vIdealUKernel_of_synced F C d g hsb, PMF.bind_map]
  cases hpk : g.st.committedKey with
  | none =>
    simp only [Function.comp_def, voprfUnifiedUnflagged, voprfUnifiedStep, voprfIdealFnNetStep, hpk,
      PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
    exact bind_pure_eq_vIdealUKernel_map F C d g hsb _ _ fun _ => by simp [hpk]
  | some pk =>
    simp only [Function.comp_def, voprfUnifiedUnflagged, voprfUnifiedStep, voprfIdealFnNetStep,
      hpk, hmap]
    by_cases hallow : allowVDeliverToServer F C d g.st.serverUsed g.st.allowed g.st.simResp
        (Option.map (·.blindedMsg) g.st.simBlinded) a = true
    · have haParts := hallow
      simp only [allowVDeliverToServer, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at haParts
      rcases haParts with ⟨h0, _, hauth, hElem, _⟩
      have hpkEq : pk = F.encode d (k • F.generator d) :=
        Option.some.inj (hpk ▸ hinv.honest_pk h0)
      simp only [hallow, Bool.false_eq_true, ↓reduceIte]
      have hrel := fun h1' => deliverToServer_zk_relabel F d k hElem g.st.hChal
        (.inr (.inl VOPRFNetR.ack) : RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F))
        (fun hc sr => ({
          committedKey := some pk, allowed := g.st.allowed,
          used := if (1 : Fin 2) ∈ C then g.st.used else 0, serverUsed := g.st.serverUsed + 1,
          pending := g.st.pending.bind fun inp => g.st.simBlinded.map fun sb => (inp, sb.blind),
          resp := some sr, ready := g.st.ready, h1 := h1', h2 := g.st.h2,
          hChal := hc, roOther := g.st.roOther, table := g.st.table } : VOPRFUnifiedState F d))
      rw [← hpkEq] at hrel
      simp_rw [hrel]
      simp only [pmf_norm]
      pmf_swap with cz
      have hfin := bind_map_eq_bind_vIdealUKernel F C d (PMF.uniformOfFintype (ZMod (F.order d)))
        (fun _ => (.inr (.inl VOPRFNetR.ack) :
          RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))
        (fun sz : ZMod (F.order d) =>
          let π : DLEQProof := { chal := cz.val, resp := sz.val }
          let tr := dleqVerifyTranscript F d pk a (F.smul (d, k.val, a)) π
          { g.st with
            committedKey := some pk, serverUsed := g.st.serverUsed + 1,
            simResp := some { evalElem := F.smul (d, k.val, a), proof := π },
            hChal := match g.st.hChal tr with
              | some _ => g.st.hChal | none => Function.update g.st.hChal tr (some cz) })
        g.evalXs g.st.h1 (fun _ => rfl) (fun _ => hsb)
        (fun _ => if (1 : Fin 2) ∈ C then g.st.used else 0) (fun _ => rfl)
      by_cases h1 : (1 : Fin 2) ∉ C
      · simp only [h1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hauth ⊢
        cases hsb0 : g.st.simBlinded with
        | none => simp [hsb0] at hauth
        | some sb =>
          rw [hsb0, Option.map_some, Option.some.injEq] at hauth
          have hbEq : blindWord F d (.ofUnit sb.blind) pk = F.smul (d, k.val, a) := by
            simp only [hpkEq, ← hauth.2, (hinv.simBlinded_prop sb hsb0).2, blindWord_ofUnit_encode,
              F.smul_encode, ZMod.natCast_zmod_val, Units.smul_def, smul_smul, mul_comm]
          simp only [h1, not_false_eq_true, hsb0, hbEq, ↓reduceIte] at hfin ⊢
          convert hfin
      · have h1' : (1 : Fin 2) ∈ C := not_not.mp h1
        simp only [h1', not_true_eq_false, ↓reduceIte, hpkEq, dlogWord_encode_smul] at hfin ⊢
        convert hfin
    · rw [ite_eq_right hallow]
      simp only [ite_eq_right hallow, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
      exact bind_pure_eq_vIdealUKernel_map F C d g hsb _ _ fun _ => by simp [hpk]

private theorem vIdealU_step_net_deliverClient (F : DecodablePrimeOrderGroupFamily)
    (outBits : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (resp : VOPRFServerResp) (g : VIdealGhost F d) (hinv : VIdealUInv F C d k g.st)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (vIdealUKernel F C d g).bind (fun e => voprfUnifiedUnflagged F outBits κ C d k false
        (.inr (.inr (.inl (.deliverToClient resp)))) e) =
      (voprfIdealFnNetStep F outBits κ C d (.deliverToClient resp) g.st).bind fun (r, st') =>
        (vIdealUKernel F C d { g with st := st' }).map fun e' => (.inr (.inl r), e') := by
  rw [vIdealUKernel_of_synced F C d g hsb, PMF.bind_map]
  cases hpk : g.st.committedKey with
  | none =>
    simp only [Function.comp_def, voprfUnifiedUnflagged, voprfUnifiedStep, voprfIdealFnNetStep, hpk,
      PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
    exact bind_pure_eq_vIdealUKernel_map F C d g hsb _ _ fun _ => by simp [hpk]
  | some pk =>
    cases hp : g.st.pending with
    | none =>
      have hsb0 := hinv.simBlinded_eq_none hp
      simp only [Function.comp_def, voprfUnifiedUnflagged, voprfUnifiedStep, voprfIdealFnNetStep,
        hpk, hsb0, Option.bind_none, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
      exact bind_pure_eq_vIdealUKernel_map F C d g hsb _ _ fun _ => by simp [hpk, hp, hsb0]
    | some inp =>
      have hsbSome := hsb (by simp [hp])
      cases hb : g.st.simBlinded with
      | none => simp [hb] at hsbSome
      | some sb =>
        have hmsg := (hinv.simBlinded_prop sb hb).2
        simp only [Function.comp_def, voprfUnifiedUnflagged, voprfUnifiedStep, voprfIdealFnNetStep,
          hpk, hp, hb, Option.bind_some, Option.map_some, hmsg]
        by_cases hallow : allowVDeliverToClient F C d g.st.simResp resp = true
        · have hallow' := hallow
          simp only [allowVDeliverToClient, Bool.and_eq_true, decide_eq_true_eq,
            and_assoc] at hallow'
          rcases hallow' with ⟨h1, hauthC, _⟩
          simp only [hallow, Bool.false_eq_true, ↓reduceIte, PMF.map_bind,
            apply_ite (PMF.map (Prod.map id Prod.fst)), PMF.map_comp, PMF.pure_map,
            Function.comp_def, Prod.map, id_eq, h1]
          conv_lhs =>
            arg 2
            ext h1'
            rw [bind_stepVHChalFlagged]
            · skip
            · tactic => exact fun _ _ => rfl
          pmf_swap with q
          rcases q with ⟨cz, hChal'⟩
          by_cases hch : (cz.val == resp.proof.chal) = true
          · simp only [hch, ↓reduceIte]
            by_cases h0 : (0 : Fin 2) ∈ C
            · simp only [h0, ↓reduceIte]
              by_cases hu : (unblindWord F d (.ofUnit sb.blind) resp.evalElem == pk) = true
              · simp only [hu, ↓reduceIte, PMF.bind_map, Function.comp_def]
                exact bind_map_eq_bind_vIdealUKernel F C d _
                  (fun _ => (.inr (.inl VOPRFNetR.ack) :
                    RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))
                  (fun q : ℕ × _ => { g.st with
                    committedKey := some pk, pending := none, ready := some q.1, table := q.2,
                    hChal := hChal', simBlinded := none })
                  g.evalXs g.st.h1 (fun _ => rfl) (fun _ h => by simp at h)
                  (fun _ => 0) (fun _ => by simp [h1])
              · simp only [hu, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
                exact bind_pure_eq_vIdealUKernel_map F C d
                  { g with st := { g.st with
                    committedKey := some pk, pending := some inp, hChal := hChal',
                    simBlinded := some sb } } (fun _ => by simp) _ _ fun _ => by simp [h1]
            · simp only [h0, ↓reduceIte]
              have hresp : g.st.simResp = some resp := by
                simpa only [h0, ↓reduceIte, beq_iff_eq] using hauthC
              obtain ⟨h1eq, h2le, -⟩ := (hinv.honest_resp ⟨h0, h1⟩).2 resp hresp
              have hlt : g.st.used < g.st.allowed := by omega
              simp only [hlt, ↓reduceIte, PMF.bind_map, Function.comp_def]
              exact bind_map_eq_bind_vIdealUKernel F C d _
                (fun _ => (.inr (.inl VOPRFNetR.ack) :
                  RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F)))
                (fun q : ℕ × _ => { g.st with
                  committedKey := some pk, used := g.st.used + 1, pending := none,
                  ready := some q.1, table := q.2, hChal := hChal', simResp := none,
                  simBlinded := none })
                g.evalXs g.st.h1 (fun _ => rfl) (fun _ h => by simp at h)
                (fun _ => 0) (fun _ => by simp [h1])
          · simp only [hch, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind]
            exact bind_pure_eq_vIdealUKernel_map F C d
              { g with st := { g.st with
                committedKey := some pk, pending := some inp, hChal := hChal',
                simBlinded := some sb } } (fun _ => by simp) _ _ fun _ => by simp [h1]
        · rw [ite_eq_right hallow]
          simp only [ite_eq_right hallow, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
          exact bind_pure_eq_vIdealUKernel_map F C d g hsb _ _ fun _ => by simp [hpk, hp, hb]

private theorem vIdealU_step_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : VOPRFNetQ)
    (g : VIdealGhost F d) (hinv : VIdealUInv F C d k g.st)
    (hsb : g.st.pending.isSome = true → g.st.simBlinded.isSome = true) :
    (vIdealUKernel F C d g).bind (fun e => voprfUnifiedUnflagged F outBits κ C d k false
        (.inr (.inr (.inl netQ))) e) =
      (voprfIdealFnNetStep F outBits κ C d netQ g.st).bind fun (r, st') =>
        (vIdealUKernel F C d { g with st := st' }).map fun e' => (.inr (.inl r), e') := by
  have hmap : Option.map
      (fun p : List Bool × (ZMod (F.order d))ˣ => F.encode d (p.2 • F.generator d))
      (g.st.pending.bind fun inp => g.st.simBlinded.map fun sb => (inp, sb.blind)) =
      Option.map (·.blindedMsg) g.st.simBlinded := by
    cases hp : g.st.pending with
    | none => simp [hinv.simBlinded_eq_none hp]
    | some inp =>
      have := hsb (by simp [hp])
      cases hb : g.st.simBlinded with
      | none => simp [hb] at this
      | some sb => simp [(hinv.simBlinded_prop sb hb).2]
  cases netQ with
  | deliverToServer a =>
    exact vIdealU_step_net_deliverServer F outBits κ C d k a g hinv hsb hmap
  | deliverToClient resp =>
    exact vIdealU_step_net_deliverClient F outBits κ C d k resp g hinv hsb
  | readParams | readResponse =>
    rw [vIdealUKernel_of_synced F C d g hsb, PMF.bind_map]
    simp only [Function.comp_def, voprfUnifiedUnflagged, voprfUnifiedStep, voprfIdealFnNetStep,
      PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
    exact bind_pure_eq_vIdealUKernel_map F C d g hsb _ _ fun _ => rfl
  | readBlinded =>
    rw [vIdealUKernel_of_synced F C d g hsb, PMF.bind_map]
    simp only [Function.comp_def, voprfUnifiedUnflagged, voprfUnifiedStep, voprfIdealFnNetStep,
      hmap, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
    exact bind_pure_eq_vIdealUKernel_map F C d g hsb _ _ fun _ => rfl
  | registerKey pk =>
    rw [vIdealUKernel_of_synced F C d g hsb, PMF.bind_map]
    simp only [Function.comp_def, voprfUnifiedUnflagged, voprfUnifiedStep, voprfIdealFnNetStep]
    by_cases hcond : (0 : Fin 2) ∈ C ∧ g.st.committedKey.isNone ∧ F.isElem (d, pk) = true
    · rw [ite_eq_left hcond]
      simp only [ite_eq_left hcond, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
      exact bind_pure_eq_vIdealUKernel_map F C d
        { g with st := { g.st with committedKey := some pk } } hsb _ _ fun _ => rfl
    · rw [ite_eq_right hcond]
      simp only [ite_eq_right hcond, PMF.pure_map, PMF.pure_bind, Prod.map, id_eq]
      exact bind_pure_eq_vIdealUKernel_map F C d g hsb _ _ fun _ => rfl

private theorem vIdealU_step_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : VOPRFInput)
    (g : VIdealGhost F d) (hinv : VIdealUInv F C d k g.st) :
    (vIdealUKernel F C d g).bind
        (fun e => voprfUnifiedUnflagged F outBits κ C d k false (.inl (i, x)) e) =
      (vIdealGhostHandler F outBits κ C d (.inl (i, x)) g).bind fun y =>
        (vIdealUKernel F C d y.2).map fun e' => (y.1, e') := by
  by_cases hi : i ∈ C
  · cases x <;>
      simp [voprfUnifiedUnflagged, voprfUnifiedStep, vIdealGhostHandler, voprfIdealFnHandler, hi,
        ← PMF.bind_pure_comp, Function.comp_def]
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | eval _ | poll =>
        simp [voprfUnifiedUnflagged, voprfUnifiedStep, vIdealGhostHandler, voprfIdealFnHandler, hi,
          vIdealUKernel, ← PMF.bind_pure_comp, Function.comp_def]
      | allow =>
        simp [voprfUnifiedUnflagged, voprfUnifiedStep, vIdealGhostHandler, voprfIdealFnHandler, hi,
          vIdealUKernel, vPendingDist, ← PMF.bind_pure_comp, Function.comp_def]
      | serverEval inp =>
        simp only [vIdealUKernel, vPendingDist, voprfUnifiedUnflagged, voprfUnifiedStep,
          vIdealGhostHandler, voprfIdealFnHandler, stepH1Fn, hi, ↓reduceIte, not_false_eq_true,
          true_and, Prod.map, id_eq, pmf_norm]
        pmf_swap with y p
        rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
        simp only [RandomOracle.answerList_cons, PMF.map_bind]
        pmf_swap
    · have h1 : i = 1 := by omega
      subst h1
      cases x with
      | params | poll | serverEval _ | allow =>
        simp [voprfUnifiedUnflagged, voprfUnifiedStep, h0, vIdealGhostHandler, voprfIdealFnHandler,
          hi, vIdealUKernel, ← PMF.bind_pure_comp, Function.comp_def]
      | eval inp =>
        cases hp : g.st.pending with
        | some _ =>
          cases hb : g.st.simBlinded <;>
            simp [voprfUnifiedUnflagged, voprfUnifiedStep, h0, hp, hb, vIdealGhostHandler,
              voprfIdealFnHandler, hi, vIdealUKernel, vPendingDist, ← PMF.bind_pure_comp, pmf_norm]
        | none =>
          have hsb : g.st.simBlinded = none := hinv.simBlinded_eq_none hp
          simp only [voprfUnifiedUnflagged, voprfUnifiedStep, h0, hp, hsb, vIdealGhostHandler,
            voprfIdealFnHandler, stepH1Fn, hi, Option.isNone_none, not_false_eq_true, and_self,
            ↓reduceIte, vIdealUKernel, vPendingDist, RandomOracle.answerList_cons, pmf_norm]
          rw [← PMF.bind_bind, RandomOracle.answerList_bind_answer, PMF.bind_bind]
          pmf_swap

private theorem vIdealU_step (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (g : VIdealGhost F d) (hinv : VIdealUInv F C d k g.st) :
    (vIdealUKernel F C d g).bind (fun e => voprfUnifiedUnflagged F outBits κ C d k false q e) =
      (vIdealGhostHandler F outBits κ C d q g).bind fun y =>
        (vIdealUKernel F C d y.2).map fun e' => (y.1, e') := by
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact vIdealU_step_inl F outBits κ C d k i x g hinv
  · simp [voprfUnifiedUnflagged, voprfUnifiedStep, vIdealGhostHandler, voprfIdealFnHandler,
      ← PMF.bind_pure_comp, Function.comp_def]
  · rw [← vIdealUKernel_sync F C d g, PMF.bind_bind]
    simp only [vIdealGhostHandler, voprfIdealFnHandler, PMF.map_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun st₁ hm₁ => ?_
    obtain ⟨hinv₁, hsb₁, -⟩ := vIdealU_sync_inv F C d k g.st hinv hm₁
    simpa only [PMF.map_bind, PMF.bind_map, Function.comp_def] using
      vIdealU_step_net F outBits κ C d k netQ { g with st := st₁ } hinv₁ hsb₁
  · by_cases hi : i ∈ C
    · rw [← vIdealUKernel_sync F C d g, PMF.bind_bind]
      simp only [vIdealGhostHandler, voprfIdealFnHandler, hi, ↓reduceIte, voprfUnifiedUnflagged,
        voprfUnifiedStep, PMF.map_bind, PMF.bind_bind]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun st₁ hm₁ => ?_
      obtain ⟨hinv₁, hsb₁, -⟩ := vIdealU_sync_inv F C d k g.st hinv hm₁
      have hcor : (0 : Fin 2) ∈ C ∨ (1 : Fin 2) ∈ C := by
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr hi
      have hro := vIdealU_step_ro_common F outBits κ C d k roQ { g with st := st₁ } hinv₁ hsb₁
        fun _ _ _ _ h0 h1 => hcor.elim h0 h1
      have hwrap := congrArg (PMF.map (Prod.map (fun v => (.inr (.inr (.inl (some v))) :
        RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F))) id)) hro
      simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def] at hwrap ⊢
      exact hwrap
    · simp [voprfUnifiedUnflagged, voprfUnifiedStep, vIdealGhostHandler, voprfIdealFnHandler, hi,
        ← PMF.bind_pure_comp, Function.comp_def]
  · rw [← vIdealUKernel_sync F C d g, PMF.bind_bind]
    simp only [vIdealGhostHandler, voprfIdealFnHandler, voprfUnifiedUnflagged, voprfUnifiedStep,
      PMF.map_bind, PMF.bind_bind]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun st₁ hm₁ => ?_
    obtain ⟨hinv₁, hsb₁, hh2⟩ := vIdealU_sync_inv F C d k g.st hinv hm₁
    have hro := vIdealU_step_ro_backdoor F outBits κ C d k roQ { g with st := st₁ } hinv₁ hsb₁
    have hwrap := congrArg (PMF.map (Prod.map (fun v => (.inr (.inr (.inr v)) :
      RoutedNetR (VOPRFOutput F.Desc (List Bool)) (VOPRFRealNetR F))) id)) hro
    simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def] at hwrap ⊢
    cases roQ with
    | hashGroup _ _ | hashChal _ _ => exact hwrap
    | hashOut _ _ => simp only [hh2] at hwrap; exact hwrap

/-! ### Invariant preservation (`vIdealU_keep`) and `eval_voprfIdealFn_eq_unified` -/

private theorem vIdealU_keep_ro (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (roQ : VOPRFROQuery F)
    {st : VOPRFIdealFnState F d} (hinv : VIdealUInv F C d k st)
    {v : VOPRFROValue} {st' : VOPRFIdealFnState F d}
    (hro : (v, st') ∈ (voprfIdealFnROStep F outBits κ C d roQ st).support) :
    VIdealUInv F C d k st' := by
  cases roQ with
  | hashGroup d' x =>
    by_cases hd : (F.encDesc d' == F.encDesc d) = true <;>
      · supp_cases hro [voprfIdealFnROStep, hd]
        exact ⟨hinv.honest_pk, hinv.clientCorrupt_pending, hinv.honest_resp, hinv.simBlinded_prop⟩
  | hashChal d' tr =>
    by_cases hd : (F.encDesc d' == F.encDesc d) = true <;>
      · supp_cases hro [voprfIdealFnROStep, hd]
        exact ⟨hinv.honest_pk, hinv.clientCorrupt_pending, hinv.honest_resp, hinv.simBlinded_prop⟩
  | hashOut x u =>
    cases h2 : st.h2 (x, u) with
    | some _ => supp_cases hro [voprfIdealFnROStep, h2]; exact hinv
    | none =>
      dsimp only [voprfIdealFnROStep] at hro; rw [h2] at hro; dsimp only at hro
      by_cases h01 : (0 : Fin 2) ∈ C ∧ (1 : Fin 2) ∉ C
      · simp only [h01.1, h01.2, not_false_eq_true, and_self, ↓reduceIte] at hro
        by_cases he : F.isElem (d, u) = true <;>
          · supp_cases hro [he, voprfIdealFnSampleH2]
            exact ⟨fun h => absurd h01.1 h, fun h => absurd h h01.2,
              fun h => absurd h01.1 h.1, hinv.simBlinded_prop⟩
      · simp only [h01, ↓reduceIte] at hro
        by_cases h10 : (0 : Fin 2) ∉ C ∧ (1 : Fin 2) ∈ C
        · simp only [h10.1, h10.2, not_false_eq_true, and_self, ↓reduceIte] at hro
          cases hpk : st.committedKey with
          | none =>
            rw [hpk] at hro; supp_cases hro [voprfIdealFnSampleH2]
            exact ⟨hinv.honest_pk, hinv.clientCorrupt_pending,
              fun h => absurd h10.2 h.2, hinv.simBlinded_prop⟩
          | some pk =>
            rw [hpk] at hro; supp_cases hro [voprfIdealFnSampleH2]
            all_goals
              exact ⟨fun h => by rw [← hpk]; exact hinv.honest_pk h, hinv.clientCorrupt_pending,
                fun h => absurd h10.2 h.2, hinv.simBlinded_prop⟩
        · supp_cases hro [h10, voprfIdealFnSampleH2]
          exact ⟨hinv.honest_pk, hinv.clientCorrupt_pending, hinv.honest_resp, hinv.simBlinded_prop⟩

private theorem vIdealU_keep_net (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (netQ : VOPRFNetQ)
    {st : VOPRFIdealFnState F d} (hinv : VIdealUInv F C d k st)
    {r : VOPRFNetR F.Desc} {st' : VOPRFIdealFnState F d}
    (hnet : (r, st') ∈ (voprfIdealFnNetStep F outBits κ C d netQ st).support) :
    VIdealUInv F C d k st' := by
  cases netQ with
  | readParams | readBlinded | readResponse =>
    supp_cases hnet [voprfIdealFnNetStep]
    exact hinv
  | registerKey pk =>
    by_cases hc : (0 : Fin 2) ∈ C ∧ st.committedKey.isNone ∧ F.isElem (d, pk) = true
    · supp_cases hnet [voprfIdealFnNetStep, hc]
      exact ⟨fun h => absurd hc.1 h, hinv.clientCorrupt_pending,
        fun h => absurd hc.1 h.1, hinv.simBlinded_prop⟩
    · supp_cases hnet [voprfIdealFnNetStep, hc]
      exact hinv
  | deliverToServer a =>
    cases hpk : st.committedKey with
    | none =>
      supp_cases hnet [voprfIdealFnNetStep, hpk]
      exact hinv
    | some pk =>
      have hhonPk : (0 : Fin 2) ∉ C → some pk = some (F.encode d (k • F.generator d)) :=
        fun h => hpk ▸ hinv.honest_pk h
      by_cases hallow : allowVDeliverToServer F C d st.serverUsed st.allowed st.simResp
          (st.simBlinded.map (·.blindedMsg)) a = true
      · supp_cases hnet [voprfIdealFnNetStep, hpk, hallow] with ⟨cz, sz, _, rfl⟩
        simp only [allowVDeliverToServer, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hallow
        rcases hallow with ⟨h0', hlt', hauth, -⟩
        by_cases h1 : (1 : Fin 2) ∈ C
        · exact ⟨hhonPk, hinv.clientCorrupt_pending, fun h => absurd h1 h.2, hinv.simBlinded_prop⟩
        · simp only [h1, ↓reduceIte, Bool.and_eq_true, Option.isNone_iff_eq_none,
            beq_iff_eq] at hauth
          cases hb : st.simBlinded with
          | none => simp [hb] at hauth
          | some sb =>
            refine ⟨hhonPk, hinv.clientCorrupt_pending,
              fun h01 => ⟨(fun h => nomatch h), fun resp hr => ?_⟩,
              fun sb' hsb' => ?_⟩
            · cases hr
              exact ⟨by rw [(hinv.honest_resp h01).1 hauth.1], hlt',
                (hinv.simBlinded_prop sb hb).1, by simp⟩
            · cases hsb'
              exact hinv.simBlinded_prop sb hb
      · supp_cases hnet [voprfIdealFnNetStep, hpk, hallow]
        exact hinv
  | deliverToClient resp =>
    cases hpk : st.committedKey with
    | none =>
      supp_cases hnet [voprfIdealFnNetStep, hpk]
      exact hinv
    | some pk =>
      have hhonPk : (0 : Fin 2) ∉ C → some pk = some (F.encode d (k • F.generator d)) :=
        fun h => hpk ▸ hinv.honest_pk h
      cases hb : st.simBlinded with
      | none =>
        supp_cases hnet [voprfIdealFnNetStep, hpk, hb]
        exact hinv
      | some sb =>
        have hkeepInv : ∀ hChal',
            VIdealUInv F C d k
              { st with committedKey := some pk, simBlinded := some sb, hChal := hChal' } :=
          fun _ =>
            ⟨hhonPk, hinv.clientCorrupt_pending,
              fun h01 => by simpa only [hb] using hinv.honest_resp h01,
              fun sb' hsb' => Option.some.inj hsb' ▸ hinv.simBlinded_prop sb hb⟩
        by_cases hallow : allowVDeliverToClient F C d st.simResp resp = true
        · have hallow' := hallow
          simp only [allowVDeliverToClient, Bool.and_eq_true, decide_eq_true_eq,
            and_assoc] at hallow'
          rcases hallow' with ⟨h1, hauthC, _⟩
          cases hp : st.pending with
          | none =>
            have hsome := (hinv.simBlinded_prop sb hb).1
            simp [hp] at hsome
          | some inp =>
            supp_cases hnet [voprfIdealFnNetStep, hpk, hb, hallow] with ⟨⟨cz, hChal'⟩, _, hm⟩
            rcases hm with ⟨_, ⟨h0, ⟨_, htab⟩ | ⟨_, rfl, rfl⟩⟩ | ⟨h0, htab⟩⟩ | ⟨_, rfl, rfl⟩
            · supp_cases htab [hp]
              exact ⟨fun h => absurd h0 h, fun h => absurd h h1,
                fun h => absurd h0 h.1, fun _ h => nomatch h⟩
            · exact hkeepInv hChal'
            · have hresp : st.simResp = some resp := by
                simpa only [h0, ↓reduceIte, beq_iff_eq] using hauthC
              obtain ⟨h1eq, h2le, -⟩ := (hinv.honest_resp ⟨h0, h1⟩).2 resp hresp
              have hlt : st.used < st.allowed := by omega
              supp_cases htab [hp, hlt]
              exact ⟨hhonPk, fun h => absurd h h1,
                fun _ => ⟨fun _ => h1eq, fun _ h => nomatch h⟩, fun _ h => nomatch h⟩
            · exact hkeepInv hChal'
        · supp_cases hnet [voprfIdealFnNetStep, hpk, hb, hallow]
          exact hinv

private theorem vIdealU_keep_inl (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) (i : Fin 2) (x : VOPRFInput)
    {st : VOPRFIdealFnState F d} (hinv : VIdealUInv F C d k st)
    {r : Option (VOPRFOutput F.Desc (List Bool))} {st' : VOPRFIdealFnState F d}
    (hm : (r, st') ∈ (voprfIdealFnHandler F outBits κ C d (.inl (i, x)) st).support) :
    VIdealUInv F C d k st' := by
  by_cases hi : i ∈ C
  · supp_cases hm [voprfIdealFnHandler, hi]; exact hinv
  · by_cases h0 : i = 0
    · subst h0
      cases x with
      | params | eval _ | poll => supp_cases hm [voprfIdealFnHandler, hi]; exact hinv
      | allow =>
        supp_cases hm [voprfIdealFnHandler, hi]
        refine ⟨hinv.honest_pk, hinv.clientCorrupt_pending,
          fun h01 => ⟨(hinv.honest_resp h01).1, fun resp hr => ?_⟩, hinv.simBlinded_prop⟩
        obtain ⟨h1, h2, rest⟩ := (hinv.honest_resp h01).2 resp hr
        exact ⟨h1, Nat.le_succ_of_le h2, rest⟩
      | serverEval inp =>
        supp_cases hm [voprfIdealFnHandler, hi]
        exact ⟨hinv.honest_pk, hinv.clientCorrupt_pending, hinv.honest_resp, hinv.simBlinded_prop⟩
    · have h1 : i = 1 := by omega
      subst h1
      cases x with
      | params | poll | serverEval _ | allow =>
        supp_cases hm [voprfIdealFnHandler, hi, h0]; exact hinv
      | eval inp =>
        cases hp : st.pending with
        | some _ => supp_cases hm [voprfIdealFnHandler, hi, h0, hp]; exact hinv
        | none =>
          supp_cases hm [voprfIdealFnHandler, hi, h0, hp]
          refine ⟨hinv.honest_pk, fun h => absurd h hi,
            fun h01 => ⟨(hinv.honest_resp h01).1, fun resp hr => ?_⟩, fun sb hb => ?_⟩
          · obtain ⟨_, _, hpend, _⟩ := (hinv.honest_resp h01).2 resp hr
            simp [hp] at hpend
          · have := (hinv.simBlinded_prop sb hb).1; simp [hp] at this

private theorem vIdealU_keep (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ) (κ : ℕ)
    (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d))
    (q : (Fin 2 × VOPRFInput) ⊕ RoutedNetQ 2 VOPRFInput (VOPRFRealNetQ F))
    (g : VIdealGhost F d) (hinv : VIdealUInv F C d k g.st)
    (y : VOPRFExecSpec F q × VIdealGhost F d)
    (hy : y ∈ (vIdealGhostHandler F outBits κ C d q g).support) :
    VIdealUInv F C d k y.2.st := by
  supp_cases hy [vIdealGhostHandler] with ⟨⟨r, st'⟩, hm, rfl⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | (netQ | (⟨i, roQ⟩ | roQ)))
  · exact vIdealU_keep_inl F outBits κ C d k i x hinv hm
  · supp_cases hm [voprfIdealFnHandler]; exact hinv
  · supp_cases hm [voprfIdealFnHandler] with ⟨st₁, hst₁, ⟨_, st₂⟩, hnet, _, rfl⟩
    exact vIdealU_keep_net F outBits κ C d k netQ (vIdealU_sync_inv F C d k g.st hinv hst₁).1 hnet
  · by_cases hi : i ∈ C
    · supp_cases hm [voprfIdealFnHandler, hi] with ⟨st₁, hst₁, ⟨_, st₂⟩, hro, _, rfl⟩
      exact vIdealU_keep_ro F outBits κ C d k roQ (vIdealU_sync_inv F C d k g.st hinv hst₁).1 hro
    · supp_cases hm [voprfIdealFnHandler, hi]; exact hinv
  · supp_cases hm [voprfIdealFnHandler] with ⟨st₁, hst₁, ⟨_, st₂⟩, hro, _, rfl⟩
    exact vIdealU_keep_ro F outBits κ C d k roQ (vIdealU_sync_inv F C d k g.st hinv hst₁).1 hro

/-- **Universal flagged ideal execution:** for every `C`, `d`, and `k`, `voprfIdealFnHandler` has
the exact same output law as `withBadFlag (voprfUnifiedStep F outBits κ C d k false)`. -/
theorem eval_voprfIdealFn_eq_unified (F : DecodablePrimeOrderGroupFamily) (outBits : ℕ → ℕ)
    (κ : ℕ) (C : Finset (Fin 2)) (d : F.Desc) (k : ZMod (F.order d)) {α : Type}
    (P : ProbOracleComp (VOPRFExecSpec F) α) :
    (ProbOracleComp.runWith (voprfIdealFnHandler F outBits κ C d) P
        (voprfInitIdealFnState F C d k)).map Prod.fst =
      (ProbOracleComp.runWith (OracleComp.withBadFlag (voprfUnifiedStep F outBits κ C d k false))
        P (voprfInitUnifiedState F C d k, false)).map Prod.fst := by
  let s₀ := voprfInitIdealFnState F C d k
  let g₀ : VIdealGhost F d := { st := s₀ }
  let u₀ := voprfInitUnifiedState F C d k
  have hmain := ProbOracleComp.runWith_map_fst_eq_of_ghost_kernel
    (voprfIdealFnHandler F outBits κ C d) (vIdealGhostHandler F outBits κ C d)
    (voprfUnifiedUnflagged F outBits κ C d k false) (fun g : VIdealGhost F d => g.st)
    (vIdealUKernel F C d) (fun g : VIdealGhost F d => VIdealUInv F C d k g.st) s₀ g₀ u₀ rfl
    ⟨fun h0 => by simp [g₀, s₀, voprfInitIdealFnState, h0],
      fun _ => rfl,
      fun _ => ⟨fun _ => rfl, fun _ h => nomatch h⟩,
      fun _ h => nomatch h⟩
    (fun _ _ => PMF.map_map_eq_self _ fun ⟨_, _⟩ => rfl)
    (fun q g hg r g' hy => vIdealU_keep F outBits κ C d k q g hg (r, g') hy)
    (fun q g hg => vIdealU_step F outBits κ C d k q g hg)
    (by
      by_cases h0 : (0 : Fin 2) ∈ C <;>
        simp [g₀, s₀, u₀, voprfInitIdealFnState, voprfInitUnifiedState, h0, vIdealUKernel,
          vPendingDist, preH1, RandomOracle.answerList])
    P
  have hflag := congrArg (PMF.map Prod.fst) (ProbOracleComp.runWith_withBadFlag_map_fst
    (voprfUnifiedStep F outBits κ C d k false) (voprfUnifiedUnflagged F outBits κ C d k false)
    (fun _ _ => rfl) P u₀ false)
  rw [PMF.map_comp] at hflag
  rw [hmain, ← hflag]; rfl

end Cslib.Crypto.Protocols.UC.VOPRF

end
