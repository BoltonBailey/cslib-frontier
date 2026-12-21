/-
Copyright (c) 2026 Karn Seth, Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Ports
public import CslibFrontier.Crypto.Protocols.UC.Realization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
import CslibFrontier.Computability.Probabilistic.Sampling.Dyadic
import CslibFrontier.Crypto.Protocols.UC.Constructions.CoinTossing.Certificates
import CslibFrontier.Crypto.Protocols.UC.WordInterface.Finite
import CslibFrontier.Tactic.PolyTime

/-!
# Computational UC realization for commitment-hybrid coin tossing

This module certifies uniform strict-PPT initialization and activation of the existing closed
`coinTossProtocol := compose coinTossHybrid fcom.toProtocol`. The codec has finite state and the
word program dispatches on the static corruption set, decoded request and decoded state. Each
branch implements the protocol's private fair-bit draws and the closed commitment handlers.

Together with `coinToss_emulatesOn`, this proves `Computational.Realizes` for the fixed two-party,
single-session, pull-based word model. The adversary, simulator and environment use the model's
strict-PPT word certificates. Advice is sampled by any uniform strict-PPT sampler on the unary
security parameter. The model supplies ideal commitment and allows selective delivery and explicit
abort. The result uses exact emulation and requires no computational hardness assumption.

The honest certificate times initialization and individual activations. For a complete untruncated
execution, `isPPT_exec_of_reachable` uses the protocol, adversary and environment certificates,
polynomial-time party-index extraction, and reachable reply caps on both interaction boundaries
(`Computational.ExecCap`). The ideal execution requires the protocol certificate at `fcoin`'s
interface.

## Main results

* `Cslib.Crypto.Protocols.UC.coinTossProtocol_isPPT`: uniform strict-PPT certificate for the
  honest protocol over its party and network word ports.
* `Cslib.Crypto.Protocols.UC.coinToss_computationallyRealizes`: computational UC realization of
  `fcoin`.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability Turing.MultiTapeTM

private theorem dyadic_sampleBool {ι : Type} {E : ι → Type} :
    AreDyadicDraws (ProbOracleComp.sample (spec := E) unifBool) := by
  unfold unifBool
  rw [ProbOracleComp.sample_bind]
  exact (OracleComp.QueriesSatisfy.query (q := Sum.inl 1) isDyadicDraw_one).bind
    fun _ => .pure _

local macro "dyadic_step" : tactic => `(tactic|
  repeat first
    | assumption
    | exact OracleComp.QueriesSatisfy.pure _
    | exact dyadic_sampleBool
    | exact OracleComp.QueriesSatisfy.query (q := Sum.inr _) trivial
    | refine OracleComp.QueriesSatisfy.bind ?_ (fun _ => ?_)
    | split)

private theorem dyadic_ensureReceiverBit (s : CoinReceiverState) :
    AreDyadicDraws (ensureReceiverBit s) := by
  rcases h : s.sentBit with _ | _
  all_goals
    simp only [ensureReceiverBit, h]
    dyadic_step

private theorem dyadic_hybrid (C : Finset (Fin 2)) (q : (Fin 2 × CoinTossInput) ⊕ CoinTossNetQ)
    (s : CoinCommitterState × CoinReceiverState) :
    AreDyadicDraws (((coinTossHybrid 0 C).handle q).run s) := by
  rcases s with ⟨committer, receiver⟩
  rcases q with ⟨i, inp⟩ | (_ | b | _ | _)
  · cases inp <;> cases committer <;> dsimp only [coinTossHybrid, StateT.run] <;> dyadic_step
  · dsimp only [coinTossHybrid, StateT.run]
    split
    · exact .pure _
    · exact (dyadic_ensureReceiverBit receiver).bind fun _ => .pure _
  · have hReceiver := dyadic_ensureReceiverBit receiver
    cases committer <;> dsimp only [coinTossHybrid, StateT.run] <;> dyadic_step
  · cases committer <;> dsimp only [coinTossHybrid, StateT.run] <;> dyadic_step
  · dsimp only [coinTossHybrid, StateT.run]
    dyadic_step

private theorem dyadic_liftParty {α : Type}
    {p : ProbOracleComp (partySpec 2 CommitmentInput CommitmentOutput) α}
    (hp : AreDyadicDraws p) :
    AreDyadicDraws (liftParty (NetQ := RoutedNetQ 2 CommitmentInput CommitmentBackdoor)
      (NetR := RoutedNetR CommitmentOutput (Option CommitmentOutput)) p) := by
  classical
  unfold liftParty AreDyadicDraws OracleComp.QueriesSatisfy at *
  refine OracleComp.IsCostBounded.interpret ?_ hp
  rintro (k | ⟨i, x⟩) <;> exact OracleComp.IsCostBounded.query _

private theorem dyadic_runFrom {ι α : Type} {E : ι → Type}
    (M : Machine OracleSpec.empty E) (hM : ∀ q s, AreDyadicDraws ((M.handle q).run s))
    (p : ProbOracleComp E α) (hp : AreDyadicDraws p) (s : M.State) :
    AreDyadicDraws (M.runFrom p s) := by
  induction p using OracleComp.induction generalizing s with
  | pure a => exact .pure _
  | query_bind q next ih =>
    obtain ⟨hq, hnext⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hp
    rw [PFunctor.FreeM.bind_eq_bind, Machine.runFrom_bind]
    refine OracleComp.QueriesSatisfy.bind ?_ fun x => ih x.1 (hnext x.1) x.2
    cases q with
    | inl k =>
      rw [Machine.runFrom_query_inl]
      exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
        (OracleComp.QueriesSatisfy.query (q := Sum.inl k) hq)
    | inr q => exact (Machine.runFrom_query M q s).symm ▸ hM q s

private abbrev CoinTossProtocolState := (CoinCommitterState × CoinReceiverState) × CommitmentState

private theorem dyadic_coinTossProtocol (C : Finset (Fin 2))
    (q : (Fin 2 × CoinTossInput) ⊕ CoinTossFullNetQ) (s : CoinTossProtocolState) :
    AreDyadicDraws (((coinTossProtocol 0 C).handle q).run s) := by
  change AreDyadicDraws
    (Equiv.prodAssoc _ _ _ <$> (corruptRouter C (fcom.toProtocol 0 C)).runFrom
      (((hybridWrap (coinTossHybrid 0 C)).handle q).run s.1) s.2)
  unfold AreDyadicDraws
  rw [OracleComp.queriesSatisfy_map_iff]
  apply dyadic_runFrom
  · intro q state
    exact ((corruptRouter_fcom_isBounded 0 C).2 q state).of_le (fun _ => by split <;> omega)
  · rcases q with p | q | q
    · exact dyadic_liftParty (dyadic_hybrid C (.inl p) s.1)
    · exact (hybridWrap_handle_inr_inl (coinTossHybrid 0 C) q s.1).symm ▸
        (OracleComp.queriesSatisfy_map_iff _ _).mpr
          (dyadic_liftParty (dyadic_hybrid C (.inr q) s.1))
    · exact (hybridWrap_handle_inr_inr (coinTossHybrid 0 C) q s.1).symm ▸
        (OracleComp.queriesSatisfy_map_iff _ _).mpr
          (OracleComp.QueriesSatisfy.query (q := Sum.inr (Sum.inr q)) trivial)

private theorem dyadic_closeProgram {α : Type} {p : ProbOracleComp OracleSpec.empty α}
    (hp : AreDyadicDraws p) : OracleComp.QueriesSatisfy IsDyadicDraw (Machine.closeProgram p) := by
  classical
  unfold Machine.closeProgram AreDyadicDraws OracleComp.QueriesSatisfy at *
  refine OracleComp.IsCostBounded.interpret ?_ hp
  rintro (k | e)
  · exact OracleComp.IsCostBounded.query _
  · exact e.elim

private theorem lower_dyadic {α β : Type} (input : α ↪ List Bool) (output : β ↪ List Bool)
    (limit : α → ℕ) (p : ProbOracleComp OracleSpec.empty β) (hp : AreDyadicDraws p) :
    IsOraclePPTOn input output
      (fun x => ProbOracleComp.lowerWith WordInterface.empty (limit x) p) :=
  ((isPPTOn_fixedDyadic input output _ (dyadic_closeProgram hp)).isOraclePPTOn
    (Operation := WordInterface.empty.Channel)).congr fun x _ oracle s => by
      rw [ProbOracleComp.runWith_sample, runWith_lowerWith_empty]
      rfl

private instance : Finite CoinCommitterState :=
  Finite.of_injective (fun state => match state with
    | .idle => (none : Option (Bool ⊕ ((Bool × Bool) ⊕ Bool)))
    | .committed b => some (.inl b)
    | .done b out => some (.inr (.inl (b, out)))
    | .abortedIdle => some (.inr (.inr false))
    | .aborted => some (.inr (.inr true))) (by
      intro left right h
      cases left <;> cases right <;> simp_all)

private instance : Finite CoinReceiverState :=
  Finite.of_injective (fun s => (s.started, s.sentBit, s.aborted)) (by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    simpa using h)

private instance : Finite CommitmentState :=
  Finite.of_injective (fun state => match state with
    | .idle => (none : Option (Bool × CommitmentPhase))
    | .active b phase => some (b, phase)) (by
      intro left right h
      cases left <;> cases right <;> simp_all)

private instance : Nonempty CoinTossProtocolState := ⟨((.idle, {}), .idle)⟩

private abbrev stateCodec : WordCodec CoinTossProtocolState :=
  WordCodec.ofDecoder (Decoder.finite _)

private abbrev exported := WordInterface.protocol coinTossPartyPort coinTossProtocolNetPort

-- Dispatch on the decoded request, corruption set and state. Each of the finitely many
-- branches uses only the dyadic draws accounted for by `dyadic_coinTossProtocol`.
private theorem isOraclePPTOn_coinTossProtocol_handle :
    IsOraclePPTOn (encHandlerCall (encPPTParam 2) (encFinite exported.Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle coinTossProtocol WordInterface.empty exported
        (fun _ _ => stateCodec) x.1 x.2.1 x.2.2) := by
  let _ : Finite CoinTossInput := finite_coinTossInput
  let _ : Finite CoinTossNetQ := finite_coinTossNetQ
  let _ : Finite CommitmentInput := finite_commitmentInput
  let _ : Finite CommitmentBackdoor := finite_commitmentBackdoor
  let Call := PPTParam 2 × (exported.Channel × List Bool) × List Bool
  let encCall := encHandlerCall (encPPTParam 2) (encFinite exported.Channel) encBits
  let tag : Call →
      Finset (Fin 2) × ((Fin 2 × CoinTossInput) ⊕ CoinTossFullNetQ) × CoinTossProtocolState :=
    fun ⟨param, (channel, req), state⟩ =>
      (param.corrupted, exported.decodeQuery channel req, stateCodec.decode state)
  have hDecode := (Decoder.finite CoinTossProtocolState).computableInPolyTime
  have hRequest := exported.computable_fixedDecodeQuery
  let encodeResult (q : (Fin 2 × CoinTossInput) ⊕ CoinTossFullNetQ)
      (res : protocolSpec 2 CoinTossInput CoinTossOutput CoinTossFullNetQ CoinTossFullNetR q ×
        CoinTossProtocolState) :=
    (exported.reply q res.1, stateCodec.enc res.2)
  have hCases := IsOraclePPTOn.finite_cases (input := encCall)
    (tagEncoding := encProd (encFinite (Finset (Fin 2))) (encProd (encFinite _) (encFinite _)))
    (tag := tag)
    (branch := fun ⟨C, q, s⟩ (x : Call) => encodeResult q <$>
      ProbOracleComp.lowerWith WordInterface.empty x.1.replyBound
        (((coinTossProtocol 0 C).handle q).run s))
    (by polytime [encCall, encHandlerCall, tag, stateCodec, WordCodec.ofDecoder])
    (fun ⟨C, q, s⟩ => (lower_dyadic encCall (encProd encBits encBits) (fun x => x.1.replyBound)
      (encodeResult q <$> ((coinTossProtocol 0 C).handle q).run s)
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (dyadic_coinTossProtocol C q s))).of_eq
        fun x => ProbOracleComp.simulate_map (WordInterface.empty.lowerQuery x.1.replyBound) _ _)
  exact hCases.of_eq fun _ => rfl

private def coinTossProtocolCertificate :
    PPTCertificate coinTossProtocol WordInterface.empty exported where
  codec _ _ := stateCodec
  init := by
    change IsPPTOn (encPPTParam 2) encBits
      (fun _ => pure (stateCodec.enc (((.idle, {}), .idle) : CoinTossProtocolState)))
    exact (ComputableInPolyTime.const _).isPPTOn
  normalize := WordCodec.computable_normalize_ofDecoder (Decoder.finite CoinTossProtocolState)
  handle := isOraclePPTOn_coinTossProtocol_handle
  growth _ _ := Nat.card CoinTossProtocolState
  growth_poly := PolyBounded.const _
  preserve := by
    intro p req s result hResult
    obtain ⟨value, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hResult
    exact (Nat.le_of_lt (length_encFinite_lt (α := CoinTossProtocolState) value.2)).trans
      (Nat.le_add_left _ _)

/-- The closed commitment-hybrid protocol is uniform strict PPT on its party and network ports.
The certificate lowers the actual protocol handler on every decoded request and state. -/
theorem coinTossProtocol_isPPT : coinTossProtocol.IsPPT coinTossPartyPort coinTossProtocolNetPort :=
  ⟨coinTossProtocolCertificate⟩

/-- Commitment-hybrid coin tossing realizes `fcoin` in the two-party static-corruption
computational pull model, with selective delivery and abort, ideal commitment, and auxiliary input
drawn from any uniform strict-PPT sampler. -/
theorem coinToss_computationallyRealizes {Q R : Type} (control : WordPort Q R) :
    Computational.Realizes (protocol := coinTossProtocol) (ideal := fcoin)
      (party := coinTossPartyPort) (control := control)
      (network := coinTossProtocolNetPort) (backdoor := coinTossBackPort) :=
  Computational.Realizes.iff_emulatesOn.mpr ⟨coinTossProtocol_isPPT, coinToss_emulatesOn control⟩

end Cslib.Crypto.Protocols.UC
