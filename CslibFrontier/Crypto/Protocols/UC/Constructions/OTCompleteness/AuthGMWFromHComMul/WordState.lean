/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite -- shake: keep
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.WordState.NetPPT
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
/-!
# Strict-PPT Certificates for `authGMW2HybridWord` and `authGMW2WordProtocol`

Uses total `Decoder` word codecs (`agmwPartyWordStateDecoder`,
`agmw2HybridWordStateDecoder`) exported by the privately imported module
`AuthGMWFromHComMul.WordState.NetPPT` to prove uniform strict-PPT certificates
(`authGMW2HybridWord_isPPT`, `authGMW2WordProtocol_isPPT`) for the association-list two-party
hybrid `authGMW2HybridWord cap` and composed `fHComMulWord`-hybrid protocol
`authGMW2WordProtocol cap` (`AuthGMWFromHComMul.WordState.Hybrid`, `#1212`).

Because `AGMWPartyState` stores `ℕ`-indexed total functions, it cannot carry a total `WordCodec`.
The codecs in privately imported `AuthGMWFromHComMul.WordState.NetPPT` encode `AGMWPartyWordState`
and `AGMW2HybridWordState` via prepend-only association lists using binary `encNat` wire indices
and `encAuthGMWWireOp 2` commands, enabling `enc_len` linear growth bounds here and `IsOraclePPTOn`
verification in `AuthGMWFromHComMul.WordState.NetPPT` without `Decoder.finite` truncation.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMW2HybridWord_isPPT`: uniform strict-PPT certificate for
  `authGMW2HybridWord cap` over `(authGMWPartyPort 2, agmwNetPort, hcomMulPartyPort)`.
* `Cslib.Crypto.Protocols.UC.authGMW2WordProtocol_isPPT`: uniform strict-PPT certificate for
  `authGMW2WordProtocol cap` over `(authGMWPartyPort 2, agmwCompNetPort)`.

## Scope and guarantees

All certificates operate in this library's two-party, static-corruption, pull-based word-port UC
model (`CslibFrontier.Crypto.Protocols.UC.WordInterface`, `PPT`, `PPT.Wrappers`,
`PPT.Composition`). No equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): malicious Boolean-circuit evaluation from authenticated shares.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability


private theorem length_encAGMWPartyWordState_setParty_le (st : AGMW2HybridWordState) (i : Fin 2)
    (p' : AGMWPartyWordState) {d : ℕ}
    (hp : (encAGMWPartyWordState p').length ≤
      (encAGMWPartyWordState (st.partyList i)).length + d) :
    (encAGMW2HybridWordState (st.setParty i p')).length ≤
      (encAGMW2HybridWordState st).length + 2 * d := by
  fin_cases i
  · change (encAGMWPartyWordState p').length ≤ (encAGMWPartyWordState st.party0).length + d at hp
    change (encAGMW2HybridWordState { st with party0 := p' }).length ≤ _
    enc_len [encAGMW2HybridWordState_apply, encAGMW2HybridWordStateFields]
  · change (encAGMWPartyWordState p').length ≤ (encAGMWPartyWordState st.party1).length + d at hp
    change (encAGMW2HybridWordState { st with party1 := p' }).length ≤ _
    enc_len [encAGMW2HybridWordState_apply, encAGMW2HybridWordStateFields]

private theorem length_setParty_netStep_le (st : AGMW2HybridWordState) (i : Fin 2)
    (p' : AGMWPartyWordState) {w q : ℕ}
    (hw : (encNat w).length ≤ q)
    (hp : (encAGMWPartyWordState p').length ≤
      (encAGMWPartyWordState (st.partyList i)).length + 64 * (encNat w).length + 128) :
    (encAGMW2HybridWordState (st.setParty i p')).length ≤
      (encAGMW2HybridWordState st).length + 256 * q + 512 :=
  (length_encAGMWPartyWordState_setParty_le st i p'
    (d := 64 * (encNat w).length + 128) (by omega)).trans (by omega)

private theorem length_encAGMW2HybridWordState_mk_le (st : AGMW2HybridWordState)
    (p0' p1' : AGMWPartyWordState) {d0 d1 : ℕ}
    (h0 : (encAGMWPartyWordState p0').length ≤ (encAGMWPartyWordState st.party0).length + d0)
    (h1 : (encAGMWPartyWordState p1').length ≤ (encAGMWPartyWordState st.party1).length + d1) :
    (encAGMW2HybridWordState { party0 := p0', party1 := p1' }).length ≤
      (encAGMW2HybridWordState st).length + 2 * d0 + 2 * d1 := by
  enc_len [encAGMW2HybridWordState_apply, encAGMW2HybridWordStateFields]

private theorem length_encNat_lin_le (a b w : ℕ) :
    (encNat (a * w + b)).length ≤ (encNat a).length + (encNat w).length + b :=
  (length_encNat_add_le _ _).trans (by grw [length_encNat_mul_le])

private theorem length_encNat_lin6 (b w : ℕ) :
    (encNat (6 * w + b)).length ≤ (encNat w).length + b + 4 :=
  (length_encNat_lin_le 6 b w).trans (by
    have : (encNat 6).length ≤ 4 := by decide
    omega)

private theorem length_encNat_lin4 (b w : ℕ) :
    (encNat (4 * w + b)).length ≤ (encNat w).length + b + 4 :=
  (length_encNat_lin_le 4 b w).trans (by
    have : (encNat 4).length ≤ 4 := by decide
    omega)

private theorem length_encAGMWPartyWordState_stepInput_le (c : ℕ) (i : Fin 2)
    (x : AuthGMWInput 2) (p : AGMWPartyWordState) :
    (encAGMWPartyWordState (p.stepInput c i x).2).length ≤
      (encAGMWPartyWordState p).length + 64 * ((authGMWPartyPort 2).query (i, x)).length + 128 := by
  cases x with
  | commitInput w owner b =>
    have hq := length_authGMWPartyPort_query_commitInput_le 2 i w owner b
    have hop : (encAuthGMWWireOp 2 (.input owner)).length ≤ 4 := by fin_cases owner <;> decide
    dsimp only [AGMWPartyWordState.stepInput]
    split_ifs <;> enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields]
  | gate w g =>
    have hq := length_authGMWPartyPort_query_gate_le 2 i w g
    have hop : (encAuthGMWWireOp 2 (.gate g)).length ≤ 2 * (encAuthGMWGateOp g).length + 4 := by
      change (encSum (encFinEnum (Fin 2)) encAuthGMWGateOp (.inr g)).length ≤ _
      rw [encSum_inr, List.length_cons]; omega
    dsimp only [AGMWPartyWordState.stepInput]
    split_ifs <;> enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields]
  | openTo w r =>
    have hr : (encFinEnum (Fin 2) r).length < 2 := by
      simpa only [Nat.card_fin] using length_encFinEnum_lt r
    have hq := length_authGMWPartyPort_query_openTo_le 2 i w r
    dsimp only [AGMWPartyWordState.stepInput]
    split_ifs <;> enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields]
  | queryWire _ | queryOpen _ =>
    dsimp only [AGMWPartyWordState.stepInput]
    repeat' split_ifs
    all_goals enc_len

private theorem pure_lowerWith_eq {α : Type} {lim : ℕ} {x y : α}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) lim
      (pure x : ProbOracleComp AGMWSubSpec α))) : y = x := by
  simpa only [ProbOracleComp.lowerWith_pure, OracleComp.supportWith_pure,
    Set.mem_singleton_iff] using hy

private theorem pure_state_length_le {r : AGMWNetR} {st : AGMW2HybridWordState}
    {lim a b : ℕ} {y : AGMWNetR × AGMW2HybridWordState}
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) lim
      (pure (r, st)))) :
    (encAGMW2HybridWordState y.2).length ≤ (encAGMW2HybridWordState st).length + a + b := by
  rw [pure_lowerWith_eq hy]
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

private theorem length_encNat_le_netOpen (i : Fin 2) (w : ℕ) (r : Fin 2) :
    (encNat w).length ≤ (agmwNetPort.query (.startOpen i w r)).length ∧
      (encNat w).length ≤ (agmwNetPort.query (.sendOpen w r)).length ∧
      (encNat w).length ≤ (agmwNetPort.query (.finalizeOpen w r)).length := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · change _ ≤ (encAGMWNetQ _).length
      rw [encAGMWNetQ_apply]
      enc_len [encAGMWNetQ_toSum]

private theorem length_startWire_le (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) :
    (encNat w).length ≤ (agmwNetPort.query (.startWire i w op)).length ∧
      (encAuthGMWWireOp 2 op).length ≤ (agmwNetPort.query (.startWire i w op)).length := by
  refine ⟨?_, ?_⟩ <;>
    · change _ ≤ (encAGMWNetQ _).length
      rw [encAGMWNetQ_apply]
      enc_len [encAGMWNetQ_toSum]

private theorem length_netStartWireWord_le (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (w : ℕ)
    (op : AuthGMWWireOp 2) (st : AGMW2HybridWordState) (b : ℕ)
    (y : AGMWNetR × AGMW2HybridWordState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) b
      (netStartWireWord c C i w op st))) :
    (encAGMW2HybridWordState y.2).length ≤
      (encAGMW2HybridWordState st).length +
        256 * (agmwNetPort.query (.startWire i w op)).length + 512 := by
  have hw := (length_startWire_le i w op).1
  dsimp only [netStartWireWord] at hy
  split_ifs at hy
  · exact pure_state_length_le hy
  · cases has : agmwAsAnd op <;> simp only [has] at hy
    · simp only [ProbOracleComp.lowerWith_bind, OracleComp.mem_supportWith_bind_iff] at hy
      rcases hy with ⟨_, _, hy2⟩
      cases hgo : agmwGateOpen i w op <;> simp only [hgo] at hy2
      · obtain rfl := pure_lowerWith_eq hy2
        exact length_setParty_netStep_le st i _ hw (by
          enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields])
      · simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
          OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
          Set.mem_singleton_iff] at hy2
        obtain ⟨_, _, rfl⟩ := hy2
        exact length_setParty_netStep_le st i _ hw (by
          enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields])
    · simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
        OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hy
      rcases hy with ⟨_, _, _, _, _, _, _, _, rfl⟩
      exact length_setParty_netStep_le st i _ hw (by
        enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields])
  · exact pure_state_length_le hy

private theorem length_netFinishAndShareWord_le (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (w : ℕ)
    (st : AGMW2HybridWordState) (b : ℕ) (y : AGMWNetR × AGMW2HybridWordState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) b
      (netFinishAndShareWord c C i w st))) :
    (encAGMW2HybridWordState y.2).length ≤
      (encAGMW2HybridWordState st).length +
        256 * (agmwNetPort.query (.finishAndShare i w)).length + 512 := by
  have hw : (encNat w).length ≤ (agmwNetPort.query (.finishAndShare i w)).length := by
    change _ ≤ (encAGMWNetQ _).length
    rw [encAGMWNetQ_apply]
    enc_len [encAGMWNetQ_toSum]
  dsimp only [netFinishAndShareWord] at hy
  split_ifs at hy
  · exact pure_state_length_le hy
  · cases hcmd : (st.partyList i).wireCmd.lookup w with
    | none =>
      simp only [hcmd] at hy
      exact pure_state_length_le hy
    | some op =>
      simp only [hcmd] at hy
      cases op with
      | input _ => exact pure_state_length_le hy
      | gate g =>
        cases g with
        | const _ | not _ | xor _ _ => exact pure_state_length_le hy
        | and _ _ =>
          simp only [ProbOracleComp.lowerWith_bind, OracleComp.mem_supportWith_bind_iff] at hy
          rcases hy with ⟨r1, _, r2, _, hy2⟩
          cases h1 : agmwExtractMulShare r1 <;> cases h2 : agmwExtractMulShare r2 <;>
            simp only [h1, h2] at hy2
          · exact pure_state_length_le hy2
          · exact pure_state_length_le hy2
          · exact pure_state_length_le hy2
          · simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
              OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
              Set.mem_singleton_iff] at hy2
            obtain ⟨_, _, _, _, rfl⟩ := hy2
            exact length_setParty_netStep_le st i _ hw (by
              enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields])
  · exact pure_state_length_le hy

private theorem length_netOpenWord_le (c : ℕ) (C : Finset (Fin 2)) (w : ℕ) (r : Fin 2)
    (st : AGMW2HybridWordState) (b : ℕ) (y : AGMWNetR × AGMW2HybridWordState) :
    (y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) b
        (netSendOpenWord c C w r st)) →
      (encAGMW2HybridWordState y.2).length ≤
        (encAGMW2HybridWordState st).length +
          256 * (agmwNetPort.query (.sendOpen w r)).length + 512) ∧
    (y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) b
        (netFinalizeOpenWord c C w r st)) →
      (encAGMW2HybridWordState y.2).length ≤
        (encAGMW2HybridWordState st).length +
          256 * (agmwNetPort.query (.finalizeOpen w r)).length + 512) := by
  have hr : (encFinEnum (Fin 2) r).length < 2 := by
    simpa only [Nat.card_fin] using length_encFinEnum_lt r
  have ⟨_, hwS, hwF⟩ := length_encNat_le_netOpen 0 w r
  constructor
  · intro hy
    dsimp only [netSendOpenWord] at hy
    split_ifs at hy
    · exact pure_state_length_le hy
    · simp only [ProbOracleComp.lowerWith_bind, OracleComp.mem_supportWith_bind_iff] at hy
      obtain ⟨rm, _, hy2⟩ := hy
      cases h1 : agmwExtractMulShare rm <;> simp only [h1] at hy2
      · exact pure_state_length_le hy2
      · simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
          OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
          Set.mem_singleton_iff] at hy2
        obtain ⟨_, _, rfl⟩ := hy2
        exact length_setParty_netStep_le st (1 - r) _ hwS (by
          enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields])
    · exact pure_state_length_le hy
  · intro hy
    dsimp only [netFinalizeOpenWord] at hy
    split_ifs at hy
    · exact pure_state_length_le hy
    · simp only [ProbOracleComp.lowerWith_bind, OracleComp.mem_supportWith_bind_iff] at hy
      obtain ⟨rm, _, ro, _, hy2⟩ := hy
      cases h1 : agmwExtractMulShare rm <;> cases h2 : agmwExtractOpened ro <;>
        simp only [h1, h2] at hy2
      · exact pure_state_length_le hy2
      · exact pure_state_length_le hy2
      · exact pure_state_length_le hy2
      · obtain rfl := pure_lowerWith_eq hy2
        exact length_setParty_netStep_le st r _ hwF (by
          enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields])
    · exact pure_state_length_le hy

private theorem length_encAGMW2HybridWordState_netStep_le (c : ℕ) (C : Finset (Fin 2))
    (q : AGMWNetQ) (st : AGMW2HybridWordState) (b : ℕ)
    (y : AGMWNetR × AGMW2HybridWordState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) b
      (agmwNetHandleWord c C q st))) :
    (encAGMW2HybridWordState y.2).length ≤
      (encAGMW2HybridWordState st).length + 256 * (agmwNetPort.query q).length + 512 := by
  cases q with
  | initZero i =>
    dsimp only [agmwNetHandleWord, netInitZeroWord] at hy
    split_ifs at hy
    · exact pure_state_length_le hy
    · simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
        OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hy
      rcases hy with ⟨_, _, rfl⟩
      refine (length_encAGMWPartyWordState_setParty_le st i _ (d := 8) (by
        enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields])).trans (by omega)
    · exact pure_state_length_le hy
  | startWire i w op => exact length_netStartWireWord_le c C i w op st b y hy
  | finishAndShare i w => exact length_netFinishAndShareWord_le c C i w st b y hy
  | finalizeWire w op =>
    have hw : (encNat w).length ≤ (agmwNetPort.query (.finalizeWire w op)).length := by
      change _ ≤ (encAGMWNetQ _).length
      rw [encAGMWNetQ_apply]
      enc_len [encAGMWNetQ_toSum]
    dsimp only [agmwNetHandleWord, netFinalizeWireWord] at hy
    simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
      OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
      Set.mem_singleton_iff] at hy
    rcases hy with ⟨ok0, _, ok1, _, rfl⟩
    split_ifs
    · refine (length_encAGMW2HybridWordState_mk_le st _ _
        (d0 := 64 * (encNat w).length + 128) (d1 := 64 * (encNat w).length + 128) ?_ ?_).trans
        (by omega)
      · split_ifs
        · exact Nat.le_add_right _ _
        · enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields]
      · split_ifs
        · exact Nat.le_add_right _ _
        · enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields]
    · exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  | startOpen i w r =>
    have hr : (encFinEnum (Fin 2) r).length < 2 := by
      simpa only [Nat.card_fin] using length_encFinEnum_lt r
    have hw : (encNat w).length ≤ (agmwNetPort.query (.startOpen i w r)).length :=
      (length_encNat_le_netOpen i w r).1
    dsimp only [agmwNetHandleWord, netStartOpenWord] at hy
    split_ifs at hy
    · exact pure_state_length_le hy
    · simp only [ProbOracleComp.lowerWith_bind, ProbOracleComp.lowerWith_pure,
        OracleComp.mem_supportWith_bind_iff, OracleComp.supportWith_pure,
        Set.mem_singleton_iff] at hy
      obtain ⟨_, _, rfl⟩ := hy
      exact length_setParty_netStep_le st i _ hw (by
        enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields])
    · exact pure_state_length_le hy
  | sendOpen w r => exact (length_netOpenWord_le c C w r st b y).1 hy
  | finalizeOpen w r => exact (length_netOpenWord_le c C w r st b y).2 hy
  | abort =>
    obtain rfl := pure_lowerWith_eq hy
    dsimp only [agmwSetAbortWord]
    split_ifs <;> enc_len [encAGMW2HybridWordState_apply, encAGMW2HybridWordStateFields,
      encAGMWPartyWordState_apply, encAGMWPartyWordStateFields]

private theorem isCostBounded_liftParty {α : Type}
    {prog : ProbOracleComp AGMWSubSpec α} {B : ℕ}
    {nq : WordPort (RoutedNetQ 2 HComMulInput HComMulBackdoor)
      (RoutedNetR HComMulOutput HComMulBackR)}
    (hp : prog.IsCostBounded
      (Sum.elim (fun _ => 0) fun q => (hcomMulPartyPort.query q).length + 1) B) :
    (liftParty (NetR := RoutedNetR HComMulOutput HComMulBackR) prog).IsCostBounded
      (WordInterface.protocol hcomMulPartyPort nq).requestCost B := by
  induction hp with
  | pure a n => exact .pure a n
  | liftBind q cont n _ ih =>
    cases q with
    | inl k => exact OracleComp.IsCostBounded.liftBind (Sum.inl k) _ n ih
    | inr p => exact OracleComp.IsCostBounded.liftBind (Sum.inr (Sum.inl p)) _ n ih

private theorem hcomMulQuery_cost_le {i : Fin 2} (x : HComMulInput) :
    (hcomMulPartyPort.query (i, x)).length + 1 ≤ (encHComMulInput x).length + 5 := by
  have hi : (encFinEnum (Fin 2) i).length < 2 := by
    simpa only [Nat.card_fin] using length_encFinEnum_lt i
  change (encProd (encFinEnum (Fin 2)) encHComMulInput (i, x)).length + 1 ≤ _
  enc_len

private theorem length_encList_agmwGateOpen_le {j : Fin 2} {w : ℕ} {op : AuthGMWWireOp 2}
    {ids : List ℕ} {exp : Bool} (hgo : agmwGateOpen j w op = some (ids, exp)) :
    (encList encNat ids).length ≤
      8 * (encNat w).length + 4 * (encAuthGMWWireOp 2 op).length + 48 := by
  have hs := length_encNat_lin6 1 w
  cases op with
  | input o =>
    by_cases he : j = o <;>
      simp only [agmwGateOpen, he, ↓reduceIte, reduceCtorEq, Option.some.injEq] at hgo
    obtain ⟨rfl, _⟩ := hgo
    enc_len [agmwSlotShare]
  | gate g =>
    cases g with
    | const _ =>
      simp only [agmwGateOpen, Option.some.injEq] at hgo
      obtain ⟨rfl, _⟩ := hgo
      enc_len [agmwSlotShare]
    | not w₁ =>
      simp only [agmwGateOpen, Option.some.injEq] at hgo
      obtain ⟨rfl, _⟩ := hgo
      have hw1 := (length_encAuthGMWWireOp_gate_le 2 w₁ 0).1
      have hs1 := length_encNat_lin6 1 w₁
      enc_len [agmwSlotShare]
    | xor w₁ w₂ =>
      simp only [agmwGateOpen, Option.some.injEq] at hgo
      obtain ⟨rfl, _⟩ := hgo
      have hw12 := (length_encAuthGMWWireOp_gate_le 2 w₁ w₂).2.1
      have hs1 := length_encNat_lin6 1 w₁
      have hs2 := length_encNat_lin6 1 w₂
      enc_len [agmwSlotShare]
    | and _ _ => simp [agmwGateOpen] at hgo

private theorem length_encNat_agmwAsAnd_le {op : AuthGMWWireOp 2} {w₁ w₂ : ℕ}
    (has : agmwAsAnd op = some (w₁, w₂)) :
    (encNat w₁).length + (encNat w₂).length ≤ (encAuthGMWWireOp 2 op).length := by
  cases op with
  | input _ => simp [agmwAsAnd] at has
  | gate g =>
    cases g with
    | and _ _ =>
      simp only [agmwAsAnd, Option.some.injEq, Prod.mk.injEq] at has
      obtain ⟨rfl, rfl⟩ := has
      exact (length_encAuthGMWWireOp_gate_le 2 _ _).2.2
    | const _ | not _ | xor _ _ => simp [agmwAsAnd] at has

private theorem isCostBounded_agmwCheckPeer (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) :
    (agmwCheckPeer i w op).IsCostBounded
      (Sum.elim (fun _ => 0) fun q => (hcomMulPartyPort.query q).length + 1)
      (16 * (encNat w).length + 8 * (encAuthGMWWireOp 2 op).length + 192) := by
  dsimp only [agmwCheckPeer]
  cases has : agmwAsAnd op with
  | some p =>
    rcases p with ⟨w₁, w₂⟩
    have hw12 := length_encNat_agmwAsAnd_le has
    have hs1 := length_encNat_lin6 1 w₁; have hs2 := length_encNat_lin6 1 w₂
    have hs3 := length_encNat_lin6 2 w; have hs4 := length_encNat_lin6 3 w
    have hs5 := length_encNat_lin6 4 w; have hs6 := length_encNat_lin6 1 w
    have hq1 : (hcomMulPartyPort.query (i, .queryAnd (agmwSlotShare w₁) (agmwSlotShare w₂)
        (agmwSlotLocAnd w))).length + 1 ≤
        2 * (encNat w₁).length + 2 * (encNat w₂).length + (encNat w).length + 64 :=
      (hcomMulQuery_cost_le _).trans (by
        enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwSlotShare, agmwSlotLocAnd])
    have hq2 : (hcomMulPartyPort.query (i, .queryOpen (agmwLinAnd w))).length + 1 ≤
        8 * (encNat w).length + 80 :=
      (hcomMulQuery_cost_le _).trans (by
        enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwLinAnd, agmwSlotShare,
          agmwSlotLocAnd, agmwSlotMulAB, agmwSlotMulBA])
    exact (OracleComp.IsCostBounded.liftBind _ _ _ (fun _ =>
      .liftBind _ _ 0 (fun _ => .pure _ 0))).mono (by simp only [Sum.elim_inr]; omega)
  | none =>
    cases hgo : agmwGateOpen (1 - i) w op with
    | some p =>
      have hids := length_encList_agmwGateOpen_le hgo
      have hq : (hcomMulPartyPort.query (i, .queryOpen p.1)).length + 1 ≤
          (encList encNat p.1).length + 16 :=
        (hcomMulQuery_cost_le _).trans (by enc_len [encHComMulInput_apply, encHComMulInput_toSum])
      exact (OracleComp.IsCostBounded.liftBind _ _ 0 (fun _ => .pure _ 0)).mono
        (by simp only [Sum.elim_inr]; omega)
    | none =>
      have hs := length_encNat_lin6 1 w
      have hq : (hcomMulPartyPort.query (i, .queryCommit (agmwSlotShare w))).length + 1 ≤
          (encNat w).length + 32 :=
        (hcomMulQuery_cost_le _).trans (by
          enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwSlotShare])
      exact (OracleComp.IsCostBounded.liftBind _ _ 0 (fun _ => .pure _ 0)).mono
        (by simp only [Sum.elim_inr]; omega)

private theorem isCostBounded_netStartWireWord (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (w : ℕ) (op : AuthGMWWireOp 2) (st : AGMW2HybridWordState) :
    (netStartWireWord c C i w op st).IsCostBounded
      (Sum.elim (fun _ => 0) fun q => (hcomMulPartyPort.query q).length + 1)
      (128 * (agmwNetPort.query (.startWire i w op)).length + 512) := by
  have ⟨hw, hop⟩ := length_startWire_le i w op
  dsimp only [netStartWireWord]
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ _
  · cases has : agmwAsAnd op with
    | some q =>
      rcases q with ⟨w₁, w₂⟩
      have hw12 := length_encNat_agmwAsAnd_le has
      have s1 := length_encNat_lin6 2 w
      have s2 := length_encNat_lin6 1 w₁
      have s3 := length_encNat_lin6 1 w₂
      have s4 := length_encNat_lin6 3 w
      have s5 := length_encNat_lin6 4 w
      have m1 : (encNat (4 * w)).length ≤ (encNat w).length + 4 := by
        simpa using length_encNat_lin4 0 w
      have m2 := length_encNat_lin4 1 w
      have hb :
          (hcomMulPartyPort.query (i, .commit (agmwSlotLocAnd w)
            (((st.partyList i).share.lookup w₁).getD false &&
              ((st.partyList i).share.lookup w₂).getD false))).length + 1 ≤
            2 * (encNat w).length + 32 ∧
          (hcomMulPartyPort.query (i, .proveAnd (agmwSlotShare w₁) (agmwSlotShare w₂)
            (agmwSlotLocAnd w))).length + 1 ≤
            2 * (encNat w₁).length + 2 * (encNat w₂).length + (encNat w).length + 64 ∧
          (hcomMulPartyPort.query (i, .reqMul (agmwMulAB w) (agmwSpecAB w w₁ w₂))).length + 1 ≤
            2 * (encNat w₁).length + 2 * (encNat w₂).length + 16 * (encNat w).length + 128 ∧
          (hcomMulPartyPort.query (i, .reqMul (agmwMulBA w) (agmwSpecBA w w₁ w₂))).length + 1 ≤
            2 * (encNat w₁).length + 2 * (encNat w₂).length + 16 * (encNat w).length + 128 :=
        ⟨(hcomMulQuery_cost_le _).trans (by
          enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwSlotLocAnd]),
         (hcomMulQuery_cost_le _).trans (by
          enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwSlotShare, agmwSlotLocAnd]),
         (hcomMulQuery_cost_le _).trans (by
          enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwMulAB, agmwSpecAB,
            encMulSpec_apply, encMulSpecFields, agmwSlotShare, agmwSlotMulAB]),
         (hcomMulQuery_cost_le _).trans (by
          enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwMulBA, agmwSpecBA,
            encMulSpec_apply, encMulSpecFields, agmwSlotShare, agmwSlotMulBA])⟩
      exact (OracleComp.IsCostBounded.liftBind _ _ _ fun _ => .liftBind _ _ _ fun _ =>
        .liftBind _ _ _ fun _ => .liftBind _ _ 0 fun _ => .pure _ 0).mono
        (by dsimp only [agmwNetPort, WordPort.ofDecoder] at *; simp only [Sum.elim_inr]; omega)
    | none =>
      have s1 := length_encNat_lin6 1 w
      have h1 : (hcomMulPartyPort.query (i, .commit (agmwSlotShare w)
          (agmwLocalShareWord i (st.partyList i) w op))).length + 1 ≤ 2 * (encNat w).length + 32 :=
        (hcomMulQuery_cost_le _).trans (by
          enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwSlotShare])
      cases hgo : agmwGateOpen i w op with
      | none =>
        exact (OracleComp.IsCostBounded.liftBind _ _ 0 fun _ => .pure _ 0).mono
          (by simp only [Sum.elim_inr] at *; omega)
      | some q =>
        have hids := length_encList_agmwGateOpen_le hgo
        have h2 : (hcomMulPartyPort.query (i, .openLin q.1)).length + 1 ≤
            (encList encNat q.1).length + 16 :=
          (hcomMulQuery_cost_le _).trans (by enc_len [encHComMulInput_apply, encHComMulInput_toSum])
        exact (OracleComp.IsCostBounded.liftBind _ _ _ fun _ =>
          .liftBind _ _ 0 fun _ => .pure _ 0).mono (by simp only [Sum.elim_inr] at *; omega)
  · exact OracleComp.IsCostBounded.pure _ _

private theorem isCostBounded_netFinishAndShareWord (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (w : ℕ) (st : AGMW2HybridWordState) :
    (netFinishAndShareWord c C i w st).IsCostBounded
      (Sum.elim (fun _ => 0) fun q => (hcomMulPartyPort.query q).length + 1)
      (128 * (agmwNetPort.query (.finishAndShare i w)).length + 512) := by
  have hw : (encNat w).length ≤ (agmwNetPort.query (.finishAndShare i w)).length := by
    change _ ≤ (encAGMWNetQ _).length
    rw [encAGMWNetQ_apply]
    enc_len [encAGMWNetQ_toSum]
  dsimp only [netFinishAndShareWord]
  split_ifs
  · exact OracleComp.IsCostBounded.pure _ _
  · match hcmd : (st.partyList i).wireCmd.lookup w with
    | none | some (.input _) | some (.gate (.const _)) | some (.gate (.not _))
    | some (.gate (.xor _ _)) => exact OracleComp.IsCostBounded.pure _ _
    | some (.gate (.and w₁ w₂)) =>
      have m1 : (encNat (4 * w)).length ≤ (encNat w).length + 4 := by
        simpa using length_encNat_lin4 0 w
      have m2 := length_encNat_lin4 1 w
      have s1 := length_encNat_lin6 1 w
      have s2 := length_encNat_lin6 2 w
      have s3 := length_encNat_lin6 3 w
      have s4 := length_encNat_lin6 4 w
      have h1 : (hcomMulPartyPort.query (i, .queryMul (agmwMulAB w))).length + 1 ≤
          (encNat w).length + 32 := (hcomMulQuery_cost_le _).trans (by
        enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwMulAB])
      have h2 : (hcomMulPartyPort.query (i, .queryMul (agmwMulBA w))).length + 1 ≤
          (encNat w).length + 32 := (hcomMulQuery_cost_le _).trans (by
        enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwMulBA])
      have h3 : ∀ sh, (hcomMulPartyPort.query (i, .commit (agmwSlotShare w) sh)).length + 1 ≤
          2 * (encNat w).length + 32 := fun sh => (hcomMulQuery_cost_le _).trans (by
        enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwSlotShare])
      have h4 : (hcomMulPartyPort.query (i, .openLin (agmwLinAnd w))).length + 1 ≤
          8 * (encNat w).length + 80 := (hcomMulQuery_cost_le _).trans (by
        enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwLinAnd, agmwSlotShare,
          agmwSlotLocAnd, agmwSlotMulAB, agmwSlotMulBA])
      let B₂ := 10 * (encNat w).length + 112
      refine (OracleComp.IsCostBounded.liftBind _ _ (B₂ +
        ((hcomMulPartyPort.query (i, .queryMul (agmwMulBA w))).length + 1)) (fun r1 =>
        (OracleComp.IsCostBounded.liftBind _ _ B₂ (fun r2 => ?_)).mono
          (by simp only [Sum.elim_inr]; exact le_rfl))).mono ?_
      · cases agmwExtractMulShare r1 with
        | none => exact OracleComp.IsCostBounded.pure _ _
        | some u1 =>
          cases agmwExtractMulShare r2 with
          | none => exact OracleComp.IsCostBounded.pure _ _
          | some u2 =>
            have h3' := h3 (((st.partyList i).share.lookup w₁).getD false &&
              ((st.partyList i).share.lookup w₂).getD false ^^ u1 ^^ u2)
            refine (OracleComp.IsCostBounded.liftBind _ _
              ((hcomMulPartyPort.query (i, .openLin (agmwLinAnd w))).length + 1) (fun _ =>
              (OracleComp.IsCostBounded.liftBind _ _ 0 (fun _ =>
                OracleComp.IsCostBounded.pure _ 0)).mono
                (by simp only [Sum.elim_inr]; omega))).mono
              (by simp only [Sum.elim_inr]; dsimp only [B₂]; omega)
      · dsimp only [B₂, agmwNetPort, WordPort.ofDecoder] at *
        simp only [Sum.elim_inr]
        omega
  · exact OracleComp.IsCostBounded.pure _ _

private theorem isCostBounded_netFinalizeWireWord (c : ℕ) (C : Finset (Fin 2)) (w : ℕ)
    (op : AuthGMWWireOp 2) (st : AGMW2HybridWordState) :
    (netFinalizeWireWord c C w op st).IsCostBounded
      (Sum.elim (fun _ => 0) fun q => (hcomMulPartyPort.query q).length + 1)
      (128 * (agmwNetPort.query (.finalizeWire w op)).length + 512) := by
  have hw : (encNat w).length + (encAuthGMWWireOp 2 op).length ≤
      (agmwNetPort.query (.finalizeWire w op)).length := by
    change _ ≤ (encAGMWNetQ _).length
    rw [encAGMWNetQ_apply]
    enc_len [encAGMWNetQ_toSum]
  dsimp only [netFinalizeWireWord]
  let B₁ := 16 * (encNat w).length + 8 * (encAuthGMWWireOp 2 op).length + 192
  have hcheck (j : Fin 2) :
      (netMaybeCanFinalizeWord c C j (st.partyList j) w op).IsCostBounded
        (Sum.elim (fun _ => 0) fun q => (hcomMulPartyPort.query q).length + 1) B₁ := by
    dsimp only [netMaybeCanFinalizeWord]
    by_cases hc : j ∈ C
    · simp only [hc, ↓reduceIte]
      exact OracleComp.IsCostBounded.pure _ _
    · simp only [hc, ↓reduceIte]
      by_cases hg : agmwFinalizeGuardWord c (st.partyList j) w op = true
      · simp only [hg, ↓reduceIte]
        exact isCostBounded_agmwCheckPeer j w op
      · simp only [hg, Bool.false_eq_true, ↓reduceIte]
        exact OracleComp.IsCostBounded.pure _ _
  exact (OracleComp.IsCostBounded.bind (hcheck 0) fun _ =>
    OracleComp.IsCostBounded.bind (hcheck 1) fun _ => .pure _ 0).mono
    (by dsimp only [B₁, agmwNetPort, WordPort.ofDecoder] at *; omega)

private theorem isCostBounded_netOpenWord (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2) (w : ℕ)
    (r : Fin 2) (st : AGMW2HybridWordState) :
    (netStartOpenWord c C i w r st).IsCostBounded
        (Sum.elim (fun _ => 0) fun q => (hcomMulPartyPort.query q).length + 1)
        (128 * (agmwNetPort.query (.startOpen i w r)).length + 512) ∧
      (netSendOpenWord c C w r st).IsCostBounded
        (Sum.elim (fun _ => 0) fun q => (hcomMulPartyPort.query q).length + 1)
        (128 * (agmwNetPort.query (.sendOpen w r)).length + 512) ∧
      (netFinalizeOpenWord c C w r st).IsCostBounded
        (Sum.elim (fun _ => 0) fun q => (hcomMulPartyPort.query q).length + 1)
        (128 * (agmwNetPort.query (.finalizeOpen w r)).length + 512) := by
  have hrl : (encFinEnum (Fin 2) r).length < 2 := by
    simpa only [Nat.card_fin] using length_encFinEnum_lt r
  have h0 : (encNat 0).length ≤ 4 := by decide
  have m1 := length_encNat_lin4 (r : ℕ) w
  have m2 : (encNat (4 * w + 2 + (r : ℕ))).length ≤ (encNat w).length + 7 :=
    add_assoc (4 * w) 2 (r : ℕ) ▸ (length_encNat_lin4 (2 + (r : ℕ)) w).trans (by omega)
  have s1 := length_encNat_lin6 1 w
  have s2 : (encNat (6 * w + 5 + (r : ℕ))).length ≤ (encNat w).length + 10 :=
    add_assoc (6 * w) 5 (r : ℕ) ▸ (length_encNat_lin6 (5 + (r : ℕ)) w).trans (by omega)
  have hMul (j : Fin 2) : (hcomMulPartyPort.query (j, .queryMul (agmwMulPad w r))).length + 1 ≤
      (encNat w).length + 32 := (hcomMulQuery_cost_le _).trans (by
    enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwMulPad])
  have ⟨hwSt, hwS, hwF⟩ := length_encNat_le_netOpen i w r
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [netStartOpenWord]
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ _
    · have h1 : (hcomMulPartyPort.query (i, .reqMul (agmwMulPad w r) (agmwSpecPad w r))).length +
          1 ≤ 8 * (encNat w).length + 128 := (hcomMulQuery_cost_le _).trans (by
        enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwMulPad, agmwSpecPad,
          encMulSpec_apply, encMulSpecFields, agmwSlotZero, agmwSlotPad])
      exact (OracleComp.IsCostBounded.liftBind _ _ 0 (fun _ => .pure _ 0)).mono (by
        simp only [Sum.elim_inr] at *
        omega)
    · exact OracleComp.IsCostBounded.pure _ _
  · dsimp only [netSendOpenWord]
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ _
    · have h1 := hMul (1 - r)
      have h2 : (hcomMulPartyPort.query (1 - r, .openLin (agmwLinOpen w r))).length + 1 ≤
          4 * (encNat w).length + 48 := (hcomMulQuery_cost_le _).trans (by
        enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwLinOpen, agmwSlotShare,
          agmwSlotPad])
      refine (OracleComp.IsCostBounded.liftBind _ _
        ((hcomMulPartyPort.query (1 - r, .openLin (agmwLinOpen w r))).length + 1)
        (fun rm => ?_)).mono (by
          simp only [Sum.elim_inr] at *
          omega)
      cases agmwExtractMulShare rm
      · exact OracleComp.IsCostBounded.pure _ _
      · exact (OracleComp.IsCostBounded.liftBind _ _ 0 (fun _ => .pure _ 0)).mono
          (by simp only [Sum.elim_inr]; omega)
    · exact OracleComp.IsCostBounded.pure _ _
  · dsimp only [netFinalizeOpenWord]
    split_ifs
    · exact OracleComp.IsCostBounded.pure _ _
    · have h1 := hMul r
      have h2 : (hcomMulPartyPort.query (r, .queryOpen (agmwLinOpen w r))).length + 1 ≤
          4 * (encNat w).length + 48 := (hcomMulQuery_cost_le _).trans (by
        enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwLinOpen, agmwSlotShare,
          agmwSlotPad])
      refine (OracleComp.IsCostBounded.liftBind _ _
        ((hcomMulPartyPort.query (r, .queryOpen (agmwLinOpen w r))).length + 1) (fun rm =>
        (OracleComp.IsCostBounded.liftBind _ _ 0 (fun ro => ?_)).mono
          (by simp only [Sum.elim_inr]; omega))).mono (by
            simp only [Sum.elim_inr] at *
            omega)
      cases agmwExtractMulShare rm <;> cases agmwExtractOpened ro <;>
        exact OracleComp.IsCostBounded.pure _ 0
    · exact OracleComp.IsCostBounded.pure _ _

private theorem isCostBounded_agmwNetHandleWord (c : ℕ) (C : Finset (Fin 2)) (q : AGMWNetQ)
    (st : AGMW2HybridWordState) :
    (agmwNetHandleWord c C q st).IsCostBounded
      (Sum.elim (fun _ => 0) fun p => (hcomMulPartyPort.query p).length + 1)
      (128 * (agmwNetPort.query q).length + 512) := by
  cases q with
  | initZero i =>
    dsimp only [agmwNetHandleWord, netInitZeroWord]
    split_ifs
    · exact .pure _ _
    · have h0 : (encNat 0).length ≤ 4 := by decide
      have hq : (hcomMulPartyPort.query (i, .commit agmwSlotZero false)).length + 1 ≤ 32 :=
        (hcomMulQuery_cost_le _).trans (by
          enc_len [encHComMulInput_apply, encHComMulInput_toSum, agmwSlotZero])
      exact (OracleComp.IsCostBounded.liftBind _ _ 0 (fun _ => .pure _ _)).mono
        (by simp only [Sum.elim_inr]; omega)
    · exact .pure _ _
  | startWire i w op => exact isCostBounded_netStartWireWord c C i w op st
  | finishAndShare i w => exact isCostBounded_netFinishAndShareWord c C i w st
  | finalizeWire w op => exact isCostBounded_netFinalizeWireWord c C w op st
  | startOpen i w r => exact (isCostBounded_netOpenWord c C i w r st).1
  | sendOpen w r => exact (isCostBounded_netOpenWord c C 0 w r st).2.1
  | finalizeOpen w r => exact (isCostBounded_netOpenWord c C 0 w r st).2.2
  | abort => exact .pure _ _

private def protocolIsLeft {n : ℕ} {In Out NQ NR : Type}
    {pPort : WordPort (Fin n × In) (Option Out)} {nPort : WordPort NQ NR}
    (ch : (WordInterface.protocol pPort nPort).Channel) : Bool :=
  let c : (WordInterface.net pPort).Channel ⊕ (WordInterface.net nPort).Channel := ch
  c.isLeft

private theorem protocol_decodeQuery_sum {n : ℕ} {In Out NQ NR : Type}
    (pPort : WordPort (Fin n × In) (Option Out)) (nPort : WordPort NQ NR)
    (ch : (WordInterface.protocol pPort nPort).Channel) (w : List Bool) :
    (protocolIsLeft ch = true ∧
      (WordInterface.protocol pPort nPort).decodeQuery ch w =
        .inl (pPort.queryDecoder.decode w)) ∨
    (protocolIsLeft ch = false ∧
      (WordInterface.protocol pPort nPort).decodeQuery ch w =
        .inr (nPort.queryDecoder.decode w)) := by
  change (Unit ⊕ Unit) at ch
  cases ch with
  | inl u => cases u; exact .inl ⟨rfl, rfl⟩
  | inr u => cases u; exact .inr ⟨rfl, rfl⟩

private theorem wordHandle_authGMW2HybridWord_inl (cap : ℕ → ℕ)
    (p : PPTParam 2)
    (ch : (WordInterface.protocol (authGMWPartyPort 2) agmwNetPort).Channel)
    (w sw : List Bool) (hc : protocolIsLeft ch = true) :
    wordHandle (authGMW2HybridWord cap) (WordInterface.net hcomMulPartyPort)
      (WordInterface.protocol (authGMWPartyPort 2) agmwNetPort)
      (fun _ _ => WordCodec.ofDecoder agmw2HybridWordStateDecoder) p (ch, w) sw =
    ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) p.replyBound (pure (
      let q := (authGMWPartyPort 2).queryDecoder.decode w
      let st := agmw2HybridWordStateDecoder.decode sw
      if q.1 ∈ p.corrupted then
        ((authGMWPartyPort 2).reply none, encAGMW2HybridWordState st)
      else
        let step := (st.partyList q.1).stepInput (cap p.secParam) q.1 q.2
        ((authGMWPartyPort 2).reply step.1,
          encAGMW2HybridWordState (st.setParty q.1 step.2)))) := by
  change (Unit ⊕ Unit) at ch
  rcases ch with ⟨⟩ | ⟨⟩
  · dsimp only [wordHandle, WordCodec.ofDecoder, authGMW2HybridWord, StateT.run,
      WordInterface.protocol, WordInterface.sum, WordInterface.net]
    by_cases hcor : ((authGMWPartyPort 2).queryDecoder.decode w).1 ∈ p.corrupted
    · simp only [hcor, ↓reduceIte, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
        map_pure]
      rfl
    · simp only [hcor, ↓reduceIte, ProbOracleComp.lowerWith, ProbOracleComp.simulate_pure,
        map_pure]
      rfl
  · dsimp only [protocolIsLeft, Sum.isLeft] at hc
    cases hc

private theorem wordHandle_authGMW2HybridWord_inr (cap : ℕ → ℕ)
    (p : PPTParam 2)
    (ch : (WordInterface.protocol (authGMWPartyPort 2) agmwNetPort).Channel)
    (w sw : List Bool) (hc : protocolIsLeft ch = false) :
    wordHandle (authGMW2HybridWord cap) (WordInterface.net hcomMulPartyPort)
      (WordInterface.protocol (authGMWPartyPort 2) agmwNetPort)
      (fun _ _ => WordCodec.ofDecoder agmw2HybridWordStateDecoder) p (ch, w) sw =
    (fun res => (agmwNetPort.reply res.1, encAGMW2HybridWordState res.2)) <$>
      ProbOracleComp.lowerWith (WordInterface.net hcomMulPartyPort) p.replyBound
        (agmwNetHandleWord (cap p.secParam) p.corrupted (agmwNetPort.queryDecoder.decode w)
          (agmw2HybridWordStateDecoder.decode sw)) := by
  change (Unit ⊕ Unit) at ch
  rcases ch with ⟨⟩ | ⟨⟩
  · dsimp only [protocolIsLeft, Sum.isLeft] at hc
    cases hc
  · dsimp only [wordHandle, WordCodec.ofDecoder, authGMW2HybridWord, StateT.run,
      WordInterface.protocol, WordInterface.sum, WordInterface.net]
    rfl

private theorem authGMW2HybridWordCert_handle {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    IsOraclePPTOn
      (encHandlerCall (encPPTParam 2)
        (encFinite (WordInterface.protocol (authGMWPartyPort 2) agmwNetPort).Channel) encBits)
      (encProd encBits encBits)
      (fun x => wordHandle (authGMW2HybridWord cap) (WordInterface.net hcomMulPartyPort)
        (WordInterface.protocol (authGMWPartyPort 2) agmwNetPort)
        (fun _ _ => WordCodec.ofDecoder agmw2HybridWordStateDecoder) x.1 x.2.1 x.2.2) := by
  have hp := (authGMWPartyPort 2).queryDecoder.computableInPolyTime
  have _ : ComputableInPolyTime (fun a : AGMW2HybridWordState × Fin 2 × AGMWPartyWordState =>
      a.1.setParty a.2.1 a.2.2)
      (encProd encAGMW2HybridWordState (encProd (encFinEnum (Fin 2)) encAGMWPartyWordState))
      encAGMW2HybridWordState := by realize_ppt
  have hstepQ := ((computable_agmwPartyStepInput hcap).comp (by
    realize_ppt : ComputableInPolyTime
      (fun a : (PPTParam 2 × List Bool × AGMW2HybridWordState) × (Fin 2 × AuthGMWInput 2) =>
        (a.2, (a.1.1, a.1.2.2.partyList a.2.1)))
      (encProd (encProd (encPPTParam 2) (encProd encBits encAGMW2HybridWordState))
        (authGMWPartyPort 2).query) _)).of_enc_eq fun _ => rfl
  have _ : ComputableInPolyTime (authGMWPartyPort 2).reply (authGMWPartyPort 2).reply encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hencS : ComputableInPolyTime encAGMW2HybridWordState encAGMW2HybridWordState encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have _ : ComputableInPolyTime
      (fun _ : PPTParam 2 × List Bool × AGMW2HybridWordState => (authGMWPartyPort 2).reply none)
      (encProd (encPPTParam 2) (encProd encBits encAGMW2HybridWordState)) encBits := .const _
  have _ : ComputableInPolyTime (fun x : Finset (Fin 2) × Fin 2 => decide (x.2 ∈ x.1))
      (encProd (encFinite (Finset (Fin 2))) (encFinEnum (Fin 2))) encBool := .of_finite _
  have hInl := WordPort.lowerWith_pure
    (lim := fun x : PPTParam 2 × List Bool × AGMW2HybridWordState => x.1.replyBound)
    hcomMulPartyPort (eb := encProd encBits encBits)
    (f := fun x : PPTParam 2 × List Bool × AGMW2HybridWordState =>
      let q := (authGMWPartyPort 2).queryDecoder.decode x.2.1
      if q.1 ∈ x.1.corrupted then ((authGMWPartyPort 2).reply none, encAGMW2HybridWordState x.2.2)
      else
        let step := (x.2.2.partyList q.1).stepInput (cap x.1.secParam) q.1 q.2
        ((authGMWPartyPort 2).reply step.1, encAGMW2HybridWordState (x.2.2.setParty q.1 step.2)))
    (by realize_ppt)
  have hnq := agmwNetPort.queryDecoder.computableInPolyTime
  have hn := (oppt_agmwNetHandleWord hcap).preprocess
    (input := encProd (encPPTParam 2) (encProd encBits encAGMW2HybridWordState))
    (prepare := fun x : PPTParam 2 × List Bool × AGMW2HybridWordState =>
      ((x.1, x.2.2), agmwNetPort.queryDecoder.decode x.2.1)) (by realize_ppt)
  have hInr := hn.map (output := encProd encBits encBits)
    (((ComputableInPolyTime.of_eq (fun _ => rfl) : ComputableInPolyTime agmwNetPort.reply
      agmwNetPort.reply encBits).comp (.fst _ _)).prod (hencS.comp (.snd _ _)))
  let iE := WordInterface.protocol (authGMWPartyPort 2) agmwNetPort
  have hCh : ComputableInPolyTime
      (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool => protocolIsLeft x.2.1.1)
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits) encBool :=
    (ComputableInPolyTime.of_finite (protocolIsLeft (pPort := authGMWPartyPort 2)
      (nPort := agmwNetPort))).comp
      ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _)))
  have hsd := agmw2HybridWordStateDecoder.computableInPolyTime
  have hprep : ComputableInPolyTime
      (fun x : PPTParam 2 × (iE.Channel × List Bool) × List Bool =>
        (x.1, x.2.1.2, agmw2HybridWordStateDecoder.decode x.2.2))
      (encHandlerCall (encPPTParam 2) (encFinite iE.Channel) encBits)
      (encProd (encPPTParam 2) (encProd encBits encAGMW2HybridWordState)) := by realize_ppt
  refine ((IsOraclePPTOn.cond hCh (hInl.preprocess hprep)
    (hInr.preprocess hprep)).congr fun ⟨p, ⟨ch, w⟩, sw⟩ _ _ _ => ?_)
  rcases protocol_decodeQuery_sum (authGMWPartyPort 2) agmwNetPort ch w with ⟨hc, _⟩ | ⟨hc, _⟩
  · simp only [hc, ↓reduceIte]
    rw [wordHandle_authGMW2HybridWord_inl cap p ch w sw hc]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    rw [wordHandle_authGMW2HybridWord_inr cap p ch w sw hc]
    rfl

private theorem authGMW2HybridWordCert_preserve (cap : ℕ → ℕ)
    (p : PPTParam 2)
    (req : (WordInterface.protocol (authGMWPartyPort 2) agmwNetPort).Channel × List Bool)
    (s : (authGMW2HybridWord cap p.secParam p.corrupted).State)
    (res : List Bool × List Bool)
    (hres : res ∈ OracleComp.support
      (wordHandle (authGMW2HybridWord cap) (WordInterface.net hcomMulPartyPort)
        (WordInterface.protocol (authGMWPartyPort 2) agmwNetPort)
        (fun _ _ => WordCodec.ofDecoder agmw2HybridWordStateDecoder) p req
        ((WordCodec.ofDecoder agmw2HybridWordStateDecoder :
          WordCodec (authGMW2HybridWord cap p.secParam p.corrupted).State).enc s))) :
    res.2.length ≤
      ((WordCodec.ofDecoder agmw2HybridWordStateDecoder :
        WordCodec (authGMW2HybridWord cap p.secParam p.corrupted).State).enc s).length +
      (512 * (((authGMWPartyPort 2).query ((authGMWPartyPort 2).queryDecoder.decode req.2)).length +
        (agmwNetPort.query (agmwNetPort.queryDecoder.decode req.2)).length) + 1024) := by
  rcases req with ⟨ch, w⟩
  let s0 : AGMW2HybridWordState := s
  have hs0 : (WordCodec.ofDecoder agmw2HybridWordStateDecoder :
      WordCodec (authGMW2HybridWord cap p.secParam p.corrupted).State).enc s =
      encAGMW2HybridWordState s0 := rfl
  rw [hs0] at hres ⊢
  rcases protocol_decodeQuery_sum (authGMWPartyPort 2) agmwNetPort ch w with ⟨hc, _⟩ | ⟨hc, _⟩
  · rw [wordHandle_authGMW2HybridWord_inl cap p ch w _ hc,
      agmw2HybridWordStateDecoder.decode_enc] at hres
    rw [ProbOracleComp.lowerWith_pure] at hres
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hres
    dsimp only
    by_cases hcor : ((authGMWPartyPort 2).queryDecoder.decode w).1 ∈ p.corrupted
    · simp only [hcor, ↓reduceIte]
      omega
    · simp only [hcor, ↓reduceIte]
      have hp := length_encAGMWPartyWordState_stepInput_le (cap p.secParam)
        ((authGMWPartyPort 2).queryDecoder.decode w).1
        ((authGMWPartyPort 2).queryDecoder.decode w).2
        (s0.partyList ((authGMWPartyPort 2).queryDecoder.decode w).1)
      have hq' : (authGMWPartyPort 2).query
          (((authGMWPartyPort 2).queryDecoder.decode w).1,
            ((authGMWPartyPort 2).queryDecoder.decode w).2) =
          (authGMWPartyPort 2).query ((authGMWPartyPort 2).queryDecoder.decode w) := rfl
      rw [hq'] at hp
      refine (length_encAGMWPartyWordState_setParty_le s0
        ((authGMWPartyPort 2).queryDecoder.decode w).1 _
        (d := 64 * ((authGMWPartyPort 2).query
          ((authGMWPartyPort 2).queryDecoder.decode w)).length + 128)
        (by rw [← add_assoc]; exact hp)).trans ?_
      omega
  · rw [wordHandle_authGMW2HybridWord_inr cap p ch w _ hc,
      agmw2HybridWordStateDecoder.decode_enc] at hres
    obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hres
    have hnet := length_encAGMW2HybridWordState_netStep_le (cap p.secParam) p.corrupted
      (agmwNetPort.queryDecoder.decode w) s0 p.replyBound y hy
    dsimp only [agmwNetPort, WordPort.ofDecoder] at hnet ⊢
    exact hnet.trans (by omega)

private noncomputable def authGMW2HybridWordCert {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (authGMW2HybridWord cap) (WordInterface.net hcomMulPartyPort)
      (WordInterface.protocol (authGMWPartyPort 2) agmwNetPort) where
  codec _ _ := WordCodec.ofDecoder agmw2HybridWordStateDecoder
  init := by
    have hinit : ComputableInPolyTime (fun _ : PPTParam 2 => ({} : AGMW2HybridWordState))
        (encPPTParam 2) encAGMW2HybridWordState :=
      ComputableInPolyTime.const (encIn := encPPTParam 2) (encOut := encAGMW2HybridWordState) {}
    exact (isPPTOn_iff_encoded.mp hinit.isPPTOn).congr fun _ => by
      dsimp only [authGMW2HybridWord, WordCodec.ofDecoder]
      simp only [map_pure]
      rfl
  handle := authGMW2HybridWordCert_handle hcap
  normalize := WordCodec.computable_normalize_ofDecoder agmw2HybridWordStateDecoder
  growth _ w :=
    512 * (((authGMWPartyPort 2).query ((authGMWPartyPort 2).queryDecoder.decode w)).length +
      (agmwNetPort.query (agmwNetPort.queryDecoder.decode w)).length) + 1024
  growth_poly :=
    ((PolyBounded.const 512).mul
      (((authGMWPartyPort 2).queryDecoder.computableInPolyTime.polyBounded_length.add
        agmwNetPort.queryDecoder.computableInPolyTime.polyBounded_length).comp (g := Prod.snd)
        (ComputableInPolyTime.snd (encPPTParam 2) encBits).polyBounded_length)).add
      (.const 1024)
  preserve := authGMW2HybridWordCert_preserve cap

/-- In the two-party word-port UC model over `(authGMWPartyPort 2, agmwNetPort, hcomMulPartyPort)`,
`authGMW2HybridWord cap` is uniform strict PPT whenever `cap` is computable in polynomial time
from unary `κ` to binary `encNat`. -/
theorem authGMW2HybridWord_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMW2HybridWord cap).IsPPT (authGMWPartyPort 2) agmwNetPort hcomMulPartyPort :=
  ⟨authGMW2HybridWordCert hcap⟩

private noncomputable def agmwCompNetBudget (_ : PPTParam 2) (w : List Bool) : ℕ :=
  match agmwCompNetPort.queryDecoder.decode w with
  | .inl nq => 128 * (agmwNetPort.query nq).length + 512
  | .inr sq => ((hcomMulPartyPort.sum hcomMulBackPort).query sq).length + 1

private theorem computable_agmwCompNetBudget :
    ComputableInPolyTime (fun x : PPTParam 2 × List Bool => agmwCompNetBudget x.1 x.2)
      (encProd (encPPTParam 2) encBits) encUnary := by
  let subQ := hcomMulPartyPort.sum hcomMulBackPort
  have hdec := agmwCompNetPort.queryDecoder.computableInPolyTime
  have hlen : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary := by
    realize_ppt
  have hL : ComputableInPolyTime (fun nq : AGMWNetQ => 128 * (agmwNetPort.query nq).length + 512)
      agmwNetPort.query encUnary := by
    have h1 : ComputableInPolyTime agmwNetPort.query agmwNetPort.query encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have h2 := hlen.comp h1
    realize_ppt
  have hR : ComputableInPolyTime (fun sq : RoutedNetQ 2 HComMulInput HComMulBackdoor =>
      (subQ.query sq).length + 1) subQ.query encUnary := by
    have h1 : ComputableInPolyTime subQ.query subQ.query encBits :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have h2 := hlen.comp h1
    realize_ppt
  have hSum : ComputableInPolyTime (Sum.elim (fun nq => 128 * (agmwNetPort.query nq).length + 512)
      (fun sq => (subQ.query sq).length + 1)) agmwCompNetPort.query encUnary := by
    change ComputableInPolyTime _ (encSum agmwNetPort.query subQ.query) encUnary
    fun_prop
  exact (hSum.comp (hdec.comp (.snd (encPPTParam 2) encBits))).of_enc_eq fun ⟨_, w⟩ =>
    congrArg encUnary (by
      dsimp only [agmwCompNetBudget, Function.comp_apply]
      cases agmwCompNetPort.queryDecoder.decode w <;> rfl)

/-- In the composed two-party word-port UC model over `(authGMWPartyPort 2, agmwCompNetPort)`,
`authGMW2WordProtocol cap` is uniform strict PPT whenever `cap` is computable in polynomial time
from unary `κ` to binary `encNat`. -/
theorem authGMW2WordProtocol_isPPT {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (authGMW2WordProtocol cap).IsPPT (authGMWPartyPort 2) agmwCompNetPort := by
  have hmulCap : ComputableInPolyTime (authGMW2MulCap cap) encUnary encNat := by
    change ComputableInPolyTime (fun κ => 6 * cap κ + 1) encUnary encNat
    realize_ppt
  obtain ⟨d, hd⟩ := fHComMulWord_exists_linear_cert hmulCap
  let a := (authGMW2HybridWordCert hcap).hybridWrap (nq := hcomMulPartyPort.sum hcomMulBackPort)
  refine a.isPPT_comp_of_steady d (fun _ _ _ => by
      dsimp only [a, PPTCertificate.hybridWrap, authGMW2HybridWordCert]
      exact le_rfl) agmwCompNetBudget
    computable_agmwCompNetBudget (fun p req s => ?_) (fun _ => 256)
    (ComputableInPolyTime.const 256) fun p q s y hy => ?_
  · rcases req with ⟨ch, w⟩
    dsimp only
    let s' : (authGMW2HybridWord cap p.secParam p.corrupted).State := s
    change OracleComp.IsCostBounded _
      (((hybridWrap (authGMW2HybridWord cap p.secParam p.corrupted)).handle
        ((WordInterface.protocol (authGMWPartyPort 2) agmwCompNetPort).decodeQuery ch w)).run
        s')
      (agmwCompNetBudget p w)
    rcases protocol_decodeQuery_sum (authGMWPartyPort 2) agmwCompNetPort ch w with
        ⟨_, hd⟩ | ⟨_, hd⟩
    · rw [hd, hybridWrap_handle_inl]
      exact (isCostBounded_liftParty (by
        dsimp only [authGMW2HybridWord, StateT.run]; split_ifs <;> exact .pure _ 0)).mono
        (Nat.zero_le _)
    · rw [hd]
      cases hq : agmwCompNetPort.queryDecoder.decode w with
      | inl nq =>
        rw [hybridWrap_handle_inr_inl]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
          ((isCostBounded_liftParty (isCostBounded_agmwNetHandleWord (cap p.secParam)
            p.corrupted nq s')).mono (by simp only [agmwCompNetBudget, hq]; exact le_rfl))
      | inr sq =>
        rw [hybridWrap_handle_inr_inr]
        refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
        refine (OracleComp.IsCostBounded.liftBind _ _ 0 (fun _ => .pure _ 0)).mono ?_
        dsimp only [WordInterface.requestCost, WordInterface.protocol, WordInterface.sum,
          WordInterface.net, WordInterface.request, agmwCompNetBudget]
        rw [hq]
        simp only [Sum.elim_inr]
        omega
  · have hlin := hd p q s y hy
    exact ⟨hlin.1.trans (by omega), hlin.2.trans (by omega)⟩

/-! ### Checked non-vacuity and boundary witnesses -/

/- `authGMW2HybridWord_isPPT` and `authGMW2WordProtocol_isPPT` instantiate cleanly on a constant
polynomial-time circuit capacity `fun _ => 4`. -/
private example :
    (authGMW2HybridWord (fun _ => 4)).IsPPT (authGMWPartyPort 2) agmwNetPort hcomMulPartyPort ∧
      (authGMW2WordProtocol (fun _ => 4)).IsPPT (authGMWPartyPort 2) agmwCompNetPort :=
  ⟨authGMW2HybridWord_isPPT (.const 4), authGMW2WordProtocol_isPPT (.const 4)⟩

/- Boundary check: out-of-bounds party queries and `cap = 0` reject cleanly while encoded
word lengths remain positive. -/
private example :
    ((AGMWPartyWordState.stepInput 0 0 (.commitInput 0 0 true) {}).1 = none ∧
      (AGMWPartyWordState.stepInput 0 0 (.queryWire 0) {}).2.aborted = false ∧
      0 < (encAGMW2HybridWordState ({} : AGMW2HybridWordState)).length) := by
  decide

end Cslib.Crypto.Protocols.UC

end
