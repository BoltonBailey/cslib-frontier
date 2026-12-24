/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComMul.SimWordState.Core
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases

/-!
# Encoded-State Growth of `authGMW2SimWord`

Additive encoded-state and reply growth bounds for one activation of the word-state simulator
`authGMW2SimWord cap` (`AuthGMWFromHComMul.SimWordState.Core`, #1212), linear in the encoded
`agmwRealNetPort` query and independent of the security parameter, the corruption set, and every
ideal-functionality reply. `AuthGMWFromHComMul.SimWordState` consumes these bounds to build the
uniform strict-PPT certificate of `authGMW2SimWord cap`.

## Main results

* `Cslib.Crypto.Protocols.UC.authGMW2SimWord_growth`: every supported activation of
  `authGMW2SimWord cap κ C`, lowered over any reply bound, returns a reply and a new word state
  whose encodings exceed the old encoded state by at most `2 ^ 16 * (|q| + 1)` bits, where `|q|` is
  the length of the encoded `agmwRealNetPort` query.

## Scope and guarantees

All statements live in this library's two-party, static-corruption, pull-based UC model. No
equivalence with interactive Turing machine UC [Canetti2020] is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability

private theorem length_encAGMWSimWordState (s : AGMWSimWordState) :
    (encAGMWSimWordState s).length =
      2 * (encAGMW2HybridWordState s.parties).length + (encHComMulWordState s.hm).length + 1 := by
  enc_len [encAGMWSimWordState_apply, encAGMWSimWordStateFields]

private theorem slen_mk_le (s : AGMWSimWordState) (P : AGMW2HybridWordState)
    (H : HComMulWordState) {dP dH : ℕ}
    (hP : (encAGMW2HybridWordState P).length ≤ (encAGMW2HybridWordState s.parties).length + dP)
    (hH : (encHComMulWordState H).length ≤ (encHComMulWordState s.hm).length + dH) :
    (encAGMWSimWordState { parties := P, hm := H }).length ≤
      (encAGMWSimWordState s).length + 2 * dP + dH := by
  rw [length_encAGMWSimWordState, length_encAGMWSimWordState]
  dsimp only
  omega

private theorem slen_setParty_le (s : AGMWSimWordState) (i : Fin 2) (p' : AGMWPartyWordState)
    (H : HComMulWordState) {dP dH : ℕ}
    (hp : (encAGMWPartyWordState p').length ≤
      (encAGMWPartyWordState (s.parties.partyList i)).length + dP)
    (hH : (encHComMulWordState H).length ≤ (encHComMulWordState s.hm).length + dH) :
    (encAGMWSimWordState { parties := s.parties.setParty i p', hm := H }).length ≤
      (encAGMWSimWordState s).length + 4 * dP + dH :=
  (slen_mk_le s _ H (length_encAGMWPartyWordState_setParty_le s.parties i p' hp) hH).trans
    (by omega)

/-! ### Shadow `HComMulWordState` growth -/

private theorem hlen_stepInput_le (hm : HComMulWordState) (i : Fin 2) (x : HComMulInput) {d : ℕ}
    (hx : (encHComMulInput x).length ≤ d) :
    (encHComMulWordState (hm.stepInput i x).2).length ≤
      (encHComMulWordState hm).length + 64 * d + 512 := by
  have h1 := HComMulWordState.length_stepInput_le (i, x) hm
  have h2 := length_hcomMulPartyPort_query_le (i := i) x
  dsimp only at h1
  omega

private theorem hlen_agmwSimCommitWord_le (i : Fin 2) (id : ℕ) (hm : HComMulWordState) :
    (encHComMulWordState (agmwSimCommitWord i id hm)).length ≤
      (encHComMulWordState hm).length + 128 * (encNat id).length + 1024 :=
  (hlen_stepInput_le hm i (.commit id false) (d := 2 * (encNat id).length + 8) (by
    rw [encHComMulInput_apply]
    enc_len [encHComMulInput_toSum])).trans (by omega)

private theorem hlen_agmwSimProveAndWord_le (i : Fin 2) (a b d : ℕ) (hm : HComMulWordState) :
    (encHComMulWordState (agmwSimProveAndWord i a b d hm)).length ≤
      (encHComMulWordState hm).length +
        16 * ((encNat a).length + (encNat b).length + (encNat d).length) + 64 := by
  have hslot : (encAndSlotState (.pending a b)).length ≤
      2 * (encNat a).length + (encNat b).length + 6 := by
    simp only [encAndSlotState, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
      andSlotEquiv, Equiv.coe_fn_mk, length_encSum, Sum.elim_inl, Sum.elim_inr]
    enc_len
  dsimp only [agmwSimProveAndWord]
  split_ifs
  all_goals first
    | omega
    | (rw [length_encHComMulWordState, length_encHComMulWordState]
       dsimp only
       enc_len [encHComAndWordState_apply, encHComAndWordStateFields, encList_cons, hslot])

private theorem hlen_agmwSetBankOpenedWord_le (hm : HComMulWordState) (i : Fin 2) (ids : List ℕ)
    (v : Bool) :
    (encHComMulWordState (agmwSetBankOpenedWord hm i ids v)).length ≤
      (encHComMulWordState hm).length + 32 * (encList encNat ids).length + 128 := by
  have h := length_encHComAndWordState_setBank_le hm.hcomAnd i
    { hm.hcomAnd.hcom.bank i with opened := (ids, v) :: (hm.hcomAnd.hcom.bank i).opened }
    (d := 8 * (encList encNat ids).length + 32) (by
      rw [encHComWordState_apply, encHComWordState_apply]
      dsimp only
      enc_len [encHComWordStateFields, encList_cons])
  dsimp only at h
  rw [length_encHComMulWordState, length_encHComMulWordState]
  dsimp only [agmwSetBankOpenedWord]
  omega

private theorem length_encNat_agmwSlot_le (w : ℕ) :
    (encNat (agmwSlotShare w)).length ≤ (encNat w).length + 5 ∧
      (encNat (agmwSlotLocAnd w)).length ≤ (encNat w).length + 6 := by
  rw [agmwSlotShare, agmwSlotLocAnd]
  exact ⟨length_encNat_lin6 1 w, length_encNat_lin6 2 w⟩

/-- Encoded lengths of the shadow `fHComMul` inputs issued by `authGMW2SimWord`. -/
private theorem length_encHComMulInput_reqMul (w w₁ w₂ : ℕ) (r : Fin 2) :
    (encHComMulInput (.reqMul (agmwMulAB w) (agmwSpecAB w w₁ w₂))).length ≤
        2 * (encNat w₁).length + 2 * (encNat w₂).length + 16 * (encNat w).length + 128 ∧
      (encHComMulInput (.reqMul (agmwMulBA w) (agmwSpecBA w w₁ w₂))).length ≤
        2 * (encNat w₁).length + 2 * (encNat w₂).length + 16 * (encNat w).length + 128 ∧
      (encHComMulInput (.reqMul (agmwMulPad w r) (agmwSpecPad w r))).length ≤
        16 * (encNat w).length + 128 := by
  obtain ⟨s1, s2, s3, s4, m1⟩ := And.intro (length_encNat_lin6 1 w₁) <| And.intro
    (length_encNat_lin6 1 w₂) <| And.intro (length_encNat_lin6 3 w) <| And.intro
      (length_encNat_lin6 4 w) (length_encNat_lin4 1 w)
  have m0 : (encNat (4 * w)).length ≤ (encNat w).length + 4 := by
    simpa using length_encNat_lin4 0 w
  have h0 : (encNat 0).length ≤ 4 := by decide
  have m2 : (encNat (4 * w + 2 + (r : ℕ))).length ≤ (encNat w).length + 7 :=
    add_assoc (4 * w) 2 (r : ℕ) ▸ (length_encNat_lin4 (2 + (r : ℕ)) w).trans (by omega)
  have p2 : (encNat (6 * w + 5 + (r : ℕ))).length ≤ (encNat w).length + 10 :=
    add_assoc (6 * w) 5 (r : ℕ) ▸ (length_encNat_lin6 (5 + (r : ℕ)) w).trans (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> rw [encHComMulInput_apply]
  · enc_len [encHComMulInput_toSum, agmwMulAB, agmwSpecAB, encMulSpec_apply, encMulSpecFields,
      agmwSlotShare, agmwSlotMulAB]
  · enc_len [encHComMulInput_toSum, agmwMulBA, agmwSpecBA, encMulSpec_apply, encMulSpecFields,
      agmwSlotShare, agmwSlotMulBA]
  · enc_len [encHComMulInput_toSum, agmwMulPad, agmwSpecPad, encMulSpec_apply, encMulSpecFields,
      agmwSlotZero, agmwSlotPad]

private theorem length_encList_agmwLin_le (w : ℕ) (r : Fin 2) :
    (encList encNat (agmwLinAnd w)).length ≤ 16 * (encNat w).length + 160 ∧
      (encList encNat (agmwLinOpen w r)).length ≤ 8 * (encNat w).length + 80 := by
  have s1 := length_encNat_lin6 1 w
  have s2 := length_encNat_lin6 2 w
  have s3 := length_encNat_lin6 3 w
  have s4 := length_encNat_lin6 4 w
  have p2 : (encNat (6 * w + 5 + (r : ℕ))).length ≤ (encNat w).length + 10 :=
    add_assoc (6 * w) 5 (r : ℕ) ▸ (length_encNat_lin6 (5 + (r : ℕ)) w).trans (by omega)
  constructor
  · enc_len [agmwLinAnd, agmwSlotShare, agmwSlotLocAnd, agmwSlotMulAB, agmwSlotMulBA]
  · enc_len [agmwLinOpen, agmwSlotShare, agmwSlotPad]

/-! ### Pure state updates -/

private theorem length_encAGMWPartyWordState_wire_le (p : AGMWPartyWordState) (w : ℕ)
    (op : AuthGMWWireOp 2) :
    (encAGMWPartyWordState { p with wireCmd := (w, op) :: p.wireCmd, started := w :: p.started }
      ).length ≤
      (encAGMWPartyWordState p).length +
        (64 * (encNat w).length + 64 * (encAuthGMWWireOp 2 op).length + 128) := by
  enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields]

private theorem length_encAGMWPartyWordState_share_le (p : AGMWPartyWordState) (w : ℕ) :
    (encAGMWPartyWordState { p with shareCommitted := w :: p.shareCommitted }).length ≤
      (encAGMWPartyWordState p).length + (64 * (encNat w).length + 64) := by
  enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields]

private theorem length_encAGMWPartyWordState_wireShare_le (p : AGMWPartyWordState) (w : ℕ)
    (op : AuthGMWWireOp 2) :
    (encAGMWPartyWordState { p with
      wireCmd := (w, op) :: p.wireCmd
      started := w :: p.started
      shareCommitted := w :: p.shareCommitted }).length ≤
      (encAGMWPartyWordState p).length +
        (128 * (encNat w).length + 64 * (encAuthGMWWireOp 2 op).length + 192) := by
  have h := length_encAGMWPartyWordState_share_le p w
  exact (length_encAGMWPartyWordState_wire_le
    { p with shareCommitted := w :: p.shareCommitted } w op).trans (by omega)

private theorem slen_agmwSimInitZeroWord_le (C : Finset (Fin 2)) (i : Fin 2)
    (s : AGMWSimWordState) :
    (encAGMWSimWordState (agmwSimInitZeroWord C i s)).length ≤
      (encAGMWSimWordState s).length + 2048 := by
  dsimp only [agmwSimInitZeroWord]
  split_ifs
  · have h := hlen_agmwSimCommitWord_le i agmwSlotZero s.hm
    have h0 : (encNat agmwSlotZero).length ≤ 4 := by decide
    exact (slen_setParty_le s i _ _ (dP := 8) (dH := 128 * 4 + 1024)
      (by enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields])
      (by omega)).trans (by omega)
  · omega

private theorem slen_agmwSimStartWireBodyWord_le (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2)
    (s : AGMWSimWordState) :
    (encAGMWSimWordState (agmwSimStartWireBodyWord i w op s)).length ≤
      (encAGMWSimWordState s).length +
        4096 * ((encNat w).length + (encAuthGMWWireOp 2 op).length) + 32768 := by
  have ⟨s1, s2⟩ := length_encNat_agmwSlot_le w
  dsimp only [agmwSimStartWireBodyWord]
  cases has : agmwAsAnd op with
  | some ws =>
    obtain ⟨w₁, w₂⟩ := ws
    have hw12 := length_encNat_agmwAsAnd_le has
    have t1 := (length_encNat_agmwSlot_le w₁).1
    have t2 := (length_encNat_agmwSlot_le w₂).1
    obtain ⟨hAB, hBA, -⟩ := length_encHComMulInput_reqMul w w₁ w₂ 0
    simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
    have h1 := hlen_agmwSimCommitWord_le i (agmwSlotLocAnd w) s.hm
    have h2 := hlen_agmwSimProveAndWord_le i (agmwSlotShare w₁) (agmwSlotShare w₂)
      (agmwSlotLocAnd w) (agmwSimCommitWord i (agmwSlotLocAnd w) s.hm)
    refine (slen_setParty_le s i _ _
      (length_encAGMWPartyWordState_wire_le (s.parties.partyList i) w op)
      (dH := 2560 * (encNat w).length + 384 * (encAuthGMWWireOp 2 op).length + 24576)
      ?_).trans (by omega)
    have h3 := hlen_stepInput_le (agmwSimProveAndWord i (agmwSlotShare w₁) (agmwSlotShare w₂)
      (agmwSlotLocAnd w) (agmwSimCommitWord i (agmwSlotLocAnd w) s.hm)) i _ hAB
    exact (hlen_stepInput_le _ i _ hBA).trans (by omega)
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    have h1 := hlen_agmwSimCommitWord_le i (agmwSlotShare w) s.hm
    refine (slen_setParty_le s i _ _
      (dH := 512 * (encNat w).length + 128 * (encAuthGMWWireOp 2 op).length + 4096)
      (length_encAGMWPartyWordState_wireShare_le (s.parties.partyList i) w op) ?_).trans
      (by omega)
    cases hgo : agmwGateOpen i w op with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact h1.trans (by omega)
    | some g =>
      have hids := length_encList_agmwGateOpen_le hgo
      have h2 := hlen_agmwSetBankOpenedWord_le
        (agmwSimCommitWord i (agmwSlotShare w) s.hm) i g.1 g.2
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some]
      exact h2.trans (by omega)

private theorem slen_agmwSimFinishAndShareWord_le (c : ℕ) (C : Finset (Fin 2)) (i : Fin 2)
    (w : ℕ) (s : AGMWSimWordState) :
    (encAGMWSimWordState (agmwSimFinishAndShareWord c C i w s)).length ≤
      (encAGMWSimWordState s).length + 2048 * (encNat w).length + 16384 := by
  have s1 := (length_encNat_agmwSlot_le w).1
  have hl := (length_encList_agmwLin_le w 0).1
  dsimp only [agmwSimFinishAndShareWord]
  split_ifs
  · have h1 := hlen_agmwSimCommitWord_le i (agmwSlotShare w) s.hm
    have h2 := hlen_agmwSetBankOpenedWord_le (agmwSimCommitWord i (agmwSlotShare w) s.hm) i
      (agmwLinAnd w) false
    exact (slen_setParty_le s i _ _ (dP := 64 * (encNat w).length + 128)
      (dH := 1024 * (encNat w).length + 8192)
      (by enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields])
      (by omega)).trans (by omega)
  · omega

private theorem slen_agmwSetReadyWord_le (C : Finset (Fin 2)) (w : ℕ) (s : AGMWSimWordState) :
    (encAGMWSimWordState { s with parties := agmwSetReadyWord C w s.parties }).length ≤
      (encAGMWSimWordState s).length + 256 * (encNat w).length + 512 := by
  refine (slen_mk_le s _ s.hm (dP := 128 * (encNat w).length + 256) (dH := 0) ?_
    (by omega)).trans (by omega)
  dsimp only [agmwSetReadyWord]
  split_ifs <;> enc_len [encAGMW2HybridWordState_apply, encAGMW2HybridWordStateFields,
    encAGMWPartyWordState_apply, encAGMWPartyWordStateFields]

private theorem slen_agmwSetAbortWord_le (C : Finset (Fin 2)) (s : AGMWSimWordState) :
    (encAGMWSimWordState { s with parties := agmwSetAbortWord C s.parties }).length ≤
      (encAGMWSimWordState s).length + 64 := by
  refine (slen_mk_le s _ s.hm (dP := 16) (dH := 0) ?_ (by omega)).trans (by omega)
  dsimp only [agmwSetAbortWord]
  split_ifs <;> enc_len [encAGMW2HybridWordState_apply, encAGMW2HybridWordStateFields,
    encAGMWPartyWordState_apply, encAGMWPartyWordStateFields]

private theorem slen_startOpen_le (i : Fin 2) (w : ℕ) (r : Fin 2) (s : AGMWSimWordState) :
    (encAGMWSimWordState
      { parties := s.parties.setParty i { (s.parties.partyList i) with
          openStarted := (w, r) :: (s.parties.partyList i).openStarted },
        hm := (s.hm.stepInput i (.reqMul (agmwMulPad w r) (agmwSpecPad w r))).2 }).length ≤
      (encAGMWSimWordState s).length + 2048 * (encNat w).length + 16384 := by
  have hr : (encFinEnum (Fin 2) r).length < 2 := by
    simpa only [Nat.card_fin] using length_encFinEnum_lt r
  have hpad := (length_encHComMulInput_reqMul w 0 0 r).2.2
  exact (slen_setParty_le s i _ _ (dP := 64 * (encNat w).length + 128)
    (dH := 1024 * (encNat w).length + 8704)
    (by enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields])
    ((hlen_stepInput_le s.hm i _ hpad).trans (by omega))).trans (by omega)

private theorem slen_agmwSimSendOpenStateWord_le (w : ℕ) (r : Fin 2) (d : Bool)
    (s : AGMWSimWordState) :
    (encAGMWSimWordState (agmwSimSendOpenStateWord w r d s)).length ≤
      (encAGMWSimWordState s).length + 2048 * (encNat w).length + 16384 := by
  have hr : (encFinEnum (Fin 2) r).length < 2 := by
    simpa only [Nat.card_fin] using length_encFinEnum_lt r
  have hl := (length_encList_agmwLin_le w r).2
  have h := hlen_agmwSetBankOpenedWord_le s.hm (1 - r) (agmwLinOpen w r) d
  exact (slen_setParty_le s (1 - r) _ _ (dP := 64 * (encNat w).length + 128)
    (dH := 256 * (encNat w).length + 2688)
    (by enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields])
    (by omega)).trans (by omega)

private theorem slen_finalizeOpen_le (w : ℕ) (r : Fin 2) (s : AGMWSimWordState) :
    (encAGMWSimWordState { s with
      parties := s.parties.setParty r { (s.parties.partyList r) with
        opened := (w, false) :: (s.parties.partyList r).opened } }).length ≤
      (encAGMWSimWordState s).length + 2048 * (encNat w).length + 16384 :=
  (slen_setParty_le s r _ s.hm (dP := 64 * (encNat w).length + 128) (dH := 0)
    (by enc_len [encAGMWPartyWordState_apply, encAGMWPartyWordStateFields])
    (by omega)).trans (by omega)

/-! ### Network handler -/

private theorem length_agmwNetQ_le (i : Fin 2) (w : ℕ) (op : AuthGMWWireOp 2) (r : Fin 2) :
    (encNat w).length + (encAuthGMWWireOp 2 op).length ≤
        (agmwNetPort.query (.startWire i w op)).length ∧
      (encNat w).length ≤ (agmwNetPort.query (.finishAndShare i w)).length ∧
      (encNat w).length ≤ (agmwNetPort.query (.finalizeWire w op)).length ∧
      (encNat w).length ≤ (agmwNetPort.query (.startOpen i w r)).length ∧
      (encNat w).length ≤ (agmwNetPort.query (.sendOpen w r)).length ∧
      (encNat w).length ≤ (agmwNetPort.query (.finalizeOpen w r)).length := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · change _ ≤ (encAGMWNetQ _).length
      rw [encAGMWNetQ_apply]
      enc_len [encAGMWNetQ_toSum]

private theorem allOut_length_agmwSimNetWord (c : ℕ) (C : Finset (Fin 2)) (q : AGMWNetQ)
    (s : AGMWSimWordState) :
    AllOut (fun s' : AGMWSimWordState =>
        (encAGMWSimWordState s').length ≤
          (encAGMWSimWordState s).length + 4096 * (agmwNetPort.query q).length + 32768)
      (agmwSimNetWord c C q s) := by
  intro y hy
  dsimp only [agmwSimNetWord] at hy
  cases q with
  | initZero i =>
    rw [OracleComp.eq_of_mem_supportWith_pure hy]
    exact (slen_agmwSimInitZeroWord_le C i s).trans (by omega)
  | startWire i w op =>
    have h := slen_agmwSimStartWireBodyWord_le i w op s
    have hq := (length_agmwNetQ_le i w op 0).1
    dsimp only [agmwSimStartWireWord] at hy
    supp_cases hy <;> (try split_ifs) <;> omega
  | finishAndShare i w =>
    have hq := (length_agmwNetQ_le i w (.input 0) 0).2.1
    rw [OracleComp.eq_of_mem_supportWith_pure hy]
    exact (slen_agmwSimFinishAndShareWord_le c C i w s).trans (by omega)
  | finalizeWire w op =>
    have h := slen_agmwSetReadyWord_le C w s
    have hq := (length_agmwNetQ_le 0 w op 0).2.2.1
    dsimp only [agmwSimFinalizeWireWord, agmwSubmitCorruptVoteWord] at hy
    supp_cases hy <;> omega
  | startOpen i w r =>
    have h := slen_startOpen_le i w r s
    have hq := (length_agmwNetQ_le i w (.input 0) r).2.2.2.1
    dsimp only [agmwSimStartOpenWord] at hy
    supp_cases hy <;> (try split_ifs) <;> first | omega | exact h.trans (by omega)
  | sendOpen w r =>
    have h := fun d => slen_agmwSimSendOpenStateWord_le w r d s
    have hq := (length_agmwNetQ_le 0 w (.input 0) r).2.2.2.2.1
    dsimp only [agmwSimSendOpenWord] at hy
    supp_cases hy <;> first | omega | exact (h _).trans (by omega)
  | finalizeOpen w r =>
    have h := slen_finalizeOpen_le w r s
    have hq := (length_agmwNetQ_le 0 w (.input 0) r).2.2.2.2.2
    dsimp only [agmwSimFinalizeOpenWord] at hy
    supp_cases hy <;> first | omega | exact h.trans (by omega)
  | abort =>
    have h := slen_agmwSetAbortWord_le C s
    dsimp only [agmwSimAbortWord] at hy
    supp_cases hy <;> omega

/-! ### Routed `fHComMul` sub-network -/

private theorem agmwSimStepBackdoorWord_bounds (bq : HComMulBackdoor) (hm : HComMulWordState) :
    (hcomMulBackPort.reply (agmwSimStepBackdoorWord bq hm).1).length ≤
        (encHComMulWordState hm).length + 64 * (hcomMulBackPort.query bq).length + 256 ∧
      (encHComMulWordState (agmwSimStepBackdoorWord bq hm).2).length ≤
        (encHComMulWordState hm).length + 64 * (hcomMulBackPort.query bq).length + 192 := by
  cases bq with
  | computeMul mId cs =>
    have hAck : (hcomMulBackPort.reply .ack).length ≤ 256 := by decide
    refine ⟨hAck.trans (by omega), ?_⟩
    dsimp only [agmwSimStepBackdoorWord, agmwSimComputeMulWord]
    repeat' split
    all_goals first | omega | exact HComMulWordState.length_addShares_le _ _ cs _
  | _ =>
    exact ⟨HComMulWordState.length_reply_stepBackdoorWith_le false _ hm,
      HComMulWordState.length_stepBackdoorWith_le false _ hm⟩

private theorem length_realQuery_le (nq : AGMWNetQ) (i : Fin 2) (x : HComMulInput)
    (bq : HComMulBackdoor) :
    (agmwNetPort.query nq).length ≤ (agmwRealNetPort.query (.inr (.inl nq))).length ∧
      (hcomMulPartyPort.query (i, x)).length ≤
        (agmwRealNetPort.query (.inr (.inr (.inl (i, x))))).length ∧
      (hcomMulBackPort.query bq).length ≤
        (agmwRealNetPort.query (.inr (.inr (.inr bq)))).length := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · dsimp only [agmwRealNetPort, agmwCompNetPort, WordPort.sum]
      enc_len

private theorem length_realReply_le (o : Option HComMulOutput) (br : HComMulBackR) :
    (agmwRealNetPort.reply (.inl none)).length ≤ 16 ∧
      (agmwRealNetPort.reply (.inr (.inl .ack))).length ≤ 16 ∧
      (agmwRealNetPort.reply (.inr (.inr (.inl o)))).length ≤
        (hcomMulPartyPort.reply o).length + 4 ∧
      (agmwRealNetPort.reply (.inr (.inr (.inr br)))).length ≤
        (hcomMulBackPort.reply br).length + 4 := by
  refine ⟨by decide, by decide, ?_, ?_⟩ <;>
    · dsimp only [agmwRealNetPort, agmwCompNetPort, WordPort.sum]
      enc_len

private theorem authGMW2SimWord_growth_sub_in (C : Finset (Fin 2)) (i : Fin 2)
    (x : HComMulInput) (s : AGMWSimWordState) :
    let res := routedPure C HComMulWordState.stepInput agmwSimStepBackdoorWord
      (.inl (i, x)) s.hm
    (agmwRealNetPort.reply (.inr (.inr res.1))).length ≤
        (encAGMWSimWordState s).length +
          64 * (agmwRealNetPort.query (.inr (.inr (.inl (i, x))))).length + 512 ∧
      (encAGMWSimWordState { s with hm := res.2 }).length ≤
        (encAGMWSimWordState s).length +
          64 * (agmwRealNetPort.query (.inr (.inr (.inl (i, x))))).length + 512 := by
  intro res
  have hs := length_encAGMWSimWordState s
  have hq := (length_realQuery_le .abort i x (.computeMul 0 false)).2.1
  have hrep := HComMulWordState.length_reply_stepInput_le i x s.hm
  have hstep := HComMulWordState.length_stepInput_le (i, x) s.hm
  simp only [res, routedPure_inl]
  split_ifs
  · have hr' := (length_realReply_le (s.hm.stepInput i x).1 .ack).2.2.1
    have hs' := length_encAGMWSimWordState { s with hm := (s.hm.stepInput i x).2 }
    dsimp only at hstep hs' ⊢
    exact ⟨hr'.trans (by omega), by omega⟩
  · have hn : (hcomMulPartyPort.reply none).length ≤ 80 := by decide
    have hr := (length_realReply_le none .ack).2.2.1
    simp only [length_encAGMWSimWordState]
    exact ⟨hr.trans (by omega), by omega⟩

private theorem authGMW2SimWord_growth_sub (C : Finset (Fin 2))
    (subQ : RoutedNetQ 2 HComMulInput HComMulBackdoor) (s : AGMWSimWordState) :
    let res := routedPure C HComMulWordState.stepInput agmwSimStepBackdoorWord subQ s.hm
    (agmwRealNetPort.reply (.inr (.inr res.1))).length ≤
        (encAGMWSimWordState s).length +
          64 * (agmwRealNetPort.query (.inr (.inr subQ))).length + 512 ∧
      (encAGMWSimWordState { s with hm := res.2 }).length ≤
        (encAGMWSimWordState s).length +
          64 * (agmwRealNetPort.query (.inr (.inr subQ))).length + 512 := by
  rcases subQ with ⟨i, x⟩ | bq
  · exact authGMW2SimWord_growth_sub_in C i x s
  · intro res
    have hs := length_encAGMWSimWordState s
    have hq := (length_realQuery_le .abort 0 (.queryCommit 0) bq).2.2
    obtain ⟨hrep, hstep⟩ := agmwSimStepBackdoorWord_bounds bq s.hm
    have hr' := (length_realReply_le none (agmwSimStepBackdoorWord bq s.hm).1).2.2.2
    have hs' := length_encAGMWSimWordState { s with hm := (agmwSimStepBackdoorWord bq s.hm).2 }
    simp only [res, routedPure_inr]
    dsimp only at hs'
    exact ⟨hr'.trans (by omega), by omega⟩

/-- Every supported activation of `authGMW2SimWord cap κ C`, lowered over any reply bound `b`,
returns a reply and a new word state whose encodings exceed the old encoded state by at most
`2 ^ 16 * (|q| + 1)` bits, for `|q|` the length of the encoded `agmwRealNetPort` query. -/
theorem authGMW2SimWord_growth (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (b : ℕ)
    (q : AGMWRealQ) (s : AGMWSimWordState) (y : AGMWRealR × AGMWSimWordState)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith
      (WordInterface.net (authGMWIdealNetPort 2)) b
      (((authGMW2SimWord cap κ C).handle q).run s))) :
    (agmwRealNetPort.reply y.1).length ≤
        (encAGMWSimWordState s).length + 2 ^ 16 * ((agmwRealNetPort.query q).length + 1) ∧
      (encAGMWSimWordState y.2).length ≤
        (encAGMWSimWordState s).length + 2 ^ 16 * ((agmwRealNetPort.query q).length + 1) := by
  have hy' := ProbOracleComp.support_lowerWith_subset _ _ _ hy
  have hr := length_realReply_le none .ack
  rcases q with x | nq | subQ
  · rw [OracleComp.eq_of_mem_supportWith_pure hy']
    exact ⟨hr.1.trans (by omega), Nat.le_add_right _ _⟩
  · change y ∈ OracleComp.support ((fun s' => ((.inr (.inl .ack) : AGMWRealR), s')) <$>
      agmwSimNetWord (cap κ) C nq s) at hy'
    obtain ⟨s', hs', rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hy'
    have h := allOut_length_agmwSimNetWord (cap κ) C nq s s' hs'
    have hq := (length_realQuery_le nq 0 (.queryCommit 0) (.computeMul 0 false)).1
    exact ⟨hr.2.1.trans (by omega), h.trans (by omega)⟩
  · rw [OracleComp.eq_of_mem_supportWith_pure hy']
    have h := authGMW2SimWord_growth_sub C subQ s
    exact ⟨h.1.trans (by omega), h.2.trans (by omega)⟩

end Cslib.Crypto.Protocols.UC

end
