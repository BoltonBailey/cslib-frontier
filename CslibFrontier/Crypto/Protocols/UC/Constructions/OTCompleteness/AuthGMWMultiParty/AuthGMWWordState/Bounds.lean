/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.StateCodec
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWWordState.HybridEquiv
import CslibFrontier.Crypto.Protocols.UC.Functionality.AuthGMW.PolyTime
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Tactic.EncLen

/-!
# Encoded-State Growth and Request-Cost Bounds for `authGMWHybridWord`

Proves the two quantitative bounds consumed privately by `AuthGMWMultiParty.AuthGMWWordState` to
certify `authGMWHybridWord` and compose it via `StepPolyBounded.isPPT_comp` (#1212):

1. **Steady additive state growth** (`length_partyStep_hybrid_le`, `length_netHandleWord_le`): every
   party or outer-network activation increases `(encHybridState n st).length` by at most
   `hybridGrowthSlope n * |q| + hybridGrowthConst n`, independent of `st` and `PPTParam.replyBound`.
2. **State-independent per-activation request cost** (`isCostBounded_netHandleWord`): because
   `PartyState.wireCmdAt c` filters out-of-bounds wire commands even on off-image decoded states,
   every subroutine query issued by `netHandleWord κ c C q st` references slot and multiplication
   IDs strictly below `mpGMWMultiStride n κ * c` or `1 + mpGMWPairStride κ * c` and opening lists of
   length at most `n + 3`. Combining the per-query cost bound `singleQueryCostBound n κ c` (via
   `ProbOracleComp.QueriesSatisfy` and `OracleComp.IsQueryBounded.isCostBounded_mul`) with the
   existing call-count bound `authGMWHybrid_polyBounded` (transferred along `map_netHandleWord`)
   yields `IsCostBounded (subIface n).requestCost (netHandleWord κ c C q st) (netCostBound n κ c)`.

All declarations live in `Cslib.Crypto.Protocols.UC.AuthGMWWordState` in this library's fixed-`n`,
static-corruption, pull-based word-port UC model; no equivalence with interactive Turing machine UC
[Canetti2020] is claimed.

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.hybridGrowthSlope`, `hybridGrowthConst`: fixed-`n`
  linear state-growth constants.
* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.slotLenBound`, `singleQueryCostBound`, `netCostBound`:
  state-independent per-slot, per-query, and per-activation request-cost bounds.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.length_partyStep_hybrid_le`: additive encoded-state
  growth of one honest `PartyState.stepInput` update.
* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.length_netHandleWord_le`: steady additive
  encoded-state growth of `netHandleWord`.
* `Cslib.Crypto.Protocols.UC.AuthGMWWordState.isCostBounded_netHandleWord`: uniform
  `(subIface n).requestCost` bound for `netHandleWord` on every state `st`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWWordState

open Turing.MultiTapeTM Cslib.Probability

local macro "enc_netq" : tactic =>
  `(tactic| enc_len [encAuthGMWNetQ, Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
    authGMWNetQEquiv, Equiv.coe_fn_mk])

/-! ### Exact encoded-state lengths and update-growth helpers -/

/-- Linear slope (in the decoded request length) of `authGMWHybridWord`'s state growth. -/
abbrev hybridGrowthSlope (n : ℕ) : ℕ := 16 * n + 128

/-- Additive constant of `authGMWHybridWord`'s per-activation state growth. -/
abbrev hybridGrowthConst (n : ℕ) : ℕ := 128 * n + 256

private theorem length_encBoolRow {n : ℕ} (f : Fin n → Bool) :
    (encFinFn n encBool f).length = 3 * n := by
  rw [length_encFinFn]
  simp [Nat.mul_comm]

private theorem length_encWire {n : ℕ} (ws : WireState n) :
    (encWireState n ws).length =
      2 * (encList (encProd encNat (encAuthGMWWireOp n)) ws.wireCmd).length +
      2 * (encList (encProd encNat encBool) ws.inputVal).length +
      2 * (encBool ws.zeroCommitted).length +
      2 * (encList encNat ws.started).length +
      2 * (encList (encProd encNat encBool) ws.share).length +
      2 * (encList (encProd encNat encBool) ws.locAnd).length +
      2 * (encList (encProd encNat (encFinFn n encBool)) ws.crossShare).length +
      (encList encNat ws.ready).length + 7 := by
  enc_len [encWireState_apply, encWireStateFields]

private theorem length_encSac (sc : SacState) :
    (encSacState sc).length =
      2 * (encList (encProd (encProd encNat encNat) encBool) sc.mask).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) sc.prod).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) sc.coin).length +
      2 * (encList (encProd encNat encNat) sc.coinOpened).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) sc.dOpen).length +
      2 * (encList (encProd (encProd encNat encNat) encBool) sc.vOpen).length +
      (encList (encProd encNat encNat) sc.verified).length + 6 := by
  enc_len [encSacState_apply, encSacStateFields]

private theorem length_encOpen {n : ℕ} (os : OpenState n) :
    (encOpenState n os).length =
      2 * (encList (encProd encNat (encFinEnum (Fin n))) os.openVote).length +
      2 * (encList (encProd encNat (encFinEnum (Fin n))) os.openStarted).length +
      2 * (encList (encProd encNat (encFinEnum (Fin n))) os.openSent).length +
      2 * (encList (encProd encNat encBool) os.opened).length +
      (encBool os.aborted).length + 4 := by
  enc_len [encOpenState_apply, encOpenStateFields]

private theorem length_encParty {n : ℕ} (p : PartyState n) :
    (encPartyState n p).length =
      2 * (encWireState n p.wire).length +
      2 * (encList (encProd (encAuthGMWSyncKey n) encBool) p.syncMask).length +
      2 * (encList (encAuthGMWSyncKey n) p.syncVerified).length +
      2 * (encSacState p.sac).length +
      (encOpenState n p.openSt).length + 4 := by
  enc_len [encPartyState_apply, encPartyStateFields]

private theorem length_encPub {n : ℕ} (pub : PubState n) :
    (encPubState n pub).length =
      2 * (encList (encProd (encAuthGMWSyncKey n) encBool) pub.syncChallenge).length +
      2 * (encList (encProd (encAuthGMWSyncKey n) encBool) pub.syncResponse).length +
      (encList (encProd (encFinEnum (Fin n)) (encProd encNat (encFinEnum (Fin n))))
        pub.openReady).length + 2 := by
  enc_len [encPubState_apply, encPubStateFields]

private theorem length_encHybrid {n : ℕ} (st : HybridState n) :
    (encHybridState n st).length =
      2 * (encFinFn n (encPartyState n) st.party).length + (encPubState n st.pub).length + 1 := by
  enc_len [encHybridState_apply, encHybridStateFields]

private theorem length_updParty_le {n : ℕ} (st : HybridState n) (i : Fin n) (p' : PartyState n)
    {d : ℕ} (hp : (encPartyState n p').length ≤ (encPartyState n (st.party i)).length + d) :
    (encHybridState n (st.updParty i p')).length ≤ (encHybridState n st).length + 4 * d := by
  have hu := length_encFinFn_update_le (encPartyState n) st.party i p' hp
  rw [length_encHybrid, length_encHybrid]
  dsimp only [HybridState.updParty]
  omega

private theorem length_updWire_le {n : ℕ} (st : HybridState n) (i : Fin n) (ws : WireState n)
    {d : ℕ} (hw : (encWireState n ws).length ≤ (encWireState n (st.party i).wire).length + d) :
    (encHybridState n (st.updWire i ws)).length ≤ (encHybridState n st).length + 8 * d := by
  refine (length_updParty_le st i _ (d := 2 * d) ?_).trans (by omega)
  rw [length_encParty, length_encParty]; dsimp only; omega

private theorem length_updSac_le {n : ℕ} (st : HybridState n) (i : Fin n) (sc : SacState)
    {d : ℕ} (hs : (encSacState sc).length ≤ (encSacState (st.party i).sac).length + d) :
    (encHybridState n (st.updSac i sc)).length ≤ (encHybridState n st).length + 8 * d := by
  refine (length_updParty_le st i _ (d := 2 * d) ?_).trans (by omega)
  rw [length_encParty, length_encParty]; dsimp only; omega

private theorem length_updOpen_le {n : ℕ} (st : HybridState n) (i : Fin n) (os : OpenState n)
    {d : ℕ} (ho : (encOpenState n os).length ≤ (encOpenState n (st.party i).openSt).length + d) :
    (encHybridState n (st.updOpen i os)).length ≤ (encHybridState n st).length + 4 * d := by
  refine length_updParty_le st i _ ?_
  rw [length_encParty, length_encParty]; dsimp only; omega

private theorem length_setReadyAll_le {n : ℕ} (C : Finset (Fin n)) (w : ℕ) (st : HybridState n) :
    (encHybridState n (st.setReadyAll C w)).length ≤
      (encHybridState n st).length + (16 * n * (encNat w).length + 8 * n) := by
  have hsum : (encFinFn n (encPartyState n) (st.setReadyAll C w).party).length ≤
      (encFinFn n (encPartyState n) st.party).length + n * (8 * (encNat w).length + 4) := by
    rw [length_encFinFn, length_encFinFn]
    refine (Finset.sum_le_sum (g := fun i =>
        (2 * (encPartyState n (st.party i)).length + 1) + (8 * (encNat w).length + 4))
      fun i _ => ?_).trans_eq (by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Nat.mul_add])
    dsimp only [HybridState.setReadyAll]
    split_ifs
    · exact Nat.le_add_right _ _
    · rw [length_encParty, length_encParty, length_encWire, length_encWire, encList_cons]
      dsimp only; enc_len
  rw [length_encHybrid, length_encHybrid]
  dsimp only [HybridState.setReadyAll] at hsum ⊢
  nlinarith

private theorem length_setAbortAll_le {n : ℕ} (C : Finset (Fin n)) (st : HybridState n) :
    (encHybridState n (st.setAbortAll C)).length ≤ (encHybridState n st).length := by
  dsimp only [HybridState.setAbortAll]
  split_ifs
  · rw [length_encHybrid, length_encHybrid, length_encFinFn, length_encFinFn]
    have hsum : ∀ i : Fin n,
        (2 * (encPartyState n (if i ∈ C then st.party i else { st.party i with
          openSt := { (st.party i).openSt with aborted := true } })).length + 1) =
        2 * (encPartyState n (st.party i)).length + 1 := fun i => by
      split_ifs
      · rfl
      · rw [length_encParty, length_encParty, length_encOpen, length_encOpen]; simp
    rw [Finset.sum_congr rfl fun i _ => hsum i]
  · exact le_rfl

/-- Updating one party with `PartyState.stepInput` grows `encHybridState n` by at most
`hybridGrowthSlope n * |q| + hybridGrowthConst n`. -/
theorem length_partyStep_hybrid_le {n : ℕ} [NeZero n] (c : ℕ) (q : Fin n × AuthGMWInput n)
    (st : HybridState n) :
    (encHybridState n (st.updParty q.1 ((st.party q.1).stepInput c q.1 q.2).2)).length ≤
      (encHybridState n st).length +
        (hybridGrowthSlope n * ((authGMWPartyPort n).query q).length + hybridGrowthConst n) := by
  rcases q with ⟨i, x⟩
  let qlen := ((authGMWPartyPort n).query (i, x)).length
  have hstay : (encHybridState n (st.updParty i (st.party i))).length ≤
      (encHybridState n st).length + (hybridGrowthSlope n * qlen + hybridGrowthConst n) :=
    (length_updParty_le st i _ (d := 0) (by omega)).trans (by omega)
  have h128 : 128 * qlen ≤ hybridGrowthSlope n * qlen :=
    Nat.mul_le_mul_right _ (Nat.le_add_left 128 (16 * n))
  cases x with
  | commitInput w owner b =>
    dsimp only [PartyState.stepInput]
    have hw := length_authGMWPartyPort_query_commitInput_le n i w owner b
    have ho : (encAuthGMWWireOp n (.input owner)).length ≤ n + 1 := by
      have := ((length_encFinEnum_lt owner).trans_eq (Nat.card_fin n)).le
      change (false :: encFinEnum (Fin n) owner).length ≤ n + 1
      simp only [List.length_cons]; omega
    split_ifs
    · refine (length_updWire_le st i _ (d := 16 * (encNat w).length + 4 * n + 20)
        (by enc_len [length_encWire, encList_cons])).trans ?_
      dsimp only [qlen, hybridGrowthConst] at h128 ⊢; omega
    · refine (length_updWire_le st i _ (d := 16 * (encNat w).length + 4 * n + 20)
        (by enc_len [length_encWire, encList_cons])).trans ?_
      dsimp only [qlen, hybridGrowthConst] at h128 ⊢; omega
    · exact hstay
  | gate w g =>
    dsimp only [PartyState.stepInput]
    split_ifs
    · obtain ⟨hw, hg⟩ := length_authGMWPartyPort_query_gate_le n i w g
      have hop : (encAuthGMWWireOp n (.gate g)).length = (encAuthGMWGateOp g).length + 1 := rfl
      refine (length_updWire_le st i _ (d := 8 * (encNat w).length +
          4 * (encAuthGMWGateOp g).length + 10)
        (by enc_len [length_encWire, encList_cons])).trans ?_
      dsimp only [qlen, hybridGrowthConst] at h128 ⊢; omega
    · exact hstay
  | openTo w r =>
    dsimp only [PartyState.stepInput]
    split_ifs
    · have hw := length_authGMWPartyPort_query_openTo_le n i w r
      have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
      refine (length_updOpen_le st i _ (d := 8 * (encNat w).length + 4 * n + 6)
        (by enc_len [length_encOpen, encList_cons])).trans ?_
      dsimp only [qlen, hybridGrowthConst] at h128 ⊢; omega
    · exact hstay
  | queryWire _ | queryOpen _ =>
    dsimp only [PartyState.stepInput]
    split_ifs <;> exact hstay

/-! ### Steady additive state-growth bound for `netHandleWord` -/

private abbrev GrowsWithin {n : ℕ} [NeZero n] (lim : ℕ) (st : HybridState n) (qlen : ℕ)
    (prog : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)) : Prop :=
  ∀ y ∈ OracleComp.support (ProbOracleComp.lowerWith (subIface n) lim prog),
    (encHybridState n y.2).length ≤
      (encHybridState n st).length + (hybridGrowthSlope n * qlen + hybridGrowthConst n)

private theorem gw_stay {n : ℕ} [NeZero n] {lim qlen : ℕ} {st : HybridState n} {r : AuthGMWNetR} :
    GrowsWithin lim st qlen (pure (r, st)) := fun _ hy =>
  WordInterface.eq_of_mem_lowerWith_pure hy ▸ Nat.le_add_right _ _

private theorem gw_of_le {n : ℕ} [NeZero n] {lim qlen : ℕ} {st st' : HybridState n}
    {r : AuthGMWNetR}
    (h : (encHybridState n st').length ≤
      (encHybridState n st).length + (128 * qlen + (128 * n + 256))) :
    GrowsWithin lim st qlen (pure (r, st')) := fun _ hy => by
  rw [WordInterface.eq_of_mem_lowerWith_pure hy]
  exact h.trans (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.mul_le_mul_right qlen (Nat.le_add_left 128 (16 * n))) _) _)

private theorem gw_ite {n : ℕ} [NeZero n] {lim qlen : ℕ} {st : HybridState n}
    {P : Prop} [Decidable P]
    {t e : ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (ht : GrowsWithin lim st qlen t) (he : GrowsWithin lim st qlen e) :
    GrowsWithin lim st qlen (if P then t else e) := by
  by_cases h : P <;> simp only [h, ↓reduceIte] <;> assumption

private theorem gw_dite {n : ℕ} [NeZero n] {lim qlen : ℕ} {st : HybridState n}
    {P : Prop} [Decidable P]
    {t : P → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    {e : ¬P → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (ht : ∀ h, GrowsWithin lim st qlen (t h)) (he : ∀ h, GrowsWithin lim st qlen (e h)) :
    GrowsWithin lim st qlen (if h : P then t h else e h) := by
  by_cases h : P
  · simp only [dite_eq_left h]; exact ht h
  · simp only [dite_eq_right h]; exact he h

private theorem gw_bind {n : ℕ} [NeZero n] {α : Type} {lim qlen : ℕ} {st : HybridState n}
    {p : ProbOracleComp (AuthGMWSubSpec n) α}
    {k : α → ProbOracleComp (AuthGMWSubSpec n) (AuthGMWNetR × HybridState n)}
    (hk : ∀ a, GrowsWithin lim st qlen (k a)) : GrowsWithin lim st qlen (p >>= k) :=
  fun y hy => let ⟨a, _, ha⟩ := WordInterface.mem_lowerWith_bind_iff.mp hy; hk a y ha

private theorem gw_wire {n : ℕ} [NeZero n] {lim qlen k : ℕ} {st : HybridState n} {i : Fin n}
    {ws : WireState n} (hk : k ≤ qlen)
    (hw : (encWireState n ws).length ≤
      (encWireState n (st.party i).wire).length + (16 * k + 12 * n + 20)) :
    GrowsWithin lim st qlen (pure (.ack, st.updWire i ws)) :=
  gw_of_le ((length_updWire_le st i ws hw).trans (by omega))

private theorem gw_sac {n : ℕ} [NeZero n] {lim qlen k : ℕ} {st : HybridState n} {i : Fin n}
    {sc : SacState} (hk : k ≤ qlen)
    (hs : (encSacState sc).length ≤ (encSacState (st.party i).sac).length + (16 * k + 20)) :
    GrowsWithin lim st qlen (pure (.ack, st.updSac i sc)) :=
  gw_of_le ((length_updSac_le st i sc hs).trans (by omega))

private theorem gw_open {n : ℕ} [NeZero n] {lim qlen k : ℕ} {st : HybridState n} {i : Fin n}
    {os : OpenState n} (hk : k ≤ qlen)
    (ho : (encOpenState n os).length ≤
      (encOpenState n (st.party i).openSt).length + (8 * k + 4 * n + 12)) :
    GrowsWithin lim st qlen (pure (.ack, st.updOpen i os)) :=
  gw_of_le ((length_updOpen_le st i os ho).trans (by omega))

private theorem gw_netWire {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w : ℕ) (op : AuthGMWWireOp n) (st : HybridState n) :
    GrowsWithin lim st (encAuthGMWNetQ n (.initZero i)).length (netInitZero C i st) ∧
    GrowsWithin lim st (encAuthGMWNetQ n (.startWire i w op)).length
      (netStartWire κ c C i w op st) ∧
    GrowsWithin lim st (encAuthGMWNetQ n (.finishInputShare i w)).length
      (netFinishInput κ c C i w st) ∧
    GrowsWithin lim st (encAuthGMWNetQ n (.finishAndShare i w)).length
      (netFinishAnd κ c C i w st) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [netInitZero]
    split_ifs <;> try exact gw_stay
    exact gw_bind fun _ => gw_wire (Nat.zero_le _) (by enc_len [length_encWire])
  · have hq : (encNat w).length ≤ (encAuthGMWNetQ n (.startWire i w op)).length := by enc_netq
    dsimp only [netStartWire]
    refine gw_ite gw_stay (gw_ite ?_ gw_stay)
    cases wireOpAsInput (some op) with
    | some _ =>
      exact gw_ite (gw_dite
        (fun _ => gw_bind fun _ => gw_wire hq (by enc_len [length_encWire, encList_cons]))
        (fun _ => gw_bind fun _ => gw_wire hq (by enc_len [length_encWire, encList_cons]))) gw_stay
    | none =>
      cases wireOpAsAnd (some op) with
      | some _ =>
        exact gw_bind fun _ => gw_bind fun _ =>
          gw_wire hq (by enc_len [length_encWire, encList_cons])
      | none =>
        refine gw_bind fun _ => gw_bind fun _ => ?_
        cases mpGMWGateOpen κ i w op with
        | none => exact gw_wire hq (by enc_len [length_encWire, encList_cons])
        | some _ => exact gw_bind fun _ => gw_wire hq (by enc_len [length_encWire, encList_cons])
  · have hq : (encNat w).length ≤ (encAuthGMWNetQ n (.finishInputShare i w)).length := by enc_netq
    dsimp only [netFinishInput]
    refine gw_ite gw_stay (gw_ite ?_ gw_stay)
    cases wireOpAsInput ((st.party i).wireCmdAt c w) <;> try exact gw_stay
    refine gw_dite (fun _ => gw_bind fun acc => ?_) (fun _ => gw_bind fun rm => ?_)
    · cases acc <;> try exact gw_stay
      exact gw_bind fun _ => gw_bind fun _ => gw_wire hq (by enc_len [length_encWire, encList_cons])
    · cases authGMWExtractMulShare rm <;> try exact gw_stay
      exact gw_bind fun _ => gw_bind fun _ => gw_bind fun _ =>
        gw_wire hq (by enc_len [length_encWire, encList_cons])
  · have hq : (encNat w).length ≤ (encAuthGMWNetQ n (.finishAndShare i w)).length := by enc_netq
    dsimp only [netFinishAnd]
    split_ifs <;> try exact gw_stay
    cases wireOpAsAnd ((st.party i).wireCmdAt c w) <;> try exact gw_stay
    refine gw_bind fun col => ?_
    split_ifs <;> try exact gw_stay
    refine gw_bind fun _ => gw_bind fun _ => gw_bind fun _ => gw_bind fun _ => gw_wire hq ?_
    have hcr := length_encBoolRow col.2
    enc_len [length_encWire, encList_cons]

private theorem gw_netSacOpt {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (st : HybridState n) (qlen : ℕ)
    (hq : (encNat w).length + (encNat t).length ≤ qlen) :
    GrowsWithin lim st qlen (netSacFinishProd κ c C i w t st) ∧
    GrowsWithin lim st qlen (netSacOpenD κ c C i w t st) ∧
    GrowsWithin lim st qlen (netSacOpenV κ c C i w t st) := by
  dsimp only [netSacFinishProd, netSacOpenD, netSacOpenV]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    split_ifs <;> try exact gw_stay
    cases wireOpAsAnd ((st.party i).wireCmdAt c w) <;> try exact gw_stay
    refine gw_bind fun o => ?_
    cases o <;> try exact gw_stay
    exact gw_bind fun _ => gw_sac hq (by enc_len [length_encSac, encList_cons])

private theorem gw_netSacCoin {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (st : HybridState n) (qlen : ℕ)
    (hq : (encNat w).length + (encNat t).length ≤ qlen) :
    GrowsWithin lim st qlen (netSacStart κ c C i w t st) ∧
    GrowsWithin lim st qlen (netSacCommitCoin κ c C i w t st) ∧
    GrowsWithin lim st qlen (netSacOpenCoin κ c C i w t st) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [netSacStart]
    split_ifs <;> try exact gw_stay
    cases wireOpAsAnd ((st.party i).wireCmdAt c w) <;> try exact gw_stay
    exact gw_bind fun _ => gw_bind fun _ => gw_bind fun _ =>
      gw_sac hq (by enc_len [length_encSac, encList_cons])
  · dsimp only [netSacCommitCoin]
    split_ifs <;> try exact gw_stay
    cases wireOpAsAnd ((st.party i).wireCmdAt c w) <;> try exact gw_stay
    refine gw_bind fun _ => ?_
    split_ifs <;> try exact gw_stay
    exact gw_bind fun _ => gw_bind fun _ => gw_sac hq (by enc_len [length_encSac, encList_cons])
  · dsimp only [netSacOpenCoin]
    split_ifs <;> try exact gw_stay
    refine gw_bind fun _ => ?_
    split_ifs <;> try exact gw_stay
    exact gw_bind fun _ => gw_sac hq (by enc_len [length_encSac, encList_cons])

private theorem gw_netSacVerify {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (st : HybridState n) (qlen : ℕ)
    (hq : (encNat w).length + (encNat t).length ≤ qlen) :
    GrowsWithin lim st qlen (netSacVerify κ c C i w t st) := by
  dsimp only [netSacVerify]
  split_ifs <;> try exact gw_stay
  cases wireOpAsAnd ((st.party i).wireCmdAt c w) <;> try exact gw_stay
  refine gw_bind fun o => ?_
  cases o <;> try exact gw_stay
  exact gw_ite (gw_sac hq (by enc_len [length_encSac, encList_cons])) gw_stay

private theorem gw_netSync {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (b : Bool) (st : HybridState n) (qlen : ℕ)
    (hq : (encAuthGMWSyncKey n sk).length ≤ qlen) :
    GrowsWithin lim st qlen (netSyncCommitMask κ c C sk st) ∧
    GrowsWithin lim st qlen (netSyncChallenge κ c C sk b st) ∧
    GrowsWithin lim st qlen (netSyncRespond κ c C sk b st) ∧
    GrowsWithin lim st qlen (netSyncVerify κ c C sk st) := by
  have hch (x : Bool) : GrowsWithin lim st qlen (pure (.pubBit (some x), st.updSyncCh sk x)) :=
    gw_of_le (by
      rw [length_encHybrid, length_encHybrid]
      dsimp only [HybridState.updSyncCh]
      enc_len [length_encPub, encList_cons])
  have hrs (x : Bool) : GrowsWithin lim st qlen (pure (.pubBit (some x), st.updSyncResp sk x)) :=
    gw_of_le (by
      rw [length_encHybrid, length_encHybrid]
      dsimp only [HybridState.updSyncResp]
      enc_len [length_encPub, encList_cons])
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [netSyncCommitMask]
    refine gw_dite (fun _ => gw_ite ?_ gw_stay) (fun _ => gw_stay)
    exact gw_bind fun _ => gw_bind fun _ => gw_bind fun _ => gw_of_le
      ((length_updParty_le st sk.sender _ (d := 8 * (encAuthGMWSyncKey n sk).length + 10)
        (by enc_len [length_encParty, encList_cons])).trans (by omega))
  · dsimp only [netSyncChallenge]
    refine gw_dite (fun _ => gw_ite (gw_ite (hch b) ?_) gw_stay) (fun _ => gw_stay)
    exact gw_bind fun _ => gw_bind fun _ => gw_bind fun _ => gw_bind fun _ =>
      gw_ite (gw_bind hch) gw_stay
  · dsimp only [netSyncRespond]
    refine gw_dite (fun _ => gw_ite ?_ gw_stay) (fun _ => gw_stay)
    cases st.pub.syncChallenge.lookup sk <;> try exact gw_stay
    exact gw_ite (hrs b) (gw_ite (gw_bind fun _ => gw_bind fun _ => hrs _) gw_stay)
  · dsimp only [netSyncVerify]
    refine gw_dite (fun _ => gw_ite ?_ gw_stay) (fun _ => gw_stay)
    cases st.pub.syncChallenge.lookup sk <;> try exact gw_stay
    cases st.pub.syncResponse.lookup sk <;> try exact gw_stay
    refine gw_bind fun _ => gw_bind fun _ => gw_ite ?_ gw_stay
    exact gw_of_le ((length_updParty_le st sk.verifier _
      (d := 4 * (encAuthGMWSyncKey n sk).length + 2)
      (by enc_len [length_encParty, encList_cons])).trans (by omega))

private theorem gw_netOpen {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w : ℕ) (r : Fin n) (st : HybridState n) (qlen : ℕ) (hq : (encNat w).length ≤ qlen) :
    GrowsWithin lim st qlen (netStartOpen κ c C i w r st) ∧
    GrowsWithin lim st qlen (netSendOpen κ c C i w r st) ∧
    GrowsWithin lim st qlen (netFinalizeOpen κ c C w r st) := by
  have hi := ((length_encFinEnum_lt i).trans_eq (Nat.card_fin n)).le
  have hr := ((length_encFinEnum_lt r).trans_eq (Nat.card_fin n)).le
  have hOr (st' : HybridState n) :
      (encHybridState n (st'.updOpenReady i w r)).length ≤
        (encHybridState n st').length + (4 * (encNat w).length + 6 * n + 5) := by
    rw [length_encHybrid, length_encHybrid]
    dsimp only [HybridState.updOpenReady]
    enc_len [length_encPub, encList_cons]
  let os' : OpenState n := { (st.party i).openSt with
    openStarted := (w, r) :: (st.party i).openSt.openStarted }
  have hst' : GrowsWithin lim st qlen (pure (.ack, (st.updOpen i os').updOpenReady i w r)) :=
    gw_of_le ((hOr _).trans (by
      have hu := length_updOpen_le st i os' (d := 8 * (encNat w).length + 4 * n + 12)
        (by enc_len [os', length_encOpen, encList_cons])
      omega))
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [netStartOpen]
    split_ifs
    · exact gw_of_le ((hOr st).trans (by omega))
    · exact gw_stay
    · exact gw_bind fun _ => hst'
    · exact gw_bind fun _ => hst'
    · exact gw_stay
  · dsimp only [netSendOpen]
    split_ifs <;> try exact gw_stay
    refine gw_bind fun rm => ?_
    cases authGMWExtractMulShare rm <;> try exact gw_stay
    exact gw_bind fun _ => gw_open hq (by enc_len [length_encOpen, encList_cons])
  · dsimp only [netFinalizeOpen]
    refine gw_ite gw_stay (gw_ite (gw_bind fun acc => ?_) gw_stay)
    cases acc with
    | none => exact gw_stay
    | some _ => exact gw_open hq (by enc_len [length_encOpen, encList_cons])

/-- Every lowered activation of `netHandleWord` grows `encHybridState n` by at most
`hybridGrowthSlope n * |q| + hybridGrowthConst n`, independent of `st` and `lim`. -/
theorem length_netHandleWord_le {n : ℕ} [NeZero n] (κ c lim : ℕ) (C : Finset (Fin n))
    (q : AuthGMWNetQ n) (st : HybridState n) (y : AuthGMWNetR × HybridState n)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith (subIface n) lim
      (netHandleWord κ c C q st))) :
    (encHybridState n y.2).length ≤
      (encHybridState n st).length +
        (hybridGrowthSlope n * ((authGMWNetPort n).query q).length + hybridGrowthConst n) := by
  have hgw : GrowsWithin lim st (encAuthGMWNetQ n q).length (netHandleWord κ c C q st) := by
    cases q with
    | initZero i => exact (gw_netWire κ c lim C i 0 (.input 0) st).1
    | startWire i w op => exact (gw_netWire κ c lim C i w op st).2.1
    | finishInputShare i w => exact (gw_netWire κ c lim C i w (.input 0) st).2.2.1
    | finishAndShare i w => exact (gw_netWire κ c lim C i w (.input 0) st).2.2.2
    | sacStart i w t => exact (gw_netSacCoin κ c lim C i w t st _ (by enc_netq)).1
    | sacFinishProd i w t => exact (gw_netSacOpt κ c lim C i w t st _ (by enc_netq)).1
    | sacCommitCoin i w t => exact (gw_netSacCoin κ c lim C i w t st _ (by enc_netq)).2.1
    | sacOpenCoin i w t => exact (gw_netSacCoin κ c lim C i w t st _ (by enc_netq)).2.2
    | sacOpenD i w t => exact (gw_netSacOpt κ c lim C i w t st _ (by enc_netq)).2.1
    | sacOpenV i w t => exact (gw_netSacOpt κ c lim C i w t st _ (by enc_netq)).2.2
    | sacVerify i w t => exact gw_netSacVerify κ c lim C i w t st _ (by enc_netq)
    | syncCommitMask sk => exact (gw_netSync κ c lim C sk false st _ (by enc_netq)).1
    | syncChallenge sk b => exact (gw_netSync κ c lim C sk b st _ (by enc_netq)).2.1
    | syncRespond sk b => exact (gw_netSync κ c lim C sk b st _ (by enc_netq)).2.2.1
    | syncVerify sk => exact (gw_netSync κ c lim C sk false st _ (by enc_netq)).2.2.2
    | finalizeWire w op =>
      have hq : (encNat w).length ≤ (encAuthGMWNetQ n (.finalizeWire w op)).length := by enc_netq
      refine gw_bind fun ok => ?_
      cases ok
      · exact gw_stay
      · intro _ hz
        rw [WordInterface.eq_of_mem_lowerWith_pure hz]
        have hmul : 16 * n * (encNat w).length ≤
            hybridGrowthSlope n * (encAuthGMWNetQ n (.finalizeWire w op)).length :=
          Nat.mul_le_mul (Nat.le_add_right (16 * n) 128) hq
        exact (length_setReadyAll_le C w st).trans (by dsimp only [hybridGrowthConst]; omega)
    | startOpen i w r => exact (gw_netOpen κ c lim C i w r st _ (by enc_netq)).1
    | sendOpen s w r => exact (gw_netOpen κ c lim C s w r st _ (by enc_netq)).2.1
    | finalizeOpen w r => exact (gw_netOpen κ c lim C r w r st _ (by enc_netq)).2.2
    | abort =>
      intro _ hz
      rw [WordInterface.eq_of_mem_lowerWith_pure hz]
      exact (length_setAbortAll_le C st).trans (Nat.le_add_right _ _)
  exact hgw y hy

/-! ### State-independent per-activation subroutine request-cost bound -/

/-- Upper bound on `(encNat id).length` for every in-bounds `fMultiHCom` or pairwise `fHComMul`
slot or multiplication-session ID at `(n, κ, c)`. -/
@[expose] def slotLenBound (n κ c : ℕ) : ℕ :=
  (encNat (mpGMWMultiStride n κ * c)).length + (encNat (1 + mpGMWPairStride κ * c)).length

/-- Upper bound on `((subIface n).request q).length + 1` for every single subroutine query issued by
`netHandleWord κ c C` on any state. -/
@[expose] def singleQueryCostBound (n κ c : ℕ) : ℕ :=
  (2 * n + 16) * (slotLenBound n κ c + 1) + 8 * n + 32

/-- Upper bound on the total `(subIface n).requestCost` of one `netHandleWord κ c C` activation. -/
@[expose] def netCostBound (n κ c : ℕ) : ℕ :=
  authGMWHybridBudget n * singleQueryCostBound n κ c

private theorem len_ms_le {n κ c w : ℕ} {sl : AuthGMWMultiSlot n} (hw : w < c)
    (hsl : sl.inBounds κ) : (encNat (mpGMWMultiSlot n κ w sl)).length ≤ slotLenBound n κ c :=
  (length_encNat_mono (Nat.le_of_lt (mpGMWMultiSlot_lt hw hsl))).trans (Nat.le_add_right _ _)

private theorem len_ps_le {n κ c w : ℕ} {sl : AuthGMWPairSlot} (hw : w < c)
    (hsl : sl.inBounds κ) : (encNat (mpGMWPairSlot κ w sl)).length ≤ slotLenBound n κ c :=
  (length_encNat_mono (Nat.le_of_lt (mpGMWPairSlot_lt hw hsl))).trans (Nat.le_add_left _ _)

private theorem len_mid_le {n κ c w : ℕ} {mid : AuthGMWMulId} (hw : w < c)
    (hm : mid.inBounds κ) : (encNat (mpGMWMulId κ w mid)).length ≤ slotLenBound n κ c :=
  (length_encNat_mono (Nat.le_of_lt (mpGMWMulId_lt hw hm))).trans (Nat.le_add_left _ _)

private theorem len_zero_le {n κ c : ℕ} : (encNat mpGMWPairZero).length ≤ slotLenBound n κ c := by
  change (encNat 0).length ≤ _; simp [encNat_apply]

private abbrev GoodIds (n κ c : ℕ) (ids : List ℕ) : Prop :=
  ids.length ≤ n + 3 ∧ ∀ x ∈ ids, (encNat x).length ≤ slotLenBound n κ c

private theorem len_goodIds_le {n κ c : ℕ} {ids : List ℕ} (h : GoodIds n κ c ids) :
    (encList encNat ids).length ≤ (n + 3) * (2 * slotLenBound n κ c + 1) :=
  (length_encList_le encNat ids h.2).trans (Nat.mul_le_mul_right _ h.1)

private abbrev GoodMH (n κ c : ℕ) : MultiHComInput n → Prop
  | .commit id _ | .queryCommit _ id => (encNat id).length ≤ slotLenBound n κ c
  | .openLin ids | .queryOpen _ ids => GoodIds n κ c ids

private abbrev GoodSpec (n κ c : ℕ) (sp : MulSpec) : Prop :=
  (encNat sp.idA).length ≤ slotLenBound n κ c ∧ (encNat sp.idB).length ≤ slotLenBound n κ c ∧
  (encNat sp.idU).length ≤ slotLenBound n κ c ∧ (encNat sp.idV).length ≤ slotLenBound n κ c

private abbrev GoodPair (n κ c : ℕ) : HComMulInput → Prop
  | .commit id _ | .queryCommit id | .queryMul id => (encNat id).length ≤ slotLenBound n κ c
  | .openLin ids | .queryOpen ids => GoodIds n κ c ids
  | .proveAnd a b d | .queryAnd a b d =>
    (encNat a).length ≤ slotLenBound n κ c ∧ (encNat b).length ≤ slotLenBound n κ c ∧
      (encNat d).length ≤ slotLenBound n κ c
  | .reqMul m sp => (encNat m).length ≤ slotLenBound n κ c ∧ GoodSpec n κ c sp

private theorem singleQuery_aux {n κ c : ℕ} (i : Fin n) :
    (encFinEnum (Fin n) i).length ≤ n ∧
      16 * slotLenBound n κ c ≤ (2 * n + 16) * (slotLenBound n κ c + 1) ∧
      (n + 3) * (2 * slotLenBound n κ c + 1) ≤ (2 * n + 16) * (slotLenBound n κ c + 1) :=
  ⟨((length_encFinEnum_lt i).trans_eq (Nat.card_fin n)).le, by nlinarith, by nlinarith⟩

private theorem cost_mh_le {n κ c : ℕ} [NeZero n] (i : Fin n) {x : MultiHComInput n}
    (hx : GoodMH n κ c x) :
    ((multiHComPartyPort n).query (i, x)).length + 1 ≤ singleQueryCostBound n κ c := by
  obtain ⟨hi, h1, h2⟩ := singleQuery_aux (κ := κ) (c := c) i
  change (encProd (encFinEnum (Fin n)) (encMultiHComInput n) (i, x)).length + 1 ≤ _
  unfold singleQueryCostBound
  cases x with
  | commit _ _ =>
    dsimp only [GoodMH] at hx
    enc_len [encMultiHComInput_apply, multiHComInputEquiv, Equiv.coe_fn_mk]
  | openLin _ =>
    have hl := len_goodIds_le hx
    enc_len [encMultiHComInput_apply, multiHComInputEquiv, Equiv.coe_fn_mk]
  | queryCommit s _ =>
    have hs := ((length_encFinEnum_lt s).trans_eq (Nat.card_fin n)).le
    dsimp only [GoodMH] at hx
    enc_len [encMultiHComInput_apply, multiHComInputEquiv, Equiv.coe_fn_mk]
  | queryOpen s _ =>
    have hs := ((length_encFinEnum_lt s).trans_eq (Nat.card_fin n)).le
    have hl := len_goodIds_le hx
    enc_len [encMultiHComInput_apply, multiHComInputEquiv, Equiv.coe_fn_mk]

private theorem cost_pair_le {n κ c : ℕ} [NeZero n] (i : Fin n) {x : HComMulInput}
    (hx : GoodPair n κ c x) :
    ((authGMWPairPartyPort n).query (i, x)).length + 1 ≤ singleQueryCostBound n κ c := by
  obtain ⟨hi, h1, h2⟩ := singleQuery_aux (κ := κ) (c := c) i
  change (encProd (encFinEnum (Fin n)) encHComMulInput (i, x)).length + 1 ≤ _
  unfold singleQueryCostBound
  cases x with
  | commit _ _ | queryCommit _ | queryMul _ =>
    dsimp only [GoodPair] at hx
    enc_len [encHComMulInput_apply, encHComMulInput_toSum]
  | openLin _ | queryOpen _ =>
    have hl := len_goodIds_le hx
    enc_len [encHComMulInput_apply, encHComMulInput_toSum]
  | proveAnd _ _ _ | queryAnd _ _ _ =>
    rcases hx with ⟨_, _, _⟩
    enc_len [encHComMulInput_apply, encHComMulInput_toSum]
  | reqMul _ _ =>
    rcases hx with ⟨_, _, _, _, _⟩
    enc_len [encHComMulInput_apply, encHComMulInput_toSum, encMulSpec_apply, encMulSpecFields]

private abbrev SubQueriesLe {n : ℕ} [NeZero n] {α : Type} (Q : ℕ)
    (prog : ProbOracleComp (AuthGMWSubSpec n) α) : Prop :=
  ProbOracleComp.QueriesSatisfy (fun q => (subIface n).requestCost (.inr q) ≤ Q) prog

private theorem sq_bind {n : ℕ} [NeZero n] {α β : Type} {Q : ℕ}
    {m : ProbOracleComp (AuthGMWSubSpec n) α}
    {k : α → ProbOracleComp (AuthGMWSubSpec n) β}
    (hm : SubQueriesLe Q m) (hk : ∀ a, SubQueriesLe Q (k a)) : SubQueriesLe Q (m >>= k) :=
  hm.bind hk

private theorem sq_ite {n : ℕ} [NeZero n] {α : Type} {Q : ℕ} {P : Prop} [Decidable P]
    {t e : ProbOracleComp (AuthGMWSubSpec n) α}
    (ht : P → SubQueriesLe Q t) (he : ¬P → SubQueriesLe Q e) :
    SubQueriesLe Q (if P then t else e) := by
  by_cases h : P
  · simp only [h, ↓reduceIte]; exact ht h
  · simp only [h, ↓reduceIte]; exact he h

private theorem sq_dite {n : ℕ} [NeZero n] {α : Type} {Q : ℕ} {P : Prop} [Decidable P]
    {t : P → ProbOracleComp (AuthGMWSubSpec n) α}
    {e : ¬P → ProbOracleComp (AuthGMWSubSpec n) α}
    (ht : ∀ h, SubQueriesLe Q (t h)) (he : ∀ h, SubQueriesLe Q (e h)) :
    SubQueriesLe Q (if h : P then t h else e h) := by
  by_cases h : P
  · simp only [dite_eq_left h]; exact ht h
  · simp only [dite_eq_right h]; exact he h

private theorem sq_qMH {n κ c : ℕ} [NeZero n] (i : Fin n) {x : MultiHComInput n}
    (hx : GoodMH n κ c x) : SubQueriesLe (singleQueryCostBound n κ c) (authGMWQueryMH i x) :=
  .query (cost_mh_le i hx)

private theorem sq_qPair {n κ c : ℕ} [NeZero n] (i j : Fin n) (hne : i ≠ j) {x : HComMulInput}
    (hx : GoodPair n κ c x) :
    SubQueriesLe (singleQueryCostBound n κ c) (authGMWQueryPair i j hne x) :=
  .query (cost_pair_le i hx)

private theorem sq_foldlM {n : ℕ} [NeZero n] {ι β : Type} {Q : ℕ} (xs : List ι) (init : β)
    {step : β → ι → ProbOracleComp (AuthGMWSubSpec n) β}
    (hs : ∀ b x, SubQueriesLe Q (step b x)) : SubQueriesLe Q (xs.foldlM step init) := by
  induction xs generalizing init with
  | nil => exact .pure init
  | cons x rest ih => exact (hs init x).bind ih

private theorem sq_forPeers {n : ℕ} [NeZero n] {Q : ℕ} (i : Fin n)
    {f : (j : Fin n) → i ≠ j → ProbOracleComp (AuthGMWSubSpec n) Unit}
    (hf : ∀ j (h : i ≠ j), SubQueriesLe Q (f j h)) : SubQueriesLe Q (authGMWForPeers i f) :=
  sq_foldlM _ () fun _ j => by split_ifs with h; exacts [hf j h, .pure ()]

private theorem sq_qPairAll {n κ c : ℕ} [NeZero n] (i : Fin n) {x : HComMulInput}
    (hx : GoodPair n κ c x) :
    SubQueriesLe (singleQueryCostBound n κ c) (authGMWQueryPairAllPeers i x) :=
  sq_forPeers i fun j h => (sq_qPair i j h hx).bind fun _ => .pure ()

private theorem sq_collect {n κ c : ℕ} [NeZero n] (i : Fin n) {ids : List ℕ}
    (h : GoodIds n κ c ids) :
    SubQueriesLe (singleQueryCostBound n κ c) (authGMWCollectPeerMultiOpen i ids) :=
  sq_foldlM _ _ fun _ _ => by
    split_ifs
    · exact sq_bind (sq_qMH i h) fun _ => .pure _
    · exact .pure _

private theorem good_linAnd {n κ c w : ℕ} (hw : w < c) (i : Fin n) :
    GoodIds n κ c (mpGMWLinAnd κ w i) := by
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [mpGMWLinAnd, List.length_cons, List.length_map]
    have := (List.length_filter_le (· ≠ i) (List.finRange n)).trans_eq List.length_finRange
    omega
  · simp only [mpGMWLinAnd, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | rfl | ⟨_, _, rfl⟩ <;> exact len_ms_le hw trivial

private theorem good_gateOpen {n κ c w : ℕ} {i : Fin n} {op : AuthGMWWireOp n}
    {ids : List ℕ} {b : Bool} (hw : w < c) (hop : op.inBounds c = true)
    (hgo : mpGMWGateOpen κ i w op = some (ids, b)) : GoodIds n κ c ids := by
  rcases op with _ | (_ | w₁ | ⟨w₁, w₂⟩ | _) <;>
    simp only [mpGMWGateOpen, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at hgo
  · rcases hgo with ⟨rfl, _⟩
    exact ⟨by simp, fun _ hx => List.mem_singleton.mp hx ▸ len_ms_le hw trivial⟩
  · rcases hgo with ⟨rfl, _⟩
    have h1 : w₁ < c := by simpa [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds] using hop
    refine ⟨by simp, fun _ hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl; exacts [len_ms_le hw trivial, len_ms_le h1 trivial]
  · rcases hgo with ⟨rfl, _⟩
    have ⟨h1, h2⟩ : w₁ < c ∧ w₂ < c := by
      simpa [AuthGMWWireOp.inBounds, AuthGMWGateOp.inBounds] using hop
    refine ⟨by simp, fun _ hx => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [len_ms_le hw trivial, len_ms_le h1 trivial, len_ms_le h2 trivial]

private theorem good_sacIds {n κ c w w₁ w₂ t : ℕ} (hw : w < c) (ht : t < κ + 1) :
    GoodIds n κ c (mpGMWSacCoinIds n κ w t) ∧
    (∀ e, w₁ < c → GoodIds n κ c (mpGMWSacDIds n κ w w₁ t e)) ∧
    (∀ e d, w₂ < c → GoodIds n κ c (mpGMWSacVIds n κ w w₂ t e d)) := by
  refine ⟨⟨by simp [mpGMWSacCoinIds], fun _ hx =>
      List.mem_singleton.mp hx ▸ len_ms_le hw ht⟩, ?_, ?_⟩
  · intro e h1; cases e <;> refine ⟨by simp [mpGMWSacDIds], fun _ hx => ?_⟩ <;>
      simp only [mpGMWSacDIds, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
        or_false] at hx
    · subst hx; exact len_ms_le hw ht
    · rcases hx with rfl | rfl; exacts [len_ms_le hw ht, len_ms_le h1 trivial]
  · intro e d h2; cases e <;> cases d <;> refine ⟨by simp [mpGMWSacVIds], fun _ hx => ?_⟩ <;>
      simp only [mpGMWSacVIds, Bool.false_eq_true, ↓reduceIte, List.append_nil,
        List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    · subst hx; exact len_ms_le hw ht
    · rcases hx with rfl | rfl; exacts [len_ms_le hw ht, len_ms_le h2 trivial]
    · rcases hx with rfl | rfl; exacts [len_ms_le hw ht, len_ms_le hw trivial]
    · change _ ∈ [mpGMWMultiSlot n κ w (.sacProd t), mpGMWMultiSlot n κ w .share,
        mpGMWMultiSlot n κ w₂ .share] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      exacts [len_ms_le hw ht, len_ms_le hw trivial, len_ms_le h2 trivial]

private theorem good_pairLins {n κ c w : ℕ} (hw : w < c) (r : Fin 2) :
    GoodIds n κ c (mpGMWPairLinIn κ w) ∧ GoodIds n κ c (mpGMWPairLinCross κ w) ∧
    GoodIds n κ c (mpGMWPairLinOpen κ w r) := by
  refine ⟨⟨by simp [mpGMWPairLinIn], fun _ hx => ?_⟩,
    ⟨by simp [mpGMWPairLinCross], fun _ hx => ?_⟩,
    ⟨by simp [mpGMWPairLinOpen], fun _ hx => ?_⟩⟩
  · simp only [mpGMWPairLinIn, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact len_ps_le hw trivial
  · simp only [mpGMWPairLinCross, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> exact len_ps_le hw trivial
  · simp only [mpGMWPairLinOpen, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact len_ps_le hw trivial

private theorem syncKey_valid_parts {n κ c : ℕ} {sk : AuthGMWSyncKey n}
    (hv : sk.valid κ c = true) :
    sk.wire < c ∧ sk.round < κ + 1 ∧ sk.kind.inBounds κ ∧
      (sk.kind.multiSlot sk.verifier).inBounds κ ∧ sk.kind.pairSlot.inBounds κ := by
  simp only [AuthGMWSyncKey.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  have hk : sk.kind.inBounds κ := by
    cases h : sk.kind <;> simp_all [AuthGMWSyncKind.inBoundsBool, AuthGMWSyncKind.inBounds]
  refine ⟨hv.1.1.2, hv.1.2, hk, ?_, ?_⟩
  · cases h : sk.kind <;> simp_all [AuthGMWSyncKind.multiSlot, AuthGMWSyncKind.inBounds]
  · cases h : sk.kind <;> simp_all [AuthGMWSyncKind.pairSlot, AuthGMWSyncKind.inBounds]

private theorem good_syncIds {n κ c : ℕ} {sk : AuthGMWSyncKey n} (hv : sk.valid κ c = true)
    (ch : Bool) :
    GoodIds n κ c (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch) ∧
    GoodIds n κ c (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch) := by
  obtain ⟨hw, hr, hk, hm, hp⟩ := syncKey_valid_parts hv
  cases ch <;> constructor <;>
    refine ⟨by simp [mpGMWSyncCheckIds, mpGMWPairCheckIds], fun _ hx => ?_⟩ <;>
    simp only [mpGMWSyncCheckIds, mpGMWPairCheckIds, Bool.false_eq_true, ↓reduceIte,
      List.mem_cons, List.not_mem_nil, or_false] at hx
  · subst hx; exact len_ms_le hw ⟨hk, hr⟩
  · subst hx; exact len_ps_le hw ⟨hk, hr⟩
  · rcases hx with rfl | rfl; exacts [len_ms_le hw ⟨hk, hr⟩, len_ms_le hw hm]
  · rcases hx with rfl | rfl; exacts [len_ps_le hw ⟨hk, hr⟩, len_ps_le hw hp]

private theorem sq_netWireA {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w : ℕ) (op : AuthGMWWireOp n) (st : HybridState n) :
    let Q := singleQueryCostBound n κ c
    SubQueriesLe Q (netInitZero C i st) ∧ SubQueriesLe Q (netStartWire κ c C i w op st) := by
  constructor
  · dsimp only [netInitZero]
    split_ifs <;> first | exact .pure _ | exact sq_bind (sq_qPairAll i len_zero_le) fun _ => .pure _
  · dsimp only [netStartWire]
    refine sq_ite (fun _ => .pure _) fun _ => sq_ite (fun hg => ?_) (fun _ => .pure _)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨⟨⟨hw, _⟩, _⟩, _⟩, hcmd⟩
    have hop : op.inBounds c = true := PartyState.wireCmdAt_inBounds hcmd
    cases wireOpAsInput (some op) with
    | some owner =>
      have hsp : GoodPair n κ c (.reqMul (mpGMWMulId κ w .input) (mpGMWSpecIn κ w)) :=
        ⟨len_mid_le hw trivial, len_zero_le, len_zero_le, len_ps_le hw trivial,
          len_ps_le hw trivial⟩
      exact sq_ite (fun _ => sq_dite
        (fun _ => sq_bind (sq_qPairAll i hsp) fun _ => .pure _)
        (fun hio => sq_bind (sq_qPair i owner hio hsp) fun _ => .pure _)) (fun _ => .pure _)
    | none =>
      cases ha : wireOpAsAnd (some op) with
      | some ws =>
        have ⟨h1, h2⟩ : ws.1 < c ∧ ws.2 < c :=
          wireOpAsAnd_wireCmdAt_lt (by rw [hcmd]; exact ha)
        refine sq_bind (sq_qMH i (len_ms_le hw trivial)) fun _ =>
          sq_bind (sq_forPeers i fun j h => ?_) fun _ => .pure _
        exact sq_bind (sq_qPair i j h (len_ps_le hw trivial)) fun _ =>
          sq_bind (sq_qPair i j h ⟨len_ps_le h1 trivial, len_ps_le h2 trivial,
            len_ps_le hw trivial⟩) fun _ =>
          sq_bind (sq_qPair i j h ⟨len_mid_le hw trivial, len_ps_le h1 trivial,
            len_ps_le h2 trivial, len_ps_le hw trivial, len_ps_le hw trivial⟩) fun _ =>
          sq_bind (sq_qPair i j h ⟨len_mid_le hw trivial, len_ps_le h2 trivial,
            len_ps_le h1 trivial, len_ps_le hw trivial, len_ps_le hw trivial⟩) fun _ => .pure ()
      | none =>
        refine sq_bind (sq_qMH i (len_ms_le hw trivial)) fun _ =>
          sq_bind (sq_qPairAll i (len_ps_le hw trivial)) fun _ => ?_
        cases hgo : mpGMWGateOpen κ i w op with
        | none => exact .pure _
        | some _ => exact sq_bind (sq_qMH i (good_gateOpen hw hop hgo)) fun _ => .pure _

private theorem sq_netWireB {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w : ℕ) (st : HybridState n) :
    let Q := singleQueryCostBound n κ c
    SubQueriesLe Q (netFinishInput κ c C i w st) ∧ SubQueriesLe Q (netFinishAnd κ c C i w st) := by
  constructor
  · dsimp only [netFinishInput]
    split_ifs with _ hg <;> try exact .pure _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨⟨hw, _⟩, _⟩, _⟩
    cases wireOpAsInput ((st.party i).wireCmdAt c w) with
    | none => exact .pure _
    | some owner =>
      refine sq_dite (fun _ => ?_) (fun hio => ?_)
      · refine sq_bind (sq_foldlM _ _ fun _ j => ?_) fun acc => ?_
        · split_ifs with h
          · exact sq_bind (sq_qPair i j h (len_mid_le hw trivial)) fun _ => .pure _
          · exact .pure _
        · cases acc <;> try exact .pure _
          exact sq_bind (sq_qMH i (len_ms_le hw trivial)) fun _ =>
            sq_bind (sq_qPairAll i (len_ps_le hw trivial)) fun _ => .pure _
      · refine sq_bind (sq_qPair i owner hio (len_mid_le hw trivial)) fun rm => ?_
        cases authGMWExtractMulShare rm <;> try exact .pure _
        exact sq_bind (sq_qMH i (len_ms_le hw trivial)) fun _ =>
          sq_bind (sq_qPairAll i (len_ps_le hw trivial)) fun _ =>
          sq_bind (sq_qPair i owner hio (good_pairLins hw 0).1) fun _ => .pure _
  · dsimp only [netFinishAnd]
    split_ifs with _ hg <;> try exact .pure _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨⟨hw, _⟩, _⟩, _⟩
    cases wireOpAsAnd ((st.party i).wireCmdAt c w) <;> try exact .pure _
    refine sq_bind (sq_foldlM _ _ fun _ j => ?_) fun _ => ?_
    · split_ifs with h
      · exact sq_bind (sq_qPair i j h (len_mid_le hw trivial)) fun _ =>
          sq_bind (sq_qPair i j h (len_mid_le hw trivial)) fun _ => .pure _
      · exact .pure _
    · split_ifs <;> try exact .pure _
      refine sq_bind (sq_forPeers i fun j h =>
          sq_bind (sq_qMH i (len_ms_le hw trivial)) fun _ =>
          sq_bind (sq_qPair i j h (len_ps_le hw trivial)) fun _ =>
          sq_bind (sq_qPair i j h (good_pairLins hw 0).2.1) fun _ => .pure ()) fun _ =>
        sq_bind (sq_qMH i (len_ms_le hw trivial)) fun _ =>
        sq_bind (sq_qPairAll i (len_ps_le hw trivial)) fun _ =>
        sq_bind (sq_qMH i (good_linAnd hw i)) fun _ => .pure _

private theorem sq_netSacA {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (st : HybridState n) :
    let Q := singleQueryCostBound n κ c
    SubQueriesLe Q (netSacStart κ c C i w t st) ∧
    SubQueriesLe Q (netSacFinishProd κ c C i w t st) ∧
    SubQueriesLe Q (netSacCommitCoin κ c C i w t st) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [netSacStart]
    split_ifs with _ hg <;> try exact .pure _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨⟨⟨hw, ht⟩, _⟩, _⟩, _⟩
    cases ha : wireOpAsAnd ((st.party i).wireCmdAt c w) <;> try exact .pure _
    obtain ⟨_, h2⟩ := wireOpAsAnd_wireCmdAt_lt ha
    exact sq_bind (.sample _) fun _ => sq_bind (sq_qMH i (len_ms_le hw ht)) fun _ =>
      sq_bind (sq_forPeers i fun j h =>
        sq_bind (sq_qPair i j h (len_ps_le hw ht)) fun _ =>
        sq_bind (sq_qPair i j h ⟨len_mid_le hw ht, len_ps_le hw ht, len_ps_le h2 trivial,
          len_ps_le hw ht, len_ps_le hw ht⟩) fun _ =>
        sq_bind (sq_qPair i j h ⟨len_mid_le hw ht, len_ps_le h2 trivial, len_ps_le hw ht,
          len_ps_le hw ht, len_ps_le hw ht⟩) fun _ => .pure ()) fun _ => .pure _
  · dsimp only [netSacFinishProd]
    split_ifs with _ hg <;> try exact .pure _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨⟨⟨hw, ht⟩, _⟩, _⟩, _⟩
    cases wireOpAsAnd ((st.party i).wireCmdAt c w) <;> try exact .pure _
    refine sq_bind (sq_foldlM _ _ fun _ j => ?_) fun acc => ?_
    · split_ifs with h
      · exact sq_bind (sq_qPair i j h (len_mid_le hw ht)) fun _ =>
          sq_bind (sq_qPair i j h (len_mid_le hw ht)) fun _ => .pure _
      · exact .pure _
    · cases acc <;> try exact .pure _
      exact sq_bind (sq_qMH i (len_ms_le hw ht)) fun _ => .pure _
  · dsimp only [netSacCommitCoin]
    split_ifs with _ hg <;> try exact .pure _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨⟨⟨⟨hw, ht⟩, _⟩, _⟩, _⟩, _⟩
    cases wireOpAsAnd ((st.party i).wireCmdAt c w) <;> try exact .pure _
    refine sq_bind (sq_foldlM _ _ fun _ _ => ?_) fun _ => ?_
    · split_ifs <;> try exact .pure _
      exact sq_bind (sq_qMH i (len_ms_le hw trivial)) fun _ =>
        sq_bind (sq_qMH i (len_ms_le hw ht)) fun _ =>
        sq_bind (sq_qMH i (len_ms_le hw ht)) fun _ => .pure _
    · split_ifs <;> try exact .pure _
      exact sq_bind (.sample _) fun _ => sq_bind (sq_qMH i (len_ms_le hw ht)) fun _ => .pure _

private theorem sq_netSacB {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (st : HybridState n) :
    let Q := singleQueryCostBound n κ c
    SubQueriesLe Q (netSacOpenCoin κ c C i w t st) ∧
    SubQueriesLe Q (netSacOpenD κ c C i w t st) ∧
    SubQueriesLe Q (netSacOpenV κ c C i w t st) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [netSacOpenCoin]
    split_ifs with _ hg <;> try exact .pure _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨⟨⟨hw, ht⟩, _⟩, _⟩, _⟩
    refine sq_bind (sq_foldlM _ _ fun _ _ => ?_) fun _ => ?_
    · split_ifs <;> try exact .pure _
      exact sq_bind (sq_qMH i (len_ms_le hw ht)) fun _ => .pure _
    · split_ifs <;> try exact .pure _
      exact sq_bind (sq_qMH i (good_sacIds (w₁ := 0) (w₂ := 0) hw ht).1) fun _ => .pure _
  · dsimp only [netSacOpenD]
    split_ifs with _ hg <;> try exact .pure _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨⟨⟨hw, ht⟩, _⟩, _⟩, _⟩
    cases ha : wireOpAsAnd ((st.party i).wireCmdAt c w) with
    | none => exact .pure _
    | some ws =>
      obtain ⟨h1, _⟩ := wireOpAsAnd_wireCmdAt_lt ha
      have gs := good_sacIds (n := n) (w₁ := ws.1) (w₂ := 0) hw ht
      refine sq_bind (sq_collect i gs.1) fun o => ?_
      cases o <;> try exact .pure _
      exact sq_bind (sq_qMH i (gs.2.1 _ h1)) fun _ => .pure _
  · dsimp only [netSacOpenV]
    split_ifs with _ hg <;> try exact .pure _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨⟨⟨hw, ht⟩, _⟩, _⟩, _⟩
    cases ha : wireOpAsAnd ((st.party i).wireCmdAt c w) with
    | none => exact .pure _
    | some ws =>
      obtain ⟨h1, h2⟩ := wireOpAsAnd_wireCmdAt_lt ha
      have gs := good_sacIds (n := n) (w₁ := ws.1) (w₂ := ws.2) hw ht
      refine sq_bind (sq_collect i (gs.2.1 _ h1)) fun o => ?_
      cases o <;> try exact .pure _
      exact sq_bind (sq_qMH i (gs.2.2 _ _ h2)) fun _ => .pure _

private theorem sq_netSacVerify {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n)) (i : Fin n)
    (w t : ℕ) (st : HybridState n) :
    SubQueriesLe (singleQueryCostBound n κ c) (netSacVerify κ c C i w t st) := by
  dsimp only [netSacVerify]
  split_ifs with _ hg <;> try exact .pure _
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  rcases hg with ⟨⟨⟨⟨hw, ht⟩, _⟩, _⟩, _⟩
  cases ha : wireOpAsAnd ((st.party i).wireCmdAt c w) <;> try exact .pure _
  obtain ⟨_, h2⟩ := wireOpAsAnd_wireCmdAt_lt ha
  refine sq_bind (sq_collect i ((good_sacIds (w₁ := 0) hw ht).2.2 _ _ h2)) fun o => ?_
  cases o with
  | none => exact .pure _
  | some _ => exact sq_ite (fun _ => .pure _) (fun _ => .pure _)

private theorem sq_netSync {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (sk : AuthGMWSyncKey n) (b : Bool) (st : HybridState n) :
    let Q := singleQueryCostBound n κ c
    SubQueriesLe Q (netSyncCommitMask κ c C sk st) ∧
    SubQueriesLe Q (netSyncChallenge κ c C sk b st) ∧
    SubQueriesLe Q (netSyncRespond κ c C sk b st) ∧
    SubQueriesLe Q (netSyncVerify κ c C sk st) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [netSyncCommitMask]
    split_ifs with hne hg <;> try exact .pure _
    simp only [Bool.and_eq_true] at hg
    obtain ⟨hw, hr, hk, _, _⟩ := syncKey_valid_parts hg.1.1.2
    exact sq_bind (.sample _) fun _ =>
      sq_bind (sq_qMH sk.sender (len_ms_le hw ⟨hk, hr⟩)) fun _ =>
      sq_bind (sq_qPair sk.sender sk.verifier hne (len_ps_le hw ⟨hk, hr⟩)) fun _ => .pure _
  · dsimp only [netSyncChallenge]
    split_ifs with hne hg _ <;> try exact .pure _
    simp only [Bool.and_eq_true] at hg
    obtain ⟨hw, hr, hk, hm, hp⟩ := syncKey_valid_parts hg.1
    refine sq_bind (sq_qMH sk.verifier (len_ms_le hw hm)) fun _ =>
      sq_bind (sq_qMH sk.verifier (len_ms_le hw ⟨hk, hr⟩)) fun _ =>
      sq_bind (sq_qPair sk.verifier sk.sender hne (len_ps_le hw hp)) fun _ =>
      sq_bind (sq_qPair sk.verifier sk.sender hne (len_ps_le hw ⟨hk, hr⟩)) fun _ => ?_
    split_ifs <;> first | exact .pure _ | exact sq_bind (.sample _) fun _ => .pure _
  · dsimp only [netSyncRespond]
    refine sq_dite (fun hne => sq_ite (fun hg => ?_) (fun _ => .pure _)) (fun _ => .pure _)
    simp only [Bool.and_eq_true] at hg
    cases st.pub.syncChallenge.lookup sk with
    | none => exact .pure _
    | some ch =>
      refine sq_ite (fun _ => .pure _) fun _ => sq_ite (fun _ => ?_) (fun _ => .pure _)
      obtain ⟨gm, gp⟩ := good_syncIds hg.1 ch
      exact sq_bind (sq_qMH sk.sender gm) fun _ =>
        sq_bind (sq_qPair sk.sender sk.verifier hne gp) fun _ => .pure _
  · dsimp only [netSyncVerify]
    split_ifs with hne hg <;> try exact .pure _
    simp only [Bool.and_eq_true] at hg
    cases st.pub.syncChallenge.lookup sk with
    | none => exact .pure _
    | some ch =>
      cases st.pub.syncResponse.lookup sk <;> try exact .pure _
      obtain ⟨gm, gp⟩ := good_syncIds hg.1.2 ch
      refine sq_bind (sq_qMH sk.verifier gm) fun _ =>
        sq_bind (sq_qPair sk.verifier sk.sender hne gp) fun _ => ?_
      split_ifs <;> exact .pure _

private theorem sq_netFinalizeWire {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (w : ℕ) (op : AuthGMWWireOp n) (st : HybridState n) :
    SubQueriesLe (singleQueryCostBound n κ c) (netFinalizeWire κ c C w op st) := by
  refine sq_bind (sq_foldlM _ _ fun _ k => sq_bind ?_ fun _ => .pure _) fun _ => .pure _
  dsimp only [partyCanFinalize]
  refine sq_ite (fun _ => .pure _) fun _ => sq_ite (fun hg => ?_) (fun _ => .pure _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
  rcases hg with ⟨⟨⟨⟨⟨hw, _⟩, _⟩, _⟩, _⟩, hcmd⟩
  have hop : op.inBounds c = true := PartyState.wireCmdAt_inBounds hcmd
  refine sq_foldlM _ _ fun _ j => ?_
  split_ifs with hne <;> try exact .pure _
  refine sq_bind ?_ fun _ => .pure _
  dsimp only [checkPeerWire]
  refine sq_ite (fun _ => .pure _) fun _ => ?_
  cases wireOpAsInput (some op) with
  | some _ =>
    refine sq_bind (sq_qMH k (len_ms_le hw trivial)) fun _ => ?_
    split_ifs <;> try exact .pure _
    exact sq_bind (sq_qPair k j hne (good_pairLins hw 0).1) fun _ => .pure _
  | none =>
    cases ha : wireOpAsAnd (some op) with
    | some ws =>
      have ⟨h1, h2⟩ : ws.1 < c ∧ ws.2 < c :=
        wireOpAsAnd_wireCmdAt_lt (by rw [hcmd]; exact ha)
      refine sq_ite (fun _ => ?_) (fun _ => .pure _)
      exact sq_bind (sq_qPair k j hne ⟨len_ps_le h1 trivial, len_ps_le h2 trivial,
          len_ps_le hw trivial⟩) fun _ =>
        sq_bind (sq_qPair k j hne (good_pairLins hw 0).2.1) fun _ =>
        sq_bind (sq_qMH k (good_linAnd hw j)) fun _ => .pure _
    | none =>
      cases hgo : mpGMWGateOpen κ j w op with
      | none => exact .pure _
      | some _ => exact sq_bind (sq_qMH k (good_gateOpen hw hop hgo)) fun _ => .pure _

private theorem sq_netOpen {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n)) (i r : Fin n)
    (w : ℕ) (st : HybridState n) :
    let Q := singleQueryCostBound n κ c
    SubQueriesLe Q (netStartOpen κ c C i w r st) ∧
    SubQueriesLe Q (netSendOpen κ c C i w r st) ∧
    SubQueriesLe Q (netFinalizeOpen κ c C w r st) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [netStartOpen]
    split_ifs with _ _ hg hir <;> try exact .pure _
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      rcases hg with ⟨⟨⟨⟨⟨hw, _⟩, _⟩, _⟩, _⟩, _⟩
      exact sq_bind (sq_forPeers i fun j h => sq_bind (sq_qPair i j h
        ⟨len_mid_le hw trivial, len_zero_le, len_zero_le, len_ps_le hw trivial,
          len_ps_le hw trivial⟩) fun _ => .pure ()) fun _ => .pure _
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      rcases hg with ⟨⟨⟨⟨⟨hw, _⟩, _⟩, _⟩, _⟩, _⟩
      exact sq_bind (sq_qPair i r hir ⟨len_mid_le hw trivial, len_zero_le, len_zero_le,
        len_ps_le hw trivial, len_ps_le hw trivial⟩) fun _ => .pure _
  · dsimp only [netSendOpen]
    split_ifs with hne _ hg <;> try exact .pure _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨⟨⟨hw, _⟩, _⟩, _⟩, _⟩
    refine sq_bind (sq_qPair i r hne (len_mid_le hw trivial)) fun rm => ?_
    cases authGMWExtractMulShare rm <;> try exact .pure _
    exact sq_bind (sq_qPair i r hne (good_pairLins hw _).2.2) fun _ => .pure _
  · dsimp only [netFinalizeOpen]
    split_ifs with _ hg <;> try exact .pure _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨⟨hw, _⟩, _⟩, _⟩
    refine sq_bind (sq_foldlM _ _ fun _ j => ?_) fun acc => ?_
    · split_ifs with h <;> try exact .pure _
      exact sq_bind (sq_qPair r j h (len_mid_le hw trivial)) fun _ =>
        sq_bind (sq_qPair r j h (good_pairLins hw _).2.2) fun _ => .pure _
    · cases acc <;> exact .pure _

/-- On every state `st` (including off-image decoded states), `netHandleWord κ c C q st` has total
`(subIface n).requestCost` at most `netCostBound n κ c`. -/
theorem isCostBounded_netHandleWord {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (q : AuthGMWNetQ n) (st : HybridState n) :
    (netHandleWord κ c C q st).IsCostBounded (subIface n).requestCost (netCostBound n κ c) := by
  have hqb0 := (authGMWHybrid_polyBounded n (fun _ => c) κ C).2 (.inr q) (st.toHybridState c)
  rw [Polynomial.eval_C] at hqb0
  have hqb : OracleComp.IsQueryBounded (netHandleWord κ c C q st) (authGMWHybridBudget n) := by
    refine (OracleComp.isCostBounded_map_iff
      (Prod.map id (HybridState.toHybridState c)) _ _).mp ?_
    rw [map_netHandleWord κ c C q st]
    exact hqb0
  exact hqb.isCostBounded_mul (match q with
    | .initZero i => (sq_netWireA κ c C i 0 (.input 0) st).1
    | .startWire i w op => (sq_netWireA κ c C i w op st).2
    | .finishInputShare i w => (sq_netWireB κ c C i w st).1
    | .finishAndShare i w => (sq_netWireB κ c C i w st).2
    | .sacStart i w t => (sq_netSacA κ c C i w t st).1
    | .sacFinishProd i w t => (sq_netSacA κ c C i w t st).2.1
    | .sacCommitCoin i w t => (sq_netSacA κ c C i w t st).2.2
    | .sacOpenCoin i w t => (sq_netSacB κ c C i w t st).1
    | .sacOpenD i w t => (sq_netSacB κ c C i w t st).2.1
    | .sacOpenV i w t => (sq_netSacB κ c C i w t st).2.2
    | .sacVerify i w t => sq_netSacVerify κ c C i w t st
    | .syncCommitMask sk => (sq_netSync κ c C sk false st).1
    | .syncChallenge sk b => (sq_netSync κ c C sk b st).2.1
    | .syncRespond sk b => (sq_netSync κ c C sk b st).2.2.1
    | .syncVerify sk => (sq_netSync κ c C sk false st).2.2.2
    | .finalizeWire w op => sq_netFinalizeWire κ c C w op st
    | .startOpen i w r => (sq_netOpen κ c C i r w st).1
    | .sendOpen s w r => (sq_netOpen κ c C s r w st).2.1
    | .finalizeOpen w r => (sq_netOpen κ c C r r w st).2.2
    | .abort => .pure _) fun
    | .inl _, _ => Nat.zero_le _
    | .inr _, h => h

end Cslib.Crypto.Protocols.UC.AuthGMWWordState

end
