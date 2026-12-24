/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSim
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSimWord.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComWordState
public import CslibFrontier.Crypto.Protocols.UC.PPT.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSimWord.Internal.PolyTime
import CslibFrontier.Crypto.Protocols.UC.PPT.Wrappers
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Strict-PPT Word-State Simulator for `multiHComProtocol`

Re-exports the certified network `WordPort` interfaces from `MultiHComSimWord.Ports` and defines a
computable word-state counterpart `multiHComSimWord n cap` of the straight-line dummy-adversary
simulator `multiHComSim n cap` (in `MultiHComSim.lean`), its exact UC execution equivalence against
`multiHComSim` and `fMultiHComWord`, and uniform strict-PPT certificates (#1212).

`MultiHComSimState n` holds total functions over `ℕ`, `List ℕ`, `CheckKey n`, and `VerKey n`, plus
`Fin (pairCount n) → HCom2State`, so it cannot directly carry a `WordCodec`. Internally (in the
privately imported `MultiHComSimWord.Internal` modules), `multiHComSimWord` replaces the transcript
and lifecycle maps with prepend-only association and membership lists, and replaces each simulated
pairwise `fHCom2` bank with `HCom2WordState`, encoded as a fixed finite table via `encPi` and
`Decoder.pi` (that internal state codec is `noncomputable` due to `Fintype.equivFin`, while
`multiHComSimWord` and every public `WordPort` are computable and avoid `Decoder.finite`
truncation). Because `multiHComSimWord` stores only query-derived keys, `κ`-scaled slot indices,
and single-bit outcomes, its additive encoded-state growth does not depend on `PPTParam.replyBound`
or `cap`.

## Boundary cases (`n = 0`, `n = 1`, `n ≥ 2`)

* `n = 0`: `multiHComSimWord 0 cap`, `eval_exec_multiHComSimWord_eq`, and
  `eval_exec_fMultiHComWord_multiHComSimWord_eq` hold, while `MultiHComCompNetQ 0` and
  `MultiHComBackdoor 0` are empty so no total `WordPort` exists for them; all strict-PPT theorems
  therefore require `[NeZero n]`.
* `n = 1`: `pairCount 1 = 0`, and all ports and strict-PPT theorems hold.
* `n ≥ 2`: `0 < pairCount n`, and all ports and strict-PPT theorems hold.

## Main definitions

* `Cslib.Crypto.Protocols.UC.multiHComSimWord`: computable word-state counterpart of
  `multiHComSim n cap` (with network `WordPort`s re-exported from `MultiHComSimWord.Ports`).

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_multiHComSimWord_eq`: exact UC execution equivalence between
  `multiHComSimWord n cap` and `multiHComSim n cap` against any protocol `π` on the `fMultiHCom`
  interface, for every `n` (including `n = 0`).
* `Cslib.Crypto.Protocols.UC.eval_exec_fMultiHComWord_multiHComSimWord_eq`: exact UC execution
  equivalence between `(fMultiHComWord n cap, multiHComSimWord n cap)` and
  `(fMultiHCom n cap, multiHComSim n cap)`, for every `n`.
* `Cslib.Crypto.Protocols.UC.multiHComSimWord_isPPT`: uniform strict-PPT certificate for
  `multiHComSimWord n cap` over `(multiHComIdealNetPort n, multiHComRealNetPort n)`.
* `Cslib.Crypto.Protocols.UC.isPPT_compSim_multiHComSimWord`: uniform strict-PPT certificate for
  `compSim (multiHComSimWord n cap) A` for every `SteadyAdversaryAdmissible` adversary `A`.
* `Cslib.Crypto.Protocols.UC.isPPTFamily_execMachine_multiHComSimWord`: uniform strict-PPT
  certificate for the composed ideal-world execution machine
  `execMachine (fMultiHComWord n cap).toProtocol (multiHComSimWord n cap)`.

## Scope and guarantees

All certificates hold for a fixed constant party count `n ≥ 1` (not a function of `κ`) and any
`cap : ℕ → ℕ` computable in polynomial time from unary `κ` to binary `encNat`, in this library's
static-corruption, pull-based word-port UC model (`WordInterface.lean`, `PPT.lean`,
`CslibFrontier/Crypto/Protocols/UC/PPT/Composition.lean`). `isPPT_compSim_multiHComSimWord`
restricts general real-world adversaries to `SteadyAdversaryAdmissible` (#5293). This module does
not certify `Protocol.IsPPT` for `multiHComProtocol` itself and does not package
`Computational.EmulatesOn` (#1212); no equivalence with interactive Turing machine UC [Canetti2020]
is claimed.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM Cslib.Probability MultiHComSimWord.Internal

/-- Computable word-state straight-line dummy-adversary simulator corresponding to
`multiHComSim n cap`, storing transcript and lifecycle maps as prepend-only lists and simulated
pairwise `fHCom2` sessions as `HCom2WordState` tables. -/
def multiHComSimWord (n : ℕ) (cap : ℕ → ℕ) :
    ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n))
      (MultiHComRealQ n) (MultiHComRealR n) := fun κ C =>
  { State := MultiHComSimWordState n
    init := pure (MultiHComSimWordState.init n (multiHComPairCap n cap κ))
    handle := fun q s => handleSimWord κ (cap κ) C q s }

/-! ### Exact UC execution equivalence -/

/-- Exact UC execution equivalence between `multiHComSimWord n cap` and `multiHComSim n cap`
against any protocol `π` on the `fMultiHCom` interface, for every party count `n` (including
`n = 0`), capacity schedule `cap`, static corruption set `C`, environment `Z`, security parameter
`κ`, and auxiliary input `z`. -/
theorem eval_exec_multiHComSimWord_eq (n : ℕ) (cap : ℕ → ℕ)
    (π : Protocol n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComBackdoor n) (Option (MultiHComOutput n)))
    (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComRealQ n) (MultiHComRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec π (multiHComSimWord n cap) C Z κ z).eval =
      (exec π (multiHComSim n cap) C Z κ z).eval := by
  refine congrArg ProbComp.eval ?_
  rw [exec_eq_exec_dummy π (multiHComSimWord n cap), exec_eq_exec_dummy π (multiHComSim n cap),
    exec_dummyAdversary, exec_dummyAdversary]
  refine congrArg (corruptRouter C (π κ C)).run ?_
  let M1 := liftAdversary (n := n) (In := MultiHComInput n) (Out := MultiHComOutput n)
    (multiHComSim n cap κ C)
  let M2 := liftAdversary (n := n) (In := MultiHComInput n) (Out := MultiHComOutput n)
    (multiHComSimWord n cap κ C)
  let s2 : M2.State := MultiHComSimWordState.init n (multiHComPairCap n cap κ)
  let s1 : M1.State := MultiHComSimWordState.toSimState s2
  have hi2 : M2.init = pure s2 := rfl
  have hi1 : M1.init = pure s1 :=
    congrArg pure (toSimState_init n (multiHComPairCap n cap κ)).symm
  have hrun := Machine.runFrom_map_state M1 M2 MultiHComSimWordState.toSimState (fun q s => by
      rcases q with p | rq
      · rfl
      · dsimp only [M1, M2, liftAdversary, Machine.liftRight, multiHComSimWord, StateT.run]
        rw [← Machine.liftRightProgram_map]
        exact congrArg (Machine.liftRightProgram _) (handleSimWord_map_state cap κ C rq s))
    (Z κ z) s2
  change M2.link (Z κ z) = M1.link (Z κ z)
  dsimp only [Machine.link]
  rw [hi1, hi2, ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind]
  exact ((congrArg (Prod.fst <$> ·) hrun).trans (Functor.map_map _ _ _)).symm

/-- Exact UC execution equivalence between the word-state ideal network
`(fMultiHComWord n cap, multiHComSimWord n cap)` and `(fMultiHCom n cap, multiHComSim n cap)`, for
every party count `n` (including `n = 0`), capacity schedule `cap`, static corruption set `C`,
environment `Z`, security parameter `κ`, and auxiliary input `z`. -/
theorem eval_exec_fMultiHComWord_multiHComSimWord_eq (n : ℕ) (cap : ℕ → ℕ)
    (C : Finset (Fin n))
    (Z : Environment n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComRealQ n) (MultiHComRealR n))
    (κ : ℕ) (z : List Bool) :
    (exec (fMultiHComWord n cap).toProtocol (multiHComSimWord n cap) C Z κ z).eval =
      (exec (fMultiHCom n cap).toProtocol (multiHComSim n cap) C Z κ z).eval :=
  (eval_exec_fMultiHComWord_eq n cap (multiHComSimWord n cap) C Z κ z).trans
    (eval_exec_multiHComSimWord_eq n cap (fMultiHCom n cap).toProtocol C Z κ z)

/-! ### Encoded-state growth and reply-length bounds -/

private def simGrowthFactor (n κ : ℕ) : ℕ :=
  256 * (pairCount n + 1) * (n * (κ + 1) + 8)

private theorem simGrowth_unit_eq (M Q : ℕ) :
    128 * (M + 8) * (Q + 1) = 128 * (M * Q) + 128 * M + 1024 * Q + 1024 := by
  ring

private theorem simGrowth_of_pair_bound (n κ Q d : ℕ)
    (hd : d ≤ 128 * (n * (κ + 1) + 8) * (Q + 1)) :
    (8 * Q + 16) + 2 * pairCount n * d ≤ simGrowthFactor n κ * (Q + 1) := by
  have h1 : 8 * Q + 16 ≤ 256 * (n * (κ + 1) + 8) * (Q + 1) :=
    (show 8 * Q + 16 ≤ 16 * (Q + 1) by omega).trans (Nat.mul_le_mul_right _ (by omega))
  have h2 := Nat.mul_le_mul_left (2 * pairCount n) hd
  have h3 : simGrowthFactor n κ * (Q + 1) =
      256 * (n * (κ + 1) + 8) * (Q + 1) +
        2 * pairCount n * (128 * (n * (κ + 1) + 8) * (Q + 1)) := by
    dsimp only [simGrowthFactor]
    ring
  omega

private theorem simGrowth_ge_linear (n κ Q : ℕ) :
    8 * Q + 16 ≤ simGrowthFactor n κ * (Q + 1) := by
  simpa only [mul_zero, add_zero] using simGrowth_of_pair_bound n κ Q 0 (Nat.zero_le _)

private theorem length_encNat_dataSlot_le (n κ slot : ℕ) :
    (encNat (multiHComDataSlot n κ slot)).length ≤ (encNat slot).length + (n * (κ + 1) + 1) := by
  refine (length_encNat_mul_le slot (n * (κ + 1) + 1)).trans ?_
  have hs := length_encNat_le_self (n * (κ + 1) + 1)
  omega

private theorem length_encNat_maskSlot_le {n : ℕ} (κ slot : ℕ) (k : Fin n) (t : ℕ) :
    (encNat (multiHComMaskSlot κ slot k t)).length ≤
      (encNat slot).length + (encNat t).length + 2 * (n * (κ + 1)) + 8 := by
  have h1 := length_encNat_dataSlot_le n κ slot
  have hk : k.val * (κ + 1) ≤ n * (κ + 1) := Nat.mul_le_mul_right _ k.isLt.le
  have h2 := (length_encNat_le_self (k.val * (κ + 1))).trans hk
  have h3 := length_encNat_add_le_add (slot * (n * (κ + 1) + 1) + 1 + k.val * (κ + 1)) t
  have h4 := length_encNat_add_le_add (slot * (n * (κ + 1) + 1) + 1) (k.val * (κ + 1))
  have h5 := length_encNat_add_le (slot * (n * (κ + 1) + 1)) 1
  dsimp only [multiHComMaskSlot, multiHComDataSlot] at h1 ⊢
  omega

private theorem length_encList_checkIds_le {n : ℕ} (κ slot : ℕ) (k : Fin n) (t : ℕ) (ch : Bool) :
    (encList encNat (multiHComCheckIds κ slot k t ch)).length ≤
      4 * (encNat slot).length + 2 * (encNat t).length + 6 * (n * (κ + 1)) + 24 := by
  have hd := length_encNat_dataSlot_le n κ slot
  have hm := length_encNat_maskSlot_le κ slot k t
  cases ch
  · simp only [multiHComCheckIds, Bool.false_eq_true, ↓reduceIte, encList_cons, encList_nil,
      List.length_append, List.length_nil, length_delimit]
    omega
  · simp only [multiHComCheckIds, ↓reduceIte, encList_cons, encList_nil, List.length_append,
      List.length_nil, length_delimit]
    omega

private theorem length_encList_mapDataSlots_le (n κ : ℕ) (ids : List ℕ) :
    (encList encNat (mapDataSlots n κ ids)).length ≤
      (2 * (n * (κ + 1)) + 3) * (encList encNat ids).length := by
  induction ids with
  | nil => simp [mapDataSlots]
  | cons slot rest ih =>
    have hd := length_encNat_dataSlot_le n κ slot
    simp only [mapDataSlots, List.map_cons, encList_cons, List.length_append, length_delimit]
      at ih ⊢
    set M := n * (κ + 1)
    set a := (encNat slot).length
    set r := (encList encNat rest).length
    have hexp : (2 * M + 3) * (2 * a + 1 + r) =
        4 * (M * a) + 6 * a + 2 * M + 3 + (2 * M + 3) * r := by ring
    omega

private theorem length_applySenderCommit_le {n : ℕ} (sender : Fin n) (slot : ℕ)
    (hm : SimSubState n) :
    (encSimSub n (applySenderAllPeersWord sender (.commit slot false) hm)).length ≤
      (encSimSub n hm).length + 2 * pairCount n * (32 * (encNat slot).length + 224) := by
  refine (Turing.MultiTapeTM.length_encPi_le_add encHCom2WordState hm
    (applySenderAllPeersWord sender (.commit slot false) hm)
    (32 * (encNat slot).length + 224) ?_).trans_eq
    (by rw [Fintype.card_fin, Nat.mul_left_comm, ← Nat.mul_assoc])
  intro e
  dsimp only [applySenderAllPeersWord]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender with
  | none => exact Nat.le_add_right _ _
  | some role =>
    have hstep := length_encHCom2WordState_stepInput_le (role, .commit slot false) (hm e)
    have hr : (encFinEnum (Fin 2) role).length ≤ 1 := by
      rw [encFinEnum_fin_apply, encUnary_apply, List.length_replicate]
      omega
    have hq : (hcomPartyPort.query (role, .commit slot false)).length ≤
        2 * (encNat slot).length + 10 := by
      change (encProd (encFinEnum (Fin 2)) encHComInput (role, .commit slot false)).length ≤ _
      enc_len [encHComInput_apply, encHComInput_toSum]
    dsimp only at hstep ⊢
    omega

private theorem length_setOpenedAllPeers_le {n : ℕ} (sender : Fin n) (ids : List ℕ) (v : Bool)
    (hm : SimSubState n) :
    (encSimSub n (setOpenedAllPeersWord sender ids v hm)).length ≤
      (encSimSub n hm).length + 2 * pairCount n * (16 * (encList encNat ids).length + 32) := by
  refine (Turing.MultiTapeTM.length_encPi_le_add encHCom2WordState hm
    (setOpenedAllPeersWord sender ids v hm)
    (16 * (encList encNat ids).length + 32) ?_).trans_eq
    (by rw [Fintype.card_fin, Nat.mul_left_comm, ← Nat.mul_assoc])
  intro e
  dsimp only [setOpenedAllPeersWord]
  cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) sender with
  | none => exact Nat.le_add_right _ _
  | some role =>
    fin_cases role
    · change (encHCom2WordState { hm e with bank0 :=
        { (hm e).bank0 with opened := (ids, v) :: (hm e).bank0.opened } }).length ≤ _
      enc_len [encHCom2WordState_apply, encHCom2WordStateFields,
        encHComWordState_apply, encHComWordStateFields]
    · change (encHCom2WordState { hm e with bank1 :=
        { (hm e).bank1 with opened := (ids, v) :: (hm e).bank1.opened } }).length ≤ _
      enc_len [encHCom2WordState_apply, encHCom2WordStateFields,
        encHComWordState_apply, encHComWordStateFields]

private theorem length_encSimState {n : ℕ} (s : MultiHComSimWordState n) :
    (encMultiHComSimWordState n s).length =
      2 * (encList (encVerKey n) s.pubAckMask).length +
      2 * (encList (encProd (encCheckKey n) encBool) s.challenge).length +
      2 * (encList (encProd (encCheckKey n) encBool) s.response).length +
      2 * (encList (encVerKey n) s.pubVer).length +
      2 * (encList (encProd (encFinEnum (Fin n)) encNat) s.dataCommitted).length +
      2 * (encList (encCheckKey n) s.maskCommitted).length +
      2 * (encList (encProd (encFinEnum (Fin n)) (encList encNat)) s.openSent).length +
      2 * (encList (encProd (encFinEnum (Fin n))
        (encProd (encFinEnum (Fin n)) encNat)) s.comDelivered).length +
      2 * (encList (encProd (encFinEnum (Fin n))
        (encProd (encFinEnum (Fin n)) (encList encNat))) s.openDelivered).length +
      2 * (encList (encFinEnum (Fin n)) s.aborted).length +
      (encSimSub n s.hm).length + 10 := by
  enc_len [encMultiHComSimWordState_apply, encMultiHComSimWordStateFields]

private theorem length_compNetQ_le_real {n : ℕ} [NeZero n] (cq : MultiHComCompNetQ n) :
    (match cq with
      | .outer nq => (encMultiHComNetQ n nq).length
      | .sub _ subQ =>
        (encSum (encProd (encFinEnum (Fin n)) encHComInput) encHCom2Backdoor subQ).length) ≤
      ((multiHComRealNetPort n).query (.inr cq)).length := by
  change _ ≤ (encSum (multiHComPartyPort n).query (encMultiHComCompNetQ n) (.inr cq)).length
  cases cq <;> simp only [encSum_inr, List.length_cons, encMultiHComCompNetQ,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, multiHComCompNetQEquiv,
    Equiv.coe_fn_mk, encSum_inl] <;> first | enc_len | omega

private theorem length_checkKey_fields_le {n : ℕ} (ck : CheckKey n) :
    (encNat ck.id).length + (encNat ck.round).length ≤ (encCheckKey n ck).length := by
  enc_len [encCheckKey_apply, encCheckKeyFields]

private abbrev SimStateGrows {n : ℕ} (κ Q : ℕ) (s s' : MultiHComSimWordState n) : Prop :=
  (encMultiHComSimWordState n s').length ≤
    (encMultiHComSimWordState n s).length + simGrowthFactor n κ * (Q + 1)

private theorem simGrowth_cons_hm {n : ℕ} (κ Q d : ℕ) {s s' : MultiHComSimWordState n}
    (hlist : (encMultiHComSimWordState n s').length + (encSimSub n s.hm).length ≤
      (encMultiHComSimWordState n s).length + (encSimSub n s'.hm).length + 8 * Q + 16)
    (hhm : (encSimSub n s'.hm).length ≤ (encSimSub n s.hm).length + 2 * pairCount n * d)
    (hd : d ≤ 128 * (n * (κ + 1) + 8) * (Q + 1)) :
    SimStateGrows κ Q s s' := by
  have := simGrowth_of_pair_bound n κ Q d hd
  dsimp only [SimStateGrows]
  omega

private def netQPayloadLen {n : ℕ} : MultiHComNetQ n → ℕ
  | .commitData sender slot => (encProd (encFinEnum (Fin n)) encNat (sender, slot)).length
  | .commitMask ck | .sampleChallenge ck _ | .respondCheck ck _ => (encCheckKey n ck).length
  | .ackMask vk | .verifyCheck vk => (encVerKey n vk).length
  | .deliverCommit r sender slot =>
      (encProd (encFinEnum (Fin n)) (encProd (encFinEnum (Fin n)) encNat) (r, sender, slot)).length
  | .execOpen sender ids => (encProd (encFinEnum (Fin n)) (encList encNat) (sender, ids)).length
  | .deliverOpen r sender ids =>
      (encProd (encFinEnum (Fin n)) (encProd (encFinEnum (Fin n)) (encList encNat))
        (r, sender, ids)).length
  | .abort sender => (encFinEnum (Fin n) sender).length

private theorem netQPayloadLen_le {n : ℕ} (nq : MultiHComNetQ n) :
    netQPayloadLen nq ≤ (encMultiHComNetQ n nq).length := by
  cases nq <;> simp only [netQPayloadLen, encMultiHComNetQ, Function.Embedding.trans_apply,
    Equiv.coe_toEmbedding, multiHComNetQEquiv, Equiv.coe_fn_mk, encSum_inl, encSum_inr,
    List.length_cons] <;> first | enc_len | omega

private theorem growth_commitData_le {n : ℕ} (κ : ℕ) (s : MultiHComSimWordState n)
    (sender : Fin n) (slot : ℕ) {Q : ℕ}
    (hQ : (encMultiHComNetQ n (.commitData sender slot)).length ≤ Q) :
    SimStateGrows κ Q s
      { s with
        dataCommitted := (sender, slot) :: s.dataCommitted
        hm := applySenderAllPeersWord sender
          (.commit (multiHComDataSlot n κ slot) false) s.hm } := by
  have hp := (netQPayloadLen_le (.commitData sender slot)).trans hQ
  simp only [netQPayloadLen, length_encProd] at hp
  have hds := length_encNat_dataSlot_le n κ slot
  have hu := simGrowth_unit_eq (n * (κ + 1)) Q
  refine simGrowth_cons_hm κ Q _ ?_ (length_applySenderCommit_le _ _ _) (by omega)
  enc_len [length_encSimState, encList_cons]

private theorem growth_commitMask_le {n : ℕ} (κ : ℕ) (s : MultiHComSimWordState n)
    (ck : CheckKey n) {Q : ℕ} (hQ : (encMultiHComNetQ n (.commitMask ck)).length ≤ Q) :
    SimStateGrows κ Q s
      { s with
        maskCommitted := ck :: s.maskCommitted
        hm := applySenderAllPeersWord ck.sender
          (.commit (multiHComMaskSlot κ ck.id ck.challenger ck.round) false) s.hm } := by
  have hck : (encCheckKey n ck).length ≤ Q := (netQPayloadLen_le (.commitMask ck)).trans hQ
  have hf := length_checkKey_fields_le ck
  have hms := length_encNat_maskSlot_le κ ck.id ck.challenger ck.round
  have hu := simGrowth_unit_eq (n * (κ + 1)) Q
  refine simGrowth_cons_hm κ Q _ ?_ (length_applySenderCommit_le _ _ _) (by omega)
  enc_len [length_encSimState, encList_cons]

private theorem growth_respondCheck_le {n : ℕ} (κ : ℕ) (s : MultiHComSimWordState n)
    (ck : CheckKey n) (b ch z : Bool) {Q : ℕ}
    (hQ : (encMultiHComNetQ n (.respondCheck ck b)).length ≤ Q) :
    SimStateGrows κ Q s
      { s with
        response := (ck, z) :: s.response
        hm := setOpenedAllPeersWord ck.sender
          (multiHComCheckIds κ ck.id ck.challenger ck.round ch) z s.hm } := by
  have hck : (encCheckKey n ck).length ≤ Q :=
    (netQPayloadLen_le (.respondCheck ck b)).trans hQ
  have hf := length_checkKey_fields_le ck
  have hids := length_encList_checkIds_le κ ck.id ck.challenger ck.round ch
  have hu := simGrowth_unit_eq (n * (κ + 1)) Q
  refine simGrowth_cons_hm κ Q _ ?_ (length_setOpenedAllPeers_le _ _ _ _) (by omega)
  enc_len [length_encSimState, encList_cons]

private theorem growth_execOpen_le {n : ℕ} (κ : ℕ) (s : MultiHComSimWordState n)
    (sender : Fin n) (ids : List ℕ) (v : Bool) {Q : ℕ}
    (hQ : (encMultiHComNetQ n (.execOpen sender ids)).length ≤ Q) :
    SimStateGrows κ Q s
      { s with
        openSent := (sender, ids) :: s.openSent
        hm := setOpenedAllPeersWord sender (mapDataSlots n κ ids) v s.hm } := by
  have hp := (netQPayloadLen_le (.execOpen sender ids)).trans hQ
  simp only [netQPayloadLen, length_encProd] at hp
  have hmap := (length_encList_mapDataSlots_le n κ ids).trans
    (Nat.mul_le_mul_left (2 * (n * (κ + 1)) + 3) (by omega : (encList encNat ids).length ≤ Q))
  have hmul : (2 * (n * (κ + 1)) + 3) * Q = 2 * (n * (κ + 1) * Q) + 3 * Q := by ring
  have hu := simGrowth_unit_eq (n * (κ + 1)) Q
  refine simGrowth_cons_hm κ Q _ ?_ (length_setOpenedAllPeers_le _ _ _ _) (by omega)
  enc_len [length_encSimState, encList_cons]

private theorem allOut_deliver_branch {Q NetR Ret α : Type} {Inv : α → Prop} {cond : Bool}
    {P : Prop} [Decidable P] {q1 q2 : Q} {r1 r0 : Ret} {s1 s0 : α} (h1 : Inv s1) (h0 : Inv s0) :
    AllOut (fun y : Ret × α => Inv y.2)
      ((if cond then
        if P then queryNet (NetR := NetR) q1 >>= fun _ => queryNet (NetR := NetR) q2 >>= fun _ =>
          pure (r1, s1)
        else queryNet (NetR := NetR) q2 >>= fun _ => pure (r1, s1)
      else pure (r0, s0)) : ProbOracleComp (netSpec Q NetR) (Ret × α)) := by
  split_ifs
  · exact allOut_bind fun _ => allOut_bind fun _ => allOut_pure h1
  · exact allOut_bind fun _ => allOut_pure h1
  · exact allOut_pure h0

private theorem allOut_handleOuterWord {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (nq : MultiHComNetQ n) (s : MultiHComSimWordState n) {Q : ℕ}
    (hQ : (encMultiHComNetQ n nq).length ≤ Q) :
    AllOut (fun y => SimStateGrows κ Q s y.2) (handleOuterWord κ c C nq s) := by
  have h0 : SimStateGrows κ Q s s := Nat.le_add_right _ _
  have hnp := (netQPayloadLen_le nq).trans hQ
  have hcons : ∀ {s'}, (encMultiHComSimWordState n s').length ≤
      (encMultiHComSimWordState n s).length + 8 * netQPayloadLen nq + 16 →
      SimStateGrows κ Q s s' :=
    fun h => (h.trans (by omega)).trans (Nat.add_le_add_left (simGrowth_ge_linear n κ Q) _)
  cases nq with
  | commitData sender slot =>
    refine allOut_ite (allOut_bind fun _ => allOut_pure ?_) (allOut_pure h0)
    split_ifs
    · exact growth_commitData_le κ s sender slot hQ
    · exact h0
  | commitMask ck =>
    refine allOut_pure ?_
    split_ifs
    · exact growth_commitMask_le κ s ck hQ
    · exact h0
  | execOpen sender ids =>
    refine allOut_ite (allOut_bind fun _ => allOut_pure ?_) (allOut_pure h0)
    split_ifs
    · exact growth_execOpen_le κ s sender ids _ hQ
    · exact h0
  | ackMask vk | verifyCheck vk =>
    refine allOut_pure ?_
    split_ifs
    · exact hcons (by enc_len [length_encSimState, encList_cons, netQPayloadLen])
    · exact h0
  | sampleChallenge ck b =>
    have hch : ∀ v : Bool, SimStateGrows κ Q s { s with challenge := (ck, v) :: s.challenge } :=
      fun _ => hcons (by enc_len [length_encSimState, encList_cons, netQPayloadLen])
    exact allOut_ite (allOut_ite (allOut_pure (hch b))
      (allOut_bind fun _ => allOut_pure (hch _))) (allOut_pure h0)
  | respondCheck ck b =>
    refine allOut_ite (allOut_ite (allOut_ite (allOut_pure ?_)
      (allOut_ite (allOut_bind fun z => allOut_pure (growth_respondCheck_le κ s ck b _ z hQ))
        (allOut_pure h0))) (allOut_pure h0)) (allOut_pure h0)
    exact hcons (by enc_len [length_encSimState, encList_cons, netQPayloadLen])
  | deliverCommit r sender slot | deliverOpen r sender ids =>
    dsimp only [handleOuterWord]
    refine allOut_deliver_branch (P := sender ∈ C) ?_ h0
    exact hcons (by enc_len [length_encSimState, encList_cons, netQPayloadLen])
  | abort sender =>
    exact allOut_bind fun _ => allOut_pure
      (hcons (by enc_len [length_encSimState, encList_cons, netQPayloadLen]))

private theorem length_simState_update_hm_le {n : ℕ} (κ Q : ℕ) (s : MultiHComSimWordState n)
    (e : Fin (pairCount n)) (st' : HCom2WordState) {d : ℕ}
    (hd : (encHCom2WordState st').length ≤ (encHCom2WordState (s.hm e)).length + d)
    (hd' : d ≤ 16 * Q + 128) :
    SimStateGrows κ Q s { s with hm := Function.update s.hm e st' } := by
  have hpi : (encSimSub n (Function.update s.hm e st')).length ≤
      (encSimSub n s.hm).length + 2 * pairCount n * d := by
    refine (Turing.MultiTapeTM.length_encPi_le_add encHCom2WordState s.hm
      (Function.update s.hm e st') d ?_).trans_eq
      (by rw [Fintype.card_fin, Nat.mul_left_comm, ← Nat.mul_assoc])
    intro e'
    by_cases he : e' = e
    · subst he
      simpa only [Function.update_self] using hd
    · rw [Function.update_of_ne he]
      exact Nat.le_add_right _ _
  have hu := simGrowth_unit_eq (n * (κ + 1)) Q
  have hg := simGrowth_of_pair_bound n κ Q d (by omega)
  dsimp only [SimStateGrows]
  rw [length_encSimState, length_encSimState]
  dsimp only
  omega

private theorem bounds_stepPairSub_party {n : ℕ} [NeZero n] (κ Q : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (i : Fin n) (x : HComInput) (s : MultiHComSimWordState n)
    (hx : (encHComInput x).length ≤ Q) :
    let res := stepPairSubRoutedWord C e (.inl (i, x)) (s.hm e)
    ((multiHComSubNetPort n).reply res.1).length ≤ 2 * Q + 14 ∧
      SimStateGrows κ Q s { s with hm := Function.update s.hm e res.2 } := by
  have hnone : ((multiHComSubNetPort n).reply (.inl none)).length = 1 := rfl
  have hself : SimStateGrows κ Q s { s with hm := Function.update s.hm e (s.hm e) } := by
    simpa only [Function.update_eq_self] using (Nat.le_add_right _ _ : SimStateGrows κ Q s s)
  dsimp only
  simp only [stepPairSubRoutedWord, routedPure_inl]
  split_ifs with hi <;> dsimp only
  · cases pairIndex (pair0 e) (pair1 e) (pair0_ne_pair1 e) i <;> dsimp only
    · exact ⟨by omega, hself⟩
    · rename_i role
      have hr := length_encHCom2WordState_reply_stepInput_le role x (s.hm e)
      have hs := length_encHCom2WordState_stepInput_le (role, x) (s.hm e)
      have _ := role.isLt
      have hpq : (hcomPartyPort.query (role, x)).length ≤ Q + 4 := by
        change (encProd (encFinEnum (Fin 2)) encHComInput (role, x)).length ≤ _
        enc_len [encFinEnum_fin_apply, encUnary_apply, List.length_replicate]
      have hrep : ((multiHComSubNetPort n).reply (.inl ((s.hm e).stepInput role x).1)).length =
          (encSilentOption encHComOutput ((s.hm e).stepInput role x).1).length + 1 := rfl
      dsimp only at hs
      exact ⟨by omega, length_simState_update_hm_le κ Q s e _ (d := 16 * Q + 128)
        (by omega) le_rfl⟩
  · exact ⟨by omega, hself⟩

private theorem bounds_handleSimWord_sub {n : ℕ} [NeZero n] (κ : ℕ) (C : Finset (Fin n))
    (e : Fin (pairCount n)) (subQ : RoutedNetQ n HComInput HCom2Backdoor)
    (s : MultiHComSimWordState n) :
    let Q := ((multiHComRealNetPort n).query (.inr (.sub e subQ))).length
    let res := stepPairSubRoutedWord C e subQ (s.hm e)
    ((multiHComRealNetPort n).reply (.inr (.inr res.1))).length ≤ 2 * Q + 16 ∧
      SimStateGrows κ Q s { s with hm := Function.update s.hm e res.2 } := by
  intro Q res
  have hsub : (encSum (encProd (encFinEnum (Fin n)) encHComInput) encHCom2Backdoor subQ).length ≤
      Q := length_compNetQ_le_real (.sub e subQ)
  have hrep : ((multiHComRealNetPort n).reply (.inr (.inr res.1))).length =
      ((multiHComSubNetPort n).reply res.1).length + 2 := rfl
  rcases subQ with ⟨i, x⟩ | bq
  · simp only [encSum_inl, List.length_cons, length_encProd] at hsub
    obtain ⟨hr, hg⟩ := bounds_stepPairSub_party κ Q C e i x s (by omega)
    dsimp only [res] at hrep ⊢
    exact ⟨by omega, hg⟩
  · simp only [encSum_inr, List.length_cons] at hsub
    have hr := length_encHCom2WordState_reply_stepBackdoor_le bq (s.hm e)
    have hs := length_encHCom2WordState_stepBackdoor_le bq (s.hm e)
    have hres : res = (.inr ((s.hm e).stepBackdoor bq).1, ((s.hm e).stepBackdoor bq).2) := rfl
    have hsr : ((multiHComSubNetPort n).reply (.inr ((s.hm e).stepBackdoor bq).1)).length =
        (encSilentOption encHComOutput ((s.hm e).stepBackdoor bq).1).length + 1 := rfl
    rw [hres] at hrep ⊢
    dsimp only [hcom2BackPort] at hrep hs ⊢
    exact ⟨by omega, length_simState_update_hm_le κ Q s e _ (d := 16 * Q + 64)
      (by omega) (by omega)⟩

private theorem bounds_handleSimWord {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (q : MultiHComRealQ n) (s : MultiHComSimWordState n) :
    let Q := ((multiHComRealNetPort n).query q).length
    AllOut (fun y =>
      ((multiHComRealNetPort n).reply y.1).length ≤ 2 * Q + 16 ∧ SimStateGrows κ Q s y.2)
      (handleSimWord κ c C q s) := by
  intro Q
  rcases q with _ | (nq | ⟨e, subQ⟩)
  · have h0 : ((multiHComRealNetPort n).reply (.inl none)).length = 1 := rfl
    exact allOut_pure ⟨(le_of_eq h0).trans (by omega), Nat.le_add_right _ _⟩
  · intro y hy
    obtain ⟨⟨r, s'⟩, hrs, hret⟩ := OracleComp.mem_supportWith_bind_iff.mp hy
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hret
    refine ⟨?_, allOut_handleOuterWord κ c C nq s (length_compNetQ_le_real (.outer nq))
      (r, s') hrs⟩
    have hr : (encMultiHComNetR r).length ≤ 4 := by rcases r with _ | (_ | _ | _) <;> decide
    change (encMultiHComNetR r).length + 2 ≤ 2 * Q + 16
    omega
  · exact allOut_pure (bounds_handleSimWord_sub κ C e subQ s)

/-! ### Per-activation request-cost bounds -/

private theorem isCostBounded_queryNet_le {Q R α : Type} (port : WordPort Q R)
    (q : Q) {k : R → ProbOracleComp (netSpec Q R) α} {b B : ℕ}
    (hk : ∀ r, OracleComp.IsCostBounded (WordInterface.net port).requestCost (k r) b)
    (hB : (port.query q).length + 1 + b ≤ B) :
    OracleComp.IsCostBounded (WordInterface.net port).requestCost (queryNet q >>= k) B :=
  ((OracleComp.IsCostBounded.query (cost := (WordInterface.net port).requestCost)
    (Sum.inr q)).bind hk).mono (by simpa [WordInterface.requestCost, WordInterface.net] using hB)

private theorem isCostBounded_deliver_branch {Q R α : Type} (port : WordPort Q R)
    (cond : Bool) {P : Prop} [Decidable P] (q1 q2 : Q) (a1 a0 : α) {B : ℕ}
    (h1 : (port.query q1).length + 1 ≤ B) (h2 : (port.query q2).length + 1 ≤ B) :
    OracleComp.IsCostBounded (WordInterface.net port).requestCost
      ((if cond then
        if P then queryNet (NetR := R) q1 >>= fun _ => queryNet (NetR := R) q2 >>= fun _ => pure a1
        else queryNet (NetR := R) q2 >>= fun _ => pure a1
      else pure a0) : ProbOracleComp (netSpec Q R) α) (B + B) := by
  split_ifs
  · exact isCostBounded_queryNet_le port q1 (b := B)
      (fun _ => isCostBounded_queryNet_le port q2 (b := 0) (fun _ => .pure _ 0) (by omega))
      (by omega)
  · exact isCostBounded_queryNet_le port q2 (b := 0) (fun _ => .pure _ 0) (by omega)
  · exact .pure _ _

private theorem isCostBounded_outer_deliverCommit {n : ℕ} [NeZero n] (κ c : ℕ)
    (C : Finset (Fin n)) (s : MultiHComSimWordState n) (r sender : Fin n) (slot : ℕ) {Q : ℕ}
    (hQ : (encMultiHComNetQ n (.deliverCommit r sender slot)).length ≤ Q) :
    OracleComp.IsCostBounded (WordInterface.net (multiHComIdealNetPort n)).requestCost
      (handleOuterWord κ c C (.deliverCommit r sender slot) s) (8 * Q + 32) := by
  let port := multiHComIdealNetPort n
  have hp := (netQPayloadLen_le (.deliverCommit r sender slot)).trans hQ
  simp only [netQPayloadLen, length_encProd] at hp
  refine (isCostBounded_deliver_branch port _ _ _ _ _ (B := 4 * Q + 16) ?_ ?_).mono (by omega)
  · change (encSum (encProd (encFinEnum (Fin n)) (encMultiHComInput n))
      (encMultiHComBackdoor n) (.inl (sender, .commit slot _))).length + 1 ≤ _
    enc_len [encMultiHComInput_apply, multiHComInputEquiv, Equiv.coe_fn_mk]
  · change (encSum (multiHComPartyPort n).query (encMultiHComBackdoor n)
      (.inr (.deliverCommit sender slot r))).length + 1 ≤ _
    enc_len [encMultiHComBackdoor_apply, multiHComBackdoorEquiv, Equiv.coe_fn_mk]

private theorem isCostBounded_outer_deliverOpen {n : ℕ} [NeZero n] (κ c : ℕ)
    (C : Finset (Fin n)) (s : MultiHComSimWordState n) (r sender : Fin n) (ids : List ℕ)
    {Q : ℕ} (hQ : (encMultiHComNetQ n (.deliverOpen r sender ids)).length ≤ Q) :
    OracleComp.IsCostBounded (WordInterface.net (multiHComIdealNetPort n)).requestCost
      (handleOuterWord κ c C (.deliverOpen r sender ids) s) (8 * Q + 32) := by
  let port := multiHComIdealNetPort n
  have hp := (netQPayloadLen_le (.deliverOpen r sender ids)).trans hQ
  simp only [netQPayloadLen, length_encProd] at hp
  refine (isCostBounded_deliver_branch port _ _ _ _ _ (B := 4 * Q + 16) ?_ ?_).mono (by omega)
  · change (encSum (encProd (encFinEnum (Fin n)) (encMultiHComInput n))
      (encMultiHComBackdoor n) (.inl (sender, .openLin ids))).length + 1 ≤ _
    enc_len [encMultiHComInput_apply, multiHComInputEquiv, Equiv.coe_fn_mk]
  · change (encSum (multiHComPartyPort n).query (encMultiHComBackdoor n)
      (.inr (.deliverOpen sender ids r))).length + 1 ≤ _
    enc_len [encMultiHComBackdoor_apply, multiHComBackdoorEquiv, Equiv.coe_fn_mk]

private theorem isCostBounded_handleOuterWord {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (nq : MultiHComNetQ n) (s : MultiHComSimWordState n) {Q : ℕ}
    (hQ : (encMultiHComNetQ n nq).length ≤ Q) :
    OracleComp.IsCostBounded (WordInterface.net (multiHComIdealNetPort n)).requestCost
      (handleOuterWord κ c C nq s) (8 * Q + 32) := by
  let port := multiHComIdealNetPort n
  have hsamp : OracleComp.IsCostBounded (WordInterface.net port).requestCost
      (ProbOracleComp.sample (spec := netSpec (IdealQ n) (IdealR n)) unifBool) 0 :=
    ProbOracleComp.isCostBounded_sample (fun q => (port.query q).length + 1) unifBool
  cases nq with
  | commitMask _ | ackMask _ | verifyCheck _ => exact .pure _ _
  | sampleChallenge _ _ | respondCheck _ _ =>
    dsimp only [handleOuterWord]
    split_ifs <;> first
      | exact .pure _ _
      | exact (hsamp.bind fun _ => .pure _ 0).mono (Nat.zero_le _)
  | commitData _ _ | execOpen _ _ =>
    dsimp only [handleOuterWord]
    split_ifs <;> try exact .pure _ _
    refine isCostBounded_queryNet_le port _ (b := 0) (fun _ => .pure _ 0) ?_
    have hp := (netQPayloadLen_le _).trans hQ
    simp only [netQPayloadLen, length_encProd] at hp
    change (encSum (multiHComPartyPort n).query (encMultiHComBackdoor n)
      (.inr _)).length + 1 + 0 ≤ _
    enc_len [encMultiHComBackdoor_apply, multiHComBackdoorEquiv, Equiv.coe_fn_mk]
  | deliverCommit r sender slot => exact isCostBounded_outer_deliverCommit κ c C s r sender slot hQ
  | deliverOpen r sender ids => exact isCostBounded_outer_deliverOpen κ c C s r sender ids hQ
  | abort sender =>
    refine isCostBounded_queryNet_le port _ (b := 0) (fun _ => .pure _ 0) ?_
    have hp := (netQPayloadLen_le (.abort sender)).trans hQ
    dsimp only [netQPayloadLen] at hp
    change (encSum (multiHComPartyPort n).query (encMultiHComBackdoor n)
      (.inr (.abort sender))).length + 1 + 0 ≤ _
    enc_len [encMultiHComBackdoor_apply, multiHComBackdoorEquiv, Equiv.coe_fn_mk]

private theorem isCostBounded_handleSimWord {n : ℕ} [NeZero n] (κ c : ℕ) (C : Finset (Fin n))
    (q : MultiHComRealQ n) (s : MultiHComSimWordState n) :
    OracleComp.IsCostBounded (WordInterface.net (multiHComIdealNetPort n)).requestCost
      (handleSimWord κ c C q s) (8 * ((multiHComRealNetPort n).query q).length + 32) := by
  rcases q with _ | (nq | ⟨_, _⟩)
  · exact .pure _ _
  · exact ((isCostBounded_handleOuterWord κ c C nq s (length_compNetQ_le_real (.outer nq))).bind
      fun _ => .pure _ 0).mono (by omega)
  · exact .pure _ _

/-! ### Strict-PPT certificates -/

private noncomputable def multiHComSimWordCert (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    PPTCertificate (multiHComSimWord n cap)
      (WordInterface.net (multiHComIdealNetPort n))
      (WordInterface.net (multiHComRealNetPort n)) :=
  let g (p : PPTParam n) (w : List Bool) : ℕ :=
    simGrowthFactor n p.secParam *
      (((multiHComRealNetPort n).query ((multiHComRealNetPort n).queryDecoder.decode w)).length + 1)
  have hg : PolyBounded
      (fun pair : PPTParam n × List Bool => (encProd (encPPTParam n) encBits pair).length)
      (fun pair => g pair.1 pair.2) := by
    have hq := (multiHComRealNetPort n).queryDecoder.computableInPolyTime.polyBounded_length
    dsimp only [g, simGrowthFactor]
    growth_poly [hq]
  { codec := fun _ _ => WordCodec.ofDecoder (multiHComSimWordStateDecoder n)
    init := (isPPTOn_iff_encoded.mp
        (computable_multiHComSimWordState_init n hcap).isPPTOn).congr fun _ => by
      dsimp only [multiHComSimWord]
      simp only [map_pure]
      rfl
    handle := oppt_handleSimWord_word n hcap
    normalize := WordCodec.computable_normalize_ofDecoder (multiHComSimWordStateDecoder n)
    growth := g
    growth_poly := hg
    preserve := fun p req s _ hr => by
      unfold wordHandle at hr
      rw [WordCodec.decode_enc] at hr
      obtain ⟨y, hy, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hr
      exact (bounds_handleSimWord p.secParam (cap p.secParam) p.corrupted _ s y
        (ProbOracleComp.support_lowerWith_subset _ _ _ hy)).2 }

/-- In the word-port UC model over `(multiHComIdealNetPort n, multiHComRealNetPort n)`,
`multiHComSimWord n cap` is uniform strict PPT for every fixed `n ≥ 1` whenever `cap` is computable
in polynomial time from unary `κ` to binary `encNat`. -/
theorem multiHComSimWord_isPPT (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    (multiHComSimWord n cap).IsPPT (multiHComIdealNetPort n) (multiHComRealNetPort n) :=
  ⟨multiHComSimWordCert n hcap⟩

/-- Composing `multiHComSimWord n cap` with any `SteadyAdversaryAdmissible` real-world adversary `A`
yields a uniform strict-PPT ideal-world adversary `compSim (multiHComSimWord n cap) A` over
`multiHComIdealNetPort n` and `control` (#5293), for every fixed `n ≥ 1` whenever `cap` is
computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem isPPT_compSim_multiHComSimWord (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) {Q R : Type} {control : WordPort Q R}
    {A : ExecAdversary n (MultiHComInput n) (MultiHComOutput n)
      (MultiHComCompNetQ n) MultiHComCompNetR Q R}
    (hA : SteadyAdversaryAdmissible (multiHComRealNetPort n) control A) :
    (compSim (multiHComSimWord n cap) A).IsPPT (multiHComIdealNetPort n) control := by
  obtain ⟨⟨a, hsteady⟩, budget, hbudget, hsends⟩ := hA
  have hK : ComputableInPolyTime (fun p : PPTParam n => simGrowthFactor n p.secParam)
      (encPPTParam n) encUnary := by
    realize_ppt [simGrowthFactor]
  refine a.isPPT_comp_of_steady (multiHComSimWordCert n hcap) hsteady budget hbudget
    (fun p req s => hsends p req.2 s) (fun p => simGrowthFactor n p.secParam) hK
    fun p q s y hy => ?_
  have hy' := ProbOracleComp.support_lowerWith_subset _ _ _ hy
  obtain ⟨hr, hg⟩ := bounds_handleSimWord p.secParam (cap p.secParam) p.corrupted q s y hy'
  have hlin := simGrowth_ge_linear n p.secParam ((multiHComRealNetPort n).query q).length
  refine ⟨?_, hg⟩
  dsimp only [WordInterface.net]
  omega

private theorem fMultiHComWord_stepInput_bounds {n : ℕ} [NeZero n] {cap : ℕ → ℕ}
    (fCert : (fMultiHComWord n cap).PPTCertificate (multiHComPartyPort n) (multiHComBackPort n))
    (s : MultiHComWordState) (i : Fin n) (x : MultiHComInput n) :
    ((multiHComPartyPort n).reply (s.stepInput i x).1).length ≤
        2 * ((multiHComPartyPort n).query (i, x)).length + 4 ∧
      (fCert.stateCodec.enc (s.stepInput i x).2).length ≤
        (fCert.stateCodec.enc s).length + fCert.growth ((multiHComPartyPort n).query (i, x)) := by
  refine ⟨?_, ?_⟩
  · have h1 := congrArg Prod.fst (s.stepInput_toMultiHComState i x)
    dsimp only [Prod.map_fst, id_eq] at h1
    rw [h1]
    exact length_reply_multiHComPartyPort_le i x (s.toMultiHComState n)
  · have hp := fCert.preserve_onInput ((multiHComPartyPort n).query (i, x)) s (s.stepInput i x)
    simp only [(multiHComPartyPort n).queryDecoder.decode_enc, fMultiHComWord, StateT.run,
      ProbComp.eval_pure] at hp
    exact hp ((PMF.mem_support_pure_iff _ _).mpr rfl)

private theorem fMultiHComWord_stepBackdoor_bounds {n : ℕ} [NeZero n] {cap : ℕ → ℕ}
    (fCert : (fMultiHComWord n cap).PPTCertificate (multiHComPartyPort n) (multiHComBackPort n))
    (s : MultiHComWordState) (bq : MultiHComBackdoor n) :
    ((multiHComBackPort n).reply (s.stepBackdoor bq).1).length ≤
        2 * ((multiHComBackPort n).query bq).length + 4 ∧
      (fCert.stateCodec.enc (s.stepBackdoor bq).2).length ≤
        (fCert.stateCodec.enc s).length + fCert.growth ((multiHComBackPort n).query bq) := by
  refine ⟨?_, ?_⟩
  · have h1 := congrArg Prod.fst (s.stepBackdoor_toMultiHComState bq)
    dsimp only [Prod.map_fst, id_eq] at h1
    rw [h1]
    exact length_reply_multiHComBackPort_le bq (s.toMultiHComState n)
  · have hp := fCert.preserve_onBackdoor ((multiHComBackPort n).query bq) s (s.stepBackdoor bq)
    simp only [(multiHComBackPort n).queryDecoder.decode_enc, fMultiHComWord, StateT.run,
      ProbComp.eval_pure] at hp
    exact hp ((PMF.mem_support_pure_iff _ _).mpr rfl)

private theorem routed_fMultiHComWord_step_bounds {n : ℕ} [NeZero n] {cap : ℕ → ℕ}
    (fCert : (fMultiHComWord n cap).PPTCertificate (multiHComPartyPort n) (multiHComBackPort n))
    {cG dG B : ℕ} (hG : ∀ req, fCert.growth req ≤ cG * (req.length + 1) ^ dG)
    (p : PPTParam n) (q : (Fin n × MultiHComInput n) ⊕ IdealQ n) (s : MultiHComWordState)
    (y : protocolSpec n (MultiHComInput n) (MultiHComOutput n) (IdealQ n) (IdealR n) q ×
      MultiHComWordState)
    (hB : ((WordInterface.protocol (multiHComPartyPort n) (multiHComIdealNetPort n)).request
        q).length + 1 ≤ B)
    (hy : y ∈ OracleComp.support (ProbOracleComp.lowerWith WordInterface.empty p.replyBound
      (((UC.routeCorrupt p.corrupted
        ((fMultiHComWord n cap).toProtocol p.secParam p.corrupted)).handle q).run s))) :
    let iJ := WordInterface.protocol (multiHComPartyPort n) (multiHComIdealNetPort n)
    let K := cG * B ^ dG + 6
    (iJ.reply q y.1).length ≤ (fCert.stateCodec.enc s).length + K * ((iJ.request q).length + 1) ∧
      (fCert.stateCodec.enc y.2).length ≤
        (fCert.stateCodec.enc s).length + K * ((iJ.request q).length + 1) := by
  intro iJ K
  change (iJ.request q).length + 1 ≤ B at hB
  have hy' := ProbOracleComp.support_lowerWith_subset _ _ _ hy
  have hK6 : 6 * ((iJ.request q).length + 1) ≤ K * ((iJ.request q).length + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_add_left 6 _)
  have hKG : ∀ req : List Bool, req.length + 1 ≤ B →
      fCert.growth req ≤ K * ((iJ.request q).length + 1) := fun req hreq =>
    (hG req).trans ((Nat.mul_le_mul_left cG (Nat.pow_le_pow_left hreq dG)).trans
      ((Nat.le_add_right _ 6).trans (Nat.le_mul_of_pos_right K (Nat.succ_pos _))))
  have hstep : ∀ {i x}
      (r : protocolSpec n (MultiHComInput n) (MultiHComOutput n) (IdealQ n) (IdealR n) q),
      (iJ.reply q r).length ≤ ((multiHComPartyPort n).reply (s.stepInput i x).1).length + 1 →
      ((multiHComPartyPort n).query (i, x)).length ≤ (iJ.request q).length →
      (iJ.reply q r).length ≤ (fCert.stateCodec.enc s).length + K * ((iJ.request q).length + 1) ∧
        (fCert.stateCodec.enc (s.stepInput i x).2).length ≤
          (fCert.stateCodec.enc s).length + K * ((iJ.request q).length + 1) := by
    intro i x r hr1 hq1
    obtain ⟨hr, hs⟩ := fMultiHComWord_stepInput_bounds fCert s i x
    have hg := hKG ((multiHComPartyPort n).query (i, x)) (by omega)
    exact ⟨by omega, by omega⟩
  rcases q with ⟨i, x⟩ | (⟨i, x⟩ | bq)
  · by_cases hi : i ∈ p.corrupted
    · simp only [UC.routeCorrupt, hi, ↓reduceIte] at hy'
      obtain rfl : y = (none, s) := OracleComp.eq_of_mem_supportWith_pure hy'
      exact ⟨Nat.zero_le _, Nat.le_add_right _ _⟩
    · simp only [UC.routeCorrupt, hi, ↓reduceIte, IdealFunctionality.toProtocol, fMultiHComWord,
        StateT.run, ProbOracleComp.sample_pure] at hy'
      obtain rfl : y = s.stepInput i x := OracleComp.eq_of_mem_supportWith_pure hy'
      exact hstep (s.stepInput i x).1 (Nat.le_succ _) le_rfl
  · by_cases hi : i ∈ p.corrupted
    · simp only [UC.routeCorrupt, routeNet, hi, ↓reduceIte, IdealFunctionality.toProtocol,
        fMultiHComWord, StateT.run, ProbOracleComp.sample_pure] at hy'
      obtain rfl : y = (.inl (s.stepInput i x).1, (s.stepInput i x).2) :=
        OracleComp.eq_of_mem_supportWith_pure hy'
      exact hstep (.inl (s.stepInput i x).1) le_rfl (Nat.le_succ _)
    · simp only [UC.routeCorrupt, routeNet, hi, ↓reduceIte] at hy'
      obtain rfl : y = (.inl none, s) := OracleComp.eq_of_mem_supportWith_pure hy'
      have hrl : (iJ.reply (.inr (.inl (i, x))) (.inl none)).length = 1 := rfl
      dsimp only
      exact ⟨by omega, Nat.le_add_right _ _⟩
  · have hreq : (iJ.request (.inr (.inr bq))).length =
        ((multiHComBackPort n).query bq).length + 1 := rfl
    simp only [UC.routeCorrupt, routeNet, IdealFunctionality.toProtocol, fMultiHComWord, StateT.run,
      ProbOracleComp.sample_pure] at hy'
    obtain rfl : y = (.inr (s.stepBackdoor bq).1, (s.stepBackdoor bq).2) :=
      OracleComp.eq_of_mem_supportWith_pure hy'
    obtain ⟨hr, hs⟩ := fMultiHComWord_stepBackdoor_bounds fCert s bq
    have hg := hKG ((multiHComBackPort n).query bq) (by omega)
    have hrl : (iJ.reply (.inr (.inr bq)) (.inr (s.stepBackdoor bq).1)).length =
        ((multiHComBackPort n).reply (s.stepBackdoor bq).1).length + 1 := rfl
    dsimp only
    exact ⟨by omega, by omega⟩

/-- The composed ideal-world execution machine
`execMachine (fMultiHComWord n cap).toProtocol (multiHComSimWord n cap)` is a uniform strict-PPT
machine family over `WordInterface.empty` and
`WordInterface.exec (multiHComPartyPort n) (multiHComRealNetPort n)`, for every fixed `n ≥ 1`
whenever `cap` is computable in polynomial time from unary `κ` to binary `encNat`. -/
theorem isPPTFamily_execMachine_multiHComSimWord (n : ℕ) [NeZero n] {cap : ℕ → ℕ}
    (hcap : ComputableInPolyTime cap encUnary encNat) :
    Machine.IsPPTFamily
      (execMachine (fMultiHComWord n cap).toProtocol (multiHComSimWord n cap))
      WordInterface.empty
      (WordInterface.exec (multiHComPartyPort n) (multiHComRealNetPort n)) := by
  obtain ⟨fCert⟩ := fMultiHComWord_isPPT n hcap
  obtain ⟨cG, dG, hG⟩ := fCert.growth_poly.exists_le
  let pPort := multiHComPartyPort n
  let rPort := multiHComRealNetPort n
  let a := (multiHComSimWordCert n hcap).liftAdversary pPort
  let d := fCert.toProtocol.routeCorrupt (WordPort.computable_partyIndex (multiHComIn n))
  let budget (_ : PPTParam n) (w : List Bool) : ℕ :=
    (pPort.query (pPort.queryDecoder.decode w)).length +
      8 * (rPort.query (rPort.queryDecoder.decode w)).length + 33
  let K (p : PPTParam n) (w : List Bool) : ℕ := cG * (budget p w) ^ dG + 6
  have hbudget : ComputableInPolyTime (fun x : PPTParam n × List Bool => budget x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary := by
    have hp := pPort.queryDecoder.computableInPolyTime.encoding_comp
    have hr := rPort.queryDecoder.computableInPolyTime.encoding_comp
    dsimp only [budget]
    realize_ppt
  have hK : ComputableInPolyTime (fun x : PPTParam n × List Bool => K x.1 x.2)
      (encProd (encPPTParam n) encBits) encUnary := by
    have _hpd := (ComputableInPolyTime.unary_pow dG).comp hbudget
    dsimp only [K]
    realize_ppt
  refine a.isPPT_comp_of_steady_budget d (fun _ _ _ => le_rfl) budget K hbudget hK
    (fun p req s => ?_) (fun p _ q s y hB hy =>
      routed_fMultiHComWord_step_bounds fCert hG p q s y hB hy)
  rcases req with ⟨⟨⟨⟩⟩ | ⟨⟨⟩⟩, w⟩
  · dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net, liftAdversary,
      Machine.liftRight, StateT.run_lift]
    refine ((OracleComp.IsCostBounded.query
      (cost := (WordInterface.protocol pPort (multiHComIdealNetPort n)).requestCost)
      (Sum.inr (Sum.inl (pPort.queryDecoder.decode w)))).bind fun _ => .pure _ 0).mono ?_
    simp only [WordInterface.requestCost, WordInterface.protocol, WordInterface.sum,
      WordInterface.net, Sum.elim_inr, Sum.elim_inl, add_zero, budget]
    omega
  · dsimp only [WordInterface.exec, WordInterface.sum, WordInterface.net, liftAdversary,
      Machine.liftRight, multiHComSimWord, StateT.run]
    refine (isCostBounded_liftRightProgram (WordInterface.net pPort)
      (WordInterface.net (multiHComIdealNetPort n))
      (isCostBounded_handleSimWord p.secParam (cap p.secParam) p.corrupted
        (rPort.queryDecoder.decode w) s)).mono ?_
    dsimp only [budget, rPort]
    omega

/-! ### Checked boundary and non-vacuity witnesses -/

/- Boundary `n = 0`: `eval_exec_fMultiHComWord_multiHComSimWord_eq` holds without `[NeZero n]`. -/
private example
    (Z : Environment 0 (MultiHComInput 0) (MultiHComOutput 0)
      (MultiHComRealQ 0) (MultiHComRealR 0)) :
    (exec (fMultiHComWord 0 fun _ => 0).toProtocol (multiHComSimWord 0 fun _ => 0) ∅ Z 0 []).eval =
      (exec (fMultiHCom 0 fun _ => 0).toProtocol (multiHComSim 0 fun _ => 0) ∅ Z 0 []).eval :=
  eval_exec_fMultiHComWord_multiHComSimWord_eq 0 _ ∅ Z 0 []

/- Boundaries `n = 1` and `n = 3`: all three strict-PPT certificates instantiate on
`cap := fun κ => κ` (and `dummyAdversary` for `compSim`). -/
private example :
    (multiHComSimWord 1 fun κ => κ).IsPPT (multiHComIdealNetPort 1) (multiHComRealNetPort 1) ∧
      (compSim (multiHComSimWord 3 fun κ => κ)
        (dummyAdversary 3 (MultiHComRealQ 3) (MultiHComRealR 3))).IsPPT
        (multiHComIdealNetPort 3) (multiHComRealNetPort 3) ∧
      Machine.IsPPTFamily
        (execMachine (fMultiHComWord 3 fun κ => κ).toProtocol (multiHComSimWord 3 fun κ => κ))
        WordInterface.empty
        (WordInterface.exec (multiHComPartyPort 3) (multiHComRealNetPort 3)) :=
  ⟨multiHComSimWord_isPPT 1 ComputableInPolyTime.unary_to_binary,
    isPPT_compSim_multiHComSimWord 3 ComputableInPolyTime.unary_to_binary
      (steadyAdversaryAdmissible_dummy 3 (multiHComRealNetPort 3)),
    isPPTFamily_execMachine_multiHComSimWord 3 ComputableInPolyTime.unary_to_binary⟩

end Cslib.Crypto.Protocols.UC

end
