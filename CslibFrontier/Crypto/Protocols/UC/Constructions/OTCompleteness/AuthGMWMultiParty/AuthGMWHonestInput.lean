/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonestFrame
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWHonestSync
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSyncExec

/-!
# Honest Three-Party Initialization and Input Phases for `authGMWProtocol 3 cap`

Proves the CPS correctness lemmas for `envHonestInit` and `envHonestInput` (for any wire
`w < cap κ`, owner `o : Fin 3`, and input bit `b : Bool`).

## Main results

* `Cslib.Crypto.Protocols.UC.runs_envHonestInit`: zero-slot initialization establishes `HonestBase`
  and `WireFresh w` for every wire `w`.
* `Cslib.Crypto.Protocols.UC.runs_envHonestInput`: honest input phase produces a ready additive
  sharing of `b` on wire `w` while preserving all other wires via `WireFrame w`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

section Phases

variable {cap : ℕ → ℕ} {κ : ℕ}

/-- A `MulSlot` whose non-`req` fields are all initial. -/
private def MulIdle (sl : MulSlot) : Prop :=
  sl.shares = none ∧ sl.outCommitted = (fun _ => false) ∧
    sl.delivered = (fun _ => false) ∧ sl.aborted = (fun _ => false)

/-- Every `i : Fin 3` belongs to `{peerB3 o, peerA3 o, o}`. -/
private theorem fin3_mem_oAB (o i : Fin 3) :
    i ∈ ({peerB3 o, peerA3 o, o} : Finset (Fin 3)) := by
  fin_cases o <;> fin_cases i <;> decide

/-- `WireFrame w` for a session-`0` bit update at a wire-`w` slot. -/
private theorem wf_mhBit {w : ℕ} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (i : Fin 3) {sl : AuthGMWMultiSlot 3} (hsl : sl.inBounds κ) (b : Bool) :
    WireFrame w st st sub (Function.update sub 0 (mhUpdBank (mhSt sub) i fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ w sl) (some b) })) :=
  WireFrame.of_parts (fun h => h.mhUpd i _ (fun _ => rfl) (fun _ => rfl))
    (fun j => PartyOnlyWire.refl w (st.party j)) rfl
    (fun e _ => by rw [pairSt_update_zero])
    (fun j w' sl' hw' hsl' => by
      rw [mhSt_update_zero]
      by_cases hj : j = i
      · subst hj
        rw [mhUpdBank_self]
        exact Function.update_of_ne (mpGMWMultiSlot_ne_of hsl' hsl (.inl hw')) _ _
      · rw [mhUpdBank_ne _ hj])
    (fun e _ _ _ _ _ => by rw [pairSt_update_zero])
    (fun e _ _ _ _ _ => by rw [pairSt_update_zero])
    (fun e _ _ _ _ => by rw [pairSt_update_zero])

/-- `WireFrame w` for a single-edge `setMul` at a wire-`w` session ID. -/
private theorem wf_setMul {w : ℕ} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (e : Fin (pairCount 3)) {m : AuthGMWMulId} (hm : m.inBounds κ) (sl : MulSlot) :
    WireFrame w st st sub
      (Function.update sub e.succ ((sub e.succ).setMul (mpGMWMulId κ w m) sl)) :=
  WireFrame.of_parts (fun h => h.setMul e _ sl) (fun j => PartyOnlyWire.refl w (st.party j)) rfl
    (fun e' r => by
      by_cases he : e' = e
      · subst he
        simp [HComMulState.setMul]
      · simp [he])
    (fun _ _ _ _ _ => by rw [mhSt_update_succ])
    (fun e' r _ _ _ _ => by
      by_cases he : e' = e
      · subst he
        simp [HComMulState.setMul]
      · simp [he])
    (fun e' r _ _ _ _ => by
      by_cases he : e' = e
      · subst he
        simp [HComMulState.setMul]
      · simp [he])
    (fun e' w' m' hw' hm' => by
      by_cases he : e' = e
      · subst he
        rw [pairSt_update_succ, Function.update_self]
        exact Function.update_of_ne (mpGMWMulId_ne_of hm' hm (.inl hw')) _ _
      · rw [pairSt_update_succ, Function.update_of_ne he])

/-- `WireFrame w` for a single-edge `hmUpdBank` that preserves `cap`, `aborted`, and `bits`. -/
private theorem wf_hmMeta {w : ℕ} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (e : Fin (pairCount 3)) (r : Fin 2) (f : HComState → HComState)
    (hc : ∀ bk, (f bk).cap = bk.cap) (ha : ∀ bk, (f bk).aborted = bk.aborted)
    (hb : ∀ bk, (f bk).bits = bk.bits) :
    WireFrame w st st sub (Function.update sub e.succ (hmUpdBank (pairSt sub e) r f)) := by
  have hbits : ∀ e' r', ((pairSt (Function.update sub e.succ (hmUpdBank (pairSt sub e) r f))
      e').hcomAnd.hcom.bank r').bits = ((pairSt sub e').hcomAnd.hcom.bank r').bits :=
    fun e' r' => by
      by_cases he : e' = e
      · subst he
        rw [pairSt_update_succ, Function.update_self]
        by_cases hr : r' = r
        · subst hr
          rw [hmUpdBank_self, hb]
        · rw [hmUpdBank_ne _ hr]
      · rw [pairSt_update_succ, Function.update_of_ne he]
  refine WireFrame.of_parts (fun h => h.hmUpd e r f hc ha)
    (fun j => PartyOnlyWire.refl w (st.party j)) rfl
    (fun e' r' => congrFun (hbits e' r') _) (fun _ _ _ _ _ => by rw [mhSt_update_succ])
    (fun e' r' _ _ _ _ => congrFun (hbits e' r') _)
    (fun e' r' _ _ _ _ => by
      by_cases he : e' = e
      · subst he
        simp [hmUpdBank]
      · simp [he])
    (fun e' _ _ _ _ => by
      by_cases he : e' = e
      · subst he
        simp [hmUpdBank]
      · simp [he])

private theorem updPeers_bit_ne (sub : AuthGMWSubState 3 cap κ ∅) (i : Fin 3)
    (slot : ℕ) (b : Bool) (e : Fin (pairCount 3)) (r' : Fin 2) {id : ℕ} (hne : id ≠ slot) :
    ((pairSt (updPeers sub i fun _ hm r => hmUpdBank hm r fun bk =>
      { bk with bits := Function.update bk.bits slot (some b) }) e).hcomAnd.hcom.bank r').bits id =
      ((pairSt sub e).hcomAnd.hcom.bank r').bits id := by
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmUpdBank hm r fun bk =>
    { bk with bits := Function.update bk.bits slot (some b) }
  change ((pairSt (updPeers sub i f) e).hcomAnd.hcom.bank r').bits id = _
  rcases pairSt_updPeers_cases sub i f e with ⟨j, _, _, hv⟩ | hv
  · rw [hv]
    by_cases hr : r' = pairRoleOf i j
    · subst hr
      rw [hmUpdBank_self]
      exact Function.update_of_ne hne _ _
    · rw [hmUpdBank_ne _ hr]
  · rw [hv]

private theorem updPeers_bit_opened (sub : AuthGMWSubState 3 cap κ ∅) (i : Fin 3)
    (slot : ℕ) (b : Bool) (e : Fin (pairCount 3)) (r' : Fin 2) :
    ((pairSt (updPeers sub i fun _ hm r => hmUpdBank hm r fun bk =>
      { bk with bits := Function.update bk.bits slot (some b) }) e).hcomAnd.hcom.bank r').opened =
      ((pairSt sub e).hcomAnd.hcom.bank r').opened := by
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmUpdBank hm r fun bk =>
    { bk with bits := Function.update bk.bits slot (some b) }
  change ((pairSt (updPeers sub i f) e).hcomAnd.hcom.bank r').opened = _
  rcases pairSt_updPeers_cases sub i f e with ⟨k, _, _, hv⟩ | hv
  · rw [hv]
    by_cases hr : r' = pairRoleOf i k
    · subst hr
      rw [hmUpdBank_self]
    · rw [hmUpdBank_ne _ hr]
  · rw [hv]

private theorem updPeers_bit_mulSlots (sub : AuthGMWSubState 3 cap κ ∅) (i : Fin 3)
    (slot : ℕ) (b : Bool) (e : Fin (pairCount 3)) :
    (pairSt (updPeers sub i fun _ hm r => hmUpdBank hm r fun bk =>
      { bk with bits := Function.update bk.bits slot (some b) }) e).mulSlots =
      (pairSt sub e).mulSlots := by
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmUpdBank hm r fun bk =>
    { bk with bits := Function.update bk.bits slot (some b) }
  change (pairSt (updPeers sub i f) e).mulSlots = _
  rcases pairSt_updPeers_cases sub i f e with ⟨_, _, _, hv⟩ | hv <;> rw [hv]
  rfl

/-- `WireFrame w` for `updPeers` committing a single wire-`w` pairwise bit `sl`. -/
private theorem wf_updPeers_bit {w : ℕ} {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (i : Fin 3) {sl : AuthGMWPairSlot} (hsl : sl.inBounds κ)
    (b : Bool) :
    WireFrame w st st sub (updPeers sub i fun _ hm r => hmUpdBank hm r fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWPairSlot κ w sl) (some b) }) := by
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmUpdBank hm r fun bk =>
    { bk with bits := Function.update bk.bits (mpGMWPairSlot κ w sl) (some b) }
  have hbits : ∀ e r' id, id ≠ mpGMWPairSlot κ w sl →
      ((pairSt (updPeers sub i f) e).hcomAnd.hcom.bank r').bits id =
        ((pairSt sub e).hcomAnd.hcom.bank r').bits id := fun e r' id hne => by
    rcases pairSt_updPeers_cases sub i f e with ⟨j, _, _, hv⟩ | hv
    · rw [hv]
      by_cases hr : r' = pairRoleOf i j
      · subst hr
        rw [hmUpdBank_self]
        exact Function.update_of_ne hne _ _
      · rw [hmUpdBank_ne _ hr]
    · rw [hv]
  refine WireFrame.of_parts
    (fun h => h.updPeers i f (fun _ hm r r' => hmUpdBank_cap hm r r' _ fun _ => rfl)
      (fun _ hm r r' => hmUpdBank_aborted hm r r' _ fun _ => rfl) (fun _ _ _ => rfl))
    (fun j => PartyOnlyWire.refl w (st.party j)) rfl
    (fun e r' => hbits e r' _ (mpGMWPairSlot_ne_zero κ w sl).symm)
    (fun _ _ _ _ _ => by rw [mhSt_updPeers])
    (fun e r' w' sl' hw' hsl' => hbits e r' _ (mpGMWPairSlot_ne_of hsl' hsl (.inl hw')))
    (fun e _ _ _ _ _ => by
      rcases pairSt_updPeers_cases sub i f e with ⟨_, _, _, hv⟩ | hv <;> rw [hv]
      rfl)
    (fun e _ _ _ _ => by
      rcases pairSt_updPeers_cases sub i f e with ⟨_, _, _, hv⟩ | hv <;> rw [hv]
      rfl)

/-! ### Initialization phase (`envHonestInit`) -/

private structure InitAcc (S : Finset (Fin 3)) (st : AuthGMWHybridState 3)
    (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  wf : AuthGMWSubWF cap κ ∅ sub
  ab : ∀ i, (st.party i).aborted = false
  zc : ∀ i, (st.party i).zeroCommitted = decide (i ∈ S)
  zs : ∀ i j, i ≠ j →
    ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).bits mpGMWPairZero =
      if i ∈ S then some false else none
  fresh : ∀ w, WireFresh w st sub

private theorem step_initZero {S : Finset (Fin 3)} (i : Fin 3) (hi : i ∉ S)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅} (h : InitAcc S st sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', InitAcc (insert i S) st' sub' → AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvN (.initZero i) >>= fun _ => k) P := by
  have hz : ∀ j (hne : i ≠ j),
      ((sub (findPair i j hne).succ).hcomAnd.hcom.bank (pairRoleOf i j)).bits mpGMWPairZero =
        none := fun j hne => by
    simp only [sub_succ_hcomAnd, findPair_eq_edge3, h.zs i j hne, hi, ↓reduceIte]
  refine AuthGMWRunsUnit.step_pure (closeEval_initZero i h.wf (Finset.notMem_empty i)
    (by simp [h.zc i, hi]) (hz _ (ne_peerA3 i)) (hz _ (ne_peerB3 i))) (hk _ _ ?_)
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmUpdBank hm r fun bk =>
    { bk with bits := Function.update bk.bits mpGMWPairZero (some false) }
  change InitAcc (insert i S) _ (updPeers sub i f)
  have hwf' := h.wf.updPeers i f (fun _ hm r r' => hmUpdBank_cap hm r r' _ fun _ => rfl)
    (fun _ hm r r' => hmUpdBank_aborted hm r r' _ fun _ => rfl) (fun _ _ _ => rfl)
  have hparty : ∀ {α : Type} (g : AuthGMWPartyState 3 → α),
      g { st.party i with zeroCommitted := true } = g (st.party i) →
      ∀ j, g ((st.updParty i { st.party i with zeroCommitted := true }).party j) =
        g (st.party j) := fun g hg j => by
    by_cases hj : j = i
    · subst hj
      simpa [AuthGMWHybridState.updParty] using hg
    · simp [AuthGMWHybridState.updParty, hj]
  refine ⟨hwf', fun j => (hparty _ rfl j).trans (h.ab j),
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, h.zc],
    fun j k hjk => ?_, fun w => ?_⟩
  · by_cases hj : j = i
    · subst hj
      rw [pairSt_updPeers_self sub hjk f, hmUpdBank_self]
      simp
    · rw [pairSt_updPeers_proj_other (fun hm r => hm.hcomAnd.hcom.bank r) sub hj hjk f
        (fun _ hm _ _ hr => hmUpdBank_ne hm hr _), h.zs j k hjk]
      simp [hj]
  · have hf := h.fresh w
    refine ⟨fun j => (hparty (·.wireCmd w) rfl j).trans (hf.wireCmd j),
      fun j => (hparty (·.started w) rfl j).trans (hf.started j),
      fun j => (hparty (·.shareCommitted w) rfl j).trans (hf.shareCommitted j),
      fun j => (hparty (·.ready w) rfl j).trans (hf.ready j),
      fun j => (hparty (·.opened w) rfl j).trans (hf.opened j),
      fun j r => (hparty (·.openVote (w, r)) rfl j).trans (hf.openVote j r),
      fun j r => (hparty (·.openStarted (w, r)) rfl j).trans (hf.openStarted j r),
      fun j r => (hparty (·.openSent (w, r)) rfl j).trans (hf.openSent j r),
      fun j t => (hparty (·.sacStarted (w, t)) rfl j).trans (hf.sacStarted j t),
      fun j t => (hparty (·.sacProdCommitted (w, t)) rfl j).trans (hf.sacProdCommitted j t),
      fun j t => (hparty (·.sacCoinCommitted (w, t)) rfl j).trans (hf.sacCoinCommitted j t),
      fun j t => (hparty (·.sacCoinOpened (w, t)) rfl j).trans (hf.sacCoinOpened j t),
      fun j t => (hparty (·.sacDOpened (w, t)) rfl j).trans (hf.sacDOpened j t),
      fun j t => (hparty (·.sacVOpened (w, t)) rfl j).trans (hf.sacVOpened j t),
      fun j t => (hparty (·.sacVerified (w, t)) rfl j).trans (hf.sacVerified j t),
      fun j sk hs => (hparty (·.syncMaskCommitted sk) rfl j).trans (hf.syncMask j sk hs),
      fun j sk hs => (hparty (·.syncVerified sk) rfl j).trans (hf.syncVer j sk hs),
      hf.pubCh, hf.pubResp,
      fun j sl hsl => by simpa only [mhSt_updPeers] using hf.mhBits j sl hsl,
      fun e r' sl hsl => ?_, fun e r' sl hsl => ?_, fun e m hm => ?_⟩
    · exact (updPeers_bit_ne sub i mpGMWPairZero false e r'
        (mpGMWPairSlot_ne_zero κ w sl)).trans (hf.pBits e r' sl hsl)
    · rcases pairSt_updPeers_cases sub i f e with ⟨_, _, _, hv⟩ | hv <;> rw [hv] <;>
        exact hf.pAnd e r' sl hsl
    · rcases pairSt_updPeers_cases sub i f e with ⟨_, _, _, hv⟩ | hv <;> rw [hv] <;>
        exact hf.pMul e m hm

/-- Honest initialization commits `false` at every pairwise zero slot and leaves all wires fresh. -/
theorem runs_envHonestInit :
    AuthGMWRunsUnit cap κ ∅ {} (honestSub0 cap κ) envHonestInit fun st sub =>
      HonestBase st sub ∧ ∀ w, WireFresh w st sub := by
  have h0 : InitAcc ∅ {} (honestSub0 cap κ) :=
    ⟨authGMWSubWF_init cap κ ∅, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl,
      fun _ => ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  unfold envHonestInit
  refine step_initZero 0 (by decide) h0 fun _ _ h1 => ?_
  refine step_initZero 1 (by decide) h1 fun _ _ h2 => ?_
  refine step_initZero 2 (by decide) h2 fun _ _ h3 => ?_
  exact AuthGMWRunsUnit.pure ⟨⟨h3.wf, h3.ab, fun i => by simp [h3.zc i, fin3_mem_210 i],
    forall_edge_role_of_peers fun i j hij => by simpa [fin3_mem_210 i] using h3.zs i j hij⟩,
    h3.fresh⟩

/-! ### Input phase (`envHonestInput`) -/

private structure InCmdAcc (w : ℕ) (o : Fin 3) (b : Bool) (S : Finset (Fin 3))
    (st0 st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  cmd : ∀ i, (st.party i).wireCmd w = if i ∈ S then some (.input o) else none
  ival : o ∈ S → (st.party o).inputVal w = some b
  flags : ∀ i, (st.party i).started w = false ∧ (st.party i).shareCommitted w = false ∧
    (st.party i).ready w = false
  sync : SyncFresh w (fun _ => True) st sub
  frame : WireFrame w st0 st sub sub

private theorem step_commitInput {w : ℕ} {o : Fin 3} {b : Bool} (hw : w < cap κ)
    {S : Finset (Fin 3)} (i : Fin 3) (hi : i ∉ S) (v : Bool) (hv : i = o → v = b)
    {st0 st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (h : InCmdAcc w o b S st0 st sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st', InCmdAcc w o b (insert i S) st0 st' sub →
      AuthGMWRunsUnit cap κ ∅ st' sub k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvP i (.commitInput w o v) >>= fun _ => k) P := by
  have hnone : (st.party i).wireCmd w = none := by simpa [hi] using h.cmd i
  let p' : AuthGMWPartyState 3 := { st.party i with
    wireCmd := Function.update (st.party i).wireCmd w (some (.input o))
    inputVal := if i = o then Function.update (st.party i).inputVal w (some v)
      else (st.party i).inputVal }
  have hstep : Machine.closeEval (((AuthGMWR3 cap κ ∅).handle
      (.inl (i, .commitInput w o v))).run (authGMWMkSt st sub)) =
      PMF.pure (none, authGMWMkSt (st.updParty i p') sub) := by
    refine (closeEval_authGMWEnvP_honest (Finset.notMem_empty i) _ st sub).trans ?_
    simp [AuthGMWPartyState.onInput, hw, hnone, p']
  refine AuthGMWRunsUnit.step_pure hstep (hk _ ?_)
  have hp : PartyOnlyWire w (st.party i) p' := by simp +contextual [PartyOnlyWire, p']
  refine ⟨fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, p', h.cmd],
    fun ho => ?_,
    fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, p', h.flags],
    h.sync.of_eq (fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, p'])
      (fun j => by by_cases hj : j = i <;> simp [AuthGMWHybridState.updParty, hj, p']) rfl
      (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl),
    h.frame.trans (WireFrame.updParty i hp)⟩
  by_cases hio : i = o
  · subst hio
    simp [AuthGMWHybridState.updParty, p', hv rfl]
  · have hmem : o ∈ S := (Finset.mem_insert.mp ho).resolve_left (Ne.symm hio)
    simp [AuthGMWHybridState.updParty, Ne.symm hio, h.ival hmem]

private structure InStartAcc (w : ℕ) (o : Fin 3) (b : Bool) (S : Finset (Fin 3))
    (st0 st : AuthGMWHybridState 3) (sub0 sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  base : HonestBase st sub
  cmd : ∀ i, (st.party i).wireCmd w = some (.input o)
  ival : (st.party o).inputVal w = some b
  started : ∀ i, (st.party i).started w = decide (i = o ∨ i ∈ S)
  flags : ∀ i, (st.party i).shareCommitted w = false ∧ (st.party i).ready w = false
  mhSh : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ w .share) = none
  pBits : ∀ e r, ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w .share) = none ∧
    ((pairSt sub e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w .inShare) = none
  reqO : ∀ j, j ≠ o → ((pairSt sub (edge3 o j)).mulSlots (mpGMWMulId κ w .input)).req
    (pairRoleOf o j) = some (mpGMWSpecIn κ w)
  reqP : ∀ j, j ≠ o → ((pairSt sub (edge3 o j)).mulSlots (mpGMWMulId κ w .input)).req
    (pairRoleOf j o) = if j ∈ S then some (mpGMWSpecIn κ w) else none
  pMeta : ∀ j, j ≠ o → MulIdle ((pairSt sub (edge3 o j)).mulSlots (mpGMWMulId κ w .input))
  sync : SyncFresh w (fun _ => True) st sub
  frame : WireFrame w st0 st sub0 sub

private theorem wf_updPeers_inReq {w : ℕ} {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (o : Fin 3) :
    let mId := mpGMWMulId κ w .input
    let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) =>
      hm.setMul mId { hm.mulSlots mId with
        req := Function.update (hm.mulSlots mId).req r (some (mpGMWSpecIn κ w)) }
    WireFrame w st st sub (updPeers sub o f) := by
  intro mId f
  refine WireFrame.of_parts
    (fun h => h.updPeers o f (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl))
    (fun _ => PartyOnlyWire.refl w _) rfl
    (fun e _ => by
      rcases pairSt_updPeers_cases sub o f e with ⟨_, _, _, hv⟩ | hv <;> rw [hv]
      rfl)
    (fun _ _ _ _ _ => by rw [mhSt_updPeers])
    (fun e _ _ _ _ _ => by
      rcases pairSt_updPeers_cases sub o f e with ⟨_, _, _, hv⟩ | hv <;> rw [hv]
      rfl)
    (fun e _ _ _ _ _ => by
      rcases pairSt_updPeers_cases sub o f e with ⟨_, _, _, hv⟩ | hv <;> rw [hv]
      rfl)
    (fun e w' m hw' hm => by
      rcases pairSt_updPeers_cases sub o f e with ⟨_, _, _, hv⟩ | hv
      · rw [hv]
        exact Function.update_of_ne (mpGMWMulId_ne_of (m₂ := .input) hm trivial (.inl hw')) _ _
      · rw [hv])

private theorem edge3_eq_iff_of_ne {o j k : Fin 3} (hjo : j ≠ o) (hko : k ≠ o) :
    edge3 o k = edge3 j o ↔ k = j := by
  constructor
  · intro he
    rw [edge3_comm j o] at he
    rcases eq_peerA3_or_peerB3 hko.symm with rfl | rfl <;>
      rcases eq_peerA3_or_peerB3 hjo.symm with rfl | rfl
    · rfl
    · exact absurd he (edge3_peerA3_ne_peerB3 o)
    · exact absurd he.symm (edge3_peerA3_ne_peerB3 o)
    · rfl
  · rintro rfl
    exact edge3_comm o k

private theorem step_startIn_owner {w : ℕ} {o : Fin 3} {b : Bool} (hw : w < cap κ)
    {st0 st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hb : HonestBase st sub) (hf : WireFresh w st0 sub)
    (hc : InCmdAcc w o b {peerB3 o, peerA3 o, o} st0 st sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', InStartAcc w o b ∅ st0 st' sub sub' →
      AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvN (.startWire o w (.input o)) >>= fun _ => k) P := by
  have hcmd : ∀ i, (st.party i).wireCmd w = some (.input o) :=
    fun i => by simpa [fin3_mem_oAB o i] using hc.cmd i
  have hreq0 : ∀ j (hne : o ≠ j),
      ((sub (findPair o j hne).succ).mulSlots (mpGMWMulId κ w .input)).req (pairRoleOf o j) =
        none := fun j hne => by
    simp only [sub_succ_mulSlots, hf.pMul _ .input trivial]
  refine AuthGMWRunsUnit.step_pure (closeEval_startWire_input_owner o w hb.wf
    (Finset.notMem_empty o) hw (hb.aborted o) (hc.flags o).1 (hcmd o) (hb.zeroCommitted o)
    (hreq0 _ (ne_peerA3 o)) (hreq0 _ (ne_peerB3 o))) (hk _ _ ?_)
  let mId := mpGMWMulId κ w .input
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) =>
    hm.setMul mId { hm.mulSlots mId with
      req := Function.update (hm.mulSlots mId).req r (some (mpGMWSpecIn κ w)) }
  let p' := { st.party o with started := Function.update (st.party o).started w true }
  change InStartAcc w o b ∅ st0 (st.updParty o p') sub (updPeers sub o f)
  have hp : PartyOnlyWire w (st.party o) p' := by
    simp +contextual [PartyOnlyWire, p']
  have hfr1 := (WireFrame.updParty (sub := sub) o hp).trans
    (wf_updPeers_inReq (w := w) (st := st.updParty o p') (sub := sub) o)
  have hbk : ∀ e, (pairSt (updPeers sub o f) e).hcomAnd = (pairSt sub e).hcomAnd := fun e => by
    rcases pairSt_updPeers_cases sub o f e with ⟨_, _, _, hv⟩ | hv <;> rw [hv]
    rfl
  refine ⟨hfr1.base hb,
    fun j => by by_cases hj : j = o <;> simp [AuthGMWHybridState.updParty, hj, p', hcmd],
    by simp [AuthGMWHybridState.updParty, p', hc.ival (fin3_mem_oAB o o)],
    fun j => by by_cases hj : j = o <;> simp [AuthGMWHybridState.updParty, hj, p', (hc.flags j).1],
    fun j => by by_cases hj : j = o <;> simp [AuthGMWHybridState.updParty, hj, p', hc.flags],
    fun j => by simpa only [mhSt_updPeers] using hf.mhBits j .share trivial,
    fun e r => by
      rw [hbk e]
      exact ⟨hf.pBits e r .share trivial, hf.pBits e r .inShare trivial⟩,
    fun j hjo => by
      rw [pairSt_updPeers_self sub hjo.symm f]
      simp [f, HComMulState.setMul, mId],
    fun j hjo => by
      rw [pairSt_updPeers_self sub hjo.symm f]
      simp [f, HComMulState.setMul, mId, pairRoleOf_ne_swap hjo.symm, hf.pMul _ .input trivial],
    fun j hjo => by
      rw [pairSt_updPeers_self sub hjo.symm f]
      simp [f, HComMulState.setMul, mId, MulIdle, hf.pMul _ .input trivial],
    hc.sync.of_eq (fun j => by by_cases hj : j = o <;> simp [AuthGMWHybridState.updParty, hj, p'])
      (fun j => by by_cases hj : j = o <;> simp [AuthGMWHybridState.updParty, hj, p']) rfl
      (fun _ _ _ _ _ _ => by rw [mhSt_updPeers]) (fun e _ _ _ _ _ => by rw [hbk e]),
    hc.frame.trans hfr1⟩

private theorem step_startIn_peer {w : ℕ} {o : Fin 3} {b : Bool} (hw : w < cap κ)
    {S : Finset (Fin 3)} (j : Fin 3) (hjo : j ≠ o) (hj : j ∉ S)
    {st0 st : AuthGMWHybridState 3} {sub0 sub : AuthGMWSubState 3 cap κ ∅}
    (h : InStartAcc w o b S st0 st sub0 sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', InStartAcc w o b (insert j S) st0 st' sub0 sub' →
      AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvN (.startWire j w (.input o)) >>= fun _ => k) P := by
  have hreq : ((sub (findPair j o hjo).succ).mulSlots (mpGMWMulId κ w .input)).req
      (pairRoleOf j o) = none := by
    simp only [sub_succ_mulSlots, findPair_eq_edge3, edge3_comm j o, h.reqP j hjo, hj, ↓reduceIte]
  refine AuthGMWRunsUnit.step_pure (closeEval_startWire_input_peer j o hjo w h.base.wf
    (Finset.notMem_empty j) hw (h.base.aborted j) (by simp [h.started j, hjo, hj]) (h.cmd j)
    (h.base.zeroCommitted j) hreq) (hk _ _ ?_)
  let e := findPair j o hjo
  let sl := { (sub e.succ).mulSlots (mpGMWMulId κ w .input) with
    req := Function.update ((sub e.succ).mulSlots (mpGMWMulId κ w .input)).req
      (pairRoleOf j o) (some (mpGMWSpecIn κ w)) }
  have hp : PartyOnlyWire w (st.party j)
      { st.party j with started := Function.update (st.party j).started w true } := by
    simp +contextual [PartyOnlyWire]
  have hfr1 := (WireFrame.updParty (sub := sub) j hp).trans
    (wf_setMul (w := w) e (m := .input) trivial sl)
  have hbk : ∀ e', (pairSt (Function.update sub e.succ
      ((sub e.succ).setMul (mpGMWMulId κ w .input) sl)) e').hcomAnd =
      (pairSt sub e').hcomAnd := fun e' => by
    by_cases he : e' = e
    · subst he
      simp [HComMulState.setMul]
    · simp [he]
  have heEq : ∀ k, k ≠ o → (edge3 o k = edge3 j o ↔ k = j) :=
    fun _ hko => edge3_eq_iff_of_ne hjo hko
  refine ⟨hfr1.base h.base,
    fun i => by by_cases hi : i = j <;> simp [AuthGMWHybridState.updParty, hi, h.cmd],
    by simp [AuthGMWHybridState.updParty, hjo.symm, h.ival],
    fun i => by by_cases hi : i = j <;> simp [AuthGMWHybridState.updParty, hi, h.started],
    fun i => by by_cases hi : i = j <;> simp [AuthGMWHybridState.updParty, hi, h.flags],
    fun i => by simpa only [mhSt_update_succ] using h.mhSh i,
    fun e' r => by
      rw [hbk e']
      exact h.pBits e' r,
    fun k hko => ?_, fun k hko => ?_, fun k hko => ?_,
    h.sync.of_eq (fun i => by by_cases hi : i = j <;> simp [AuthGMWHybridState.updParty, hi])
      (fun i => by by_cases hi : i = j <;> simp [AuthGMWHybridState.updParty, hi]) rfl
      (fun _ _ _ _ _ _ => by rw [mhSt_update_succ]) (fun e' _ _ _ _ _ => by rw [hbk e']),
    h.frame.trans hfr1⟩
  · by_cases hkj : k = j
    · subst hkj
      simp [pairSt_update_succ, edge3_comm k o, HComMulState.setMul,
        pairRoleOf_ne_swap hjo, h.reqO k hko]
    · have hne : edge3 o k ≠ edge3 j o := mt (heEq k hko).mp hkj
      simp [pairSt_update_succ, hne, h.reqO k hko]
  · by_cases hkj : k = j
    · subst hkj
      simp [pairSt_update_succ, edge3_comm k o, HComMulState.setMul]
    · have hne : edge3 o k ≠ edge3 j o := mt (heEq k hko).mp hkj
      simp [pairSt_update_succ, hne, hkj, h.reqP k hko]
  · by_cases hkj : k = j
    · subst hkj
      simpa [pairSt_update_succ, edge3_comm k o, HComMulState.setMul, MulIdle] using
        h.pMeta k hko
    · have hne : edge3 o k ≠ edge3 j o := mt (heEq k hko).mp hkj
      simpa [pairSt_update_succ, hne] using h.pMeta k hko

private theorem runs_envHonestInputCmd (w : ℕ) (o : Fin 3) (b : Bool) (hw : w < cap κ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hb : HonestBase st sub) (hf : WireFresh w st sub) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestInputCmd w o b) fun st' sub' =>
      InStartAcc w o b {peerB3 o, peerA3 o} st st' sub sub' := by
  unfold envHonestInputCmd
  have hc0 : InCmdAcc w o b ∅ st st sub :=
    ⟨fun i => by simp [hf.wireCmd i], fun h => absurd h (Finset.notMem_empty _),
      fun i => ⟨hf.started i, hf.shareCommitted i, hf.ready i⟩,
      hf.syncFresh _, WireFrame.refl w st sub⟩
  refine step_commitInput hw o (Finset.notMem_empty _) b (fun _ => rfl) hc0 fun _ hc1 => ?_
  refine step_commitInput hw (peerA3 o) (by simp [(ne_peerA3 o).symm]) false
    (fun h => absurd h (ne_peerA3 o).symm) hc1 fun _ hc2 => ?_
  refine step_commitInput hw (peerB3 o)
    (by simp [(ne_peerB3 o).symm, (peerA3_ne_peerB3 o).symm]) false
    (fun h => absurd h (ne_peerB3 o).symm) hc2 fun _ hc3 => ?_
  refine step_startIn_owner hw (hc3.frame.base hb) hf hc3 fun _ _ hs0 => ?_
  refine step_startIn_peer hw (peerA3 o) (ne_peerA3 o).symm (Finset.notMem_empty _) hs0
    fun _ _ hs1 => ?_
  refine step_startIn_peer hw (peerB3 o) (ne_peerB3 o).symm
    (by simp [(peerA3_ne_peerB3 o).symm]) hs1 fun _ _ hs2 => ?_
  exact AuthGMWRunsUnit.pure hs2

/-- State after completing both input-mask multiplications and sharing for parties in `S`. -/
private structure InShareAcc (w : ℕ) (o : Fin 3) (s u : Fin 3 → Bool) (S So : Finset (Fin 3))
    (st0 st : AuthGMWHybridState 3) (sub0 sub : AuthGMWSubState 3 cap κ ∅) : Prop where
  base : HonestBase st sub
  cmd : ∀ i, (st.party i).wireCmd w = some (.input o) ∧ (st.party i).started w = true ∧
    (st.party i).ready w = false
  sc : ∀ i, (st.party i).shareCommitted w = decide (i ∈ S)
  sh : ∀ i ∈ S, (st.party i).share w = s i
  mhSh : ∀ i, ((mhSt sub).bank i).bits (mpGMWMultiSlot 3 κ w .share) =
    if i ∈ S then some (s i) else none
  pSh : ∀ i j, i ≠ j → ((pairSt sub (edge3 i j)).hcomAnd.hcom.bank (pairRoleOf i j)).bits
    (mpGMWPairSlot κ w .share) = if i ∈ S then some (s i) else none
  pad : ∀ j, j ≠ o →
    ((pairSt sub (edge3 o j)).mulSlots (mpGMWMulId κ w .input)).delivered = (fun _ => true) ∧
    ((pairSt sub (edge3 o j)).mulSlots (mpGMWMulId κ w .input)).shares = some (u j, u j) ∧
    ((pairSt sub (edge3 o j)).hcomAnd.hcom.bank (pairRoleOf j o)).bits
      (mpGMWPairSlot κ w .inShare) = some (u j)
  linOp : ∀ j, j ≠ o → j ∈ So →
    ((pairSt sub (edge3 o j)).hcomAnd.hcom.bank (pairRoleOf j o)).opened
      (mpGMWPairLinIn κ w) = some false
  sync : SyncFresh w (fun _ => True) st sub
  frame : WireFrame w st0 st sub0 sub

private theorem wf_inMul {w : ℕ} {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (e : Fin (pairCount 3)) (u : Bool) :
    WireFrame w st st sub (Function.update sub e.succ
      (hmMulDone (pairSt sub e) (mpGMWMulId κ w .input) (mpGMWSpecIn κ w) u u)) := by
  have hbits : ∀ e' r id, id ≠ mpGMWPairSlot κ w .inShare →
      ((pairSt (Function.update sub e.succ
        (hmMulDone (pairSt sub e) (mpGMWMulId κ w .input) (mpGMWSpecIn κ w) u u))
        e').hcomAnd.hcom.bank r).bits id = ((pairSt sub e').hcomAnd.hcom.bank r).bits id :=
    fun e' r id hne => by
      by_cases he : e' = e
      · subst he
        rw [pairSt_update_succ, Function.update_self, hmMulDone_bits]
        fin_cases r <;> simp [mpGMWSpecIn, hne]
      · rw [pairSt_update_succ, Function.update_of_ne he]
  refine WireFrame.of_parts (fun h => h.mulDone e _ _ u u)
    (fun j => PartyOnlyWire.refl w (st.party j)) rfl
    (fun e' r => hbits e' r _ (mpGMWPairSlot_ne_zero κ w .inShare).symm)
    (fun _ _ _ _ _ => by rw [mhSt_update_succ])
    (fun e' r w' sl hw' hsl => hbits e' r _ (mpGMWPairSlot_ne_of hsl trivial (.inl hw')))
    (fun e' _ _ _ _ _ => by
      by_cases he : e' = e
      · subst he
        rw [pairSt_update_succ, Function.update_self, (hmMulDone_meta ..).1]
      · rw [pairSt_update_succ, Function.update_of_ne he])
    (fun e' w' m hw' hm => by
      by_cases he : e' = e
      · subst he
        rw [pairSt_update_succ, Function.update_self, hmMulDone_mulSlots,
          ite_eq_right (mpGMWMulId_ne_of (m₂ := .input) hm trivial (.inl hw'))]
      · rw [pairSt_update_succ, Function.update_of_ne he])

private theorem inStartAcc_req_both {w : ℕ} {o : Fin 3} {b : Bool}
    {st0 st : AuthGMWHybridState 3} {sub0 sub : AuthGMWSubState 3 cap κ ∅}
    (h : InStartAcc w o b {peerB3 o, peerA3 o} st0 st sub0 sub) {j : Fin 3} (hjo : j ≠ o) :
    (pairSt sub (edge3 o j)).mulSlots (mpGMWMulId κ w .input) =
      { req := fun _ => some (mpGMWSpecIn κ w) } := by
  have hmem : j ∈ ({peerB3 o, peerA3 o} : Finset (Fin 3)) := by
    rcases eq_peerA3_or_peerB3 hjo.symm with rfl | rfl <;> simp
  have hrP : ((pairSt sub (edge3 o j)).mulSlots (mpGMWMulId κ w .input)).req (pairRoleOf j o) =
      some (mpGMWSpecIn κ w) := by simpa [hmem] using h.reqP j hjo
  have hboth : ∀ r : Fin 2,
      ((pairSt sub (edge3 o j)).mulSlots (mpGMWMulId κ w .input)).req r =
        some (mpGMWSpecIn κ w) := fun r => by
    by_cases h1 : r = pairRoleOf o j
    · exact h1 ▸ h.reqO j hjo
    · have h2 : r = pairRoleOf j o :=
        (by decide : ∀ a b c : Fin 2, a ≠ b → c ≠ b → a = c) r _ _ h1
          (pairRoleOf_ne_swap hjo.symm)
      exact h2 ▸ hrP
  have hm := h.pMeta j hjo
  exact mulSlot_eq_req_both (hboth 0) (hboth 1) hm.1 hm.2.1 hm.2.2.1 hm.2.2.2

private theorem inShareAcc_of_muls {w : ℕ} {o : Fin 3} {b : Bool}
    {st0 st : AuthGMWHybridState 3} {sub0 sub : AuthGMWSubState 3 cap κ ∅}
    (h : InStartAcc w o b {peerB3 o, peerA3 o} st0 st sub0 sub) (uA uB : Bool) :
    let eA := edge3 o (peerA3 o)
    let eB := edge3 o (peerB3 o)
    let sub1 := Function.update sub eA.succ
      (hmMulDone (pairSt sub eA) (mpGMWMulId κ w .input) (mpGMWSpecIn κ w) uA uA)
    let sub2 := Function.update sub1 eB.succ
      (hmMulDone (pairSt sub1 eB) (mpGMWMulId κ w .input) (mpGMWSpecIn κ w) uB uB)
    let u := fun j => if j = peerA3 o then uA else uB
    let s := fun i => if i = o then b ^^ (uA ^^ uB) else u i
    InShareAcc w o s u ∅ ∅ st0 st sub0 sub2 := by
  intro eA eB sub1 sub2 u s
  have hneAB : eB ≠ eA := (edge3_peerA3_ne_peerB3 o).symm
  have hfr1 : WireFrame w st st sub sub1 := wf_inMul eA uA
  have hfr2 : WireFrame w st st sub1 sub2 := wf_inMul eB uB
  have hB1 : pairSt sub1 eB = pairSt sub eB := by simp [sub1, hneAB]
  have hbit : ∀ e r id, id ≠ mpGMWPairSlot κ w .inShare →
      ((pairSt sub2 e).hcomAnd.hcom.bank r).bits id =
        ((pairSt sub e).hcomAnd.hcom.bank r).bits id := fun e r id hne => by
    by_cases hb' : e = eB
    · subst hb'
      rw [pairSt_update_succ, Function.update_self, hmMulDone_bits]
      fin_cases r <;> simp [mpGMWSpecIn, hne, hB1]
    · rw [pairSt_update_succ, Function.update_of_ne hb']
      by_cases ha' : e = eA
      · subst ha'
        rw [pairSt_update_succ, Function.update_self, hmMulDone_bits]
        fin_cases r <;> simp [mpGMWSpecIn, hne]
      · rw [pairSt_update_succ, Function.update_of_ne ha']
  refine ⟨hfr2.base (hfr1.base h.base),
    fun i => ⟨h.cmd i, by
      have hm := fin3_mem_oAB o i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [h.started i]
      rcases hm with rfl | rfl | rfl <;> simp, (h.flags i).2⟩,
    fun i => by simp [(h.flags i).1], fun _ hm => absurd hm (Finset.notMem_empty _),
    fun i => by simpa [sub2, sub1] using h.mhSh i,
    fun i j _ => by
      simpa using (hbit _ _ _ (mpGMWPairSlot_ne_of (s₁ := .share) (s₂ := .inShare)
        trivial trivial (.inr (by rintro ⟨⟩)))).trans (h.pBits _ _).1,
    fun j hjo => ?_, fun _ _ hm => absurd hm (Finset.notMem_empty _),
    h.sync.of_eq (fun _ => rfl) (fun _ => rfl) rfl
      (fun _ _ _ _ _ _ => by simp [sub2, sub1])
      (fun e r k r' hk' hr' =>
        hbit e r _ (mpGMWPairSlot_ne_of ⟨hk', hr'⟩ trivial (.inr (by rintro ⟨⟩)))),
    (h.frame.trans hfr1).trans hfr2⟩
  rcases eq_peerA3_or_peerB3 hjo.symm with rfl | rfl
  · have hA2 : pairSt sub2 eA =
        hmMulDone (pairSt sub eA) (mpGMWMulId κ w .input) (mpGMWSpecIn κ w) uA uA := by
      simp [sub2, sub1, hneAB.symm]
    change ((pairSt sub2 eA).mulSlots _).delivered = _ ∧
      ((pairSt sub2 eA).mulSlots _).shares = _ ∧
      ((pairSt sub2 eA).hcomAnd.hcom.bank _).bits _ = _
    rw [hA2, hmMulDone_mulSlots, hmMulDone_bits]
    simp [mpGMWSpecIn, u]
  · have hB2 : pairSt sub2 eB =
        hmMulDone (pairSt sub1 eB) (mpGMWMulId κ w .input) (mpGMWSpecIn κ w) uB uB := by
      simp [sub2]
    change ((pairSt sub2 eB).mulSlots _).delivered = _ ∧
      ((pairSt sub2 eB).mulSlots _).shares = _ ∧
      ((pairSt sub2 eB).hcomAnd.hcom.bank _).bits _ = _
    rw [hB2, hmMulDone_mulSlots, hmMulDone_bits]
    simp [mpGMWSpecIn, u, (peerA3_ne_peerB3 o).symm]

private theorem runs_inMul_two_bind {w : ℕ} {o : Fin 3} {b : Bool} (hw : w < cap κ)
    {st0 st : AuthGMWHybridState 3} {sub0 sub : AuthGMWSubState 3 cap κ ∅}
    (h : InStartAcc w o b {peerB3 o, peerA3 o} st0 st sub0 sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ sub' (uA uB : Bool),
      let u := fun j => if j = peerA3 o then uA else uB
      let s := fun i => if i = o then b ^^ (uA ^^ uB) else u i
      InShareAcc w o s u ∅ ∅ st0 st sub0 sub' → AuthGMWRunsUnit cap κ ∅ st sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub
      (authGMWEnvRunMul (edge3 o (peerA3 o)) (mpGMWMulId κ w .input) >>= fun _ =>
       authGMWEnvRunMul (edge3 o (peerB3 o)) (mpGMWMulId κ w .input) >>= fun _ => k) P := by
  let eA := edge3 o (peerA3 o)
  let eB := edge3 o (peerB3 o)
  have hneAB : eB ≠ eA := (edge3_peerA3_ne_peerB3 o).symm
  have hmLt : mpGMWMulId κ w .input < authGMWPairCap cap κ := mpGMWMulId_lt hw trivial
  have hA := inStartAcc_req_both h (ne_peerA3 o).symm
  have hB := inStartAcc_req_both h (ne_peerB3 o).symm
  refine AuthGMWRunsUnit.bind (runs_authGMWRunMul_honest eA _ (mpGMWSpecIn κ w) false false
    h.base.wf hmLt (by simp [eA, hA]) (by simp [eA, hA]) (by simp [eA, hA]) (by simp [eA, hA])
    (by simp [eA, hA]) (by simp [eA, hA]) (by simp [eA, hA])
    (h.base.zeroSlot eA 0) (h.base.zeroSlot eA 1) (h.pBits eA 0).2 (h.pBits eA 1).2) ?_
  rintro st' _ ⟨hst, uA, rfl⟩
  subst st'
  simp only [Bool.and_self, Bool.xor_false]
  have hwf1 := ((wf_inMul (w := w) (st := st) (sub := sub) eA uA).base h.base).wf
  refine AuthGMWRunsUnit.bind (runs_authGMWRunMul_honest eB _ (mpGMWSpecIn κ w) false false
    hwf1 hmLt (by simp [hneAB, eB, hB]) (by simp [hneAB, eB, hB])
    (by simp [hneAB, eB, hB]) (by simp [hneAB, eB, hB]) (by simp [hneAB, eB, hB])
    (by simp [hneAB, eB, hB]) (by simp [hneAB, eB, hB])
    (by simpa [hneAB, mpGMWSpecIn] using h.base.zeroSlot eB 0)
    (by simpa [hneAB, mpGMWSpecIn] using h.base.zeroSlot eB 1)
    (by simpa [hneAB, mpGMWSpecIn] using (h.pBits eB 0).2)
    (by simpa [hneAB, mpGMWSpecIn] using (h.pBits eB 1).2)) ?_
  rintro st' _ ⟨hst, uB, rfl⟩
  subst st'
  simp only [Bool.and_self, Bool.xor_false]
  exact hk _ uA uB (inShareAcc_of_muls h uA uB)

/-- Preserve `InShareAcc` when party `i` commits `s i` at `.share` in `mh` and both edges. -/
private theorem inShareAcc_commit {w : ℕ} {o : Fin 3} {s u : Fin 3 → Bool}
    {S So : Finset (Fin 3)}
    {st0 st : AuthGMWHybridState 3} {sub0 sub : AuthGMWSubState 3 cap κ ∅}
    (h : InShareAcc w o s u S So st0 st sub0 sub) (i : Fin 3) (hi : i ∉ S) :
    let sub0' := Function.update sub 0 (mhUpdBank (mhSt sub) i fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ w .share) (some (s i)) })
    let sub' := updPeers sub0' i fun _ hm r => hmUpdBank hm r fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWPairSlot κ w .share) (some (s i)) }
    InShareAcc w o s u (insert i S) So st0 (authGMWUpdShare st i w (s i)) sub0 sub' := by
  intro sub0' sub'
  let f := fun (_ : Fin 3) (hm : HComMulState) (r : Fin 2) => hmUpdBank hm r fun bk =>
    { bk with bits := Function.update bk.bits (mpGMWPairSlot κ w .share) (some (s i)) }
  have hp : PartyOnlyWire w (st.party i) { st.party i with
      shareCommitted := Function.update (st.party i).shareCommitted w true
      share := Function.update (st.party i).share w (s i) } := by
    simp +contextual [PartyOnlyWire]
  have hfr1 := ((WireFrame.updParty (sub := sub) i hp).trans
    (wf_mhBit (w := w) i (sl := .share) trivial (s i))).trans
    (wf_updPeers_bit (w := w) i (sl := .share) trivial (s i))
  have hpb : ∀ e r' {id}, id ≠ mpGMWPairSlot κ w .share →
      ((pairSt sub' e).hcomAnd.hcom.bank r').bits id =
        ((pairSt sub e).hcomAnd.hcom.bank r').bits id := fun e r' _ hne => by
    simpa only [sub0', pairSt_update_zero] using updPeers_bit_ne sub0' i _ (s i) e r' hne
  refine ⟨hfr1.base h.base,
    fun j => by by_cases hj : j = i <;> simp [authGMWUpdShare, AuthGMWHybridState.updParty, hj,
      h.cmd],
    fun j => by by_cases hj : j = i <;> simp [authGMWUpdShare, AuthGMWHybridState.updParty, hj,
      h.sc],
    fun j hj => ?_, fun j => ?_, fun j k hjk => ?_, fun j hjo => ?_, fun j hjo hj => ?_, ?_,
    h.frame.trans hfr1⟩
  · rcases Finset.mem_insert.mp hj with rfl | hm
    · simp [authGMWUpdShare, AuthGMWHybridState.updParty]
    · simp [authGMWUpdShare, AuthGMWHybridState.updParty,
        show j ≠ i from fun he => hi (he ▸ hm), h.sh j hm]
  · change ((mhSt (updPeers sub0' i f)).bank j).bits _ = _
    rw [mhSt_updPeers, mhSt_update_zero]
    by_cases hj : j = i
    · subst hj
      simp [mhUpdBank_self]
    · simp [mhUpdBank_ne _ hj, hj, h.mhSh j]
  · change ((pairSt (updPeers sub0' i f) (edge3 j k)).hcomAnd.hcom.bank _).bits _ = _
    by_cases hj : j = i
    · subst hj
      rw [pairSt_updPeers_self sub0' hjk f, hmUpdBank_self]
      simp
    · rw [pairSt_updPeers_proj_other (fun hm r => hm.hcomAnd.hcom.bank r) sub0' hj hjk f
        (fun _ hm _ _ hr => hmUpdBank_ne hm hr _), pairSt_update_zero, h.pSh j k hjk]
      simp [hj]
  · have hmul := updPeers_bit_mulSlots sub0' i (mpGMWPairSlot κ w .share) (s i) (edge3 o j)
    rw [pairSt_update_zero] at hmul
    exact ⟨hmul ▸ (h.pad j hjo).1, hmul ▸ (h.pad j hjo).2.1,
      (hpb _ _ (mpGMWPairSlot_ne_of (s₁ := .inShare) (s₂ := .share)
        trivial trivial (.inr (by rintro ⟨⟩)))).trans (h.pad j hjo).2.2⟩
  · have hop := updPeers_bit_opened sub0' i (mpGMWPairSlot κ w .share) (s i)
      (edge3 o j) (pairRoleOf j o)
    rw [pairSt_update_zero] at hop
    exact (congrFun hop _).trans (h.linOp j hjo hj)
  · refine h.sync.of_eq
      (fun j => by by_cases hj : j = i <;> simp [authGMWUpdShare, AuthGMWHybridState.updParty, hj])
      (fun j => by by_cases hj : j = i <;> simp [authGMWUpdShare, AuthGMWHybridState.updParty, hj])
      rfl (fun j v k r hk hr => ?_)
      (fun e rl _ _ hk hr => hpb e rl (mpGMWPairSlot_ne_of ⟨hk, hr⟩ trivial (.inr (by rintro ⟨⟩))))
    change ((mhSt (updPeers sub0' i f)).bank j).bits _ = _
    rw [mhSt_updPeers, mhSt_update_zero]
    exact mhUpdBank_bits_ne (mhSt sub) i j (s i)
      (mpGMWMultiSlot_ne_of (s₁ := .mask v k r) (s₂ := .share)
        ⟨hk, hr⟩ trivial (.inr (by rintro ⟨⟩)))

private theorem step_finishIn_owner {w : ℕ} {o : Fin 3} {b uA uB : Bool} {s u : Fin 3 → Bool}
    (hw : w < cap κ) (huA : u (peerA3 o) = uA) (huB : u (peerB3 o) = uB)
    (hso : s o = (b ^^ (uA ^^ uB)))
    {st0 st : AuthGMWHybridState 3} {sub0 sub : AuthGMWSubState 3 cap κ ∅}
    (hival : (st.party o).inputVal w = some b)
    (h : InShareAcc w o s u ∅ ∅ st0 st sub0 sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', InShareAcc w o s u {o} ∅ st0 st' sub0 sub' →
      AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvN (.finishInputShare o w) >>= fun _ => k) P := by
  have hpA := h.pad (peerA3 o) (ne_peerA3 o).symm
  have hpB := h.pad (peerB3 o) (ne_peerB3 o).symm
  refine AuthGMWRunsUnit.step_pure (closeEval_finishInputShare_owner o w uA uA uB uB h.base.wf
    (Finset.notMem_empty o) hw (h.base.aborted o) (h.cmd o).2.1 (by simp [h.sc o]) (h.cmd o).1
    (by simp [hpA.1]) (by simp [hpA.2.1, huA]) (by simp [hpB.1]) (by simp [hpB.2.1, huB])
    (by simpa using h.mhSh o) (by simpa using h.pSh o (peerA3 o) (ne_peerA3 o))
    (by simpa using h.pSh o (peerB3 o) (ne_peerB3 o))) ?_
  have hsh : (((st.party o).inputVal w).getD false ^^
      ((if pairRoleOf o (peerA3 o) = 0 then uA else uA) ^^
        (if pairRoleOf o (peerB3 o) = 0 then uB else uB))) = s o := by
    simp [hival, hso]
  simp only [hsh]
  have heq := updPeers_upd0 sub (mhUpdBank (sub 0) o fun bk =>
    { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ w .share) (some (s o)) }) o
    (fun _ hm r => hmUpdBank hm r fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWPairSlot κ w .share) (some (s o)) })
  rw [heq]
  exact hk _ _ (inShareAcc_commit h o (Finset.notMem_empty o))

private theorem inShareAcc_openLin {w : ℕ} {o : Fin 3} {s u : Fin 3 → Bool}
    {S So : Finset (Fin 3)} {st0 st : AuthGMWHybridState 3}
    {sub0 sub : AuthGMWSubState 3 cap κ ∅} (h : InShareAcc w o s u S So st0 st sub0 sub)
    (j : Fin 3) (hjo : j ≠ o) :
    let eO := findPair j o hjo
    let rO := pairRoleOf j o
    InShareAcc w o s u S (insert j So) st0 st sub0
      (Function.update sub eO.succ (hmUpdBank (pairSt sub eO) rO fun bk =>
        { bk with opened := Function.update bk.opened (mpGMWPairLinIn κ w) (some false) })) := by
  intro eO rO
  let g : HComState → HComState := fun bk =>
    { bk with opened := Function.update bk.opened (mpGMWPairLinIn κ w) (some false) }
  have hfr := wf_hmMeta (w := w) (st := st) (sub := sub) eO rO g
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hbits : ∀ e' r', ((pairSt (Function.update sub eO.succ (hmUpdBank (pairSt sub eO) rO g))
      e').hcomAnd.hcom.bank r').bits = ((pairSt sub e').hcomAnd.hcom.bank r').bits :=
    fun e' r' => by
      by_cases he : e' = eO
      · subst he
        rw [pairSt_update_succ, Function.update_self]
        by_cases hr : r' = rO
        · subst hr
          rw [hmUpdBank_self]
        · rw [hmUpdBank_ne _ hr]
      · rw [pairSt_update_succ, Function.update_of_ne he]
  have hmul : ∀ e', (pairSt (Function.update sub eO.succ (hmUpdBank (pairSt sub eO) rO g))
      e').mulSlots = (pairSt sub e').mulSlots := fun e' => by
    by_cases he : e' = eO
    · subst he
      simp [hmUpdBank]
    · simp [he]
  refine ⟨hfr.base h.base, h.cmd, h.sc, h.sh,
    fun i => by simpa only [mhSt_update_succ] using h.mhSh i,
    fun i k hik => (congrFun (hbits _ _) _).trans (h.pSh i k hik),
    fun k hko => ⟨hmul _ ▸ (h.pad k hko).1, hmul _ ▸ (h.pad k hko).2.1,
      (congrFun (hbits _ _) _).trans (h.pad k hko).2.2⟩,
    fun k hko hk => ?_,
    h.sync.of_eq (fun _ => rfl) (fun _ => rfl) rfl (fun _ _ _ _ _ _ => by rw [mhSt_update_succ])
      (fun e' r' _ _ _ _ => congrFun (hbits e' r') _),
    h.frame.trans hfr⟩
  rcases Finset.mem_insert.mp hk with rfl | hm
  · simp [eO, rO, edge3_comm o k, hmUpdBank_self]
  · by_cases hkj : k = j
    · subst hkj
      simp [eO, rO, edge3_comm o k, hmUpdBank_self]
    · simp [eO, mt (edge3_eq_iff_of_ne hjo hko).mp hkj, h.linOp k hko hm]

private theorem step_finishIn_peer {w : ℕ} {o : Fin 3} {s u : Fin 3 → Bool}
    {S So : Finset (Fin 3)} (hw : w < cap κ) (j : Fin 3) (hjo : j ≠ o) (hj : j ∉ S)
    (hsj : s j = u j) {st0 st : AuthGMWHybridState 3} {sub0 sub : AuthGMWSubState 3 cap κ ∅}
    (h : InShareAcc w o s u S So st0 st sub0 sub)
    {k : ProbOracleComp AuthGMWExecSpec3 Unit}
    {P : AuthGMWHybridState 3 → AuthGMWSubState 3 cap κ ∅ → Prop}
    (hk : ∀ st' sub', InShareAcc w o s u (insert j S) (insert j So) st0 st' sub0 sub' →
      AuthGMWRunsUnit cap κ ∅ st' sub' k P) :
    AuthGMWRunsUnit cap κ ∅ st sub (authGMWEnvN (.finishInputShare j w) >>= fun _ => k) P := by
  have hp := h.pad j hjo
  refine AuthGMWRunsUnit.step_pure (closeEval_finishInputShare_peer j o hjo w (u j) (u j)
    h.base.wf (Finset.notMem_empty j) hw (h.base.aborted j) (h.cmd j).2.1 (by simp [h.sc j, hj])
    (h.cmd j).1 (by simp [edge3_comm j o, hp.1]) (by simp [edge3_comm j o, hp.2.1])
    (by simpa [hj] using h.mhSh j) (by simpa [hj] using h.pSh j (peerA3 j) (ne_peerA3 j))
    (by simpa [hj] using h.pSh j (peerB3 j) (ne_peerB3 j))
    (by simp [edge3_comm j o, hp.2.2])) ?_
  have hsh : (if pairRoleOf j o = 0 then u j else u j) = s j := by simp [hsj]
  simp only [hsh]
  have heq := updPeers_upd0 sub (mhUpdBank (sub 0) j fun bk =>
    { bk with bits := Function.update bk.bits (mpGMWMultiSlot 3 κ w .share) (some (s j)) }) j
    (fun _ hm r => hmUpdBank hm r fun bk =>
      { bk with bits := Function.update bk.bits (mpGMWPairSlot κ w .share) (some (s j)) })
  rw [heq]
  exact hk _ _ (inShareAcc_openLin (inShareAcc_commit h j hj) j hjo)

private theorem runs_envHonestInputShare {w : ℕ} {o : Fin 3} {b : Bool} (hw : w < cap κ)
    {st0 st : AuthGMWHybridState 3} {sub0 sub : AuthGMWSubState 3 cap κ ∅}
    (h : InStartAcc w o b {peerB3 o, peerA3 o} st0 st sub0 sub) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestInputShare κ w o) fun st' sub' =>
      ∃ s : Fin 3 → Bool, xor3 s = b ∧ WireShared w (.input o) s st' sub' ∧
        (∀ i, (st'.party i).ready w = false) ∧
        (∀ j, j ≠ o → ((pairSt sub' (edge3 o j)).hcomAnd.hcom.bank (pairRoleOf j o)).opened
          (mpGMWPairLinIn κ w) = some false) ∧
        SyncFresh w (fun _ => True) st' sub' ∧ WireFrame w st0 st' sub0 sub' := by
  unfold envHonestInputShare
  refine runs_inMul_two_bind hw h fun _ uA uB h0 => ?_
  let u := fun j => if j = peerA3 o then uA else uB
  let s := fun i => if i = o then b ^^ (uA ^^ uB) else u i
  refine step_finishIn_owner (uA := uA) (uB := uB) hw (by simp)
    (by simp [(peerA3_ne_peerB3 o).symm]) (by simp) h.ival h0 fun _ _ h1 => ?_
  refine step_finishIn_peer hw (peerA3 o) (ne_peerA3 o).symm (by simp [(ne_peerA3 o).symm])
    (by simp [(ne_peerA3 o).symm]) h1 fun _ _ h2 => ?_
  refine step_finishIn_peer hw (peerB3 o) (ne_peerB3 o).symm
    (by simp [(ne_peerB3 o).symm, (peerA3_ne_peerB3 o).symm])
    (by simp [(ne_peerB3 o).symm]) h2 fun _ _ h3 => ?_
  have hxor : xor3 s = b := by
    rw [← xor_self_peers3 o s]
    simp only [s, u, ↓reduceIte, (ne_peerA3 o).symm, (ne_peerB3 o).symm,
      (peerA3_ne_peerB3 o).symm]
    cases b <;> cases uA <;> cases uB <;> rfl
  refine AuthGMWRunsUnit.pure ⟨s, hxor,
    ⟨fun i => (h3.cmd i).1, fun i => (h3.cmd i).2.1,
      fun i => by simp [h3.sc i, fin3_mem_oAB o i],
      fun i => h3.sh i (fin3_mem_oAB o i),
      fun i => by simpa [fin3_mem_oAB o i] using h3.mhSh i,
      fun i j hij => by simpa [fin3_mem_oAB o i] using h3.pSh i j hij⟩,
    fun i => (h3.cmd i).2.2,
    fun j hjo => h3.linOp j hjo (by rcases eq_peerA3_or_peerB3 hjo.symm with rfl | rfl <;> simp),
    h3.sync, h3.frame⟩

private theorem wf_mhDelivComAll {w : ℕ} {st : AuthGMWHybridState 3}
    {sub : AuthGMWSubState 3 cap κ ∅} (slot : ℕ) :
    WireFrame w st st sub (Function.update sub 0 (mhDelivComAll slot (mhSt sub))) :=
  WireFrame.of_parts (fun h => h.mhDelivComAll slot) (fun _ => PartyOnlyWire.refl w _) rfl
    (fun _ _ => by rw [pairSt_update_zero]) (fun _ _ _ _ _ => by simp [mhDelivComAll])
    (fun _ _ _ _ _ _ => by rw [pairSt_update_zero])
    (fun _ _ _ _ _ _ => by rw [pairSt_update_zero])
    (fun _ _ _ _ _ => by rw [pairSt_update_zero])

private theorem wf_stR (w : ℕ) (st : AuthGMWHybridState 3) (sub : AuthGMWSubState 3 cap κ ∅) :
    WireFrame w st (stR w st) sub sub :=
  WireFrame.of_parts id (fun _ => by simp +contextual [PartyOnlyWire, stR]) rfl
    (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)

private theorem runs_envHonestInputFinish {w : ℕ} {o : Fin 3} {s : Fin 3 → Bool} (hw : w < cap κ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hb : HonestBase st sub) (hs : WireShared w (.input o) s st sub)
    (hrdy : ∀ i, (st.party i).ready w = false)
    (hsync : ∀ i j r, i ≠ j → r < κ + 1 → (st.party i).syncVerified ⟨j, i, .share, w, r⟩ = true)
    (hlinOp : ∀ j, j ≠ o → ((pairSt sub (edge3 o j)).hcomAnd.hcom.bank (pairRoleOf j o)).opened
      (mpGMWPairLinIn κ w) = some false) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestInputFinish κ w o) fun st' sub' =>
      WireShared w (.input o) s st' sub' ∧ (∀ i, (st'.party i).ready w = true) ∧
        WireFrame w st st' sub sub' := by
  let eA := edge3 o (peerA3 o)
  let eB := edge3 o (peerB3 o)
  let rA := pairRoleOf (peerA3 o) o
  let rB := pairRoleOf (peerB3 o) o
  have hneAB : eB ≠ eA := (edge3_peerA3_ne_peerB3 o).symm
  unfold envHonestInputFinish
  refine AuthGMWRunsUnit.bind (runs_envHonestDelivCom6 _ hb.wf
    fun i => by simp [hs.mhShare i]) ?_
  rintro st' _ ⟨hst, rfl⟩
  subst st'
  let sub1 := Function.update sub 0 (mhDelivComAll (mpGMWMultiSlot 3 κ w .share) (mhSt sub))
  have hfr1 : WireFrame w st st sub sub1 := wf_mhDelivComAll _
  have hwf1 := (hfr1.base hb).wf
  refine AuthGMWRunsUnit.bind (runs_authGMWDelivPairOpen eA rA (mpGMWPairLinIn κ w)
    (hwf1.pairNab eA rA) (by simp [eA, rA, hlinOp _ (ne_peerA3 o).symm])) ?_
  rintro st' _ ⟨hst, rfl⟩
  subst st'
  let g : HComState → HComState := fun bk =>
    { bk with openDelivered := Function.update bk.openDelivered (mpGMWPairLinIn κ w) true }
  let sub2 := Function.update sub1 eA.succ (hmUpdBank (sub1 eA.succ) rA g)
  have hfr2 : WireFrame w st st sub1 sub2 :=
    wf_hmMeta eA rA g (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hwf2 := (hfr2.base (hfr1.base hb)).wf
  refine AuthGMWRunsUnit.bind (runs_authGMWDelivPairOpen eB rB (mpGMWPairLinIn κ w)
    (hwf2.pairNab eB rB) (by simp [hneAB, eB, rB, hlinOp _ (ne_peerB3 o).symm])) ?_
  rintro st' _ ⟨hst, rfl⟩
  subst st'
  let sub3 := Function.update sub2 eB.succ (hmUpdBank (sub2 eB.succ) rB g)
  have hfr3 : WireFrame w st st sub2 sub3 :=
    wf_hmMeta eB rB g (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hwf3 := (hfr3.base (hfr2.base (hfr1.base hb))).wf
  refine AuthGMWRunsUnit.step_pure (closeEval_finalizeWire_input_honest w o hwf3 hw hb.aborted hrdy
    hs.shareCommitted hs.wireCmd hsync
    (fun i j hij => by simp [mhDelivComAll, hij])
    (fun j hjo => by
      rcases eq_peerA3_or_peerB3 hjo.symm with rfl | rfl
      · simp [eA, rA, hneAB.symm, hmUpdBank]
      · simp [eB, rB, hmUpdBank])
    (fun j hjo => by
      rcases eq_peerA3_or_peerB3 hjo.symm with rfl | rfl
      · simp [eA, rA, hneAB.symm, hmUpdBank, hlinOp _ hjo]
      · simp [eB, rB, hneAB, hmUpdBank, hlinOp _ hjo])) ?_
  have hfr4 : WireFrame w st (stR w st) sub3 sub3 := wf_stR w st sub3
  have hbits3 : ∀ e r, ((pairSt sub3 e).hcomAnd.hcom.bank r).bits =
      ((pairSt sub e).hcomAnd.hcom.bank r).bits := fun e r => by
    by_cases hb' : e = eB
    · subst hb'
      by_cases hr : r = rB <;> simp [sub3, sub2, sub1, hneAB, hmUpdBank, hr, g]
    · by_cases ha' : e = eA
      · subst ha'
        by_cases hr : r = rA <;> simp [sub3, sub2, sub1, hb', hmUpdBank, hr, g]
      · simp [sub3, sub2, sub1, hb', ha']
  exact AuthGMWRunsUnit.pure
    ⟨⟨hs.wireCmd, hs.started, hs.shareCommitted, hs.share,
        fun i => by simpa [mhDelivComAll] using hs.mhShare i,
        fun i j hij => (congrFun (hbits3 _ _) _).trans (hs.pShare i j hij)⟩,
      fun i => by simp [stR],
      ((hfr1.trans hfr2).trans hfr3).trans hfr4⟩

/-- Full honest input phase for wire `w < cap κ` owned by `o` with input bit `b`: produces a ready
additive sharing `s` of `b` and preserves all other wires via `WireFrame w`. -/
theorem runs_envHonestInput (w : ℕ) (o : Fin 3) (b : Bool) (hw : w < cap κ)
    {st : AuthGMWHybridState 3} {sub : AuthGMWSubState 3 cap κ ∅}
    (hb : HonestBase st sub) (hf : WireFresh w st sub) :
    AuthGMWRunsUnit cap κ ∅ st sub (envHonestInput κ w o b) fun st' sub' =>
      ∃ s : Fin 3 → Bool, xor3 s = b ∧ WireShared w (.input o) s st' sub' ∧
        (∀ i, (st'.party i).ready w = true) ∧ WireFrame w st st' sub sub' := by
  unfold envHonestInput envHonestInputStart
  refine AuthGMWRunsUnit.bind
    (AuthGMWRunsUnit.bind (runs_envHonestInputCmd w o b hw hb hf) fun _ _ hc =>
      runs_envHonestInputShare hw hc) ?_
  rintro st1 sub1 ⟨s, hxor, hs1, hrdy1, hlin1, hsf1, hfr1⟩
  have hb1 := hfr1.base hb
  refine AuthGMWRunsUnit.bind (runs_envHonestSync6 .share w (fun i _ => s i) hb1.wf hw trivial
    (fun i => hs1.shareCommitted i) (fun i _ _ => hs1.share i)
    (fun i j r _ _ => hsf1.syncMask i ⟨i, j, .share, w, r⟩ rfl trivial)
    (fun i j r _ _ => hsf1.pubCh ⟨i, j, .share, w, r⟩ rfl trivial)
    (fun i j r _ _ => hsf1.pubResp ⟨i, j, .share, w, r⟩ rfl trivial)
    (fun i j r _ _ => hsf1.syncVer j ⟨i, j, .share, w, r⟩ rfl trivial)
    (fun i _ _ => hs1.mhShare i) hs1.pShare
    (fun i j r _ hr => hsf1.mhMask i j .share r trivial trivial hr)
    (fun i j r _ hr => hsf1.pMask _ _ .share r trivial trivial hr)) fun st2 sub2 he => ?_
  obtain ⟨_, _, _, hparty⟩ := he.party
  have hlin2 : ∀ j, j ≠ o → ((pairSt sub2 (edge3 o j)).hcomAnd.hcom.bank (pairRoleOf j o)).opened
      (mpGMWPairLinIn κ w) = some false := fun j hjo =>
    he.pOpened _ _ _ false (fun r' ch hr' =>
      mpGMWPairLinIn_ne_pairCheck (k := .share) trivial hr' ch)
      (hlin1 j hjo)
  refine (runs_envHonestInputFinish hw (he.wireFrame.base hb1) (he.wireShared hs1)
    (fun i => by simpa only [hparty i] using hrdy1 i)
    (fun i j r hij hr => he.verified j i r hij.symm hr) hlin2).mono ?_
  rintro _ _ ⟨hs3, hrdy3, hfr3⟩
  exact ⟨s, hxor, hs3, hrdy3, (hfr1.trans he.wireFrame).trans hfr3⟩

end Phases

end Cslib.Crypto.Protocols.UC

end
