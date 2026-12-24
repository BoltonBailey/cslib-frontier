/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- upstream: candidate
module

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol
import CslibFrontier.Crypto.Protocols.UC.ComposeStep
import CslibFrontier.Crypto.Protocols.UC.KernelIntertwine
import CslibFrontier.Crypto.Protocols.UC.Norm
import CslibFrontier.Probability.Product
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Tactic.UpdateSimp

/-!
# Committed-AND Simulator Invariant and Hop 1 Intertwining

Defines the shared simulator/functionality state invariant `SimInv` (preserved by every step of
`midMachine`) and proves exact `0`-error kernel intertwining (`eval_exec_real_eq_mid`) between
the real execution of `comAndProtocol` and `midMachine`.

## Main definitions and results

* `CorruptChalInv`, `BankInv`, `SimInv`: per-party and joint invariant coupling `comAndSim` and
  `fHComAnd`.
* `simInv_init`, `simInv_mid_step`: `SimInv` holds initially and is preserved by `midMachine`.
* `eval_exec_real_eq_mid`: exact `0`-error equivalence of the real execution and `midMachine`.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability

attribute [com_and_simps]
  andRSlot_ne_andUSlot andLin1_not_user andLin2_not_user andLin1_ne_andLin2
  xorBits_andLin1 xorBits_andLin2
  ComAndHybridState.proverBits_setBit ComAndHybridState.proverProof_setBit
  ComAndHybridState.verifierProof_setBit ComAndHybridState.proverBits_setProver
  ComAndHybridState.proverProof_setProver ComAndHybridState.verifierProof_setProver
  ComAndHybridState.proverBits_setVerifier ComAndHybridState.proverProof_setVerifier
  ComAndHybridState.verifierProof_setVerifier
  ComAndSimState.simHCom_setBank ComAndSimState.simProver_setBank ComAndSimState.simVerifier_setBank
  ComAndSimState.simHCom_setProver ComAndSimState.simProver_setProver
  ComAndSimState.simVerifier_setProver ComAndSimState.simHCom_setVerifier
  ComAndSimState.simProver_setVerifier ComAndSimState.simVerifier_setVerifier
  syncProofPure_simVerifier syncProofPure_bits_of_corrupt
  syncSlotPure_simVerifier syncSlotPure_bits_of_corrupt
  syncUserOpenPure_simVerifier syncUserOpenPure_bits
  hcom2_stepInput_openLin_bits comAndHybrid_handle_corruptParty comAndSim_handle_inl

/-- Closed evaluation of the ideal execution `execMachine (fHComAnd cap).toProtocol (comAndSim cap)`
on a party-input query `.inl (i, x)`. -/
@[com_and_simps]
theorem closeEval_ideal_inl (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComAndInput) (sS : ComAndSimState) (sF : HComAndState) :
    Machine.closeEval
        (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
          (.inl (i, x))).run (sS, sF)) =
      if i ∈ C then PMF.pure (none, (sS, sF))
      else PMF.pure ((sF.stepInput i x).1, (sS, (sF.stepInput i x).2)) := by
  refine (closeEval_execMachine_ideal_inl (fHComAnd cap) (comAndSim cap) κ C i x (sS, sF)).trans ?_
  split_ifs
  · rfl
  · simp only [fHComAnd, StateT.run, ProbComp.eval_pure, PMF.pure_map]
    rfl

/-- Closed evaluation of `midMachine` on a non-`queryAnd` party-input query `.inl (i, x)`. -/
theorem closeEval_mid_inl_of_ne_queryAnd (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (i : Fin 2) (x : HComAndInput) (hne : ∀ a b d, x ≠ .queryAnd a b d)
    (sS : ComAndSimState) (sF : HComAndState) :
    Machine.closeEval (((midMachine cap κ C).handle (.inl (i, x))).run (sS, sF)) =
      if i ∈ C then PMF.pure (none, (sS, sF))
      else PMF.pure ((sF.stepInput i x).1, (sS, (sF.stepInput i x).2)) :=
  (congrArg (fun f => Machine.closeEval (f.run (sS, sF)))
    (midMachine_handle_inl_of_ne_queryAnd cap κ C i x hne)).trans
    (closeEval_ideal_inl cap κ C i x sS sF)

/-! ### Simulator invariant `SimInv` -/

/-- Well-formedness of a corrupted prover's active challenge `(idA, idB, es)` at target slot `idD`
against an honest verifier: user slots lie within `cap κ`, `es` has length `κ`, the ideal AND slot
is still `.idle`, and all user and auxiliary slots are committed in `bitsS`. -/
structure CorruptChalInv (cap : ℕ → ℕ) (κ : ℕ) (bitsS : ℕ → Option Bool) (aF : ℕ → AndSlotState)
    (idD idA idB : ℕ) (es : List Bool) : Prop where
  /-- First input slot lies within user capacity `cap κ`. -/
  idA_lt : idA < cap κ
  /-- Second input slot lies within user capacity `cap κ`. -/
  idB_lt : idB < cap κ
  /-- Target slot lies within user capacity `cap κ`. -/
  idD_lt : idD < cap κ
  /-- Challenge vector has length `κ`. -/
  es_len : es.length = κ
  /-- Ideal AND slot at `idD` is still `.idle`. -/
  and_idle : aF idD = .idle
  /-- Slot `idA` is committed in `bitsS`. -/
  bits_idA : (bitsS idA).isSome = true
  /-- Slot `idB` is committed in `bitsS`. -/
  bits_idB : (bitsS idB).isSome = true
  /-- Slot `idD` is committed in `bitsS`. -/
  bits_idD : (bitsS idD).isSome = true
  /-- All `2 * κ` auxiliary `[r]` and `[u]` slots for `idD` are committed in `bitsS`. -/
  bits_aux : ∀ r < κ, (bitsS (andRSlot (cap κ) κ idD r)).isSome = true ∧
    (bitsS (andUSlot (cap κ) κ idD r)).isSome = true

/-- Monotonicity of `CorruptChalInv` under monotone extensions of `bitsS`. -/
theorem CorruptChalInv.mono_bits {cap : ℕ → ℕ} {κ : ℕ} {bitsS bitsS' : ℕ → Option Bool}
    {aF : ℕ → AndSlotState} {idD idA idB : ℕ} {es : List Bool}
    (h : CorruptChalInv cap κ bitsS aF idD idA idB es)
    (hb : ∀ j, (bitsS j).isSome = true → (bitsS' j).isSome = true) :
    CorruptChalInv cap κ bitsS' aF idD idA idB es :=
  { h with
    bits_idA := hb _ h.bits_idA
    bits_idB := hb _ h.bits_idB
    bits_idD := hb _ h.bits_idD
    bits_aux := fun r hr => ⟨hb _ (h.bits_aux r hr).1, hb _ (h.bits_aux r hr).2⟩ }

/-- Per-sender state invariant coupling simulator bank `bS`, ideal bank `bF`, simulated prover
state `pS`, simulated verifier state `vS`, and ideal AND-slot table `aF`. -/
structure BankInv (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) (s : Fin 2)
    (bS bF : HComState) (pS : ℕ → SimProverState) (vS : ℕ → VerifierProofState)
    (aF : ℕ → AndSlotState) : Prop where
  /-- Simulated bank has extended capacity `extCap cap κ`. -/
  simCap : bS.cap = extCap cap κ
  /-- Ideal bank has user capacity `cap κ`. -/
  idealCap : bF.cap = cap κ
  /-- Simulated and ideal abort flags coincide. -/
  aborted_eq : bS.aborted = bF.aborted
  /-- Commitment delivery flags coincide on user slots `< cap κ`. -/
  comDel_user : ∀ id, id < cap κ → bS.comDelivered id = bF.comDelivered id
  /-- Linear-opening delivery flags coincide on user-only slot lists. -/
  openDel_user : ∀ ids, ids.all (· < cap κ) = true → bS.openDelivered ids = bF.openDelivered ids
  /-- Every committed slot in `bS` lies within `extCap cap κ`. -/
  simBits_lt : ∀ id, (bS.bits id).isSome = true → id < extCap cap κ
  /-- Every committed slot in `bF` lies within `cap κ`. -/
  idealBits_lt : ∀ id, (bF.bits id).isSome = true → id < cap κ
  /-- Every delivered commitment receipt in `bS` has a committed slot. -/
  comDel_bits : ∀ id, bS.comDelivered id = true → (bS.bits id).isSome = true
  /-- Every delivered opening in `bS` has a recorded opening value. -/
  openDel_opened : ∀ ids, bS.openDelivered ids = true → (bS.opened ids).isSome = true
  /-- Every delivered commitment receipt in `bF` has a committed slot. -/
  idealComDel_bits : ∀ id, bF.comDelivered id = true → (bF.bits id).isSome = true
  /-- Every delivered opening in `bF` has a recorded opening value. -/
  idealOpenDel_opened : ∀ ids, bF.openDelivered ids = true → (bF.opened ids).isSome = true
  /-- Every recorded opening in `bF` is on committed slots and equals their XOR. -/
  idealOpened_xor : ∀ ids v, bF.opened ids = some v →
    bF.allCommitted ids = true ∧ v = xorBits bF.bits ids
  /-- When `s ∈ C`, simulated and ideal committed bits coincide on user slots `< cap κ`. -/
  corrupt_bits : s ∈ C → ∀ id, id < cap κ → bS.bits id = bF.bits id
  /-- When `s ∈ C`, simulated and ideal openings coincide on user-only slot lists. -/
  corrupt_opened : s ∈ C → ∀ ids, ids.all (· < cap κ) = true → bS.opened ids = bF.opened ids
  /-- When `s ∈ C`, every opening in `bS` is on committed slots and equals their XOR. -/
  corrupt_opened_xor : s ∈ C → ∀ ids v, bS.opened ids = some v →
    bS.allCommitted ids = true ∧ v = xorBits bS.bits ids
  /-- When `s ∈ C`, simulated prover state stays `.idle`. -/
  corrupt_prover_idle : s ∈ C → ∀ idD, pS idD = .idle
  /-- When both `s ∈ C` and `1 - s ∈ C`, verifier and ideal AND slots stay `.idle`. -/
  corrupt_ver_both : s ∈ C → (1 - s) ∈ C → ∀ idD, vS idD = .idle ∧ aF idD = .idle
  /-- When `s ∈ C` and `1 - s ∉ C`, active challenges satisfy `CorruptChalInv`. -/
  corrupt_ver_chal : s ∈ C → (1 - s) ∉ C → ∀ idD idA idB es,
    vS idD = .challenged idA idB es → CorruptChalInv cap κ bS.bits aF idD idA idB es
  /-- When `s ∈ C` and `1 - s ∉ C`, an `.idle` verifier implies an `.idle` ideal AND slot. -/
  corrupt_ver_idle : s ∈ C → (1 - s) ∉ C → ∀ idD, vS idD = .idle → aF idD = .idle
  /-- When `s ∉ C`, every simulated user commitment is already committed in `bF`. -/
  honest_bits_sub : s ∉ C → ∀ id, id < cap κ →
    (bS.bits id).isSome = true → (bF.bits id).isSome = true
  /-- When `s ∉ C`, every simulated user opening matches `bF`. -/
  honest_opened_sub : s ∉ C → ∀ ids v, ids.all (· < cap κ) = true →
    bS.opened ids = some v → bF.opened ids = some v
  /-- When `s ∉ C`, ideal AND slots never abort. -/
  honest_and_no_abort : s ∉ C → ∀ idD, aF idD ≠ .aborted
  /-- When `s ∉ C`, pending or verified AND slots refer to valid user AND triples in `bF`. -/
  honest_and_valid : s ∉ C → ∀ idD idA idB,
    (aF idD = .pending idA idB ∨ aF idD = .verified idA idB) →
      idA < cap κ ∧ idB < cap κ ∧ idD < cap κ ∧ bitsAndHolds bF.bits idA idB idD = true
  /-- When `s ∉ C`, non-idle simulated prover proofs match pending or verified ideal AND slots. -/
  honest_prover_match : s ∉ C → ∀ idD idA idB,
    (pS idD = .committed idA idB ∨ ∃ es tBits, pS idD = .responded idA idB es tBits) →
      (aF idD = .pending idA idB ∨ aF idD = .verified idA idB)
  /-- When `s ∉ C`, responded proofs store length-`κ` challenge and opening vectors. -/
  honest_resp_len : s ∉ C → ∀ idD idA idB es tBits,
    pS idD = .responded idA idB es tBits → es.length = κ ∧ tBits.length = κ
  /-- When `s ∉ C`, committed slots `≥ cap κ` in `bS` are exactly auxiliary slots of active
  simulated proofs. -/
  honest_aux_bits : s ∉ C → ∀ id, cap κ ≤ id →
    ((bS.bits id).isSome = true ↔
      ∃ idD < cap κ, ∃ r < κ,
        (id = andRSlot (cap κ) κ idD r ∨ id = andUSlot (cap κ) κ idD r) ∧ pS idD ≠ .idle)
  /-- When `s ∉ C`, simulated `andLin2` openings never record `some true`. -/
  honest_aux_lin2_no_true : s ∉ C → ∀ idD idB r e t,
    bS.opened (andLin2 (cap κ) κ idD idB r e t) ≠ some true
  /-- When `s ∉ C`, simulated verifier slots never abort. -/
  honest_ver_no_abort : s ∉ C → ∀ idD, vS idD ≠ .aborted
  /-- When `s ∉ C` and `1 - s ∉ C`, simulated and ideal `.verified` states coincide. -/
  honest_ver_eq : s ∉ C → (1 - s) ∉ C → ∀ idD idA idB,
    vS idD = .verified idA idB ↔ aF idD = .verified idA idB
  /-- When `s ∉ C` and `1 - s ∉ C`, active challenges correspond to `.pending` ideal AND slots
  with length-`κ` challenge vectors. -/
  honest_ver_chal : s ∉ C → (1 - s) ∉ C → ∀ idD idA idB es,
    vS idD = .challenged idA idB es → aF idD = .pending idA idB ∧ es.length = κ
  /-- When `s ∉ C` and `1 - s ∈ C`, the simulated verifier stays `.idle` and ideal slots never
  verify. -/
  honest_ver_corrupt : s ∉ C → (1 - s) ∈ C → ∀ idD,
    vS idD = .idle ∧ ∀ idA idB, aF idD ≠ .verified idA idB

/-- Joint invariant coupling `comAndSim` and `fHComAnd` across both directional banks `s : Fin 2`.
-/
abbrev SimInv (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : ComAndSimState × HComAndState) : Prop :=
  ∀ s, BankInv cap κ C s (st.1.simHCom.bank s) (st.2.hcom.bank s)
    (st.1.simProver s) (st.1.simVerifier s) (st.2.andSlots s)

private theorem simInv_at {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS sS' : ComAndSimState} {sF sF' : HComAndState} (s₀ : Fin 2)
    (h : SimInv cap κ C (sS, sF))
    (hSame : ∀ s ≠ s₀,
      sS'.simHCom.bank s = sS.simHCom.bank s ∧ sF'.hcom.bank s = sF.hcom.bank s ∧
      sS'.simProver s = sS.simProver s ∧ sS'.simVerifier s = sS.simVerifier s ∧
      sF'.andSlots s = sF.andSlots s)
    (hAt : BankInv cap κ C s₀ (sS'.simHCom.bank s₀) (sF'.hcom.bank s₀)
      (sS'.simProver s₀) (sS'.simVerifier s₀) (sF'.andSlots s₀)) :
    SimInv cap κ C (sS', sF') := fun s => by
  rcases eq_or_ne s s₀ with rfl | ne
  · exact hAt
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hSame s ne
    simpa only [h1, h2, h3, h4, h5] using h s

theorem simInv_init (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    SimInv cap κ C ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ)) := by
  intro _
  refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩,
    ?_, fun _ _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ _ => ⟨rfl, fun _ _ h => by cases h⟩⟩ <;>
    simp [HComAndState.init, HCom2State.init]

private theorem hcom_update_bits_inv {b : HComState} {c id : ℕ} {v : Bool}
    (hlt : id < c) (hnone : (b.bits id).isNone = true)
    (hbits_lt : ∀ j, (b.bits j).isSome = true → j < c)
    (hcd : ∀ j, b.comDelivered j = true → (b.bits j).isSome = true)
    (hxor : ∀ l w, b.opened l = some w → b.allCommitted l = true ∧ w = xorBits b.bits l) :
    let b' : HComState := { b with bits := Function.update b.bits id (some v) }
    (∀ j, (b'.bits j).isSome = true → j < c) ∧
    (∀ j, b'.comDelivered j = true → (b'.bits j).isSome = true) ∧
    (∀ l w, b'.opened l = some w → b'.allCommitted l = true ∧ w = xorBits b'.bits l) :=
  ⟨fun j hb => by by_cases eq : j = id <;> simp_all,
   fun j hd => by by_cases eq : j = id <;> simp [eq, hcd j hd],
   fun l w ho =>
    let ⟨hall, hxw⟩ := hxor l w ho
    ⟨allCommitted_update_of_allCommitted hall,
      hxw.trans (xorBits_update_of_allCommitted hall hnone).symm⟩⟩

private theorem hcom_update_opened_inv {b : HComState} {ids : List ℕ}
    (hall : b.allCommitted ids = true)
    (hod : ∀ l, b.openDelivered l = true → (b.opened l).isSome = true)
    (hxor : ∀ l w, b.opened l = some w → b.allCommitted l = true ∧ w = xorBits b.bits l) :
    let b' : HComState :=
      { b with opened := Function.update b.opened ids (some (xorBits b.bits ids)) }
    (∀ l, b'.openDelivered l = true → (b'.opened l).isSome = true) ∧
    (∀ l w, b'.opened l = some w → b'.allCommitted l = true ∧ w = xorBits b'.bits l) :=
  ⟨fun l hd => by by_cases eq : l = ids <;> simp [eq, hod l hd],
   fun l w ho => by
    rcases eq_or_ne l ids with rfl | ne
    · exact ⟨hall, (Option.some.inj (by simpa using ho)).symm⟩
    · exact hxor l w (by simpa [ne] using ho)⟩

private theorem upd_deliv_inv {α : Type} [DecidableEq α] {d : α → Bool} {m : α → Option Bool}
    {k : α} (hk : (m k).isSome = true) (hd : ∀ x, d x = true → (m x).isSome = true) :
    ∀ x, Function.update d k true x = true → (m x).isSome = true := fun x hx => by
  by_cases eq : x = k <;> simp_all

private theorem upd_pred_eq {α β : Type} [DecidableEq α] {P : α → Prop} {f g : α → β} {k : α}
    {v : β} (hfg : ∀ x, P x → f x = g x) :
    (∀ x, P x → Function.update f k v x = Function.update g k v x) ∧
    (¬ P k → ∀ x, P x → Function.update f k v x = g x) :=
  ⟨fun x hx => by by_cases eq : x = k <;> simp [eq, hfg x hx],
   fun hnk x hx => by simpa [show x ≠ k from fun e => hnk (e ▸ hx)] using hfg x hx⟩

private theorem simInv_upd_honestSim {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2}
    (bS' : HComState) (pS' : ℕ → SimProverState)
    (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C)
    (hcap : bS'.cap = (sS.simHCom.bank sender).cap)
    (hcd : bS'.comDelivered = (sS.simHCom.bank sender).comDelivered)
    (hod : bS'.openDelivered = (sS.simHCom.bank sender).openDelivered)
    (hab : bS'.aborted = (sS.simHCom.bank sender).aborted)
    (hblt : ∀ i, (bS'.bits i).isSome = true → i < extCap cap κ)
    (hcdb : ∀ i, bS'.comDelivered i = true → (bS'.bits i).isSome = true)
    (hodo : ∀ l, bS'.openDelivered l = true → (bS'.opened l).isSome = true)
    (hbsub : ∀ i, i < cap κ → (bS'.bits i).isSome = true →
      ((sF.hcom.bank sender).bits i).isSome = true)
    (hosub : ∀ l w, l.all (· < cap κ) = true → bS'.opened l = some w →
      (sF.hcom.bank sender).opened l = some w)
    (hpm : ∀ d a b, (pS' d = .committed a b ∨ ∃ es ts, pS' d = .responded a b es ts) →
      sF.andSlots sender d = .pending a b ∨ sF.andSlots sender d = .verified a b)
    (hrl : ∀ d a b es ts, pS' d = .responded a b es ts → es.length = κ ∧ ts.length = κ)
    (haux : ∀ i, cap κ ≤ i → ((bS'.bits i).isSome = true ↔
      ∃ d < cap κ, ∃ r < κ,
        (i = andRSlot (cap κ) κ d r ∨ i = andUSlot (cap κ) κ d r) ∧ pS' d ≠ .idle))
    (hlin2 : ∀ d b r e t, bS'.opened (andLin2 (cap κ) κ d b r e t) ≠ some true) :
    SimInv cap κ C
      ({ sS with
          simHCom := { bank := Function.update sS.simHCom.bank sender bS' }
          simProver := Function.update sS.simProver sender pS' }, sF) := by
  refine simInv_at sender h (fun _ ne => by simp [ne]) ?_
  have h0 := h sender
  simp only [Function.update_self]
  exact
    { h0 with
      simCap := hcap.trans h0.simCap, aborted_eq := hab.trans h0.aborted_eq,
      comDel_user := fun id hid => (congrFun hcd id).trans (h0.comDel_user id hid),
      openDel_user := fun ids hids => (congrFun hod ids).trans (h0.openDel_user ids hids),
      simBits_lt := hblt, comDel_bits := hcdb, openDel_opened := hodo,
      corrupt_bits := fun hm => (hs hm).elim, corrupt_opened := fun hm => (hs hm).elim,
      corrupt_opened_xor := fun hm => (hs hm).elim, corrupt_prover_idle := fun hm => (hs hm).elim,
      corrupt_ver_both := fun hm => (hs hm).elim, corrupt_ver_chal := fun hm => (hs hm).elim,
      corrupt_ver_idle := fun hm => (hs hm).elim,
      honest_bits_sub := fun _ => hbsub, honest_opened_sub := fun _ => hosub,
      honest_prover_match := fun _ => hpm, honest_resp_len := fun _ => hrl,
      honest_aux_bits := fun _ => haux, honest_aux_lin2_no_true := fun _ => hlin2 }

private theorem simInv_syncUserOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {ids : List ℕ}
    (h : SimInv cap κ C (sS, sF)) :
    SimInv cap κ C (syncUserOpenPure C (cap κ) sender ids sS sF, sF) := by
  dsimp only [syncUserOpenPure]
  split_ifs with hg
  · exact h
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false] at hg
  cases ho : (sF.hcom.bank sender).opened ids with
  | none => exact h
  | some v =>
    have h0 := h sender
    simpa only [ComAndSimState.setBank, Function.update_eq_self] using simInv_upd_honestSim
      { sS.simHCom.bank sender with
        opened := Function.update (sS.simHCom.bank sender).opened ids (some v) }
      (sS.simProver sender) h hg.1.1 rfl rfl rfl rfl h0.simBits_lt h0.comDel_bits
      (fun l hd => by by_cases eq : l = ids <;> simp [eq, h0.openDel_opened l hd])
      (h0.honest_bits_sub hg.1.1)
      (fun l w hl hlo => by
        rcases eq_or_ne l ids with rfl | eq <;>
          [exact (Option.some.inj (by simpa using hlo)).symm ▸ ho;
           exact h0.honest_opened_sub hg.1.1 l w hl (by simpa [eq] using hlo)])
      (h0.honest_prover_match hg.1.1) (h0.honest_resp_len hg.1.1) (h0.honest_aux_bits hg.1.1)
      fun d b r e' t => by
        simpa [show andLin2 (cap κ) κ d b r e' t ≠ ids from fun eq =>
          Bool.false_ne_true ((andLin2_not_user ..).symm.trans (eq ▸ hg.1.2))] using
          h0.honest_aux_lin2_no_true hg.1.1 d b r e' t

theorem simInv_syncProof {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD : ℕ}
    (h : SimInv cap κ C (sS, sF)) :
    SimInv cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) := by
  dsimp only [syncProofPure]
  split_ifs with hg
  · exact h
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    not_or, not_not] at hg
  obtain ⟨⟨hs, hidle⟩, hidD⟩ := hg
  have h0 := h sender
  obtain ⟨hcap, hcd, hop, hod, hab, hbits⟩ :=
    markAuxCommitted_spec (sS.simHCom.bank sender) (cap κ) κ idD κ
  cases hslot : sF.andSlots sender idD with
  | idle | aborted => exact h
  | pending idA idB | verified idA idB =>
    simpa only [ComAndSimState.setProver, ComAndSimState.setBank, Function.update_self] using
      simInv_upd_honestSim (markAuxCommitted (sS.simHCom.bank sender) (cap κ) κ idD κ)
        (Function.update (sS.simProver sender) idD (.committed idA idB)) h hs hcap hcd hod hab
        (fun i hb => ((hbits i).mp hb).elim (h0.simBits_lt i)
          fun ⟨r, hr, h'⟩ => h'.elim (· ▸ andRSlot_lt hidD hr) (· ▸ andUSlot_lt hidD hr))
        (fun i hd => (hbits i).mpr (Or.inl (h0.comDel_bits i (hcd ▸ hd))))
        (fun l hd => hop ▸ h0.openDel_opened l (hod ▸ hd))
        (fun i hi hb => ((hbits i).mp hb).elim (h0.honest_bits_sub hs i hi) fun ⟨_, _, h'⟩ =>
          absurd hi (not_lt.mpr (h'.elim (· ▸ le_andRSlot ..) (· ▸ le_andUSlot ..))))
        (fun l w hl hlo => h0.honest_opened_sub hs l w hl (hop ▸ hlo))
        (fun d a b hp => by
          by_cases ed : d = idD <;>
            [simp_all; exact h0.honest_prover_match hs d a b (by simpa [ed] using hp)])
        (fun d a b es ts hr => by
          by_cases ed : d = idD <;>
            [simp [ed] at hr; exact h0.honest_resp_len hs d a b es ts (by simpa [ed] using hr)])
        (fun i hge => by
          rw [hbits, h0.honest_aux_bits hs i hge]
          exact ⟨fun h' => h'.elim (fun ⟨d, hd, r, hr, hs', hne⟩ =>
                ⟨d, hd, r, hr, hs', by by_cases ed : d = idD <;> simp_all⟩)
              fun ⟨r, hr, hs'⟩ => ⟨idD, hidD, r, hr, hs', by simp⟩,
            fun ⟨d, hd, r, hr, hs', hne⟩ => by
              by_cases ed : d = idD <;> [exact Or.inr ⟨r, hr, ed ▸ hs'⟩;
                exact Or.inl ⟨d, hd, r, hr, hs', by simpa [ed] using hne⟩]⟩)
        (fun d b r e' t => hop ▸ h0.honest_aux_lin2_no_true hs d b r e' t)

private theorem simInv_syncSlot {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {id : ℕ}
    (h : SimInv cap κ C (sS, sF)) :
    SimInv cap κ C (syncSlotPure C (cap κ) κ sender id sS sF, sF) := by
  dsimp only [syncSlotPure]
  split_ifs with hs hid haux
  · exact h
  · dsimp only [syncUserCommitPure]
    split_ifs with h1 h2
    · exact h
    · have h0 := h sender
      simpa only [ComAndSimState.setBank, Function.update_eq_self] using simInv_upd_honestSim
        { sS.simHCom.bank sender with
          bits := Function.update (sS.simHCom.bank sender).bits id (some false) }
        (sS.simProver sender) h hs rfl rfl rfl rfl
        (fun i hb => by
          rcases eq_or_ne i id with rfl | eq <;> [exact lt_of_lt_of_le hid (le_extCap cap κ);
            exact h0.simBits_lt i (by simpa [eq] using hb)])
        (fun i hd => by by_cases eq : i = id <;> simp [eq, h0.comDel_bits i hd]) h0.openDel_opened
        (fun i hi hb => by
          rcases eq_or_ne i id with rfl | eq <;>
            [exact h2; exact h0.honest_bits_sub hs i hi (by simpa [eq] using hb)])
        (h0.honest_opened_sub hs) (h0.honest_prover_match hs) (h0.honest_resp_len hs)
        (fun i hge => by
          simpa only [Function.update_of_ne (show i ≠ id by omega)] using
            h0.honest_aux_bits hs i hge)
        (h0.honest_aux_lin2_no_true hs)
    · exact h
  · exact simInv_syncProof h
  · exact h

private theorem simInv_deliverChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD idA idB : ℕ}
    {es tBits : List Bool} (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C)
    (hp : sS.simProver sender idD = .committed idA idB)
    (hes : es.length = κ) (hts : tBits.length = κ) :
    SimInv cap κ C
      (((sS.setBank sender
          (recordAuxOpen (sS.simHCom.bank sender) (cap κ) κ idD idA idB es tBits κ)).setProver
        sender idD (.responded idA idB es tBits)), sF) := by
  have h0 := h sender
  have hslot := h0.honest_prover_match hs idD idA idB (Or.inl hp)
  obtain ⟨hcap, hbits, hcd, hod, hab, huser, hmono, hno⟩ :=
    recordAuxOpen_spec (sS.simHCom.bank sender) (cap κ) κ idD idA idB es tBits κ
  simpa only [ComAndSimState.setProver, ComAndSimState.setBank, Function.update_self] using
    simInv_upd_honestSim
      (recordAuxOpen (sS.simHCom.bank sender) (cap κ) κ idD idA idB es tBits κ)
      (Function.update (sS.simProver sender) idD (.responded idA idB es tBits)) h hs
      hcap hcd hod hab (fun i hb => h0.simBits_lt i (hbits ▸ hb))
      (fun i hd => hbits ▸ h0.comDel_bits i (hcd ▸ hd))
      (fun l hd => hmono l (h0.openDel_opened l (hod ▸ hd)))
      (fun i hi hb => h0.honest_bits_sub hs i hi (hbits ▸ hb))
      (fun l w hl hlo => h0.honest_opened_sub hs l w hl (huser l hl ▸ hlo))
      (fun d a b hpr => by
        by_cases ed : d = idD <;>
          [simp_all; exact h0.honest_prover_match hs d a b (by simpa [ed] using hpr)])
      (fun d a b es' ts' hr => by
        by_cases ed : d = idD <;>
          [simp_all; exact h0.honest_resp_len hs d a b es' ts' (by simpa [ed] using hr)])
      (fun i hge => by
        rw [hbits, h0.honest_aux_bits hs i hge]
        exact exists_congr fun d => and_congr_right fun _ => exists_congr fun r =>
          and_congr_right fun _ => and_congr_right fun _ => by
            by_cases ed : d = idD <;> simp [ed, hp])
      (fun d b r e' t => hno d b r e' t (h0.honest_aux_lin2_no_true hs d b r e' t))

private theorem simInv_honestInput {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {i : Fin 2} {x : HComAndInput}
    (h : SimInv cap κ C (sS, sF)) (hi : i ∉ C) (hne : ∀ a b d, x ≠ .queryAnd a b d) :
    SimInv cap κ C (sS, (sF.stepInput i x).2) := by
  have h0 := h i
  dsimp only at h0
  cases x with
  | commit id b =>
    dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    split_ifs with hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq, h0.idealCap] at hg
      have hu := hcom_update_bits_inv (v := b) hg.1 hg.2
        h0.idealBits_lt h0.idealComDel_bits h0.idealOpened_xor
      refine simInv_at i h (fun _ ne => by simp [ne]) (by
        simp only [Function.update_self]
        exact { h0 with
          idealBits_lt := hu.1, idealComDel_bits := hu.2.1, idealOpened_xor := hu.2.2,
          corrupt_bits := fun hm => (hi hm).elim,
          honest_bits_sub := fun hns j hj hb => by
            by_cases eq : j = id <;> simp [eq, h0.honest_bits_sub hns j hj hb]
          honest_and_valid := fun hns d a b' hs =>
            let ⟨h1, h2, h3, h4⟩ := h0.honest_and_valid hns d a b' hs
            ⟨h1, h2, h3, bitsAndHolds_update_of_isNone h4 hg.2⟩ })
    · simpa only [Function.update_eq_self] using h
  | openLin ids =>
    dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    split_ifs with hall
    · have hu := hcom_update_opened_inv hall h0.idealOpenDel_opened h0.idealOpened_xor
      refine simInv_at i h (fun _ ne => by simp [ne]) (by
        simp only [Function.update_self]
        exact { h0 with
          idealOpenDel_opened := hu.1, idealOpened_xor := hu.2,
          corrupt_opened := fun hm => (hi hm).elim,
          honest_opened_sub := fun hns l v hl hlo => by
            have ho := h0.honest_opened_sub hns l v hl hlo
            rcases eq_or_ne l ids with rfl | eq <;> simp [*, (h0.idealOpened_xor _ _ ho).2.symm] })
    · simpa only [Function.update_eq_self] using h
  | proveAnd idA idB idD =>
    dsimp only [HComAndState.stepInput]
    split_ifs with hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨_, _, ha, hb, hd⟩ := exists_bits_of_bitsAndHolds hg.2
      refine simInv_at i h (fun _ ne => by simp [HComAndState.setAnd, ne]) (by
        simp only [HComAndState.setAnd, Function.update_self]
        exact { h0 with
          corrupt_ver_both := fun hm => (hi hm).elim, corrupt_ver_chal := fun hm => (hi hm).elim,
          corrupt_ver_idle := fun hm => (hi hm).elim,
          honest_and_no_abort := fun hns d => by
            by_cases ed : d = idD <;> simp [ed, h0.honest_and_no_abort hns d]
          honest_and_valid := fun hns d a b hs => by
            rcases eq_or_ne d idD with rfl | ed
            · rcases (by simpa using hs : idA = a ∧ idB = b) with ⟨rfl, rfl⟩
              exact ⟨h0.idealBits_lt _ (by simp [ha]), h0.idealBits_lt _ (by simp [hb]),
                h0.idealBits_lt _ (by simp [hd]), hg.2⟩
            · exact h0.honest_and_valid hns d a b (by simpa [ed] using hs)
          honest_prover_match := fun hns d a b hp => by
            have := h0.honest_prover_match hns d a b hp
            by_cases ed : d = idD <;> simp_all [hg.1]
          honest_ver_eq := fun hns hv d a b => by
            by_cases ed : d = idD <;> simp [ed, hg.1, h0.honest_ver_eq hns hv]
          honest_ver_chal := fun hns hv d a b es hc => by
            have := h0.honest_ver_chal hns hv d a b es hc
            by_cases ed : d = idD <;> simp_all [hg.1]
          honest_ver_corrupt := fun hns hv d => ⟨(h0.honest_ver_corrupt hns hv d).1, fun _ _ => by
            by_cases ed : d = idD <;> simp [ed, (h0.honest_ver_corrupt hns hv d).2]⟩ })
    · exact h
  | queryCommit _ | queryOpen _ => simpa only [HComAndState.stepInput] using h
  | queryAnd a b d => exact (hne a b d rfl).elim

theorem simInv_sendChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idA idB idD : ℕ} {es : List Bool}
    (h : SimInv cap κ C (sS, sF)) (hv : (1 - sender) ∉ C)
    (hidle : sS.simVerifier sender idD = .idle)
    (hA : idA < cap κ) (hB : idB < cap κ) (hD : idD < cap κ)
    (hauth : sender ∉ C → (sS.simProver sender idD).ann? = some (idA, idB))
    (hcA : (sS.simHCom.bank sender).comDelivered idA = true)
    (hcB : (sS.simHCom.bank sender).comDelivered idB = true)
    (hcD : (sS.simHCom.bank sender).comDelivered idD = true)
    (haux : evalCheckAuxCom (sS.simHCom.bank sender) (cap κ) κ idD κ = true)
    (hes : es.length = κ) :
    SimInv cap κ C (sS.setVerifier sender idD (.challenged idA idB es), sF) := by
  refine simInv_at sender h (fun _ ne => by simp [ne]) ?_
  have h0 := h sender
  simp only [com_and_simps, Function.update_self]
  exact { h0 with
    corrupt_ver_both := fun _ hvs => (hv hvs).elim
    corrupt_ver_chal := fun hm hvs d a b es' hc => by
      rcases eq_or_ne d idD with rfl | ed
      · rcases (by simpa using hc : idA = a ∧ idB = b ∧ es = es') with ⟨rfl, rfl, rfl⟩
        have haux' := (evalCheckAuxCom_iff _ _ _ _ _).mp haux
        exact ⟨hA, hB, hD, hes, h0.corrupt_ver_idle hm hvs _ hidle,
          h0.comDel_bits _ hcA, h0.comDel_bits _ hcB, h0.comDel_bits _ hcD,
          fun r hr => ⟨h0.comDel_bits _ (haux' r hr).1, h0.comDel_bits _ (haux' r hr).2⟩⟩
      · exact h0.corrupt_ver_chal hm hvs d a b es' (by simpa [ed] using hc)
    corrupt_ver_idle := fun hm hvs d hi' => by
      by_cases ed : d = idD <;>
        [simp [ed] at hi'; exact h0.corrupt_ver_idle hm hvs d (by simpa [ed] using hi')]
    honest_ver_no_abort := fun hns d => by
      by_cases ed : d = idD <;> simp [ed, h0.honest_ver_no_abort hns d]
    honest_ver_eq := fun hns hvs d a b => by
      by_cases ed : d = idD <;> simpa [ed, hidle] using h0.honest_ver_eq hns hvs d a b
    honest_ver_chal := fun hns hvs d a b es' hc => by
      rcases eq_or_ne d idD with rfl | ed
      · rcases (by simpa using hc : idA = a ∧ idB = b ∧ es = es') with ⟨rfl, rfl, rfl⟩
        have hann := hauth hns
        have hslot : sF.andSlots sender d = .pending idA idB ∨
            sF.andSlots sender d = .verified idA idB := by
          cases hpr : sS.simProver sender d <;>
            simp only [hpr, SimProverState.ann?, reduceCtorEq, Option.some.injEq,
              Prod.mk.injEq] at hann
          · exact h0.honest_prover_match hns d _ _ (Or.inl (hann.1 ▸ hann.2 ▸ hpr))
          · exact h0.honest_prover_match hns d _ _ (Or.inr ⟨_, _, hann.1 ▸ hann.2 ▸ hpr⟩)
        exact hslot.elim (⟨·, hes⟩) fun hver =>
          absurd ((h0.honest_ver_eq hns hvs d idA idB).mpr hver) (by simp [hidle])
      · exact h0.honest_ver_chal hns hvs d a b es' (by simpa [ed] using hc)
    honest_ver_corrupt := fun _ hvs => (hv hvs).elim }

section SimInvPrivate

variable {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {sS : ComAndSimState} {sF : HComAndState}

private theorem setAnd_preserves (sF : HComAndState) (sender : Fin 2) (idD : ℕ) (v : AndSlotState) :
    (sF.setAnd sender idD v).hcom = sF.hcom ∧
      ∀ s d, (s, d) ≠ (sender, idD) → (sF.setAnd sender idD v).andSlots s d = sF.andSlots s d :=
  ⟨rfl, fun s d hne => by by_cases es : s = sender <;> simp_all [HComAndState.setAnd]⟩

private theorem stepBackdoor_abortAnd_preserves (sF : HComAndState) (sender : Fin 2) (idD : ℕ) :
    (sF.stepBackdoor (.abortAnd sender idD)).2.hcom = sF.hcom ∧
      ∀ s d, (s, d) ≠ (sender, idD) →
        (sF.stepBackdoor (.abortAnd sender idD)).2.andSlots s d = sF.andSlots s d := by
  dsimp only [HComAndState.stepBackdoor]
  cases sF.andSlots sender idD <;> first | exact setAnd_preserves .. | exact ⟨rfl, fun _ _ _ => rfl⟩

private theorem stepCorruptAccept_preserves (sF : HComAndState) (sender : Fin 2) (idA idB idD : ℕ) :
    let sF' := ((sF.stepInput sender (.proveAnd idA idB idD)).2.stepBackdoor
      (.deliverAnd sender idD)).2
    sF'.hcom = sF.hcom ∧ ∀ s d, (s, d) ≠ (sender, idD) → sF'.andSlots s d = sF.andSlots s d := by
  have hP : (sF.stepInput sender (.proveAnd idA idB idD)).2.hcom = sF.hcom ∧
      ∀ s d, (s, d) ≠ (sender, idD) →
        (sF.stepInput sender (.proveAnd idA idB idD)).2.andSlots s d = sF.andSlots s d := by
    dsimp only [HComAndState.stepInput]
    split_ifs <;> first | exact setAnd_preserves .. | exact ⟨rfl, fun _ _ _ => rfl⟩
  have hD (t : HComAndState) : (t.stepBackdoor (.deliverAnd sender idD)).2.hcom = t.hcom ∧
      ∀ s d, (s, d) ≠ (sender, idD) →
        (t.stepBackdoor (.deliverAnd sender idD)).2.andSlots s d = t.andSlots s d := by
    dsimp only [HComAndState.stepBackdoor]
    split_ifs <;> try exact ⟨rfl, fun _ _ _ => rfl⟩
    cases t.andSlots sender idD <;>
      first | exact setAnd_preserves .. | exact ⟨rfl, fun _ _ _ => rfl⟩
  exact ⟨(hD _).1.trans hP.1, fun s d hne => ((hD _).2 s d hne).trans (hP.2 s d hne)⟩

private theorem simInv_finishVerify_corrupt {sF' : HComAndState} {sender : Fin 2} {idD : ℕ}
    {vSt : VerifierProofState}
    (h : SimInv cap κ C (sS, sF)) (hm : sender ∈ C) (hv : (1 - sender) ∉ C)
    (hnotIdle : vSt ≠ .idle) (hnotChal : ∀ a b es, vSt ≠ .challenged a b es)
    (hhc : sF'.hcom = sF.hcom)
    (hand : ∀ s d, (s, d) ≠ (sender, idD) → sF'.andSlots s d = sF.andSlots s d) :
    SimInv cap κ C (sS.setVerifier sender idD vSt, sF') := by
  refine simInv_at sender h (fun s ne => ⟨rfl, hhc ▸ rfl, rfl, by simp [ne],
    funext fun d => hand s d (by simp [ne])⟩) ?_
  have h0 := h sender
  simp only [com_and_simps, hhc, Function.update_self]
  exact
    { h0 with
      corrupt_ver_both := fun _ hvs => (hv hvs).elim,
      corrupt_ver_chal := fun hms hvs d a b es hc => by
        by_cases ed : d = idD
        · exact (hnotChal a b es (by simpa [ed] using hc)).elim
        · exact { h0.corrupt_ver_chal hms hvs d a b es (by simpa [ed] using hc) with
            and_idle := (hand sender d (by simp [ed])).trans
              (h0.corrupt_ver_chal hms hvs d a b es (by simpa [ed] using hc)).and_idle }
      corrupt_ver_idle := fun hms hvs d hi' => by
        by_cases ed : d = idD <;>
          [exact (hnotIdle (by simpa [ed] using hi')).elim;
           exact (hand sender d (by simp [ed])).trans
             (h0.corrupt_ver_idle hms hvs d (by simpa [ed] using hi'))]
      honest_and_no_abort := fun hns => (hns hm).elim,
      honest_and_valid := fun hns => (hns hm).elim, honest_prover_match := fun hns => (hns hm).elim,
      honest_ver_no_abort := fun hns => (hns hm).elim, honest_ver_eq := fun hns => (hns hm).elim,
      honest_ver_chal := fun hns => (hns hm).elim, honest_ver_corrupt := fun hns => (hns hm).elim }

private theorem simInv_finishVerify_honest {sender : Fin 2} {idD idA idB : ℕ} {es : List Bool}
    (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C) (hv : (1 - sender) ∉ C)
    (hc : sS.simVerifier sender idD = .challenged idA idB es) :
    SimInv cap κ C
      (sS.setVerifier sender idD (.verified idA idB),
        sF.setAnd sender idD (.verified idA idB)) := by
  refine simInv_at sender h (fun _ ne => by simp [HComAndState.setAnd, ne]) ?_
  have h0 := h sender
  have hpend := (h0.honest_ver_chal hs hv idD idA idB es hc).1
  simp only [com_and_simps, HComAndState.setAnd, Function.update_self]
  exact
    { h0 with
      corrupt_ver_both := fun hm => (hs hm).elim, corrupt_ver_chal := fun hm => (hs hm).elim,
      corrupt_ver_idle := fun hm => (hs hm).elim,
      honest_and_no_abort := fun hns d => by
        by_cases ed : d = idD <;> simp [ed, h0.honest_and_no_abort hns d]
      honest_and_valid := fun hns d a b hslot => by
        rcases eq_or_ne d idD with rfl | ed
        · rcases (by simpa using hslot : idA = a ∧ idB = b) with ⟨rfl, rfl⟩
          exact h0.honest_and_valid hs d idA idB (Or.inl hpend)
        · exact h0.honest_and_valid hns d a b (by simpa [ed] using hslot)
      honest_prover_match := fun hns d a b hp => by
        have := h0.honest_prover_match hns d a b hp
        by_cases ed : d = idD <;> simp_all
      honest_ver_no_abort := fun hns d => by
        by_cases ed : d = idD <;> simp [ed, h0.honest_ver_no_abort hns d]
      honest_ver_eq := fun hns hvs d a b => by
        by_cases ed : d = idD <;> simp [ed, h0.honest_ver_eq hns hvs d a b]
      honest_ver_chal := fun hns hvs d a b es' hc' => by
        by_cases ed : d = idD <;>
          [simp [ed] at hc';
           simpa [ed] using h0.honest_ver_chal hns hvs d a b es' (by simpa [ed] using hc')]
      honest_ver_corrupt := fun _ hvs => (hv hvs).elim }

private theorem simInv_corruptCommit {i : Fin 2} {id : ℕ} {b : Bool}
    (h : SimInv cap κ C (sS, sF)) (hi : i ∈ C) :
    SimInv cap κ C
      ({ sS with simHCom := (sS.simHCom.stepInput i (.commit id b)).2 },
        if id < cap κ then (sF.stepInput i (.commit id b)).2 else sF) := by
  have h0 := h i
  dsimp only at h0
  have hvc : ∀ (hm : i ∈ C) (hv : (1 - i) ∉ C) d a b' es,
      sS.simVerifier i d = .challenged a b' es →
      CorruptChalInv cap κ (Function.update (sS.simHCom.bank i).bits id (some b))
        (sF.andSlots i) d a b' es := fun hm hv d a b' es hc =>
    (h0.corrupt_ver_chal hm hv d a b' es hc).mono_bits fun j hj => by
      by_cases eq : j = id <;> simp [eq, hj]
  refine simInv_at i h
    (fun _ ne => by split_ifs <;> simp [HComAndState.stepInput, HCom2State.stepInput, ne]) ?_
  by_cases hlt : id < cap κ <;> simp only [hlt, ↓reduceIte, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepSender, Function.update_self]
  · have hext : id < extCap cap κ := lt_of_lt_of_le hlt (le_extCap cap κ)
    have hltS : id < (sS.simHCom.bank i).cap := h0.simCap.symm ▸ hext
    have hltF : id < (sF.hcom.bank i).cap := h0.idealCap.symm ▸ hlt
    simp only [hltS, hltF, decide_true, Bool.true_and, ← h0.corrupt_bits hi id hlt]
    split_ifs with hnoneS
    · obtain ⟨hs_lt, hs_cd, hs_xor⟩ := hcom_update_bits_inv (v := b) hext hnoneS
        h0.simBits_lt h0.comDel_bits (h0.corrupt_opened_xor hi)
      obtain ⟨hf_lt, hf_cd, hf_xor⟩ := hcom_update_bits_inv (v := b) hlt
        (h0.corrupt_bits hi id hlt ▸ hnoneS) h0.idealBits_lt h0.idealComDel_bits h0.idealOpened_xor
      exact { h0 with
        simBits_lt := hs_lt, idealBits_lt := hf_lt, comDel_bits := hs_cd,
        idealComDel_bits := hf_cd, idealOpened_xor := hf_xor,
        corrupt_bits := fun hm => (upd_pred_eq (h0.corrupt_bits hm)).1,
        corrupt_opened_xor := fun _ => hs_xor, corrupt_ver_chal := hvc,
        honest_bits_sub := fun hns => (hns hi).elim, honest_and_valid := fun hns => (hns hi).elim,
        honest_aux_bits := fun hns => (hns hi).elim }
    · exact h0
  · split_ifs with hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq, h0.simCap] at hg
      obtain ⟨hs_lt, hs_cd, hs_xor⟩ := hcom_update_bits_inv (v := b) hg.1 hg.2
        h0.simBits_lt h0.comDel_bits (h0.corrupt_opened_xor hi)
      exact { h0 with
        simBits_lt := hs_lt, comDel_bits := hs_cd,
        corrupt_bits := fun hm => (upd_pred_eq (h0.corrupt_bits hm)).2 hlt,
        corrupt_opened_xor := fun _ => hs_xor, corrupt_ver_chal := hvc,
        honest_bits_sub := fun hns => (hns hi).elim, honest_aux_bits := fun hns => (hns hi).elim }
    · exact h0

private theorem simInv_corruptOpen {i : Fin 2} {ids : List ℕ}
    (h : SimInv cap κ C (sS, sF)) (hi : i ∈ C) :
    SimInv cap κ C
      ({ sS with simHCom := (sS.simHCom.stepInput i (.openLin ids)).2 },
        if ids.all (· < cap κ) then (sF.stepInput i (.openLin ids)).2 else sF) := by
  have h0 := h i
  dsimp only at h0
  refine simInv_at i h
    (fun _ ne => by split_ifs <;> simp [HComAndState.stepInput, HCom2State.stepInput, ne]) ?_
  cases hu : ids.all (· < cap κ) <;> simp only [Bool.false_eq_true, ↓reduceIte,
    HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender, Function.update_self]
  · split_ifs with hallS
    · obtain ⟨hs_od, hs_xor⟩ :=
        hcom_update_opened_inv hallS h0.openDel_opened (h0.corrupt_opened_xor hi)
      exact { h0 with
        openDel_opened := hs_od, corrupt_opened_xor := fun _ => hs_xor,
        corrupt_opened := fun hm => (upd_pred_eq (h0.corrupt_opened hm)).2 (by simp [hu]),
        honest_opened_sub := fun hns => (hns hi).elim,
        honest_aux_lin2_no_true := fun hns => (hns hi).elim }
    · exact h0
  · have hEq : ∀ j ∈ ids, (sS.simHCom.bank i).bits j = (sF.hcom.bank i).bits j := fun j hj =>
      h0.corrupt_bits hi j (by simpa using List.all_eq_true.mp hu j hj)
    have hallEq : (sS.simHCom.bank i).allCommitted ids = (sF.hcom.bank i).allCommitted ids :=
      allCommitted_congr fun j hj => congrArg Option.isSome (hEq j hj)
    simp only [← hallEq]
    split_ifs with hallS
    · obtain ⟨hs_od, hs_xor⟩ :=
        hcom_update_opened_inv hallS h0.openDel_opened (h0.corrupt_opened_xor hi)
      obtain ⟨hf_od, hf_xor⟩ :=
        hcom_update_opened_inv (hallEq ▸ hallS) h0.idealOpenDel_opened h0.idealOpened_xor
      exact { h0 with
        openDel_opened := hs_od, idealOpenDel_opened := hf_od, idealOpened_xor := hf_xor,
        corrupt_opened_xor := fun _ => hs_xor,
        corrupt_opened := fun hm l hl => by
          by_cases eq : l = ids <;> simp [eq, xorBits_congr hEq, h0.corrupt_opened hm l hl]
        honest_opened_sub := fun hns => (hns hi).elim,
        honest_aux_lin2_no_true := fun hns => (hns hi).elim }
    · exact h0

private theorem syncSlotPure_bits_isSome_eq {sender : Fin 2} {id : ℕ}
    (h : SimInv cap κ C (sS, sF)) (hid : id < cap κ) :
    (((syncSlotPure C (cap κ) κ sender id sS sF).simHCom.bank sender).bits id).isSome =
      ((sF.hcom.bank sender).bits id).isSome := by
  have h0 := h sender
  dsimp only [syncSlotPure]
  by_cases hm : sender ∈ C
  · simpa only [hm, ↓reduceIte] using h0.corrupt_bits hm id hid ▸ rfl
  · simp only [hm, hid, ↓reduceIte, syncUserCommitPure]
    split_ifs with h1 h2
    · exact h1.trans (h0.honest_bits_sub hm id hid h1).symm
    · simp [h2]
    · simp [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2]

private theorem syncUserOpenPure_opened_eq {sender : Fin 2} {ids : List ℕ}
    (h : SimInv cap κ C (sS, sF)) (hu : ids.all (· < cap κ) = true) :
    ((syncUserOpenPure C (cap κ) sender ids sS sF).simHCom.bank sender).opened ids =
      (sF.hcom.bank sender).opened ids := by
  have h0 := h sender
  dsimp only [syncUserOpenPure]
  by_cases hm : sender ∈ C
  · simpa only [hm, decide_true, Bool.true_or, ↓reduceIte] using h0.corrupt_opened hm ids hu
  · simp only [hm, decide_false, hu, Bool.not_true, Bool.false_or]
    cases h1 : (sS.simHCom.bank sender).opened ids with
    | some v =>
      simp only [Option.isSome_some, ↓reduceIte, h1]
      exact (h0.honest_opened_sub hm ids v hu h1).symm
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      cases (sF.hcom.bank sender).opened ids <;> simp [h1]

private theorem simInv_deliverCommit {sender : Fin 2} {id : ℕ} (h : SimInv cap κ C (sS, sF)) :
    let s1 := syncSlotPure C (cap κ) κ sender id sS sF
    SimInv cap κ C
      ({ s1 with simHCom := (s1.simHCom.stepBackdoor ⟨sender, .deliverCommit id⟩).2 },
        if id < cap κ then (sF.stepBackdoor (.hcom ⟨sender, .deliverCommit id⟩)).2 else sF) := by
  intro s1
  have h1 : SimInv cap κ C (s1, sF) := simInv_syncSlot (sender := sender) (id := id) h
  have h0 := h1 sender
  dsimp only at h0
  refine simInv_at sender h1
    (fun _ ne => by split_ifs <;> simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, ne]) ?_
  by_cases hlt : id < cap κ <;> simp only [hlt, ↓reduceIte, HComAndState.stepBackdoor,
    HCom2State.stepBackdoor, HComState.stepBackdoor, Function.update_self]
  · have hbeq := syncSlotPure_bits_isSome_eq (sender := sender) h hlt
    simp only [← h0.aborted_eq, ← hbeq]
    split_ifs with hg
    · have hsb := ((Bool.and_eq_true _ _).mp hg).2
      exact { h0 with
        aborted_eq := rfl, comDel_bits := upd_deliv_inv hsb h0.comDel_bits,
        comDel_user := (upd_pred_eq h0.comDel_user).1,
        idealComDel_bits := upd_deliv_inv (hbeq ▸ hsb) h0.idealComDel_bits }
    · exact h0
  · split_ifs with hg
    · exact { h0 with
        comDel_bits := upd_deliv_inv ((Bool.and_eq_true _ _).mp hg).2 h0.comDel_bits,
        comDel_user := (upd_pred_eq h0.comDel_user).2 hlt }
    · exact h0

private theorem simInv_deliverOpen {sender : Fin 2} {ids : List ℕ} (h : SimInv cap κ C (sS, sF)) :
    let s1 := syncUserOpenPure C (cap κ) sender ids sS sF
    SimInv cap κ C
      ({ s1 with simHCom := (s1.simHCom.stepBackdoor ⟨sender, .deliverOpen ids⟩).2 },
        if ids.all (· < cap κ) then (sF.stepBackdoor (.hcom ⟨sender, .deliverOpen ids⟩)).2
        else sF) := by
  intro s1
  have h1 : SimInv cap κ C (s1, sF) := simInv_syncUserOpen (sender := sender) (ids := ids) h
  have h0 := h1 sender
  dsimp only at h0
  refine simInv_at sender h1
    (fun _ ne => by split_ifs <;> simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, ne]) ?_
  cases hu : ids.all (· < cap κ) <;> simp only [Bool.false_eq_true, ↓reduceIte,
    HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
    Function.update_self]
  · split_ifs with hg
    · exact { h0 with
        openDel_opened := upd_deliv_inv ((Bool.and_eq_true _ _).mp hg).2 h0.openDel_opened,
        openDel_user := (upd_pred_eq h0.openDel_user).2 (by simp [hu]) }
    · exact h0
  · have hoeq := syncUserOpenPure_opened_eq (sender := sender) h hu
    simp only [← h0.aborted_eq, ← hoeq]
    split_ifs with hg
    · have hso := ((Bool.and_eq_true _ _).mp hg).2
      exact { h0 with
        aborted_eq := rfl, openDel_opened := upd_deliv_inv hso h0.openDel_opened,
        openDel_user := (upd_pred_eq h0.openDel_user).1,
        idealOpenDel_opened := upd_deliv_inv (hoeq ▸ hso) h0.idealOpenDel_opened }
    · exact h0

private theorem simInv_abort {sender : Fin 2} (h : SimInv cap κ C (sS, sF)) :
    SimInv cap κ C
      ({ sS with simHCom := (sS.simHCom.stepBackdoor ⟨sender, .abort⟩).2 },
        (sF.stepBackdoor (.hcom ⟨sender, .abort⟩)).2) := by
  refine simInv_at sender h (fun _ ne => by simp [HComAndState.stepBackdoor,
    HCom2State.stepBackdoor, ne]) ?_
  have h0 := h sender
  simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
    Function.update_self]
  exact { h0 with aborted_eq := rfl }

private theorem simInv_of_pure {α : Type}
    {y : α × (ComAndSimState × HComAndState)} {r : α} {st' : ComAndSimState × HComAndState}
    (hy : y ∈ (PMF.pure (r, st')).support) (h' : SimInv cap κ C st') :
    SimInv cap κ C y.2 := by
  supp_cases hy
  exact h'

private theorem simInv_mid_finishVerify {sender : Fin 2} {idD : ℕ} (h : SimInv cap κ C (sS, sF))
    {y : RoutedNetR HComAndOutput ComAndFullNetR × (ComAndSimState × HComAndState)}
    (hy : y ∈ (Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
        (.inr (.inr (.inl (.finishVerify sender idD))))).run (sS, sF))).support) :
    SimInv cap κ C y.2 := by
  rw [closeEval_ideal_finishVerify] at hy
  by_cases hv : (1 - sender) ∈ C <;> simp only [hv, ↓reduceIte] at hy
  · exact simInv_of_pure hy h
  cases hvs : sS.simVerifier sender idD <;> simp only [hvs] at hy <;> try exact simInv_of_pure hy h
  rename_i idA idB es
  cases hab : (sS.simHCom.bank sender).aborted <;>
    simp only [hab, Bool.false_eq_true, ↓reduceIte] at hy <;> try exact simInv_of_pure hy h
  cases hev : evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es κ <;>
    simp only [hev] at hy <;> try exact simInv_of_pure hy h
  · by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte] at hy <;> supp_cases hy
    · have hC := stepCorruptAccept_preserves sF sender idA idB idD
      exact simInv_finishVerify_corrupt h hm hv (by simp) (by simp) hC.1 hC.2
    · have hpend : sF.andSlots sender idD = .pending idA idB :=
        ((h sender).honest_ver_chal hm hv idD idA idB es hvs).1
      have habF : (sF.hcom.bank sender).aborted = false := (h sender).aborted_eq ▸ hab
      simpa only [HComAndState.stepBackdoor, habF, hpend, Bool.not_false, ↓reduceIte] using
        simInv_finishVerify_honest h hm hv hvs
  · supp_cases hy
    by_cases hm : sender ∈ C
    · have hA := stepBackdoor_abortAnd_preserves sF sender idD
      exact simInv_finishVerify_corrupt h hm hv (by simp) (by simp) hA.1 hA.2
    · exact (evalVerifyAux_ne_rejected idA es
        ((h sender).honest_aux_lin2_no_true hm idD idB) κ hev).elim

private abbrev sendChallengeCond (c κ : ℕ) (C : Finset (Fin 2)) (s1 : ComAndSimState)
    (sender : Fin 2) (idA idB idD : ℕ) : Bool :=
  decide (idA < c) && decide (idB < c) && decide (idD < c) &&
    (if sender ∈ C then true else (s1.simProver sender idD).ann? == some (idA, idB)) &&
    !(s1.simHCom.bank sender).aborted && (s1.simHCom.bank sender).comDelivered idA &&
    (s1.simHCom.bank sender).comDelivered idB && (s1.simHCom.bank sender).comDelivered idD &&
    evalCheckAuxCom (s1.simHCom.bank sender) c κ idD κ

end SimInvPrivate

theorem simInv_mid_step (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ)
    (st : ComAndSimState × HComAndState) (h : SimInv cap κ C st)
    (y : ComAndExecSpec q × (ComAndSimState × HComAndState))
    (hy : y ∈ (Machine.closeEval (((midMachine cap κ C).handle q).run st)).support) :
    SimInv cap κ C y.2 := by
  rcases st with ⟨sS, sF⟩
  rcases q with ⟨i, x⟩ | nq
  · by_cases hqa : ∃ a b d, x = .queryAnd a b d
    · rcases hqa with ⟨_, _, _, rfl⟩
      by_cases hi : i ∈ C <;>
        simp only [midMachine, hi, ↓reduceIte, StateT.run, Machine.closeEval_pure] at hy <;>
        exact simInv_of_pure hy h
    · have hq : ∀ a b d, x ≠ .queryAnd a b d := fun a b d e => hqa ⟨a, b, d, e⟩
      rw [closeEval_mid_inl_of_ne_queryAnd cap κ C i x hq sS sF] at hy
      by_cases hi : i ∈ C <;> simp only [hi, ↓reduceIte] at hy <;>
        [exact simInv_of_pure hy h; exact simInv_of_pure hy (simInv_honestInput h hi hq)]
  · change y ∈ (Machine.closeEval (((execMachine (fHComAnd cap).toProtocol
        (comAndSim cap) κ C).handle (.inr nq)).run (sS, sF))).support at hy
    rcases nq with ⟨i, x⟩ | nq | ⟨i, cmd⟩ | ⟨sender, bq⟩
    · exact simInv_of_pure (closeEval_ideal_inr_of_pure cap κ C (.inl (i, x)) sS sS sF sF
        (.inl none) (comAndSim_handle_inl cap κ C (i, x) sS ▸ rfl) ▸ hy) h
    · cases nq with
      | readProof sender idD =>
        rw [closeEval_ideal_readProof] at hy
        supp_cases hy
        by_cases hm : sender ∈ C <;> [simpa [hm] using h; simpa [hm] using simInv_syncProof h]
      | sendChallenge sender idA idB idD =>
        rw [closeEval_ideal_sendChallenge] at hy
        by_cases hv : 1 - sender ∈ C <;> simp only [hv, ↓reduceIte] at hy
        · exact simInv_of_pure hy h
        have h1 := simInv_syncProof (sender := sender) (idD := idD) h
        generalize syncProofPure C (cap κ) κ sender idD sS sF = s1 at hy h1
        cases hvs : s1.simVerifier sender idD <;> simp only [hvs] at hy <;>
          try exact simInv_of_pure hy h1
        · cases hcond : sendChallengeCond (cap κ) κ C s1 sender idA idB idD <;>
            simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hy <;>
            try exact simInv_of_pure hy h1
          simp only [eval_sampleBits, PMF.map_comp] at hy
          supp_cases hy with ⟨eVec, rfl⟩
          simp only [sendChallengeCond, Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, hD⟩, hauth⟩, _⟩, hcA⟩, hcB⟩, hcD⟩, haux⟩
          exact simInv_sendChallenge (es := List.ofFn eVec) h1 hv hvs hA hB hD
            (fun hns => by simpa [hns] using hauth) hcA hcB hcD haux (List.length_ofFn ..)
        · split_ifs at hy <;> exact simInv_of_pure hy h1
      | deliverChallenge sender idD es =>
        rw [closeEval_ideal_deliverChallenge] at hy
        by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte] at hy
        · exact simInv_of_pure hy h
        have h1 := simInv_syncProof (sender := sender) (idD := idD) h
        generalize syncProofPure C (cap κ) κ sender idD sS sF = s1 at hy h1
        cases hp : s1.simProver sender idD <;> simp only [hp] at hy <;>
          try exact simInv_of_pure hy h1
        by_cases hlen : es.length = κ <;> simp only [hlen, ↓reduceIte] at hy <;>
          try exact simInv_of_pure hy h1
        simp only [eval_sampleBits, PMF.map_comp] at hy
        supp_cases hy with ⟨tVec, rfl⟩
        exact simInv_deliverChallenge h1 hm hp hlen (List.length_ofFn ..)
      | finishVerify sender idD => exact simInv_mid_finishVerify h hy
    · rw [closeEval_ideal_corruptHCom] at hy
      by_cases hi : i ∈ C <;>
        simp only [hi, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hy
      · cases cmd <;> supp_cases hy <;>
          first | exact simInv_corruptCommit h hi | exact simInv_corruptOpen h hi | exact h
      · exact simInv_of_pure hy h
    · rw [closeEval_ideal_hcomBackdoor] at hy
      cases bq <;> supp_cases hy <;> first
        | exact simInv_deliverCommit h | exact simInv_deliverOpen h | exact simInv_abort h
        | simpa [HCom2State.stepBackdoor, HComState.stepBackdoor] using simInv_syncSlot h
        | simpa [HCom2State.stepBackdoor, HComState.stepBackdoor] using simInv_syncUserOpen h


/-! ### Hop 1: Real execution to `midMachine` (exact `0`-error kernel intertwining) -/

section Hop1

variable {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {sS : ComAndSimState} {sF : HComAndState}

private abbrev RTable (cap : ℕ → ℕ) (κ : ℕ) : Type :=
  Fin 2 × Fin (cap κ) → (Fin κ → Bool)

private def reconstructAuxCell (c κ : ℕ) (pS : ℕ → SimProverState) (bitsF : ℕ → Option Bool)
    (aF : ℕ → AndSlotState) (rS : Fin c → Fin κ → Bool)
    (idD : Fin c) (r : Fin κ) (isU : Bool) : Option Bool :=
  match pS idD.val with
  | .responded idA idB es tBits =>
    let a := (bitsF idA).getD false
    let b := (bitsF idB).getD false
    let rBit := tBits.getD r.val false ^^ (es.getD r.val false && a)
    some (if isU then rBit && b else rBit)
  | _ =>
    match aF idD.val with
    | .pending _ idB | .verified _ idB =>
      let b := (bitsF idB).getD false
      let rBit := rS idD r
      some (if isU then rBit && b else rBit)
    | .idle | .aborted => none

private def reconstructAuxBit (c κ : ℕ) (pS : ℕ → SimProverState) (bitsF : ℕ → Option Bool)
    (aF : ℕ → AndSlotState) (rS : Fin c → Fin κ → Bool) (id : ℕ) : Option Bool :=
  if 0 < κ ∧ id < c + 2 * κ * c then
    let idD := ((id - c) / 2) / κ
    let r := ((id - c) / 2) % κ
    let isU := (id - c) % 2 == 1
    if hD : idD < c then
      if hr : r < κ then reconstructAuxCell c κ pS bitsF aF rS ⟨idD, hD⟩ ⟨r, hr⟩ isU
      else none
    else none
  else none

private theorem reconstructAuxBit_congr {c κ : ℕ} {pS₁ pS₂ : ℕ → SimProverState}
    {bitsF₁ bitsF₂ : ℕ → Option Bool} {aF₁ aF₂ : ℕ → AndSlotState}
    {rS₁ rS₂ : Fin c → Fin κ → Bool} {id : ℕ}
    (h : ∀ (d : Fin c) (r : Fin κ) (isU : Bool),
      reconstructAuxCell c κ pS₁ bitsF₁ aF₁ rS₁ d r isU =
        reconstructAuxCell c κ pS₂ bitsF₂ aF₂ rS₂ d r isU) :
    reconstructAuxBit c κ pS₁ bitsF₁ aF₁ rS₁ id =
      reconstructAuxBit c κ pS₂ bitsF₂ aF₂ rS₂ id := by
  dsimp only [reconstructAuxBit]
  split_ifs <;> first | exact h _ _ _ | rfl

private def reconstructProver (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sS : ComAndSimState) (sF : HComAndState) (rT : RTable cap κ) (s : Fin 2) (idD : ℕ) :
    ProverProofState :=
  if s ∈ C then .idle
  else match sS.simProver s idD with
    | .responded idA idB _ _ => .responded idA idB
    | _ => match sF.andSlots s idD with
      | .pending idA idB | .verified idA idB =>
        if h : idD < cap κ then .committed idA idB (List.ofFn (rT (s, ⟨idD, h⟩)))
        else .idle
      | .idle | .aborted => .idle

private theorem reconstructProver_congr {sS₁ sS₂ : ComAndSimState} {sF₁ sF₂ : HComAndState}
    {rT₁ rT₂ : RTable cap κ} {s : Fin 2} {idD : ℕ}
    (hp : sS₁.simProver s idD = sS₂.simProver s idD)
    (ha : sF₁.andSlots s idD = sF₂.andSlots s idD)
    (hr : ∀ hD : idD < cap κ, rT₁ (s, ⟨idD, hD⟩) = rT₂ (s, ⟨idD, hD⟩)) :
    reconstructProver cap κ C sS₁ sF₁ rT₁ s idD =
      reconstructProver cap κ C sS₂ sF₂ rT₂ s idD := by
  dsimp only [reconstructProver]
  rw [hp, ha]
  by_cases hm : s ∈ C <;> simp only [hm, ↓reduceIte]
  cases sS₂.simProver s idD <;> try rfl
  all_goals cases sF₂.andSlots s idD <;> try rfl
  all_goals split_ifs with hD <;> [exact congrArg _ (congrArg List.ofFn (hr hD)); rfl]

private def reconstructBank (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (sS : ComAndSimState) (sF : HComAndState) (rT : RTable cap κ) (s : Fin 2) : HComState :=
  if s ∈ C then sS.simHCom.bank s
  else
    let c := cap κ
    let bS := sS.simHCom.bank s
    let bF := sF.hcom.bank s
    { cap := extCap cap κ
      bits := fun id =>
        if id < c then bF.bits id
        else reconstructAuxBit c κ (sS.simProver s) bF.bits (sF.andSlots s) (fun d => rT (s, d)) id
      comDelivered := bS.comDelivered
      opened := fun ids => if ids.all (· < c) then bF.opened ids else bS.opened ids
      openDelivered := bS.openDelivered
      aborted := bF.aborted }

private theorem reconstructBank_honest_ext {sS₁ sS₂ : ComAndSimState} {sF₁ sF₂ : HComAndState}
    {rT₁ rT₂ : RTable cap κ} {s : Fin 2} (hs : s ∉ C)
    (hbu : ∀ id < cap κ, (sF₁.hcom.bank s).bits id = (sF₂.hcom.bank s).bits id)
    (haux : ∀ (d : Fin (cap κ)) (r : Fin κ) (isU : Bool),
      reconstructAuxCell (cap κ) κ (sS₁.simProver s) (sF₁.hcom.bank s).bits
        (sF₁.andSlots s) (fun d => rT₁ (s, d)) d r isU =
      reconstructAuxCell (cap κ) κ (sS₂.simProver s) (sF₂.hcom.bank s).bits
        (sF₂.andSlots s) (fun d => rT₂ (s, d)) d r isU)
    (hcd : (sS₁.simHCom.bank s).comDelivered = (sS₂.simHCom.bank s).comDelivered)
    (hop : ∀ ids,
      (if ids.all (· < cap κ) then (sF₁.hcom.bank s).opened ids
        else (sS₁.simHCom.bank s).opened ids) =
      (if ids.all (· < cap κ) then (sF₂.hcom.bank s).opened ids
        else (sS₂.simHCom.bank s).opened ids))
    (hod : (sS₁.simHCom.bank s).openDelivered = (sS₂.simHCom.bank s).openDelivered)
    (hab : (sF₁.hcom.bank s).aborted = (sF₂.hcom.bank s).aborted) :
    reconstructBank cap κ C sS₁ sF₁ rT₁ s = reconstructBank cap κ C sS₂ sF₂ rT₂ s := by
  simp only [reconstructBank, hs, ↓reduceIte]
  exact HComState.ext rfl (funext fun id => by
    dsimp only
    split_ifs with hlt <;> [exact hbu id hlt; exact reconstructAuxBit_congr haux])
    hcd (funext hop) hod hab

private def reconstructReal (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (st : ComAndSimState × HComAndState) (rT : RTable cap κ) :
    ComAndHybridState × HCom2State :=
  ({ proverBits := fun s id => if s ∈ C then none else (st.2.hcom.bank s).bits id
     proverProof := reconstructProver cap κ C st.1 st.2 rT
     verifierProof := st.1.simVerifier },
   { bank := reconstructBank cap κ C st.1 st.2 rT })

private theorem reconstructReal_ext {sρ₁ sρ₂ : ComAndHybridState} {sσ₁ sσ₂ : HCom2State}
    (hpb : ∀ s j, sρ₁.proverBits s j = sρ₂.proverBits s j)
    (hpr : ∀ s d, sρ₁.proverProof s d = sρ₂.proverProof s d)
    (hvr : sρ₁.verifierProof = sρ₂.verifierProof)
    (hbk : ∀ s, sσ₁.bank s = sσ₂.bank s) : (sρ₁, sσ₁) = (sρ₂, sσ₂) := by
  rcases sρ₁ with ⟨_, _, _⟩
  rcases sρ₂ with ⟨_, _, _⟩
  rcases sσ₁ with ⟨_⟩
  rcases sσ₂ with ⟨_⟩
  simp only [Prod.mk.injEq, ComAndHybridState.mk.injEq, HCom2State.mk.injEq] at hpb hpr hvr hbk ⊢
  exact ⟨⟨funext fun s => funext (hpb s), funext fun s => funext (hpr s), hvr⟩, funext hbk⟩

private theorem reconstructReal_init (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (rT : RTable cap κ) :
    reconstructReal cap κ C
      ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ)) rT =
      ({}, HCom2State.init (extCap cap κ)) := by
  refine reconstructReal_ext (fun s _ => by by_cases h : s ∈ C <;> simp [h, HComAndState.init,
      HCom2State.init]) (fun s _ => by by_cases h : s ∈ C <;> simp [reconstructProver, h,
      HComAndState.init]) rfl fun s => ?_
  by_cases h : s ∈ C
  · simp [reconstructBank, h, HCom2State.init]
  · simp only [reconstructBank, h, ↓reduceIte, HCom2State.init, HComAndState.init]
    exact HComState.ext rfl (funext fun _ => by
        dsimp only [reconstructAuxBit, reconstructAuxCell]
        split_ifs <;> rfl)
      rfl (funext fun _ => by
        dsimp only
        split_ifs <;> rfl) rfl rfl

private theorem reconstructBank_andRSlot {rT : RTable cap κ} {s : Fin 2}
    (hs : s ∉ C) {idD r : ℕ} (hD : idD < cap κ) (hr : r < κ) :
    (reconstructBank cap κ C sS sF rT s).bits (andRSlot (cap κ) κ idD r) =
      match sS.simProver s idD with
      | .responded idA _ es tBits =>
        some (tBits.getD r false ^^ (es.getD r false && ((sF.hcom.bank s).bits idA).getD false))
      | _ =>
        match sF.andSlots s idD with
        | .pending _ _ | .verified _ _ => some (rT (s, ⟨idD, hD⟩) ⟨r, hr⟩)
        | .idle | .aborted => none := by
  obtain ⟨hd, hmod, hpar⟩ := decode_andRSlot (c := cap κ) (idD := idD) hr
  dsimp only [reconstructBank, reconstructAuxBit, reconstructAuxCell]
  simp only [hs, not_lt.mpr (le_andRSlot ..), Nat.zero_lt_of_lt hr,
    andRSlot_lt hD hr, and_self, ↓reduceIte, hd, hmod, hpar, hD, hr, beq_iff_eq, zero_ne_one]
  cases sS.simProver s idD <;> rfl

private theorem reconstructBank_andUSlot {rT : RTable cap κ} {s : Fin 2}
    (hs : s ∉ C) {idD r : ℕ} (hD : idD < cap κ) (hr : r < κ) :
    (reconstructBank cap κ C sS sF rT s).bits (andUSlot (cap κ) κ idD r) =
      match sS.simProver s idD with
      | .responded idA idB es tBits =>
        let a := ((sF.hcom.bank s).bits idA).getD false
        let b := ((sF.hcom.bank s).bits idB).getD false
        some ((tBits.getD r false ^^ (es.getD r false && a)) && b)
      | _ =>
        match sF.andSlots s idD with
        | .pending _ idB | .verified _ idB =>
          some (rT (s, ⟨idD, hD⟩) ⟨r, hr⟩ && ((sF.hcom.bank s).bits idB).getD false)
        | .idle | .aborted => none := by
  obtain ⟨hd, hmod, hpar⟩ := decode_andUSlot (c := cap κ) (idD := idD) hr
  dsimp only [reconstructBank, reconstructAuxBit, reconstructAuxCell]
  simp only [hs, not_lt.mpr (le_andUSlot ..), Nat.zero_lt_of_lt hr,
    andUSlot_lt hD hr, and_self, ↓reduceIte, hd, hmod, hpar, hD, hr, beq_self_eq_true]
  cases sS.simProver s idD <;> rfl

private theorem reconstructReal_syncUserOpen {rT : RTable cap κ} (sender : Fin 2) (ids : List ℕ) :
    reconstructReal cap κ C (syncUserOpenPure C (cap κ) sender ids sS sF, sF) rT =
      reconstructReal cap κ C (sS, sF) rT := by
  dsimp only [syncUserOpenPure]
  split_ifs with hg
  · rfl
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false] at hg
  cases (sF.hcom.bank sender).opened ids with
  | none => rfl
  | some v =>
    refine reconstructReal_ext (fun _ _ => rfl) (fun _ _ => by simp [reconstructProver])
      (by simp) fun s => ?_
    rcases eq_or_ne s sender with rfl | e
    · refine reconstructBank_honest_ext hg.1.1 (fun _ _ => rfl)
        (fun _ _ _ => by simp [com_and_simps]) (by simp [com_and_simps])
        (fun l => by
          by_cases hl : l.all (· < cap κ) = true <;> simp only [hl, Bool.false_eq_true, ↓reduceIte]
          simp [com_and_simps, show l ≠ ids from fun eq => hl (eq ▸ hg.1.2)])
        (by simp [com_and_simps]) rfl
    · simp [reconstructBank, e]

private theorem reconstructReal_syncProof {rT : RTable cap κ} (sender : Fin 2) (idD : ℕ) :
    reconstructReal cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) rT =
      reconstructReal cap κ C (sS, sF) rT := by
  dsimp only [syncProofPure]
  split_ifs with hg
  · rfl
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    not_or, not_not] at hg
  obtain ⟨⟨hs, hidle⟩, _⟩ := hg
  obtain ⟨_, hcd, hop, hod, _, _⟩ :=
    markAuxCommitted_spec (sS.simHCom.bank sender) (cap κ) κ idD κ
  cases sF.andSlots sender idD with
  | idle | aborted => rfl
  | pending idA idB | verified idA idB =>
    refine reconstructReal_ext (fun _ _ => rfl) (fun s d => by
      rcases eq_or_ne s sender with rfl | e <;>
        [by_cases ed : d = idD <;> simp [reconstructProver, hs, ed, hidle];
         by_cases hm : s ∈ C <;> simp [reconstructProver, hm, e]]) (by simp) fun s => ?_
    rcases eq_or_ne s sender with rfl | e
    · refine reconstructBank_honest_ext hs (fun _ _ => rfl) (fun d _ _ => by
          dsimp only [reconstructAuxCell]
          by_cases ed : d.val = idD <;> simp [com_and_simps, ed, hidle])
        (by simpa [com_and_simps] using hcd) (fun _ => by simp [com_and_simps, hop])
        (by simpa [com_and_simps] using hod) rfl
    · simp [reconstructBank, e]

private theorem reconstructReal_syncSlot {rT : RTable cap κ} (sender : Fin 2) (id : ℕ) :
    reconstructReal cap κ C (syncSlotPure C (cap κ) κ sender id sS sF, sF) rT =
      reconstructReal cap κ C (sS, sF) rT := by
  dsimp only [syncSlotPure]
  split_ifs with hs hlt haux
  · rfl
  · dsimp only [syncUserCommitPure]
    split_ifs <;> try rfl
    exact reconstructReal_ext (fun _ _ => rfl) (fun _ _ => by simp [reconstructProver]) (by simp)
      fun s => by by_cases e : s = sender <;> simp [reconstructBank, e, hs]
  · exact reconstructReal_syncProof sender _
  · rfl

private theorem syncProofPure_simProver_ne_idle_iff {sender : Fin 2} {idD : ℕ}
    (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C) :
    (syncProofPure C (cap κ) κ sender idD sS sF).simProver sender idD ≠ .idle ↔
      ∃ idA idB, sF.andSlots sender idD = .pending idA idB ∨
        sF.andSlots sender idD = .verified idA idB := by
  have h1 := simInv_syncProof (sender := sender) (idD := idD) h
  refine ⟨fun hne => ?_, fun ⟨a, b, hslot⟩ => ?_⟩
  · cases hp : (syncProofPure C (cap κ) κ sender idD sS sF).simProver sender idD with
    | idle => exact (hne hp).elim
    | committed a b => exact ⟨a, b, (h1 sender).honest_prover_match hs idD a b (Or.inl hp)⟩
    | responded a b es ts =>
      exact ⟨a, b, (h1 sender).honest_prover_match hs idD a b (Or.inr ⟨es, ts, hp⟩)⟩
  · have hD := ((h sender).honest_and_valid hs idD a b hslot).2.2.1
    dsimp only [syncProofPure]
    by_cases hi0 : sS.simProver sender idD = .idle
    · rcases hslot with hslot | hslot <;> simp [hs, hi0, hD, hslot]
    · simp [hs, hi0]

private theorem reconstructBank_bits_isSome_after_syncSlot {rT : RTable cap κ}
    {sender : Fin 2} (h : SimInv cap κ C (sS, sF)) (id : ℕ) :
    let s1 := syncSlotPure C (cap κ) κ sender id sS sF
    ((reconstructBank cap κ C s1 sF rT sender).bits id).isSome =
      ((s1.simHCom.bank sender).bits id).isSome := by
  intro s1
  have h1 : SimInv cap κ C (s1, sF) := simInv_syncSlot h
  by_cases hm : sender ∈ C
  · simp [reconstructBank, hm]
  by_cases hlt : id < cap κ
  · simpa only [reconstructBank, hm, hlt, ↓reduceIte] using
      (syncSlotPure_bits_isSome_eq (sender := sender) h hlt).symm
  by_cases haux : 0 < κ ∧ id < extCap cap κ
  · obtain ⟨hκ, hhi⟩ := haux
    have hlo : cap κ ≤ id := Nat.le_of_not_lt hlt
    obtain ⟨hD, hr, hslot⟩ := decode_aux_slot hκ hlo hhi
    set idD := ((id - cap κ) / 2) / κ
    set r := ((id - cap κ) / 2) % κ
    have hsync : s1 = syncProofPure C (cap κ) κ sender idD sS sF := by
      simp [s1, syncSlotPure, hm, hlt, hκ, show id < cap κ + 2 * κ * cap κ from hhi, idD]
    have hprover_iff := hsync ▸ syncProofPure_simProver_ne_idle_iff (idD := idD) h hm
    have haux_bits : ((s1.simHCom.bank sender).bits id).isSome = true ↔
        s1.simProver sender idD ≠ .idle := by
      rw [(h1 sender).honest_aux_bits hm id hlo]
      exact ⟨fun ⟨d', _, r', hr', hd, hne⟩ => by
          rcases hd with rfl | rfl <;> simp [idD, decode_andRSlot hr', decode_andUSlot hr', hne],
        fun hne => ⟨idD, hD, r, hr, hslot.imp And.left And.left, hne⟩⟩
    have hrec_bits : ((reconstructBank cap κ C s1 sF rT sender).bits id).isSome = true ↔
        s1.simProver sender idD ≠ .idle := by
      dsimp only [reconstructBank, reconstructAuxBit]
      simp only [hm, hlt, hκ, show id < cap κ + 2 * κ * cap κ from hhi, and_self, ↓reduceIte]
      rw [dite_eq_left hD, dite_eq_left hr]
      dsimp only [reconstructAuxCell]
      cases hp : s1.simProver sender idD with
      | responded _ _ _ _ => simp
      | idle =>
        cases hs : sF.andSlots sender idD with
        | idle | aborted => simp
        | pending a b | verified a b => exact (hprover_iff.mpr ⟨a, b, by simp [hs]⟩ hp).elim
      | committed _ _ =>
        cases hs : sF.andSlots sender idD with
        | pending _ _ | verified _ _ => simp
        | idle | aborted => exact absurd (hprover_iff.mp (by simp [hp])) (by simp [hs])
    exact Bool.eq_iff_iff.mpr (hrec_bits.trans haux_bits.symm)
  · have hnoneS : ((s1.simHCom.bank sender).bits id).isSome = false :=
      Bool.eq_false_iff.mpr fun hb =>
        let hlt' := (h1 sender).simBits_lt id hb
        if hκ : 0 < κ then haux ⟨hκ, hlt'⟩
        else hlt (by simpa [extCap, Nat.eq_zero_of_not_pos hκ] using hlt')
    simp [reconstructBank, reconstructAuxBit, hm, hlt,
      show ¬ (0 < κ ∧ id < cap κ + 2 * κ * cap κ) from haux, hnoneS]

private theorem reconstructBank_opened_eq (rT : RTable cap κ) (s : Fin 2) {ids : List ℕ}
    (hUser : s ∉ C → ids.all (· < cap κ) = true →
      (sF.hcom.bank s).opened ids = (sS.simHCom.bank s).opened ids) :
    (reconstructBank cap κ C sS sF rT s).opened ids = (sS.simHCom.bank s).opened ids := by
  by_cases hm : s ∈ C
  · simp only [reconstructBank, hm, ↓reduceIte]
  · cases hu : ids.all (· < cap κ) <;>
      [simp only [reconstructBank, hm, hu, Bool.false_eq_true, ↓reduceIte];
       simpa only [reconstructBank, hm, hu, ↓reduceIte] using hUser hm hu]

private theorem reconstructReal_proveAnd {rT : RTable cap κ} {i : Fin 2}
    {idA idB idD : ℕ} {b : Bool} (h : SimInv cap κ C (sS, sF)) (hi : i ∉ C)
    (hidle : sF.andSlots i idD = .idle) (hb : (sF.hcom.bank i).bits idB = some b)
    (hD : idD < cap κ) (rVec : Fin κ → Bool) :
    let stR := reconstructReal cap κ C (sS, sF) rT
    (stR.1.setProver i idD (.committed idA idB (List.ofFn rVec)),
      { bank := Function.update stR.2.bank i
          (applyCommitAux (stR.2.bank i) (cap κ) κ idD b (List.ofFn rVec) κ) }) =
      reconstructReal cap κ C (sS, sF.setAnd i idD (.pending idA idB))
        (Function.update rT (i, ⟨idD, hD⟩) rVec) := by
  have hpIdle : sS.simProver i idD = .idle := by
    cases hp : sS.simProver i idD <;>
      first
      | rfl
      | exact absurd ((h i).honest_prover_match hi idD _ _ (Or.inl hp)) (by simp [hidle])
      | exact absurd ((h i).honest_prover_match hi idD _ _ (Or.inr ⟨_, _, hp⟩)) (by simp [hidle])
  obtain ⟨h1, h2, h3, h4, h5⟩ := applyCommitAux_fields
    (reconstructBank cap κ C sS sF rT i) (cap κ) κ idD b (List.ofFn rVec) κ
  obtain ⟨hbit_aux, hbit_other⟩ := applyCommitAux_bits (reconstructBank cap κ C sS sF rT i)
    (cap κ) κ idD b rVec (by simp [reconstructBank, hi, extCap]) hD
    (fun r hr => ⟨by rw [reconstructBank_andRSlot hi hD hr, hpIdle, hidle],
      by rw [reconstructBank_andUSlot hi hD hr, hpIdle, hidle]⟩) κ le_rfl
  refine reconstructReal_ext (fun _ _ => by simp [reconstructReal, HComAndState.setAnd])
    (fun s d => ?_) (by simp [reconstructReal]) fun s => ?_
  · rcases eq_or_ne s i with rfl | es
    · rcases eq_or_ne d idD with rfl | ed
      · simp [reconstructReal, reconstructProver, hi, hpIdle, HComAndState.setAnd, hD]
      · simp only [reconstructReal, com_and_simps, Function.update_self, Function.update_of_ne ed]
        refine reconstructProver_congr rfl (by simp [HComAndState.setAnd, ed]) fun hd => by
          update_simp [show (s, (⟨d, hd⟩ : Fin (cap κ))) ≠ (s, ⟨idD, hD⟩) by simp [Fin.ext_iff, ed]]
    · simp only [reconstructReal, com_and_simps, Function.update_of_ne es]
      refine reconstructProver_congr rfl (by simp [HComAndState.setAnd, es]) fun hd => by
        update_simp [show (s, (⟨d, hd⟩ : Fin (cap κ))) ≠ (i, ⟨idD, hD⟩) by simp [es]]
  · rcases eq_or_ne s i with rfl | es
    · simp only [reconstructReal, Function.update_self]
      refine HComState.ext (h1.trans (by simp [reconstructBank, hi])) (funext fun id => ?_)
        (h2.trans (by simp [reconstructBank, hi]))
        (h3.trans (by simp [reconstructBank, hi, HComAndState.setAnd]))
        (h4.trans (by simp [reconstructBank, hi]))
        (h5.trans (by simp [reconstructBank, hi, HComAndState.setAnd]))
      by_cases hhit : cap κ ≤ id ∧ 0 < κ ∧ id < extCap cap κ ∧ ((id - cap κ) / 2) / κ = idD
      · obtain ⟨_, hr', ⟨hEq, _⟩ | ⟨hEq, _⟩⟩ := decode_aux_slot hhit.2.1 hhit.1 hhit.2.2.1
        · rw [hEq, hhit.2.2.2, (hbit_aux ⟨_, hr'⟩ hr').1, reconstructBank_andRSlot hi hD hr']
          simp [hpIdle, HComAndState.setAnd]
        · rw [hEq, hhit.2.2.2, (hbit_aux ⟨_, hr'⟩ hr').2, reconstructBank_andUSlot hi hD hr']
          simp [hpIdle, HComAndState.setAnd, hb]
      · rw [hbit_other id fun r hr =>
          ⟨fun heq => hhit ⟨heq ▸ le_andRSlot .., Nat.zero_lt_of_lt hr, heq ▸ andRSlot_lt hD hr,
            heq ▸ (decode_andRSlot hr).1⟩,
           fun heq => hhit ⟨heq ▸ le_andUSlot .., Nat.zero_lt_of_lt hr, heq ▸ andUSlot_lt hD hr,
            heq ▸ (decode_andUSlot hr).1⟩⟩]
        simp only [reconstructBank, hi, ↓reduceIte, HComAndState.setAnd]
        split_ifs with hlt
        · rfl
        · dsimp only [reconstructAuxBit]
          split_ifs with haux hD' hr'
          · exact by
              simp [reconstructAuxCell, Fin.ext_iff, show ((id - cap κ) / 2) / κ ≠ idD from
                fun e => hhit ⟨Nat.le_of_not_lt hlt, haux.1, haux.2, e⟩]
          · rfl
          · rfl
          · rfl
    · by_cases hm : s ∈ C <;> simp [reconstructReal, reconstructBank, hm, HComAndState.setAnd, es]

private theorem reconstructReal_deliverChallenge {rT : RTable cap κ} {sender : Fin 2}
    {idD idA idB : ℕ} {es : List Bool} {a b : Bool}
    (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C)
    (hp : sS.simProver sender idD = .committed idA idB) (hD : idD < cap κ)
    (ha : (sF.hcom.bank sender).bits idA = some a)
    (hb : (sF.hcom.bank sender).bits idB = some b)
    (hd : (sF.hcom.bank sender).bits idD = some (a && b)) :
    let rVec := rT (sender, ⟨idD, hD⟩)
    let tVec : Fin κ → Bool := fun r => rVec r ^^ (es.getD r.val false && a)
    let stR := reconstructReal cap κ C (sS, sF) rT
    let sS' := (sS.setBank sender
      (recordAuxOpen (sS.simHCom.bank sender) (cap κ) κ idD idA idB es (List.ofFn tVec)
        κ)).setProver sender idD (.responded idA idB es (List.ofFn tVec))
    (stR.1.setProver sender idD (.responded idA idB),
      { bank := Function.update stR.2.bank sender
          (applyOpenAux (stR.2.bank sender) (cap κ) κ idD idA idB a (List.ofFn rVec) es κ) }) =
      reconstructReal cap κ C (sS', sF) rT := by
  intro rVec tVec stR sS'
  have hslot := (h sender).honest_prover_match hs idD idA idB (Or.inl hp)
  have ⟨hA, hB, _, _⟩ := (h sender).honest_and_valid hs idD idA idB hslot
  dsimp only at hslot
  obtain ⟨h1, h2, h3, h4, h5, hop⟩ :=
    applyOpenAux_spec (reconstructBank cap κ C sS sF rT sender) (sS.simHCom.bank sender)
      (cap κ) κ idD idA idB a b rVec es
      (by simp [reconstructBank, hs, hA, ha]) (by simp [reconstructBank, hs, hB, hb])
      (by simp [reconstructBank, hs, hD, hd])
      (fun r => by
        rw [reconstructBank_andRSlot hs hD r.isLt, reconstructBank_andUSlot hs hD r.isLt, hp]
        rcases hslot with hs' | hs' <;> simp [hs', hb, rVec])
      (fun _ => by
        simp only [reconstructBank, hs, ↓reduceIte]
        split_ifs <;> rfl) κ le_rfl
  obtain ⟨_, _, hcdR, hodR, _, _, _, _⟩ :=
    recordAuxOpen_spec (sS.simHCom.bank sender) (cap κ) κ idD idA idB es (List.ofFn tVec) κ
  refine reconstructReal_ext (fun _ _ => by simp [stR, reconstructReal]) (fun s d => ?_)
    (by simp [stR, sS', reconstructReal]) fun s => ?_
  · rcases eq_or_ne s sender with rfl | es'
    · rcases eq_or_ne d idD with rfl | ed
      · simp [stR, reconstructReal, reconstructProver, sS', hs]
      · simp only [stR, reconstructReal, com_and_simps, Function.update_self,
          Function.update_of_ne ed]
        exact reconstructProver_congr (by simp [sS', ed]) rfl fun _ => rfl
    · simp only [stR, reconstructReal, com_and_simps, Function.update_of_ne es']
      exact reconstructProver_congr (by simp [sS', es']) rfl fun _ => rfl
  · rcases eq_or_ne s sender with rfl | es'
    · simp only [stR, reconstructReal, Function.update_self]
      refine HComState.ext (by simpa [reconstructBank, hs] using h1) (h2.trans ?_)
        (by simpa [reconstructBank, hs, sS', hcdR] using h3)
        (funext fun ids => by
          rw [hop ids]
          simp only [reconstructBank, sS', hs, ↓reduceIte, com_and_simps, Function.update_self]
          split_ifs <;> rfl)
        (by simpa [reconstructBank, hs, sS', hodR] using h4)
        (by simpa [reconstructBank, hs] using h5)
      funext id
      simp only [reconstructBank, hs, ↓reduceIte]
      split_ifs
      · rfl
      · refine reconstructAuxBit_congr fun d r _ => ?_
        dsimp only [reconstructAuxCell, sS']
        by_cases ed : d.val = idD
        · simp only [com_and_simps, Function.update_self, ed, hp, ha, hb, Option.getD_some]
          have hgetT : (List.ofFn tVec).getD r.val false = tVec r := by
            simp [List.getD_eq_getElem?_getD, r.isLt]
          rw [hgetT, show (tVec r ^^ (es.getD r.val false && a)) = rVec r from
              (by decide : ∀ p q : Bool, ((p ^^ q) ^^ q) = p) _ _,
            show d = ⟨idD, hD⟩ from Fin.ext ed]
          rcases hslot with hs' | hs' <;> simp [hs', hb, rVec]
        · simp [com_and_simps, ed]
    · by_cases hm : s ∈ C <;> simp [stR, reconstructReal, reconstructBank, hm, sS', es']

private abbrev Hop1Step (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ)
    (st : ComAndSimState × HComAndState) : Prop :=
  ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C st)).bind
      (fun s₁ => Machine.closeEval
        (((corruptRouter C (comAndProtocol cap κ C)).handle q).run s₁)) =
    (Machine.closeEval (((midMachine cap κ C).handle q).run st)).bind
      (fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
        fun s₁ => (y.1, s₁))

private theorem hop1_of_mid_map {β : Type}
    {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {st : ComAndSimState × HComAndState} {μ : PMF β}
    {g : β → ComAndExecSpec q × (ComAndSimState × HComAndState)}
    (hMid : Machine.closeEval (((midMachine cap κ C).handle q).run st) = μ.map g)
    (hEq : (PMF.uniformOfFintype (RTable cap κ)).bind (fun rT =>
        Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle q).run
          (reconstructReal cap κ C st rT))) =
      μ.bind fun b => (PMF.uniformOfFintype (RTable cap κ)).map fun rT =>
        ((g b).1, reconstructReal cap κ C (g b).2 rT)) :
    Hop1Step cap κ C q st := by
  refine (PMF.bind_map _ _ _).trans (hEq.trans ?_)
  refine (((congrArg (fun m => PMF.bind m _) hMid).trans (PMF.bind_map _ _ _)).trans ?_).symm
  simp only [Function.comp_def, PMF.map_comp]
  rfl

private theorem hop1_det
    {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {st st' : ComAndSimState × HComAndState} {r : ComAndExecSpec q}
    (hMid : Machine.closeEval (((midMachine cap κ C).handle q).run st) = PMF.pure (r, st'))
    (hReal : ∀ rT : RTable cap κ,
      Machine.closeEval
        (((corruptRouter C (comAndProtocol cap κ C)).handle q).run
          (reconstructReal cap κ C st rT)) =
        PMF.pure (r, reconstructReal cap κ C st' rT)) :
    Hop1Step cap κ C q st := by
  refine (PMF.bind_map _ _ _).trans (Eq.trans ?_
    (((congrArg (fun m => PMF.bind m _) hMid).trans (PMF.pure_bind _ _)).trans
      (PMF.map_comp _ _ _)).symm)
  simp only [Function.comp_def, hReal, PMF.map]
  rfl

private theorem hop1_det_inr
    {nq : RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {st st' : ComAndSimState × HComAndState} {r : RoutedNetR HComAndOutput ComAndFullNetR}
    (hMid : Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle (.inr nq)).run st) =
      PMF.pure (r, st'))
    (hReal : ∀ rT : RTable cap κ,
      Machine.closeEval
        (((corruptRouter C (comAndProtocol cap κ C)).handle (.inr nq)).run
          (reconstructReal cap κ C st rT)) =
        PMF.pure (r, reconstructReal cap κ C st' rT)) :
    Hop1Step cap κ C (.inr nq) st :=
  hop1_det hMid hReal

private theorem hop1_honestInput_ideal {i : Fin 2} (hi : i ∉ C) (x : HComAndInput)
    (hne : ∀ a b d, x ≠ .queryAnd a b d) (sS : ComAndSimState) (sF : HComAndState) :
    Machine.closeEval (((midMachine cap κ C).handle (.inl (i, x))).run (sS, sF)) =
      PMF.pure ((sF.stepInput i x).1, (sS, (sF.stepInput i x).2)) :=
  (closeEval_mid_inl_of_ne_queryAnd cap κ C i x hne sS sF).trans (ite_eq_right hi)

private theorem hop1_det_honestInput {i : Fin 2} (hi : i ∉ C) (x : HComAndInput)
    (hne : ∀ a b d, x ≠ .queryAnd a b d)
    (hReal : ∀ rT : RTable cap κ,
      Machine.closeEval
        (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, x))).run
          (reconstructReal cap κ C (sS, sF) rT)) =
        PMF.pure ((sF.stepInput i x).1,
          reconstructReal cap κ C (sS, (sF.stepInput i x).2) rT)) :
    Hop1Step cap κ C (.inl (i, x)) (sS, sF) :=
  hop1_det (hop1_honestInput_ideal (cap := cap) (κ := κ) hi x hne sS sF) hReal

private theorem syncProofPure_simProver_idle_imp {sender : Fin 2} {idD : ℕ}
    (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C)
    (hp : (syncProofPure C (cap κ) κ sender idD sS sF).simProver sender idD = .idle) :
    sF.andSlots sender idD = .idle := by
  cases hslot : sF.andSlots sender idD with
  | idle => rfl
  | aborted => exact ((h sender).honest_and_no_abort hs idD hslot).elim
  | pending a b | verified a b =>
    exact ((syncProofPure_simProver_ne_idle_iff h hs).mpr ⟨a, b, by simp [hslot]⟩ hp).elim

private theorem reconstructBank_comDelivered (rT : RTable cap κ) (s : Fin 2) :
    (reconstructBank cap κ C sS sF rT s).comDelivered = (sS.simHCom.bank s).comDelivered := by
  by_cases hm : s ∈ C <;> simp [reconstructBank, hm]

private theorem reconstructBank_openDelivered (rT : RTable cap κ) (s : Fin 2) :
    (reconstructBank cap κ C sS sF rT s).openDelivered = (sS.simHCom.bank s).openDelivered := by
  by_cases hm : s ∈ C <;> simp [reconstructBank, hm]

private theorem reconstructBank_aborted (h : SimInv cap κ C (sS, sF))
    (rT : RTable cap κ) (s : Fin 2) :
    (reconstructBank cap κ C sS sF rT s).aborted = (sF.hcom.bank s).aborted := by
  have hab : (sS.simHCom.bank s).aborted = (sF.hcom.bank s).aborted := (h s).aborted_eq
  by_cases hm : s ∈ C <;> simp [reconstructBank, hm, hab]

private theorem reconstructBank_aborted_sim (h : SimInv cap κ C (sS, sF))
    (rT : RTable cap κ) (s : Fin 2) :
    (reconstructBank cap κ C sS sF rT s).aborted = (sS.simHCom.bank s).aborted :=
  (reconstructBank_aborted h rT s).trans (h s).aborted_eq.symm

private theorem reconstructBank_stepReceiver_sentinel (h : SimInv cap κ C (sS, sF))
    (rT : RTable cap κ) (s : Fin 2) :
    (HComState.stepReceiver (.queryCommit (extCap cap κ))
      (reconstructBank cap κ C sS sF rT s)).1 =
      if (sF.hcom.bank s).aborted then some .aborted else none := by
  have hcd : (sS.simHCom.bank s).comDelivered (extCap cap κ) = false :=
    Bool.eq_false_iff.mpr fun hc =>
      Nat.lt_irrefl _ ((h s).simBits_lt _ ((h s).comDel_bits _ hc))
  simp only [HComState.stepReceiver, congrFun (reconstructBank_comDelivered rT s) _, hcd,
    reconstructBank_aborted h rT s]
  cases (sF.hcom.bank s).aborted <;> rfl

private theorem reconstructBank_sentinel (h : SimInv cap κ C (sS, sF))
    (rT : RTable cap κ) (s : Fin 2) :
    (HComState.stepReceiver (.queryCommit (extCap cap κ))
      (reconstructBank cap κ C sS sF rT s)).1 =
      if (reconstructBank cap κ C sS sF rT s).aborted then some .aborted else none :=
  (reconstructBank_stepReceiver_sentinel h rT s).trans (by rw [← reconstructBank_aborted h rT s])

private theorem ideal_allCommitted_imp_all_lt (h : SimInv cap κ C (sS, sF))
    (s : Fin 2) {ids : List ℕ} (hall : (sF.hcom.bank s).allCommitted ids = true) :
    ids.all (· < cap κ) = true :=
  List.all_eq_true.mpr fun j hj =>
    decide_eq_true ((h s).idealBits_lt j (List.all_eq_true.mp hall j hj))

private theorem reconstructProver_ann_eq (h : SimInv cap κ C (sS, sF))
    (rT : RTable cap κ) (sender : Fin 2) (idD : ℕ) (hs : sender ∉ C) :
    (reconstructProver cap κ C (syncProofPure C (cap κ) κ sender idD sS sF) sF rT
        sender idD).ann? =
      ((syncProofPure C (cap κ) κ sender idD sS sF).simProver sender idD).ann? := by
  have h1 := simInv_syncProof (sender := sender) (idD := idD) h
  simp only [reconstructProver, hs, ↓reduceIte]
  cases hp : (syncProofPure C (cap κ) κ sender idD sS sF).simProver sender idD with
  | responded _ _ _ _ => rfl
  | committed a b =>
    have hslot := (h1 sender).honest_prover_match hs idD a b (Or.inl hp)
    have hD := ((h1 sender).honest_and_valid hs idD a b hslot).2.2.1
    dsimp only at hslot
    rcases hslot with hslot | hslot <;>
      simp [hslot, hD, ProverProofState.ann?, SimProverState.ann?]
  | idle =>
    simp [syncProofPure_simProver_idle_imp h hs hp, ProverProofState.ann?, SimProverState.ann?]

private theorem reconstructReal_update_rT_of_responded {rT : RTable cap κ} {sender : Fin 2}
    {idD idA idB : ℕ} {es tBits : List Bool} (hD : idD < cap κ)
    (hresp : sS.simProver sender idD = .responded idA idB es tBits) (v : Fin κ → Bool) :
    reconstructReal cap κ C (sS, sF) (Function.update rT (sender, ⟨idD, hD⟩) v) =
      reconstructReal cap κ C (sS, sF) rT := by
  refine reconstructReal_ext (fun _ _ => rfl) (fun s d => ?_) rfl fun s => ?_
  · by_cases e : (s, d) = (sender, idD)
    · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
      by_cases hm : s ∈ C <;> simp [reconstructProver, hm, hresp]
    · exact reconstructProver_congr rfl rfl fun hd =>
        Function.update_of_ne (fun eq : (s, (⟨d, hd⟩ : Fin (cap κ))) = (sender, ⟨idD, hD⟩) =>
          e (congrArg (fun p => (p.1, p.2.val)) eq)) v rT
  · by_cases hm : s ∈ C
    · simp [reconstructBank, hm]
    · refine reconstructBank_honest_ext hm (fun _ _ => rfl) (fun d _ _ => ?_)
        rfl (fun _ => rfl) rfl rfl
      dsimp only [reconstructAuxCell]
      by_cases e : (s, d) = (sender, ⟨idD, hD⟩)
      · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
        simp [hresp]
      · rw [Function.update_of_ne e]

private theorem reconstructReal_honest_bank {rT : RTable cap κ} {i : Fin 2}
    {sρ' : ComAndHybridState} {bR bF' : HComState}
    (hpb : ∀ s j, sρ'.proverBits s j =
      if s ∈ C then none else (Function.update sF.hcom.bank i bF' s).bits j)
    (hpr : sρ'.proverProof = reconstructProver cap κ C sS sF rT)
    (hver : sρ'.verifierProof = sS.simVerifier)
    (hb : bR = reconstructBank cap κ C sS
      { sF with hcom := { bank := Function.update sF.hcom.bank i bF' } } rT i) :
    (sρ', { bank := Function.update (reconstructBank cap κ C sS sF rT) i bR }) =
      reconstructReal cap κ C
        (sS, { sF with hcom := { bank := Function.update sF.hcom.bank i bF' } }) rT :=
  reconstructReal_ext hpb (fun s d => congrFun (congrFun hpr s) d) hver fun s => by
    dsimp only [reconstructReal]
    rcases eq_or_ne s i with rfl | es
    · simpa only [Function.update_self] using hb
    · rw [Function.update_of_ne es]
      by_cases hm : s ∈ C <;> simp [reconstructBank, hm, es]

private theorem hop1_subNet_delivery_branch {s1 : ComAndSimState} {sender : Fin 2}
    {bq : HComBackdoor} (hnoab : bq ≠ .abort) {p : Prop} [Decidable p]
    (hMid : Machine.closeEval (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
        (.inr (.inr (.inr (.inr ⟨sender, bq⟩))))).run (sS, sF)) =
      PMF.pure (.inr (.inr (.inr (HCom2State.stepBackdoor ⟨sender, bq⟩ s1.simHCom).1)),
        ({ s1 with simHCom := (HCom2State.stepBackdoor ⟨sender, bq⟩ s1.simHCom).2 },
          if p then (sF.stepBackdoor (.hcom ⟨sender, bq⟩)).2 else sF)))
    (hsyncR : ∀ rT, reconstructReal cap κ C (s1, sF) rT = reconstructReal cap κ C (sS, sF) rT)
    (h1 : SimInv cap κ C (s1, sF))
    (cond : HComState → Bool) (g_cd : (ℕ → Bool) → ℕ → Bool)
    (g_od : (List ℕ → Bool) → List ℕ → Bool)
    (hstep : ∀ b, b.stepBackdoor bq =
      if !b.aborted && cond b then
        (none, { b with comDelivered := g_cd b.comDelivered,
                        openDelivered := g_od b.openDelivered })
      else (none, b))
    (hcondEq : ∀ rT, cond ((reconstructReal cap κ C (s1, sF) rT).2.bank sender) =
      cond (s1.simHCom.bank sender)) :
    Hop1Step cap κ C (.inr (.inr (.inr (.inr ⟨sender, bq⟩)))) (sS, sF) := by
  refine hop1_det_inr hMid fun rT => ?_
  rw [closeEval_comAndProtocol_subNet, routedPure_inr, ← hsyncR rT]
  let sF' := if p then (sF.stepBackdoor (.hcom ⟨sender, bq⟩)).2 else sF
  have hF (s : Fin 2) : (sF'.hcom.bank s).bits = (sF.hcom.bank s).bits ∧
      (sF'.hcom.bank s).opened = (sF.hcom.bank s).opened ∧
      (sF'.hcom.bank s).aborted = (sF.hcom.bank s).aborted ∧ sF'.andSlots = sF.andSlots := by
    dsimp only [sF']
    split_ifs <;> try exact ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨HComAndState.stepBackdoor_bits .., HComAndState.stepBackdoor_opened .., by
      by_cases e : s = sender <;> simp [HComAndState.stepBackdoor, HCom2State.stepBackdoor, e,
        (sF.hcom.bank sender).stepBackdoor_aborted_of_ne hnoab], rfl⟩
  dsimp only [sF'] at hF
  have habEq : ((reconstructReal cap κ C (s1, sF) rT).2.bank sender).aborted =
      (s1.simHCom.bank sender).aborted := reconstructBank_aborted_sim h1 rT sender
  dsimp only [HCom2State.stepBackdoor]
  rw [hstep, hstep, habEq, hcondEq rT]
  simp only [apply_ite Prod.fst, apply_ite Prod.snd, ite_self]
  refine congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_ext
    (fun s _ => by simp [reconstructReal, (hF s).1])
    (fun s _ => by simp [reconstructReal, reconstructProver, (hF s).2.2.2]) rfl fun s => ?_))
  rcases eq_or_ne s sender with rfl | es
  · by_cases hm : s ∈ C
    · simp [reconstructReal, reconstructBank, hm]
    · cases (!(s1.simHCom.bank s).aborted && cond (s1.simHCom.bank s)) <;>
        simp [reconstructReal, reconstructBank, hm, (hF s).1, (hF s).2.1, (hF s).2.2.1,
          (hF s).2.2.2,
          show (s1.simHCom.bank s).aborted = (sF.hcom.bank s).aborted from (h1 s).aborted_eq]
  · by_cases hm : s ∈ C <;>
      simp [reconstructReal, reconstructBank, es, hm, (hF s).1, (hF s).2.1, (hF s).2.2.1,
        (hF s).2.2.2]

private theorem hop1_step_honestInput {i : Fin 2} (hi : i ∉ C) (x : HComAndInput)
    (h : SimInv cap κ C (sS, sF)) : Hop1Step cap κ C (.inl (i, x)) (sS, sF) := by
  have hsent := fun rT s => reconstructBank_stepReceiver_sentinel h rT s
  cases x with
  | commit id b =>
    refine hop1_det_honestInput hi _ (by simp) fun rT =>
      (closeEval_real_commit hi id b _ _).trans ?_
    have hcapF : (sF.hcom.bank i).cap = cap κ := (h i).idealCap
    dsimp only [reconstructReal, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    simp only [hi, ↓reduceIte, hcapF]
    cases hg : (decide (id < cap κ) && ((sF.hcom.bank i).bits id).isNone) with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      rfl
    | true =>
      obtain ⟨hlt, hn⟩ := (Bool.and_eq_true _ _).mp hg
      rw [decide_eq_true_eq] at hlt
      simp only [lt_of_lt_of_le hlt (le_extCap cap κ),
        show (reconstructBank cap κ C sS sF rT i).cap = extCap cap κ by simp [reconstructBank, hi],
        show ((reconstructBank cap κ C sS sF rT i).bits id).isNone = true by
          simp [reconstructBank, hi, hlt, hn], decide_true, Bool.true_and, ↓reduceIte]
      refine congrArg PMF.pure (congrArg (Prod.mk none) (reconstructReal_honest_bank
        (fun s j => by
          by_cases es : s = i <;> by_cases ej : j = id <;>
            simp [ComAndHybridState.setBit, es, ej, hi]) rfl rfl ?_))
      simp only [reconstructBank, hi, ↓reduceIte, Function.update_self]
      refine HComState.ext rfl (funext fun j => ?_) rfl rfl rfl rfl
      rcases eq_or_ne j id with rfl | ej
      · simp [hlt]
      · by_cases h1 : j < cap κ <;> simp only [h1, ↓reduceIte, Function.update_of_ne ej]
        refine reconstructAuxBit_congr fun d _ _ => ?_
        have hupd {k v} (hk : (sF.hcom.bank i).bits k = some v) :
            Function.update (sF.hcom.bank i).bits id (some b) k = some v := by
          rw [Function.update_of_ne (fun e => by simp [← e, hk] at hn), hk]
        have hval (a' b') (hs' : sF.andSlots i d.val = .pending a' b' ∨
            sF.andSlots i d.val = .verified a' b') :=
          exists_bits_of_bitsAndHolds (bits := (sF.hcom.bank i).bits)
            ((h i).honest_and_valid hi d.val a' b' hs').2.2.2
        dsimp only [reconstructAuxCell]
        cases hp : sS.simProver i d.val with
        | responded a' b' es' tBits =>
          obtain ⟨_, _, ha, hb, _⟩ :=
            hval a' b' ((h i).honest_prover_match hi d.val a' b' (Or.inr ⟨es', tBits, hp⟩))
          simp [ha, hb, hupd ha, hupd hb]
        | idle | committed _ _ =>
          cases hs' : sF.andSlots i d.val with
          | idle | aborted => rfl
          | pending a' b' | verified a' b' =>
            obtain ⟨_, _, _, hb, _⟩ := hval a' b' (by simp [hs'])
            simp [hb, hupd hb]
  | openLin ids =>
    refine hop1_det_honestInput hi _ (by simp) fun rT =>
      (closeEval_real_openLin hi ids _ _).trans ?_
    dsimp only [reconstructReal, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    cases hu : ids.all (· < cap κ) with
    | false =>
      have hallF : (sF.hcom.bank i).allCommitted ids = false := Bool.eq_false_iff.mpr fun hall => by
        simpa [hu] using ideal_allCommitted_imp_all_lt h i hall
      simp only [hallF, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      rfl
    | true =>
      have hbi : ∀ j ∈ ids, (reconstructBank cap κ C sS sF rT i).bits j =
          (sF.hcom.bank i).bits j := fun j hj => by
        simp [reconstructBank, hi, of_decide_eq_true (List.all_eq_true.mp hu j hj)]
      have hallEq : (reconstructBank cap κ C sS sF rT i).allCommitted ids =
          (sF.hcom.bank i).allCommitted ids :=
        allCommitted_congr fun j hj => congrArg Option.isSome (hbi j hj)
      simp only [↓reduceIte, hallEq, xorBits_congr hbi]
      cases (sF.hcom.bank i).allCommitted ids
      · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
        rfl
      simp only [↓reduceIte]
      refine congrArg PMF.pure (congrArg (Prod.mk none) (reconstructReal_honest_bank
        (fun s _ => by by_cases es : s = i <;> simp [es, hi]) rfl rfl ?_))
      simp only [reconstructBank, hi, ↓reduceIte, Function.update_self]
      exact HComState.ext rfl rfl rfl (funext fun l => by by_cases el : l = ids <;> simp [el, hu])
        rfl rfl
  | queryCommit id =>
    refine hop1_det_honestInput hi _ (by simp) fun rT =>
      (closeEval_real_queryCommit hi id _ _).trans ?_
    dsimp only [reconstructReal, HComAndState.stepInput, HCom2State.stepInput]
    by_cases hlt : id < cap κ
    · simp only [hlt, ↓reduceIte, HComState.stepReceiver, reconstructBank_aborted h rT (1 - i),
        (congrFun (reconstructBank_comDelivered rT (1 - i)) id).trans
          ((h (1 - i)).comDel_user id hlt)]
      rfl
    · have hcdF : (sF.hcom.bank (1 - i)).comDelivered id = false := Bool.eq_false_iff.mpr fun hc =>
        hlt ((h (1 - i)).idealBits_lt id ((h (1 - i)).idealComDel_bits id hc))
      simp only [hlt, ↓reduceIte]
      rw [hsent rT (1 - i)]
      simp only [HComState.stepReceiver, hcdF]
      cases (sF.hcom.bank (1 - i)).aborted <;> rfl
  | queryOpen ids =>
    refine hop1_det_honestInput hi _ (by simp) fun rT =>
      (closeEval_real_queryOpen hi ids _ _).trans ?_
    dsimp only [reconstructReal, HComAndState.stepInput, HCom2State.stepInput]
    cases hu : ids.all (· < cap κ) with
    | false =>
      have hodF : (sF.hcom.bank (1 - i)).openDelivered ids = false :=
        Bool.eq_false_iff.mpr fun ho => by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((h (1 - i)).idealOpenDel_opened ids ho)
        simpa [hu] using ideal_allCommitted_imp_all_lt h (1 - i)
          ((h (1 - i)).idealOpened_xor ids v hv).1
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hsent rT (1 - i)]
      simp only [HComState.stepReceiver, hodF]
      cases (sF.hcom.bank (1 - i)).aborted <;> rfl
    | true =>
      have hop : (reconstructBank cap κ C sS sF rT (1 - i)).opened ids =
          (sF.hcom.bank (1 - i)).opened ids := by
        by_cases hm : (1 - i) ∈ C <;>
          [simpa [reconstructBank, hm] using (h (1 - i)).corrupt_opened hm ids hu;
           simp only [reconstructBank, hm, ↓reduceIte, hu]]
      simp only [↓reduceIte, HComState.stepReceiver, reconstructBank_aborted h rT (1 - i), hop,
        (congrFun (reconstructBank_openDelivered rT (1 - i)) ids).trans
          ((h (1 - i)).openDel_user ids hu)]
      rfl
  | queryAnd idA idB idD =>
    refine hop1_det (st' := (sS, sF)) (by
        simp only [midMachine, hi, ↓reduceIte, StateT.run, Machine.closeEval_pure]
        rfl)
      fun rT => (closeEval_real_queryAnd hi idA idB idD _ _).trans ?_
    dsimp only [reconstructReal, HCom2State.stepInput]
    rw [hsent rT (1 - i)]
    cases sS.simVerifier (1 - i) idD <;> dsimp only <;>
      (try split_ifs) <;> cases (sF.hcom.bank (1 - i)).aborted <;> rfl
  | proveAnd idA idB idD =>
    have hMid := hop1_honestInput_ideal (cap := cap) (κ := κ) hi (.proveAnd idA idB idD)
      (by simp) sS sF
    have hidle_iff (rT : RTable cap κ) :
        reconstructProver cap κ C sS sF rT i idD = .idle ↔ sF.andSlots i idD = .idle := by
      simp only [reconstructProver, hi, ↓reduceIte]
      cases hp : sS.simProver i idD with
      | responded a' b' es' ts' =>
        rcases (h i).honest_prover_match hi idD a' b' (Or.inr ⟨es', ts', hp⟩) with hs | hs <;>
          simp [show sF.andSlots i idD = _ from hs]
      | idle | committed _ _ =>
        cases hs : sF.andSlots i idD with
        | idle => simp
        | aborted => exact ((h i).honest_and_no_abort hi idD hs).elim
        | pending a'' b'' | verified a'' b'' =>
          simp [((h i).honest_and_valid hi idD a'' b'' (by simp [hs])).2.2.1]
    by_cases hgo : sF.andSlots i idD = .idle ∧ sF.andHolds i idA idB idD = true
    · obtain ⟨hidle, hholds⟩ := hgo
      obtain ⟨a, b, ha, hb, hd⟩ := exists_bits_of_bitsAndHolds hholds
      have hD : idD < cap κ := (h i).idealBits_lt idD (by simp [hd])
      refine hop1_of_mid_map (μ := PMF.pure ())
        (g := fun _ => (none, (sS, sF.setAnd i idD (.pending idA idB))))
        (by simpa [HComAndState.stepInput, HComAndState.andHolds, bitsAndHolds, hidle, ha, hb, hd]
          using hMid) ?_
      have hReal (rT : RTable cap κ) :
          Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
            (.inl (i, .proveAnd idA idB idD))).run (reconstructReal cap κ C (sS, sF) rT)) =
          (PMF.uniformOfFintype (Fin κ → Bool)).map fun rVec => (none,
            reconstructReal cap κ C (sS, sF.setAnd i idD (.pending idA idB))
              (Function.update rT (i, ⟨idD, hD⟩) rVec)) :=
        (closeEval_real_proveAnd_go (idA := idA) (idB := idB) (idD := idD) (a := a) (b := b) hi
          ((hidle_iff rT).mpr hidle) (by simp [hi, ha]) (by simp [hi, hb])
          (by simp [hi, hd])).trans (congrArg (PMF.map · (PMF.uniformOfFintype (Fin κ → Bool)))
            (_root_.funext fun rVec =>
              congrArg (Prod.mk none) (reconstructReal_proveAnd h hi hidle hb hD rVec)))
      simp only [hReal, PMF.pure_bind, PMF.map]
      refine Eq.trans ?_ (Probability.PMF.bind_uniformOfFintype_update (i := (i, ⟨idD, hD⟩))
        (F := fun rT : RTable cap κ => PMF.pure ((none : Option HComAndOutput),
          reconstructReal cap κ C (sS, sF.setAnd i idD (.pending idA idB)) rT))).symm
      pmf_swap
    · refine hop1_det (r := none) (st' := (sS, sF))
        (by simpa [HComAndState.stepInput, Bool.eq_false_iff.mpr fun hc =>
          hgo ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).1,
            ((Bool.and_eq_true _ _).mp hc).2⟩] using hMid)
        fun rT => closeEval_real_proveAnd_noop hi fun ⟨h1, h2⟩ => hgo ⟨(hidle_iff rT).mp h1, by
          simpa [reconstructReal, HComAndState.andHolds, bitsAndHolds, hi] using h2⟩

private theorem evalCheckAuxCom_congr_cd {b₁ b₂ : HComState} {c κ idD : ℕ}
    (hcd : b₁.comDelivered = b₂.comDelivered) :
    ∀ k, evalCheckAuxCom b₁ c κ idD k = evalCheckAuxCom b₂ c κ idD k
  | 0 => rfl
  | k + 1 => by simp [evalCheckAuxCom, evalCheckAuxCom_congr_cd hcd k, hcd]

private theorem evalVerifyAux_reconstruct (rT : RTable cap κ)
    (sender : Fin 2) (idD idA idB : ℕ) (es : List Bool) :
    ∀ k, evalVerifyAux (reconstructBank cap κ C sS sF rT sender) (cap κ) κ idD idA idB es k =
      evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es k
  | 0 => rfl
  | k + 1 => by
    dsimp only [evalVerifyAux]
    rw [evalVerifyAux_reconstruct rT sender idD idA idB es k]
    have hop {l : List ℕ} (hnu : l.all (· < cap κ) = false) :=
      reconstructBank_opened_eq (C := C) (sS := sS) (sF := sF) rT sender (ids := l)
        fun _ hu => absurd (hnu.symm.trans hu) Bool.false_ne_true
    simp only [congrFun (reconstructBank_openDelivered rT sender), hop (andLin1_not_user ..)]
    split_ifs <;> try rfl
    cases (sS.simHCom.bank sender).opened _ <;> simp only [hop (andLin2_not_user ..)]

private theorem reconstructReal_setVerifier_andSlots {sF' : HComAndState} {rT : RTable cap κ}
    {sender : Fin 2} {idD : ℕ} {vSt : VerifierProofState}
    (hhc : sF'.hcom = sF.hcom)
    (hslots : ∀ s ∉ C, ∀ d, sF'.andSlots s d = sF.andSlots s d ∨
      ∃ a b, sF.andSlots s d = .pending a b ∧ sF'.andSlots s d = .verified a b) :
    ((reconstructReal cap κ C (sS, sF) rT).1.setVerifier sender idD vSt,
      (reconstructReal cap κ C (sS, sF) rT).2) =
      reconstructReal cap κ C (sS.setVerifier sender idD vSt, sF') rT := by
  have hmatch {α : Type} (s : Fin 2) (hm : s ∉ C) (d : ℕ) (f : ℕ → ℕ → α) (g : α) :
      (match sF.andSlots s d with
        | .pending a b | .verified a b => f a b | .idle | .aborted => g) =
      (match sF'.andSlots s d with
        | .pending a b | .verified a b => f a b | .idle | .aborted => g) := by
    rcases hslots s hm d with heq | ⟨_, _, h1s, h2s⟩ <;> [rw [heq]; rw [h1s, h2s]]
  refine reconstructReal_ext (fun _ _ => by simp [reconstructReal, hhc]) (fun s d => ?_)
    (by simp [reconstructReal, ComAndHybridState.setVerifier, ComAndSimState.setVerifier])
    fun s => ?_
  · by_cases hm : s ∈ C
    · simp [reconstructReal, ComAndHybridState.setVerifier, reconstructProver, hm]
    · simp only [reconstructReal, ComAndHybridState.setVerifier, ComAndSimState.setVerifier,
        reconstructProver, hm, ↓reduceIte]
      cases sS.simProver s d <;> first | rfl | exact hmatch s hm d _ _
  · by_cases hm : s ∈ C
    · simp [reconstructReal, reconstructBank, hm]
    · refine reconstructBank_honest_ext hm (fun _ _ => by rw [hhc]) (fun d _ _ => ?_)
        (by simp [com_and_simps]) (fun _ => by simp [com_and_simps, hhc])
        (by simp [com_and_simps]) (by rw [hhc])
      simp only [reconstructAuxCell, com_and_simps, hhc]
      cases sS.simProver s d.val <;> first | rfl | exact hmatch s hm d.val _ _

private theorem closeEval_real_syncProof (C : Finset (Fin 2))
    (sS : ComAndSimState) (sF : HComAndState) (nq : ComAndNetQ) (sender : Fin 2) (idD : ℕ)
    (rT : RTable cap κ) :
    Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inl nq)))).run (reconstructReal cap κ C (sS, sF) rT)) =
      Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inl nq)))).run
        (reconstructReal cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) rT)) :=
  congrArg (fun p => Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
    (.inr (.inr (.inl nq)))).run p)) (reconstructReal_syncProof sender idD).symm

private theorem reconstructReal_setVerifier_corrupt {sF' : HComAndState} {rT : RTable cap κ}
    {sender : Fin 2} (hm : sender ∈ C) {idD : ℕ} {v : VerifierProofState}
    (hh : sF'.hcom = sF.hcom)
    (ha : ∀ s d, (s, d) ≠ (sender, idD) → sF'.andSlots s d = sF.andSlots s d) :
    ((reconstructReal cap κ C (sS, sF) rT).1.setVerifier sender idD v,
      (reconstructReal cap κ C (sS, sF) rT).2) =
      reconstructReal cap κ C (sS.setVerifier sender idD v, sF') rT :=
  reconstructReal_setVerifier_andSlots hh fun s hns d =>
    Or.inl (ha s d fun eq => hns ((Prod.mk.inj eq).1 ▸ hm))

private theorem hop1_step_hybridNet (nq : ComAndNetQ) (h : SimInv cap κ C (sS, sF)) :
    Hop1Step cap κ C (.inr (.inr (.inl nq))) (sS, sF) := by
  cases nq with
  | readProof sender idD =>
    have hMid := closeEval_ideal_readProof cap κ C sender idD sS sF
    by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte] at hMid
    · exact hop1_det_inr hMid fun rT => (closeEval_real_readProof sender idD _ _).trans (by
        simp only [hm, ↓reduceIte]
        rfl)
    · exact hop1_det_inr hMid fun rT => by
        simpa only [hm, ↓reduceIte, reconstructReal, reconstructProver_ann_eq h rT sender idD hm]
          using (closeEval_real_syncProof C sS sF (.readProof sender idD) sender idD rT).trans
            (closeEval_real_readProof sender idD _ _)
  | sendChallenge sender idA idB idD =>
    have hMid := closeEval_ideal_sendChallenge cap κ C sender idA idB idD sS sF
    by_cases hv : (1 - sender) ∈ C <;> simp only [hv, ↓reduceIte] at hMid
    · exact hop1_det_inr hMid fun rT => (closeEval_real_sendChallenge (C := C)
        sender idA idB idD _ _ (reconstructBank_sentinel h rT sender)).trans (by
          simp only [hv, ↓reduceIte]
          rfl)
    have h1 := simInv_syncProof (sender := sender) (idD := idD) h
    have hauth (rT : RTable cap κ) : (if sender ∈ C then true else (reconstructProver cap κ C
        (syncProofPure C (cap κ) κ sender idD sS sF) sF rT sender idD).ann? == some (idA, idB)) =
        (if sender ∈ C then true else ((syncProofPure C (cap κ) κ sender idD sS sF).simProver
          sender idD).ann? == some (idA, idB)) := by
      split_ifs with hm <;> [rfl; simp only [reconstructProver_ann_eq h rT sender idD hm]]
    have hRealSC0 (rT : RTable cap κ) := (closeEval_real_syncProof C sS sF
      (.sendChallenge sender idA idB idD) sender idD rT).trans (closeEval_real_sendChallenge
      (C := C) sender idA idB idD _ _ (reconstructBank_sentinel h1 rT sender))
    generalize syncProofPure C (cap κ) κ sender idD sS sF = s1 at hMid h1 hauth hRealSC0
    have hRealSC (rT : RTable cap κ) := by
      simpa only [hv, ↓reduceIte, reconstructReal] using hRealSC0 rT
    cases hvs : s1.simVerifier sender idD <;> simp only [hvs] at hMid <;>
      try exact hop1_det_inr hMid fun rT => by simpa only [hvs, reconstructReal] using hRealSC rT
    · have hcdEq := @reconstructBank_comDelivered cap κ C s1 sF
      have hRealIdle (rT : RTable cap κ) := by
        simpa only [hvs, hauth rT, reconstructBank_aborted_sim h1 rT sender, hcdEq rT sender,
          evalCheckAuxCom_congr_cd (hcdEq rT sender) κ] using hRealSC rT
      cases hc : sendChallengeCond (cap κ) κ C s1 sender idA idB idD <;>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at hMid
      · exact hop1_det_inr hMid fun rT => by
          simpa only [hc, Bool.false_eq_true, ↓reduceIte, reconstructReal] using hRealIdle rT
      · refine hop1_of_mid_map hMid ?_
        simp only [hRealIdle, hc, ↓reduceIte, reconstructReal, PMF.map]
        pmf_swap
    · rename_i a' b' es
      cases hbeq : (decide (a' = idA) && decide (b' = idB)) <;>
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hMid <;>
        exact hop1_det_inr hMid fun rT => by
          simpa only [hvs, hbeq, Bool.false_eq_true, ↓reduceIte, reconstructReal] using hRealSC rT
  | deliverChallenge sender idD es =>
    have hMid := closeEval_ideal_deliverChallenge cap κ C sender idD es sS sF
    by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte] at hMid
    · exact hop1_det_inr hMid fun rT => (closeEval_real_deliverChallenge sender idD es _ _).trans
        (by
          simp only [hm, ↓reduceIte]
          rfl)
    have h1 := simInv_syncProof (sender := sender) (idD := idD) h
    have hIdleImp := fun hp => syncProofPure_simProver_idle_imp (idD := idD) h hm hp
    have hRealDC (rT : RTable cap κ) := (closeEval_real_syncProof C sS sF (.deliverChallenge
      sender idD es) sender idD rT).trans (closeEval_real_deliverChallenge sender idD es _ _)
    generalize syncProofPure C (cap κ) κ sender idD sS sF = s1 at hMid h1 hIdleImp hRealDC
    cases hp : s1.simProver sender idD <;> simp only [hp] at hMid
    · exact hop1_det_inr hMid fun rT => by
        simpa only [hm, reconstructProver, hp, hIdleImp hp, ↓reduceIte, reconstructReal]
          using hRealDC rT
    · rename_i idA idB
      have hslot := (h1 sender).honest_prover_match hm idD idA idB (Or.inl hp)
      have ⟨_, _, hD, hholds⟩ := (h1 sender).honest_and_valid hm idD idA idB hslot
      dsimp only at hslot hholds
      have hpr (rT : RTable cap κ) : reconstructProver cap κ C s1 sF rT sender idD =
          .committed idA idB (List.ofFn (rT (sender, ⟨idD, hD⟩))) := by
        rcases hslot with hs' | hs' <;> simp [reconstructProver, hm, hp, hs', hD]
      by_cases hlen : es.length = κ <;> simp only [hlen, ↓reduceIte] at hMid
      · obtain ⟨a, b, ha, hb, hd⟩ := exists_bits_of_bitsAndHolds hholds
        let xorInv : (Fin κ → Bool) → _ := fun v r => v r ^^ (es.getD r.val false && a)
        have hinv : Function.Involutive xorInv := fun v => _root_.funext fun r =>
          (by decide : ∀ p q : Bool, ((p ^^ q) ^^ q) = p) (v r) (es.getD r.val false && a)
        have hReal (rT : RTable cap κ) := (hRealDC rT).trans (by
          simp only [hm, hpr rT, hlen, ha, Option.getD_some, ↓reduceIte]
          exact congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_deliverChallenge
            (es := es) h1 hm hp hD ha hb hd)))
        refine hop1_of_mid_map (hMid.trans ((congrArg (PMF.map _)
          (eval_sampleBits κ)).trans (PMF.map_comp _ _ _))) ?_
        simp only [hReal]
        refine (Probability.PMF.bind_uniformOfFintype_update
          (i := (sender, ⟨idD, hD⟩)) _).trans ?_
        relabel_uniform ← hinv.toPerm with tVec
        simp only [PMF.map]
        refine congrArg _ (_root_.funext fun rT => ?_)
        simp only [Function.update_self, show (fun r => (hinv.toPerm : Equiv.Perm _) tVec r ^^
          (es.getD r.val false && a)) = tVec from hinv tVec]
        exact congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_update_rT_of_responded
          (idA := idA) (idB := idB) (es := es) (tBits := List.ofFn tVec) hD (by simp) _))
      · exact hop1_det_inr hMid fun rT => by
          simpa only [hm, hpr rT, hlen, ↓reduceIte, reconstructReal] using hRealDC rT
    · exact hop1_det_inr hMid fun rT => by
        simpa only [hm, reconstructProver, hp, ↓reduceIte, reconstructReal] using hRealDC rT
  | finishVerify sender idD =>
    have hMid := closeEval_ideal_finishVerify cap κ C sender idD sS sF
    have hRealFV (rT : RTable cap κ) := closeEval_real_finishVerify (C := C) sender idD
      (reconstructReal cap κ C (sS, sF) rT).1 (reconstructReal cap κ C (sS, sF) rT).2
      (reconstructBank_sentinel h rT sender)
    by_cases hv : (1 - sender) ∈ C <;> simp only [hv, ↓reduceIte] at hMid
    · exact hop1_det_inr hMid fun rT => (hRealFV rT).trans (by
        simp only [hv, ↓reduceIte]
        rfl)
    have hV (rT : RTable cap κ) :
        (reconstructReal cap κ C (sS, sF) rT).1.verifierProof = sS.simVerifier := rfl
    have hBk (rT : RTable cap κ) :
        (reconstructReal cap κ C (sS, sF) rT).2.bank sender =
          reconstructBank cap κ C sS sF rT sender := rfl
    cases hvs : sS.simVerifier sender idD <;> simp only [hvs] at hMid <;>
      try exact hop1_det_inr hMid fun rT => (hRealFV rT).trans (by
        simp only [hv, ↓reduceIte, hV, hvs]
        rfl)
    rename_i idA idB es
    cases hab : (sS.simHCom.bank sender).aborted <;>
      simp only [hab, Bool.false_eq_true, ↓reduceIte] at hMid <;>
      try exact hop1_det_inr hMid fun rT => (hRealFV rT).trans (by
        simp only [hv, ↓reduceIte, hV, hvs, hBk, reconstructBank_aborted_sim h rT sender, hab]
        rfl)
    have hRealFV' (rT : RTable cap κ) := by
      simpa only [hv, ↓reduceIte, hV, hvs, hBk, reconstructBank_aborted_sim h rT sender, hab,
        Bool.false_eq_true, evalVerifyAux_reconstruct (cap := cap) (κ := κ) (C := C)
          (sS := sS) (sF := sF) rT sender idD idA idB es κ] using hRealFV rT
    cases hev : evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es κ <;>
      simp only [hev] at hMid <;>
      try exact hop1_det_inr hMid fun rT => (hRealFV' rT).trans (by
        simp only [hev]
        rfl)
    · by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte] at hMid
      · have hC := stepCorruptAccept_preserves sF sender idA idB idD
        exact hop1_det_inr hMid fun rT => (hRealFV' rT).trans (by
          simp only [hev, ← reconstructReal_setVerifier_corrupt hm hC.1 hC.2]
          rfl)
      · have hpend : sF.andSlots sender idD = .pending idA idB :=
          ((h sender).honest_ver_chal hm hv idD idA idB es hvs).1
        have hF1 : (sF.stepBackdoor (.deliverAnd sender idD)).2 =
            sF.setAnd sender idD (.verified idA idB) := by
          simp [HComAndState.stepBackdoor, hpend,
            show (sF.hcom.bank sender).aborted = false from (h sender).aborted_eq.symm.trans hab]
        exact hop1_det_inr hMid fun rT => (hRealFV' rT).trans (by
          simp only [hev]
          exact congrArg PMF.pure (congrArg (Prod.mk _)
            (reconstructReal_setVerifier_andSlots (hF1 ▸ rfl) fun s _ d => by
              rw [hF1]
              by_cases es' : s = sender <;> by_cases ed : d = idD <;>
                simp [HComAndState.setAnd, es', ed, hpend])))
    · by_cases hm : sender ∈ C
      · have hA := stepBackdoor_abortAnd_preserves sF sender idD
        exact hop1_det_inr hMid fun rT => (hRealFV' rT).trans (by
          simp only [hev, ← reconstructReal_setVerifier_corrupt hm hA.1 hA.2]
          rfl)
      · exact (evalVerifyAux_ne_rejected idA es
          ((h sender).honest_aux_lin2_no_true hm idD idB) κ hev).elim

private theorem hop1_subNet_corrupt_write {i : Fin 2} (hi : i ∈ C) (cmd : HComInput)
    (cmdF : HComAndInput) {p : Prop} [Decidable p]
    (hstep : ∀ b : HCom2State, b.stepInput i cmd =
      (((b.bank i).stepSender cmd).1,
        { bank := Function.update b.bank i ((b.bank i).stepSender cmd).2 }))
    (hF : (sF.stepInput i cmdF).2 = { sF with hcom := (sF.hcom.stepInput i cmd).2 })
    (hMid : Machine.closeEval (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
        (.inr (.inr (.inr (.inl (i, cmd)))))).run (sS, sF)) =
      let res := sS.simHCom.stepInput i cmd
      PMF.pure (.inr (.inr (.inl res.1)),
        ({ sS with simHCom := res.2 }, if p then (sF.stepInput i cmdF).2 else sF))) :
    Hop1Step cap κ C (.inr (.inr (.inr (.inl (i, cmd))))) (sS, sF) := by
  have hFstep : ∀ s ≠ i, ((if p then (sF.stepInput i cmdF).2 else sF).hcom.bank s) =
      sF.hcom.bank s := fun s hne => by split_ifs <;> simp [hF, hstep, hne]
  have hFand : (if p then (sF.stepInput i cmdF).2 else sF).andSlots = sF.andSlots := by
    split_ifs <;> simp [hF]
  refine hop1_det_inr hMid fun rT => ?_
  rw [closeEval_comAndProtocol_subNet, routedPure_inl_of_mem _ _ hi, hstep, hstep,
    show (reconstructReal cap κ C (sS, sF) rT).2.bank i = sS.simHCom.bank i by
      simp [reconstructReal, reconstructBank, hi]]
  refine congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_ext
    (fun s _ => by
      by_cases hm : s ∈ C <;> [simp [reconstructReal, hm];
        simp [reconstructReal, hm, hFstep s fun e => hm (e ▸ hi)]])
    (fun s _ => by by_cases hm : s ∈ C <;> simp [reconstructReal, reconstructProver, hm, hFand])
    rfl fun s => ?_))
  rcases eq_or_ne s i with rfl | es
  · simp [reconstructReal, reconstructBank, hi]
  · simp only [reconstructReal, Function.update_of_ne es, reconstructBank]
    by_cases hm : s ∈ C <;> simp [hm, hFstep s es, hFand]

private theorem hop1_subNet_backdoor_query {s1 : ComAndSimState} {sender : Fin 2}
    {bq : HComBackdoor}
    (hMid : Machine.closeEval (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
        (.inr (.inr (.inr (.inr ⟨sender, bq⟩))))).run (sS, sF)) =
      PMF.pure (.inr (.inr (.inr (HCom2State.stepBackdoor ⟨sender, bq⟩ s1.simHCom).1)),
        ({ s1 with simHCom := (HCom2State.stepBackdoor ⟨sender, bq⟩ s1.simHCom).2 }, sF)))
    (hsyncR : ∀ rT, reconstructReal cap κ C (s1, sF) rT = reconstructReal cap κ C (sS, sF) rT)
    (h1 : SimInv cap κ C (s1, sF))
    (hstep : ∀ b : HComState, (b.stepBackdoor bq).2 = b)
    (hout : ∀ rT,
      (reconstructBank cap κ C s1 sF rT sender).aborted = (s1.simHCom.bank sender).aborted →
      ((reconstructBank cap κ C s1 sF rT sender).stepBackdoor bq).1 =
        ((s1.simHCom.bank sender).stepBackdoor bq).1) :
    Hop1Step cap κ C (.inr (.inr (.inr (.inr ⟨sender, bq⟩)))) (sS, sF) := by
  refine hop1_det_inr hMid fun rT => ?_
  rw [closeEval_comAndProtocol_subNet, routedPure_inr, ← hsyncR rT]
  dsimp only [reconstructReal, HCom2State.stepBackdoor]
  rw [hout rT (reconstructBank_aborted_sim h1 rT sender), hstep, hstep,
    Function.update_eq_self, Function.update_eq_self]

private theorem hop1_step_subNet (subQ : RoutedNetQ 2 HComInput HCom2Backdoor)
    (h : SimInv cap κ C (sS, sF)) : Hop1Step cap κ C (.inr (.inr (.inr subQ))) (sS, sF) := by
  rcases subQ with ⟨i, cmd⟩ | ⟨sender, bq⟩
  · have hMid := closeEval_ideal_corruptHCom cap κ C i cmd sS sF
    by_cases hi : i ∈ C <;>
      simp only [hi, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hMid
    · cases cmd with
      | commit id b => exact hop1_subNet_corrupt_write hi _ (.commit id b) (fun _ => rfl) rfl hMid
      | openLin ids => exact hop1_subNet_corrupt_write hi _ (.openLin ids) (fun _ => rfl) rfl hMid
      | queryCommit id =>
        refine hop1_det_inr hMid fun rT => ?_
        rw [closeEval_comAndProtocol_subNet, routedPure_inl_of_mem _ _ hi]
        dsimp only [reconstructReal, HCom2State.stepInput, HComState.stepReceiver]
        rw [congrFun (reconstructBank_comDelivered rT (1 - i)) id,
          reconstructBank_aborted_sim h rT (1 - i)]
      | queryOpen ids =>
        refine hop1_det_inr hMid fun rT => ?_
        rw [closeEval_comAndProtocol_subNet, routedPure_inl_of_mem _ _ hi]
        dsimp only [reconstructReal, HCom2State.stepInput, HComState.stepReceiver]
        rw [congrFun (reconstructBank_openDelivered rT (1 - i)) ids,
          reconstructBank_aborted_sim h rT (1 - i)]
        cases hd : (sS.simHCom.bank (1 - i)).openDelivered ids with
        | false => rfl
        | true =>
          simp only [↓reduceIte, reconstructBank_opened_eq rT (1 - i) fun hm hu => by
            obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((h (1 - i)).openDel_opened ids hd)
            exact ((h (1 - i)).honest_opened_sub hm ids v hu hv).trans hv.symm]
          rfl
    · exact hop1_det_inr hMid fun rT => by
        rw [closeEval_comAndProtocol_subNet, routedPure_inl_of_notMem _ _ hi]
  · have hMid := closeEval_ideal_hcomBackdoor cap κ C sender bq sS sF
    cases bq with
    | queryCommit id =>
      exact hop1_subNet_backdoor_query hMid (fun _ => reconstructReal_syncSlot sender id)
        (simInv_syncSlot h) (fun _ => rfl) fun _ hab => by
          simp only [HComState.stepBackdoor, reconstructBank_bits_isSome_after_syncSlot h id, hab]
    | queryOpen ids =>
      exact hop1_subNet_backdoor_query hMid (fun _ => reconstructReal_syncUserOpen sender ids)
        (simInv_syncUserOpen h) (fun _ => rfl) fun rT hab => by
          simp only [HComState.stepBackdoor, hab, reconstructBank_opened_eq rT sender fun _ hu =>
            (syncUserOpenPure_opened_eq (sender := sender) h hu).symm]
    | deliverCommit id =>
      exact hop1_subNet_delivery_branch (by simp) hMid
        (fun _ => reconstructReal_syncSlot sender id) (simInv_syncSlot h)
        (fun b => (b.bits id).isSome) (fun m => Function.update m id true) _root_.id
        (fun _ => rfl) (fun _ => reconstructBank_bits_isSome_after_syncSlot h id)
    | deliverOpen ids =>
      exact hop1_subNet_delivery_branch (by simp) hMid
        (fun _ => reconstructReal_syncUserOpen sender ids) (simInv_syncUserOpen h)
        (fun b => (b.opened ids).isSome) _root_.id (fun m => Function.update m ids true)
        (fun _ => rfl) fun rT => congrArg Option.isSome (reconstructBank_opened_eq rT sender
          fun _ hu => (syncUserOpenPure_opened_eq (sender := sender) h hu).symm)
    | abort =>
      refine hop1_det_inr hMid fun rT => ?_
      rw [closeEval_comAndProtocol_subNet, routedPure_inr]
      refine congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_ext
        (fun s _ => by by_cases es : s = sender <;> simp [reconstructReal,
          HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor, es])
        (fun _ _ => rfl) rfl fun s => by
          rcases eq_or_ne s sender with rfl | es <;> by_cases hm : s ∈ C <;>
            simp [reconstructReal, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
              HComState.stepBackdoor, reconstructBank, *]))

end Hop1

/-- Exact `0`-error kernel intertwining between the real execution of `comAndProtocol cap`
and `midMachine cap` for every environment program `prog` and static corruption set `C`. -/
theorem eval_exec_real_eq_mid {α : Type} (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (prog : ProbOracleComp ComAndExecSpec α) :
    ((corruptRouter C (comAndProtocol cap κ C)).run prog).eval =
      ((midMachine cap κ C).run prog).eval := by
  let μ : (ComAndSimState × HComAndState) → PMF (ComAndHybridState × HCom2State) :=
    fun st => (PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C st)
  refine Machine.eval_run_eq_of_kernel (corruptRouter C (comAndProtocol cap κ C))
    (midMachine cap κ C) (SimInv cap κ C) μ ?_ (simInv_mid_step cap κ C) ?_ ?_ prog
  · intro q st hI
    rcases st with ⟨sS, sF⟩
    rcases q with ⟨i, x⟩ | nq
    · by_cases hi : i ∈ C
      · refine hop1_det (r := none) (st' := (sS, sF)) ?_ fun rT => ?_
        · cases x with
          | queryAnd _ _ _ =>
            simp only [midMachine, hi, ↓reduceIte, StateT.run_pure, Machine.closeEval_pure]
          | commit _ _ | openLin _ | queryCommit _ | queryOpen _ | proveAnd _ _ _ =>
            exact (closeEval_ideal_inl cap κ C i _ sS sF).trans (ite_eq_left hi)
        · exact (congrArg (fun p => Machine.closeEval (p.run (reconstructReal cap κ C (sS, sF) rT)))
            (corruptRouter_handle_inl_of_mem C (comAndProtocol cap κ C) hi x)).trans
            (Machine.closeEval_pure _)
      · exact hop1_step_honestInput hi x hI
    · rcases nq with ⟨i, x⟩ | nq | subQ
      · refine hop1_det_inr (closeEval_ideal_inr_of_pure cap κ C (.inl (i, x)) sS sS sF sF
            (.inl none) (comAndSim_handle_inl .. ▸ rfl)) fun rT =>
          closeEval_corruptRouter_compose_routed_party (comAndHybrid cap)
            (fHCom2 (extCap cap)).toProtocol κ C i x _ _ fun hi =>
              comAndHybrid_handle_corruptParty cap κ C hi x _
      · exact hop1_step_hybridNet nq hI
      · exact hop1_step_subNet subQ hI
  · refine (realMachine_init_eval cap κ C).trans (Eq.trans ?_
      ((congrArg (fun m => PMF.bind m μ) (midMachine_init_eval cap κ C)).trans
        (PMF.pure_bind _ _)).symm)
    dsimp only [μ]
    rw [show reconstructReal cap κ C
          ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ)) =
        Function.const _ (({} : ComAndHybridState), HCom2State.init (extCap cap κ)) from
      _root_.funext (reconstructReal_init cap κ C), PMF.map_const]
  · intro st hst
    rw [midMachine_init_eval] at hst
    supp_cases hst
    exact simInv_init cap κ C


end Cslib.Crypto.Protocols.UC
