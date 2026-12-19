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
  by_cases e : s = s₀
  · exact e ▸ hAt
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hSame s e
    rw [h1, h2, h3, h4, h5]
    exact h s

theorem simInv_init (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2)) :
    SimInv cap κ C ({ simHCom := HCom2State.init (extCap cap κ) }, HComAndState.init (cap κ)) := by
  intro _
  refine ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ _ => rfl, fun _ _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ _ => ⟨rfl, rfl⟩,
    ?_, fun _ _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun _ _ _ => ⟨rfl, fun _ _ h => by cases h⟩⟩ <;>
    simp [HComAndState.init, HCom2State.init]

private theorem simInv_syncUserCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {id : ℕ}
    (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C) (hid : id < cap κ) :
    SimInv cap κ C (syncUserCommitPure sender id sS sF, sF) := by
  dsimp only [syncUserCommitPure]
  split_ifs with h1 h2
  · exact h
  · refine simInv_at sender h (fun _ ne => by simp [ne]) ?_
    have h0 := h sender
    simp only [com_and_simps, Function.update_self]
    exact
      { h0 with
        simBits_lt := fun i hb => by
          rcases eq_or_ne i id with rfl | ne
          · grind
          · exact h0.simBits_lt i (by simpa [ne] using hb)
        comDel_bits := fun i hd => by by_cases eq : i = id <;> simp [eq, h0.comDel_bits i hd]
        corrupt_bits := fun hm => (hs hm).elim
        corrupt_opened_xor := fun hm => (hs hm).elim
        corrupt_ver_chal := fun hm => (hs hm).elim
        honest_bits_sub := fun hns i hi hb => by
          rcases eq_or_ne i id with rfl | ne
          · exact h2
          · exact h0.honest_bits_sub hns i hi (by simpa [ne] using hb)
        honest_aux_bits := fun hns i hge => by
          dsimp only
          rw [Function.update_of_ne (by omega)]
          exact h0.honest_aux_bits hns i hge }
  · exact h

private theorem simInv_syncUserOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {ids : List ℕ}
    (h : SimInv cap κ C (sS, sF)) :
    SimInv cap κ C (syncUserOpenPure C (cap κ) sender ids sS sF, sF) := by
  dsimp only [syncUserOpenPure]
  split_ifs with hg
  · exact h
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
      Bool.not_eq_false] at hg
    obtain ⟨⟨hs, hu⟩, _⟩ := hg
    cases ho : (sF.hcom.bank sender).opened ids with
    | none => exact h
    | some v =>
      refine simInv_at sender h (fun _ ne => by simp [ne]) ?_
      have h0 := h sender
      simp only [com_and_simps, Function.update_self]
      exact
        { h0 with
          openDel_opened := fun l hd => by
            by_cases eq : l = ids <;> simp [eq, h0.openDel_opened l hd]
          corrupt_opened := fun hm => (hs hm).elim
          corrupt_opened_xor := fun hm => (hs hm).elim
          honest_opened_sub := fun hns l w hl hlo => by
            rcases eq_or_ne l ids with rfl | ne
            · simp only [Function.update_self, Option.some.injEq] at hlo
              exact hlo ▸ ho
            · exact h0.honest_opened_sub hns l w hl (by simpa [ne] using hlo)
          honest_aux_lin2_no_true := fun hns d b r e' t => by
            dsimp only
            rw [Function.update_of_ne (by grind)]
            exact h0.honest_aux_lin2_no_true hns d b r e' t }

theorem simInv_syncProof {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD : ℕ}
    (h : SimInv cap κ C (sS, sF)) :
    SimInv cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) := by
  dsimp only [syncProofPure]
  split_ifs with hg
  · exact h
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      not_or, not_not] at hg
    obtain ⟨⟨hs, hidle⟩, hidD⟩ := hg
    have h0 := h sender
    obtain ⟨hcap, hcd, hop, hod, hab, hbits⟩ :=
      markAuxCommitted_spec (sS.simHCom.bank sender) (cap κ) κ idD κ
    cases hslot : sF.andSlots sender idD with
    | idle | aborted => exact h
    | pending idA idB | verified idA idB =>
      refine simInv_at sender h (fun _ ne => by simp [ne]) ?_
      simp only [com_and_simps, Function.update_self]
      exact
        { h0 with
          simCap := hcap.trans h0.simCap
          aborted_eq := hab.trans h0.aborted_eq
          comDel_user := fun i hi => hcd ▸ h0.comDel_user i hi
          openDel_user := fun l hl => hod ▸ h0.openDel_user l hl
          simBits_lt := fun i hb => by
            rcases (hbits i).mp hb with hb0 | ⟨r, hr, rfl | rfl⟩
            · exact h0.simBits_lt i hb0
            · exact andRSlot_lt hidD hr
            · exact andUSlot_lt hidD hr
          comDel_bits := fun i hd => (hbits i).mpr (Or.inl (h0.comDel_bits i (hcd ▸ hd)))
          openDel_opened := fun l hd => hop ▸ h0.openDel_opened l (hod ▸ hd)
          corrupt_bits := fun hm => (hs hm).elim
          corrupt_opened := fun hm => (hs hm).elim
          corrupt_opened_xor := fun hm => (hs hm).elim
          corrupt_prover_idle := fun hm => (hs hm).elim
          corrupt_ver_chal := fun hm => (hs hm).elim
          honest_bits_sub := fun hns i hi hb => by
            rcases (hbits i).mp hb with hb0 | ⟨r, _, rfl | rfl⟩
            · exact h0.honest_bits_sub hns i hi hb0
            · grind
            · grind
          honest_opened_sub := fun hns l w hl hlo => h0.honest_opened_sub hns l w hl (hop ▸ hlo)
          honest_prover_match := fun hns d a b hp => by
            rcases eq_or_ne d idD with rfl | ed
            · simp only [Function.update_self, SimProverState.committed.injEq, reduceCtorEq,
                exists_false, or_false] at hp
              simp [hp, hslot]
            · exact h0.honest_prover_match hns d a b (by simpa [ed] using hp)
          honest_resp_len := fun hns d a b es ts hr => by
            rcases eq_or_ne d idD with rfl | ed
            · simp only [Function.update_self, reduceCtorEq] at hr
            · exact h0.honest_resp_len hns d a b es ts (by simpa [ed] using hr)
          honest_aux_bits := fun hns i hge => by
            rw [hbits, h0.honest_aux_bits hns i hge]
            constructor
            · rintro (⟨d, hd, r, hr, hs', hne⟩ | ⟨r, hr, hs'⟩)
              · rcases eq_or_ne d idD with rfl | ed
                · exact (hne hidle).elim
                · exact ⟨d, hd, r, hr, hs', by simpa [ed] using hne⟩
              · exact ⟨idD, hidD, r, hr, hs', by simp⟩
            · rintro ⟨d, hd, r, hr, hs', hne⟩
              rcases eq_or_ne d idD with rfl | ed
              · exact Or.inr ⟨r, hr, hs'⟩
              · exact Or.inl ⟨d, hd, r, hr, hs', by simpa [ed] using hne⟩
          honest_aux_lin2_no_true := fun hns d b r e' t =>
            hop ▸ h0.honest_aux_lin2_no_true hns d b r e' t }

private theorem simInv_syncSlot {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {id : ℕ}
    (h : SimInv cap κ C (sS, sF)) :
    SimInv cap κ C (syncSlotPure C (cap κ) κ sender id sS sF, sF) := by
  dsimp only [syncSlotPure]
  split_ifs with h1 h2 h3
  · exact h
  · exact simInv_syncUserCommit h h1 h2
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
  refine simInv_at sender h (fun _ ne => by simp [ne]) ?_
  have h0 := h sender
  have hslot := h0.honest_prover_match hs idD idA idB (Or.inl hp)
  obtain ⟨hcap, hbits, hcd, hod, hab, huser, hmono, hno⟩ :=
    recordAuxOpen_spec (sS.simHCom.bank sender) (cap κ) κ idD idA idB es tBits κ
  simp only [com_and_simps, Function.update_self]
  exact
    { h0 with
      simCap := hcap.trans h0.simCap
      aborted_eq := hab.trans h0.aborted_eq
      comDel_user := fun i hi => hcd ▸ h0.comDel_user i hi
      openDel_user := fun l hl => hod ▸ h0.openDel_user l hl
      simBits_lt := fun i hb => h0.simBits_lt i (hbits ▸ hb)
      comDel_bits := fun i hd => hbits ▸ h0.comDel_bits i (hcd ▸ hd)
      openDel_opened := fun l hd => hmono l (h0.openDel_opened l (hod ▸ hd))
      corrupt_bits := fun hm => (hs hm).elim
      corrupt_opened := fun hm => (hs hm).elim
      corrupt_opened_xor := fun hm => (hs hm).elim
      corrupt_prover_idle := fun hm => (hs hm).elim
      corrupt_ver_chal := fun hm => (hs hm).elim
      honest_bits_sub := fun hns i hi hb => h0.honest_bits_sub hns i hi (hbits ▸ hb)
      honest_opened_sub := fun hns l w hl hlo => h0.honest_opened_sub hns l w hl (huser l hl ▸ hlo)
      honest_prover_match := fun hns d a b hpr => by
        rcases eq_or_ne d idD with rfl | ed
        · simp only [Function.update_self, reduceCtorEq, SimProverState.responded.injEq,
            false_or] at hpr
          rcases hpr with ⟨_, _, rfl, rfl, _, _⟩; exact hslot
        · exact h0.honest_prover_match hns d a b (by simpa [ed] using hpr)
      honest_resp_len := fun hns d a b es' ts' hr => by
        rcases eq_or_ne d idD with rfl | ed
        · simp only [Function.update_self, SimProverState.responded.injEq] at hr
          exact ⟨hr.2.2.1 ▸ hes, hr.2.2.2 ▸ hts⟩
        · exact h0.honest_resp_len hns d a b es' ts' (by simpa [ed] using hr)
      honest_aux_bits := fun hns i hge => by
        rw [hbits, h0.honest_aux_bits hns i hge]
        refine exists_congr fun d => and_congr_right fun _ => exists_congr fun r =>
          and_congr_right fun _ => and_congr_right fun _ => ?_
        by_cases ed : d = idD <;> simp [ed, hp]
      honest_aux_lin2_no_true := fun hns d b r e' t =>
        hno d b r e' t (h0.honest_aux_lin2_no_true hns d b r e' t) }

private theorem simInv_honestInput {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {i : Fin 2} {x : HComAndInput}
    (h : SimInv cap κ C (sS, sF)) (hi : i ∉ C) :
    SimInv cap κ C (sS, (sF.stepInput i x).2) := by
  have h0 := h i
  dsimp only at h0
  cases x with
  | commit id b =>
    dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    split_ifs with hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq, h0.idealCap] at hg
      obtain ⟨hlt, hnone⟩ := hg
      refine simInv_at i h (fun _ ne => by simp [ne]) ?_
      simp only [Function.update_self]
      exact
        { h0 with
          idealBits_lt := fun j hb => by
            rcases eq_or_ne j id with rfl | eq
            · exact hlt
            · exact h0.idealBits_lt j (by simpa [eq] using hb)
          idealComDel_bits := fun j hd => by
            by_cases eq : j = id <;> simp [eq, h0.idealComDel_bits j hd]
          idealOpened_xor := fun l v ho =>
            let ⟨hall, hxor⟩ := h0.idealOpened_xor l v ho
            ⟨allCommitted_update_of_allCommitted hall,
              hxor.trans (xorBits_update_of_allCommitted hall hnone).symm⟩
          corrupt_bits := fun hm => (hi hm).elim
          honest_bits_sub := fun hns j hj hb => by
            by_cases eq : j = id <;> simp [eq, h0.honest_bits_sub hns j hj hb]
          honest_and_valid := fun hns d a b' hs =>
            let ⟨h1, h2, h3, h4⟩ := h0.honest_and_valid hns d a b' hs
            ⟨h1, h2, h3, bitsAndHolds_update_of_isNone h4 hnone⟩ }
    · simpa only [Function.update_eq_self] using h
  | openLin ids =>
    dsimp only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    split_ifs with hall
    · refine simInv_at i h (fun _ ne => by simp [ne]) ?_
      simp only [Function.update_self]
      exact
        { h0 with
          idealOpenDel_opened := fun l hd => by
            by_cases eq : l = ids <;> simp [eq, h0.idealOpenDel_opened l hd]
          idealOpened_xor := fun l v ho => by
            rcases eq_or_ne l ids with rfl | eq
            · exact ⟨hall, (Option.some.inj (by simpa using ho)).symm⟩
            · exact h0.idealOpened_xor l v (by simpa [eq] using ho)
          corrupt_opened := fun hm => (hi hm).elim
          honest_opened_sub := fun hns l v hl hlo => by
            have ho := h0.honest_opened_sub hns l v hl hlo
            rcases eq_or_ne l ids with rfl | eq
            · simpa using (h0.idealOpened_xor _ _ ho).2.symm
            · simpa [eq] using ho }
    · simpa only [Function.update_eq_self] using h
  | proveAnd idA idB idD =>
    dsimp only [HComAndState.stepInput]
    split_ifs with hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
      obtain ⟨hidle, hholds⟩ := hg
      obtain ⟨_, _, ha, hb, hd⟩ := exists_bits_of_bitsAndHolds hholds
      refine simInv_at i h (fun _ ne => by simp [HComAndState.setAnd, ne]) ?_
      simp only [HComAndState.setAnd, Function.update_self]
      exact
        { h0 with
          corrupt_ver_both := fun hm => (hi hm).elim
          corrupt_ver_chal := fun hm => (hi hm).elim
          corrupt_ver_idle := fun hm => (hi hm).elim
          honest_and_no_abort := fun hns d => by
            by_cases ed : d = idD <;> simp [ed, h0.honest_and_no_abort hns d]
          honest_and_valid := fun hns d a b hslot => by
            rcases eq_or_ne d idD with rfl | ed
            · simp only [Function.update_self, AndSlotState.pending.injEq, reduceCtorEq,
                or_false] at hslot
              rcases hslot with ⟨rfl, rfl⟩
              exact ⟨h0.idealBits_lt _ (by simp [ha]), h0.idealBits_lt _ (by simp [hb]),
                h0.idealBits_lt _ (by simp [hd]), hholds⟩
            · exact h0.honest_and_valid hns d a b (by simpa [ed] using hslot)
          honest_prover_match := fun hns d a b hp => by
            rcases eq_or_ne d idD with rfl | ed
            · rcases h0.honest_prover_match hns _ a b hp with hm | hm <;> rw [hidle] at hm <;>
                cases hm
            · simpa [ed] using h0.honest_prover_match hns d a b hp
          honest_ver_eq := fun hns hv d a b => by
            rcases eq_or_ne d idD with rfl | ed
            · simpa [hidle] using h0.honest_ver_eq hns hv d a b
            · simpa [ed] using h0.honest_ver_eq hns hv d a b
          honest_ver_chal := fun hns hv d a b es hc => by
            rcases eq_or_ne d idD with rfl | ed
            · have h1 := (h0.honest_ver_chal hns hv d a b es hc).1
              simp [hidle] at h1
            · simpa [ed] using h0.honest_ver_chal hns hv d a b es hc
          honest_ver_corrupt := fun hns hv d => by
            by_cases ed : d = idD
            · exact ⟨(h0.honest_ver_corrupt hns hv d).1, fun _ _ => by simp [ed]⟩
            · simpa [ed] using h0.honest_ver_corrupt hns hv d }
    · exact h
  | queryCommit _ | queryOpen _ => simpa only [HComAndState.stepInput] using h
  | queryAnd _ _ idD =>
    dsimp only [HComAndState.stepInput]
    cases sF.andSlots (1 - i) idD with
    | verified _ _ =>
      dsimp only
      split_ifs <;> exact h
    | aborted | idle | pending _ _ => exact h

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
  exact
    { h0 with
      corrupt_ver_both := fun _ hvs => (hv hvs).elim
      corrupt_ver_chal := fun hm hvs d a b es' hc => by
        rcases eq_or_ne d idD with rfl | ed
        · simp only [Function.update_self, VerifierProofState.challenged.injEq] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          have haux' := (evalCheckAuxCom_iff _ _ _ _ _).mp haux
          exact
            { idA_lt := hA, idB_lt := hB, idD_lt := hD, es_len := hes,
              and_idle := h0.corrupt_ver_idle hm hvs _ hidle,
              bits_idA := h0.comDel_bits _ hcA, bits_idB := h0.comDel_bits _ hcB,
              bits_idD := h0.comDel_bits _ hcD,
              bits_aux := fun r hr =>
                ⟨h0.comDel_bits _ (haux' r hr).1, h0.comDel_bits _ (haux' r hr).2⟩ }
        · exact h0.corrupt_ver_chal hm hvs d a b es' (by simpa [ed] using hc)
      corrupt_ver_idle := fun hm hvs d hi' => by
        rcases eq_or_ne d idD with rfl | ed
        · simp at hi'
        · exact h0.corrupt_ver_idle hm hvs d (by simpa [ed] using hi')
      honest_ver_no_abort := fun hns d => by
        by_cases ed : d = idD <;> simp [ed, h0.honest_ver_no_abort hns d]
      honest_ver_eq := fun hns hvs d a b => by
        rcases eq_or_ne d idD with rfl | ed
        · simpa [hidle] using h0.honest_ver_eq hns hvs d a b
        · simpa [ed] using h0.honest_ver_eq hns hvs d a b
      honest_ver_chal := fun hns hvs d a b es' hc => by
        rcases eq_or_ne d idD with rfl | ed
        · simp only [Function.update_self, VerifierProofState.challenged.injEq] at hc
          rcases hc with ⟨rfl, rfl, rfl⟩
          have hann := hauth hns
          have hp : sS.simProver sender d = .committed idA idB ∨
              ∃ e' t', sS.simProver sender d = .responded idA idB e' t' := by
            cases hpr : sS.simProver sender d <;>
              simp only [hpr, SimProverState.ann?, reduceCtorEq, Option.some.injEq,
                Prod.mk.injEq] at hann
            · exact Or.inl (by rw [hann.1, hann.2])
            · exact Or.inr ⟨_, _, by rw [hann.1, hann.2]⟩
          rcases h0.honest_prover_match hns d _ _ hp with hpend | hver
          · exact ⟨hpend, hes⟩
          · have h1 := (h0.honest_ver_eq hns hvs d idA idB).mpr hver
            simp [hidle] at h1
        · exact h0.honest_ver_chal hns hvs d a b es' (by simpa [ed] using hc)
      honest_ver_corrupt := fun _ hvs => (hv hvs).elim }

private theorem simInv_finishVerify_corrupt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD : ℕ}
    {vSt : VerifierProofState} {aSt : AndSlotState}
    (h : SimInv cap κ C (sS, sF)) (hm : sender ∈ C) (hv : (1 - sender) ∉ C)
    (hnotIdle : vSt ≠ .idle) (hnotChal : ∀ a b es, vSt ≠ .challenged a b es) :
    SimInv cap κ C (sS.setVerifier sender idD vSt, sF.setAnd sender idD aSt) := by
  refine simInv_at sender h (fun _ ne => by simp [HComAndState.setAnd, ne]) ?_
  have h0 := h sender
  dsimp only at h0
  simp only [com_and_simps, HComAndState.setAnd, Function.update_self]
  exact
    { h0 with
      corrupt_ver_both := fun _ hvs => (hv hvs).elim
      corrupt_ver_chal := fun hms hvs d a b es hc => by
        rcases eq_or_ne d idD with rfl | ed
        · exact (hnotChal a b es (by simpa using hc)).elim
        · have hc0 := h0.corrupt_ver_chal hms hvs d a b es (by simpa [ed] using hc)
          exact { hc0 with and_idle := by simpa only [Function.update_of_ne ed] using hc0.and_idle }
      corrupt_ver_idle := fun hms hvs d hi' => by
        rcases eq_or_ne d idD with rfl | ed
        · exact (hnotIdle (by simpa using hi')).elim
        · simpa [ed] using h0.corrupt_ver_idle hms hvs d (by simpa [ed] using hi')
      honest_and_no_abort := fun hns => (hns hm).elim
      honest_and_valid := fun hns => (hns hm).elim
      honest_prover_match := fun hns => (hns hm).elim
      honest_ver_no_abort := fun hns => (hns hm).elim
      honest_ver_eq := fun hns => (hns hm).elim
      honest_ver_chal := fun hns => (hns hm).elim
      honest_ver_corrupt := fun hns => (hns hm).elim }

private theorem simInv_finishVerify_honest {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD idA idB : ℕ} {es : List Bool}
    (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C) (hv : (1 - sender) ∉ C)
    (hc : sS.simVerifier sender idD = .challenged idA idB es) :
    SimInv cap κ C
      (sS.setVerifier sender idD (.verified idA idB),
        sF.setAnd sender idD (.verified idA idB)) := by
  refine simInv_at sender h (fun _ ne => by simp [HComAndState.setAnd, ne]) ?_
  have h0 := h sender
  have hpend := (h0.honest_ver_chal hs hv idD idA idB es hc).1
  have hvalid := h0.honest_and_valid hs idD idA idB (Or.inl hpend)
  simp only [com_and_simps, HComAndState.setAnd, Function.update_self]
  exact
    { h0 with
      corrupt_ver_both := fun hm => (hs hm).elim
      corrupt_ver_chal := fun hm => (hs hm).elim
      corrupt_ver_idle := fun hm => (hs hm).elim
      honest_and_no_abort := fun hns d => by
        by_cases ed : d = idD <;> simp [ed, h0.honest_and_no_abort hns d]
      honest_and_valid := fun hns d a b hslot => by
        rcases eq_or_ne d idD with rfl | ed
        · simp only [Function.update_self, reduceCtorEq, AndSlotState.verified.injEq,
            false_or] at hslot
          exact hslot.1 ▸ hslot.2 ▸ hvalid
        · exact h0.honest_and_valid hns d a b (by simpa [ed] using hslot)
      honest_prover_match := fun hns d a b hp => by
        rcases eq_or_ne d idD with rfl | ed
        · have h1 := h0.honest_prover_match hns _ a b hp
          rw [hpend] at h1
          simp only [AndSlotState.pending.injEq, reduceCtorEq, or_false] at h1
          simp [h1]
        · simpa [ed] using h0.honest_prover_match hns d a b hp
      honest_ver_no_abort := fun hns d => by
        by_cases ed : d = idD <;> simp [ed, h0.honest_ver_no_abort hns d]
      honest_ver_eq := fun hns hvs d a b => by
        by_cases ed : d = idD <;> simp [ed, h0.honest_ver_eq hns hvs d a b]
      honest_ver_chal := fun hns hvs d a b es' hc' => by
        rcases eq_or_ne d idD with rfl | ed
        · simp at hc'
        · simpa [ed] using h0.honest_ver_chal hns hvs d a b es' (by simpa [ed] using hc')
      honest_ver_corrupt := fun _ hvs => (hv hvs).elim }

private theorem simInv_corruptCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {i : Fin 2} {id : ℕ} {b : Bool}
    (h : SimInv cap κ C (sS, sF)) (hi : i ∈ C) :
    SimInv cap κ C
      ({ sS with simHCom := (sS.simHCom.stepInput i (.commit id b)).2 },
        if id < cap κ then (sF.stepInput i (.commit id b)).2 else sF) := by
  have h0 := h i
  dsimp only at h0
  cases hg : (decide (id < (sS.simHCom.bank i).cap) && ((sS.simHCom.bank i).bits id).isNone) with
  | false =>
    have hS : ({ sS with simHCom := (sS.simHCom.stepInput i (.commit id b)).2 } :
        ComAndSimState) = sS := by simp [HCom2State.stepInput, HComState.stepSender, hg]
    rw [hS]
    by_cases hlt : id < cap κ
    · have hltS : id < (sS.simHCom.bank i).cap := h0.simCap ▸ by grind
      have hns : ((sS.simHCom.bank i).bits id).isNone = false := by simpa [hltS] using hg
      simpa only [hlt, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
        h0.idealCap, ← h0.corrupt_bits hi id hlt, hns, decide_true, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Function.update_eq_self] using h
    · simpa only [hlt, ↓reduceIte] using h
  | true =>
    have hS : ({ sS with simHCom := (sS.simHCom.stepInput i (.commit id b)).2 } :
        ComAndSimState) = sS.setBank i
          { sS.simHCom.bank i with
            bits := Function.update (sS.simHCom.bank i).bits id (some b) } := by
      simp [ComAndSimState.setBank, HCom2State.stepInput, HComState.stepSender, hg]
    simp only [Bool.and_eq_true, decide_eq_true_eq, h0.simCap] at hg
    obtain ⟨hext, hnoneS⟩ := hg
    let bF' : HComState :=
      { sF.hcom.bank i with
        bits := if id < cap κ then Function.update (sF.hcom.bank i).bits id (some b)
          else (sF.hcom.bank i).bits }
    have hF : (if id < cap κ then (sF.stepInput i (.commit id b)).2 else sF) =
        { sF with hcom := { bank := Function.update sF.hcom.bank i bF' } } := by
      by_cases hlt : id < cap κ
      · simp [bF', hlt, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
          h0.idealCap, h0.corrupt_bits hi id hlt ▸ hnoneS]
      · simp [bF', hlt]
    rw [hS, hF]
    refine simInv_at i h (fun _ ne => by simp [ne]) ?_
    simp only [com_and_simps, Function.update_self, bF']
    exact
      { h0 with
        simBits_lt := fun j hb => by
          rcases eq_or_ne j id with rfl | eq
          · exact hext
          · exact h0.simBits_lt j (by simpa [eq] using hb)
        idealBits_lt := fun j hb => by
          split_ifs at hb with hlt
          · rcases eq_or_ne j id with rfl | eq
            · exact hlt
            · exact h0.idealBits_lt j (by simpa [eq] using hb)
          · exact h0.idealBits_lt j hb
        comDel_bits := fun j hd => by by_cases eq : j = id <;> simp [eq, h0.comDel_bits j hd]
        idealComDel_bits := fun j hd => by
          split_ifs
          · by_cases eq : j = id <;> simp [eq, h0.idealComDel_bits j hd]
          · exact h0.idealComDel_bits j hd
        idealOpened_xor := fun l v ho => by
          split_ifs with hlt
          · obtain ⟨hall, hxor⟩ := h0.idealOpened_xor l v ho
            exact ⟨allCommitted_update_of_allCommitted hall,
              hxor.trans (xorBits_update_of_allCommitted hall
                (h0.corrupt_bits hi id hlt ▸ hnoneS)).symm⟩
          · exact h0.idealOpened_xor l v ho
        corrupt_bits := fun hm j hj => by
          split_ifs with hlt
          · by_cases eq : j = id <;> simp [eq, h0.corrupt_bits hm j hj]
          · simpa [show j ≠ id by omega] using h0.corrupt_bits hm j hj
        corrupt_opened_xor := fun hm l v ho =>
          let ⟨hall, hxor⟩ := h0.corrupt_opened_xor hm l v ho
          ⟨allCommitted_update_of_allCommitted hall,
            hxor.trans (xorBits_update_of_allCommitted hall hnoneS).symm⟩
        corrupt_ver_chal := fun hm hv d a b' es hc =>
          (h0.corrupt_ver_chal hm hv d a b' es hc).mono_bits fun j hj => by
            by_cases eq : j = id <;> simp [eq, hj]
        honest_bits_sub := fun hns => (hns hi).elim
        honest_and_valid := fun hns => (hns hi).elim
        honest_aux_bits := fun hns => (hns hi).elim }

private theorem simInv_corruptOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {i : Fin 2} {ids : List ℕ}
    (h : SimInv cap κ C (sS, sF)) (hi : i ∈ C) :
    SimInv cap κ C
      ({ sS with simHCom := (sS.simHCom.stepInput i (.openLin ids)).2 },
        if ids.all (· < cap κ) then (sF.stepInput i (.openLin ids)).2 else sF) := by
  have h0 := h i
  dsimp only at h0
  have hAgree (hu : ids.all (· < cap κ) = true) :
      (sS.simHCom.bank i).allCommitted ids = (sF.hcom.bank i).allCommitted ids ∧
      xorBits (sS.simHCom.bank i).bits ids = xorBits (sF.hcom.bank i).bits ids :=
    ⟨allCommitted_congr fun j hj => by
        rw [h0.corrupt_bits hi j (by simpa using List.all_eq_true.mp hu j hj)],
      xorBits_congr fun j hj =>
        h0.corrupt_bits hi j (by simpa using List.all_eq_true.mp hu j hj)⟩
  cases hallS : (sS.simHCom.bank i).allCommitted ids with
  | false =>
    have hS : ({ sS with simHCom := (sS.simHCom.stepInput i (.openLin ids)).2 } :
        ComAndSimState) = sS := by simp [HCom2State.stepInput, HComState.stepSender, hallS]
    rw [hS]
    cases hu : ids.all (· < cap κ)
    · simpa using h
    · simpa only [HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
        ← (hAgree hu).1, hallS, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self] using h
  | true =>
    have hS : ({ sS with simHCom := (sS.simHCom.stepInput i (.openLin ids)).2 } :
        ComAndSimState) = sS.setBank i
          { sS.simHCom.bank i with
            opened := Function.update (sS.simHCom.bank i).opened ids
              (some (xorBits (sS.simHCom.bank i).bits ids)) } := by
      simp [ComAndSimState.setBank, HCom2State.stepInput, HComState.stepSender, hallS]
    let bF' : HComState :=
      { sF.hcom.bank i with
        opened := if ids.all (· < cap κ) then
          Function.update (sF.hcom.bank i).opened ids (some (xorBits (sF.hcom.bank i).bits ids))
        else (sF.hcom.bank i).opened }
    have hF : (if ids.all (· < cap κ) then (sF.stepInput i (.openLin ids)).2 else sF) =
        { sF with hcom := { bank := Function.update sF.hcom.bank i bF' } } := by
      cases hu : ids.all (· < cap κ)
      · simp only [bF', hu, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      · simp only [bF', hu, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender,
          ← (hAgree hu).1, hallS, ↓reduceIte]
    rw [hS, hF]
    refine simInv_at i h (fun _ ne => by simp [ne]) ?_
    simp only [com_and_simps, Function.update_self, bF']
    exact
      { h0 with
        openDel_opened := fun l hd => by by_cases eq : l = ids <;> simp [eq, h0.openDel_opened l hd]
        idealOpenDel_opened := fun l hd => by
          split_ifs
          · by_cases eq : l = ids <;> simp [eq, h0.idealOpenDel_opened l hd]
          · exact h0.idealOpenDel_opened l hd
        idealOpened_xor := fun l v ho => by
          split_ifs at ho with hu
          · rcases eq_or_ne l ids with rfl | eq
            · exact ⟨(hAgree hu).1 ▸ hallS, (Option.some.inj (by simpa using ho)).symm⟩
            · exact h0.idealOpened_xor l v (by simpa [eq] using ho)
          · exact h0.idealOpened_xor l v ho
        corrupt_opened := fun hm l hl => by
          split_ifs with hu
          · rcases eq_or_ne l ids with rfl | eq
            · simp [(hAgree hu).2]
            · simpa [eq] using h0.corrupt_opened hm l hl
          · simpa [show l ≠ ids from fun eq => hu (eq ▸ hl)] using h0.corrupt_opened hm l hl
        corrupt_opened_xor := fun hm l v ho => by
          rcases eq_or_ne l ids with rfl | eq
          · exact ⟨hallS, (Option.some.inj (by simpa using ho)).symm⟩
          · exact h0.corrupt_opened_xor hm l v (by simpa [eq] using ho)
        honest_opened_sub := fun hns => (hns hi).elim
        honest_aux_lin2_no_true := fun hns => (hns hi).elim }

private theorem syncSlotPure_bits_isSome_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {id : ℕ}
    (h : SimInv cap κ C (sS, sF)) (hid : id < cap κ) :
    (((syncSlotPure C (cap κ) κ sender id sS sF).simHCom.bank sender).bits id).isSome =
      ((sF.hcom.bank sender).bits id).isSome := by
  have h0 := h sender
  dsimp only at h0
  dsimp only [syncSlotPure]
  by_cases hm : sender ∈ C
  · simpa only [hm, ↓reduceIte] using h0.corrupt_bits hm id hid ▸ rfl
  · simp only [hm, hid, ↓reduceIte, syncUserCommitPure]
    split_ifs with h1 h2
    · exact h1.trans (h0.honest_bits_sub hm id hid h1).symm
    · simp [h2]
    · simp [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2]

private theorem syncUserOpenPure_opened_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {ids : List ℕ}
    (h : SimInv cap κ C (sS, sF)) (hu : ids.all (· < cap κ) = true) :
    ((syncUserOpenPure C (cap κ) sender ids sS sF).simHCom.bank sender).opened ids =
      (sF.hcom.bank sender).opened ids := by
  have h0 := h sender
  dsimp only at h0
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

private theorem simInv_deliverCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {id : ℕ}
    (h : SimInv cap κ C (sS, sF)) :
    let s1 := syncSlotPure C (cap κ) κ sender id sS sF
    SimInv cap κ C
      ({ s1 with simHCom := (s1.simHCom.stepBackdoor ⟨sender, .deliverCommit id⟩).2 },
        if id < cap κ then (sF.stepBackdoor (.hcom ⟨sender, .deliverCommit id⟩)).2 else sF) := by
  intro s1
  have h1 : SimInv cap κ C (s1, sF) := simInv_syncSlot (sender := sender) (id := id) h
  have h0 := h1 sender
  dsimp only at h0
  cases hg : (!(s1.simHCom.bank sender).aborted && ((s1.simHCom.bank sender).bits id).isSome) with
  | false =>
    have hS : ({ s1 with simHCom := (s1.simHCom.stepBackdoor ⟨sender, .deliverCommit id⟩).2 } :
        ComAndSimState) = s1 := by simp [HCom2State.stepBackdoor, HComState.stepBackdoor, hg]
    rw [hS]
    by_cases hlt : id < cap κ
    · have hbeq : ((s1.simHCom.bank sender).bits id).isSome =
          ((sF.hcom.bank sender).bits id).isSome :=
        syncSlotPure_bits_isSome_eq (sender := sender) h hlt
      simpa only [hlt, HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
        ← h0.aborted_eq, ← hbeq, hg, Bool.false_eq_true, ↓reduceIte,
        Function.update_eq_self] using h1
    · simpa only [hlt, ↓reduceIte] using h1
  | true =>
    have hsb : ((s1.simHCom.bank sender).bits id).isSome = true := ((Bool.and_eq_true _ _).mp hg).2
    have hS : ({ s1 with simHCom := (s1.simHCom.stepBackdoor ⟨sender, .deliverCommit id⟩).2 } :
        ComAndSimState) = s1.setBank sender
          { s1.simHCom.bank sender with
            comDelivered := Function.update (s1.simHCom.bank sender).comDelivered id true } := by
      simp [ComAndSimState.setBank, HCom2State.stepBackdoor, HComState.stepBackdoor, hg]
    let bF' : HComState :=
      { sF.hcom.bank sender with
        comDelivered := if id < cap κ then
          Function.update (sF.hcom.bank sender).comDelivered id true
        else (sF.hcom.bank sender).comDelivered }
    have hF : (if id < cap κ then (sF.stepBackdoor (.hcom ⟨sender, .deliverCommit id⟩)).2 else sF) =
        { sF with hcom := { bank := Function.update sF.hcom.bank sender bF' } } := by
      by_cases hlt : id < cap κ
      · have hbeq : ((s1.simHCom.bank sender).bits id).isSome =
            ((sF.hcom.bank sender).bits id).isSome :=
          syncSlotPure_bits_isSome_eq (sender := sender) h hlt
        simp only [bF', hlt, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          HComState.stepBackdoor, ← h0.aborted_eq, ← hbeq, hg, ↓reduceIte]
      · simp [bF', hlt]
    rw [hS, hF]
    refine simInv_at sender h1 (fun _ ne => by simp [ne]) ?_
    simp only [com_and_simps, Function.update_self, bF']
    exact
      { h0 with
        comDel_user := fun j hj => by
          split_ifs with hlt
          · by_cases eq : j = id <;> simp [eq, h0.comDel_user j hj]
          · simpa [show j ≠ id by omega] using h0.comDel_user j hj
        comDel_bits := fun j hd => by
          rcases eq_or_ne j id with rfl | eq
          · exact hsb
          · exact h0.comDel_bits j (by simpa [eq] using hd)
        idealComDel_bits := fun j hd => by
          split_ifs at hd with hlt
          · rcases eq_or_ne j id with rfl | eq
            · exact syncSlotPure_bits_isSome_eq (sender := sender) h hlt ▸ hsb
            · exact h0.idealComDel_bits j (by simpa [eq] using hd)
          · exact h0.idealComDel_bits j hd }

private theorem simInv_deliverOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {ids : List ℕ}
    (h : SimInv cap κ C (sS, sF)) :
    let s1 := syncUserOpenPure C (cap κ) sender ids sS sF
    SimInv cap κ C
      ({ s1 with simHCom := (s1.simHCom.stepBackdoor ⟨sender, .deliverOpen ids⟩).2 },
        if ids.all (· < cap κ) then (sF.stepBackdoor (.hcom ⟨sender, .deliverOpen ids⟩)).2
        else sF) := by
  intro s1
  have h1 : SimInv cap κ C (s1, sF) := simInv_syncUserOpen (sender := sender) (ids := ids) h
  have h0 := h1 sender
  dsimp only at h0
  cases hg : (!(s1.simHCom.bank sender).aborted &&
      ((s1.simHCom.bank sender).opened ids).isSome) with
  | false =>
    have hS : ({ s1 with simHCom := (s1.simHCom.stepBackdoor ⟨sender, .deliverOpen ids⟩).2 } :
        ComAndSimState) = s1 := by simp [HCom2State.stepBackdoor, HComState.stepBackdoor, hg]
    rw [hS]
    cases hu : ids.all (· < cap κ)
    · simpa using h1
    · have hoeq : (s1.simHCom.bank sender).opened ids = (sF.hcom.bank sender).opened ids :=
        syncUserOpenPure_opened_eq (sender := sender) h hu
      simpa only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
        ← h0.aborted_eq, ← hoeq, hg, Bool.false_eq_true, ↓reduceIte,
        Function.update_eq_self] using h1
  | true =>
    have hso : ((s1.simHCom.bank sender).opened ids).isSome = true :=
      ((Bool.and_eq_true _ _).mp hg).2
    have hS : ({ s1 with simHCom := (s1.simHCom.stepBackdoor ⟨sender, .deliverOpen ids⟩).2 } :
        ComAndSimState) = s1.setBank sender
          { s1.simHCom.bank sender with
            openDelivered := Function.update (s1.simHCom.bank sender).openDelivered ids true } := by
      simp [ComAndSimState.setBank, HCom2State.stepBackdoor, HComState.stepBackdoor, hg]
    let bF' : HComState :=
      { sF.hcom.bank sender with
        openDelivered := if ids.all (· < cap κ) then
          Function.update (sF.hcom.bank sender).openDelivered ids true
        else (sF.hcom.bank sender).openDelivered }
    have hF : (if ids.all (· < cap κ) then
        (sF.stepBackdoor (.hcom ⟨sender, .deliverOpen ids⟩)).2 else sF) =
        { sF with hcom := { bank := Function.update sF.hcom.bank sender bF' } } := by
      cases hu : ids.all (· < cap κ)
      · simp only [bF', hu, Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
      · have hoeq : (s1.simHCom.bank sender).opened ids = (sF.hcom.bank sender).opened ids :=
          syncUserOpenPure_opened_eq (sender := sender) h hu
        simp only [bF', hu, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
          HComState.stepBackdoor, ← h0.aborted_eq, ← hoeq, hg, ↓reduceIte]
    rw [hS, hF]
    refine simInv_at sender h1 (fun _ ne => by simp [ne]) ?_
    simp only [com_and_simps, Function.update_self, bF']
    exact
      { h0 with
        openDel_user := fun l hl => by
          split_ifs with hu
          · by_cases eq : l = ids <;> simp [eq, h0.openDel_user l hl]
          · simpa [show l ≠ ids from fun eq => hu (eq ▸ hl)] using h0.openDel_user l hl
        openDel_opened := fun l hd => by
          rcases eq_or_ne l ids with rfl | eq
          · exact hso
          · exact h0.openDel_opened l (by simpa [eq] using hd)
        idealOpenDel_opened := fun l hd => by
          split_ifs at hd with hu
          · rcases eq_or_ne l ids with rfl | eq
            · exact syncUserOpenPure_opened_eq (sender := sender) h hu ▸ hso
            · exact h0.idealOpenDel_opened l (by simpa [eq] using hd)
          · exact h0.idealOpenDel_opened l hd }

private theorem simInv_abort {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2}
    (h : SimInv cap κ C (sS, sF)) :
    SimInv cap κ C
      ({ sS with simHCom := (sS.simHCom.stepBackdoor ⟨sender, .abort⟩).2 },
        (sF.stepBackdoor (.hcom ⟨sender, .abort⟩)).2) := by
  refine simInv_at sender h (fun _ ne => by simp [HComAndState.stepBackdoor,
    HCom2State.stepBackdoor, ne]) ?_
  have h0 := h sender
  simp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor, HComState.stepBackdoor,
    Function.update_self]
  exact { h0 with aborted_eq := rfl }

private theorem setAnd_eq_self {sF : HComAndState} {s : Fin 2} {d : ℕ} {st : AndSlotState}
    (h : sF.andSlots s d = st) : sF.setAnd s d st = sF := by
  cases sF
  dsimp only [HComAndState.setAnd] at h ⊢
  congr 1; funext s' d'
  rcases eq_or_ne s' s with rfl | es
  · by_cases ed : d' = d <;> simp [ed, h]
  · simp [es]

private theorem simInv_of_pure {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)} {α : Type}
    {y : α × (ComAndSimState × HComAndState)} {r : α} {st' : ComAndSimState × HComAndState}
    (hy : y ∈ (PMF.pure (r, st')).support) (h' : SimInv cap κ C st') :
    SimInv cap κ C y.2 := by
  supp_cases hy
  exact h'

private theorem simInv_mid_finishVerify {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sender : Fin 2} {idD : ℕ} {sS : ComAndSimState} {sF : HComAndState}
    (h : SimInv cap κ C (sS, sF))
    {y : RoutedNetR HComAndOutput ComAndFullNetR × (ComAndSimState × HComAndState)}
    (hy : y ∈ (Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
        (.inr (.inr (.inl (.finishVerify sender idD))))).run (sS, sF))).support) :
    SimInv cap κ C y.2 := by
  rw [closeEval_ideal_finishVerify] at hy
  by_cases hv : (1 - sender) ∈ C
  · simp only [hv, ↓reduceIte] at hy
    exact simInv_of_pure hy h
  · simp only [hv, ↓reduceIte] at hy
    cases hvs : sS.simVerifier sender idD with
    | idle | verified _ _ | aborted =>
      simp only [hvs] at hy
      exact simInv_of_pure hy h
    | challenged idA idB es =>
      simp only [hvs] at hy
      cases hab : (sS.simHCom.bank sender).aborted with
      | true =>
        simp only [hab, ↓reduceIte] at hy
        exact simInv_of_pure hy h
      | false =>
        simp only [hab, Bool.false_eq_true, ↓reduceIte] at hy
        cases hev : evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es κ with
        | waiting =>
          simp only [hev] at hy
          exact simInv_of_pure hy h
        | rejected =>
          simp only [hev] at hy
          supp_cases hy
          by_cases hm : sender ∈ C
          · have hslot := (h sender).corrupt_ver_chal hm hv idD idA idB es hvs
            dsimp only [HComAndState.stepBackdoor]
            rw [hslot.and_idle]
            exact simInv_finishVerify_corrupt h hm hv (by simp) (by simp)
          · exact (evalVerifyAux_ne_rejected idA es
              ((h sender).honest_aux_lin2_no_true hm idD idB) κ hev).elim
        | accepted =>
          simp only [hev] at hy
          by_cases hm : sender ∈ C
          · simp only [hm, ↓reduceIte] at hy
            supp_cases hy
            have hslot := (h sender).corrupt_ver_chal hm hv idD idA idB es hvs
            have habF : (sF.hcom.bank sender).aborted = false := (h sender).aborted_eq ▸ hab
            dsimp only [HComAndState.stepInput, HComAndState.stepBackdoor]
            rw [hslot.and_idle]
            cases sF.andHolds sender idA idB idD with
            | true =>
              simp only [decide_true, Bool.true_and, ↓reduceIte, HComAndState.setAnd, habF,
                Bool.not_false, Function.update_self, Function.update_idem]
              exact simInv_finishVerify_corrupt h hm hv (by simp) (by simp)
            | false =>
              simp only [decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, habF,
                Bool.not_false]
              rw [hslot.and_idle]
              simpa only [setAnd_eq_self hslot.and_idle] using
                simInv_finishVerify_corrupt (idD := idD) (vSt := .verified idA idB) (aSt := .idle)
                  h hm hv (by simp) (by simp)
          · simp only [hm, ↓reduceIte] at hy
            supp_cases hy
            have hpend := ((h sender).honest_ver_chal hm hv idD idA idB es hvs).1
            have habF : (sF.hcom.bank sender).aborted = false := (h sender).aborted_eq ▸ hab
            dsimp only [HComAndState.stepBackdoor]
            rw [habF]
            simp only [Bool.not_false, ↓reduceIte]
            rw [hpend]
            exact simInv_finishVerify_honest h hm hv hvs

theorem simInv_mid_step (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin 2))
    (q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ)
    (st : ComAndSimState × HComAndState) (h : SimInv cap κ C st)
    (y : ComAndExecSpec q × (ComAndSimState × HComAndState))
    (hy : y ∈ (Machine.closeEval (((midMachine cap κ C).handle q).run st)).support) :
    SimInv cap κ C y.2 := by
  rcases st with ⟨sS, sF⟩
  rcases q with ⟨i, x⟩ | nq
  · by_cases hqa : ∃ idA idB idD, x = .queryAnd idA idB idD
    · rcases hqa with ⟨idA, idB, idD, rfl⟩
      by_cases hi : i ∈ C <;>
        simp only [midMachine, hi, ↓reduceIte, StateT.run, Machine.closeEval_pure] at hy <;>
        exact simInv_of_pure hy h
    · rw [closeEval_mid_inl_of_ne_queryAnd cap κ C i x (fun a b d e => hqa ⟨a, b, d, e⟩) sS sF]
        at hy
      split_ifs at hy with hi
      · exact simInv_of_pure hy h
      · exact simInv_of_pure hy (simInv_honestInput h hi)
  · change y ∈ (Machine.closeEval
      (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
        (.inr nq)).run (sS, sF))).support at hy
    rcases nq with ⟨i, x⟩ | nq | ⟨i, cmd⟩ | ⟨sender, bq⟩
    · exact simInv_of_pure (closeEval_ideal_inr_of_pure cap κ C (.inl (i, x)) sS sS sF sF
        (.inl none) (congrArg (fun p => (corruptRouter C ((fHComAnd cap).toProtocol κ C)).runFrom
          (liftNet p) sF) (comAndSim_handle_inl cap κ C (i, x) sS)) ▸ hy) h
    · cases nq with
      | readProof sender idD =>
        rw [closeEval_ideal_readProof] at hy
        by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte] at hy
        · exact simInv_of_pure hy h
        · exact simInv_of_pure hy (simInv_syncProof h)
      | sendChallenge sender idA idB idD =>
        rw [closeEval_ideal_sendChallenge] at hy
        by_cases hv : (1 - sender) ∈ C <;> simp only [hv, ↓reduceIte] at hy
        · exact simInv_of_pure hy h
        · have h1 := simInv_syncProof (sender := sender) (idD := idD) h
          generalize hs1 : syncProofPure C (cap κ) κ sender idD sS sF = s1 at hy h1
          cases hvs : s1.simVerifier sender idD with
          | challenged _ _ _ =>
            simp only [hvs] at hy
            split_ifs at hy <;> exact simInv_of_pure hy h1
          | verified _ _ | aborted =>
            simp only [hvs] at hy
            exact simInv_of_pure hy h1
          | idle =>
            simp only [hvs] at hy
            cases hcond : (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
                (if sender ∈ C then true else (s1.simProver sender idD).ann? == some (idA, idB)) &&
                !(s1.simHCom.bank sender).aborted && (s1.simHCom.bank sender).comDelivered idA &&
                (s1.simHCom.bank sender).comDelivered idB &&
                (s1.simHCom.bank sender).comDelivered idD &&
                evalCheckAuxCom (s1.simHCom.bank sender) (cap κ) κ idD κ) with
            | false =>
              simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hy
              exact simInv_of_pure hy h1
            | true =>
              simp only [hcond, ↓reduceIte, eval_sampleBits, PMF.map_comp] at hy
              supp_cases hy with ⟨eVec, rfl⟩
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨hA, hB⟩, hD⟩, hauth⟩, _⟩, hcA⟩, hcB⟩, hcD⟩, haux⟩
              exact simInv_sendChallenge (es := List.ofFn eVec) h1 hv hvs hA hB hD
                (fun hns => by simpa [hns] using hauth) hcA hcB hcD haux (List.length_ofFn ..)
      | deliverChallenge sender idD es =>
        rw [closeEval_ideal_deliverChallenge] at hy
        by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte] at hy
        · exact simInv_of_pure hy h
        · have h1 := simInv_syncProof (sender := sender) (idD := idD) h
          generalize hs1 : syncProofPure C (cap κ) κ sender idD sS sF = s1 at hy h1
          cases hp : s1.simProver sender idD with
          | idle | responded _ _ _ _ =>
            simp only [hp] at hy
            exact simInv_of_pure hy h1
          | committed idA idB =>
            simp only [hp] at hy
            split_ifs at hy with hlen
            · simp only [eval_sampleBits, PMF.map_comp] at hy
              supp_cases hy with ⟨tVec, rfl⟩
              exact simInv_deliverChallenge h1 hm hp hlen (List.length_ofFn ..)
            · exact simInv_of_pure hy h1
      | finishVerify sender idD => exact simInv_mid_finishVerify h hy
    · rw [closeEval_ideal_corruptHCom] at hy
      by_cases hi : i ∈ C <;>
        simp only [hi, not_true_eq_false, not_false_eq_true, ↓reduceIte] at hy
      · cases cmd with
        | commit id b => exact simInv_of_pure hy (simInv_corruptCommit h hi)
        | openLin ids => exact simInv_of_pure hy (simInv_corruptOpen h hi)
        | queryCommit _ | queryOpen _ => exact simInv_of_pure hy h
      · exact simInv_of_pure hy h
    · rw [closeEval_ideal_hcomBackdoor] at hy
      cases bq with
      | queryCommit id =>
        exact simInv_of_pure hy (by
          simpa only [HCom2State.stepBackdoor, HComState.stepBackdoor, Function.update_eq_self]
            using simInv_syncSlot (sender := sender) (id := id) h)
      | queryOpen ids =>
        exact simInv_of_pure hy (by
          simpa only [HCom2State.stepBackdoor, HComState.stepBackdoor, Function.update_eq_self]
            using simInv_syncUserOpen (sender := sender) (ids := ids) h)
      | deliverCommit id =>
        exact simInv_of_pure hy (simInv_deliverCommit (sender := sender) (id := id) h)
      | deliverOpen ids =>
        exact simInv_of_pure hy (simInv_deliverOpen (sender := sender) (ids := ids) h)
      | abort => exact simInv_of_pure hy (simInv_abort (sender := sender) h)


/-! ### Hop 1: Real execution to `midMachine` (exact `0`-error kernel intertwining) -/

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
  split_ifs
  · exact h _ _ _
  · rfl
  · rfl
  · rfl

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

private theorem reconstructProver_congr {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS₁ sS₂ : ComAndSimState} {sF₁ sF₂ : HComAndState} {rT₁ rT₂ : RTable cap κ}
    {s : Fin 2} {idD : ℕ}
    (hp : sS₁.simProver s idD = sS₂.simProver s idD)
    (ha : sF₁.andSlots s idD = sF₂.andSlots s idD)
    (hr : ∀ hD : idD < cap κ, rT₁ (s, ⟨idD, hD⟩) = rT₂ (s, ⟨idD, hD⟩)) :
    reconstructProver cap κ C sS₁ sF₁ rT₁ s idD =
      reconstructProver cap κ C sS₂ sF₂ rT₂ s idD := by
  dsimp only [reconstructProver]
  rw [hp, ha]
  by_cases hm : s ∈ C
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    cases sS₂.simProver s idD with
    | responded _ _ _ _ => rfl
    | idle | committed _ _ =>
      cases sF₂.andSlots s idD with
      | idle | aborted => rfl
      | pending _ _ | verified _ _ =>
        dsimp only
        by_cases hD : idD < cap κ
        · rw [dite_eq_left hD, dite_eq_left hD, hr hD]
        · rw [dite_eq_right hD, dite_eq_right hD]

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
  dsimp only [reconstructBank]
  by_cases h : s ∈ C
  · simp [h, HCom2State.init]
  · simp only [h, ↓reduceIte, HCom2State.init, HComAndState.init]
    refine HComState.ext rfl (funext fun _ => ?_) rfl (funext fun _ => ?_) rfl rfl
    · dsimp only [reconstructAuxBit, reconstructAuxCell]
      split_ifs <;> rfl
    · dsimp only
      split_ifs <;> rfl

private theorem reconstructBank_andRSlot {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} {s : Fin 2}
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
  simp only [hs, show ¬ andRSlot (cap κ) κ idD r < cap κ by grind, Nat.zero_lt_of_lt hr,
    andRSlot_lt hD hr, and_self, ↓reduceIte, hd, hmod, hpar, hD, hr, beq_iff_eq, zero_ne_one]
  cases sS.simProver s idD <;> rfl

private theorem reconstructBank_andUSlot {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} {s : Fin 2}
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
  simp only [hs, show ¬ andUSlot (cap κ) κ idD r < cap κ by grind, Nat.zero_lt_of_lt hr,
    andUSlot_lt hD hr, and_self, ↓reduceIte, hd, hmod, hpar, hD, hr, beq_self_eq_true]
  cases sS.simProver s idD <;> rfl

private theorem reconstructReal_syncUserCommit {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} {sender : Fin 2}
    (hs : sender ∉ C) (id : ℕ) :
    reconstructReal cap κ C (syncUserCommitPure sender id sS sF, sF) rT =
      reconstructReal cap κ C (sS, sF) rT := by
  dsimp only [syncUserCommitPure]
  split_ifs
  · rfl
  · refine reconstructReal_ext (fun _ _ => rfl) (fun _ _ => by simp [reconstructProver])
      (by simp) fun s => ?_
    rcases eq_or_ne s sender with rfl | e
    · simp [reconstructBank, hs]
    · simp [reconstructBank, e]
  · rfl

private theorem reconstructReal_syncUserOpen {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} (sender : Fin 2)
    (ids : List ℕ) :
    reconstructReal cap κ C (syncUserOpenPure C (cap κ) sender ids sS sF, sF) rT =
      reconstructReal cap κ C (sS, sF) rT := by
  dsimp only [syncUserOpenPure]
  split_ifs with hg
  · rfl
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or,
      Bool.not_eq_false] at hg
    obtain ⟨⟨hs, hu⟩, _⟩ := hg
    cases (sF.hcom.bank sender).opened ids with
    | none => rfl
    | some v =>
      refine reconstructReal_ext (fun _ _ => rfl) (fun _ _ => by simp [reconstructProver])
        (by simp) fun s => ?_
      rcases eq_or_ne s sender with rfl | e
      · simp only [reconstructBank, hs, ↓reduceIte, com_and_simps, Function.update_self]
        refine HComState.ext rfl rfl rfl (funext fun l => ?_) rfl rfl
        dsimp only
        split_ifs with hl
        · rfl
        · simp [show l ≠ ids from fun eq => hl (eq ▸ hu)]
      · simp [reconstructBank, e]

private theorem reconstructReal_syncProof {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} (sender : Fin 2) (idD : ℕ) :
    reconstructReal cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) rT =
      reconstructReal cap κ C (sS, sF) rT := by
  dsimp only [syncProofPure]
  split_ifs with hg
  · rfl
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      not_or, not_not] at hg
    obtain ⟨⟨hs, hidle⟩, _⟩ := hg
    obtain ⟨_, hcd, hop, hod, _, _⟩ :=
      markAuxCommitted_spec (sS.simHCom.bank sender) (cap κ) κ idD κ
    cases sF.andSlots sender idD with
    | idle | aborted => rfl
    | pending idA idB | verified idA idB =>
      refine reconstructReal_ext (fun _ _ => rfl) (fun s d => ?_) (by simp) fun s => ?_
      · dsimp only [reconstructProver]
        rcases eq_or_ne s sender with rfl | e
        · by_cases ed : d = idD <;> simp [hs, ed, hidle]
        · by_cases hm : s ∈ C <;> simp [hm, e]
      · dsimp only [reconstructBank]
        rcases eq_or_ne s sender with rfl | e
        · simp only [hs, ↓reduceIte, com_and_simps, Function.update_self, hcd, hop, hod]
          refine HComState.ext rfl (funext fun id => ?_) rfl rfl rfl rfl
          dsimp only
          split_ifs
          · rfl
          · refine reconstructAuxBit_congr fun d _ _ => ?_
            dsimp only [reconstructAuxCell]
            by_cases ed : d.val = idD <;> simp [ed, hidle]
        · simp [e]

private theorem reconstructReal_syncSlot {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} (sender : Fin 2) (id : ℕ) :
    reconstructReal cap κ C (syncSlotPure C (cap κ) κ sender id sS sF, sF) rT =
      reconstructReal cap κ C (sS, sF) rT := by
  dsimp only [syncSlotPure]
  split_ifs with h1 h2 h3
  · rfl
  · exact reconstructReal_syncUserCommit h1 id
  · exact reconstructReal_syncProof sender _
  · rfl

private theorem syncProofPure_simProver_ne_idle_iff {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD : ℕ}
    (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C) :
    (syncProofPure C (cap κ) κ sender idD sS sF).simProver sender idD ≠ .idle ↔
      ∃ idA idB, sF.andSlots sender idD = .pending idA idB ∨
        sF.andSlots sender idD = .verified idA idB := by
  have h1 := simInv_syncProof (sender := sender) (idD := idD) h
  constructor
  · intro hne
    cases hp : (syncProofPure C (cap κ) κ sender idD sS sF).simProver sender idD with
    | idle => exact (hne hp).elim
    | committed a b => exact ⟨a, b, (h1 sender).honest_prover_match hs idD a b (Or.inl hp)⟩
    | responded a b es ts =>
      exact ⟨a, b, (h1 sender).honest_prover_match hs idD a b (Or.inr ⟨es, ts, hp⟩)⟩
  · rintro ⟨a, b, hslot⟩
    have hD : idD < cap κ := ((h sender).honest_and_valid hs idD a b hslot).2.2.1
    dsimp only [syncProofPure]
    by_cases hi0 : sS.simProver sender idD = .idle
    · simp only [hs, show ¬(sS.simProver sender idD ≠ .idle) from not_not.mpr hi0, hD,
        decide_false, decide_true, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      rcases hslot with hslot | hslot <;> simp [hslot]
    · simp only [hs, decide_false, decide_eq_true hi0, Bool.false_or, Bool.true_or, ↓reduceIte]
      exact hi0

private theorem reconstructBank_bits_isSome_after_syncSlot {cap : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ}
    {sender : Fin 2} (h : SimInv cap κ C (sS, sF)) (id : ℕ) :
    let s1 := syncSlotPure C (cap κ) κ sender id sS sF
    ((reconstructBank cap κ C s1 sF rT sender).bits id).isSome =
      ((s1.simHCom.bank sender).bits id).isSome := by
  intro s1
  have h1 : SimInv cap κ C (s1, sF) := simInv_syncSlot h
  by_cases hm : sender ∈ C
  · simp [reconstructBank, hm]
  · by_cases hlt : id < cap κ
    · simp only [reconstructBank, hm, hlt, ↓reduceIte]
      exact (syncSlotPure_bits_isSome_eq (sender := sender) h hlt).symm
    · by_cases haux : 0 < κ ∧ id < extCap cap κ
      · obtain ⟨hκ, hhi⟩ := haux
        have hlo : cap κ ≤ id := Nat.le_of_not_lt hlt
        obtain ⟨hD, hr, hslot⟩ := decode_aux_slot hκ hlo hhi
        set idD := ((id - cap κ) / 2) / κ
        set r := ((id - cap κ) / 2) % κ
        have hsync : s1 = syncProofPure C (cap κ) κ sender idD sS sF := by
          dsimp only [s1, syncSlotPure]
          simp only [hm, hlt, hκ, show id < cap κ + 2 * κ * cap κ from hhi, decide_true,
            Bool.and_self, ↓reduceIte]
          rfl
        have hprover_iff := hsync ▸ syncProofPure_simProver_ne_idle_iff (idD := idD) h hm
        have haux_bits : ((s1.simHCom.bank sender).bits id).isSome = true ↔
            s1.simProver sender idD ≠ .idle := by
          rw [(h1 sender).honest_aux_bits hm id hlo]
          refine ⟨?_, fun hne => ⟨idD, hD, r, hr, hslot.imp And.left And.left, hne⟩⟩
          rintro ⟨d', _, r', hr', hR | hU, hne⟩ <;> rcases hslot with ⟨hR', _⟩ | ⟨hU', _⟩
          · exact (andRSlot_inj hr hr' (hR'.symm.trans hR)).1 ▸ hne
          · exact (andRSlot_ne_andUSlot (cap κ) κ d' r' idD r (hR.symm.trans hU')).elim
          · exact (andRSlot_ne_andUSlot (cap κ) κ idD r d' r' (hR'.symm.trans hU)).elim
          · exact (andUSlot_inj hr hr' (hU'.symm.trans hU)).1 ▸ hne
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
            | pending a b => exact (hprover_iff.mpr ⟨a, b, Or.inl hs⟩ hp).elim
            | verified a b => exact (hprover_iff.mpr ⟨a, b, Or.inr hs⟩ hp).elim
          | committed _ _ =>
            cases hs : sF.andSlots sender idD with
            | idle | aborted =>
              simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_not]
              by_contra hne
              obtain ⟨_, _, h2 | h2⟩ := hprover_iff.mp (hp ▸ hne) <;> rw [hs] at h2 <;> cases h2
            | pending _ _ | verified _ _ => simp
        exact Bool.eq_iff_iff.mpr (hrec_bits.trans haux_bits.symm)
      · have hnoneS : ((s1.simHCom.bank sender).bits id).isSome = false :=
          Bool.eq_false_iff.mpr fun hb => by
            have hlt' := (h1 sender).simBits_lt id hb
            have hκ0 : κ = 0 :=
              Classical.byContradiction fun hne => haux ⟨Nat.pos_of_ne_zero hne, hlt'⟩
            exact hlt (by simpa [extCap, hκ0] using hlt')
        dsimp only [reconstructBank, reconstructAuxBit]
        simp only [hm, hlt, show ¬ (0 < κ ∧ id < cap κ + 2 * κ * cap κ) from haux, ↓reduceIte,
          Option.isSome_none, hnoneS]

private theorem reconstructBank_opened_after_syncUserOpen {cap : ℕ → ℕ} {κ : ℕ}
    {C : Finset (Fin 2)} {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ}
    {sender : Fin 2} (h : SimInv cap κ C (sS, sF)) (ids : List ℕ) :
    let s1 := syncUserOpenPure C (cap κ) sender ids sS sF
    (reconstructBank cap κ C s1 sF rT sender).opened ids = (s1.simHCom.bank sender).opened ids := by
  by_cases hm : sender ∈ C
  · simp [reconstructBank, hm]
  · simp only [reconstructBank, hm, ↓reduceIte]
    split_ifs with hu
    · exact (syncUserOpenPure_opened_eq (sender := sender) h hu).symm
    · rfl

private theorem reconstructReal_proveAnd {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} {i : Fin 2}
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
    cases hp : sS.simProver i idD with
    | idle => rfl
    | committed a' b' =>
      rcases (h i).honest_prover_match hi idD a' b' (Or.inl hp) with h1 | h1 <;>
        rw [hidle] at h1 <;> cases h1
    | responded a' b' es ts =>
      rcases (h i).honest_prover_match hi idD a' b' (Or.inr ⟨es, ts, hp⟩) with h1 | h1 <;>
        rw [hidle] at h1 <;> cases h1
  have hnone : ∀ r < κ,
      (reconstructBank cap κ C sS sF rT i).bits (andRSlot (cap κ) κ idD r) = none ∧
      (reconstructBank cap κ C sS sF rT i).bits (andUSlot (cap κ) κ idD r) = none := fun r hr => by
    rw [reconstructBank_andRSlot hi hD hr, reconstructBank_andUSlot hi hD hr, hpIdle, hidle]
    exact ⟨rfl, rfl⟩
  have hcapR : (reconstructBank cap κ C sS sF rT i).cap = cap κ + 2 * κ * cap κ := by
    simp [reconstructBank, hi, extCap]
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    applyCommitAux_fields (reconstructBank cap κ C sS sF rT i) (cap κ) κ idD b (List.ofFn rVec) κ
  obtain ⟨hbit_aux, hbit_other⟩ :=
    applyCommitAux_bits (reconstructBank cap κ C sS sF rT i) (cap κ) κ idD b rVec hcapR hD hnone
      κ le_rfl
  refine reconstructReal_ext (fun _ _ => by simp [reconstructReal, HComAndState.setAnd])
    (fun s d => ?_) (by simp [reconstructReal]) fun s => ?_
  · dsimp only [reconstructReal]
    rcases eq_or_ne s i with rfl | es
    · rcases eq_or_ne d idD with rfl | ed
      · simp [reconstructProver, hi, hpIdle, HComAndState.setAnd, hD]
      · simp only [com_and_simps, Function.update_self, Function.update_of_ne ed]
        refine reconstructProver_congr rfl (by simp [HComAndState.setAnd, ed]) fun hd => ?_
        have hne : (s, (⟨d, hd⟩ : Fin (cap κ))) ≠ (s, ⟨idD, hD⟩) :=
          fun eq => ed (congrArg (fun p => p.2.val) eq)
        update_simp [hne]
    · simp only [com_and_simps, Function.update_of_ne es]
      refine reconstructProver_congr rfl (by simp [HComAndState.setAnd, es]) fun hd => ?_
      have hne : (s, (⟨d, hd⟩ : Fin (cap κ))) ≠ (i, ⟨idD, hD⟩) :=
        fun eq => es (congrArg Prod.fst eq)
      update_simp [hne]
  · dsimp only [reconstructReal]
    rcases eq_or_ne s i with rfl | es
    · simp only [Function.update_self]
      refine HComState.ext (h1.trans (by simp [reconstructBank, hi])) (funext fun id => ?_)
        (h2.trans (by simp [reconstructBank, hi]))
        (h3.trans (by simp [reconstructBank, hi, HComAndState.setAnd]))
        (h4.trans (by simp [reconstructBank, hi]))
        (h5.trans (by simp [reconstructBank, hi, HComAndState.setAnd]))
      by_cases hlt : id < cap κ
      · rw [hbit_other id fun _ _ => ⟨by grind, by grind⟩]
        simp [reconstructBank, hi, hlt, HComAndState.setAnd]
      · by_cases haux : 0 < κ ∧ id < extCap cap κ
        · obtain ⟨hκ, hhi⟩ := haux
          obtain ⟨hd', hr', hslot⟩ := decode_aux_slot hκ (Nat.le_of_not_lt hlt) hhi
          set d := ((id - cap κ) / 2) / κ
          set r := ((id - cap κ) / 2) % κ
          rcases eq_or_ne d idD with rfl | ed
          · rcases hslot with ⟨hReq, _⟩ | ⟨hUeq, _⟩
            · rw [hReq, (hbit_aux ⟨r, hr'⟩ hr').1, reconstructBank_andRSlot hi hD hr']
              simp [hpIdle, HComAndState.setAnd]
            · rw [hUeq, (hbit_aux ⟨r, hr'⟩ hr').2, reconstructBank_andUSlot hi hD hr']
              simp [hpIdle, HComAndState.setAnd, hb]
          · have hne_slot : ∀ r' < κ, id ≠ andRSlot (cap κ) κ idD r' ∧
                id ≠ andUSlot (cap κ) κ idD r' := fun r' hr'' => by
              rcases hslot with ⟨hReq, _⟩ | ⟨hUeq, _⟩
              · exact ⟨fun h => ed (andRSlot_inj hr' hr'' (hReq.symm.trans h)).1,
                  fun h => andRSlot_ne_andUSlot (cap κ) κ d r idD r' (hReq.symm.trans h)⟩
              · exact ⟨fun h => andRSlot_ne_andUSlot (cap κ) κ idD r' d r (h.symm.trans hUeq),
                  fun h => ed (andUSlot_inj hr' hr'' (hUeq.symm.trans h)).1⟩
            rw [hbit_other id hne_slot]
            have hne : (s, (⟨d, hd'⟩ : Fin (cap κ))) ≠ (s, ⟨idD, hD⟩) :=
              fun eq => ed (congrArg (fun p => p.2.val) eq)
            rcases hslot with ⟨hReq, _⟩ | ⟨hUeq, _⟩
            · rw [hReq, reconstructBank_andRSlot hi hd' hr', reconstructBank_andRSlot hi hd' hr']
              simp [HComAndState.setAnd, ed, hne]
            · rw [hUeq, reconstructBank_andUSlot hi hd' hr', reconstructBank_andUSlot hi hd' hr']
              simp [HComAndState.setAnd, ed, hne]
        · rw [hbit_other id fun r hr =>
            ⟨fun heq => haux ⟨Nat.zero_lt_of_lt hr, heq ▸ andRSlot_lt hD hr⟩,
             fun heq => haux ⟨Nat.zero_lt_of_lt hr, heq ▸ andUSlot_lt hD hr⟩⟩]
          simp [reconstructBank, reconstructAuxBit, hi, hlt,
            show ¬ (0 < κ ∧ id < cap κ + 2 * κ * cap κ) from haux]
    · simp only [Function.update_of_ne es, reconstructBank]
      by_cases hm : s ∈ C <;> simp [hm, HComAndState.setAnd, es]

private theorem reconstructReal_deliverChallenge {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT rT' : RTable cap κ} {sender : Fin 2}
    {idD idA idB : ℕ} {es : List Bool} {a b : Bool}
    (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C)
    (hp : sS.simProver sender idD = .committed idA idB) (hD : idD < cap κ)
    (ha : (sF.hcom.bank sender).bits idA = some a)
    (hb : (sF.hcom.bank sender).bits idB = some b)
    (hd : (sF.hcom.bank sender).bits idD = some (a && b))
    (hrT : ∀ k ≠ (sender, ⟨idD, hD⟩), rT k = rT' k) :
    let rVec := rT (sender, ⟨idD, hD⟩)
    let tVec : Fin κ → Bool := fun r => rVec r ^^ (es.getD r.val false && a)
    let stR := reconstructReal cap κ C (sS, sF) rT
    let sS' := (sS.setBank sender
      (recordAuxOpen (sS.simHCom.bank sender) (cap κ) κ idD idA idB es (List.ofFn tVec)
        κ)).setProver sender idD (.responded idA idB es (List.ofFn tVec))
    (stR.1.setProver sender idD (.responded idA idB),
      { bank := Function.update stR.2.bank sender
          (applyOpenAux (stR.2.bank sender) (cap κ) κ idD idA idB a (List.ofFn rVec) es κ) }) =
      reconstructReal cap κ C (sS', sF) rT' := by
  intro rVec tVec stR sS'
  have hslot := (h sender).honest_prover_match hs idD idA idB (Or.inl hp)
  have ⟨hA, hB, _, _⟩ := (h sender).honest_and_valid hs idD idA idB hslot
  dsimp only at hslot
  have hauxR : ∀ r : Fin κ,
      (reconstructBank cap κ C sS sF rT sender).bits (andRSlot (cap κ) κ idD r.val) =
        some (rVec r) ∧
      (reconstructBank cap κ C sS sF rT sender).bits (andUSlot (cap κ) κ idD r.val) =
        some (rVec r && b) := fun r => by
    rw [reconstructBank_andRSlot hs hD r.isLt, reconstructBank_andUSlot hs hD r.isLt, hp]
    rcases hslot with hs' | hs' <;> simp [hs', hb, rVec]
  obtain ⟨h1, h2, h3, h4, h5, hop⟩ :=
    applyOpenAux_spec (reconstructBank cap κ C sS sF rT sender) (sS.simHCom.bank sender)
      (cap κ) κ idD idA idB a b rVec es
      (by simp [reconstructBank, hs, hA, ha]) (by simp [reconstructBank, hs, hB, hb])
      (by simp [reconstructBank, hs, hD, hd]) hauxR
      (fun _ => by
        simp only [reconstructBank, hs, ↓reduceIte]
        split_ifs <;> rfl)
      κ le_rfl
  obtain ⟨_, _, hcdR, hodR, _, _, _, _⟩ :=
    recordAuxOpen_spec (sS.simHCom.bank sender) (cap κ) κ idD idA idB es (List.ofFn tVec) κ
  refine reconstructReal_ext (fun _ _ => by simp [stR, reconstructReal]) (fun s d => ?_)
    (by simp [stR, sS', reconstructReal]) fun s => ?_
  · dsimp only [stR, reconstructReal]
    rcases eq_or_ne s sender with rfl | es'
    · rcases eq_or_ne d idD with rfl | ed
      · simp [reconstructProver, sS', hs]
      · simp only [com_and_simps, Function.update_self, Function.update_of_ne ed]
        refine reconstructProver_congr (by simp [sS', ed]) rfl fun hd' =>
          hrT (s, ⟨d, hd'⟩) (fun eq => ed (congrArg (fun p => p.2.val) eq))
    · simp only [com_and_simps, Function.update_of_ne es']
      refine reconstructProver_congr (by simp [sS', es']) rfl fun hd' =>
        hrT (s, ⟨d, hd'⟩) (fun eq => es' (congrArg Prod.fst eq))
  · dsimp only [stR, reconstructReal]
    rcases eq_or_ne s sender with rfl | es'
    · simp only [Function.update_self]
      refine HComState.ext (by simpa [reconstructBank, hs] using h1) ?_
        (by simpa [reconstructBank, hs, sS', hcdR] using h3) ?_
        (by simpa [reconstructBank, hs, sS', hodR] using h4)
        (by simpa [reconstructBank, hs] using h5)
      · rw [h2]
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
            have hinv : (tVec r ^^ (es.getD r.val false && a)) = rVec r := by
              dsimp only [tVec]
              cases rVec r <;> cases es.getD r.val false <;> cases a <;> rfl
            rw [hgetT, hinv, show d = ⟨idD, hD⟩ from Fin.ext ed]
            rcases hslot with hs' | hs' <;> simp [hs', hb, rVec]
          · simp only [com_and_simps, Function.update_self, Function.update_of_ne ed]
            have hne : (s, d) ≠ (s, ⟨idD, hD⟩) := fun eq => ed (congrArg (fun p => p.2.val) eq)
            cases sS.simProver s d.val <;> try rfl
            all_goals cases sF.andSlots s d.val <;> try rfl
            all_goals rw [hrT (s, d) hne]
      · funext ids
        rw [hop ids]
        simp only [reconstructBank, sS', hs, ↓reduceIte, com_and_simps, Function.update_self]
        split_ifs <;> rfl
    · simp only [Function.update_of_ne es', reconstructBank]
      by_cases hm : s ∈ C
      · simp [hm, sS', es']
      · have hrEq : (fun d : Fin (cap κ) => rT (s, d)) = (fun d => rT' (s, d)) :=
          _root_.funext fun d => hrT (s, d) (fun eq => es' (congrArg Prod.fst eq))
        simp [hm, sS', es', hrEq]

private theorem hop1_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {q : (Fin 2 × HComAndInput) ⊕ RoutedNetQ 2 HComAndInput ComAndFullNetQ}
    {st st' : ComAndSimState × HComAndState} {r : ComAndExecSpec q}
    (hMid : Machine.closeEval (((midMachine cap κ C).handle q).run st) = PMF.pure (r, st'))
    (hReal : ∀ rT : RTable cap κ,
      Machine.closeEval
        (((corruptRouter C (comAndProtocol cap κ C)).handle q).run
          (reconstructReal cap κ C st rT)) =
        PMF.pure (r, reconstructReal cap κ C st' rT)) :
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C st)).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle q).run s₁)) =
      (Machine.closeEval (((midMachine cap κ C).handle q).run st)).bind
        (fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁)) := by
  refine (PMF.bind_map _ _ _).trans (Eq.trans ?_
    (((congrArg (fun m => PMF.bind m _) hMid).trans (PMF.pure_bind _ _)).trans
      (PMF.map_comp _ _ _)).symm)
  simp only [Function.comp_def, hReal, PMF.map]
  rfl

private theorem hop1_det_inr {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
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
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C st)).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle (.inr nq)).run s₁)) =
      (Machine.closeEval (((midMachine cap κ C).handle (.inr nq)).run st)).bind
        (fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁)) :=
  hop1_det hMid hReal

private theorem hop1_honestInput_ideal {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : HComAndInput)
    (hne : ∀ a b d, x ≠ .queryAnd a b d) (sS : ComAndSimState) (sF : HComAndState) :
    Machine.closeEval (((midMachine cap κ C).handle (.inl (i, x))).run (sS, sF)) =
      PMF.pure ((sF.stepInput i x).1, (sS, (sF.stepInput i x).2)) :=
  (closeEval_mid_inl_of_ne_queryAnd cap κ C i x hne sS sF).trans (ite_eq_right hi)

private theorem hop1_det_honestInput {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : HComAndInput)
    (hne : ∀ a b d, x ≠ .queryAnd a b d) {sS : ComAndSimState} {sF : HComAndState}
    (hReal : ∀ rT : RTable cap κ,
      Machine.closeEval
        (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, x))).run
          (reconstructReal cap κ C (sS, sF) rT)) =
        PMF.pure ((sF.stepInput i x).1,
          reconstructReal cap κ C (sS, (sF.stepInput i x).2) rT)) :
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C (sS, sF))).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, x))).run s₁)) =
      (Machine.closeEval (((midMachine cap κ C).handle (.inl (i, x))).run (sS, sF))).bind
        (fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁)) :=
  hop1_det (hop1_honestInput_ideal (cap := cap) (κ := κ) hi x hne sS sF) hReal

private theorem syncProofPure_simProver_idle_imp {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {sender : Fin 2} {idD : ℕ}
    (h : SimInv cap κ C (sS, sF)) (hs : sender ∉ C)
    (hp : (syncProofPure C (cap κ) κ sender idD sS sF).simProver sender idD = .idle) :
    sF.andSlots sender idD = .idle := by
  cases hslot : sF.andSlots sender idD with
  | idle => rfl
  | aborted => exact ((h sender).honest_and_no_abort hs idD hslot).elim
  | pending a b =>
    exact ((syncProofPure_simProver_ne_idle_iff h hs).mpr ⟨a, b, Or.inl hslot⟩ hp).elim
  | verified a b =>
    exact ((syncProofPure_simProver_ne_idle_iff h hs).mpr ⟨a, b, Or.inr hslot⟩ hp).elim

private theorem reconstructBank_comDelivered {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (rT : RTable cap κ) (s : Fin 2) :
    (reconstructBank cap κ C sS sF rT s).comDelivered = (sS.simHCom.bank s).comDelivered := by
  by_cases hm : s ∈ C <;> simp [reconstructBank, hm]

private theorem reconstructBank_openDelivered {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (rT : RTable cap κ) (s : Fin 2) :
    (reconstructBank cap κ C sS sF rT s).openDelivered = (sS.simHCom.bank s).openDelivered := by
  by_cases hm : s ∈ C <;> simp [reconstructBank, hm]

private theorem reconstructBank_aborted {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    (rT : RTable cap κ) (s : Fin 2) :
    (reconstructBank cap κ C sS sF rT s).aborted = (sF.hcom.bank s).aborted := by
  have hab : (sS.simHCom.bank s).aborted = (sF.hcom.bank s).aborted := (h s).aborted_eq
  by_cases hm : s ∈ C <;> simp [reconstructBank, hm, hab]

private theorem reconstructBank_aborted_sim {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    (rT : RTable cap κ) (s : Fin 2) :
    (reconstructBank cap κ C sS sF rT s).aborted = (sS.simHCom.bank s).aborted :=
  (reconstructBank_aborted h rT s).trans (h s).aborted_eq.symm

private theorem reconstructBank_stepReceiver_sentinel {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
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

private theorem reconstructBank_sentinel {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    (rT : RTable cap κ) (s : Fin 2) :
    (HComState.stepReceiver (.queryCommit (extCap cap κ))
      (reconstructBank cap κ C sS sF rT s)).1 =
      if (reconstructBank cap κ C sS sF rT s).aborted then some .aborted else none :=
  (reconstructBank_stepReceiver_sentinel h rT s).trans (by rw [← reconstructBank_aborted h rT s])

private theorem ideal_allCommitted_imp_all_lt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
    (s : Fin 2) {ids : List ℕ} (hall : (sF.hcom.bank s).allCommitted ids = true) :
    ids.all (· < cap κ) = true :=
  List.all_eq_true.mpr fun j hj =>
    decide_eq_true ((h s).idealBits_lt j (List.all_eq_true.mp hall j hj))

private theorem reconstructProver_ann_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF))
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

private theorem reconstructReal_update_rT_of_responded {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} {sender : Fin 2}
    {idD idA idB : ℕ} {es tBits : List Bool} (hD : idD < cap κ)
    (hresp : sS.simProver sender idD = .responded idA idB es tBits) (v : Fin κ → Bool) :
    reconstructReal cap κ C (sS, sF) (Function.update rT (sender, ⟨idD, hD⟩) v) =
      reconstructReal cap κ C (sS, sF) rT := by
  refine reconstructReal_ext (fun _ _ => rfl) (fun s d => ?_) rfl fun s => ?_
  · by_cases e : (s, d) = (sender, idD)
    · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
      by_cases hm : s ∈ C <;> simp [reconstructProver, hm, hresp]
    · refine reconstructProver_congr rfl rfl fun hd =>
        Function.update_of_ne (fun eq => e (Prod.ext
          (congrArg (Prod.fst : Fin 2 × Fin (cap κ) → Fin 2) eq)
          (congrArg (fun p : Fin 2 × Fin (cap κ) => p.2.val) eq))) v rT
  · dsimp only [reconstructBank]
    by_cases hm : s ∈ C
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      refine HComState.ext rfl (funext fun id => ?_) rfl rfl rfl rfl
      dsimp only
      split_ifs
      · rfl
      · refine reconstructAuxBit_congr fun d _ _ => ?_
        dsimp only [reconstructAuxCell]
        by_cases e : (s, d) = (sender, ⟨idD, hD⟩)
        · rcases Prod.mk.inj e with ⟨rfl, rfl⟩
          simp [hresp]
        · rw [Function.update_of_ne e]

private theorem reconstructReal_honest_bank {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} {rT : RTable cap κ} {i : Fin 2}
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

private theorem reconstructReal_corrupt_hcomInput {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF sF' : HComAndState} {rT : RTable cap κ} {i : Fin 2} (hi : i ∈ C)
    (b' : HComState)
    (hother : ∀ s ≠ i, (sF'.hcom.bank s) = (sF.hcom.bank s))
    (hand : sF'.andSlots = sF.andSlots) :
    ((reconstructReal cap κ C (sS, sF) rT).1,
      { bank := Function.update (reconstructReal cap κ C (sS, sF) rT).2.bank i b' }) =
      reconstructReal cap κ C
        ({ sS with simHCom := { bank := Function.update sS.simHCom.bank i b' } }, sF') rT :=
  reconstructReal_ext
    (fun s j => by
      by_cases hm : s ∈ C <;> [simp [reconstructReal, hm];
        simp [reconstructReal, hm, hother s fun e => hm (e ▸ hi)]])
    (fun s d => by by_cases hm : s ∈ C <;> simp [reconstructReal, reconstructProver, hm, hand])
    rfl fun s => by
      rcases eq_or_ne s i with rfl | es
      · simp [reconstructReal, reconstructBank, hi]
      · simp only [reconstructReal, Function.update_of_ne es, reconstructBank]
        by_cases hm : s ∈ C
        · simp [hm]
        · simp [hm, hother s es, hand]

private theorem reconstructReal_of_hcom_delivery {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF sF' : HComAndState} {rT : RTable cap κ} {sender : Fin 2}
    {bR bS' : HComState}
    (hbits : ∀ s, (sF'.hcom.bank s).bits = (sF.hcom.bank s).bits)
    (hopened : ∀ s, (sF'.hcom.bank s).opened = (sF.hcom.bank s).opened)
    (hab : ∀ s, (sF'.hcom.bank s).aborted = (sF.hcom.bank s).aborted)
    (hand : sF'.andSlots = sF.andSlots)
    (hC : sender ∈ C → bR = bS')
    (hH : sender ∉ C →
      bR.cap = extCap cap κ ∧
      bR.bits = (reconstructBank cap κ C sS sF rT sender).bits ∧
      bR.comDelivered = bS'.comDelivered ∧
      bR.opened = (fun ids => if ids.all (· < cap κ) then (sF.hcom.bank sender).opened ids
        else bS'.opened ids) ∧
      bR.openDelivered = bS'.openDelivered ∧
      bR.aborted = (sF.hcom.bank sender).aborted) :
    ((reconstructReal cap κ C (sS, sF) rT).1,
      { bank := Function.update (reconstructReal cap κ C (sS, sF) rT).2.bank sender bR }) =
      reconstructReal cap κ C
        ({ sS with simHCom := { bank := Function.update sS.simHCom.bank sender bS' } },
          sF') rT :=
  reconstructReal_ext (fun _ _ => by simp [reconstructReal, hbits])
    (fun _ _ => by simp [reconstructReal, reconstructProver, hand]) rfl fun s => by
      rcases eq_or_ne s sender with rfl | es
      · simp only [Function.update_self]
        by_cases hm : s ∈ C
        · simpa [reconstructBank, hm] using hC hm
        · obtain ⟨hc, hbi, hcd, hop, hod, hab'⟩ := hH hm
          simp only [reconstructBank, hm, ↓reduceIte, Function.update_self]
          exact HComState.ext hc (hbi.trans (by simp [reconstructBank, hm, hbits, hand])) hcd
            (hop.trans (funext fun _ => by simp [hopened])) hod (hab'.trans (hab s).symm)
      · simp only [reconstructReal, Function.update_of_ne es, reconstructBank]
        by_cases hm : s ∈ C
        · simp [hm]
        · simp [hm, hbits, hopened, hab, hand]

private theorem reconstructReal_hcom_delivery_ite {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF sF' : HComAndState} {rT : RTable cap κ} {sender : Fin 2}
    (hFb : ∀ s, (sF'.hcom.bank s).bits = (sF.hcom.bank s).bits)
    (hFo : ∀ s, (sF'.hcom.bank s).opened = (sF.hcom.bank s).opened)
    (hFa : ∀ s, (sF'.hcom.bank s).aborted = (sF.hcom.bank s).aborted)
    (hFand : sF'.andSlots = sF.andSlots)
    (cond : Bool) (f : HComState → HComState)
    (hf_cap : ∀ b, (f b).cap = b.cap) (hf_bits : ∀ b, (f b).bits = b.bits)
    (hf_op : ∀ b, (f b).opened = b.opened) (hf_ab : ∀ b, (f b).aborted = b.aborted)
    (hf_cd : ∀ b₁ b₂, b₁.comDelivered = b₂.comDelivered → (f b₁).comDelivered = (f b₂).comDelivered)
    (hf_od : ∀ b₁ b₂, b₁.openDelivered = b₂.openDelivered →
      (f b₁).openDelivered = (f b₂).openDelivered) :
    ((reconstructReal cap κ C (sS, sF) rT).1,
      { bank := Function.update (reconstructReal cap κ C (sS, sF) rT).2.bank sender
          (if cond = true then f ((reconstructReal cap κ C (sS, sF) rT).2.bank sender)
            else (reconstructReal cap κ C (sS, sF) rT).2.bank sender) }) =
      reconstructReal cap κ C
        ({ sS with
          simHCom := {
            bank := Function.update sS.simHCom.bank sender
              (if cond = true then f (sS.simHCom.bank sender) else sS.simHCom.bank sender) } },
          sF') rT :=
  reconstructReal_of_hcom_delivery hFb hFo hFa hFand
    (fun hm => by simp [reconstructReal, reconstructBank, hm])
    (fun hm => ⟨by cases cond <;> simp [hf_cap, reconstructReal, reconstructBank, hm],
      by cases cond <;> simp [hf_bits, reconstructReal],
      by cases cond <;> [simp [reconstructReal, reconstructBank, hm];
          exact hf_cd _ _ (by simp [reconstructReal, reconstructBank, hm])],
      by cases cond <;> simp [hf_op, reconstructReal, reconstructBank, hm],
      by cases cond <;> [simp [reconstructReal, reconstructBank, hm];
          exact hf_od _ _ (by simp [reconstructReal, reconstructBank, hm])],
      by cases cond <;> simp [hf_ab, reconstructReal, reconstructBank, hm]⟩)

private theorem stepBackdoor_deliver_unchanged_ite (sF : HComAndState) (sender : Fin 2)
    (bq : HComBackdoor) (hnoab : bq ≠ .abort) (p : Prop) [Decidable p] :
    let sF' := if p then (sF.stepBackdoor (.hcom ⟨sender, bq⟩)).2 else sF
    (∀ s, (sF'.hcom.bank s).bits = (sF.hcom.bank s).bits) ∧
    (∀ s, (sF'.hcom.bank s).opened = (sF.hcom.bank s).opened) ∧
    (∀ s, (sF'.hcom.bank s).aborted = (sF.hcom.bank s).aborted) ∧
    sF'.andSlots = sF.andSlots := by
  have hab : ∀ s, ((sF.stepBackdoor (.hcom ⟨sender, bq⟩)).2.hcom.bank s).aborted =
      (sF.hcom.bank s).aborted := fun s => by
    dsimp only [HComAndState.stepBackdoor, HCom2State.stepBackdoor]
    rcases eq_or_ne s sender with rfl | e
    · simpa using (sF.hcom.bank s).stepBackdoor_aborted_of_ne hnoab
    · simp [e]
  by_cases hp : p <;> exact ⟨fun s => by simp [hp, HComAndState.stepBackdoor_bits],
    fun s => by simp [hp, HComAndState.stepBackdoor_opened], fun s => by simp [hp, hab s],
    by simp [hp, HComAndState.stepBackdoor]⟩

private theorem hop1_subNet_delivery_branch {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS s1 : ComAndSimState} {sF : HComAndState} {sender : Fin 2}
    {bq : HComBackdoor} (hnoab : bq ≠ .abort) {p : Prop} [Decidable p]
    (hMid : Machine.closeEval (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
        (.inr (.inr (.inr (.inr ⟨sender, bq⟩))))).run (sS, sF)) =
      PMF.pure (.inr (.inr (.inr (HCom2State.stepBackdoor ⟨sender, bq⟩ s1.simHCom).1)),
        ({ s1 with simHCom := (HCom2State.stepBackdoor ⟨sender, bq⟩ s1.simHCom).2 },
          if p then (sF.stepBackdoor (.hcom ⟨sender, bq⟩)).2 else sF)))
    (hsyncR : ∀ rT, reconstructReal cap κ C (s1, sF) rT = reconstructReal cap κ C (sS, sF) rT)
    (h1 : SimInv cap κ C (s1, sF))
    (cond : HComState → Bool) (f : HComState → HComState)
    (hstep : ∀ b, b.stepBackdoor bq =
      if !b.aborted && cond b then (none, f b) else (none, b))
    (hcondEq : ∀ rT, cond ((reconstructReal cap κ C (s1, sF) rT).2.bank sender) =
      cond (s1.simHCom.bank sender))
    (hf_cap : ∀ b, (f b).cap = b.cap) (hf_bits : ∀ b, (f b).bits = b.bits)
    (hf_op : ∀ b, (f b).opened = b.opened) (hf_ab : ∀ b, (f b).aborted = b.aborted)
    (hf_cd : ∀ b₁ b₂, b₁.comDelivered = b₂.comDelivered → (f b₁).comDelivered = (f b₂).comDelivered)
    (hf_od : ∀ b₁ b₂, b₁.openDelivered = b₂.openDelivered →
      (f b₁).openDelivered = (f b₂).openDelivered) :
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C (sS, sF))).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle
            (.inr (.inr (.inr (.inr ⟨sender, bq⟩))))).run s₁)) =
      (Machine.closeEval
        (((midMachine cap κ C).handle (.inr (.inr (.inr (.inr ⟨sender, bq⟩))))).run (sS, sF))).bind
        fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁) := by
  refine hop1_det_inr hMid fun rT => ?_
  rw [closeEval_comAndProtocol_subNet, routedPure_inr, ← hsyncR rT]
  obtain ⟨hsF_bits, hsF_op, hsF_ab, hsF_and⟩ :=
    stepBackdoor_deliver_unchanged_ite sF sender bq hnoab p
  have habEq : ((reconstructReal cap κ C (s1, sF) rT).2.bank sender).aborted =
      (s1.simHCom.bank sender).aborted := reconstructBank_aborted_sim h1 rT sender
  dsimp only [HCom2State.stepBackdoor]
  rw [hstep, hstep, habEq, hcondEq rT]
  simp only [apply_ite Prod.fst, apply_ite Prod.snd, ite_self]
  exact congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_hcom_delivery_ite (sS := s1)
    hsF_bits hsF_op hsF_ab hsF_and
    (!(s1.simHCom.bank sender).aborted && cond (s1.simHCom.bank sender)) f
    hf_cap hf_bits hf_op hf_ab hf_cd hf_od))

private theorem hop1_step_honestInput {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∉ C) (x : HComAndInput) {sS : ComAndSimState} {sF : HComAndState}
    (h : SimInv cap κ C (sS, sF)) :
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C (sS, sF))).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle (.inl (i, x))).run s₁)) =
      (Machine.closeEval (((midMachine cap κ C).handle (.inl (i, x))).run (sS, sF))).bind
        (fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁)) := by
  have hsent := fun rT s => reconstructBank_stepReceiver_sentinel h rT s
  cases x with
  | commit id b =>
    refine hop1_det_honestInput hi _ (by simp) fun rT =>
      (closeEval_real_commit hi id b _ _).trans ?_
    have hcapF : (sF.hcom.bank i).cap = cap κ := (h i).idealCap
    dsimp only [reconstructReal, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    simp only [hi, ↓reduceIte, hcapF]
    by_cases hlt : id < cap κ
    · cases hn : ((sF.hcom.bank i).bits id).isNone with
      | false =>
        simp only [hlt, decide_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
          Function.update_eq_self]
        rfl
      | true =>
        simp only [hlt, show id < extCap cap κ by grind,
          show (reconstructBank cap κ C sS sF rT i).cap = extCap cap κ by
            simp [reconstructBank, hi],
          show ((reconstructBank cap κ C sS sF rT i).bits id).isNone = true by
            simp [reconstructBank, hi, hlt, hn], decide_true, Bool.true_and, ↓reduceIte]
        refine congrArg PMF.pure (congrArg (Prod.mk none) (reconstructReal_honest_bank
          (fun s j => by
            by_cases es : s = i <;> by_cases ej : j = id <;>
              simp [ComAndHybridState.setBit, es, ej, hi]) rfl rfl ?_))
        simp only [reconstructBank, hi, ↓reduceIte, Function.update_self]
        refine HComState.ext rfl (funext fun j => ?_) rfl rfl rfl rfl
        dsimp only
        rcases eq_or_ne j id with rfl | ej
        · simp [hlt]
        · rw [Function.update_of_ne ej]
          by_cases h1 : j < cap κ
          · simp [h1, ej]
          · simp only [h1, ↓reduceIte]
            refine reconstructAuxBit_congr fun d _ _ => ?_
            have hupd : ∀ k v, (sF.hcom.bank i).bits k = some v →
                Function.update (sF.hcom.bank i).bits id (some b) k = some v := fun k v hk => by
              rw [Function.update_of_ne (fun eq => Option.some_ne_none v
                ((eq ▸ hk).symm.trans (Option.isNone_iff_eq_none.mp hn))), hk]
            dsimp only [reconstructAuxCell]
            cases hp : sS.simProver i d.val with
            | responded idA idB es' tBits =>
              obtain ⟨_, _, ha, hb, _⟩ :=
                exists_bits_of_bitsAndHolds (bits := (sF.hcom.bank i).bits)
                  ((h i).honest_and_valid hi d.val idA idB
                    ((h i).honest_prover_match hi d.val idA idB (Or.inr ⟨es', tBits, hp⟩))).2.2.2
              simp [ha, hb, hupd _ _ ha, hupd _ _ hb]
            | idle | committed _ _ =>
              cases hs' : sF.andSlots i d.val with
              | idle | aborted => rfl
              | pending idA idB | verified idA idB =>
                obtain ⟨_, _, _, hb, _⟩ :=
                  exists_bits_of_bitsAndHolds (bits := (sF.hcom.bank i).bits)
                    ((h i).honest_and_valid hi d.val idA idB (by simp [hs'])).2.2.2
                simp [hb, hupd _ _ hb]
    · simp only [hlt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Function.update_eq_self]
      rfl
  | openLin ids =>
    refine hop1_det_honestInput hi _ (by simp) fun rT =>
      (closeEval_real_openLin hi ids _ _).trans ?_
    dsimp only [reconstructReal, HComAndState.stepInput, HCom2State.stepInput, HComState.stepSender]
    cases hu : ids.all (· < cap κ) with
    | false =>
      have hallF : (sF.hcom.bank i).allCommitted ids = false :=
        Bool.eq_false_iff.mpr fun hall => by simpa [hu] using ideal_allCommitted_imp_all_lt h i hall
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
      cases hall : (sF.hcom.bank i).allCommitted ids with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Function.update_eq_self]
        rfl
      | true =>
        simp only [↓reduceIte]
        refine congrArg PMF.pure (congrArg (Prod.mk none) (reconstructReal_honest_bank
          (fun s _ => by by_cases es : s = i <;> simp [es, hi]) rfl rfl ?_))
        simp only [reconstructBank, hi, ↓reduceIte, Function.update_self]
        refine HComState.ext rfl rfl rfl (funext fun l => ?_) rfl rfl
        dsimp only
        rcases eq_or_ne l ids with rfl | el
        · simp [hu]
        · update_simp
  | queryCommit id =>
    refine hop1_det_honestInput hi _ (by simp) fun rT =>
      (closeEval_real_queryCommit hi id _ _).trans ?_
    dsimp only [reconstructReal, HComAndState.stepInput, HCom2State.stepInput]
    by_cases hlt : id < cap κ
    · have hcd := (congrFun (reconstructBank_comDelivered (C := C) (sS := sS) (sF := sF)
        rT (1 - i)) id).trans ((h (1 - i)).comDel_user id hlt)
      simp only [hlt, ↓reduceIte, HComState.stepReceiver, hcd, reconstructBank_aborted h rT (1 - i)]
      rfl
    · have hcdF : (sF.hcom.bank (1 - i)).comDelivered id = false :=
        Bool.eq_false_iff.mpr fun hc =>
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
    | true =>
      have hod := (congrFun (reconstructBank_openDelivered (C := C) (sS := sS) (sF := sF)
        rT (1 - i)) ids).trans ((h (1 - i)).openDel_user ids hu)
      have hop : (reconstructBank cap κ C sS sF rT (1 - i)).opened ids =
          (sF.hcom.bank (1 - i)).opened ids := by
        by_cases hm : (1 - i) ∈ C
        · have hopC : (sS.simHCom.bank (1 - i)).opened ids = (sF.hcom.bank (1 - i)).opened ids :=
            (h (1 - i)).corrupt_opened hm ids hu
          simp [reconstructBank, hm, hopC]
        · simp only [reconstructBank, hm, ↓reduceIte, hu]
      simp only [↓reduceIte, HComState.stepReceiver, hod, reconstructBank_aborted h rT (1 - i), hop]
      rfl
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
  | queryAnd idA idB idD =>
    refine hop1_det (st' := (sS, sF)) (by
      simp only [midMachine, hi, ↓reduceIte, StateT.run, Machine.closeEval_pure]
      rfl)
      fun rT => (closeEval_real_queryAnd hi idA idB idD _ _).trans ?_
    dsimp only [reconstructReal, HCom2State.stepInput]
    rw [hsent rT (1 - i)]
    cases sS.simVerifier (1 - i) idD with
    | verified _ _ =>
      dsimp only
      split_ifs <;> cases (sF.hcom.bank (1 - i)).aborted <;> rfl
    | aborted => rfl
    | idle | challenged _ _ _ => cases (sF.hcom.bank (1 - i)).aborted <;> rfl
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
        | pending a'' b'' => simp [((h i).honest_and_valid hi idD a'' b'' (Or.inl hs)).2.2.1]
        | verified a'' b'' => simp [((h i).honest_and_valid hi idD a'' b'' (Or.inr hs)).2.2.1]
    by_cases hgo : sF.andSlots i idD = .idle ∧ sF.andHolds i idA idB idD = true
    · obtain ⟨hidle, hholds⟩ := hgo
      obtain ⟨a, b, ha, hb, hd⟩ := exists_bits_of_bitsAndHolds hholds
      have hD : idD < cap κ := (h i).idealBits_lt idD (by simp [hd])
      have hMid' : Machine.closeEval (((midMachine cap κ C).handle
          (.inl (i, .proveAnd idA idB idD))).run (sS, sF)) =
          PMF.pure (none, (sS, sF.setAnd i idD (.pending idA idB))) := by
        simpa [HComAndState.stepInput, HComAndState.andHolds, bitsAndHolds, hidle, ha, hb, hd]
          using hMid
      have hReal (rT : RTable cap κ) :
          Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
            (.inl (i, .proveAnd idA idB idD))).run (reconstructReal cap κ C (sS, sF) rT)) =
          (PMF.uniformOfFintype (Fin κ → Bool)).map fun rVec => (none,
            reconstructReal cap κ C (sS, sF.setAnd i idD (.pending idA idB))
              (Function.update rT (i, ⟨idD, hD⟩) rVec)) :=
        (closeEval_real_proveAnd_go (idA := idA) (idB := idB) (idD := idD) (a := a) (b := b) hi
          ((hidle_iff rT).mpr hidle) (by simp [hi, ha]) (by simp [hi, hb])
          (by simp [hi, hd])).trans (congrArg (fun f => (PMF.uniformOfFintype (Fin κ → Bool)).map f)
            (_root_.funext fun rVec =>
              congrArg (Prod.mk none) (reconstructReal_proveAnd h hi hidle hb hD rVec)))
      refine (PMF.bind_map _ _ _).trans (Eq.trans ?_
        (((congrArg (fun m => PMF.bind m _) hMid').trans (PMF.pure_bind _ _)).trans
          (PMF.map_comp _ _ _)).symm)
      simp only [Function.comp_def, hReal, PMF.map]
      refine Eq.trans ?_ (Probability.PMF.bind_uniformOfFintype_update (i := (i, ⟨idD, hD⟩))
        (F := fun rT : RTable cap κ => PMF.pure ((none : Option HComAndOutput),
          reconstructReal cap κ C (sS, sF.setAnd i idD (.pending idA idB)) rT))).symm
      pmf_swap
    · refine hop1_det (r := none) (st' := (sS, sF)) ?_ fun rT =>
        closeEval_real_proveAnd_noop hi fun ⟨h1, h2⟩ => hgo ⟨(hidle_iff rT).mp h1, by
          simpa [reconstructReal, HComAndState.andHolds, bitsAndHolds, hi] using h2⟩
      simpa [HComAndState.stepInput, Bool.eq_false_iff.mpr fun hc =>
        hgo ⟨of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).1,
          ((Bool.and_eq_true _ _).mp hc).2⟩] using hMid

private theorem evalCheckAuxCom_congr_cd {b₁ b₂ : HComState} {c κ idD : ℕ}
    (hcd : b₁.comDelivered = b₂.comDelivered) :
    ∀ k, evalCheckAuxCom b₁ c κ idD k = evalCheckAuxCom b₂ c κ idD k
  | 0 => rfl
  | k + 1 => by simp [evalCheckAuxCom, evalCheckAuxCom_congr_cd hcd k, hcd]

private theorem evalVerifyAux_reconstruct {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF : HComAndState} (rT : RTable cap κ)
    (sender : Fin 2) (idD idA idB : ℕ) (es : List Bool) :
    ∀ k, evalVerifyAux (reconstructBank cap κ C sS sF rT sender) (cap κ) κ idD idA idB es k =
      evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es k
  | 0 => rfl
  | k + 1 => by
    dsimp only [evalVerifyAux]
    rw [evalVerifyAux_reconstruct rT sender idD idA idB es k]
    have hop {l : List ℕ} (hnu : l.all (· < cap κ) = false) :
        (reconstructBank cap κ C sS sF rT sender).opened l = (sS.simHCom.bank sender).opened l := by
      dsimp only [reconstructBank]
      by_cases hm : sender ∈ C
      · simp [hm]
      · simp only [hm, ↓reduceIte, hnu, Bool.false_eq_true]
    simp only [congrFun (reconstructBank_openDelivered rT sender), hop (andLin1_not_user ..)]
    split_ifs
    · rfl
    · cases (sS.simHCom.bank sender).opened _ with
      | none => rfl
      | some t => simp only [hop (andLin2_not_user ..)]
    · rfl

private theorem reconstructReal_setVerifier_andSlots {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF sF' : HComAndState} {rT : RTable cap κ}
    {sender : Fin 2} {idD : ℕ} {vSt : VerifierProofState}
    (hhc : sF'.hcom = sF.hcom)
    (hslots : ∀ s ∉ C, ∀ d, sF'.andSlots s d = sF.andSlots s d ∨
      ∃ a b, sF.andSlots s d = .pending a b ∧ sF'.andSlots s d = .verified a b) :
    ((reconstructReal cap κ C (sS, sF) rT).1.setVerifier sender idD vSt,
      (reconstructReal cap κ C (sS, sF) rT).2) =
      reconstructReal cap κ C (sS.setVerifier sender idD vSt, sF') rT := by
  have hmatch : ∀ {α : Type} (s : Fin 2) (_ : s ∉ C) (d : ℕ) (f : ℕ → ℕ → α) (g : α),
      (match sF.andSlots s d with
        | .pending a b | .verified a b => f a b | .idle | .aborted => g) =
      (match sF'.andSlots s d with
        | .pending a b | .verified a b => f a b | .idle | .aborted => g) := fun s hm d _ _ => by
    rcases hslots s hm d with heq | ⟨_, _, h1s, h2s⟩
    · rw [heq]
    · rw [h1s, h2s]
  refine reconstructReal_ext (fun _ _ => by simp [reconstructReal, hhc]) (fun s d => ?_)
    (by simp [reconstructReal, ComAndHybridState.setVerifier, ComAndSimState.setVerifier])
    fun s => ?_
  · dsimp only [reconstructReal, ComAndHybridState.setVerifier, ComAndSimState.setVerifier,
      reconstructProver]
    by_cases hm : s ∈ C
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      cases sS.simProver s d with
      | responded _ _ _ _ => rfl
      | idle | committed _ _ => exact hmatch s hm d _ _
  · simp only [reconstructReal, reconstructBank, com_and_simps]
    by_cases hm : s ∈ C
    · simp [hm]
    · simp only [hm, ↓reduceIte, hhc]
      refine HComState.ext rfl (funext fun id => ?_) rfl rfl rfl rfl
      dsimp only
      split_ifs
      · rfl
      · refine reconstructAuxBit_congr fun d _ _ => ?_
        dsimp only [reconstructAuxCell]
        cases sS.simProver s d.val with
        | responded _ _ _ _ => rfl
        | idle | committed _ _ => exact hmatch s hm d.val _ _

private theorem stepBackdoor_abortAnd_preserves (sF : HComAndState) (sender : Fin 2) (idD : ℕ) :
    (sF.stepBackdoor (.abortAnd sender idD)).2.hcom = sF.hcom ∧
      ∀ s ≠ sender, (sF.stepBackdoor (.abortAnd sender idD)).2.andSlots s = sF.andSlots s := by
  dsimp only [HComAndState.stepBackdoor]
  cases sF.andSlots sender idD <;> exact ⟨rfl, fun _ hne => by simp [HComAndState.setAnd, hne]⟩

private theorem stepBackdoor_deliverAnd_preserves (sF : HComAndState) (sender : Fin 2) (idD : ℕ) :
    (sF.stepBackdoor (.deliverAnd sender idD)).2.hcom = sF.hcom ∧
      ∀ s ≠ sender, (sF.stepBackdoor (.deliverAnd sender idD)).2.andSlots s = sF.andSlots s := by
  dsimp only [HComAndState.stepBackdoor]
  split_ifs
  · cases sF.andSlots sender idD <;> exact ⟨rfl, fun _ hne => by simp [HComAndState.setAnd, hne]⟩
  · exact ⟨rfl, fun _ _ => rfl⟩

private theorem stepInput_proveAnd_preserves (sF : HComAndState) (sender : Fin 2)
    (idA idB idD : ℕ) :
    (sF.stepInput sender (.proveAnd idA idB idD)).2.hcom = sF.hcom ∧
      ∀ s ≠ sender, (sF.stepInput sender (.proveAnd idA idB idD)).2.andSlots s = sF.andSlots s := by
  dsimp only [HComAndState.stepInput]
  split_ifs
  · exact ⟨rfl, fun _ hne => by simp [HComAndState.setAnd, hne]⟩
  · exact ⟨rfl, fun _ _ => rfl⟩

private theorem closeEval_real_syncProof {cap : ℕ → ℕ} {κ : ℕ} (C : Finset (Fin 2))
    (sS : ComAndSimState) (sF : HComAndState) (nq : ComAndNetQ) (sender : Fin 2) (idD : ℕ)
    (rT : RTable cap κ) :
    Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inl nq)))).run (reconstructReal cap κ C (sS, sF) rT)) =
      Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
        (.inr (.inr (.inl nq)))).run
        (reconstructReal cap κ C (syncProofPure C (cap κ) κ sender idD sS sF, sF) rT)) :=
  congrArg (fun p => Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
    (.inr (.inr (.inl nq)))).run p)) (reconstructReal_syncProof sender idD).symm

private theorem reconstructReal_setVerifier_corrupt {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {sS : ComAndSimState} {sF sF' : HComAndState} {rT : RTable cap κ} {sender : Fin 2}
    (hm : sender ∈ C) {idD : ℕ} {v : VerifierProofState}
    (hh : sF'.hcom = sF.hcom) (ha : ∀ s ≠ sender, sF'.andSlots s = sF.andSlots s) :
    ((reconstructReal cap κ C (sS, sF) rT).1.setVerifier sender idD v,
      (reconstructReal cap κ C (sS, sF) rT).2) =
      reconstructReal cap κ C (sS.setVerifier sender idD v, sF') rT :=
  reconstructReal_setVerifier_andSlots hh fun s hns d =>
    Or.inl (congrFun (ha s fun e => hns (e ▸ hm)) d)

private theorem hop1_step_hybridNet {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (nq : ComAndNetQ) {sS : ComAndSimState} {sF : HComAndState} (h : SimInv cap κ C (sS, sF)) :
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C (sS, sF))).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle (.inr (.inr (.inl nq)))).run s₁)) =
      (Machine.closeEval (((midMachine cap κ C).handle (.inr (.inr (.inl nq)))).run (sS, sF))).bind
        (fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁)) := by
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
    · have h1 := simInv_syncProof (sender := sender) (idD := idD) h
      have hauth (rT : RTable cap κ) : (if sender ∈ C then true else (reconstructProver cap κ C
          (syncProofPure C (cap κ) κ sender idD sS sF) sF rT sender idD).ann? == some (idA, idB)) =
          (if sender ∈ C then true else ((syncProofPure C (cap κ) κ sender idD sS sF).simProver
            sender idD).ann? == some (idA, idB)) := by
        split_ifs with hm
        · rfl
        · simp only [reconstructProver_ann_eq h rT sender idD hm]
      have hRealSC0 := fun rT => (closeEval_real_syncProof C sS sF
        (.sendChallenge sender idA idB idD) sender idD rT).trans (closeEval_real_sendChallenge
        (C := C) sender idA idB idD _ _ (reconstructBank_sentinel h1 rT sender))
      generalize hs1 : syncProofPure C (cap κ) κ sender idD sS sF = s1 at hMid h1 hauth hRealSC0
      have hRealSC := fun rT => by simpa only [hv, ↓reduceIte, reconstructReal] using hRealSC0 rT
      cases hvs : s1.simVerifier sender idD with
      | verified _ _ | aborted =>
        simp only [hvs] at hMid
        exact hop1_det_inr hMid fun rT => by
          simpa only [hvs, reconstructReal] using hRealSC rT
      | challenged a' b' es =>
        simp only [hvs] at hMid
        cases hbeq : (decide (a' = idA) && decide (b' = idB)) <;>
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hMid <;>
          exact hop1_det_inr hMid fun rT => by
            simpa only [hvs, hbeq, Bool.false_eq_true, ↓reduceIte, reconstructReal] using hRealSC rT
      | idle =>
        have hcdEq := @reconstructBank_comDelivered cap κ C s1 sF
        simp only [hvs] at hMid
        cases hc : (decide (idA < cap κ) && decide (idB < cap κ) && decide (idD < cap κ) &&
            (if sender ∈ C then true else (s1.simProver sender idD).ann? == some (idA, idB)) &&
            !(s1.simHCom.bank sender).aborted && (s1.simHCom.bank sender).comDelivered idA &&
            (s1.simHCom.bank sender).comDelivered idB && (s1.simHCom.bank sender).comDelivered idD
            && evalCheckAuxCom (s1.simHCom.bank sender) (cap κ) κ idD κ) with
        | true =>
          simp only [hc, ↓reduceIte] at hMid
          have hReal (rT : RTable cap κ) :
              Machine.closeEval (((corruptRouter C (comAndProtocol cap κ C)).handle
                (.inr (.inr (.inl (.sendChallenge sender idA idB idD))))).run
                  (reconstructReal cap κ C (sS, sF) rT)) =
              (sampleBits κ).eval.map fun es => (.inr (.inl (.challenge (some es))),
                reconstructReal cap κ C (s1.setVerifier sender idD
                  (.challenged idA idB es), sF) rT) :=
            (hRealSC rT).trans (by
              simp only [hvs, hauth rT, reconstructBank_aborted_sim h1 rT sender, hcdEq rT sender,
                evalCheckAuxCom_congr_cd (hcdEq rT sender) κ, hc, ↓reduceIte]
              rfl)
          refine (PMF.bind_map _ _ _).trans (Eq.trans ?_
            ((congrArg (fun m => PMF.bind m _) hMid).trans (PMF.bind_map _ _ _)).symm)
          simp only [Function.comp_def, hReal, PMF.map]
          pmf_swap
          simp only [PMF.bind_bind, PMF.pure_bind]
          rfl
        | false =>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at hMid
          exact hop1_det_inr hMid fun rT => by
            simpa only [hvs, hauth rT, reconstructBank_aborted_sim h1 rT sender, hcdEq rT sender,
              evalCheckAuxCom_congr_cd (hcdEq rT sender) κ, hc, Bool.false_eq_true, ↓reduceIte,
              reconstructReal] using hRealSC rT
  | deliverChallenge sender idD es =>
    have hMid := closeEval_ideal_deliverChallenge cap κ C sender idD es sS sF
    by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte] at hMid
    · exact hop1_det_inr hMid fun rT =>
        (closeEval_real_deliverChallenge sender idD es _ _).trans (by
          simp only [hm, ↓reduceIte]
          rfl)
    · have h1 := simInv_syncProof (sender := sender) (idD := idD) h
      have hIdleImp := fun hp => syncProofPure_simProver_idle_imp (idD := idD) h hm hp
      have hRealDC (rT : RTable cap κ) := (closeEval_real_syncProof C sS sF (.deliverChallenge
        sender idD es) sender idD rT).trans (closeEval_real_deliverChallenge sender idD es _ _)
      generalize hs1 : syncProofPure C (cap κ) κ sender idD sS sF = s1 at hMid h1 hIdleImp hRealDC
      cases hp : s1.simProver sender idD with
      | idle =>
        simp only [hp] at hMid
        exact hop1_det_inr hMid fun rT => by
          simpa only [hm, reconstructProver, hp, hIdleImp hp, ↓reduceIte, reconstructReal]
            using hRealDC rT
      | responded _ _ _ _ =>
        simp only [hp] at hMid
        exact hop1_det_inr hMid fun rT => by
          simpa only [hm, reconstructProver, hp, ↓reduceIte, reconstructReal] using hRealDC rT
      | committed idA idB =>
        have hslot := (h1 sender).honest_prover_match hm idD idA idB (Or.inl hp)
        have ⟨_, _, hD, hholds⟩ := (h1 sender).honest_and_valid hm idD idA idB hslot
        dsimp only at hslot hholds
        have hpr (rT : RTable cap κ) : reconstructProver cap κ C s1 sF rT sender idD =
            .committed idA idB (List.ofFn (rT (sender, ⟨idD, hD⟩))) := by
          rcases hslot with hs' | hs' <;> simp [reconstructProver, hm, hp, hs', hD]
        simp only [hp] at hMid
        by_cases hlen : es.length = κ <;> simp only [hlen, ↓reduceIte] at hMid
        · obtain ⟨a, b, ha, hb, hd⟩ := exists_bits_of_bitsAndHolds hholds
          let xorInv : (Fin κ → Bool) → _ := fun v r => v r ^^ (es.getD r.val false && a)
          have hinv : Function.Involutive xorInv := fun v => _root_.funext fun r =>
            (by decide : ∀ p q : Bool, ((p ^^ q) ^^ q) = p) (v r) (es.getD r.val false && a)
          have hReal := fun rT => (hRealDC rT).trans (by
            simp only [hm, hpr rT, hlen, ha, Option.getD_some, ↓reduceIte]
            exact congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_deliverChallenge
              (es := es) (rT' := rT) h1 hm hp hD ha hb hd (fun _ _ => rfl))))
          refine (PMF.bind_map _ _ _).trans (Eq.trans ?_
            ((congrArg (fun m => PMF.bind m _) (hMid.trans ((congrArg (PMF.map _)
              (eval_sampleBits κ)).trans (PMF.map_comp _ _ _)))).trans (PMF.bind_map _ _ _)).symm)
          simp only [Function.comp_def, hReal]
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
  | finishVerify sender idD =>
    have hMid := closeEval_ideal_finishVerify cap κ C sender idD sS sF
    by_cases hv : (1 - sender) ∈ C <;> simp only [hv, ↓reduceIte] at hMid
    · exact hop1_det_inr hMid fun rT => (closeEval_real_finishVerify (C := C) sender idD _ _
        (reconstructBank_sentinel h rT sender)).trans (by
          simp only [hv, ↓reduceIte]
          rfl)
    · have hRealFV1 (rT : RTable cap κ) := by
        simpa only [hv, ↓reduceIte, reconstructReal] using closeEval_real_finishVerify (C := C)
          sender idD (reconstructReal cap κ C (sS, sF) rT).1 (reconstructReal cap κ C (sS, sF) rT).2
          (reconstructBank_sentinel h rT sender)
      cases hvs : sS.simVerifier sender idD with
      | idle | verified _ _ | aborted =>
        simp only [hvs] at hMid
        exact hop1_det_inr hMid fun rT => (hRealFV1 rT).trans (by
          simp only [hvs]
          rfl)
      | challenged idA idB es =>
        simp only [hvs] at hMid
        cases hab : (sS.simHCom.bank sender).aborted with
        | true =>
          simp only [hab, ↓reduceIte] at hMid
          exact hop1_det_inr hMid fun rT => (hRealFV1 rT).trans (by
            simp only [hvs, reconstructBank_aborted_sim h rT sender, hab, ↓reduceIte]
            rfl)
        | false =>
          simp only [hab, Bool.false_eq_true, ↓reduceIte] at hMid
          have hRealFV (rT : RTable cap κ) := by
            simpa only [hvs, reconstructBank_aborted_sim h rT sender, hab, Bool.false_eq_true,
              ↓reduceIte, evalVerifyAux_reconstruct (cap := cap) (κ := κ) (C := C) (sS := sS)
                (sF := sF) rT sender idD idA idB es κ] using hRealFV1 rT
          cases hev : evalVerifyAux (sS.simHCom.bank sender) (cap κ) κ idD idA idB es κ <;>
            simp only [hev] at hMid
          · exact hop1_det_inr hMid fun rT => (hRealFV rT).trans (by
              simp only [hev]
              rfl)
          · by_cases hm : sender ∈ C <;> simp only [hm, ↓reduceIte] at hMid
            · exact hop1_det_inr hMid fun rT => (hRealFV rT).trans (by
                simp only [hev]
                have hP := stepInput_proveAnd_preserves sF sender idA idB idD
                have hD := stepBackdoor_deliverAnd_preserves
                  (sF.stepInput sender (.proveAnd idA idB idD)).2 sender idD
                exact congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_setVerifier_corrupt
                  hm (hD.1.trans hP.1) fun s hne => (hD.2 s hne).trans (hP.2 s hne))))
            · have hpend : sF.andSlots sender idD = .pending idA idB :=
                ((h sender).honest_ver_chal hm hv idD idA idB es hvs).1
              have hF1 : (sF.stepBackdoor (.deliverAnd sender idD)).2 =
                  sF.setAnd sender idD (.verified idA idB) := by
                simp [HComAndState.stepBackdoor, hpend,
                  show (sF.hcom.bank sender).aborted = false from
                    (h sender).aborted_eq.symm.trans hab]
              exact hop1_det_inr hMid fun rT => (hRealFV rT).trans (by
                simp only [hev]
                exact congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_setVerifier_andSlots
                  (hF1 ▸ rfl) fun s _ d => by
                    rw [hF1]
                    rcases eq_or_ne s sender with rfl | es' <;> rcases eq_or_ne d idD with rfl | ed
                    · exact Or.inr ⟨idA, idB, hpend, by simp [HComAndState.setAnd]⟩
                    all_goals exact Or.inl (by simp [HComAndState.setAnd, *]))))
          · by_cases hm : sender ∈ C
            · exact hop1_det_inr hMid fun rT => (hRealFV rT).trans (by
                simp only [hev]
                exact congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_setVerifier_corrupt
                  hm (stepBackdoor_abortAnd_preserves sF sender idD).1
                  (stepBackdoor_abortAnd_preserves sF sender idD).2)))
            · exact (evalVerifyAux_ne_rejected idA es
                ((h sender).honest_aux_lin2_no_true hm idD idB) κ hev).elim

private theorem hop1_subNet_corrupt_write {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    {i : Fin 2} (hi : i ∈ C) (cmd : HComInput) (cmdF : HComAndInput)
    {sS : ComAndSimState} {sF : HComAndState} {p : Prop} [Decidable p]
    (hstep : ∀ b : HCom2State, b.stepInput i cmd =
      (((b.bank i).stepSender cmd).1,
        { bank := Function.update b.bank i ((b.bank i).stepSender cmd).2 }))
    (hFstep : ∀ s ≠ i, ((if p then (sF.stepInput i cmdF).2 else sF).hcom.bank s) = sF.hcom.bank s)
    (hFand : (if p then (sF.stepInput i cmdF).2 else sF).andSlots = sF.andSlots)
    (hMid : Machine.closeEval (((execMachine (fHComAnd cap).toProtocol (comAndSim cap) κ C).handle
        (.inr (.inr (.inr (.inl (i, cmd)))))).run (sS, sF)) =
      let res := sS.simHCom.stepInput i cmd
      PMF.pure (.inr (.inr (.inl res.1)),
        ({ sS with simHCom := res.2 }, if p then (sF.stepInput i cmdF).2 else sF))) :
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C (sS, sF))).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle
            (.inr (.inr (.inr (.inl (i, cmd)))))).run s₁)) =
      (Machine.closeEval
        (((midMachine cap κ C).handle (.inr (.inr (.inr (.inl (i, cmd)))))).run (sS, sF))).bind
        fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁) := by
  refine hop1_det_inr hMid fun rT => ?_
  rw [closeEval_comAndProtocol_subNet, routedPure_inl_of_mem _ _ hi, hstep, hstep,
    show (reconstructReal cap κ C (sS, sF) rT).2.bank i = sS.simHCom.bank i by
      simp [reconstructReal, reconstructBank, hi]]
  exact congrArg PMF.pure (congrArg (Prod.mk _)
    (reconstructReal_corrupt_hcomInput hi _ hFstep hFand))

private theorem hop1_step_subNet {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin 2)}
    (subQ : RoutedNetQ 2 HComInput HCom2Backdoor) {sS : ComAndSimState} {sF : HComAndState}
    (h : SimInv cap κ C (sS, sF)) :
    ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C (sS, sF))).bind
        (fun s₁ => Machine.closeEval
          (((corruptRouter C (comAndProtocol cap κ C)).handle (.inr (.inr (.inr subQ)))).run s₁)) =
      (Machine.closeEval
        (((midMachine cap κ C).handle (.inr (.inr (.inr subQ)))).run (sS, sF))).bind
        (fun y => ((PMF.uniformOfFintype (RTable cap κ)).map (reconstructReal cap κ C y.2)).map
          fun s₁ => (y.1, s₁)) := by
  rcases subQ with ⟨i, cmd⟩ | ⟨sender, bq⟩
  · have hMid := closeEval_ideal_corruptHCom cap κ C i cmd sS sF
    by_cases hi : i ∈ C
    · simp only [hi, not_true_eq_false, ↓reduceIte] at hMid
      cases cmd with
      | commit id b =>
        exact hop1_subNet_corrupt_write hi (.commit id b) (.commit id b) (fun _ => rfl)
          (fun _ hne => by split_ifs <;> simp [HComAndState.stepInput, HCom2State.stepInput, hne])
          (by split_ifs <;> rfl) hMid
      | openLin ids =>
        exact hop1_subNet_corrupt_write hi (.openLin ids) (.openLin ids) (fun _ => rfl)
          (fun _ hne => by split_ifs <;> simp [HComAndState.stepInput, HCom2State.stepInput, hne])
          (by split_ifs <;> rfl) hMid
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
          simp only [↓reduceIte]
          have hop : (reconstructBank cap κ C sS sF rT (1 - i)).opened ids =
              (sS.simHCom.bank (1 - i)).opened ids := by
            dsimp only [reconstructBank]
            by_cases hm : (1 - i) ∈ C
            · simp [hm]
            · simp only [hm, ↓reduceIte]
              split_ifs with hu
              · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((h (1 - i)).openDel_opened ids hd)
                rw [hv, (h (1 - i)).honest_opened_sub hm ids v hu hv]
              · rfl
          rw [hop]
    · simp only [hi, not_false_eq_true, ↓reduceIte] at hMid
      refine hop1_det_inr hMid fun rT => ?_
      rw [closeEval_comAndProtocol_subNet, routedPure_inl_of_notMem _ _ hi]
  · have hMid := closeEval_ideal_hcomBackdoor cap κ C sender bq sS sF
    cases bq with
    | queryCommit id =>
      refine hop1_det_inr hMid fun rT => ?_
      rw [closeEval_comAndProtocol_subNet, routedPure_inr,
        ← reconstructReal_syncSlot (cap := cap) (κ := κ) (C := C) (sS := sS) (sF := sF) (rT := rT)
          sender id]
      dsimp only [reconstructReal, HCom2State.stepBackdoor, HComState.stepBackdoor]
      rw [reconstructBank_bits_isSome_after_syncSlot h id,
        reconstructBank_aborted_sim (simInv_syncSlot h) rT sender,
        Function.update_eq_self, Function.update_eq_self]
    | queryOpen ids =>
      refine hop1_det_inr hMid fun rT => ?_
      rw [closeEval_comAndProtocol_subNet, routedPure_inr,
        ← reconstructReal_syncUserOpen (cap := cap) (κ := κ) (C := C) (sS := sS) (sF := sF)
          (rT := rT) sender ids]
      dsimp only [reconstructReal, HCom2State.stepBackdoor, HComState.stepBackdoor]
      rw [reconstructBank_opened_after_syncUserOpen h ids,
        reconstructBank_aborted_sim (simInv_syncUserOpen h) rT sender,
        Function.update_eq_self, Function.update_eq_self]
    | deliverCommit id =>
      exact hop1_subNet_delivery_branch (by simp) hMid
        (fun _ => reconstructReal_syncSlot sender id) (simInv_syncSlot h)
        (fun b => (b.bits id).isSome)
        (fun b => { b with comDelivered := Function.update b.comDelivered id true })
        (fun _ => rfl) (fun _ => reconstructBank_bits_isSome_after_syncSlot h id)
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ _ hcd => by simp [hcd]) (fun _ _ hod => hod)
    | deliverOpen ids =>
      exact hop1_subNet_delivery_branch (by simp) hMid
        (fun _ => reconstructReal_syncUserOpen sender ids) (simInv_syncUserOpen h)
        (fun b => (b.opened ids).isSome)
        (fun b => { b with openDelivered := Function.update b.openDelivered ids true })
        (fun _ => rfl)
        (fun _ => congrArg Option.isSome (reconstructBank_opened_after_syncUserOpen h ids))
        (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
        (fun _ _ hcd => hcd) (fun _ _ hod => by simp [hod])
    | abort =>
      refine hop1_det_inr hMid fun rT => ?_
      rw [closeEval_comAndProtocol_subNet, routedPure_inr]
      refine congrArg PMF.pure (congrArg (Prod.mk _) (reconstructReal_ext
        (fun s _ => by by_cases es : s = sender <;>
          simp [reconstructReal, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
            HComState.stepBackdoor, es])
        (fun _ _ => rfl) rfl fun s => ?_))
      dsimp only [reconstructReal, HComAndState.stepBackdoor, HCom2State.stepBackdoor,
        HComState.stepBackdoor]
      rcases eq_or_ne s sender with rfl | es
      · simp only [Function.update_self, reconstructBank]
        by_cases hm : s ∈ C <;> simp [hm]
      · simp only [Function.update_of_ne es, reconstructBank]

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
            (.inl none) (by rw [comAndSim_handle_inl]; rfl)) fun rT =>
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
