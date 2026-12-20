/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.MultiHComSim

/-!
# Coupling Kernel, Invariant, and Adaptive Markov Budget for `multiHComProtocol`

This module defines the state-coupling kernel `multiHComKernel` from ideal states
`(s, sF) : MultiHComIdealState n` to real states `(st, hm) : MultiHComRealState n`, the structural
and cross-verifier consistency invariant `MultiHComInv`, and the adaptive Markov potential
`multiHComTotalBudget` targeting the statistical UC realization of `fMultiHCom n cap`.

## Main definitions

* `Cslib.Crypto.Protocols.UC.MaskCoins`, `realMaskBit`, `realBits`,
  `mkRealParty`, `mkRealBank`, `mkRealHm`, `mkRealMultiHCom`, `multiHComKernel`: uniform
  honest-mask coin space and real-state reconstruction kernel.
* `Cslib.Crypto.Protocols.UC.firstHonest`, `equivocating`, `alive`, `kRem`, `slotBudget`,
  `multiHComTotalBudget`: cross-verifier equivocation predicates and adaptive Markov potential.
* `Cslib.Crypto.Protocols.UC.MultiHComInv`: structural, synchronization, and soundness invariant.

## Main results

* `Cslib.Crypto.Protocols.UC.realBits_dataSlot`,
  `Cslib.Crypto.Protocols.UC.realBits_maskSlot`: data-slot and mask-slot evaluation lemmas for
  `realBits`.
* `Cslib.Crypto.Protocols.UC.realBits_isSome_congr_coins`: slot-occupancy invariance of `realBits`
  under changing honest-mask coin tables.
* `Cslib.Crypto.Protocols.UC.pairSubQueryReply_mkRealHm`: query-reply invariance across
  `mkRealHm`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3: simulation-based UC
  security adapted to this library's call-bounded static-corruption port model.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.Probability
open scoped ENNReal

/-! ### Honest-mask coin space and real-state reconstruction (`mkRealMultiHCom`) -/

/-- Product space of all honest consistency-check mask coins. -/
abbrev MaskCoins (n κ c : ℕ) : Type :=
  (Fin n × Fin c × Fin n × Fin (κ + 1)) → Bool

/-- Reconstructed real-world mask bit of honest sender `ck.sender` for round `ck`. -/
@[expose] def realMaskBit {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n) (sF : MultiHComState n)
    (ω : MaskCoins n κ c) (ck : CheckKey n) : Bool :=
  if h : ck.id < c ∧ ck.round < κ + 1 ∧ s.maskCommitted ck = true then
    match s.pub.challenge ck, s.pub.response ck with
    | some ch, some z => z ^^ (ch && ((sF.bank ck.sender).bits ck.id).getD false)
    | _, _ => ω (ck.sender, ⟨ck.id, h.1⟩, ck.challenger, ⟨ck.round, h.2.1⟩)
  else false

/-- Reconstructed real-world pairwise `fHCom2` bit table for honest `sender ∉ C`. -/
@[expose] def realBits {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n) (sF : MultiHComState n)
    (ω : MaskCoins n κ c) (sender : Fin n) (slot : ℕ) : Option Bool :=
  let stride := n * (κ + 1) + 1
  let id := slot / stride
  let rem := slot % stride
  if rem = 0 then
    if s.dataCommitted (sender, id) then (sF.bank sender).bits id else none
  else
    let off := rem - 1
    let kVal := off / (κ + 1)
    let t := off % (κ + 1)
    if hk : kVal < n then
      let ck : CheckKey n := ⟨sender, id, ⟨kVal, hk⟩, t⟩
      if s.maskCommitted ck then some (realMaskBit κ c s sF ω ck) else none
    else none

theorem realBits_isSome_congr_coins {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω₁ ω₂ : MaskCoins n κ c) (sender : Fin n) (slot : ℕ) :
    (realBits κ c s sF ω₁ sender slot).isSome = (realBits κ c s sF ω₂ sender slot).isSome := by
  dsimp only [realBits]
  split_ifs <;> rfl

/-- Evaluate `realBits` on a party data slot `multiHComDataSlot n κ id`. -/
theorem realBits_dataSlot {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n) (sF : MultiHComState n)
    (ω : MaskCoins n κ c) (sender : Fin n) (id : ℕ) :
    realBits κ c s sF ω sender (multiHComDataSlot n κ id) =
      if s.dataCommitted (sender, id) then (sF.bank sender).bits id else none := by
  dsimp only [realBits, multiHComDataSlot]
  rw [Nat.mul_mod_left, Nat.mul_div_left id (Nat.succ_pos _)]
  simp

/-- Evaluate `realBits` on a check mask slot `multiHComMaskSlot κ id k t` (`t < κ + 1`). -/
theorem realBits_maskSlot {n : ℕ} (κ c : ℕ) (s : MultiHComSimState n) (sF : MultiHComState n)
    (ω : MaskCoins n κ c) (sender : Fin n) (id : ℕ) (k : Fin n) {t : ℕ} (ht : t < κ + 1) :
    realBits κ c s sF ω sender (multiHComMaskSlot κ id k t) =
      if s.maskCommitted ⟨sender, id, k, t⟩ then
        some (realMaskBit κ c s sF ω ⟨sender, id, k, t⟩)
      else none := by
  have hklt : k.val * (κ + 1) + t < n * (κ + 1) := by
    have hk : k.val + 1 ≤ n := k.isLt
    calc
      k.val * (κ + 1) + t < k.val * (κ + 1) + (κ + 1) := Nat.add_lt_add_left ht _
      _ = (k.val + 1) * (κ + 1) := by ring
      _ ≤ n * (κ + 1) := Nat.mul_le_mul_right (κ + 1) hk
  have hslot : multiHComMaskSlot κ id k t =
      (1 + k.val * (κ + 1) + t) + (n * (κ + 1) + 1) * id := by
    unfold multiHComMaskSlot
    ring
  have hdiv : multiHComMaskSlot κ id k t / (n * (κ + 1) + 1) = id := by
    rw [hslot, Nat.add_mul_div_left _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (by omega), zero_add]
  have hmod : multiHComMaskSlot κ id k t % (n * (κ + 1) + 1) = 1 + k.val * (κ + 1) + t := by
    rw [hslot, Nat.mul_comm (n * (κ + 1) + 1) id, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]
  have hoff : (1 + k.val * (κ + 1) + t) - 1 = k.val * (κ + 1) + t := by omega
  have hkdiv : (k.val * (κ + 1) + t) / (κ + 1) = k.val := by
    rw [Nat.mul_comm k.val (κ + 1), Nat.mul_add_div (Nat.succ_pos κ), Nat.div_eq_of_lt ht, add_zero]
  have htmod : (k.val * (κ + 1) + t) % (κ + 1) = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  dsimp only [realBits]
  rw [hdiv, hmod, ite_eq_right (by omega), hoff, hkdiv, htmod, dite_eq_left k.isLt]

/-- Reconstruct party `i`'s local state in `multiHComProtocol` from `(s, sF, ω)`. -/
@[expose] def mkRealParty {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω : MaskCoins n κ c) (i : Fin n) : MultiHComPartyState n :=
  if i ∈ C then {}
  else
    { localBit := (sF.bank i).bits
      openReq := fun ids => ((sF.bank i).opened ids).isSome
      dataCommitted := fun id => s.dataCommitted (i, id)
      maskCommitted := fun (id, k, t) => s.maskCommitted ⟨i, id, k, t⟩
      maskBit := fun (id, k, t) => realMaskBit κ c s sF ω ⟨i, id, k, t⟩
      openSent := fun ids => s.openSent (i, ids)
      comDelivered := fun (sender, id) => (sF.bank sender).comDelivered (id, i)
      opened := fun (sender, ids) =>
        if (sF.bank sender).openDelivered (ids, i) then (sF.bank sender).opened ids else none
      aborted := fun sender => (sF.bank sender).aborted }

/-- Reconstruct pairwise `fHCom2` bank `(e, role)` in `multiHComProtocol` from `(s, sF, ω)`. -/
@[expose] def mkRealBank {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω : MaskCoins n κ c) (e : Fin (pairCount n)) (role : Fin 2) :
    HComState :=
  let owner := pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role
  if owner ∈ C then (s.hm e).bank role
  else { (s.hm e).bank role with bits := realBits κ c s sF ω owner }

/-- Reconstruct all pairwise `fHCom2` sessions in `multiHComProtocol` from `(s, sF, ω)`. -/
@[expose] def mkRealHm {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (s : MultiHComSimState n)
    (sF : MultiHComState n) (ω : MaskCoins n κ c) : MultiHComSubState n :=
  fun e => { bank := fun role => mkRealBank κ c C s sF ω e role }

/-- Pairwise queries against `mkRealHm` match `s.hm` identically. -/
theorem pairSubQueryReply_mkRealHm {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (s : MultiHComSimState n) (sF : MultiHComState n) (ω : MaskCoins n κ c)
    {i j : Fin n} (hne : i ≠ j) (x : HComInput) :
    pairSubQueryReply (mkRealHm κ c C s sF ω) i j hne x = pairSubQueryReply s.hm i j hne x := by
  cases x with
  | commit _ _ | openLin _ =>
    dsimp only [pairSubQueryReply, HCom2State.stepInput, HComState.stepSender]
    split_ifs <;> rfl
  | queryCommit _ | queryOpen _ =>
    dsimp only [pairSubQueryReply, mkRealHm, mkRealBank, HCom2State.stepInput,
      HComState.stepReceiver]
    split_ifs <;> rfl

/-- Deterministic projection from `(s, sF, ω)` to a real-world state of `multiHComProtocol`. -/
@[expose] def mkRealMultiHCom {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (ω : MaskCoins n κ c)
    (st : MultiHComIdealState n) : MultiHComRealState n :=
  ({ party := mkRealParty κ c C st.1 st.2 ω, pub := st.1.pub }, mkRealHm κ c C st.1 st.2 ω)

/-- Coupling kernel `μ : MultiHComIdealState n → PMF (MultiHComRealState n)` drawing uniform
honest mask coins `ω`. -/
@[expose] noncomputable def multiHComKernel {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (st : MultiHComIdealState n) : PMF (MultiHComRealState n) :=
  (PMF.uniformOfFintype (MaskCoins n κ c)).map fun ω => mkRealMultiHCom κ c C ω st

/-! ### Equivocation predicates, adaptive Markov potential, and structural invariant -/

/-- Canonical first honest party when `Finset.univ \ C` is nonempty. -/
@[expose] def firstHonest {n : ℕ} (C : Finset (Fin n))
    (hH : (Finset.univ \ C).Nonempty) : Fin n :=
  (Finset.univ \ C).min' hH

/-- Whether corrupt `sender` has committed conflicting bits for `dataSlot id` to two distinct
honest verifiers `j₁, j₂ ∉ C`. -/
@[expose] def equivocating {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (hm : MultiHComSubState n)
    (sender : Fin n) (id : ℕ) : Prop :=
  ∃ j₁ j₂ : Fin n, j₁ ∉ C ∧ j₂ ∉ C ∧ ∃ h₁ : sender ≠ j₁, ∃ h₂ : sender ≠ j₂,
    ∃ b₁ b₂ : Bool,
      pairSubBit hm sender j₁ h₁ (multiHComDataSlot n κ id) = some b₁ ∧
      pairSubBit hm sender j₂ h₂ (multiHComDataSlot n κ id) = some b₂ ∧
      b₁ ≠ b₂

/-- Whether no canonical-challenger round `t < κ + 1` has yet caught `(sender, id)`. -/
@[expose] def alive {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (s : MultiHComSimState n)
    (sender : Fin n) (id : ℕ) : Prop :=
  ∀ hH : (Finset.univ \ C).Nonempty, ∀ t < κ + 1,
    ¬∃ ch : Bool, s.pub.challenge ⟨sender, id, firstHonest C hH, t⟩ = some ch ∧
      ∃ j₁ j₂ : Fin n, j₁ ∉ C ∧ j₂ ∉ C ∧ ∃ h₁ : sender ≠ j₁, ∃ h₂ : sender ≠ j₂,
        ∃ b₁ b₂ r₁ r₂ : Bool,
          pairSubBit s.hm sender j₁ h₁ (multiHComDataSlot n κ id) = some b₁ ∧
          pairSubBit s.hm sender j₂ h₂ (multiHComDataSlot n κ id) = some b₂ ∧
          pairSubBit s.hm sender j₁ h₁ (multiHComMaskSlot κ id (firstHonest C hH) t) = some r₁ ∧
          pairSubBit s.hm sender j₂ h₂ (multiHComMaskSlot κ id (firstHonest C hH) t) = some r₂ ∧
          (r₁ ^^ (ch && b₁)) ≠ (r₂ ^^ (ch && b₂))

/-- Number of unsampled canonical-challenger rounds `t < κ + 1` remaining for `(sender, id)`. -/
@[expose] def kRem {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (s : MultiHComSimState n)
    (sender : Fin n) (id : ℕ) : ℕ :=
  if hH : (Finset.univ \ C).Nonempty then
    ((Finset.range (κ + 1)).filter fun t =>
      (s.pub.challenge ⟨sender, id, firstHonest C hH, t⟩).isNone).card
  else κ + 1

/-- Adaptive Markov potential for one corrupt `(sender, id)` slot. -/
@[expose] noncomputable def slotBudget {n : ℕ} (κ : ℕ) (C : Finset (Fin n))
    (s : MultiHComSimState n) (sender : Fin n) (id : ℕ) : ℝ≥0∞ :=
  open Classical in
  if ¬ alive κ C s sender id then 0
  else if equivocating κ C s.hm sender id then ((2 : ℝ≥0∞)⁻¹) ^ kRem κ C s sender id
  else ((2 : ℝ≥0∞)⁻¹) ^ (κ + 1)

/-- Total adaptive Markov potential over all corrupt slots (`0` when at most one honest party
exists). -/
@[expose] noncomputable def multiHComTotalBudget {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (st : MultiHComIdealState n) : ℝ≥0∞ :=
  if (Finset.univ \ C).card ≤ 1 then 0
  else ∑ sender ∈ C, ∑ id ∈ Finset.range c, slotBudget κ C st.1 sender id

/-- Structural, synchronization, and cross-verifier soundness invariant on `(s, sF)`. -/
structure MultiHComInv {n : ℕ} (κ c : ℕ) (C : Finset (Fin n))
    (s : MultiHComSimState n) (sF : MultiHComState n) : Prop where
  capF : ∀ i, (sF.bank i).cap = c
  capHm : ∀ e role, ((s.hm e).bank role).cap = (n * (κ + 1) + 1) * c
  hmCorruptOpen : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∈ C →
    ∀ slots v, ((s.hm e).bank role).opened slots = some v →
      ((s.hm e).bank role).allCommitted slots = true ∧
        v = xorBits ((s.hm e).bank role).bits slots
  hmComDel : ∀ e role id, ((s.hm e).bank role).comDelivered id = true →
    (((s.hm e).bank role).bits id).isSome = true
  hmOpenDel : ∀ e role ids, ((s.hm e).bank role).openDelivered ids = true →
    (((s.hm e).bank role).opened ids).isSome = true
  idealOpen : ∀ sender ids v, (sF.bank sender).opened ids = some v →
    (sF.bank sender).allCommitted ids = true ∧ v = xorBits (sF.bank sender).bits ids
  idealComDel : ∀ sender r id, (sF.bank sender).comDelivered (id, r) = true →
    ((sF.bank sender).bits id).isSome = true
  idealOpenDel : ∀ sender r ids, (sF.bank sender).openDelivered (ids, r) = true →
    ((sF.bank sender).opened ids).isSome = true
  abortedSync : ∀ sender, s.aborted sender = (sF.bank sender).aborted
  comDelSync : ∀ r sender id, r ∉ C →
    s.comDelivered (r, sender, id) = (sF.bank sender).comDelivered (id, r)
  openDelSync : ∀ r sender ids, r ∉ C →
    s.openDelivered (r, sender, ids) = (sF.bank sender).openDelivered (ids, r)
  dataCom : ∀ sender id, sender ∉ C → s.dataCommitted (sender, id) = true →
    id < c ∧ ((sF.bank sender).bits id).isSome = true
  maskCom : ∀ ck, ck.sender ∉ C → s.maskCommitted ck = true →
    ck.valid κ c = true ∧ s.dataCommitted (ck.sender, ck.id) = true
  respHon : ∀ ck z, ck.sender ∉ C → s.pub.response ck = some z →
    ck.valid κ c = true ∧ (s.pub.challenge ck).isSome = true ∧
      s.dataCommitted (ck.sender, ck.id) = true ∧ s.maskCommitted ck = true
  openSent : ∀ sender ids, sender ∉ C → s.openSent (sender, ids) = true →
    ((sF.bank sender).opened ids).isSome = true ∧
      ids.all (fun id => s.dataCommitted (sender, id)) = true
  honBits : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∉ C →
    ∀ slot, (((s.hm e).bank role).bits slot).isSome =
      (realBits κ c s sF (fun _ => false)
        (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role) slot).isSome
  honOpened : ∀ e role, pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∉ C →
    ∀ slots v, ((s.hm e).bank role).opened slots = some v →
      (∃ ck : CheckKey n, ∃ ch,
        ck.sender = pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role ∧
        ck.valid κ c = true ∧ s.pub.challenge ck = some ch ∧ s.pub.response ck = some v ∧
        slots = multiHComCheckIds κ ck.id ck.challenger ck.round ch) ∨
      (∃ ids, s.openSent (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role, ids) = true ∧
        (sF.bank (pairEmb (pair0 e) (pair1 e) (pair0_ne_pair1 e) role)).opened ids = some v ∧
        slots = ids.map (multiHComDataSlot n κ))
  ackMaskInv : ∀ vk : VerKey n, vk.verifier ∉ C → vk.verifier ≠ vk.check.sender →
    s.pub.pubAckMask vk = true →
      vk.check.valid κ c = true ∧
      ∃ hne : vk.check.sender ≠ vk.verifier,
        (pairSubBit s.hm vk.check.sender vk.verifier hne
          (multiHComDataSlot n κ vk.check.id)).isSome = true ∧
        (pairSubBit s.hm vk.check.sender vk.verifier hne
          (multiHComMaskSlot κ vk.check.id vk.check.challenger vk.check.round)).isSome = true
  verCheckInv : ∀ vk : VerKey n, vk.verifier ∉ C → vk.verifier ≠ vk.check.sender →
    s.pub.pubVer vk = true →
      vk.check.valid κ c = true ∧
      ∃ ch z, s.pub.challenge vk.check = some ch ∧ s.pub.response vk.check = some z ∧
      ∃ hne : vk.check.sender ≠ vk.verifier,
        ((s.hm (findPair vk.check.sender vk.verifier hne)).bank
          (pairRoleOf vk.check.sender vk.verifier)).opened
            (multiHComCheckIds κ vk.check.id vk.check.challenger vk.check.round ch) = some z
  chalAck : ∀ ck : CheckKey n, (s.pub.challenge ck).isSome = true →
    ck.valid κ c = true ∧ allAckMask s.pub ck = true
  corruptBitWitness : ∀ sender ∈ C, ∀ id b, (sF.bank sender).bits id = some b →
    ∃ r₀ ∉ C, ∃ hne : sender ≠ r₀,
      pairSubBit s.hm sender r₀ hne (multiHComDataSlot n κ id) = some b
  corruptComMatch : ∀ sender ∈ C, ∀ id, ∀ r ∉ C,
    (sF.bank sender).comDelivered (id, r) = true →
      id < c ∧ ∃ hne : sender ≠ r,
        (sF.bank sender).bits id = pairSubBit s.hm sender r hne (multiHComDataSlot n κ id)
  noBadEquiv : ∀ sender ∈ C, ∀ id < c,
    equivocating κ C s.hm sender id → alive κ C s sender id → 0 < kRem κ C s sender id

end Cslib.Crypto.Protocols.UC
