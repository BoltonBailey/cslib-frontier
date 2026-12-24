/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWSimKernel
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWMultiParty.AuthGMWRealStepEval
import CslibFrontier.Crypto.Protocols.UC.MachineCloseness
import CslibFrontier.Tactic.PMFSwap

/-!
# Adaptive Markov Potential, Simulation Invariant, and Step Combinators for `authGMWProtocol`

Defines the adaptive Markov potential `totalBudget` (combining per-slot cross-functionality sync
soundness `syncBudget` and per-wire global sacrificing soundness `sacBudget`), the modular
simulation invariant `Inv` for nonempty honest set `hH : (Finset.univ \ C).Nonempty`, the initial
invariant and budget bound `Inv.init` and `totalBudget_init_le`, the single-step discharge
predicate `StepOK`, and reusable coupling/halving step combinators (`step_det`, `step_unif_xor`,
`step_absorb`, `kernel_reveal_xor_eq`, `closeTo_unifBool_halve`, and outer-network wrappers).

## Main definitions

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.syncBudget`, `sacBudget`, `totalBudget`: adaptive Markov
  soundness potentials for `authGMWProtocol`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.Inv`: modular simulation invariant on `(s, sF)`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.StepOK`: single-activation closeness obligation matching
  `Machine.closeTo_eval_run_of_kernel`.

## Main results

* `Cslib.Crypto.Protocols.UC.AuthGMWSim.totalBudget_init_le`: initial potential bound
  `c * (C.card * (n - C.card) * (κ + 5)) * (2⁻¹) ^ (κ + 1)`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.Inv.init`: initial ideal state satisfies `Inv`.
* `Cslib.Crypto.Protocols.UC.AuthGMWSim.closeTo_unifBool_halve`: shared adaptive Markov halving
  lemma for `syncChallenge` and pivot `sacOpenCoin`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.3.
-/

public section

namespace Cslib.Crypto.Protocols.UC.AuthGMWSim

open Cslib.Probability
open scoped ENNReal

/-! ### Adaptive Markov soundness potentials -/

section Budget

variable {n : ℕ}

/-- Whether `sender` has committed conflicting data bits in `fMultiHCom` and pairwise `fHComMul`
toward `verifier` for `(k, w)`. -/
@[expose] def syncEquiv (κ : ℕ) (s : AuthGMWSimState n) (sender verifier : Fin n)
    (k : AuthGMWSyncKind) (w : ℕ) : Prop :=
  ∃ hne : sender ≠ verifier, ∃ bM bP : Bool,
    (s.mh.bank sender).bits (mpGMWMultiSlot n κ w (k.multiSlot verifier)) = some bM ∧
    pairBit s.hm sender verifier hne (mpGMWPairSlot κ w k.pairSlot) = some bP ∧
    bM ≠ bP

/-- Whether no sampled sync round `t < κ + 1` has yet exposed an inconsistency on
`(sender, verifier, k, w)`. -/
@[expose] def syncAlive (κ : ℕ) (s : AuthGMWSimState n) (sender verifier : Fin n)
    (k : AuthGMWSyncKind) (w : ℕ) : Prop :=
  ∀ t < κ + 1, ¬ ∃ ch : Bool,
    s.st.pub.syncChallenge ⟨sender, verifier, k, w, t⟩ = some ch ∧
    ∃ hne : sender ≠ verifier, ∃ bM bP rM rP : Bool,
      (s.mh.bank sender).bits (mpGMWMultiSlot n κ w (k.multiSlot verifier)) = some bM ∧
      pairBit s.hm sender verifier hne (mpGMWPairSlot κ w k.pairSlot) = some bP ∧
      (s.mh.bank sender).bits (mpGMWMultiSlot n κ w (.mask verifier k t)) = some rM ∧
      pairBit s.hm sender verifier hne (mpGMWPairSlot κ w (.mask k t)) = some rP ∧
      (rM ^^ (ch && bM)) ≠ (rP ^^ (ch && bP))

/-- Number of unsampled sync rounds `t < κ + 1` remaining for `(sender, verifier, k, w)`. -/
@[expose] def syncRem (κ : ℕ) (s : AuthGMWSimState n) (sender verifier : Fin n)
    (k : AuthGMWSyncKind) (w : ℕ) : ℕ :=
  ((Finset.range (κ + 1)).filter fun t =>
    (s.st.pub.syncChallenge ⟨sender, verifier, k, w, t⟩).isNone).card

/-- Adaptive Markov potential for one corrupt-to-honest sync target `(sender, verifier, k, w)`. -/
@[expose] noncomputable def syncSlotBudget (κ : ℕ) (s : AuthGMWSimState n)
    (sender verifier : Fin n) (k : AuthGMWSyncKind) (w : ℕ) : ℝ≥0∞ :=
  open Classical in
  if ¬ syncAlive κ s sender verifier k w then 0
  else if syncEquiv κ s sender verifier k w then
    ((2 : ℝ≥0∞)⁻¹) ^ syncRem κ s sender verifier k w
  else ((2 : ℝ≥0∞)⁻¹) ^ (κ + 1)

/-- Total cross-functionality sync potential over `C × (univ \ C) × range c × Fin (κ + 4)`. -/
@[expose] noncomputable def syncBudget (κ c : ℕ) (C : Finset (Fin n))
    (s : AuthGMWSimState n) : ℝ≥0∞ :=
  ∑ sender ∈ C, ∑ verifier ∈ Finset.univ \ C, ∑ w ∈ Finset.range c, ∑ ki : Fin (κ + 4),
    syncSlotBudget κ s sender verifier (decodeSyncKind ki.val) w

/-- Reconstructed global sacrifice challenge `e_t` for `(w, t)` once all coin shares are fixed. -/
@[expose] def sacCoinSum (κ : ℕ) (h₀ : Fin n) (s : AuthGMWSimState n) (w t : ℕ) : Bool :=
  (s.st.party h₀).sacCoinBit (w, t) ^^
    xorPeers h₀ fun k => mhBit s.mh k (mpGMWMultiSlot n κ w (.sacCoin t))

/-- Whether all commitments and corrupt-honest `ab`/`ba` shares determining `sacDeltaZ` on AND wire
`w` are already committed (hence immutable under write-once transitions). -/
@[expose] def sacReady (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (w : ℕ) : Prop :=
  ∃ w₁ w₂, (s.st.party h₀).wireCmd w = some (.gate (.and w₁ w₂)) ∧
    (∀ k ∈ C,
      ((s.mh.bank k).bits (mpGMWMultiSlot n κ w₁ .share)).isSome = true ∧
      ((s.mh.bank k).bits (mpGMWMultiSlot n κ w₂ .share)).isSome = true ∧
      ((s.mh.bank k).bits (mpGMWMultiSlot n κ w .share)).isSome = true) ∧
    (∀ h ∉ C, ∀ k ∈ C, ∀ hne : k ≠ h,
      ((s.hm (findPair k h hne)).mulSlots (mpGMWMulId κ w .ab)).shares.isSome = true ∧
      ((s.hm (findPair k h hne)).mulSlots (mpGMWMulId κ w .ba)).shares.isSome = true)

/-- Whether all commitments and corrupt-honest shares determining `sacDeltaZ`, `sacDeltaC`, and
every peer's `sacCoin t` on round `(w, t)` are already committed. -/
@[expose] def sacRoundLocked (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (w t : ℕ) : Prop :=
  sacReady κ C h₀ s w ∧
    (∀ k, k ≠ h₀ → ((s.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacCoin t))).isSome = true) ∧
    (∀ k ∈ C,
      ((s.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacMask t))).isSome = true ∧
      ((s.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacProd t))).isSome = true) ∧
    (∀ h ∉ C, ∀ k ∈ C, ∀ hne : k ≠ h,
      ((s.hm (findPair k h hne)).mulSlots (mpGMWMulId κ w (.sacAY t))).shares.isSome = true ∧
      ((s.hm (findPair k h hne)).mulSlots (mpGMWMulId κ w (.sacYA t))).shares.isSome = true)

/-- Whether AND wire `w` has a locked nonzero multiplicative error `sacDeltaZ = true`. -/
@[expose] def sacEquiv (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (w : ℕ) : Prop :=
  sacReady κ C h₀ s w ∧
    ∃ w₁ w₂, (s.st.party h₀).wireCmd w = some (.gate (.and w₁ w₂)) ∧
      sacDeltaZ κ C s.mh s.hm w w₁ w₂ = true

/-- Whether every pivot-opened sacrifice round `t < κ + 1` on wire `w` satisfies
`Δc_t ^^ (e_t && Δz) = false`. -/
@[expose] def sacAlive (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (s : AuthGMWSimState n)
    (w : ℕ) : Prop :=
  ∀ t < κ + 1, (s.st.party h₀).sacCoinOpened (w, t) = true →
    ∀ w₁ w₂, (s.st.party h₀).wireCmd w = some (.gate (.and w₁ w₂)) →
      (sacDeltaC κ C s.mh s.hm w w₂ t ^^
        (sacCoinSum κ h₀ s w t && sacDeltaZ κ C s.mh s.hm w w₁ w₂)) = false

/-- Number of sacrifice rounds `t < κ + 1` on wire `w` whose pivot coin is not yet opened. -/
@[expose] def sacRem (κ : ℕ) (h₀ : Fin n) (s : AuthGMWSimState n) (w : ℕ) : ℕ :=
  ((Finset.range (κ + 1)).filter fun t => !(s.st.party h₀).sacCoinOpened (w, t)).card

/-- Adaptive Markov potential for one wire `w`'s global sacrificing check. -/
@[expose] noncomputable def sacSlotBudget (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) (w : ℕ) : ℝ≥0∞ :=
  open Classical in
  if ¬ sacAlive κ C h₀ s w then 0
  else if sacEquiv κ C h₀ s w then ((2 : ℝ≥0∞)⁻¹) ^ sacRem κ h₀ s w
  else ((2 : ℝ≥0∞)⁻¹) ^ (κ + 1)

/-- Total sacrificing-check potential (`0` when `C = ∅`). -/
@[expose] noncomputable def sacBudget (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) : ℝ≥0∞ :=
  if C = ∅ then 0 else ∑ w ∈ Finset.range c, sacSlotBudget κ C h₀ s w

/-- Combined adaptive Markov soundness potential on an ideal state `(s, sF)`. -/
@[expose] noncomputable def totalBudget (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (st : IdealState n) : ℝ≥0∞ :=
  syncBudget κ c C st.1 + sacBudget κ c C h₀ st.1

/-- `totalBudget` on the initial state is at most
`c * (C.card * (n - C.card) * (κ + 5)) * (2⁻¹) ^ (κ + 1)` (exact `0` when `C = ∅`). -/
theorem totalBudget_init_le (κ c : ℕ) (C : Finset (Fin n))
    (hH : (Finset.univ \ C).Nonempty) (sF : AuthGMWState n) :
    totalBudget κ c C (pivot C hH) (initState n κ c C, sF) ≤
      (c : ℝ≥0∞) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹) ^ (κ + 1) := by
  let s0 := initState n κ c C
  let h₀ := pivot C hH
  let q : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ (κ + 1)
  have hcardH : (Finset.univ \ C).card = n - C.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ C), Finset.card_univ, Fintype.card_fin]
  have hsync : syncBudget κ c C s0 ≤
      ((c * (C.card * (n - C.card) * (κ + 4)) : ℕ) : ℝ≥0∞) * q := by
    have hslot : ∀ sd v k w, syncSlotBudget κ s0 sd v k w ≤ q := fun sd v k w => by
      have hne : ¬ syncEquiv κ s0 sd v k w := by
        rintro ⟨_, _, _, hm, _⟩
        simp [s0, initState, MultiHComState.init] at hm
      dsimp only [syncSlotBudget]
      split_ifs <;> simp [q]
    calc syncBudget κ c C s0
        ≤ ∑ _sd ∈ C, ∑ _v ∈ Finset.univ \ C, ∑ _w ∈ Finset.range c, ∑ _ki : Fin (κ + 4), q :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => hslot _ _ _ _
      _ = ((c * (C.card * (n - C.card) * (κ + 4)) : ℕ) : ℝ≥0∞) * q := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
            hcardH, nsmul_eq_mul, Nat.cast_mul]
          ring
  have hsac : sacBudget κ c C h₀ s0 ≤ ((c * (C.card * (n - C.card)) : ℕ) : ℝ≥0∞) * q := by
    dsimp only [sacBudget]
    by_cases hC : C = ∅
    · simp [hC]
    · rw [ite_eq_right hC]
      have hCpos : 1 ≤ C.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hC)
      have hHpos : 1 ≤ n - C.card := hcardH ▸ Finset.card_pos.mpr hH
      have h1 : c ≤ c * (C.card * (n - C.card)) :=
        Nat.le_mul_of_pos_right c (Nat.mul_pos hCpos hHpos)
      have hslot : ∀ w, sacSlotBudget κ C h₀ s0 w ≤ q := fun w => by
        have hne : ¬ sacEquiv κ C h₀ s0 w := by
          rintro ⟨_, _, _, hw, _⟩
          simp [s0, initState] at hw
        dsimp only [sacSlotBudget]
        split_ifs <;> simp [q]
      calc ∑ w ∈ Finset.range c, sacSlotBudget κ C h₀ s0 w
          ≤ ∑ _w ∈ Finset.range c, q := Finset.sum_le_sum fun w _ => hslot w
        _ = (c : ℝ≥0∞) * q := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((c * (C.card * (n - C.card)) : ℕ) : ℝ≥0∞) * q :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h1) zero_le
  calc totalBudget κ c C h₀ (s0, sF)
      ≤ ((c * (C.card * (n - C.card) * (κ + 4)) : ℕ) : ℝ≥0∞) * q +
          ((c * (C.card * (n - C.card)) : ℕ) : ℝ≥0∞) * q := add_le_add hsync hsac
    _ = (c : ℝ≥0∞) * ((C.card * (n - C.card) * (κ + 5) : ℕ) : ℝ≥0∞) * q := by
        rw [← add_mul, ← Nat.cast_add]
        have hnat : c * (C.card * (n - C.card) * (κ + 4)) + c * (C.card * (n - C.card)) =
            c * (C.card * (n - C.card) * (κ + 5)) := by ring
        rw [hnat, Nat.cast_mul]

end Budget

/-! ### Honest-party occupancy and expected-value tables -/

section Occ

variable {n : ℕ}

/-- Whether an optional wire command is an `.and` gate. -/
@[expose] def isAndCmd : Option (AuthGMWWireOp n) → Bool
  | some (.gate (.and _ _)) => true
  | _ => false

/-- Exact `fMultiHCom` slot-occupancy predicate for honest party `i`. -/
@[expose] def honMHOcc (i : Fin n) (p : AuthGMWPartyState n) (w : ℕ) :
    AuthGMWMultiSlot n → Bool
  | .share => p.shareCommitted w
  | .locAnd => p.started w && isAndCmd (p.wireCmd w)
  | .cross j => decide (i ≠ j) && p.shareCommitted w && isAndCmd (p.wireCmd w)
  | .sacMask t => p.sacStarted (w, t)
  | .sacProd t => p.sacProdCommitted (w, t)
  | .sacCoin t => p.sacCoinCommitted (w, t)
  | .mask v k r => p.syncMaskCommitted ⟨i, v, k, w, r⟩

/-- Exact pairwise `fHComMul` nonzero slot-occupancy predicate for honest party `i` at `role`. -/
@[expose] def honPairOcc (κ : ℕ) (i peer : Fin n) (p : AuthGMWPartyState n)
    (hs : HComMulState) (role : Fin 2) (w : ℕ) : AuthGMWPairSlot → Bool
  | .share => p.shareCommitted w
  | .locAnd => p.started w && isAndCmd (p.wireCmd w)
  | .cross => p.shareCommitted w && isAndCmd (p.wireCmd w)
  | .sacMask t => p.sacStarted (w, t)
  | .mask k r => p.syncMaskCommitted ⟨i, peer, k, w, r⟩
  | .inShare => (hs.mulSlots (mpGMWMulId κ w .input)).outCommitted role
  | .mulAB => (hs.mulSlots (mpGMWMulId κ w .ab)).outCommitted role
  | .mulBA => (hs.mulSlots (mpGMWMulId κ w .ba)).outCommitted role
  | .pad r => (hs.mulSlots (mpGMWMulId κ w (.pad r))).outCommitted role
  | .sacMulAY t => (hs.mulSlots (mpGMWMulId κ w (.sacAY t))).outCommitted role
  | .sacMulYA t => (hs.mulSlots (mpGMWMulId κ w (.sacYA t))).outCommitted role

/-- Exact `MulSlot.req role` table for honest party `i` at `role` facing `peer`. -/
@[expose] def honMulReq (κ : ℕ) (i peer : Fin n) (role : Fin 2) (p : AuthGMWPartyState n)
    (w : ℕ) : AuthGMWMulId → Option MulSpec
  | .input =>
    if p.started w && (decide (p.wireCmd w = some (.input i)) ||
        decide (p.wireCmd w = some (.input peer))) then
      some (mpGMWSpecIn κ w)
    else none
  | .ab =>
    if p.started w then
      match p.wireCmd w with
      | some (.gate (.and w₁ w₂)) => some (mpGMWSpecAB κ w w₁ w₂)
      | _ => none
    else none
  | .ba =>
    if p.started w then
      match p.wireCmd w with
      | some (.gate (.and w₁ w₂)) => some (mpGMWSpecBA κ w w₁ w₂)
      | _ => none
    else none
  | .pad rRole =>
    if p.openStarted (w, if rRole = role then i else peer) then some (mpGMWSpecPad κ w rRole)
    else none
  | .sacAY t =>
    if p.sacStarted (w, t) then
      match p.wireCmd w with
      | some (.gate (.and _ w₂)) => some (mpGMWSpecSacAY κ w w₂ t)
      | _ => none
    else none
  | .sacYA t =>
    if p.sacStarted (w, t) then
      match p.wireCmd w with
      | some (.gate (.and _ w₂)) => some (mpGMWSpecSacYA κ w w₂ t)
      | _ => none
    else none

/-- Every `MulSpec` returned by `honMulReq` writes both outputs to `mulIdOutSlot mid`. -/
theorem honMulReq_outSlot {κ : ℕ} {i peer : Fin n} {role : Fin 2} {p : AuthGMWPartyState n}
    {w : ℕ} {mid : AuthGMWMulId} {sp : MulSpec}
    (h : honMulReq κ i peer role p w mid = some sp) :
    sp.idU = mpGMWPairSlot κ w (mulIdOutSlot mid) ∧
      sp.idV = mpGMWPairSlot κ w (mulIdOutSlot mid) := by
  cases mid with
  | input =>
    dsimp only [honMulReq] at h
    split_ifs at h
    cases h
    exact ⟨rfl, rfl⟩
  | pad rRole =>
    dsimp only [honMulReq] at h
    by_cases ho : p.openStarted (w, if rRole = role then i else peer) = true
    · rw [ite_eq_left ho] at h
      cases h
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right ho] at h
      cases h
  | ab | ba | sacAY _ | sacYA _ =>
    dsimp only [honMulReq] at h
    split_ifs at h
    split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · cases h

/-- `honPairOcc` on `mulIdOutSlot mid` is `outCommitted role` of `mpGMWMulId κ w mid`. -/
theorem honPairOcc_mulOut (κ : ℕ) (i peer : Fin n) (p : AuthGMWPartyState n)
    (hs : HComMulState) (role : Fin 2) (w : ℕ) (mid : AuthGMWMulId) :
    honPairOcc κ i peer p hs role w (mulIdOutSlot mid) =
      (hs.mulSlots (mpGMWMulId κ w mid)).outCommitted role := by
  cases mid <;> rfl

/-- Expected `fMultiHCom` bit of a non-pivot honest party `i`. -/
@[expose] def honMHVal (i : Fin n) (p : AuthGMWPartyState n) (w : ℕ) :
    AuthGMWMultiSlot n → Bool
  | .share => p.share w
  | .locAnd => p.locAnd w
  | .cross j => p.crossShare (w, j)
  | .sacMask t => p.sacMask (w, t)
  | .sacProd t => p.sacProd (w, t)
  | .sacCoin t => p.sacCoinBit (w, t)
  | .mask v k r => p.syncMaskBit ⟨i, v, k, w, r⟩

/-- Expected directly committed pairwise `fHComMul` bit of a non-pivot honest party `i`
(`none` on multiplication-output slots, which are governed by `HMSound.outComSound`). -/
@[expose] def honPairDirectVal (i peer : Fin n) (p : AuthGMWPartyState n) (w : ℕ) :
    AuthGMWPairSlot → Option Bool
  | .share => some (p.share w)
  | .locAnd => some (p.locAnd w)
  | .cross => some (p.crossShare (w, peer))
  | .sacMask t => some (p.sacMask (w, t))
  | .mask k r => some (p.syncMaskBit ⟨i, peer, k, w, r⟩)
  | _ => none

/-- `honPairDirectVal` is `none` on every multiplication-output slot. -/
theorem honPairDirectVal_mulOut (i peer : Fin n) (p : AuthGMWPartyState n) (w : ℕ)
    (mid : AuthGMWMulId) : honPairDirectVal i peer p w (mulIdOutSlot mid) = none := by
  cases mid <;> rfl

end Occ

/-! ### Modular simulation invariant `Inv` -/

/-- Well-formedness and synchronization between `s.st` and the ideal `fAuthGMW` state `sF`. -/
structure IdealWF {n : ℕ} (c : ℕ) (C : Finset (Fin n))
    (s : AuthGMWSimState n) (sF : AuthGMWState n) : Prop where
  capF : sF.cap = c
  cmdInBounds : ∀ w i op, sF.wireCmd w i = some op → op.inBounds c = true
  cmdInputVal : ∀ w i, sF.wireCmd w i = some (.input i) → (sF.inputVal w i).isSome = true
  cmdNoneInputNone : ∀ w i, sF.wireCmd w i = none → sF.inputVal w i = none
  openedWire : ∀ w i, sF.opened w i = true → (sF.wires w).isSome = true
  corruptCmdNone : ∀ w, ∀ j ∈ C, (sF.wires w).isNone = true → sF.wireCmd w j = none
  readyEq : ∀ i ∉ C, ∀ w, (s.st.party i).ready w = (sF.wires w).isSome
  abortedEq : ∀ i ∉ C, (s.st.party i).aborted = sF.aborted
  openedEq : ∀ i ∉ C, ∀ w, ((s.st.party i).opened w).isSome = sF.opened w i
  wireCmdStarted : ∀ i ∉ C, ∀ w, (s.st.party i).started w = true →
    (s.st.party i).wireCmd w = sF.wireCmd w i ∧ ((s.st.party i).wireCmd w).isSome = true
  wireCmdNotStarted : ∀ i ∉ C, ∀ w, (s.st.party i).started w = false →
    (s.st.party i).wireCmd w = none
  openStartedVote : ∀ i ∉ C, ∀ w r, (s.st.party i).openStarted (w, r) = true →
    sF.openVote w r i = true
  openReadyStarted : ∀ i ∉ C, ∀ w r,
    s.st.pub.openReady (i, w, r) = (s.st.party i).openStarted (w, r)

/-- Structural soundness of the shadow `fMultiHCom n` state (exact openings for all `k ≠ h₀`). -/
structure MHSound {n : ℕ} (κ c : ℕ) (h₀ : Fin n) (mh : MultiHComState n) : Prop where
  cap : ∀ k, (mh.bank k).cap = mpGMWMultiStride n κ * c
  comDel : ∀ k r id, (mh.bank k).comDelivered (id, r) = true → ((mh.bank k).bits id).isSome = true
  openSound : ∀ k, k ≠ h₀ → ∀ ids v, (mh.bank k).opened ids = some v →
    (mh.bank k).allCommitted ids = true ∧ v = xorBits (mh.bank k).bits ids

/-- Structural soundness of the shadow pairwise `fHComMul` states. -/
structure HMSound {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n) (hm : PairMap n) : Prop where
  corrupt : ∀ e, (hm e).corrupt = edgeCorrupt C e
  cap : ∀ e r, ((hm e).hcomAnd.hcom.bank r).cap = 1 + mpGMWPairStride κ * c
  comDel : ∀ e r id, ((hm e).hcomAnd.hcom.bank r).comDelivered id = true →
    (((hm e).hcomAnd.hcom.bank r).bits id).isSome = true
  openSound : ∀ e r, edgeParty e r ≠ h₀ → ∀ ids v,
    ((hm e).hcomAnd.hcom.bank r).opened ids = some v →
      ((hm e).hcomAnd.hcom.bank r).allCommitted ids = true ∧
        v = xorBits ((hm e).hcomAnd.hcom.bank r).bits ids
  sharesSound : ∀ e mId uv, ((hm e).mulSlots mId).shares = some uv →
    ∃ sp a b, ((hm e).mulSlots mId).req 0 = some sp ∧ ((hm e).mulSlots mId).req 1 = some sp ∧
      ((hm e).hcomAnd.hcom.bank 0).bits sp.idA = some a ∧
      ((hm e).hcomAnd.hcom.bank 1).bits sp.idB = some b ∧
      ((edgeParty e 0 ≠ h₀ ∧ edgeParty e 1 ≠ h₀) → (uv.1 ^^ uv.2) = (a && b))
  outComShares : ∀ e mId r, ((hm e).mulSlots mId).outCommitted r = true →
    ((hm e).mulSlots mId).shares.isSome = true
  outComSound : ∀ e mId r, ((hm e).mulSlots mId).outCommitted r = true →
    ∀ sp uv, ((hm e).mulSlots mId).req 0 = some sp → ((hm e).mulSlots mId).shares = some uv →
      ((hm e).hcomAnd.hcom.bank r).bits (if r = 0 then sp.idU else sp.idV) = some (roleShare r uv)
  delivSound : ∀ e mId r, ((hm e).mulSlots mId).delivered r = true →
    ∃ sp uv, ((hm e).mulSlots mId).req 0 = some sp ∧ ((hm e).mulSlots mId).shares = some uv ∧
      ((hm e).hcomAnd.hcom.bank 0).bits sp.idU = some uv.1 ∧
      ((hm e).hcomAnd.hcom.bank 1).bits sp.idV = some uv.2

/-- Local control-flag lifecycle invariant for an honest party `i`. -/
structure PartyWF {n : ℕ} (κ c : ℕ) (i : Fin n) (p : AuthGMWPartyState n) : Prop where
  startedLt : ∀ w, p.started w = true → w < c
  startedDeps : ∀ w op, p.started w = true → p.wireCmd w = some op →
    ∀ u ∈ op.deps, p.ready u = true
  shareComStarted : ∀ w, p.shareCommitted w = true → p.started w = true
  readyShareCom : ∀ w, p.ready w = true → p.shareCommitted w = true
  readySacVer : ∀ w w₁ w₂, p.ready w = true → p.wireCmd w = some (.gate (.and w₁ w₂)) →
    ∀ t < κ + 1, p.sacVerified (w, t) = true
  sacStartedWF : ∀ w t, p.sacStarted (w, t) = true →
    p.started w = true ∧ t < κ + 1 ∧ ∃ w₁ w₂, p.wireCmd w = some (.gate (.and w₁ w₂))
  sacProdWF : ∀ w t, p.sacProdCommitted (w, t) = true → p.sacStarted (w, t) = true
  sacCoinComWF : ∀ w t, p.sacCoinCommitted (w, t) = true →
    p.shareCommitted w = true ∧ p.sacProdCommitted (w, t) = true
  sacCoinOpenWF : ∀ w t, p.sacCoinOpened (w, t) = true → p.sacCoinCommitted (w, t) = true
  sacDOpenWF : ∀ w t, p.sacDOpened (w, t) = true → p.sacCoinOpened (w, t) = true
  sacVOpenWF : ∀ w t, p.sacVOpened (w, t) = true → p.sacDOpened (w, t) = true
  sacVerWF : ∀ w t, p.sacVerified (w, t) = true → p.sacVOpened (w, t) = true
  syncMaskWF : ∀ sk, p.syncMaskCommitted sk = true →
    sk.sender = i ∧ sk.valid κ c = true ∧ authGMWSyncSlotReady p sk.wire sk.kind = true
  openStartedWF : ∀ w r, p.openStarted (w, r) = true → p.ready w = true
  openSentWF : ∀ w r, p.openSent (w, r) = true → p.openStarted (w, r) = true ∧ i ≠ r

/-- Exact slot-occupancy, `reqMul`, multiplication-delivery, and `mpGMWPairLinOpen` invariants for
all honest parties. -/
structure HonestOcc {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) : Prop where
  mhOcc : ∀ i ∉ C, ∀ w sl, sl.inBounds κ →
    ((s.mh.bank i).bits (mpGMWMultiSlot n κ w sl)).isSome = honMHOcc i (s.st.party i) w sl
  pairZeroOcc : ∀ e r, edgeParty e r ∉ C →
    (((s.hm e).hcomAnd.hcom.bank r).bits mpGMWPairZero).isSome =
      (s.st.party (edgeParty e r)).zeroCommitted
  pairOcc : ∀ e r, edgeParty e r ∉ C → ∀ w sl, sl.inBounds κ →
    (((s.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl)).isSome =
      honPairOcc κ (edgeParty e r) (edgeParty e (1 - r))
        (s.st.party (edgeParty e r)) (s.hm e) r w sl
  mulReq : ∀ e r, edgeParty e r ∉ C → ∀ w mid, mid.inBounds κ →
    ((s.hm e).mulSlots (mpGMWMulId κ w mid)).req r =
      honMulReq κ (edgeParty e r) (edgeParty e (1 - r)) r (s.st.party (edgeParty e r)) w mid
  inOwnerDeliv : ∀ i ∉ C, ∀ w, (s.st.party i).shareCommitted w = true →
    (s.st.party i).wireCmd w = some (.input i) → ∀ j (hne : i ≠ j),
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .input)).delivered
        (pairRoleOf i j) = true
  inOtherDeliv : ∀ i ∉ C, ∀ w owner, (s.st.party i).shareCommitted w = true →
    (s.st.party i).wireCmd w = some (.input owner) → ∀ hne : i ≠ owner,
      ((s.hm (findPair i owner hne)).mulSlots (mpGMWMulId κ w .input)).delivered
        (pairRoleOf i owner) = true
  andDeliv : ∀ i ∉ C, ∀ w w₁ w₂, (s.st.party i).shareCommitted w = true →
    (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)) → ∀ j (hne : i ≠ j),
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .ab)).delivered (pairRoleOf i j) = true ∧
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w .ba)).delivered (pairRoleOf i j) = true
  sacProdDeliv : ∀ i ∉ C, ∀ w t, (s.st.party i).sacProdCommitted (w, t) = true →
    ∀ j (hne : i ≠ j),
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w (.sacAY t))).delivered
        (pairRoleOf i j) = true ∧
      ((s.hm (findPair i j hne)).mulSlots (mpGMWMulId κ w (.sacYA t))).delivered
        (pairRoleOf i j) = true
  openSentDeliv : ∀ i ∉ C, ∀ w r (hne : i ≠ r), (s.st.party i).openSent (w, r) = true →
    ((s.hm (findPair i r hne)).mulSlots (mpGMWMulId κ w (.pad (pairRoleOf r i)))).delivered
      (pairRoleOf i r) = true
  linOpenInv : ∀ e r, edgeParty e r ∉ C → ∀ w rRole d,
    ((s.hm e).hcomAnd.hcom.bank r).opened (mpGMWPairLinOpen κ w rRole) = some d →
      rRole = 1 - r ∧ (s.st.party (edgeParty e r)).openSent (w, edgeParty e (1 - r)) = true ∧
        (edgeParty e r = h₀ → edgeParty e (1 - r) ∉ C → d = s.pivotOpenD (w, edgeParty e (1 - r)))
  respHon : ∀ sk z, sk.sender ∉ C → s.st.pub.syncResponse sk = some z →
    (s.st.pub.syncChallenge sk).isSome = true ∧
      (s.st.party sk.sender).syncMaskCommitted sk = true

/-- Exact committed-bit and share-formula invariants for non-pivot honest parties (plus honest
`mpGMWPairZero = some false` for all honest parties). -/
structure NonPivotBits {n : ℕ} (κ : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) : Prop where
  mhVal : ∀ i ∉ C, i ≠ h₀ → ∀ w sl, sl.inBounds κ →
    ((s.mh.bank i).bits (mpGMWMultiSlot n κ w sl)).isSome = true →
      (s.mh.bank i).bits (mpGMWMultiSlot n κ w sl) = some (honMHVal i (s.st.party i) w sl)
  pairZeroVal : ∀ e r, edgeParty e r ∉ C →
    (s.st.party (edgeParty e r)).zeroCommitted = true →
      ((s.hm e).hcomAnd.hcom.bank r).bits mpGMWPairZero = some false
  pairVal : ∀ e r, edgeParty e r ∉ C → edgeParty e r ≠ h₀ → ∀ w sl, sl.inBounds κ → ∀ b,
    honPairDirectVal (edgeParty e r) (edgeParty e (1 - r)) (s.st.party (edgeParty e r)) w sl =
      some b →
    (((s.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl)).isSome = true →
      ((s.hm e).hcomAnd.hcom.bank r).bits (mpGMWPairSlot κ w sl) = some b
  inOwnerShare : ∀ i ∉ C, i ≠ h₀ → ∀ w, (s.st.party i).shareCommitted w = true →
    (s.st.party i).wireCmd w = some (.input i) →
      (s.st.party i).share w = xorPeers i fun j =>
        if h : i ≠ j then pairMulShare s.hm i j h (mpGMWMulId κ w .input) else false
  locAndEq : ∀ i ∉ C, i ≠ h₀ → ∀ w w₁ w₂, (s.st.party i).started w = true →
    (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)) →
      (s.st.party i).locAnd w = ((s.st.party i).share w₁ && (s.st.party i).share w₂)
  andShare : ∀ i ∉ C, i ≠ h₀ → ∀ w w₁ w₂, (s.st.party i).shareCommitted w = true →
    (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)) →
      (s.st.party i).share w = (((s.st.party i).share w₁ && (s.st.party i).share w₂) ^^
        xorPeers i fun j =>
          if h : i ≠ j then
            pairMulShare s.hm i j h (mpGMWMulId κ w .ab) ^^
              pairMulShare s.hm i j h (mpGMWMulId κ w .ba)
          else false)
  sacProdEq : ∀ i ∉ C, i ≠ h₀ → ∀ w w₁ w₂ t, (s.st.party i).sacProdCommitted (w, t) = true →
    (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂)) →
      (s.st.party i).sacProd (w, t) =
        (((s.st.party i).sacMask (w, t) && (s.st.party i).share w₂) ^^
          xorPeers i fun j =>
            if h : i ≠ j then
              pairMulShare s.hm i j h (mpGMWMulId κ w (.sacAY t)) ^^
                pairMulShare s.hm i j h (mpGMWMulId κ w (.sacYA t))
            else false)

/-- Cross-functionality sync, sacrificing-check, and no-bad-event soundness invariants. -/
structure SyncSacWF {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (h₀ : Fin n)
    (s : AuthGMWSimState n) : Prop where
  syncChalCom : ∀ sk, sk.sender ∈ C → sk.verifier ∉ C →
    (s.st.pub.syncChallenge sk).isSome = true →
      sk.valid κ c = true ∧ ∃ hne : sk.sender ≠ sk.verifier,
        ((s.mh.bank sk.sender).bits
          (mpGMWMultiSlot n κ sk.wire (sk.kind.multiSlot sk.verifier))).isSome = true ∧
        ((s.mh.bank sk.sender).bits
          (mpGMWMultiSlot n κ sk.wire (.mask sk.verifier sk.kind sk.round))).isSome = true ∧
        (pairBit s.hm sk.sender sk.verifier hne
          (mpGMWPairSlot κ sk.wire sk.kind.pairSlot)).isSome = true ∧
        (pairBit s.hm sk.sender sk.verifier hne
          (mpGMWPairSlot κ sk.wire (.mask sk.kind sk.round))).isSome = true
  syncVerInv : ∀ sk, sk.sender ∈ C → sk.verifier ∉ C →
    (s.st.party sk.verifier).syncVerified sk = true →
      sk.valid κ c = true ∧ ∃ ch z,
        s.st.pub.syncChallenge sk = some ch ∧ s.st.pub.syncResponse sk = some z ∧
        ∃ hne : sk.sender ≠ sk.verifier,
          (s.mh.bank sk.sender).opened
            (mpGMWSyncCheckIds κ sk.wire sk.verifier sk.kind sk.round ch) = some z ∧
          (pairBank s.hm sk.sender sk.verifier hne).opened
            (mpGMWPairCheckIds κ sk.wire sk.kind sk.round ch) = some z
  readySync : ∀ w, (s.st.party h₀).ready w = true →
    ∀ j ∈ C, ∀ h ∉ C, ∀ hne : j ≠ h, ∃ b,
      (s.mh.bank j).bits (mpGMWMultiSlot n κ w .share) = some b ∧
        pairBit s.hm j h hne (mpGMWPairSlot κ w .share) = some b
  sacCoinComInv : ∀ i ∉ C, ∀ w t, (s.st.party i).sacCoinCommitted (w, t) = true →
    ∀ k ∈ C,
      ((s.mh.bank k).bits (mpGMWMultiSlot n κ w .share)).isSome = true ∧
      ((s.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacMask t))).isSome = true ∧
      ((s.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacProd t))).isSome = true ∧
      ∀ hne : k ≠ i, ∃ b,
        (s.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacMask t)) = some b ∧
          pairBit s.hm k i hne (mpGMWPairSlot κ w (.sacMask t)) = some b
  sacCoinOpenInv : ∀ w t, (s.st.party h₀).sacCoinOpened (w, t) = true →
    ∀ k, k ≠ h₀ → ((s.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacCoin t))).isSome = true
  sacDOpenInv : ∀ w t, (s.st.party h₀).sacDOpened (w, t) = true →
    (s.st.party h₀).sacCoinVal (w, t) = sacCoinSum κ h₀ s w t
  sacVOpenInv : ∀ w t w₁ w₂, (s.st.party h₀).sacVOpened (w, t) = true →
    (s.st.party h₀).wireCmd w = some (.gate (.and w₁ w₂)) →
      (s.st.party h₀).sacDVal (w, t) = (s.pivotSacD (w, t) ^^
        xorPeers h₀ fun k => xorBits (s.mh.bank k).bits
          (mpGMWSacDIds n κ w w₁ t ((s.st.party h₀).sacCoinVal (w, t)))) ∧
      s.pivotSacV (w, t) = pivotSacVVal κ C h₀ s.mh s.hm w w₁ w₂ t
        ((s.st.party h₀).sacCoinVal (w, t)) ((s.st.party h₀).sacDVal (w, t))
  sacVerInv : ∀ w t w₁ w₂, (s.st.party h₀).sacVerified (w, t) = true →
    (s.st.party h₀).wireCmd w = some (.gate (.and w₁ w₂)) →
      (sacDeltaC κ C s.mh s.hm w w₂ t ^^
        (sacCoinSum κ h₀ s w t && sacDeltaZ κ C s.mh s.hm w w₁ w₂)) = false
  noBadSync : ∀ sender ∈ C, ∀ verifier ∉ C, ∀ w < c, ∀ k, k.inBounds κ →
    syncEquiv κ s sender verifier k w → syncAlive κ s sender verifier k w →
      0 < syncRem κ s sender verifier k w
  noBadSac : ∀ w < c, sacEquiv κ C h₀ s w → sacAlive κ C h₀ s w → 0 < sacRem κ h₀ s w

/-- Full simulation invariant on `(s, sF)` for nonempty honest set `hH`. -/
structure Inv {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (hH : (Finset.univ \ C).Nonempty)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) : Prop where
  ideal : IdealWF c C s sF
  mh : MHSound κ c (pivot C hH) s.mh
  hm : HMSound κ c C (pivot C hH) s.hm
  pwf : ∀ i ∉ C, PartyWF κ c i (s.st.party i)
  occ : HonestOcc κ C (pivot C hH) s
  np : NonPivotBits κ C (pivot C hH) s
  ss : SyncSacWF κ c C (pivot C hH) s

/-- The initial ideal state satisfies `Inv`. -/
theorem Inv.init {n : ℕ} (κ c : ℕ) (C : Finset (Fin n)) (hH : (Finset.univ \ C).Nonempty) :
    Inv κ c C hH (initState n κ c C) { cap := c } where
  ideal := by constructor <;> intros <;> first | rfl | contradiction
  mh := by constructor <;> intros <;> first | rfl | contradiction
  hm := by constructor <;> intros <;> first | rfl | contradiction
  pwf _ _ := by constructor <;> intros <;> contradiction
  occ :=
    { mhOcc := fun _ _ _ sl _ => by cases sl <;> simp [initState, MultiHComState.init, honMHOcc]
      pairZeroOcc := fun _ _ _ => rfl
      pairOcc := fun _ _ _ _ sl _ => by
        cases sl <;> simp [initState, HComMulState.init, HComAndState.init, HCom2State.init,
          honPairOcc]
      mulReq := fun _ _ _ _ mid _ => by
        cases mid <;> simp [initState, HComMulState.init, honMulReq]
      inOwnerDeliv := fun _ _ _ h => by cases h
      inOtherDeliv := fun _ _ _ _ h => by cases h
      andDeliv := fun _ _ _ _ _ h => by cases h
      sacProdDeliv := fun _ _ _ _ h => by cases h
      openSentDeliv := fun _ _ _ _ _ h => by cases h
      linOpenInv := fun _ _ _ _ _ _ h => by cases h
      respHon := fun _ _ _ h => by cases h }
  np := by constructor <;> intros <;> contradiction
  ss :=
    { syncChalCom := fun _ _ _ h => by cases h
      syncVerInv := fun _ _ _ h => by cases h
      readySync := fun _ h => by cases h
      sacCoinComInv := fun _ _ _ _ h => by cases h
      sacCoinOpenInv := fun _ _ h => by cases h
      sacDOpenInv := fun _ _ h => by cases h
      sacVOpenInv := fun _ _ _ _ h => by cases h
      sacVerInv := fun _ _ _ _ h => by cases h
      noBadSync := fun _ _ _ _ _ _ _ _ ⟨_, _, _, h, _⟩ => by cases h
      noBadSac := fun _ _ ⟨_, _, _, h, _⟩ => by cases h }

/-! ### Derived consequences of `Inv` -/

section Derived

variable {n κ c : ℕ} {C : Finset (Fin n)} {hH : (Finset.univ \ C).Nonempty}
  {s : AuthGMWSimState n} {sF : AuthGMWState n}

/-- Shortcut for the pivot's `PartyWF`. -/
theorem Inv.pwf0 (hI : Inv κ c C hH s sF) : PartyWF κ c (pivot C hH) (s.st.party (pivot C hH)) :=
  hI.pwf _ (pivot_notMem hH)

/-- Any honest party with `ready w` agrees with the pivot on `ready w`. -/
theorem Inv.ready_iff_pivot (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C) (w : ℕ) :
    (s.st.party i).ready w = (s.st.party (pivot C hH)).ready w :=
  (hI.ideal.readyEq i hi w).trans (hI.ideal.readyEq _ (pivot_notMem hH) w).symm

/-- Every party has a committed `fMultiHCom` `.share` slot on every ready wire. -/
theorem Inv.ready_mhShare_isSome (hI : Inv κ c C hH s sF) {w : ℕ}
    (hr : (s.st.party (pivot C hH)).ready w = true) (k : Fin n) :
    ((s.mh.bank k).bits (mpGMWMultiSlot n κ w .share)).isSome = true := by
  by_cases hk : k ∈ C
  · have hne : k ≠ pivot C hH := fun h => pivot_notMem hH (h ▸ hk)
    obtain ⟨b, hb, _⟩ := hI.ss.readySync w hr k hk _ (pivot_notMem hH) hne
    simp [hb]
  · rw [hI.occ.mhOcc k hk w .share trivial]
    exact (hI.pwf k hk).readyShareCom w ((hI.ready_iff_pivot hk w).trans hr)

/-- `authGMWSyncSlotReady` matches between `mkRealParty` and `s.st.party` for every honest `i`. -/
theorem Inv.syncSlotReady_mkReal (hI : Inv κ c C hH s sF) {i : Fin n} (hi : i ∉ C)
    (ω : Coins n κ c) (w : ℕ) (k : AuthGMWSyncKind) :
    authGMWSyncSlotReady (mkRealParty κ c C (pivot C hH) s sF ω i) w k =
      authGMWSyncSlotReady (s.st.party i) w k := by
  have hfl : (mkRealParty κ c C (pivot C hH) s sF ω i).started = (s.st.party i).started ∧
      (mkRealParty κ c C (pivot C hH) s sF ω i).shareCommitted = (s.st.party i).shareCommitted ∧
      (mkRealParty κ c C (pivot C hH) s sF ω i).sacStarted = (s.st.party i).sacStarted ∧
      (mkRealParty κ c C (pivot C hH) s sF ω i).wireCmd = fun u => sF.wireCmd u i := by
    dsimp only [mkRealParty]
    by_cases h0 : i = pivot C hH <;> simp [hi, h0, pivot_notMem hH]
  obtain ⟨hst, hsc, hss, hwc⟩ := hfl
  have hf : ∀ o : Option (AuthGMWWireOp n),
      (match o with | some (.gate (.and _ _)) => false | _ => false) = false := fun o => by
    rcases o with _ | (_ | (_ | _ | _ | _)) <;> rfl
  cases k with
  | share => simp [authGMWSyncSlotReady, hsc]
  | locAnd =>
    dsimp only [authGMWSyncSlotReady]
    rw [hst, hwc]
    cases hs : (s.st.party i).started w
    · exact (hf _).trans (hf _).symm
    · rw [(hI.ideal.wireCmdStarted i hi w hs).1]
  | cross =>
    dsimp only [authGMWSyncSlotReady]
    rw [hsc, hwc]
    cases hc : (s.st.party i).shareCommitted w
    · exact (hf _).trans (hf _).symm
    · rw [(hI.ideal.wireCmdStarted i hi w ((hI.pwf i hi).shareComStarted w hc)).1]
  | sacMask t =>
    dsimp only [authGMWSyncSlotReady]
    rw [hss, hwc]
    cases hs : (s.st.party i).sacStarted (w, t)
    · exact (hf _).trans (hf _).symm
    · rw [(hI.ideal.wireCmdStarted i hi w ((hI.pwf i hi).sacStartedWF w t hs).1).1]

/-- `canFinalizePure` matches between `mkRealSnap` and `s`. -/
theorem Inv.canFinalizePure_mkReal (hI : Inv κ c C hH s sF) (ω : Coins n κ c)
    (w : ℕ) (op : AuthGMWWireOp n) :
    let r := mkRealSnap κ c C (pivot C hH) s sF ω
    canFinalizePure κ c C r.st r.mh r.hm w op = canFinalizePure κ c C s.st s.mh s.hm w op := by
  dsimp only [mkRealSnap]
  apply Bool.eq_iff_iff.mpr
  rw [canFinalizePure_eq_true_iff, canFinalizePure_eq_true_iff]
  refine forall_congr' fun i => ?_
  dsimp only [partyCanFinalizePure]
  by_cases hi : i ∈ C
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have hfl : let p := mkRealParty κ c C (pivot C hH) s sF ω i
        p.aborted = (s.st.party i).aborted ∧ p.ready = (s.st.party i).ready ∧
        p.shareCommitted = (s.st.party i).shareCommitted ∧
        p.sacVerified = (s.st.party i).sacVerified ∧
        p.syncVerified = (s.st.party i).syncVerified ∧
        p.wireCmd = fun u => sF.wireCmd u i := by
      dsimp only [mkRealParty]
      by_cases h0 : i = pivot C hH <;> simp [hi, h0, pivot_notMem hH]
    obtain ⟨hab, hrd, hsc, hsac, hsv, hwc⟩ := hfl
    simp only [authGMWAllSacVerified, hab, hrd, hsc, hsac, hwc]
    cases hcom : (s.st.party i).shareCommitted w
    · simp
    · rw [(hI.ideal.wireCmdStarted i hi w ((hI.pwf i hi).shareComStarted w hcom)).1]
      have hall : (allPeers i fun j h => checkPeerWirePure κ i j h
            (mkRealParty κ c C (pivot C hH) s sF ω i)
            (mkRealMH κ c C (pivot C hH) s sF ω)
            (mkRealHMEdge κ c C (pivot C hH) s sF ω) w op) =
          allPeers i fun j h => checkPeerWirePure κ i j h (s.st.party i) s.mh s.hm w op := by
        apply Bool.eq_iff_iff.mpr
        rw [allPeers_eq_true_iff, allPeers_eq_true_iff]
        exact forall_congr' fun j => forall_congr' fun hne => by
          rw [checkPeerWirePure_mkReal κ c C (pivot C hH) s sF ω hne hsv]
      exact iff_of_eq (congrArg (· = true) (if_congr (by simp) hall rfl))

/-- Extract a committed bit equality from `authGMWAllSyncVerified` on a corrupt sender and honest
verifier using `noBadSync`. -/
theorem Inv.sync_sound (hI : Inv κ c C hH s sF) {sender verifier : Fin n}
    (hs : sender ∈ C) (hv : verifier ∉ C) {w : ℕ} (hw : w < c)
    {k : AuthGMWSyncKind} (hk : k.inBounds κ)
    (hall : authGMWAllSyncVerified κ (s.st.party verifier) sender verifier k w = true) :
    ∃ (hne : sender ≠ verifier) (b : Bool),
      (s.mh.bank sender).bits (mpGMWMultiSlot n κ w (k.multiSlot verifier)) = some b ∧
        pairBit s.hm sender verifier hne (mpGMWPairSlot κ w k.pairSlot) = some b := by
  have hne : sender ≠ verifier := fun h => hv (h ▸ hs)
  have hs0 : sender ≠ pivot C hH := fun h => pivot_notMem hH (h ▸ hs)
  have hver : ∀ t < κ + 1,
      (s.st.party verifier).syncVerified ⟨sender, verifier, k, w, t⟩ = true := fun t ht =>
    List.all_eq_true.mp hall t (List.mem_range.mpr ht)
  have hround : ∀ t < κ + 1, ∃ ch z,
      s.st.pub.syncChallenge ⟨sender, verifier, k, w, t⟩ = some ch ∧
      (s.mh.bank sender).opened (mpGMWSyncCheckIds κ w verifier k t ch) = some z ∧
      (pairBank s.hm sender verifier hne).opened (mpGMWPairCheckIds κ w k t ch) = some z := by
    intro t ht
    obtain ⟨_, ch, z, hch, _, _, hmO, hpO⟩ :=
      hI.ss.syncVerInv ⟨sender, verifier, k, w, t⟩ hs hv (hver t ht)
    exact ⟨ch, z, hch, hmO, hpO⟩
  obtain ⟨ch0, _, hch0, _, _⟩ := hround 0 (Nat.succ_pos κ)
  obtain ⟨_, _, hbmS, _, hbpS, _⟩ :=
    hI.ss.syncChalCom ⟨sender, verifier, k, w, 0⟩ hs hv (by simp [hch0])
  obtain ⟨bM, hbM⟩ := Option.isSome_iff_exists.mp hbmS
  obtain ⟨bP, hbP⟩ := Option.isSome_iff_exists.mp hbpS
  have halive : syncAlive κ s sender verifier k w := by
    rintro t ht ⟨ch, hch, _, bM', bP', rM, rP, h1, h2, h3, h4, hdiff⟩
    obtain ⟨ch', z, hch', hmO, hpO⟩ := hround t ht
    have hce : ch' = ch := Option.some.inj (hch'.symm.trans hch)
    subst hce
    have hmz := (hI.mh.openSound sender hs0 _ z hmO).2
    have hpe : edgeParty (findPair sender verifier hne) (pairRoleOf sender verifier) ≠ pivot C hH :=
      by rwa [edgeParty_findPair_self hne]
    have hpz := (hI.hm.openSound _ _ hpe _ z hpO).2
    have hme : xorBits (s.mh.bank sender).bits (mpGMWSyncCheckIds κ w verifier k t ch') =
        (rM ^^ (ch' && bM')) := by
      cases ch' <;> simp [mpGMWSyncCheckIds, xorBits, h1, h3]
    have hpeq : xorBits (pairBank s.hm sender verifier hne).bits
        (mpGMWPairCheckIds κ w k t ch') = (rP ^^ (ch' && bP')) := by
      cases ch' <;> simp [mpGMWPairCheckIds, xorBits, pairBit] at h2 h4 ⊢ <;> simp [h2, h4]
    exact hdiff (hme.symm.trans (hmz.symm.trans (hpz.trans hpeq)))
  have hrem0 : syncRem κ s sender verifier k w = 0 := by
    rw [syncRem, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht
    obtain ⟨ch, _, hch, _, _⟩ := hround t (Finset.mem_range.mp ht)
    simp [hch]
  by_cases hbeq : bM = bP
  · exact ⟨hne, bM, hbM, hbeq ▸ hbP⟩
  · have hpos := hI.ss.noBadSync sender hs verifier hv w hw k hk
      ⟨hne, bM, bP, hbM, hbP, hbeq⟩ halive
    omega

/-- When an honest party has `shareCommitted w` on `.and w₁ w₂`, every honest party has started `w`
with the exact same `.and w₁ w₂` command. -/
theorem Inv.and_cmd_agree (hI : Inv κ c C hH s sF) {i h : Fin n} (hi : i ∉ C) (hh : h ∉ C)
    {w w₁ w₂ : ℕ} (hsc : (s.st.party i).shareCommitted w = true)
    (hwc : (s.st.party i).wireCmd w = some (.gate (.and w₁ w₂))) :
    (s.st.party h).started w = true ∧
      (s.st.party h).wireCmd w = some (.gate (.and w₁ w₂)) := by
  by_cases hih : i = h
  · subst hih
    exact ⟨(hI.pwf i hi).shareComStarted w hsc, hwc⟩
  · have hdel := (hI.occ.andDeliv i hi w w₁ w₂ hsc hwc h hih).1
    obtain ⟨_, uv, _, huv, _, _⟩ := hI.hm.delivSound _ _ _ hdel
    obtain ⟨sp, _, _, hr0, hr1, _, _, _⟩ := hI.hm.sharesSound _ _ uv huv
    let e := findPair i h hih
    let ri := pairRoleOf i h
    have hreq : ∀ r : Fin 2, ((s.hm e).mulSlots (mpGMWMulId κ w .ab)).req r = some sp := by
      intro r
      fin_cases r
      · exact hr0
      · exact hr1
    have hri := hreq ri
    have hrh := hreq (1 - ri)
    have hei : edgeParty e ri = i := edgeParty_findPair_self hih
    have heh : edgeParty e (1 - ri) = h := edgeParty_findPair_other hih
    rw [hI.occ.mulReq e ri (hei.symm ▸ hi) w .ab trivial, hei] at hri
    rw [hI.occ.mulReq e (1 - ri) (heh.symm ▸ hh) w .ab trivial, heh] at hrh
    simp only [honMulReq, (hI.pwf i hi).shareComStarted w hsc, ↓reduceIte, hwc,
      Option.some.injEq] at hri
    subst hri
    dsimp only [honMulReq] at hrh
    split_ifs at hrh with hst
    split at hrh
    · rename_i hwh
      simp only [Option.some.injEq, mpGMWSpecAB, MulSpec.mk.injEq] at hrh
      have hu1 := (mpGMWPairSlot_inj (s₁ := .share) (s₂ := .share) trivial trivial hrh.1).1
      have hu2 := (mpGMWPairSlot_inj (s₁ := .share) (s₂ := .share) trivial trivial hrh.2.1).1
      exact ⟨hst, by rw [hwh, hu1, hu2]⟩
    · cases hrh

/-- Once the pivot has committed `sacCoin (w, t)` and every peer has committed `sacCoin (w, t)`,
`sacRoundLocked` holds and every non-pivot honest party has `sacCoinCommitted (w, t) = true`. -/
theorem Inv.sacRoundLocked_of_peers (hI : Inv κ c C hH s sF) {w t : ℕ}
    (hcc : (s.st.party (pivot C hH)).sacCoinCommitted (w, t) = true)
    (hpeers : ∀ k, k ≠ pivot C hH →
      ((s.mh.bank k).bits (mpGMWMultiSlot n κ w (.sacCoin t))).isSome = true) :
    sacRoundLocked κ C (pivot C hH) s w t ∧
      (∀ h ∉ C, (s.st.party h).sacCoinCommitted (w, t) = true) := by
  let h₀ := pivot C hH
  have hh0 : h₀ ∉ C := pivot_notMem hH
  obtain ⟨hsc0, hsp0⟩ := hI.pwf0.sacCoinComWF w t hcc
  obtain ⟨hst0, ht, w₁, w₂, hwc0⟩ := hI.pwf0.sacStartedWF w t (hI.pwf0.sacProdWF w t hsp0)
  have hallH : ∀ h ∉ C, (s.st.party h).sacCoinCommitted (w, t) = true := fun h hh => by
    by_cases h0 : h = h₀
    · exact h0 ▸ hcc
    · have hp := hpeers h h0
      rwa [hI.occ.mhOcc h hh w (.sacCoin t) ht] at hp
  have hr1 : (s.st.party h₀).ready w₁ = true :=
    hI.pwf0.startedDeps w _ hst0 hwc0 w₁ (by simp [AuthGMWWireOp.deps])
  have hr2 : (s.st.party h₀).ready w₂ = true :=
    hI.pwf0.startedDeps w _ hst0 hwc0 w₂ (by simp [AuthGMWWireOp.deps])
  have hshOfDel : ∀ {e mId r}, ((s.hm e).mulSlots mId).delivered r = true →
      ((s.hm e).mulSlots mId).shares.isSome = true := fun hd => by
    obtain ⟨_, uv, _, huv, _⟩ := hI.hm.delivSound _ _ _ hd
    simp [huv]
  refine ⟨⟨⟨w₁, w₂, hwc0, fun k hk => ⟨hI.ready_mhShare_isSome hr1 k,
      hI.ready_mhShare_isSome hr2 k, (hI.ss.sacCoinComInv h₀ hh0 w t hcc k hk).1⟩,
    fun h hh k hk hne => ?_⟩, hpeers,
    fun k hk => ⟨(hI.ss.sacCoinComInv h₀ hh0 w t hcc k hk).2.1,
      (hI.ss.sacCoinComInv h₀ hh0 w t hcc k hk).2.2.1⟩,
    fun h hh k hk hne => ?_⟩, hallH⟩
  · have hsch := ((hI.pwf h hh).sacCoinComWF w t (hallH h hh)).1
    have hwch := (hI.and_cmd_agree hh0 hh hsc0 hwc0).2
    obtain ⟨d1, d2⟩ := hI.occ.andDeliv h hh w w₁ w₂ hsch hwch k hne.symm
    rw [← findPair_comm hne]
    exact ⟨hshOfDel d1, hshOfDel d2⟩
  · have hsph := ((hI.pwf h hh).sacCoinComWF w t (hallH h hh)).2
    obtain ⟨d1, d2⟩ := hI.occ.sacProdDeliv h hh w t hsph k hne.symm
    rw [← findPair_comm hne]
    exact ⟨hshOfDel d1, hshOfDel d2⟩

/-- `sacRoundLocked` holds whenever the pivot has opened `sacCoin (w, t)`. -/
theorem Inv.sacRoundLocked_of_opened (hI : Inv κ c C hH s sF) {w t : ℕ}
    (ho : (s.st.party (pivot C hH)).sacCoinOpened (w, t) = true) :
    sacRoundLocked κ C (pivot C hH) s w t ∧
      (∀ h ∉ C, (s.st.party h).sacCoinCommitted (w, t) = true) :=
  hI.sacRoundLocked_of_peers (hI.pwf0.sacCoinOpenWF w t ho) (hI.ss.sacCoinOpenInv w t ho)

/-- Extract `comDelivered` and hence `bits.isSome` from an `fMultiHCom` `queryCommit` reply. -/
theorem Inv.mh_isSome_of_queryCommit (hI : Inv κ c C hH s sF) {i j : Fin n} {id : ℕ}
    (hq : mhReply s.mh i (.queryCommit j id) = some (.committed j id)) :
    ((s.mh.bank j).bits id).isSome = true := by
  dsimp only [mhReply, MultiHComState.stepInput] at hq
  split_ifs at hq with _ hcd
  · exact hI.mh.comDel j i id hcd
  · cases hq

/-- Extract `opened ids = some v` from an `fMultiHCom` `queryOpen` reply. -/
theorem mh_opened_of_queryOpen {mh : MultiHComState n} {i j : Fin n} {ids : List ℕ} {v : Bool}
    (hq : mhReply mh i (.queryOpen j ids) = some (.openedLin j ids v)) :
    (mh.bank j).opened ids = some v := by
  dsimp only [mhReply, MultiHComState.stepInput] at hq
  split_ifs at hq with _ hod
  · cases ho : (mh.bank j).opened ids with
    | none =>
      rw [ho] at hq
      cases hq
    | some b =>
      rw [ho] at hq
      cases hq
      rfl
  · cases hq

/-- Extract `opened ids = some v` from `authGMWExtractMultiOpened`. -/
private theorem mh_opened_of_extract {mh : MultiHComState n} {i j : Fin n} {ids : List ℕ} {v : Bool}
    (hq : authGMWExtractMultiOpened j ids (mhReply mh i (.queryOpen j ids)) = some v) :
    (mh.bank j).opened ids = some v := by
  cases hr : mhReply mh i (.queryOpen j ids) with
  | none => simp [hr, authGMWExtractMultiOpened] at hq
  | some out =>
    cases out with
    | openedLin sd ids' b =>
      simp only [hr, authGMWExtractMultiOpened, Bool.and_eq_true, decide_eq_true_eq] at hq
      split_ifs at hq with h
      obtain ⟨rfl, rfl⟩ := h
      cases hq
      exact mh_opened_of_queryOpen hr
    | _ => simp [hr, authGMWExtractMultiOpened] at hq

/-- Extract `pairBit.isSome` from a pairwise `queryCommit` reply. -/
theorem Inv.pair_isSome_of_queryCommit (hI : Inv κ c C hH s sF) {i j : Fin n} (hne : i ≠ j)
    {id : ℕ} (hq : pairReply s.hm i j hne (.queryCommit id) = some (.committed id)) :
    (pairBit s.hm j i hne.symm id).isSome = true := by
  dsimp only [pairReply, HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepReceiver] at hq
  split_ifs at hq with _ hcd
  · have h := hI.hm.comDel (findPair i j hne) (1 - pairRoleOf i j) id hcd
    simpa only [pairBit, pairBank, findPair_comm hne, pairRoleOf_comm hne] using h
  all_goals cases hq

/-- Extract `(pairBank hm j i).opened ids = some v` from a pairwise `queryOpen` reply. -/
theorem pair_opened_of_queryOpen {hm : PairMap n} {i j : Fin n} (hne : i ≠ j)
    {ids : List ℕ} {v : Bool}
    (hq : pairReply hm i j hne (.queryOpen ids) = some (.openedLin ids v)) :
    (pairBank hm j i hne.symm).opened ids = some v := by
  dsimp only [pairReply, HComMulState.stepInput, HComMulState.stepHComAnd, HComAndState.stepInput,
    HCom2State.stepInput, HComState.stepReceiver] at hq
  split_ifs at hq with _ hod
  · cases ho : ((hm (findPair i j hne)).hcomAnd.hcom.bank (1 - pairRoleOf i j)).opened ids with
    | none => simp [ho] at hq
    | some b =>
      simp only [ho, Option.map_some, HComOutput.toAnd, HComAndOutput.toMul, Option.some.injEq,
        HComMulOutput.openedLin.injEq] at hq
      simpa only [pairBank, findPair_comm hne, pairRoleOf_comm hne, hq.2] using ho
  all_goals cases hq

/-- Extract `(pairBank hm j i).opened ids = some v` from `authGMWExtractPairOpened`. -/
theorem pair_opened_of_extract {hm : PairMap n} {i j : Fin n} (hne : i ≠ j)
    {ids : List ℕ} {v : Bool}
    (hq : authGMWExtractPairOpened ids (pairReply hm i j hne (.queryOpen ids)) = some v) :
    (pairBank hm j i hne.symm).opened ids = some v := by
  cases hr : pairReply hm i j hne (.queryOpen ids) with
  | none => simp [hr, authGMWExtractPairOpened] at hq
  | some out =>
    cases out with
    | openedLin ids' b =>
      simp only [hr, authGMWExtractPairOpened] at hq
      split_ifs at hq with h
      subst h
      cases hq
      exact pair_opened_of_queryOpen hne hr
    | _ => simp [hr, authGMWExtractPairOpened] at hq

/-- Evaluate `collectPeerMHOpen` at the pivot `h₀` when it returns `some pv`. -/
theorem Inv.collectPeerMHOpen_pivot (hI : Inv κ c C hH s sF) {ids : List ℕ} {pv : Bool}
    (hc : collectPeerMHOpen s.mh (pivot C hH) ids = some pv) :
    pv = xorPeers (pivot C hH) fun k => xorBits (s.mh.bank k).bits ids := by
  obtain ⟨hall, rfl⟩ := (foldOptXorPeers_eq_some_iff _ _ pv).mp hc
  refine xorPeers_congr fun k hk => ?_
  rw [dite_eq_left hk.symm]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hall k hk.symm)
  rw [hb, Option.getD_some]
  exact (hI.mh.openSound k hk ids b (mh_opened_of_extract hb)).2

end Derived

/-! ### `StepOK` and reusable coupling / halving combinators -/

section Combinators

variable {n : ℕ}

/-- Single-activation closeness obligation matching `Machine.closeTo_eval_run_of_kernel`. -/
@[expose] def StepOK (cap : ℕ → ℕ) (κ : ℕ) (C : Finset (Fin n))
    (hH : (Finset.univ \ C).Nonempty) (q : ExecQ n)
    (s : AuthGMWSimState n) (sF : AuthGMWState n) : Prop :=
  ∀ (β : Type)
    (k₁ : ExecSpec n q × (RealM cap κ C).State → PMF β)
    (k₂ : ExecSpec n q × IdealState n → PMF β),
    (∀ r st'', Inv κ (cap κ) C hH st''.1 st''.2 →
      CloseTo ((authGMWKernel cap κ C (pivot C hH) st'').bind fun t => k₁ (r, t)) (k₂ (r, st''))
        (totalBudget κ (cap κ) C (pivot C hH) st'')) →
    CloseTo ((authGMWKernel cap κ C (pivot C hH) (s, sF)).bind fun t =>
        (Machine.closeEval (((RealM cap κ C).handle q).run t)).bind k₁)
      ((Machine.closeEval (((IdealM cap κ C).handle q).run (s, sF))).bind k₂)
      (totalBudget κ (cap κ) C (pivot C hH) (s, sF))

private theorem step_of_exact_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {q : ExecQ n}
    {s : AuthGMWSimState n} {sF : AuthGMWState n}
    {d : PMF (ExecSpec n q × IdealState n)}
    (hideal : Machine.closeEval (((IdealM cap κ C).handle q).run (s, sF)) = d)
    (heq : (authGMWKernel cap κ C (pivot C hH) (s, sF)).bind
        (fun t => Machine.closeEval (((RealM cap κ C).handle q).run t)) =
      d.bind fun y => (authGMWKernel cap κ C (pivot C hH) y.2).map (y.1, ·))
    (hkeep : ∀ y ∈ d.support,
      Inv κ (cap κ) C hH y.2.1 y.2.2 ∧
        totalBudget κ (cap κ) C (pivot C hH) y.2 ≤
          totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH q s sF := fun _ _ _ hk =>
  Machine.closeTo_step_of_exact (M₁ := RealM cap κ C) (M₂ := IdealM cap κ C)
    (heq.trans (congrArg (fun p : PMF (ExecSpec n q × IdealState n) => p.bind fun y =>
      (authGMWKernel cap κ C (pivot C hH) y.2).map (y.1, ·)) hideal.symm))
    (fun y hy => hkeep y (Eq.mp (congrArg (fun p => y ∈ p.support) hideal) hy)) hk

/-- Discharge `StepOK` from a deterministic pointwise-matching transition. -/
theorem step_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)} {hH : (Finset.univ \ C).Nonempty}
    {q : ExecQ n} {s s' : AuthGMWSimState n} {sF sF' : AuthGMWState n} {rep : ExecSpec n q}
    (hreal : ∀ ω, Machine.closeEval (((RealM cap κ C).handle q).run
        (mkReal cap κ C (pivot C hH) ω (s, sF))) =
      PMF.pure (rep, mkReal cap κ C (pivot C hH) ω (s', sF')))
    (hideal : Machine.closeEval (((IdealM cap κ C).handle q).run (s, sF)) =
      PMF.pure (rep, (s', sF')))
    (hInv' : Inv κ (cap κ) C hH s' sF')
    (hbud : totalBudget κ (cap κ) C (pivot C hH) (s', sF') ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH q s sF := by
  refine step_of_exact_eq hideal ?_ ?_
  · dsimp only [authGMWKernel]
    rw [PMF.bind_map, PMF.pure_bind, PMF.map_comp]
    simp only [Function.comp_def, hreal]
    rfl
  · intro y hy
    rw [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨hInv', hbud⟩

/-- Discharge `StepOK` when both machines draw `unifBool`, coupled by an `ω`-dependent XOR shift. -/
theorem step_unif_xor {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)} {hH : (Finset.univ \ C).Nonempty}
    {q : ExecQ n} {s : AuthGMWSimState n} {sF : AuthGMWState n}
    {rep : Bool → ExecSpec n q} {s' : Bool → AuthGMWSimState n}
    (shift : Coins n κ (cap κ) → Bool)
    (hreal : ∀ ω, Machine.closeEval (((RealM cap κ C).handle q).run
        (mkReal cap κ C (pivot C hH) ω (s, sF))) =
      unifBool.eval.map fun b =>
        (rep (b ^^ shift ω), mkReal cap κ C (pivot C hH) ω (s' (b ^^ shift ω), sF)))
    (hideal : Machine.closeEval (((IdealM cap κ C).handle q).run (s, sF)) =
      unifBool.eval.map fun b => (rep b, (s' b, sF)))
    (hInv' : ∀ b, Inv κ (cap κ) C hH (s' b) sF)
    (hbud : ∀ b, totalBudget κ (cap κ) C (pivot C hH) (s' b, sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH q s sF := by
  refine step_of_exact_eq hideal ?_ ?_
  · dsimp only [authGMWKernel]
    rw [PMF.bind_map, PMF.bind_map]
    simp only [Function.comp_def, hreal, PMF.map_comp]
    have hsh : ∀ ω, (unifBool.eval.map fun b =>
          (rep (b ^^ shift ω), mkReal cap κ C (pivot C hH) ω (s' (b ^^ shift ω), sF))) =
        unifBool.eval.bind fun b =>
          PMF.pure (rep b, mkReal cap κ C (pivot C hH) ω (s' b, sF)) := fun ω =>
      eval_unifBool_bind_xor (shift ω) fun b =>
        PMF.pure (rep b, mkReal cap κ C (pivot C hH) ω (s' b, sF))
    simp_rw [hsh]
    change (PMF.uniformOfFintype (Coins n κ (cap κ))).bind (fun ω =>
        unifBool.eval.bind fun b => PMF.pure (rep b, mkReal cap κ C (pivot C hH) ω (s' b, sF))) =
      unifBool.eval.bind fun b =>
        (PMF.uniformOfFintype (Coins n κ (cap κ))).bind fun ω =>
          PMF.pure (rep b, mkReal cap κ C (pivot C hH) ω (s' b, sF))
    pmf_swap
  · intro y hy
    rw [PMF.mem_support_map_iff] at hy
    obtain ⟨b, _, rfl⟩ := hy
    exact ⟨hInv' b, hbud b⟩

/-- Discharge `StepOK` when the real machine draws `unifBool` and the ideal machine is
deterministic, absorbing the fresh coin into coordinate `key` of `ω`. -/
theorem step_absorb {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)} {hH : (Finset.univ \ C).Nonempty}
    {q : ExecQ n} {s s' : AuthGMWSimState n} {sF : AuthGMWState n} {rep : ExecSpec n q}
    (key : CoinKey n κ (cap κ))
    (hreal : ∀ ω, Machine.closeEval (((RealM cap κ C).handle q).run
        (mkReal cap κ C (pivot C hH) ω (s, sF))) =
      unifBool.eval.map fun b =>
        (rep, mkReal cap κ C (pivot C hH) (Function.update ω key b) (s', sF)))
    (hideal : Machine.closeEval (((IdealM cap κ C).handle q).run (s, sF)) =
      PMF.pure (rep, (s', sF)))
    (hInv' : Inv κ (cap κ) C hH s' sF)
    (hbud : totalBudget κ (cap κ) C (pivot C hH) (s', sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH q s sF := by
  refine step_of_exact_eq hideal ?_ ?_
  · dsimp only [authGMWKernel]
    rw [PMF.bind_map, PMF.pure_bind, PMF.map_comp]
    simp only [Function.comp_def, hreal, eval_unifBool]
    have hupd := PMF.bind_uniformOfFintype_update key fun ω : Coins n κ (cap κ) =>
      PMF.pure (rep, mkReal cap κ C (pivot C hH) ω (s', sF))
    change (PMF.uniformOfFintype (Coins n κ (cap κ))).bind (fun ω =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          PMF.pure (rep, mkReal cap κ C (pivot C hH) (Function.update ω key b) (s', sF))) =
      (PMF.uniformOfFintype (Coins n κ (cap κ))).bind fun ω =>
        PMF.pure (rep, mkReal cap κ C (pivot C hH) ω (s', sF))
    rw [hupd]
    pmf_swap
  · intro y hy
    rw [PMF.support_pure, Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨hInv', hbud⟩

/-- Kernel-commutation identity for revealing lazy coin `key` masked by `shift ω` (independent of
`ω key`) when the real step is deterministic and the ideal step samples `unifBool`. -/
theorem kernel_reveal_xor_eq {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)} {h₀ : Fin n}
    {q : ExecQ n} {s : AuthGMWSimState n} {sF : AuthGMWState n}
    {rep : Bool → ExecSpec n q} {s' : Bool → AuthGMWSimState n}
    (key : CoinKey n κ (cap κ)) (shift : Coins n κ (cap κ) → Bool)
    (hreal : ∀ ω b, Machine.closeEval (((RealM cap κ C).handle q).run
        (mkReal cap κ C h₀ (Function.update ω key b) (s, sF))) =
      PMF.pure (rep (b ^^ shift ω), mkReal cap κ C h₀ ω (s' (b ^^ shift ω), sF))) :
    (authGMWKernel cap κ C h₀ (s, sF)).bind (fun t =>
        Machine.closeEval (((RealM cap κ C).handle q).run t)) =
      unifBool.eval.bind fun z =>
        (authGMWKernel cap κ C h₀ (s' z, sF)).map (rep z, ·) := by
  dsimp only [authGMWKernel]
  rw [PMF.bind_map]
  simp only [Function.comp_def]
  rw [PMF.bind_uniformOfFintype_update key]
  simp_rw [hreal, ← eval_unifBool]
  have hswap : unifBool.eval.bind (fun b =>
        (PMF.uniformOfFintype (Coins n κ (cap κ))).bind fun ω =>
          PMF.pure (rep (b ^^ shift ω), mkReal cap κ C h₀ ω (s' (b ^^ shift ω), sF))) =
      (PMF.uniformOfFintype (Coins n κ (cap κ))).bind fun ω =>
        unifBool.eval.bind fun b =>
          PMF.pure (rep (b ^^ shift ω), mkReal cap κ C h₀ ω (s' (b ^^ shift ω), sF)) := by
    pmf_swap
  rw [hswap]
  have hsh : ∀ ω, unifBool.eval.bind (fun b =>
        PMF.pure (rep (b ^^ shift ω), mkReal cap κ C h₀ ω (s' (b ^^ shift ω), sF))) =
      unifBool.eval.bind fun z =>
        PMF.pure (rep z, mkReal cap κ C h₀ ω (s' z, sF)) := fun ω =>
    eval_unifBool_bind_xor (shift ω) fun z => PMF.pure (rep z, mkReal cap κ C h₀ ω (s' z, sF))
  simp_rw [hsh, PMF.map_comp, Function.comp_def]
  change (PMF.uniformOfFintype (Coins n κ (cap κ))).bind (fun ω =>
      unifBool.eval.bind fun z => PMF.pure (rep z, mkReal cap κ C h₀ ω (s' z, sF))) =
    unifBool.eval.bind fun z =>
      (PMF.uniformOfFintype (Coins n κ (cap κ))).bind fun ω =>
        PMF.pure (rep z, mkReal cap κ C h₀ ω (s' z, sF))
  pmf_swap

/-- Discharge `StepOK` when the real machine deterministically reveals lazy coin `key ^^ shift ω`
and the ideal machine draws `unifBool` (with non-increasing budget on both outcomes). -/
private theorem step_reveal_xor {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {q : ExecQ n} {s : AuthGMWSimState n} {sF : AuthGMWState n}
    {rep : Bool → ExecSpec n q} {s' : Bool → AuthGMWSimState n}
    (key : CoinKey n κ (cap κ)) (shift : Coins n κ (cap κ) → Bool)
    (hreal : ∀ ω b, Machine.closeEval (((RealM cap κ C).handle q).run
        (mkReal cap κ C (pivot C hH) (Function.update ω key b) (s, sF))) =
      PMF.pure (rep (b ^^ shift ω), mkReal cap κ C (pivot C hH) ω (s' (b ^^ shift ω), sF)))
    (hideal : Machine.closeEval (((IdealM cap κ C).handle q).run (s, sF)) =
      unifBool.eval.map fun z => (rep z, (s' z, sF)))
    (hInv' : ∀ z, Inv κ (cap κ) C hH (s' z) sF)
    (hbud : ∀ z, totalBudget κ (cap κ) C (pivot C hH) (s' z, sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH q s sF := by
  refine step_of_exact_eq hideal ?_ ?_
  · rw [kernel_reveal_xor_eq key shift hreal, PMF.bind_map]
    rfl
  · intro y hy
    rw [PMF.mem_support_map_iff] at hy
    obtain ⟨z, _, rfl⟩ := hy
    exact ⟨hInv' z, hbud z⟩

/-- Shared adaptive Markov halving lemma over a uniform Boolean draw: if `bad` drops the active
slot's potential to `0` and `!bad` drops its remaining-round count from `m + 1` to `m` (trivially
`1`-close when `m = 0`), the `unifBool` mixture is `((2⁻¹)^(m+1) + other)`-close. -/
theorem closeTo_unifBool_halve {β : Type} (p q : Bool → PMF β) (bad : Bool) (m : ℕ)
    (other : ℝ≥0∞)
    (hbad : CloseTo (p bad) (q bad) other)
    (hgood : 0 < m → CloseTo (p (!bad)) (q (!bad)) (((2 : ℝ≥0∞)⁻¹) ^ m + other)) :
    CloseTo (unifBool.eval.bind p) (unifBool.eval.bind q) (((2 : ℝ≥0∞)⁻¹) ^ (m + 1) + other) := by
  let ε : Bool → ℝ≥0∞ := fun b => if b = bad then other else ((2 : ℝ≥0∞)⁻¹) ^ m + other
  refine (CloseTo.bind_right_tsum (err := ε) unifBool.eval fun b _ => ?_).mono ?_
  · dsimp only [ε]
    by_cases hb : b = bad
    · subst hb
      simpa using hbad
    · rw [ite_eq_right hb]
      by_cases hm0 : m = 0
      · refine (CloseTo.of_one_sub_mul_le (ε := 1) fun _ => by simp).mono ?_
        rw [hm0, pow_zero]
        exact le_self_add
      · have hbn : b = !bad := by cases b <;> cases bad <;> simp_all
        subst hbn
        exact hgood (Nat.pos_of_ne_zero hm0)
  · rw [tsum_bool, eval_unifBool_apply, eval_unifBool_apply]
    have hcalc : (2 : ℝ≥0∞)⁻¹ * other + (2 : ℝ≥0∞)⁻¹ * (((2 : ℝ≥0∞)⁻¹) ^ m + other) =
        ((2 : ℝ≥0∞)⁻¹) ^ (m + 1) + other := by
      rw [mul_add, add_left_comm, ← pow_succ', ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
    cases bad <;> simp only [ε, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
    · exact le_of_eq hcalc
    · rw [add_comm]
      exact le_of_eq hcalc

/-- Outer-network deterministic wrapper for `step_det`. -/
theorem step_net_det {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {q : AuthGMWNetQ n}
    {s s' : AuthGMWSimState n} {sF sF' : AuthGMWState n} {rep : AuthGMWNetR}
    (hreal : ∀ ω, realNetStep κ (cap κ) C q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      PMF.pure (rep, mkRealSnap κ (cap κ) C (pivot C hH) s' sF' ω))
    (hideal : simRun cap C (simNet κ (cap κ) C q s) sF = PMF.pure ((rep, s'), sF'))
    (hInv' : Inv κ (cap κ) C hH s' sF')
    (hbud : totalBudget κ (cap κ) C (pivot C hH) (s', sF') ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_det (q := .inr (.inr (.outer q))) (rep := (Sum.inr (Sum.inl rep) : AuthGMWRealR n))
    (fun ω => (closeEval_real_net cap κ C q _).trans (by
      rw [hreal ω, PMF.pure_map]
      rfl))
    ((closeEval_ideal_net cap κ C q s sF).trans (by
      rw [hideal, PMF.pure_map]
      rfl))
    hInv' hbud

/-- Outer-network `unifBool` wrapper for `step_unif_xor` (zero shift). -/
theorem step_net_unif {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {q : AuthGMWNetQ n}
    {s : AuthGMWSimState n} {sF : AuthGMWState n}
    {rep : Bool → AuthGMWNetR} {s' : Bool → AuthGMWSimState n}
    (hreal : ∀ ω, realNetStep κ (cap κ) C q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      unifBool.eval.map fun b => (rep b, mkRealSnap κ (cap κ) C (pivot C hH) (s' b) sF ω))
    (hideal : simRun cap C (simNet κ (cap κ) C q s) sF =
      unifBool.eval.map fun b => ((rep b, s' b), sF))
    (hInv' : ∀ b, Inv κ (cap κ) C hH (s' b) sF)
    (hbud : ∀ b, totalBudget κ (cap κ) C (pivot C hH) (s' b, sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_unif_xor (q := .inr (.inr (.outer q)))
    (rep := fun b => (Sum.inr (Sum.inl (rep b)) : AuthGMWRealR n)) (fun _ => false)
    (fun ω => (closeEval_real_net cap κ C q _).trans (by
      rw [hreal ω, PMF.map_comp]
      simp only [Function.comp_def, Bool.xor_false]
      rfl))
    ((closeEval_ideal_net cap κ C q s sF).trans (by
      rw [hideal, PMF.map_comp]
      rfl))
    hInv' hbud

/-- Outer-network lazy-coin absorption wrapper for `step_absorb`. -/
theorem step_net_absorb {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {q : AuthGMWNetQ n}
    {s s' : AuthGMWSimState n} {sF : AuthGMWState n} {rep : AuthGMWNetR}
    (key : CoinKey n κ (cap κ))
    (hreal : ∀ ω, realNetStep κ (cap κ) C q (mkRealSnap κ (cap κ) C (pivot C hH) s sF ω) =
      unifBool.eval.map fun b =>
        (rep, mkRealSnap κ (cap κ) C (pivot C hH) s' sF (Function.update ω key b)))
    (hideal : simRun cap C (simNet κ (cap κ) C q s) sF = PMF.pure ((rep, s'), sF))
    (hInv' : Inv κ (cap κ) C hH s' sF)
    (hbud : totalBudget κ (cap κ) C (pivot C hH) (s', sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_absorb (q := .inr (.inr (.outer q))) (rep := (Sum.inr (Sum.inl rep) : AuthGMWRealR n)) key
    (fun ω => (closeEval_real_net cap κ C q _).trans (by
      rw [hreal ω, PMF.map_comp]
      rfl))
    ((closeEval_ideal_net cap κ C q s sF).trans (by
      rw [hideal, PMF.pure_map]
      rfl))
    hInv' hbud

/-- Outer-network lazy-coin reveal wrapper for `step_reveal_xor`. -/
theorem step_net_reveal_xor {cap : ℕ → ℕ} {κ : ℕ} {C : Finset (Fin n)}
    {hH : (Finset.univ \ C).Nonempty} {q : AuthGMWNetQ n}
    {s : AuthGMWSimState n} {sF : AuthGMWState n}
    {rep : Bool → AuthGMWNetR} {s' : Bool → AuthGMWSimState n}
    (key : CoinKey n κ (cap κ)) (shift : Coins n κ (cap κ) → Bool)
    (hreal : ∀ ω b, realNetStep κ (cap κ) C q
        (mkRealSnap κ (cap κ) C (pivot C hH) s sF (Function.update ω key b)) =
      PMF.pure (rep (b ^^ shift ω),
        mkRealSnap κ (cap κ) C (pivot C hH) (s' (b ^^ shift ω)) sF ω))
    (hideal : simRun cap C (simNet κ (cap κ) C q s) sF =
      unifBool.eval.map fun z => ((rep z, s' z), sF))
    (hInv' : ∀ z, Inv κ (cap κ) C hH (s' z) sF)
    (hbud : ∀ z, totalBudget κ (cap κ) C (pivot C hH) (s' z, sF) ≤
      totalBudget κ (cap κ) C (pivot C hH) (s, sF)) :
    StepOK cap κ C hH (.inr (.inr (.outer q))) s sF :=
  step_reveal_xor (q := .inr (.inr (.outer q)))
    (rep := fun z => (Sum.inr (Sum.inl (rep z)) : AuthGMWRealR n)) key shift
    (fun ω b => (closeEval_real_net cap κ C q _).trans (by
      rw [hreal ω b, PMF.pure_map]
      rfl))
    ((closeEval_ideal_net cap κ C q s sF).trans (by
      rw [hideal, PMF.map_comp]
      rfl))
    hInv' hbud

end Combinators

end Cslib.Crypto.Protocols.UC.AuthGMWSim

end
