/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMul
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# Auxiliary Slot Layout and Algebraic Lemmas for `hComMulProtocol`

This module defines the parameter schedule, disjoint `fHComAnd` auxiliary slot layout, linear
opening lists, and pure Boolean/XOR completeness and soundness identities used by the cross-party
committed-multiplication protocol `hComMulProtocol` and its UC simulation proofs.

## Main definitions

* `Cslib.Crypto.Protocols.UC.mulCheckReps`, `mulOTLen`, `mulSlotStride`, `mulExtCap`:
  polynomial parameters (`K = κ + 1`, `L = 2 * K + 1`, per-session stride, and extended capacity).
* `Cslib.Crypto.Protocols.UC.slotR`, `slotMaskR`, `slotMaskU`, `slotChoiceC`, `slotRecvV`:
  pairwise disjoint auxiliary `fHComAnd` slots `≥ cap κ` for banks `0` and `1`.
* `Cslib.Crypto.Protocols.UC.linY1`, `linA1`, `linY2`, `linA2`, `linB2`, `linD`, `linE`,
  `linCheckU`, `linCheckV`: linear-opening index lists for checks and Beaver consumption.
* `Cslib.Crypto.Protocols.UC.xorRange`, `allNat`: finite XOR and universal-check helpers.
* `Cslib.Crypto.Protocols.UC.MulOTSID`, `MulNetQ`, `MulNetR`, `MulP0State`, `MulP1State`,
  `HComMulHybridState`: OT session identifiers, outer network ports, and isolated party states.

## Main results

* `Cslib.Crypto.Protocols.UC.mulOTLen_polynomiallyBounded`,
  `Cslib.Crypto.Protocols.UC.mulExtCap_polynomiallyBounded`: polynomial bounds on parameters.
* `Cslib.Crypto.Protocols.UC.slotR_lt`, `slotMaskR_lt`, `slotMaskU_lt`, `slotChoiceC_lt`,
  `slotRecvV_lt` and `*_ge`, `*_inj`, `*_ne_*`: exact range, injectivity, and disjointness.
* `Cslib.Crypto.Protocols.UC.xorBits_linY1` … `xorBits_linCheckV`: closed-form XOR evaluations.
* `Cslib.Crypto.Protocols.UC.beaver_complete`: exact algebraic Beaver multiplication identity.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

open Polynomial

/-! ### Parameters, disjoint auxiliary slot layout, and linear combinations -/

/-- Number of check masks per side and number of OT sessions per multiplication: `K = κ + 1 ≥ 1`.
-/
def mulCheckReps (κ : ℕ) : ℕ := κ + 1

/-- String-OT bit width `2 * (κ + 1) + 1` (1 target bit + `K` check-1 masks + `K` check-2 masks).
-/
def mulOTLen (κ : ℕ) : ℕ := 2 * mulCheckReps κ + 1

/-- Auxiliary `fHComAnd` slot stride per multiplication session `mId`. -/
def mulSlotStride (κ : ℕ) : ℕ := 1 + mulCheckReps κ * (2 * mulOTLen κ)

/-- Extended `fHComAnd` capacity: `cap κ` user slots plus `mulSlotStride κ` auxiliary slots per
multiplication session `mId < cap κ`. -/
def mulExtCap (cap : ℕ → ℕ) (κ : ℕ) : ℕ := cap κ + cap κ * mulSlotStride κ

/-- Shared random mask slot `R` (bank `0`) for multiplication `mId`. -/
def slotR (c κ mId : ℕ) : ℕ := c + mId * mulSlotStride κ

/-- Check mask slot `r_{t+1}^{(j)}` (`t < 2 * K`, bank `0`) for `(mId, j)`. -/
def slotMaskR (c κ mId j t : ℕ) : ℕ :=
  slotR c κ mId + 1 + j * (2 * mulOTLen κ) + t

/-- OT mask slot `u_t^{(j)}` (`t < 2 * K + 1`, bank `0`) for `(mId, j)`. -/
def slotMaskU (c κ mId j t : ℕ) : ℕ :=
  slotR c κ mId + 1 + j * (2 * mulOTLen κ) + 2 * mulCheckReps κ + t

/-- Choice bit slot `c^{(j)}` (bank `1`) for `(mId, j)`. -/
def slotChoiceC (c κ mId j : ℕ) : ℕ :=
  slotR c κ mId + 1 + j * (2 * mulOTLen κ)

/-- Received OT bit slot `v_t^{(j)}` (`t < 2 * K + 1`, bank `1`) for `(mId, j)`. -/
def slotRecvV (c κ mId j t : ℕ) : ℕ :=
  slotR c κ mId + 1 + j * (2 * mulOTLen κ) + 1 + t

/-- Sub-check 1 (`t < K`) `y_t = r_{t+1}^{(j)} ⊕ (e ∧ R)` opening list (bank `0`). -/
def linY1 (c κ mId j t : ℕ) (e : Bool) : List ℕ :=
  slotMaskR c κ mId j t :: (if e then [slotR c κ mId] else [])

/-- Sub-check 1 (`t < K`) `A_t = u_{t+1}^{(j)} ⊕ (e ∧ u_0^{(j)})` opening list (bank `0`). -/
def linA1 (c κ mId j t : ℕ) (e : Bool) : List ℕ :=
  slotMaskU c κ mId j (t + 1) :: (if e then [slotMaskU c κ mId j 0] else [])

/-- Sub-check 2 (`t < K`) `y_t = r_{K+t+1}^{(j)} ⊕ (e ∧ R)` opening list (bank `0`). -/
def linY2 (c κ mId j t : ℕ) (e : Bool) : List ℕ :=
  slotMaskR c κ mId j (mulCheckReps κ + t) :: (if e then [slotR c κ mId] else [])

/-- Sub-check 2 (`t < K`) `A_t = u_{K+t+1}^{(j)} ⊕ (e ∧ u_0^{(j)})` opening list (bank `0`). -/
def linA2 (c κ mId j t : ℕ) (e : Bool) : List ℕ :=
  slotMaskU c κ mId j (mulCheckReps κ + t + 1) :: (if e then [slotMaskU c κ mId j 0] else [])

/-- Sub-check 2 (`t < K`) `B_t = v_{K+t+1}^{(j)} ⊕ (e ∧ v_0^{(j)}) ⊕ (y ∧ c^{(j)})` opening list
(bank `1`). -/
def linB2 (c κ mId j t : ℕ) (e y : Bool) : List ℕ :=
  slotRecvV c κ mId j (mulCheckReps κ + t + 1) ::
    ((if e then [slotRecvV c κ mId j 0] else []) ++ (if y then [slotChoiceC c κ mId j] else []))

/-- Beaver masked-input opening `d = R ⊕ a` (bank `0`). -/
def linD (c κ mId idA : ℕ) : List ℕ := [slotR c κ mId, idA]

/-- Beaver masked-input opening `e = (⨁_{j < K} c^{(j)}) ⊕ b` (bank `1`). -/
def linE (c κ mId idB : ℕ) : List ℕ :=
  (List.range (mulCheckReps κ)).map (slotChoiceC c κ mId) ++ [idB]

/-- Beaver output-share check `U ⊕ (e ∧ R) ⊕ idU` (bank `0`, must equal `d ∧ e`). -/
def linCheckU (c κ mId idU : ℕ) (e : Bool) : List ℕ :=
  (List.range (mulCheckReps κ)).map (fun j => slotMaskU c κ mId j 0) ++
    (if e then [slotR c κ mId] else []) ++ [idU]

/-- Beaver output-share check `V ⊕ (d ∧ C) ⊕ idV` (bank `1`, must equal `false`). -/
def linCheckV (c κ mId idV : ℕ) (d : Bool) : List ℕ :=
  (List.range (mulCheckReps κ)).map (fun j => slotRecvV c κ mId j 0) ++
    (if d then (List.range (mulCheckReps κ)).map (slotChoiceC c κ mId) else []) ++ [idV]

/-- Pure XOR of `f 0, …, f (k - 1)`. -/
def xorRange (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | k + 1 => xorRange f k ^^ f k

/-- Decidable check that `f j = true` for all `j < k`. -/
def allNat (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k + 1 => allNat f k && f k

/-! ### Polynomial bounds and slot-range lemmas -/

theorem mulOTLen_polynomiallyBounded : PolynomiallyBounded mulOTLen := by
  unfold mulOTLen mulCheckReps
  fun_prop

theorem mulExtCap_polynomiallyBounded {cap : ℕ → ℕ} (hcap : PolynomiallyBounded cap) :
    PolynomiallyBounded (mulExtCap cap) := by
  unfold mulExtCap mulSlotStride mulOTLen mulCheckReps
  fun_prop

theorem c_le_slotR (c κ mId : ℕ) : c ≤ slotR c κ mId := by
  unfold slotR; omega

theorem c_le_slotMaskR (c κ mId j t : ℕ) : c ≤ slotMaskR c κ mId j t := by
  unfold slotMaskR slotR; omega

theorem c_le_slotMaskU (c κ mId j t : ℕ) : c ≤ slotMaskU c κ mId j t := by
  unfold slotMaskU slotR; omega

theorem c_le_slotChoiceC (c κ mId j : ℕ) : c ≤ slotChoiceC c κ mId j := by
  unfold slotChoiceC slotR; omega

theorem c_le_slotRecvV (c κ mId j t : ℕ) : c ≤ slotRecvV c κ mId j t := by
  unfold slotRecvV slotR; omega

/-- Total offset `1 + (j * (2 * mulOTLen κ) + off)` inside a slot stays below `mulSlotStride κ`. -/
theorem stride_block_lt {κ j off : ℕ} (hj : j < mulCheckReps κ)
    (hoff : off < 2 * mulOTLen κ) : 1 + (j * (2 * mulOTLen κ) + off) < mulSlotStride κ := by
  have h := Nat.mul_add_lt_mul_of_lt_of_lt hj hoff
  rw [Nat.mul_comm (2 * mulOTLen κ) j] at h
  unfold mulSlotStride
  omega

private theorem slot_offset_lt {c κ mId off : ℕ} (hm : mId < c) (hoff : off < mulSlotStride κ) :
    slotR c κ mId + off < c + c * mulSlotStride κ := by
  have h := Nat.mul_add_lt_mul_of_lt_of_lt hm hoff
  rw [Nat.mul_comm (mulSlotStride κ) mId] at h
  unfold slotR
  omega

theorem slotR_lt {c κ mId : ℕ} (hm : mId < c) : slotR c κ mId < c + c * mulSlotStride κ := by
  have h := slot_offset_lt hm (show 0 < mulSlotStride κ by unfold mulSlotStride; omega)
  omega

theorem slotMaskR_lt {c κ mId j t : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < 2 * mulCheckReps κ) :
    slotMaskR c κ mId j t < c + c * mulSlotStride κ := by
  have h := slot_offset_lt hm (stride_block_lt hj
    (show t < 2 * mulOTLen κ by unfold mulOTLen; omega))
  unfold slotMaskR; omega

theorem slotMaskU_lt {c κ mId j t : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < mulOTLen κ) :
    slotMaskU c κ mId j t < c + c * mulSlotStride κ := by
  have h := slot_offset_lt hm (stride_block_lt hj
    (show 2 * mulCheckReps κ + t < 2 * mulOTLen κ by unfold mulOTLen at ht ⊢; omega))
  unfold slotMaskU; omega

theorem slotChoiceC_lt {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ) :
    slotChoiceC c κ mId j < c + c * mulSlotStride κ := by
  have h := slot_offset_lt hm (stride_block_lt hj
    (show 0 < 2 * mulOTLen κ by unfold mulOTLen; omega))
  unfold slotChoiceC; omega

theorem slotRecvV_lt {c κ mId j t : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    (ht : t < mulOTLen κ) :
    slotRecvV c κ mId j t < c + c * mulSlotStride κ := by
  have h := slot_offset_lt hm (stride_block_lt hj
    (show 1 + t < 2 * mulOTLen κ by unfold mulOTLen at ht ⊢; omega))
  unfold slotRecvV; omega

/-! ### Auxiliary slot injectivity and disjointness -/

theorem slotR_inj {c κ m₁ m₂ : ℕ} (h : slotR c κ m₁ = slotR c κ m₂) : m₁ = m₂ := by
  unfold slotR at h
  have hpos : 0 < mulSlotStride κ := by unfold mulSlotStride; omega
  exact Nat.eq_of_mul_eq_mul_right hpos (by omega)

private theorem slotR_ne_slotBlock (c : ℕ) {κ : ℕ} (m₁ m₂ : ℕ) {j off : ℕ}
    (hj : j < mulCheckReps κ) (hoff : off < 2 * mulOTLen κ) :
    slotR c κ m₁ ≠ slotR c κ m₂ + 1 + j * (2 * mulOTLen κ) + off := fun h => by
  have heq : m₁ * mulSlotStride κ + 0 =
      m₂ * mulSlotStride κ + (1 + (j * (2 * mulOTLen κ) + off)) := by
    unfold slotR at h; omega
  have := (Nat.mul_add_inj_right (by unfold mulSlotStride; omega) (stride_block_lt hj hoff) heq).2
  omega

private theorem slotBlock_inj (c : ℕ) {κ : ℕ} (m₁ m₂ : ℕ) {j₁ j₂ o₁ o₂ : ℕ}
    (hj₁ : j₁ < mulCheckReps κ) (ho₁ : o₁ < 2 * mulOTLen κ)
    (hj₂ : j₂ < mulCheckReps κ) (ho₂ : o₂ < 2 * mulOTLen κ)
    (h : slotR c κ m₁ + 1 + j₁ * (2 * mulOTLen κ) + o₁ =
      slotR c κ m₂ + 1 + j₂ * (2 * mulOTLen κ) + o₂) :
    m₁ = m₂ ∧ j₁ = j₂ ∧ o₁ = o₂ := by
  have heq : m₁ * mulSlotStride κ + (1 + (j₁ * (2 * mulOTLen κ) + o₁)) =
      m₂ * mulSlotStride κ + (1 + (j₂ * (2 * mulOTLen κ) + o₂)) := by
    unfold slotR at h; omega
  have ⟨hm, hmid⟩ :=
    Nat.mul_add_inj_right (stride_block_lt hj₁ ho₁) (stride_block_lt hj₂ ho₂) heq
  have ⟨hj, ho⟩ := Nat.mul_add_inj_right ho₁ ho₂
    (show j₁ * (2 * mulOTLen κ) + o₁ = j₂ * (2 * mulOTLen κ) + o₂ by omega)
  exact ⟨hm, hj, ho⟩

theorem slotR_ne_slotMaskR {c κ m₁ m₂ j t : ℕ} (hj : j < mulCheckReps κ)
    (ht : t < 2 * mulCheckReps κ) : slotR c κ m₁ ≠ slotMaskR c κ m₂ j t :=
  slotR_ne_slotBlock c m₁ m₂ hj (by unfold mulOTLen; omega)

theorem slotR_ne_slotMaskU {c κ m₁ m₂ j t : ℕ} (hj : j < mulCheckReps κ)
    (ht : t < mulOTLen κ) : slotR c κ m₁ ≠ slotMaskU c κ m₂ j t := fun h =>
  slotR_ne_slotBlock c m₁ m₂ (off := 2 * mulCheckReps κ + t) hj (by unfold mulOTLen at ht ⊢; omega)
    (by unfold slotMaskU at h; omega)

theorem slotMaskR_ne_slotMaskU {c κ m₁ m₂ j₁ j₂ t₁ t₂ : ℕ}
    (hj₁ : j₁ < mulCheckReps κ) (ht₁ : t₁ < 2 * mulCheckReps κ)
    (hj₂ : j₂ < mulCheckReps κ) (ht₂ : t₂ < mulOTLen κ) :
    slotMaskR c κ m₁ j₁ t₁ ≠ slotMaskU c κ m₂ j₂ t₂ := fun h => by
  have ⟨_, _, ho⟩ := slotBlock_inj c m₁ m₂ (o₁ := t₁) (o₂ := 2 * mulCheckReps κ + t₂) hj₁
    (by unfold mulOTLen; omega) hj₂ (by unfold mulOTLen at ht₂ ⊢; omega)
    (by unfold slotMaskR slotMaskU at h; omega)
  omega

theorem slotMaskR_inj {c κ m₁ m₂ j₁ j₂ t₁ t₂ : ℕ}
    (hj₁ : j₁ < mulCheckReps κ) (ht₁ : t₁ < 2 * mulCheckReps κ)
    (hj₂ : j₂ < mulCheckReps κ) (ht₂ : t₂ < 2 * mulCheckReps κ)
    (h : slotMaskR c κ m₁ j₁ t₁ = slotMaskR c κ m₂ j₂ t₂) :
    m₁ = m₂ ∧ j₁ = j₂ ∧ t₁ = t₂ :=
  slotBlock_inj c m₁ m₂ hj₁ (by unfold mulOTLen; omega) hj₂ (by unfold mulOTLen; omega) h

theorem slotMaskU_inj {c κ m₁ m₂ j₁ j₂ t₁ t₂ : ℕ}
    (hj₁ : j₁ < mulCheckReps κ) (ht₁ : t₁ < mulOTLen κ)
    (hj₂ : j₂ < mulCheckReps κ) (ht₂ : t₂ < mulOTLen κ)
    (h : slotMaskU c κ m₁ j₁ t₁ = slotMaskU c κ m₂ j₂ t₂) :
    m₁ = m₂ ∧ j₁ = j₂ ∧ t₁ = t₂ := by
  have ⟨hm, hj, ho⟩ := slotBlock_inj c m₁ m₂ (o₁ := 2 * mulCheckReps κ + t₁)
    (o₂ := 2 * mulCheckReps κ + t₂) hj₁ (by unfold mulOTLen at ht₁ ⊢; omega) hj₂
    (by unfold mulOTLen at ht₂ ⊢; omega) (by unfold slotMaskU at h; omega)
  exact ⟨hm, hj, by omega⟩

theorem slotChoiceC_ne_slotRecvV {c κ m₁ m₂ j₁ j₂ t : ℕ}
    (hj₁ : j₁ < mulCheckReps κ) (hj₂ : j₂ < mulCheckReps κ) (ht : t < mulOTLen κ) :
    slotChoiceC c κ m₁ j₁ ≠ slotRecvV c κ m₂ j₂ t := fun h => by
  have ⟨_, _, ho⟩ := slotBlock_inj c m₁ m₂ (o₁ := 0) (o₂ := 1 + t) hj₁
    (by unfold mulOTLen mulCheckReps; omega) hj₂ (by unfold mulOTLen at ht ⊢; omega)
    (by unfold slotChoiceC slotRecvV at h; omega)
  omega

theorem slotChoiceC_inj {c κ m₁ m₂ j₁ j₂ : ℕ}
    (hj₁ : j₁ < mulCheckReps κ) (hj₂ : j₂ < mulCheckReps κ)
    (h : slotChoiceC c κ m₁ j₁ = slotChoiceC c κ m₂ j₂) : m₁ = m₂ ∧ j₁ = j₂ :=
  have ⟨hm, hj, _⟩ := slotBlock_inj c m₁ m₂ (o₁ := 0) (o₂ := 0) hj₁
    (by unfold mulOTLen mulCheckReps; omega) hj₂ (by unfold mulOTLen mulCheckReps; omega)
    (by unfold slotChoiceC at h; omega)
  ⟨hm, hj⟩

theorem slotRecvV_inj {c κ m₁ m₂ j₁ j₂ t₁ t₂ : ℕ}
    (hj₁ : j₁ < mulCheckReps κ) (ht₁ : t₁ < mulOTLen κ)
    (hj₂ : j₂ < mulCheckReps κ) (ht₂ : t₂ < mulOTLen κ)
    (h : slotRecvV c κ m₁ j₁ t₁ = slotRecvV c κ m₂ j₂ t₂) :
    m₁ = m₂ ∧ j₁ = j₂ ∧ t₁ = t₂ := by
  have ⟨hm, hj, ho⟩ := slotBlock_inj c m₁ m₂ (o₁ := 1 + t₁) (o₂ := 1 + t₂) hj₁
    (by unfold mulOTLen at ht₁ ⊢; omega) hj₂ (by unfold mulOTLen at ht₂ ⊢; omega)
    (by unfold slotRecvV at h; omega)
  exact ⟨hm, hj, by omega⟩

/-! ### Protocol linear-opening lists are never pure user-slot lists -/

private theorem all_lt_cons_false {c a : ℕ} {l : List ℕ} (ha : c ≤ a) :
    (a :: l).all (· < c) = false := by
  simp only [List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
  exact Or.inl ha

theorem linY1_not_user (c κ mId j t : ℕ) (e : Bool) : (linY1 c κ mId j t e).all (· < c) = false :=
  all_lt_cons_false (c_le_slotMaskR c κ mId j t)

theorem linA1_not_user (c κ mId j t : ℕ) (e : Bool) : (linA1 c κ mId j t e).all (· < c) = false :=
  all_lt_cons_false (c_le_slotMaskU c κ mId j (t + 1))

theorem linY2_not_user (c κ mId j t : ℕ) (e : Bool) : (linY2 c κ mId j t e).all (· < c) = false :=
  all_lt_cons_false (c_le_slotMaskR c κ mId j (mulCheckReps κ + t))

theorem linA2_not_user (c κ mId j t : ℕ) (e : Bool) : (linA2 c κ mId j t e).all (· < c) = false :=
  all_lt_cons_false (c_le_slotMaskU c κ mId j (mulCheckReps κ + t + 1))

theorem linB2_not_user (c κ mId j t : ℕ) (e y : Bool) :
    (linB2 c κ mId j t e y).all (· < c) = false :=
  all_lt_cons_false (c_le_slotRecvV c κ mId j (mulCheckReps κ + t + 1))

theorem linD_not_user (c κ mId idA : ℕ) : (linD c κ mId idA).all (· < c) = false :=
  all_lt_cons_false (c_le_slotR c κ mId)

private theorem all_lt_of_head?_ge {c a : ℕ} {l : List ℕ} (hh : l.head? = some a) (ha : c ≤ a) :
    l.all (· < c) = false := by
  cases l with
  | nil => cases hh
  | cons x xs =>
    cases hh
    exact all_lt_cons_false ha

/-- Head slot index of `linE`. -/
theorem linE_head (c κ m idB : ℕ) : (linE c κ m idB).head? = some (slotChoiceC c κ m 0) := by
  simp [linE, mulCheckReps, List.range_succ_eq_map]

/-- Head slot index of `linCheckU`. -/
theorem linCheckU_head (c κ m idU : ℕ) (e : Bool) :
    (linCheckU c κ m idU e).head? = some (slotMaskU c κ m 0 0) := by
  simp [linCheckU, mulCheckReps, List.range_succ_eq_map]

/-- Head slot index of `linCheckV`. -/
theorem linCheckV_head (c κ m idV : ℕ) (d : Bool) :
    (linCheckV c κ m idV d).head? = some (slotRecvV c κ m 0 0) := by
  simp [linCheckV, mulCheckReps, List.range_succ_eq_map]

theorem linE_not_user (c κ mId idB : ℕ) : (linE c κ mId idB).all (· < c) = false :=
  all_lt_of_head?_ge (linE_head c κ mId idB) (c_le_slotChoiceC c κ mId 0)

theorem linCheckU_not_user (c κ mId idU : ℕ) (e : Bool) :
    (linCheckU c κ mId idU e).all (· < c) = false :=
  all_lt_of_head?_ge (linCheckU_head c κ mId idU e) (c_le_slotMaskU c κ mId 0 0)

theorem linCheckV_not_user (c κ mId idV : ℕ) (d : Bool) :
    (linCheckV c κ mId idV d).all (· < c) = false :=
  all_lt_of_head?_ge (linCheckV_head c κ mId idV d) (c_le_slotRecvV c κ mId 0 0)

/-- `linD` and `linCheckU` never coincide as opening lists. -/
theorem linD_ne_linCheckU (c κ m₁ idA m₂ idU : ℕ) (e : Bool) :
    linD c κ m₁ idA ≠ linCheckU c κ m₂ idU e := fun heq => by
  have hh := congrArg List.head? heq
  rw [linCheckU_head, show (linD c κ m₁ idA).head? = some (slotR c κ m₁) by simp [linD],
    Option.some.injEq] at hh
  exact slotR_ne_slotMaskU (Nat.succ_pos κ) (Nat.succ_pos _) hh

/-- `linE` and `linCheckV` never coincide as opening lists. -/
theorem linE_ne_linCheckV (c κ m₁ idB m₂ idV : ℕ) (d : Bool) :
    linE c κ m₁ idB ≠ linCheckV c κ m₂ idV d := fun heq => by
  have hh := congrArg List.head? heq
  rw [linE_head, linCheckV_head, Option.some.injEq] at hh
  exact slotChoiceC_ne_slotRecvV (Nat.succ_pos κ) (Nat.succ_pos κ) (Nat.succ_pos _) hh

/-- Unpacks the slot range bounds from `sp.inBounds c = true`. -/
theorem mulSpec_bounds {c : ℕ} {sp : MulSpec} (h : sp.inBounds c = true) :
    sp.idA < c ∧ sp.idB < c ∧ sp.idU < c ∧ sp.idV < c := by
  simp only [MulSpec.inBounds, decide_eq_true_eq] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ### `xorRange`, `allNat`, `xorBits`, and algebraic completeness/soundness laws -/

theorem allNat_eq_true_iff (f : ℕ → Bool) (k : ℕ) :
    allNat f k = true ↔ ∀ j < k, f j = true := by
  induction k with
  | zero => simp [allNat]
  | succ k ih =>
    simp only [allNat, Bool.and_eq_true, ih]
    exact ⟨fun ⟨h1, h2⟩ j hj => by rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl <;> grind,
      fun h => ⟨fun j hj => h j (Nat.lt_succ_of_lt hj), h k (Nat.lt_succ_self k)⟩⟩

theorem xorRange_congr {f g : ℕ → Bool} {k : ℕ} (h : ∀ j < k, f j = g j) :
    xorRange f k = xorRange g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem xorRange_xor (f g : ℕ → Bool) (k : ℕ) :
    xorRange (fun j => f j ^^ g j) k = (xorRange f k ^^ xorRange g k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorRange, ih]
    cases xorRange f k <;> cases xorRange g k <;> cases f k <;> cases g k <;> rfl

theorem xorRange_and_left (b : Bool) (f : ℕ → Bool) (k : ℕ) :
    xorRange (fun j => b && f j) k = (b && xorRange f k) := by
  induction k with
  | zero => cases b <;> rfl
  | succ k ih =>
    simp only [xorRange, ih]
    cases b <;> cases xorRange f k <;> cases f k <;> rfl

theorem xorBits_nil (bits : ℕ → Option Bool) : xorBits bits [] = false := rfl

theorem xorBits_singleton (bits : ℕ → Option Bool) (a : ℕ) :
    xorBits bits [a] = (bits a).getD false := by
  simp [xorBits]

theorem xorBits_cons (bits : ℕ → Option Bool) (a : ℕ) (l : List ℕ) :
    xorBits bits (a :: l) = ((bits a).getD false ^^ xorBits bits l) := by
  have h := xorBits_append bits [a] l
  simpa only [List.singleton_append, xorBits_singleton] using h

theorem xorBits_map_range (bits : ℕ → Option Bool) (f : ℕ → ℕ) (k : ℕ) :
    xorBits bits ((List.range k).map f) = xorRange (fun j => (bits (f j)).getD false) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, xorBits_append, ih, List.map_singleton,
      xorBits_singleton, xorRange]

theorem xorBits_linY1 (bits : ℕ → Option Bool) (c κ mId j t : ℕ) (e : Bool) :
    xorBits bits (linY1 c κ mId j t e) =
      ((bits (slotMaskR c κ mId j t)).getD false ^^ (e && (bits (slotR c κ mId)).getD false)) := by
  cases e <;> simp [linY1, xorBits_cons, xorBits_nil]

theorem xorBits_linA1 (bits : ℕ → Option Bool) (c κ mId j t : ℕ) (e : Bool) :
    xorBits bits (linA1 c κ mId j t e) =
      ((bits (slotMaskU c κ mId j (t + 1))).getD false ^^
        (e && (bits (slotMaskU c κ mId j 0)).getD false)) := by
  cases e <;> simp [linA1, xorBits_cons, xorBits_nil]

theorem xorBits_linY2 (bits : ℕ → Option Bool) (c κ mId j t : ℕ) (e : Bool) :
    xorBits bits (linY2 c κ mId j t e) =
      ((bits (slotMaskR c κ mId j (mulCheckReps κ + t))).getD false ^^
        (e && (bits (slotR c κ mId)).getD false)) := by
  cases e <;> simp [linY2, xorBits_cons, xorBits_nil]

theorem xorBits_linA2 (bits : ℕ → Option Bool) (c κ mId j t : ℕ) (e : Bool) :
    xorBits bits (linA2 c κ mId j t e) =
      ((bits (slotMaskU c κ mId j (mulCheckReps κ + t + 1))).getD false ^^
        (e && (bits (slotMaskU c κ mId j 0)).getD false)) := by
  cases e <;> simp [linA2, xorBits_cons, xorBits_nil]

theorem xorBits_linB2 (bits : ℕ → Option Bool) (c κ mId j t : ℕ) (e y : Bool) :
    xorBits bits (linB2 c κ mId j t e y) =
      (((bits (slotRecvV c κ mId j (mulCheckReps κ + t + 1))).getD false ^^
        (e && (bits (slotRecvV c κ mId j 0)).getD false)) ^^
        (y && (bits (slotChoiceC c κ mId j)).getD false)) := by
  cases e <;> cases y <;> simp [linB2, xorBits_cons, xorBits_nil]

theorem xorBits_linD (bits : ℕ → Option Bool) (c κ mId idA : ℕ) :
    xorBits bits (linD c κ mId idA) =
      ((bits (slotR c κ mId)).getD false ^^ (bits idA).getD false) := by
  simp [linD, xorBits_cons, xorBits_nil]

theorem xorBits_linE (bits : ℕ → Option Bool) (c κ mId idB : ℕ) :
    xorBits bits (linE c κ mId idB) =
      (xorRange (fun j => (bits (slotChoiceC c κ mId j)).getD false) (mulCheckReps κ) ^^
        (bits idB).getD false) := by
  simp only [linE, xorBits_append, xorBits_map_range, xorBits_singleton]

theorem xorBits_linCheckU (bits : ℕ → Option Bool) (c κ mId idU : ℕ) (e : Bool) :
    xorBits bits (linCheckU c κ mId idU e) =
      ((xorRange (fun j => (bits (slotMaskU c κ mId j 0)).getD false) (mulCheckReps κ) ^^
        (e && (bits (slotR c κ mId)).getD false)) ^^ (bits idU).getD false) := by
  cases e <;>
    simp [linCheckU, xorBits_append, xorBits_map_range, xorBits_cons, xorBits_nil]

theorem xorBits_linCheckV (bits : ℕ → Option Bool) (c κ mId idV : ℕ) (d : Bool) :
    xorBits bits (linCheckV c κ mId idV d) =
      ((xorRange (fun j => (bits (slotRecvV c κ mId j 0)).getD false) (mulCheckReps κ) ^^
        (d && xorRange (fun j => (bits (slotChoiceC c κ mId j)).getD false) (mulCheckReps κ))) ^^
        (bits idV).getD false) := by
  cases d <;>
    simp [linCheckV, xorBits_append, xorBits_map_range, xorBits_singleton]

/-- Exact Beaver multiplication identity: if `U ^^ V = R && C`, `d = a ^^ R`, and `e = b ^^ C`,
then `(U ^^ (e && R) ^^ (d && e)) ^^ (V ^^ (d && C)) = (a && b)`. -/
theorem beaver_complete {a b R C U V : Bool} (hcorr : (U ^^ V) = (R && C)) :
    let d := a ^^ R
    let e := b ^^ C
    (((U ^^ (e && R)) ^^ (d && e)) ^^ (V ^^ (d && C))) = (a && b) := by
  cases a <;> cases b <;> cases R <;> cases C <;> cases U <;> cases V <;> simp_all

/-! ### Protocol network ports and isolated per-party states -/

/-- Session ID for the string-OT subroutine: binds the multiplication specification `spec` to the
multiplication index `mId` and repetition index `rep`. -/
structure MulOTSID : Type where
  /-- Multiplication slot specification shared by both parties. -/
  spec : MulSpec
  /-- Multiplication session index (`mId < cap`). -/
  mId : ℕ
  /-- Cut-and-choose / consistency-check repetition index (`rep < mulCheckReps κ`). -/
  rep : ℕ
  deriving DecidableEq, Repr

/-- Outer network queries of `hComMulHybrid` (each activates strictly one party). -/
inductive MulNetQ : Type
  | initR (mId : ℕ)
  | startOT0 (mId j : ℕ)
  | startOT1 (mId j : ℕ)
  | commitOT1 (mId j : ℕ)
  | check0Com (mId j : ℕ)
  | sendChal1 (mId j : ℕ)
  | respondChal1 (mId j : ℕ) (es : List Bool)
  | verifyChal1 (mId j : ℕ)
  | sendChal2 (mId j : ℕ)
  | respondChal2 (mId j : ℕ) (es : List Bool)
  | verifyChal2 (mId j : ℕ)
  | openD (mId : ℕ)
  | openE (mId : ℕ)
  | commitU (mId : ℕ)
  | commitV (mId : ℕ)
  | finish0 (mId : ℕ)
  | finish1 (mId : ℕ)
  | abortParty (mId : ℕ) (party : Fin 2)
  deriving DecidableEq, Repr

/-- Outer network replies of `hComMulHybrid`. -/
inductive MulNetR : Type
  | challenge (es : Option (List Bool))
  | ack
  deriving DecidableEq, Repr

/-- Isolated private state of honest party `0` in `hComMulHybrid`. -/
structure MulP0State : Type where
  /-- Committed user bits (`< cap κ`), updated on `.commit` and `commitU`. -/
  bits : ℕ → Option Bool := fun _ => none
  /-- Write-once multiplication request for `mId`. -/
  req : ℕ → Option MulSpec := fun _ => none
  /-- Shared random mask `R` committed at `slotR` for `mId`. -/
  rBit : ℕ → Option Bool := fun _ => none
  /-- Per-session OT randomness `(rMasks[0..2K-1], uMasks[0..2K])` for `(mId, j)`. -/
  otData : ℕ → ℕ → Option (List Bool × List Bool) := fun _ _ => none
  /-- Whether party `0` already responded to Sub-check 1 on `(mId, j)`. -/
  chal1Done : ℕ → ℕ → Bool := fun _ _ => false
  /-- Party `0`'s Sub-check 2 challenge vector `e^{(0, j)}` of length `K`. -/
  chal2 : ℕ → ℕ → Option (List Bool) := fun _ _ => none
  /-- Verification status of Sub-check 2 on `(mId, j)` (`some true` = passed). -/
  sessOk : ℕ → ℕ → Option Bool := fun _ _ => none
  /-- Opened Beaver mask `d = a ^^ R` for `mId`. -/
  beaverD : ℕ → Option Bool := fun _ => none
  /-- Committed Beaver output share `u` for `mId`. -/
  beaverU : ℕ → Option Bool := fun _ => none
  /-- Final delivered output share `u` for `mId`. -/
  outShare : ℕ → Option Bool := fun _ => none
  /-- Per-session sticky abort flag for party `0`. -/
  aborted : ℕ → Bool := fun _ => false

/-- Isolated private state of honest party `1` in `hComMulHybrid`. -/
structure MulP1State : Type where
  /-- Committed user bits (`< cap κ`), updated on `.commit` and `commitV`. -/
  bits : ℕ → Option Bool := fun _ => none
  /-- Write-once multiplication request for `mId`. -/
  req : ℕ → Option MulSpec := fun _ => none
  /-- Uniform choice bit `c^{(j)}` submitted to `fotFixedLen` session `(sp, mId, j)`. -/
  choice : ℕ → ℕ → Option Bool := fun _ _ => none
  /-- Received OT output vector `v_0^{(j)}, …, v_{2K}^{(j)}` committed in `fHComAnd`. -/
  recvV : ℕ → ℕ → Option (List Bool) := fun _ _ => none
  /-- Whether party `1` verified all of party `0`'s commitments for `(mId, j)`. -/
  ready0 : ℕ → ℕ → Bool := fun _ _ => false
  /-- Party `1`'s Sub-check 1 challenge vector `e^{(1, j)}` of length `K`. -/
  chal1 : ℕ → ℕ → Option (List Bool) := fun _ _ => none
  /-- Sub-check 1 local verification outcome (`some true` = passed). -/
  check1Ok : ℕ → ℕ → Option Bool := fun _ _ => none
  /-- Sub-check 2 local verification + `B_t` opening outcome (`some true` = passed). -/
  check2Ok : ℕ → ℕ → Option Bool := fun _ _ => none
  /-- Opened Beaver mask `e = b ^^ C` for `mId`. -/
  beaverE : ℕ → Option Bool := fun _ => none
  /-- Committed Beaver output share `v` for `mId`. -/
  beaverV : ℕ → Option Bool := fun _ => none
  /-- Final delivered output share `v` for `mId`. -/
  outShare : ℕ → Option Bool := fun _ => none
  /-- Per-session sticky abort flag for party `1`. -/
  aborted : ℕ → Bool := fun _ => false

/-- Combined state of `hComMulHybrid`, pairing isolated party-`0` and party-`1` states. -/
structure HComMulHybridState : Type where
  /-- Local protocol state of party `0`. -/
  p0 : MulP0State := {}
  /-- Local protocol state of party `1`. -/
  p1 : MulP1State := {}

/-- XOR of party `0`'s `u_0^{(j)}` masks across `j < K`. -/
def p0XorU (p0 : MulP0State) (mId K : ℕ) : Bool :=
  xorRange (fun j => ((p0.otData mId j).map fun p => p.2.getD 0 false).getD false) K

/-- XOR of party `1`'s choice bits `c^{(j)}` across `j < K`. -/
def p1XorC (p1 : MulP1State) (mId K : ℕ) : Bool :=
  xorRange (fun j => (p1.choice mId j).getD false) K

/-- XOR of party `1`'s received bits `v_0^{(j)}` across `j < K`. -/
def p1XorV (p1 : MulP1State) (mId K : ℕ) : Bool :=
  xorRange (fun j => ((p1.recvV mId j).map fun vs => vs.getD 0 false).getD false) K

end Cslib.Crypto.Protocols.UC
