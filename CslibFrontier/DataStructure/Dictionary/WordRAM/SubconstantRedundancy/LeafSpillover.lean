/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.Spillover
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.Fields
import CslibFrontier.Foundations.Data.Nat.Power
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Ring

/-!
# Two-Word Leaf Spillover Arithmetic and Bitstream Slot I/O on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 3.4 and 5.2,
`arXiv:2310.20536v1`, PDF pp. 11–12 and 27–28 / printed pp. 10–11 and 26–27; [Patrascu2008],
Lemma 3). Compiles leaf spillover packing/unpacking arithmetic (`11 ≤ w`) and `0 ≤ M_sp ≤ 2 * w`-bit
bitstream slot I/O into parameter-free (`¬ReadsWidth`) `Memory.Prog` subroutines certified via
`Realizes .exact` and `Memory.FramedTriple`. The 3-limb word multiplication, 2-word Barrett
division, 2-word split/join routines, and slot wrappers over `Bitstream` are original formalization
infrastructure.

## Main definitions

* `barrettMuLo`, `barrettMuHi`, `LeafSpillParams`, `LeafSpillWord`: Barrett reciprocals and
  register records for leaf spillover packing/unpacking.
* `packLeafSpilloverGenProg`, `unpackLeafSpilloverGenProg`, `PackLeafSpilloverPre`,
  `UnpackLeafSpilloverPre`: 2-word spillover packing/unpacking subroutines and safety domains.
* `readLeafSlot`, `writeLeafSlot`, `readLeafSlotVal`, `readLeafSlotGenProg`,
  `writeLeafSlotGenProg`, `LeafSlotPre`: `0 ≤ mSp ≤ 2 * w`-bit slot operations and wrappers.

## Main results

* `packLeafSpilloverGenProg_eq_pure`, `clientResult_packLeafSpilloverGenProg`,
  `unpackLeafSpilloverGenProg_eq_pure`, `clientResult_unpackLeafSpilloverGenProg`,
  `packLeafSpillover_framedTriple`, `unpackLeafSpillover_framedTriple`,
  `realizes_packLeafSpilloverGen`, `realizes_unpackLeafSpilloverGen`: general `pure` and
  `clientResult` characterizations over `PackLeafSpilloverPre`/`UnpackLeafSpilloverPre`,
  `Memory.FramedTriple` specifications, and uniform `Realizes .exact` certificates.
* `readLeafSlot_bounds`, `readLeafSlot_congr`, `readLeafSlot_writeLeafSlot_self`,
  `readBitsAt_writeLeafSlot_of_disjoint`, `readLeafSlot_writeLeafSlot_of_disjoint`,
  `readLeafSlot_writeBitsAt_of_disjoint`, `writeLeafSlot_lt_two_pow`,
  `memoryCost_readLeafSlotGenProg`, `memoryCost_writeLeafSlotGenProg`,
  `readLeafSlotGenProg_framedTriple`, `writeLeafSlotGenProg_framedTriple`,
  `realizes_readLeafSlotGen`, `realizes_writeLeafSlotGen`: pure 2-word slot laws,
  exact memory-cost equations, `Memory.FramedTriple` specifications, and `Realizes .exact`
  certificates.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
* [M. Pătrașcu, *Succincter*][Patrascu2008]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream

private def mul1x1GenProg : ℕ × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (w, (a, b)) => do
    let c ← pure ((w + 2) / 3)
    let r ← pure (w - 2 * c)
    let c2 ← pure (2 * c)
    let maskC ← pure ((1 <<< c) - 1)
    let a₀ ← pure (a &&& maskC)
    let a₁ ← pure ((a >>> c) &&& maskC)
    let a₂ ← pure (a >>> c2)
    let b₀ ← pure (b &&& maskC)
    let b₁ ← pure ((b >>> c) &&& maskC)
    let b₂ ← pure (b >>> c2)
    let s₀ ← pure (a₀ * b₀)
    let s₁ ← pure (a₀ * b₁ + a₁ * b₀ + (s₀ >>> c))
    let s₂ ← pure (a₀ * b₂ + a₁ * b₁ + a₂ * b₀ + (s₁ >>> c))
    let d₂ ← pure (s₂ &&& maskC)
    let s₃ ← pure (a₁ * b₂ + a₂ * b₁ + (s₂ >>> c))
    let s₄ ← pure (a₂ * b₂ + (s₃ >>> c))
    pure ((s₀ &&& maskC) + ((s₁ &&& maskC) <<< c) + ((d₂ &&& ((1 <<< r) - 1)) <<< c2),
      (d₂ >>> r) + ((s₃ &&& maskC) <<< (c - r)) + (s₄ <<< (c2 - r)))

private def mul1x1 (w a b : ℕ) : ℕ × ℕ :=
  (Memory.spec 0).clientResult ⟨fun _ => 0, 0⟩ (mul1x1GenProg (w, (a, b)))
private theorem mul1x1GenProg_eq_pure (w a b : ℕ) :
    mul1x1GenProg (w, (a, b)) = pure (mul1x1 w a b) := rfl

private theorem three_limb_decomp {w a : ℕ} (ha : a < 2 ^ w) :
    let c := (w + 2) / 3
    let maskC := (1 <<< c) - 1
    a &&& maskC < 2 ^ c ∧ (a >>> c) &&& maskC < 2 ^ c ∧ a >>> (2 * c) < 2 ^ c ∧
      a = (a &&& maskC) + ((a >>> c) &&& maskC) * 2 ^ c + (a >>> (2 * c)) * 2 ^ (2 * c) := by
  intro c maskC
  obtain ⟨h0_eq, h0_lt⟩ := Nat.mask_split_pow a c
  obtain ⟨h1_eq, h1_lt⟩ := Nat.mask_split_pow (a >>> c) c
  have ha2_eq : (a >>> c) >>> c = a >>> (2 * c) := by
    simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← two_mul]
  rw [ha2_eq] at h1_eq
  exact ⟨h0_lt, h1_lt,
    Nat.shiftRight_eq_div_pow a (2 * c) ▸ Nat.div_lt_of_lt_mul (by nat_log),
    by
      rw [show 2 ^ (2 * c) = 2 ^ c * 2 ^ c by rw [two_mul, Nat.pow_add]]
      linear_combination -h0_eq - h1_eq * 2 ^ c⟩

private theorem mul1x1_spec {w a b : ℕ} (hw : 11 ≤ w) (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    (mul1x1 w a b).1 + (mul1x1 w a b).2 * 2 ^ w = a * b ∧
    (mul1x1 w a b).1 < 2 ^ w ∧ (mul1x1 w a b).2 < 2 ^ w := by
  unfold mul1x1 mul1x1GenProg
  simp only [pure_bind, StateTransitionSpec.clientResult_pure]
  obtain ⟨_, _, _, ha_eq⟩ := three_limb_decomp ha
  obtain ⟨_, _, _, hb_eq⟩ := three_limb_decomp hb
  set c := (w + 2) / 3
  set r := w - 2 * c
  set maskC := (1 <<< c) - 1
  set s₀ := (a &&& maskC) * (b &&& maskC)
  set s₁ := (a &&& maskC) * ((b >>> c) &&& maskC) + ((a >>> c) &&& maskC) * (b &&& maskC) +
    (s₀ >>> c)
  set s₂ := (a &&& maskC) * (b >>> (2 * c)) + ((a >>> c) &&& maskC) * ((b >>> c) &&& maskC) +
    (a >>> (2 * c)) * (b &&& maskC) + (s₁ >>> c)
  set d₂ := s₂ &&& maskC
  set s₃ := ((a >>> c) &&& maskC) * (b >>> (2 * c)) + (a >>> (2 * c)) * ((b >>> c) &&& maskC) +
    (s₂ >>> c)
  set s₄ := (a >>> (2 * c)) * (b >>> (2 * c)) + (s₃ >>> c)
  obtain ⟨hs0_eq, hd0_lt⟩ := Nat.mask_split_pow s₀ c
  obtain ⟨hs1_eq, hd1_lt⟩ := Nat.mask_split_pow s₁ c
  obtain ⟨hs2_eq, _⟩ := Nat.mask_split_pow s₂ c
  obtain ⟨hs3_eq, _⟩ := Nat.mask_split_pow s₃ c
  obtain ⟨hd2_eq, hd2r_lt⟩ := Nat.mask_split_pow d₂ r
  have hlo_lt : (s₀ &&& maskC) + ((s₁ &&& maskC) <<< c) + ((d₂ &&& ((1 <<< r) - 1)) <<< (2 * c)) <
      2 ^ w := by
    have h := Nat.add_two_pow_mul_lt (two_mul c ▸ Nat.add_two_pow_mul_lt hd0_lt hd1_lt) hd2r_lt
    rw [show 2 * c + r = w by omega, Nat.mul_comm (2 ^ c), Nat.mul_comm (2 ^ (2 * c))] at h
    simpa only [maskC, Nat.shiftLeft_eq] using h
  have hab_eq : ((s₀ &&& maskC) + ((s₁ &&& maskC) <<< c) + ((d₂ &&& ((1 <<< r) - 1)) <<< (2 * c))) +
      ((d₂ >>> r) + ((s₃ &&& maskC) <<< (c - r)) + (s₄ <<< (2 * c - r))) * 2 ^ w = a * b := by
    have hcols : a * b = (s₀ &&& maskC) + (s₁ &&& maskC) * 2 ^ c + d₂ * 2 ^ (2 * c) +
        (s₃ &&& maskC) * 2 ^ (3 * c) + s₄ * 2 ^ (4 * c) := by
      rw [ha_eq, hb_eq, show 2 ^ (2 * c) = 2 ^ c * 2 ^ c by rw [two_mul, Nat.pow_add],
        ← sq, Nat.mul_comm 3 c, Nat.mul_comm 4 c,
        pow_mul, pow_mul]
      generalize 2 ^ c = B at hs0_eq hs1_eq hs2_eq hs3_eq ⊢
      linear_combination -hs0_eq - hs1_eq * B - hs2_eq * B ^ 2 - hs3_eq * B ^ 3
    have hpw : 2 ^ r * 2 ^ (2 * c) = 2 ^ w ∧ 2 ^ (c - r) * 2 ^ w = 2 ^ (3 * c) ∧
        2 ^ (2 * c - r) * 2 ^ w = 2 ^ (4 * c) := by
      simp only [← Nat.pow_add, show r + 2 * c = w by omega, show c - r + w = 3 * c by omega,
        show 2 * c - r + w = 4 * c by omega, and_self]
    conv_rhs => rw [hcols, ← hpw.2.1, ← hpw.2.2, ← hd2_eq]
    rw [← hpw.1]
    simp only [Nat.shiftLeft_eq]
    ring
  exact ⟨hab_eq, hlo_lt, (Nat.mul_lt_mul_right (Nat.two_pow_pos w)).mp
    ((Nat.le_add_left _ _).trans_lt (hab_eq.trans_lt (Nat.mul_lt_mul'' ha hb)))⟩

private theorem mul1x1_col_bounds {w c a₀ a₁ a₂ b₀ b₁ b₂ : ℕ} (hc : 2 * c + 2 < w) (hc2 : 2 ≤ c)
    (ha₀ : a₀ < 2 ^ c) (ha₁ : a₁ < 2 ^ c) (ha₂ : a₂ < 2 ^ c)
    (hb₀ : b₀ < 2 ^ c) (hb₁ : b₁ < 2 ^ c) (hb₂ : b₂ < 2 ^ c) :
    let s₀ := a₀ * b₀
    let s₁ := a₀ * b₁ + a₁ * b₀ + (s₀ >>> c)
    let s₂ := a₀ * b₂ + a₁ * b₁ + a₂ * b₀ + (s₁ >>> c)
    let s₃ := a₁ * b₂ + a₂ * b₁ + (s₂ >>> c)
    s₀ < 2 ^ w ∧ s₁ < 2 ^ w ∧ s₂ < 2 ^ w ∧ s₃ < 2 ^ w ∧ a₂ * b₂ + (s₃ >>> c) < 2 ^ w := by
  intro s₀ s₁ s₂ s₃
  have h4_2c : 4 * 2 ^ (2 * c) < 2 ^ w := by nat_log
  have h4c : 4 * 2 ^ c ≤ 2 ^ (2 * c) := by nat_log
  have hmul {x y : ℕ} (hx : x < 2 ^ c) (hy : y < 2 ^ c) : x * y < 2 ^ (2 * c) := by
    rw [two_mul, Nat.pow_add]
    exact Nat.mul_lt_mul'' hx hy
  have hadd {x y k : ℕ} (hx : x < k * 2 ^ (2 * c)) (hy : y < 2 ^ (2 * c)) :
      x + y < (k + 1) * 2 ^ (2 * c) :=
    (Nat.succ_mul k _).symm ▸ Nat.add_lt_add hx hy
  have hcarry {k s : ℕ} (hk : k ≤ 4) (hs : s < k * 2 ^ (2 * c)) : s >>> c < 2 ^ (2 * c) :=
    Nat.shiftRight_eq_div_pow s c ▸ (Nat.div_lt_of_lt_mul ((hs.trans_le
      (Nat.mul_le_mul_right _ hk)).trans_eq (by
        rw [two_mul, Nat.pow_add]
        ring))).trans_le h4c
  have hfin {k s : ℕ} (hk : k ≤ 4) (hs : s < k * 2 ^ (2 * c)) : s < 2 ^ w :=
    (hs.trans_le (Nat.mul_le_mul_right _ hk)).trans h4_2c
  have hs0 : s₀ < 1 * 2 ^ (2 * c) := (one_mul (2 ^ (2 * c))).symm ▸ hmul ha₀ hb₀
  have hs1 := hadd (hadd ((one_mul (2 ^ (2 * c))).symm ▸ hmul ha₀ hb₁) (hmul ha₁ hb₀))
    (hcarry (by omega) hs0)
  have hs2 := hadd (hadd (hadd ((one_mul (2 ^ (2 * c))).symm ▸ hmul ha₀ hb₂) (hmul ha₁ hb₁))
    (hmul ha₂ hb₀)) (hcarry (by omega) hs1)
  have hs3 := hadd (hadd ((one_mul (2 ^ (2 * c))).symm ▸ hmul ha₁ hb₂) (hmul ha₂ hb₁))
    (hcarry le_rfl hs2)
  have hs4 := hadd ((one_mul (2 ^ (2 * c))).symm ▸ hmul ha₂ hb₂) (hcarry (by omega) hs3)
  exact ⟨hfin (by omega) hs0, hfin (by omega) hs1, hfin le_rfl hs2, hfin (by omega) hs3,
    hfin (by omega) hs4⟩

private theorem realizes_mul1x1Gen :
    Realizes .exact mul1x1GenProg WordEncoding.encode WordEncoding.encode
      (fun w (w', (a, b)) _ => w = w' ∧ 11 ≤ w ∧ a < 2 ^ w ∧ b < 2 ^ w) (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨w', a, b⟩
    obtain ⟨rfl, hw, ha, hb⟩ := h
    have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
    have h2w_lt : 2 * w < 2 ^ w := Nat.two_mul_lt_two_pow (by omega)
    dsimp only [Fits] at *
    first
    | omega
    | (rw [Nat.one_shiftLeft]
       exact Nat.one_le_two_pow)
    | (rw [Nat.one_shiftLeft]
       exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    | (obtain ⟨ha0, ha1, ha2, _⟩ := three_limb_decomp ha
       obtain ⟨hb0, hb1, hb2, _⟩ := three_limb_decomp hb
       have hms := mul1x1_col_bounds (w := w) (by omega) (by omega) ha0 ha1 ha2 hb0 hb1 hb2
       first
       | omega
       | (obtain ⟨_, hlo, hhi⟩ := mul1x1_spec hw ha hb
          simp only [mul1x1, mul1x1GenProg, pure_bind, StateTransitionSpec.clientResult_pure]
            at hlo hhi
          omega))

private def addCarry (maxWord x y : ℕ) : ℕ × ℕ :=
  if maxWord - x < y then ((y - (maxWord - x)) - 1, 1) else (x + y, 0)
private def addCarryGenProg : ℕ × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (m, (x, y)) =>
    let c := m - x
    if c < y then pure ((y - c) - 1, 1) else pure (x + y, 0)
private theorem addCarryGenProg_eq_pure (m x y : ℕ) :
    addCarryGenProg (m, (x, y)) = pure (addCarry m x y) := by
  dsimp only [addCarryGenProg, addCarry]
  split_ifs <;> rfl
private theorem addCarry_spec {w x y : ℕ} (hx : x < 2 ^ w) (hy : y < 2 ^ w) :
    let out := addCarry (2 ^ w - 1) x y
    out.1 + out.2 * 2 ^ w = x + y ∧ out.1 < 2 ^ w ∧ out.2 ≤ 1 := by
  dsimp only [addCarry]
  split_ifs <;> omega
private theorem realizes_addCarryGen :
    Realizes .exact addCarryGenProg WordEncoding.encode WordEncoding.encode
      (fun w (m, (x, y)) _ => 0 < w ∧ m = 2 ^ w - 1 ∧ x < 2 ^ w ∧ y < 2 ^ w) (fun _ _ => 0) := by
  realize
  all_goals (
    rcases d with ⟨m, ⟨x, y⟩⟩
    obtain ⟨hw, rfl, hx, hy⟩ := h
    dsimp only [Fits] at *
    omega)

private def subBorrow2x2 (maxWord pLo pHi prodLo prodHi : ℕ) : ℕ × ℕ :=
  if prodLo ≤ pLo then (pLo - prodLo, pHi - prodHi)
  else ((maxWord - (prodLo - pLo)) + 1, (pHi - prodHi) - 1)
private def subBorrow2x2GenProg : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (m, ((pLo, pHi), (qLo, qHi))) =>
    if qLo ≤ pLo then pure (pLo - qLo, pHi - qHi) else pure ((m - (qLo - pLo)) + 1, (pHi - qHi) - 1)
private theorem subBorrow2x2GenProg_eq_pure (m pLo pHi qLo qHi : ℕ) :
    subBorrow2x2GenProg (m, ((pLo, pHi), (qLo, qHi))) = pure (subBorrow2x2 m pLo pHi qLo qHi) := by
  dsimp only [subBorrow2x2GenProg, subBorrow2x2]
  split_ifs <;> rfl
private theorem subBorrow2x2_spec {w pLo pHi prodLo prodHi : ℕ}
    (hplo : pLo < 2 ^ w) (hprlo : prodLo < 2 ^ w)
    (hle : prodLo + prodHi * 2 ^ w ≤ pLo + pHi * 2 ^ w) :
    let out := subBorrow2x2 (2 ^ w - 1) pLo pHi prodLo prodHi
    out.1 + out.2 * 2 ^ w = (pLo + pHi * 2 ^ w) - (prodLo + prodHi * 2 ^ w) ∧ out.1 < 2 ^ w ∧
    (prodLo ≤ pLo → prodHi ≤ pHi) ∧ (pLo < prodLo → prodHi < pHi) := by
  dsimp only [subBorrow2x2]
  have hstep {a b : ℕ} (h : a < b) : a * 2 ^ w + 2 ^ w ≤ b * 2 ^ w :=
    Nat.succ_mul a _ ▸ Nat.mul_le_mul_right (2 ^ w) h
  split_ifs with hle_lo
  · have hhi : prodHi ≤ pHi := not_lt.mp fun h => absurd (hstep h) (by omega)
    have := Nat.mul_le_mul_right (2 ^ w) hhi
    refine ⟨?_, by omega, fun _ => hhi, fun _ => by omega⟩
    rw [Nat.sub_mul]
    omega
  · have hhi : prodHi < pHi := not_le.mp fun h => absurd (Nat.mul_le_mul_right (2 ^ w) h) (by omega)
    have := hstep hhi
    refine ⟨?_, by omega, fun _ => by omega, fun _ => hhi⟩
    rw [Nat.sub_mul, Nat.sub_mul, one_mul]
    omega
private theorem realizes_subBorrow2x2Gen :
    Realizes .exact subBorrow2x2GenProg WordEncoding.encode WordEncoding.encode
      (fun w (m, ((pLo, pHi), (qLo, qHi))) _ => 0 < w ∧ m = 2 ^ w - 1 ∧ pLo < 2 ^ w ∧
        pHi < 2 ^ w ∧ qLo < 2 ^ w ∧ qLo + qHi * 2 ^ w ≤ pLo + pHi * 2 ^ w) (fun _ _ => 0) := by
  realize
  all_goals (
    rcases d with ⟨m, ⟨⟨pLo, pHi⟩, ⟨qLo, qHi⟩⟩⟩
    obtain ⟨hw, rfl, hplo, hphi, hqlo, hle⟩ := h
    obtain ⟨_, _, hge, hgt⟩ := subBorrow2x2_spec hplo hqlo hle
    dsimp only [Fits] at *
    omega)

/-- Low `w`-bit word of the 2-word Barrett reciprocal `2 ^ (2 * w) / V` (`0` for `V ≤ 1`). -/
@[expose] def barrettMuLo (w V : ℕ) : ℕ :=
  if 2 ≤ V then (2 ^ (2 * w) / V) % 2 ^ w else 0

/-- High `w`-bit word of the 2-word Barrett reciprocal `2 ^ (2 * w) / V` (`0` for `V ≤ 1`). -/
@[expose] def barrettMuHi (w V : ℕ) : ℕ :=
  if 2 ≤ V then (2 ^ (2 * w) / V) / 2 ^ w else 0

private theorem barrettMu_bounds (w V : ℕ) :
    barrettMuLo w V < 2 ^ w ∧ barrettMuHi w V < 2 ^ w ∧
    (2 ≤ V → barrettMuLo w V + barrettMuHi w V * 2 ^ w = 2 ^ (2 * w) / V) := by
  unfold barrettMuLo barrettMuHi
  by_cases h2 : 2 ≤ V
  · simp only [h2, ↓reduceIte]
    have hmu : 2 ^ (2 * w) / V < 2 ^ w * 2 ^ w := by
      rw [← Nat.pow_add, ← two_mul]
      exact Nat.div_lt_self (Nat.two_pow_pos _) (by omega)
    exact ⟨Nat.mod_lt _ (Nat.two_pow_pos _), Nat.div_lt_of_lt_mul hmu,
      fun _ => Nat.mul_comm _ (2 ^ w) ▸ Nat.mod_add_div _ _⟩
  · simp [h2]

private theorem hi_lt_of_add_mul_two_pow_lt {w a b c : ℕ} (h : a + b * 2 ^ w < c * 2 ^ w) : b < c :=
  (Nat.mul_lt_mul_right (Nat.two_pow_pos w)).mp ((Nat.le_add_left _ _).trans_lt h)

private theorem barrett_approx {w V P : ℕ} (hVw : V < 2 ^ w) (hP : P < V * 2 ^ w) :
    let q := P / V
    let qEst := (P * (2 ^ (2 * w) / V)) / 2 ^ (2 * w)
    qEst ≤ q ∧ q ≤ qEst + 1 := by
  have hV1 : 1 ≤ V := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hP
  intro q qEst
  set μ := 2 ^ (2 * w) / V
  have hmu_pos : 0 < μ :=
    Nat.div_pos (hVw.le.trans (Nat.pow_le_pow_right two_pos (by omega))) hV1
  refine ⟨Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_),
    Nat.le_of_lt_succ ((Nat.mul_lt_mul_right (Nat.two_pow_pos (2 * w))).mp ?_)⟩
  · exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_mul_div_succ P hV1) hmu_pos).trans_le
      ((by ring : V * (q + 1) * μ = V * μ * (q + 1)) ▸ Nat.mul_le_mul_right _ (Nat.mul_div_le _ _))
  · have hqr : q * (2 ^ (2 * w) % V) < 2 ^ (2 * w) := by
      rw [two_mul, Nat.pow_add]
      exact Nat.mul_lt_mul'' (Nat.div_lt_of_lt_mul hP) ((Nat.mod_lt _ hV1).trans hVw)
    have hPμ : V * q * μ ≤ P * μ := Nat.mul_le_mul_right μ (Nat.mul_div_le P V)
    have hEst : P * μ < (qEst + 1) * 2 ^ (2 * w) :=
      Nat.mul_comm (2 ^ (2 * w)) _ ▸ Nat.lt_mul_div_succ (P * μ) (Nat.two_pow_pos (2 * w))
    have hsplit : q * (2 ^ (2 * w) % V) + V * q * μ = q * 2 ^ (2 * w) := by
      linear_combination q * Nat.mod_add_div (2 ^ (2 * w)) V
    rw [Nat.succ_mul (qEst + 1)]
    omega

private def barrettQuotEst (w muLo muHi pLo pHi : ℕ) : ℕ :=
  let m1 := mul1x1 w pLo muHi
  let m2 := mul1x1 w pHi muLo
  let ac1 := addCarry (2 ^ w - 1) (mul1x1 w pLo muLo).2 m1.1
  let ac2 := addCarry (2 ^ w - 1) ac1.1 m2.1
  ac1.2 + ac2.2 + m1.2 + m2.2 + (mul1x1 w pHi muHi).1

private theorem barrettQuotEst_spec {w V pLo pHi : ℕ} (hw : 11 ≤ w) (h2V : 2 ≤ V)
    (hVw : V < 2 ^ w) (hlo : pLo < 2 ^ w) (hP : pLo + pHi * 2 ^ w < V * 2 ^ w) :
    let qEst := barrettQuotEst w (barrettMuLo w V) (barrettMuHi w V) pLo pHi
    pHi < 2 ^ w ∧ qEst = ((pLo + pHi * 2 ^ w) * (2 ^ (2 * w) / V)) / 2 ^ (2 * w) := by
  intro qEst
  have hhi_w : pHi < 2 ^ w := (hi_lt_of_add_mul_two_pow_lt hP).trans hVw
  obtain ⟨hmuLo, hmuHi, hmu_eq⟩ := barrettMu_bounds w V
  have hmu := hmu_eq h2V
  obtain ⟨hp0, hm0_lt, hc0_lt⟩ := mul1x1_spec hw hlo hmuLo
  obtain ⟨hp1, hm1_lt, _⟩ := mul1x1_spec hw hlo hmuHi
  obtain ⟨hp2, hm2_lt, _⟩ := mul1x1_spec hw hhi_w hmuLo
  obtain ⟨hp3_full, _, _⟩ := mul1x1_spec hw hhi_w hmuHi
  set ac1 := addCarry (2 ^ w - 1) (mul1x1 w pLo (barrettMuLo w V)).2
    (mul1x1 w pLo (barrettMuHi w V)).1
  set ac2 := addCarry (2 ^ w - 1) ac1.1 (mul1x1 w pHi (barrettMuLo w V)).1
  have hac1 := addCarry_spec hc0_lt hm1_lt
  have hac2 := addCarry_spec hac1.2.1 hm2_lt
  have hPmu : (pLo + pHi * 2 ^ w) * (2 ^ (2 * w) / V) < 2 ^ w * 2 ^ (2 * w) :=
    (Nat.mul_lt_mul_of_pos_right hP (Nat.div_pos
      (hVw.le.trans (Nat.pow_le_pow_right two_pos (by omega))) (by omega))).trans_le
      (by rw [Nat.mul_comm V, Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _))
  have hp3_lt : pHi * barrettMuHi w V < 2 ^ w :=
    (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).mp ((by
      rw [← hmu, two_mul, Nat.pow_add, show pHi * barrettMuHi w V * (2 ^ w * 2 ^ w) =
        (pHi * 2 ^ w) * (barrettMuHi w V * 2 ^ w) by ring]
      exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _) :
      (pHi * barrettMuHi w V) * 2 ^ (2 * w) ≤ (pLo + pHi * 2 ^ w) * (2 ^ (2 * w) / V)).trans_lt
      hPmu)
  have hp3 : (mul1x1 w pHi (barrettMuHi w V)).1 = pHi * barrettMuHi w V := by
    have hhi0 := Nat.lt_one_iff.mp
      (hi_lt_of_add_mul_two_pow_lt ((hp3_full.symm ▸ hp3_lt).trans_eq (one_mul _).symm))
    simpa only [hhi0, zero_mul, add_zero] using hp3_full
  have hfull : (pLo + pHi * 2 ^ w) * (2 ^ (2 * w) / V) =
      ((mul1x1 w pLo (barrettMuLo w V)).1 + ac2.1 * 2 ^ w) + qEst * 2 ^ (2 * w) := by
    rw [← hmu, two_mul, Nat.pow_add]
    dsimp only [qEst, barrettQuotEst]
    linear_combination -hp0 - hp1 * 2 ^ w - hp2 * 2 ^ w - hp3 * (2 ^ w * 2 ^ w) -
      hac1.1 * 2 ^ w - hac2.1 * 2 ^ w
  exact ⟨hhi_w, by
    rw [hfull, Nat.add_mul_div_of_lt qEst
      (two_mul w ▸ Nat.mul_comm _ (2 ^ w) ▸ Nat.add_two_pow_mul_lt hm0_lt hac2.2.1)]⟩

private theorem barrett_step {w V pLo pHi : ℕ} (hw : 11 ≤ w) (h2V : 2 ≤ V) (hVw : V < 2 ^ w)
    (hlo : pLo < 2 ^ w) (hP : pLo + pHi * 2 ^ w < V * 2 ^ w) :
    let P := pLo + pHi * 2 ^ w
    let qEst := barrettQuotEst w (barrettMuLo w V) (barrettMuHi w V) pLo pHi
    let prod := mul1x1 w qEst V
    let diff := subBorrow2x2 (2 ^ w - 1) pLo pHi prod.1 prod.2
    pHi < 2 ^ w ∧ qEst < 2 ^ w ∧ prod.1 < 2 ^ w ∧ prod.1 + prod.2 * 2 ^ w ≤ P ∧
    (if 0 < diff.2 then (qEst + 1, ((2 ^ w - 1) - (V - diff.1)) + 1)
      else if V ≤ diff.1 then (qEst + 1, diff.1 - V) else (qEst, diff.1)) = (P / V, P % V) ∧
    (0 < diff.2 → qEst + 1 < 2 ^ w ∧ diff.1 ≤ V ∧ V - diff.1 ≤ 2 ^ w - 1 ∧
      ((2 ^ w - 1) - (V - diff.1)) + 1 < 2 ^ w) ∧
    (diff.2 = 0 → V ≤ diff.1 → qEst + 1 < 2 ^ w) := by
  intro P qEst prod diff
  obtain ⟨hhi_w, hq_eq⟩ := barrettQuotEst_spec hw h2V hVw hlo hP
  change qEst = _ at hq_eq
  obtain ⟨hq_le, hq_ge⟩ := barrett_approx (P := P) hVw hP
  rw [← hq_eq] at hq_le hq_ge
  have hq_w : P / V < 2 ^ w := Nat.div_lt_of_lt_mul hP
  have hqEst_w : qEst < 2 ^ w := hq_le.trans_lt hq_w
  obtain ⟨hpr_eq, hpr_lt, _⟩ := mul1x1_spec hw hqEst_w hVw
  have hpr_le : prod.1 + prod.2 * 2 ^ w ≤ P :=
    hpr_eq.symm ▸ (Nat.mul_le_mul_right V hq_le).trans (Nat.div_mul_le_self _ _)
  obtain ⟨hd_eq, hd_lo, _, _⟩ := subBorrow2x2_spec hlo hpr_lt hpr_le
  rw [hpr_eq] at hd_eq
  have hP_qr := Nat.mod_add_div P V
  have hrem_V := Nat.mod_lt P (show 0 < V by omega)
  refine ⟨hhi_w, hqEst_w, hpr_lt, hpr_le, ?_⟩
  rcases eq_or_lt_of_le hq_le with hq_eq' | hq_lt
  · have hd_rem : diff.1 + diff.2 * 2 ^ w = P % V := by
      rw [hd_eq, hq_eq', Nat.mul_comm (P / V) V]
      omega
    have hhi0 : diff.2 = 0 := Nat.lt_one_iff.mp
      (hi_lt_of_add_mul_two_pow_lt ((hd_rem.symm ▸ hrem_V.trans hVw).trans_eq (one_mul _).symm))
    rw [hhi0, zero_mul, add_zero] at hd_rem
    exact ⟨by rw [ite_eq_right (by omega), ite_eq_right (by omega), hq_eq', hd_rem],
      fun _ => by omega, fun _ _ => by omega⟩
  · have hq1 : qEst + 1 = P / V := by omega
    have hd_Vr : diff.1 + diff.2 * 2 ^ w = V + P % V := by
      have : V * (P / V) = qEst * V + V := hq1 ▸ (Nat.mul_comm V _).trans (Nat.succ_mul qEst V)
      rw [hd_eq]
      omega
    have hq1_w : qEst + 1 < 2 ^ w := hq1 ▸ hq_w
    by_cases hhi_pos : 0 < diff.2
    · have hlt2 := hi_lt_of_add_mul_two_pow_lt (c := 2)
        (by omega : diff.1 + diff.2 * 2 ^ w < 2 * 2 ^ w)
      rw [show diff.2 = 1 by omega, one_mul] at hd_Vr
      exact ⟨by
          rw [ite_eq_left hhi_pos, hq1]
          exact Prod.ext rfl (by omega),
        fun _ => ⟨hq1_w, by omega, by omega, by omega⟩, fun _ => by omega⟩
    · rw [show diff.2 = 0 by omega, zero_mul, add_zero] at hd_Vr
      exact ⟨by
          rw [ite_eq_right hhi_pos, ite_eq_left (by omega : V ≤ diff.1), hq1]
          exact Prod.ext rfl (by omega),
        fun h => (hhi_pos h).elim, fun _ _ => hq1_w⟩

/-- Runtime parameter record for leaf spillover `(quot, val)` packing and unpacking. -/
structure LeafSpillParams where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Value universe bound `V` (`1 ≤ V < 2 ^ w`). -/
  valBound : ℕ
  /-- Low word of Barrett reciprocal `2 ^ (2 * w) / V` (`barrettMuLo w V`). -/
  muLo : ℕ
  /-- High word of Barrett reciprocal `2 ^ (2 * w) / V` (`barrettMuHi w V`). -/
  muHi : ℕ
  /-- Raw spillover memory bit width `M_sp = Spillover.memBits (Q * V) n'` (`< 2 * w`). -/
  memBits : ℕ
  deriving DecidableEq

/-- Faithful 5-word register encoding of `LeafSpillParams`. -/
word_enc_structure encLeafSpillParams : LeafSpillParams where
  w : wordWords, valBound : wordWords, muLo : wordWords, muHi : wordWords, memBits : wordWords

instance : WordEncoding LeafSpillParams := ⟨5, encLeafSpillParams⟩

/-- Encoded leaf spillover payload `(spill, mLo, mHi)`. -/
structure LeafSpillWord where
  /-- Spillover index `k ∈ Fin (Spillover.spillUniv (Q * V) n')`. -/
  spill : ℕ
  /-- Low `min memBits w` bits of the spillover memory word. -/
  mLo : ℕ
  /-- High `memBits - w` bits of the spillover memory word (`0` when `memBits ≤ w`). -/
  mHi : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `LeafSpillWord`. -/
word_enc_structure encLeafSpillWord : LeafSpillWord where
  spill : wordWords, mLo : wordWords, mHi : wordWords

instance : WordEncoding LeafSpillWord := ⟨3, encLeafSpillWord⟩

private def splitTwoWordAt (w mSp pLo pHi : ℕ) : LeafSpillWord :=
  if mSp < w then ⟨(pLo >>> mSp) + (pHi <<< (w - mSp)), pLo &&& ((1 <<< mSp) - 1), 0⟩
  else ⟨pHi >>> (mSp - w), pLo, pHi &&& ((1 <<< (mSp - w)) - 1)⟩

private theorem splitTwoWordAt_spec {w mSp pLo pHi : ℕ}
    (hlo : pLo < 2 ^ w) (hhi : pHi < 2 ^ w) (hk_lt : (pLo + pHi * 2 ^ w) / 2 ^ mSp < 2 ^ w) :
    let x := pLo + pHi * 2 ^ w
    let out := splitTwoWordAt w mSp pLo pHi
    out.spill = x / 2 ^ mSp ∧ out.mLo + out.mHi * 2 ^ w = x % 2 ^ mSp ∧
    out.spill < 2 ^ w ∧ out.mLo < 2 ^ min mSp w ∧ out.mHi < 2 ^ (mSp - w) := by
  intro x out
  dsimp only [out, splitTwoWordAt]
  by_cases hlt_w : mSp < w
  · rw [ite_eq_left hlt_w]
    obtain ⟨hlo_eq, hlo_lt⟩ := Nat.mask_split_pow pLo mSp
    have hdec : x = (pLo &&& ((1 <<< mSp) - 1)) +
        ((pLo >>> mSp) + (pHi <<< (w - mSp))) * 2 ^ mSp := by
      dsimp only [x]
      rw [Nat.shiftLeft_eq pHi, ← pow_sub_mul_pow 2 hlt_w.le]
      linear_combination -hlo_eq
    have hdiv : x / 2 ^ mSp = (pLo >>> mSp) + (pHi <<< (w - mSp)) := by
      rw [hdec, Nat.add_mul_div_of_lt _ hlo_lt]
    exact ⟨hdiv.symm, by
        rw [hdec, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_lt, zero_mul, add_zero],
      hdiv ▸ hk_lt, by rwa [Nat.min_eq_left hlt_w.le], Nat.two_pow_pos _⟩
  · rw [ite_eq_right hlt_w]
    obtain ⟨hhi_eq, hhi_lt⟩ := Nat.mask_split_pow pHi (mSp - w)
    have hrem_lt : pLo + (pHi &&& ((1 <<< (mSp - w)) - 1)) * 2 ^ w < 2 ^ mSp := by
      rw [Nat.mul_comm _ (2 ^ w)]
      simpa only [show w + (mSp - w) = mSp by omega] using Nat.add_two_pow_mul_lt hlo hhi_lt
    have hdec : x = (pLo + (pHi &&& ((1 <<< (mSp - w)) - 1)) * 2 ^ w) +
        (pHi >>> (mSp - w)) * 2 ^ mSp := by
      dsimp only [x]
      rw [← pow_sub_mul_pow 2 (by omega : w ≤ mSp)]
      linear_combination -hhi_eq * 2 ^ w
    exact ⟨by rw [hdec, Nat.add_mul_div_of_lt _ hrem_lt],
      by rw [hdec, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt],
      Nat.shiftRight_eq_div_pow .. ▸ (Nat.div_le_self _ _).trans_lt hhi,
      by rwa [Nat.min_eq_right (by omega)], hhi_lt⟩

private def joinTwoWordAt (w mSp : ℕ) (sw : LeafSpillWord) : ℕ × ℕ :=
  if mSp < w then
    (sw.mLo + ((sw.spill &&& ((1 <<< (w - mSp)) - 1)) <<< mSp), sw.spill >>> (w - mSp))
  else (sw.mLo, sw.mHi + (sw.spill <<< (mSp - w)))
private def joinTwoWordAtGenProg : (ℕ × ℕ) × LeafSpillWord → Memory.Prog (ℕ × ℕ)
  | ((w, mSp), sw) =>
    if mSp < w then do
      let remW ← pure (w - mSp)
      let half ← pure (1 <<< (remW - 1))
      let mask ← pure (half + (half - 1))
      pure (sw.mLo + ((sw.spill &&& mask) <<< mSp), sw.spill >>> remW)
    else pure (sw.mLo, sw.mHi + (sw.spill <<< (mSp - w)))
private theorem joinTwoWordAtGenProg_eq_pure (w mSp : ℕ) (sw : LeafSpillWord) :
    joinTwoWordAtGenProg ((w, mSp), sw) = pure (joinTwoWordAt w mSp sw) := by
  dsimp only [joinTwoWordAtGenProg, joinTwoWordAt]
  by_cases hlt : mSp < w
  · rw [ite_eq_left hlt, ite_eq_left hlt]
    simp only [pure_bind]
    rw [Nat.two_pow_pred_add_sub_one (by omega : 1 ≤ w - mSp), Nat.one_shiftLeft]
  · rw [ite_eq_right hlt, ite_eq_right hlt]

private theorem joinTwoWordAt_spec {w mSp : ℕ} {sw : LeafSpillWord}
    (hlo : sw.mLo < 2 ^ min mSp w) (hhi : sw.mHi < 2 ^ (mSp - w))
    (hx_lt : sw.spill * 2 ^ mSp + (sw.mLo + sw.mHi * 2 ^ w) < 2 ^ (2 * w)) :
    let out := joinTwoWordAt w mSp sw
    out.1 + out.2 * 2 ^ w = sw.spill * 2 ^ mSp + (sw.mLo + sw.mHi * 2 ^ w) ∧
    out.1 < 2 ^ w ∧ out.2 < 2 ^ w := by
  intro out
  dsimp only [out, joinTwoWordAt]
  by_cases hlt_w : mSp < w
  · rw [ite_eq_left hlt_w]
    rw [Nat.sub_eq_zero_of_le hlt_w.le, pow_zero, Nat.lt_one_iff] at hhi
    rw [Nat.min_eq_left hlt_w.le] at hlo
    obtain ⟨hk_eq, hk_lt⟩ := Nat.mask_split_pow sw.spill (w - mSp)
    have heq : sw.mLo + ((sw.spill &&& ((1 <<< (w - mSp)) - 1)) <<< mSp) +
        (sw.spill >>> (w - mSp)) * 2 ^ w = sw.spill * 2 ^ mSp + (sw.mLo + sw.mHi * 2 ^ w) := by
      rw [hhi, zero_mul, add_zero, Nat.shiftLeft_eq _ mSp, ← pow_sub_mul_pow 2 hlt_w.le]
      linear_combination hk_eq * 2 ^ mSp
    exact ⟨heq, by
        rw [Nat.shiftLeft_eq _ mSp, Nat.mul_comm _ (2 ^ mSp)]
        simpa only [show mSp + (w - mSp) = w by omega] using Nat.add_two_pow_mul_lt hlo hk_lt,
      hi_lt_of_add_mul_two_pow_lt (heq.trans_lt (by rwa [two_mul, Nat.pow_add] at hx_lt))⟩
  · rw [ite_eq_right hlt_w, Nat.shiftLeft_eq]
    rw [Nat.min_eq_right (by omega)] at hlo
    have heq : sw.mLo + (sw.mHi + sw.spill * 2 ^ (mSp - w)) * 2 ^ w =
        sw.spill * 2 ^ mSp + (sw.mLo + sw.mHi * 2 ^ w) := by
      rw [← pow_sub_mul_pow 2 (by omega : w ≤ mSp)]
      ring
    exact ⟨heq, hlo, hi_lt_of_add_mul_two_pow_lt (heq.trans_lt (by
      rwa [two_mul, Nat.pow_add] at hx_lt))⟩

private theorem realizes_joinTwoWordAtGen :
    Realizes .exact joinTwoWordAtGenProg WordEncoding.encode WordEncoding.encode
      (fun w ((w', mSp), sw) _ =>
        w = w' ∧ 0 < w ∧ mSp < 2 * w ∧ sw.mLo < 2 ^ min mSp w ∧ sw.mHi < 2 ^ (mSp - w) ∧
          sw.spill * 2 ^ mSp + (sw.mLo + sw.mHi * 2 ^ w) < 2 ^ (2 * w))
      (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨⟨w', mSp⟩, sw⟩
    obtain ⟨rfl, hw, hmSp, hlo, hhi, hx_lt⟩ := h
    have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
    dsimp only [Fits] at *
    first
    | omega
    | (rw [Nat.one_shiftLeft]
       exact Nat.one_le_two_pow)
    | (rw [Nat.one_shiftLeft]
       exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    | (rw [Nat.two_pow_pred_add_sub_one (by omega)]
       exact (Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one).trans_le
         (Nat.pow_le_pow_right two_pos (by omega)))
    | (have hjn := joinTwoWordAt_spec hlo hhi hx_lt
       dsimp only [joinTwoWordAt] at hjn
       first
       | (rw [ite_eq_left (by omega : mSp < w), Nat.one_shiftLeft] at hjn
          rw [Nat.two_pow_pred_add_sub_one (by omega)]
          have := (Nat.le_add_left _ _).trans_lt hjn.2.1
          omega)
       | (rw [ite_eq_right (by omega : ¬ mSp < w)] at hjn
          have := (Nat.le_add_left _ _).trans_lt hjn.2.2
          omega))

/-- Pack leaf `(quot, val)` into `LeafSpillWord` via 2-word `q * V + v` and bit-splitting. -/
def packLeafSpilloverGenProg : LeafSpillParams × (ℕ × ℕ) → Memory.Prog LeafSpillWord
  | (sp, (q, v)) => do
    let half ← pure (1 <<< (sp.w - 1))
    let maxWord ← pure (half + (half - 1))
    let (mLo, mHi) ← mul1x1GenProg (sp.w, (q, sp.valBound))
    let (pLo, carry) ← addCarryGenProg (maxWord, (mLo, v))
    let pHi ← pure (mHi + carry)
    if sp.memBits < sp.w then
      pure ⟨(pLo >>> sp.memBits) + (pHi <<< (sp.w - sp.memBits)),
        pLo &&& ((1 <<< sp.memBits) - 1), 0⟩
    else pure ⟨pHi >>> (sp.memBits - sp.w), pLo, pHi &&& ((1 <<< (sp.memBits - sp.w)) - 1)⟩

/-- Unpack `LeafSpillWord` into `(quot, val)` via 2-word joining and Barrett division. -/
def unpackLeafSpilloverGenProg : LeafSpillParams × LeafSpillWord → Memory.Prog (ℕ × ℕ)
  | (sp, sw) => do
    let (pLo, pHi) ← joinTwoWordAtGenProg ((sp.w, sp.memBits), sw)
    if sp.valBound ≤ 1 then pure (pLo, 0)
    else
      let half ← pure (1 <<< (sp.w - 1))
      let maxWord ← pure (half + (half - 1))
      let (_, c₀) ← mul1x1GenProg (sp.w, (pLo, sp.muLo))
      let (m1Lo, m1Hi) ← mul1x1GenProg (sp.w, (pLo, sp.muHi))
      let (m2Lo, m2Hi) ← mul1x1GenProg (sp.w, (pHi, sp.muLo))
      let (m3Lo, _) ← mul1x1GenProg (sp.w, (pHi, sp.muHi))
      let (s₁, k₁) ← addCarryGenProg (maxWord, (c₀, m1Lo))
      let (_, k₂) ← addCarryGenProg (maxWord, (s₁, m2Lo))
      let qEst ← pure (k₁ + k₂ + m1Hi + m2Hi + m3Lo)
      let (prodLo, prodHi) ← mul1x1GenProg (sp.w, (qEst, sp.valBound))
      let (diffLo, diffHi) ← subBorrow2x2GenProg (maxWord, ((pLo, pHi), (prodLo, prodHi)))
      if 0 < diffHi then pure (qEst + 1, (maxWord - (sp.valBound - diffLo)) + 1)
      else if sp.valBound ≤ diffLo then pure (qEst + 1, diffLo - sp.valBound)
      else pure (qEst, diffLo)

/-- `packLeafSpilloverGenProg` leaves the memory state unchanged. -/
theorem clientState_packLeafSpilloverGenProg (d : LeafSpillParams × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (packLeafSpilloverGenProg d) = s := by
  simp only [packLeafSpilloverGenProg, pure_bind, mul1x1GenProg_eq_pure, addCarryGenProg_eq_pure]
  split_ifs <;> rfl

/-- `packLeafSpilloverGenProg` issues zero memory operations. -/
@[simp] theorem memoryCost_packLeafSpilloverGenProg (d : LeafSpillParams × (ℕ × ℕ))
    (s : Memory.State) : memoryCost (packLeafSpilloverGenProg d) s = 0 := by
  simp only [packLeafSpilloverGenProg, pure_bind, mul1x1GenProg_eq_pure, addCarryGenProg_eq_pure]
  split_ifs <;> rfl

/-- `unpackLeafSpilloverGenProg` leaves the memory state unchanged. -/
theorem clientState_unpackLeafSpilloverGenProg (d : LeafSpillParams × LeafSpillWord)
    (s : Memory.State) : (Memory.spec 0).clientState s (unpackLeafSpilloverGenProg d) = s := by
  simp only [unpackLeafSpilloverGenProg, pure_bind, joinTwoWordAtGenProg_eq_pure,
    mul1x1GenProg_eq_pure, addCarryGenProg_eq_pure, subBorrow2x2GenProg_eq_pure]
  split_ifs <;> rfl

/-- `unpackLeafSpilloverGenProg` issues zero memory operations. -/
@[simp] theorem memoryCost_unpackLeafSpilloverGenProg (d : LeafSpillParams × LeafSpillWord)
    (s : Memory.State) : memoryCost (unpackLeafSpilloverGenProg d) s = 0 := by
  simp only [unpackLeafSpilloverGenProg, pure_bind, joinTwoWordAtGenProg_eq_pure,
    mul1x1GenProg_eq_pure, addCarryGenProg_eq_pure, subBorrow2x2GenProg_eq_pure]
  split_ifs <;> rfl

/-- Safety domain for `packLeafSpilloverGenProg`. -/
@[expose] def PackLeafSpilloverPre (w : ℕ) : LeafSpillParams × (ℕ × ℕ) → Memory.State → Prop
  | (sp, (q, v)), _ =>
    sp.w = w ∧ 11 ≤ w ∧ sp.memBits < 2 * w ∧ (q * sp.valBound + v) / 2 ^ sp.memBits < 2 ^ w

/-- Safety domain for `unpackLeafSpilloverGenProg`. -/
@[expose] def UnpackLeafSpilloverPre (w : ℕ) : LeafSpillParams × LeafSpillWord → Memory.State → Prop
  | (sp, sw), _ =>
    sp.w = w ∧ 11 ≤ w ∧ sp.muLo = barrettMuLo w sp.valBound ∧
      sp.muHi = barrettMuHi w sp.valBound ∧ sp.memBits < 2 * w ∧
      sw.mLo < 2 ^ min sp.memBits w ∧ sw.mHi < 2 ^ (sp.memBits - w) ∧
      sw.spill * 2 ^ sp.memBits + (sw.mLo + sw.mHi * 2 ^ w) < sp.valBound * 2 ^ w

private theorem mulAdd_two_word {w q v V : ℕ} (hw : 11 ≤ w) (hq : q < 2 ^ w) (hV : V < 2 ^ w)
    (hv : v < 2 ^ w) :
    let m := mul1x1 w q V
    let ac := addCarry (2 ^ w - 1) m.1 v
    ac.1 + (m.2 + ac.2) * 2 ^ w = q * V + v ∧ ac.1 < 2 ^ w ∧ m.2 + ac.2 < 2 ^ w := by
  intro m ac
  obtain ⟨hm_eq, hmlo, _⟩ := mul1x1_spec hw hq hV
  have hac := addCarry_spec hmlo hv
  have hsum : ac.1 + (m.2 + ac.2) * 2 ^ w = q * V + v := by
    have h1 := hac.1
    linear_combination h1 + hm_eq
  exact ⟨hsum, hac.2.1, hi_lt_of_add_mul_two_pow_lt (hsum.trans_lt
    ((Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left q hV.le) hv).trans_le
      ((Nat.succ_mul q (2 ^ w)).symm ▸ Nat.mul_le_mul_right _ hq)))⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `packLeafSpilloverGenProg`. -/
theorem realizes_packLeafSpilloverGen :
    Realizes .exact packLeafSpilloverGenProg WordEncoding.encode WordEncoding.encode
      PackLeafSpilloverPre (fun _ _ => 0) := by
  realize [realizes_mul1x1Gen, realizes_addCarryGen]
  all_goals
    rcases d with ⟨sp, q, v⟩
    obtain ⟨rfl, hw, hmSp, hk_lt⟩ := h
    have hw_lt : sp.w < 2 ^ sp.w := Nat.lt_two_pow_self
    dsimp only [Fits] at *
    try simp only [Nat.two_pow_pred_add_sub_one (by omega : 1 ≤ sp.w),
      mul1x1GenProg_eq_pure, addCarryGenProg_eq_pure, StateTransitionSpec.clientResult_pure]
  all_goals first
    | omega
    | (rw [Nat.one_shiftLeft]
       exact Nat.one_le_two_pow)
    | (rw [Nat.one_shiftLeft]
       exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    | (have hV : sp.valBound < 2 ^ sp.w := hwords 1
       have hq : q < 2 ^ sp.w := hwords 5
       have hv : v < 2 ^ sp.w := hwords 6
       obtain ⟨_, hmlo, _⟩ := mul1x1_spec hw hq hV
       obtain ⟨hsum, hac_lo, hhi_w⟩ := mulAdd_two_word hw hq hV hv
       have hsp := splitTwoWordAt_spec hac_lo hhi_w (hsum.symm ▸ hk_lt)
       dsimp only [splitTwoWordAt] at hsp
       first
       | omega
       | (rw [ite_eq_left (by omega : sp.memBits < sp.w)] at hsp
          dsimp only at hsp
          have := (Nat.le_add_left _ _).trans_lt hsp.2.2.1
          omega))

private theorem unpack_barrett_fits {w V pLo pHi : ℕ} (hw : 11 ≤ w) (h2V : 2 ≤ V)
    (hVw : V < 2 ^ w) (hlo : pLo < 2 ^ w) (hP : pLo + pHi * 2 ^ w < V * 2 ^ w) :
    let muLo := barrettMuLo w V
    let muHi := barrettMuHi w V
    let c₀ := (mul1x1 w pLo muLo).2
    let m1 := mul1x1 w pLo muHi
    let m2 := mul1x1 w pHi muLo
    let ac1 := addCarry (2 ^ w - 1) c₀ m1.1
    let ac2 := addCarry (2 ^ w - 1) ac1.1 m2.1
    let qEst := ac1.2 + ac2.2 + m1.2 + m2.2 + (mul1x1 w pHi muHi).1
    let prod := mul1x1 w qEst V
    let diff := subBorrow2x2 (2 ^ w - 1) pLo pHi prod.1 prod.2
    pHi < 2 ^ w ∧ muLo < 2 ^ w ∧ muHi < 2 ^ w ∧ c₀ < 2 ^ w ∧ m1.1 < 2 ^ w ∧ m2.1 < 2 ^ w ∧
    ac1.1 < 2 ^ w ∧ qEst < 2 ^ w ∧ prod.1 < 2 ^ w ∧ prod.1 + prod.2 * 2 ^ w ≤ pLo + pHi * 2 ^ w ∧
    (0 < diff.2 → qEst + 1 < 2 ^ w ∧ diff.1 ≤ V ∧ V - diff.1 ≤ 2 ^ w - 1 ∧
      ((2 ^ w - 1) - (V - diff.1)) + 1 < 2 ^ w) ∧
    (diff.2 = 0 → V ≤ diff.1 → qEst + 1 < 2 ^ w) := by
  obtain ⟨hmuLo_lt, hmuHi_lt, _⟩ := barrettMu_bounds w V
  have hstep := barrett_step hw h2V hVw hlo hP
  obtain ⟨_, _, hc0_lt⟩ := mul1x1_spec hw hlo hmuLo_lt
  obtain ⟨_, hm1_lt, _⟩ := mul1x1_spec hw hlo hmuHi_lt
  obtain ⟨_, hm2_lt, _⟩ := mul1x1_spec hw hstep.1 hmuLo_lt
  exact ⟨hstep.1, hmuLo_lt, hmuHi_lt, hc0_lt, hm1_lt, hm2_lt, (addCarry_spec hc0_lt hm1_lt).2.1,
    hstep.2.1, hstep.2.2.1, hstep.2.2.2.1, hstep.2.2.2.2.2.1, hstep.2.2.2.2.2.2⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `unpackLeafSpilloverGenProg`. -/
theorem realizes_unpackLeafSpilloverGen :
    Realizes .exact unpackLeafSpilloverGenProg WordEncoding.encode WordEncoding.encode
      UnpackLeafSpilloverPre (fun _ _ => 0) := by
  realize [realizes_joinTwoWordAtGen, realizes_mul1x1Gen,
    realizes_addCarryGen, realizes_subBorrow2x2Gen]
  all_goals
    rcases d with ⟨sp, sw⟩
    obtain ⟨rfl, hw, hmuLo, hmuHi, hmSp, hlo, hhi, hx_V⟩ := h
    have hV : sp.valBound < 2 ^ sp.w := hwords 1
    have h1_lt : 1 < 2 ^ sp.w := Nat.one_lt_two_pow (by omega)
    dsimp only [Fits] at *
    try simp only [Nat.two_pow_pred_add_sub_one (by omega : 1 ≤ sp.w),
      joinTwoWordAtGenProg_eq_pure, mul1x1GenProg_eq_pure, addCarryGenProg_eq_pure,
      subBorrow2x2GenProg_eq_pure, StateTransitionSpec.clientResult_pure] at *
  all_goals first
    | omega
    | (rw [Nat.one_shiftLeft]
       exact Nat.one_le_two_pow)
    | (rw [Nat.one_shiftLeft]
       exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    | (have hx_2w : sw.spill * 2 ^ sp.memBits + (sw.mLo + sw.mHi * 2 ^ sp.w) < 2 ^ (2 * sp.w) :=
         hx_V.trans_le (by rw [two_mul, Nat.pow_add]; exact Nat.mul_le_mul_right _ hV.le)
       obtain ⟨hjn_eq, hjn_lo, _⟩ := joinTwoWordAt_spec hlo hhi hx_2w
       first
       | omega
       | (simp only [hmuLo, hmuHi] at *
          have hbf := unpack_barrett_fits hw (by omega) hV hjn_lo (hjn_eq.symm ▸ hx_V)
          omega))

private theorem packLeafSpilloverGenProg_eq_split {w q v : ℕ} {sp : LeafSpillParams}
    (hsp_w : sp.w = w) (hw : 1 ≤ w) :
    let m := mul1x1 w q sp.valBound
    let ac := addCarry (2 ^ w - 1) m.1 v
    packLeafSpilloverGenProg (sp, (q, v)) =
      pure (splitTwoWordAt w sp.memBits ac.1 (m.2 + ac.2)) := by
  dsimp only [packLeafSpilloverGenProg, splitTwoWordAt]
  rw [hsp_w]
  simp only [pure_bind, Nat.two_pow_pred_add_sub_one hw,
    mul1x1GenProg_eq_pure, addCarryGenProg_eq_pure]
  split_ifs <;> rfl

/-- General `pure` reduction of `packLeafSpilloverGenProg` over `PackLeafSpilloverPre`
(with word-bounded operands `sp.valBound, q, v < 2 ^ w`). -/
theorem packLeafSpilloverGenProg_eq_pure {w q v : ℕ} {sp : LeafSpillParams} {s : Memory.State}
    (hpre : PackLeafSpilloverPre w (sp, (q, v)) s)
    (hV : sp.valBound < 2 ^ w) (hq : q < 2 ^ w) (hv : v < 2 ^ w) :
    let x := q * sp.valBound + v
    packLeafSpilloverGenProg (sp, (q, v)) =
      pure ⟨x / 2 ^ sp.memBits, (x % 2 ^ sp.memBits) % 2 ^ w,
        (x % 2 ^ sp.memBits) / 2 ^ w⟩ := by
  intro x
  have hw := hpre.2.1
  obtain ⟨hms_eq, hms_lo, hms_hi⟩ := mulAdd_two_word hw hq hV hv
  obtain ⟨hsp1, hsp2, _, hsp4, _⟩ := splitTwoWordAt_spec hms_lo hms_hi (hms_eq.symm ▸ hpre.2.2.2)
  rw [packLeafSpilloverGenProg_eq_split hpre.1 (by omega)]
  have hlo_w : _ < 2 ^ w := hsp4.trans_le (Nat.pow_le_pow_right two_pos (Nat.min_le_right _ _))
  rw [hms_eq] at hsp1 hsp2
  rcases h : splitTwoWordAt w sp.memBits _ _ with ⟨sp', lo', hi'⟩
  rw [h] at hsp1 hsp2 hlo_w
  dsimp only at hsp1 hsp2 hlo_w
  exact congrArg pure (by
    rw [LeafSpillWord.mk.injEq]
    exact ⟨hsp1, by rw [← hsp2, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_w],
      by rw [← hsp2, Nat.add_mul_div_of_lt _ hlo_w]⟩)

/-- General `clientResult` characterization for `packLeafSpilloverGenProg` over
`PackLeafSpilloverPre` (at arbitrary word width `w₀`). -/
theorem clientResult_packLeafSpilloverGenProg {w₀ w q v : ℕ} {sp : LeafSpillParams}
    {s : Memory.State} (hpre : PackLeafSpilloverPre w (sp, (q, v)) s)
    (hV : sp.valBound < 2 ^ w) (hq : q < 2 ^ w) (hv : v < 2 ^ w) :
    let x := q * sp.valBound + v
    (Memory.spec w₀).clientResult s (packLeafSpilloverGenProg (sp, (q, v))) =
      ⟨x / 2 ^ sp.memBits, (x % 2 ^ sp.memBits) % 2 ^ w, (x % 2 ^ sp.memBits) / 2 ^ w⟩ := by
  intro x
  rw [packLeafSpilloverGenProg_eq_pure hpre hV hq hv, StateTransitionSpec.clientResult_pure]

/-- General `pure` reduction of `unpackLeafSpilloverGenProg` over `UnpackLeafSpilloverPre`
(assuming `sp.valBound < 2 ^ w`). -/
theorem unpackLeafSpilloverGenProg_eq_pure {w : ℕ} {sw : LeafSpillWord} {sp : LeafSpillParams}
    {s : Memory.State} (hpre : UnpackLeafSpilloverPre w (sp, sw) s) (hV : sp.valBound < 2 ^ w) :
    let x := sw.spill * 2 ^ sp.memBits + (sw.mLo + sw.mHi * 2 ^ w)
    unpackLeafSpilloverGenProg (sp, sw) = pure (x / sp.valBound, x % sp.valBound) := by
  intro x
  obtain ⟨rfl, hw, hmuLo, hmuHi, _, hlo, hhi, hx_V⟩ := hpre
  obtain ⟨hjn_eq, hjn_lo, _⟩ := joinTwoWordAt_spec hlo hhi (hx_V.trans_le (by
    rw [two_mul, Nat.pow_add]
    exact Nat.mul_le_mul_right _ hV.le))
  dsimp only [unpackLeafSpilloverGenProg]
  rw [hmuLo, hmuHi, joinTwoWordAtGenProg_eq_pure, pure_bind]
  by_cases h1 : sp.valBound ≤ 1
  · have hV1 : sp.valBound = 1 := Nat.le_antisymm h1
      (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hx_V)
    have hhi0 := Nat.lt_one_iff.mp (hi_lt_of_add_mul_two_pow_lt (hV1 ▸ hjn_eq.symm ▸ hx_V))
    dsimp only [x]
    rw [← hjn_eq, hV1]
    simp [hhi0, Nat.mod_one]
  · rw [ite_eq_right h1]
    simp only [pure_bind, Nat.two_pow_pred_add_sub_one (by omega : 1 ≤ sp.w),
      mul1x1GenProg_eq_pure, addCarryGenProg_eq_pure, subBorrow2x2GenProg_eq_pure]
    have hstep := (barrett_step hw (by omega) hV hjn_lo (hjn_eq.symm ▸ hx_V)).2.2.2.2.1
    dsimp only [barrettQuotEst] at hstep
    rw [hjn_eq] at hstep
    split_ifs <;> simp_all only [↓reduceIte, x]

/-- General `clientResult` characterization for `unpackLeafSpilloverGenProg` over
`UnpackLeafSpilloverPre` (at arbitrary word width `w₀`). -/
theorem clientResult_unpackLeafSpilloverGenProg {w₀ w : ℕ} {sw : LeafSpillWord}
    {sp : LeafSpillParams} {s : Memory.State} (hpre : UnpackLeafSpilloverPre w (sp, sw) s)
    (hV : sp.valBound < 2 ^ w) :
    let x := sw.spill * 2 ^ sp.memBits + (sw.mLo + sw.mHi * 2 ^ w)
    (Memory.spec w₀).clientResult s (unpackLeafSpilloverGenProg (sp, sw)) =
      (x / sp.valBound, x % sp.valBound) := by
  intro x
  rw [unpackLeafSpilloverGenProg_eq_pure hpre hV, StateTransitionSpec.clientResult_pure]

/-- `Spillover.memBits X r_sp < k` whenever `1 ≤ k` and `X < 2 ^ k`. -/
theorem memBits_lt_of_lt_two_pow {X r_sp k : ℕ} (hk : 1 ≤ k) (hX : X < 2 ^ k) :
    Spillover.memBits X r_sp < k := by
  rw [Spillover.memBits_eq_log_div]
  rcases Nat.eq_zero_or_pos (X / r_sp) with h0 | hpos
  · rw [h0, Nat.log_zero_right]
    exact hk
  · exact Nat.log_lt_of_lt_pow hpos.ne' ((Nat.div_le_self X r_sp).trans_lt hX)

private theorem memBits_lt_two_mul_w {w Q V n' : ℕ} (hw : 1 ≤ w) (hQw : Q ≤ 2 ^ w)
    (hVw : V < 2 ^ w) : Spillover.memBits (Q * V) n' < 2 * w :=
  memBits_lt_of_lt_two_pow (by omega) (by
    rw [two_mul, Nat.pow_add]
    exact (Nat.mul_le_mul_right V hQw).trans_lt
      (Nat.mul_lt_mul_of_pos_left hVw (Nat.two_pow_pos w)))

/-- `Memory.FramedTriple` specification for `packLeafSpilloverGenProg`, proving zero memory cost,
`PackLeafSpilloverPre`, exact agreement with `Spillover.encode`, and word-split bounds. -/
theorem packLeafSpillover_framedTriple {w Q V n' q v : ℕ} {sp : LeafSpillParams}
    {s : Memory.State} (hsp_w : sp.w = w) (hw : 11 ≤ w) (hsp_V : sp.valBound = V)
    (hVw : V < 2 ^ w) (hsp_m : sp.memBits = Spillover.memBits (Q * V) n') (hQw : Q ≤ 2 ^ w)
    (hq : q < Q) (hv : v < V) (hsu : Spillover.spillUniv (Q * V) n' ≤ 2 ^ w) :
    let enc := Spillover.encode n' (⟨q * V + v, Nat.mul_comm q V ▸
      Nat.mul_add_lt_mul_of_lt_of_lt hq hv⟩ : Fin (Q * V))
    PackLeafSpilloverPre w (sp, (q, v)) s ∧
    Memory.FramedTriple w s (packLeafSpilloverGenProg (sp, (q, v))) 0 ∅ fun out t =>
      t = s ∧ out.spill = enc.1.val ∧ out.mLo + out.mHi * 2 ^ w = enc.2.val ∧
      out.mLo < 2 ^ min sp.memBits w ∧ out.mHi < 2 ^ (sp.memBits - w) := by
  intro enc
  have hmSp_lt : sp.memBits < 2 * w := hsp_m ▸ memBits_lt_two_mul_w (by omega) hQw hVw
  have hk_lt : (q * V + v) / 2 ^ sp.memBits < 2 ^ w := hsp_m ▸
    (Spillover.encode_div_lt n' (⟨q * V + v, Nat.mul_comm q V ▸
      Nat.mul_add_lt_mul_of_lt_of_lt hq hv⟩ : Fin (Q * V))).trans_le hsu
  obtain ⟨hms_eq, hms_lo, hms_hi⟩ := mulAdd_two_word hw (hq.trans_le hQw) hVw (hv.trans hVw)
  obtain ⟨hsp1, hsp2, _, hsp4, hsp5⟩ := splitTwoWordAt_spec hms_lo hms_hi (hms_eq.symm ▸ hk_lt)
  refine ⟨⟨hsp_w, hw, hmSp_lt, hsp_V ▸ hk_lt⟩, ?_⟩
  rw [packLeafSpilloverGenProg_eq_split hsp_w (by omega), hsp_V]
  exact Memory.FramedTriple.pure ⟨rfl, by rw [hsp1, hms_eq, hsp_m]; rfl,
    by rw [hsp2, hms_eq, hsp_m]; rfl, hsp4, hsp5⟩

/-- `Memory.FramedTriple` specification for `unpackLeafSpilloverGenProg`, proving zero memory cost,
`UnpackLeafSpilloverPre`, and exact recovery of `(quot, val)` from `Spillover.decodeVal`. -/
theorem unpackLeafSpillover_framedTriple {w Q V n' : ℕ}
    {k : Fin (Spillover.spillUniv (Q * V) n')} {m : Fin (2 ^ Spillover.memBits (Q * V) n')}
    {sw : LeafSpillWord} {sp : LeafSpillParams} {s : Memory.State}
    (hsp_w : sp.w = w) (hw : 11 ≤ w) (hsp_V : sp.valBound = V) (hVw : V < 2 ^ w)
    (hsp_muLo : sp.muLo = barrettMuLo w V) (hsp_muHi : sp.muHi = barrettMuHi w V)
    (hsp_m : sp.memBits = Spillover.memBits (Q * V) n') (hQw : Q ≤ 2 ^ w)
    (hk_eq : sw.spill = k.val) (hm_eq : sw.mLo + sw.mHi * 2 ^ w = m.val)
    (hlo : sw.mLo < 2 ^ w) (hwf_val : Spillover.decodeVal (k, m) < Q * V) :
    UnpackLeafSpilloverPre w (sp, sw) s ∧
    Memory.FramedTriple w s (unpackLeafSpilloverGenProg (sp, sw)) 0 ∅ fun out t =>
      t = s ∧ out.1 = Spillover.decodeVal (k, m) / V ∧ out.2 = Spillover.decodeVal (k, m) % V ∧
      out.1 < Q ∧ out.2 < V ∧ out.1 * V + out.2 = Spillover.decodeVal (k, m) := by
  have hV1 : 1 ≤ V := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hwf_val
  have hm_lt : sw.mLo + sw.mHi * 2 ^ w < 2 ^ sp.memBits := by
    rw [hm_eq, hsp_m]
    exact m.isLt
  have hhalves : sw.mLo < 2 ^ min sp.memBits w ∧ sw.mHi < 2 ^ (sp.memBits - w) := by
    by_cases hle : sp.memBits ≤ w
    · rw [Nat.min_eq_left hle, Nat.sub_eq_zero_of_le hle, pow_zero]
      exact ⟨by omega, hi_lt_of_add_mul_two_pow_lt
        ((hm_lt.trans_le (Nat.pow_le_pow_right two_pos hle)).trans_eq (one_mul _).symm)⟩
    · have hpow := pow_sub_mul_pow 2 (by omega : w ≤ sp.memBits)
      exact ⟨by rwa [Nat.min_eq_right (by omega)], hi_lt_of_add_mul_two_pow_lt (hpow.symm ▸ hm_lt)⟩
  have hx_eq : sw.spill * 2 ^ sp.memBits + (sw.mLo + sw.mHi * 2 ^ w) =
      Spillover.decodeVal (k, m) := by rw [hk_eq, hsp_m, hm_eq]; rfl
  have hpre : UnpackLeafSpilloverPre w (sp, sw) s :=
    ⟨hsp_w, hw, hsp_V ▸ hsp_muLo, hsp_V ▸ hsp_muHi, hsp_m ▸ memBits_lt_two_mul_w (by omega) hQw hVw,
      hhalves.1, hhalves.2, hsp_V ▸ hx_eq ▸ hwf_val.trans_le
        (Nat.mul_comm V (2 ^ w) ▸ Nat.mul_le_mul_right V hQw)⟩
  have hpure : unpackLeafSpilloverGenProg (sp, sw) =
      pure (Spillover.decodeVal (k, m) / V, Spillover.decodeVal (k, m) % V) := by
    simpa only [hsp_V, hx_eq] using unpackLeafSpilloverGenProg_eq_pure hpre (hsp_V ▸ hVw)
  exact ⟨hpre, hpure.symm ▸ Memory.FramedTriple.pure ⟨rfl, rfl, rfl,
    Nat.div_lt_of_lt_mul (Nat.mul_comm Q V ▸ hwf_val), Nat.mod_lt _ hV1,
    Nat.mul_comm _ V ▸ Nat.div_add_mod _ _⟩⟩

/-- Pure 2-word read `(mLo, mHi)` of an `mSp`-bit spillover slot (supported for `0 ≤ mSp ≤ 2 * w`
via at most two `readBitsAt` slices of widths `w` and `mSp - w`). -/
@[expose] def readLeafSlot (base slotBitOff mSp w : ℕ) (mem : ℕ → ℕ) : ℕ × ℕ :=
  if mSp = 0 then (0, 0)
  else if mSp ≤ w then (readBitsAt base slotBitOff mSp w mem, 0)
  else (readBitsAt base slotBitOff w w mem, readBitsAt base (slotBitOff + w) (mSp - w) w mem)

/-- Pure 2-word write of `(mLo, mHi)` to an `mSp`-bit spillover slot (supported for
`0 ≤ mSp ≤ 2 * w` via at most two `writeBitsAt` slices of widths `w` and `mSp - w`). -/
@[expose] def writeLeafSlot (base slotBitOff mSp w : ℕ) (mem : ℕ → ℕ) (mLo mHi : ℕ) : ℕ → ℕ :=
  if mSp = 0 then mem
  else if mSp ≤ w then writeBitsAt base slotBitOff mSp w mem mLo
  else writeBitsAt base (slotBitOff + w) (mSp - w) w (writeBitsAt base slotBitOff w w mem mLo) mHi

/-- Combined `mSp`-bit integer stored in `(base, slotBitOff)`. -/
@[expose] def readLeafSlotVal (base slotBitOff mSp w : ℕ) (mem : ℕ → ℕ) : ℕ :=
  let (mLo, mHi) := readLeafSlot base slotBitOff mSp w mem
  mLo + mHi * 2 ^ w

/-- Both halves and the combined value returned by `readLeafSlot` satisfy power-of-two bounds. -/
theorem readLeafSlot_bounds (base slotBitOff mSp w : ℕ) (mem : ℕ → ℕ) :
    let out := readLeafSlot base slotBitOff mSp w mem
    out.1 < 2 ^ min mSp w ∧ out.2 < 2 ^ (mSp - w) ∧
      readLeafSlotVal base slotBitOff mSp w mem < 2 ^ mSp := by
  intro out
  dsimp only [out, readLeafSlotVal, readLeafSlot]
  split_ifs with hm0 hle
  · subst hm0
    simp
  · have hlt := readBitsAt_lt base slotBitOff mSp w mem
    refine ⟨by rwa [Nat.min_eq_left hle], ?_, by simpa⟩
    rw [Nat.sub_eq_zero_of_le hle]
    exact Nat.zero_lt_one
  · have hlo := readBitsAt_lt base slotBitOff w w mem
    have hhi := readBitsAt_lt base (slotBitOff + w) (mSp - w) w mem
    exact ⟨by rwa [Nat.min_eq_right (by omega)], hhi, by
      rw [Nat.mul_comm _ (2 ^ w)]
      simpa only [show w + (mSp - w) = mSp by omega] using Nat.add_two_pow_mul_lt hlo hhi⟩

/-- Reading back a spillover slot immediately after `writeLeafSlot` recovers `(mLo, mHi)` (in the
pure two-word `ℕ` model; Word-RAM usage requires `mSp ≤ 2 * w`). -/
theorem readLeafSlot_writeLeafSlot_self {base slotBitOff mSp w mLo mHi : ℕ} (hw : 0 < w)
    (hlo : mLo < 2 ^ min mSp w) (hhi : mHi < 2 ^ (mSp - w)) (mem : ℕ → ℕ) :
    readLeafSlot base slotBitOff mSp w (writeLeafSlot base slotBitOff mSp w mem mLo mHi) =
      (mLo, mHi) := by
  dsimp only [readLeafSlot, writeLeafSlot]
  split_ifs with hm0 hle
  · subst hm0
    simp only [Nat.zero_min, Nat.zero_sub, pow_zero, Nat.lt_one_iff] at hlo hhi
    rw [hlo, hhi]
  · rw [Nat.min_eq_left hle] at hlo
    rw [Nat.sub_eq_zero_of_le hle, pow_zero, Nat.lt_one_iff] at hhi
    rw [hhi, readBitsAt_writeBitsAt_self _ _ _ _ _ hlo]
  · rw [Nat.min_eq_right (by omega)] at hlo
    rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)),
      readBitsAt_writeBitsAt_self _ _ _ _ _ hlo, readBitsAt_writeBitsAt_self _ _ _ _ _ hhi]

/-- Writing a spillover slot preserves reads from any disjoint bit interval. -/
theorem readBitsAt_writeLeafSlot_of_disjoint {base slotBitOff mSp bitPos' k' w mLo mHi : ℕ}
    (hw : 0 < w) (hdisj : slotBitOff + mSp ≤ bitPos' ∨ bitPos' + k' ≤ slotBitOff) (mem : ℕ → ℕ) :
    readBitsAt base bitPos' k' w (writeLeafSlot base slotBitOff mSp w mem mLo mHi) =
      readBitsAt base bitPos' k' w mem := by
  dsimp only [writeLeafSlot]
  split_ifs
  · rfl
  · exact readBitsAt_writeBitsAt_of_disjoint hw hdisj mem mLo
  · rw [readBitsAt_writeBitsAt_of_disjoint hw (by omega),
      readBitsAt_writeBitsAt_of_disjoint hw (by omega)]

/-- `readLeafSlot` depends only on `readBitsAt` values inside `[slotOff, slotOff + mSp)`. -/
theorem readLeafSlot_congr {base slotOff mSp w : ℕ} {mem mem' : ℕ → ℕ}
    (h : ∀ off k, (slotOff ≤ off ∧ off + k ≤ slotOff + mSp) →
      readBitsAt base off k w mem' = readBitsAt base off k w mem) :
    readLeafSlot base slotOff mSp w mem' = readLeafSlot base slotOff mSp w mem := by
  dsimp only [readLeafSlot]
  split_ifs
  · rfl
  · rw [h _ _ ⟨le_rfl, le_rfl⟩]
  · rw [h _ _ ⟨le_rfl, by omega⟩, h _ _ ⟨by omega, by omega⟩]

/-- Writing a spillover slot preserves reads of any disjoint spillover slot. -/
theorem readLeafSlot_writeLeafSlot_of_disjoint {base off₁ mSp₁ off₂ mSp₂ w mLo mHi : ℕ}
    (hw : 0 < w) (hdisj : off₁ + mSp₁ ≤ off₂ ∨ off₂ + mSp₂ ≤ off₁) (mem : ℕ → ℕ) :
    readLeafSlot base off₂ mSp₂ w (writeLeafSlot base off₁ mSp₁ w mem mLo mHi) =
      readLeafSlot base off₂ mSp₂ w mem :=
  readLeafSlot_congr fun _ _ h => readBitsAt_writeLeafSlot_of_disjoint hw (by omega) mem

/-- Writing a disjoint bitstream field preserves reads of a spillover slot. -/
theorem readLeafSlot_writeBitsAt_of_disjoint {base bitOff width slotOff mSp w val : ℕ}
    (hw : 0 < w) (hdisj : bitOff + width ≤ slotOff ∨ slotOff + mSp ≤ bitOff) (mem : ℕ → ℕ) :
    readLeafSlot base slotOff mSp w (writeBitsAt base bitOff width w mem val) =
      readLeafSlot base slotOff mSp w mem :=
  readLeafSlot_congr fun _ _ h => readBitsAt_writeBitsAt_of_disjoint hw (by omega) mem val

/-- `writeLeafSlot` preserves word-boundedness (`< 2 ^ w`) at every address when `mSp ≤ 2 * w`. -/
theorem writeLeafSlot_lt_two_pow {base slotBitOff mSp w mLo mHi : ℕ}
    (hmSp : mSp ≤ 2 * w) {mem : ℕ → ℕ} (hmem : ∀ a, mem a < 2 ^ w) (addr : ℕ) :
    writeLeafSlot base slotBitOff mSp w mem mLo mHi addr < 2 ^ w := by
  dsimp only [writeLeafSlot]
  split_ifs with hm0 hle
  · exact hmem addr
  · exact writeBitsAt_lt_two_pow hle hmem mLo addr
  · exact writeBitsAt_lt_two_pow (by omega)
      (fun a => writeBitsAt_lt_two_pow le_rfl hmem mLo a) mHi addr

/-- Parameter-free `Memory.Prog` reading a `0 ≤ a.width ≤ 2 * a.wordBits`-bit spillover slot. -/
@[expose] def readLeafSlotGenProg (a : BitAccess) : Memory.Prog (ℕ × ℕ) :=
  if a.width = 0 then pure (0, 0)
  else if a.width ≤ a.wordBits then do
    let mLo ← readBitsAtGenProg a
    pure (mLo, 0)
  else do
    let mLo ← readBitsAtGenProg ⟨a.base, a.bitPos, a.wordBits, a.wordBits⟩
    let nextOff ← pure (a.bitPos + a.wordBits)
    let hiBits ← pure (a.width - a.wordBits)
    let mHi ← readBitsAtGenProg ⟨a.base, nextOff, hiBits, a.wordBits⟩
    pure (mLo, mHi)

/-- Parameter-free `Memory.Prog` writing `(mLo, mHi)` to a `0 ≤ a.width ≤ 2 * a.wordBits`-bit
spillover slot. -/
@[expose] def writeLeafSlotGenProg : BitAccess × (ℕ × ℕ) → Memory.Prog Unit
  | (a, (mLo, mHi)) =>
    if a.width = 0 then pure ()
    else if a.width ≤ a.wordBits then writeBitsAtGenProg (a, mLo)
    else do
      writeBitsAtGenProg (⟨a.base, a.bitPos, a.wordBits, a.wordBits⟩, mLo)
      let nextOff ← pure (a.bitPos + a.wordBits)
      let hiBits ← pure (a.width - a.wordBits)
      writeBitsAtGenProg (⟨a.base, nextOff, hiBits, a.wordBits⟩, mHi)

/-- Exact memory operation count for `readLeafSlotGenProg` (`0`, `2`, or `4`). -/
@[simp] theorem memoryCost_readLeafSlotGenProg (a : BitAccess) (s : Memory.State) :
    memoryCost (readLeafSlotGenProg a) s =
      if a.width = 0 then 0 else if a.width ≤ a.wordBits then 2 else 4 := by
  dsimp only [readLeafSlotGenProg]
  split_ifs <;>
    simp only [pure_bind, memoryCost_bind', memoryCost_readBitsAtGenProg, memoryCost_pure]

/-- Exact memory operation count for `writeLeafSlotGenProg` (`0`, `4`, or `8`). -/
@[simp] theorem memoryCost_writeLeafSlotGenProg (a : BitAccess) (mLo mHi : ℕ)
    (s : Memory.State) :
    memoryCost (writeLeafSlotGenProg (a, (mLo, mHi))) s =
      if a.width = 0 then 0 else if a.width ≤ a.wordBits then 4 else 8 := by
  dsimp only [writeLeafSlotGenProg]
  split_ifs <;>
    simp only [pure_bind, memoryCost_bind', memoryCost_writeBitsAtGenProg, memoryCost_pure]

/-- `readLeafSlotGenProg` returns `readLeafSlot a.base a.bitPos a.width a.wordBits s.mem`. -/
@[simp] theorem clientResult_readLeafSlotGenProg (a : BitAccess) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readLeafSlotGenProg a) =
      readLeafSlot a.base a.bitPos a.width a.wordBits s.mem := by
  dsimp only [readLeafSlotGenProg, readLeafSlot]
  split_ifs <;>
    simp only [pure_bind, StateTransitionSpec.clientResult_bind, clientState_readBitsAtGenProg,
      clientResult_readBitsAtGenProg, StateTransitionSpec.clientResult_pure]

/-- `readLeafSlotGenProg` leaves the memory state unchanged. -/
theorem clientState_readLeafSlotGenProg (a : BitAccess) (s : Memory.State) :
    (Memory.spec 0).clientState s (readLeafSlotGenProg a) = s := by
  dsimp only [readLeafSlotGenProg]
  split_ifs <;>
    simp only [pure_bind, StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg,
      StateTransitionSpec.clientState_pure]

/-- `writeLeafSlotGenProg` updates memory via `writeLeafSlot` while preserving `s.frontier`. -/
theorem clientState_writeLeafSlotGenProg (a : BitAccess) (mLo mHi : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (writeLeafSlotGenProg (a, (mLo, mHi))) =
      { mem := writeLeafSlot a.base a.bitPos a.width a.wordBits s.mem mLo mHi,
        frontier := s.frontier } := by
  dsimp only [writeLeafSlotGenProg, writeLeafSlot]
  split_ifs <;>
    simp only [pure_bind, StateTransitionSpec.clientState_bind, clientState_writeBitsAtGenProg,
      StateTransitionSpec.clientState_pure]

/-- Safety domain for `readLeafSlotGenProg` and `writeLeafSlotGenProg`. -/
@[expose] def LeafSlotPre (w : ℕ) (a : BitAccess) (s : Memory.State) : Prop :=
  ∃ totalBits,
    a.wordBits = w ∧ 0 < w ∧ a.width ≤ 2 * w ∧ a.bitPos + a.width ≤ totalBits ∧
    (w < a.width → a.bitPos + w < 2 ^ w) ∧ a.base + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `readLeafSlotGenProg` with cost `≤ 4` and empty frame.
Because `readLeafSlotGenProg` issues at most two `readBitsAtGenProg` calls, `ValidHistory` does not
require `a.width ≤ 2 * w`; Word-RAM callers enforce `a.width ≤ 2 * w` via `LeafSlotPre`. -/
theorem readLeafSlotGenProg_framedTriple {w totalBits : ℕ} {a : BitAccess}
    {s : Memory.State} (hw_eq : a.wordBits = w) (hw : 0 < w)
    (hbd : a.bitPos + a.width ≤ totalBits)
    (hfr : a.base + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (readLeafSlotGenProg a) 4 ∅ fun r t =>
      r = readLeafSlot a.base a.bitPos a.width w s.mem ∧ t = s := by
  unfold readLeafSlotGenProg readLeafSlot
  rw [hw_eq]
  split_ifs with h0 hle
  · framed_triple
  · have h1 := readBitsAtGenProg_framedTriple hw_eq hw (by omega) hfr
    framed_triple
  · have h1 := readBitsAtGenProg_framedTriple (a := ⟨a.base, a.bitPos, w, w⟩)
      rfl hw (show a.bitPos < totalBits by omega) hfr
    have h2 := readBitsAtGenProg_framedTriple (a := ⟨a.base, a.bitPos + w, a.width - w, w⟩)
      rfl hw (show a.bitPos + w < totalBits by omega) hfr
    dsimp only at h1 h2
    simp only [pure_bind]
    framed_triple

/-- `Memory.FramedTriple` specification for `writeLeafSlotGenProg` with cost `≤ 8` confined to
`packedWords totalBits 1 w`. -/
theorem writeLeafSlotGenProg_framedTriple {w totalBits : ℕ} {a : BitAccess} {mLo mHi : ℕ}
    {s : Memory.State} (hw_eq : a.wordBits = w) (hmSp : a.width ≤ 2 * w)
    (hbd : a.bitPos + a.width ≤ totalBits) (hwf : Memory.WellFormed w s)
    (hfr : a.base + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (writeLeafSlotGenProg (a, (mLo, mHi))) 8
      (Set.Ico a.base (a.base + packedWords totalBits 1 w)) fun _ t =>
      t = { mem := writeLeafSlot a.base a.bitPos a.width w s.mem mLo mHi,
            frontier := s.frontier } := by
  dsimp only [writeLeafSlotGenProg]
  unfold writeLeafSlot
  rw [hw_eq]
  split_ifs with h0 hle
  · framed_triple
  · exact (writeBitsAtGenProg_framedTriple hw_eq hle (by omega) hwf hfr).mono (by omega)
      fun _ _ h => h
  · have h1 := writeBitsAtGenProg_framedTriple (a := ⟨a.base, a.bitPos, w, w⟩) (val := mLo)
      rfl le_rfl (show a.bitPos < totalBits by omega) hwf hfr
    have h2 := writeBitsAtGenProg_framedTriple (a := ⟨a.base, a.bitPos + w, a.width - w, w⟩)
      (val := mHi) (s := { s with mem := writeBitsAt a.base a.bitPos w w s.mem mLo })
      rfl (show a.width - w ≤ w by omega) (show a.bitPos + w < totalBits by omega)
      (hwf.writeBitsAt le_rfl mLo) hfr
    dsimp only at h1 h2
    simp only [pure_bind]
    exact (h1.call subset_rfl fun _ t ht _ => ht ▸ h2).mono (by omega) fun _ _ h => h

private theorem leafSlotPre_parts {w : ℕ} {a : BitAccess} {s : Memory.State}
    (h : LeafSlotPre w a s) :
    a.wordBits = w ∧
    (a.width ≠ 0 → a.width ≤ a.wordBits → BitAccessPre w a s) ∧
    (a.width ≠ 0 → ¬a.width ≤ a.wordBits →
      BitAccessPre w ⟨a.base, a.bitPos, a.wordBits, a.wordBits⟩ s ∧
      Fits w (a.bitPos + a.wordBits) ∧
      ∀ s', s'.frontier = s.frontier →
        BitAccessPre w ⟨a.base, a.bitPos + a.wordBits, a.width - a.wordBits, a.wordBits⟩ s') := by
  rcases a with ⟨base, bitPos, width, wordBits⟩
  obtain ⟨totalBits, hw_eq, hw, hmSp, hbd, hfit_hi, hfr⟩ := h
  dsimp only [BitAccessPre, Fits] at hw_eq hmSp hbd hfit_hi hfr ⊢
  subst wordBits
  refine ⟨rfl, fun _ hle => ⟨totalBits, rfl, hw, hle, by omega, hfr⟩, fun _ hgt =>
    ⟨⟨totalBits, rfl, hw, le_rfl, by omega, hfr⟩, hfit_hi (by omega), fun s' hfr' =>
      ⟨totalBits, rfl, hw, by omega, by omega, hfr'.symm ▸ hfr⟩⟩⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `readLeafSlotGenProg`. -/
theorem realizes_readLeafSlotGen :
    Realizes .exact readLeafSlotGenProg WordEncoding.encode WordEncoding.encode
      LeafSlotPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    obtain ⟨_, hle, hgt⟩ := leafSlotPre_parts h
    first
    | omega
    | exact hle (by omega) (by omega)
    | exact (hgt (by omega) (by omega)).1
    | exact (hgt (by omega) (by omega)).2.1
    | apply (hgt (by omega) (by omega)).2.2
      rw [clientState_readBitsAtGenProg]

/-- Uniform parameter-free `Realizes .exact` certificate for `writeLeafSlotGenProg`. -/
theorem realizes_writeLeafSlotGen :
    Realizes .exact writeLeafSlotGenProg WordEncoding.encode WordEncoding.encode
      (fun w (a, _) s => LeafSlotPre w a s) (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    obtain ⟨_, hle, hgt⟩ := leafSlotPre_parts h
    first
    | omega
    | exact hle (by omega) (by omega)
    | exact (hgt (by omega) (by omega)).1
    | exact (hgt (by omega) (by omega)).2.1
    | apply (hgt (by omega) (by omega)).2.2
      rw [clientState_writeBitsAtGenProg]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSpillover

end
