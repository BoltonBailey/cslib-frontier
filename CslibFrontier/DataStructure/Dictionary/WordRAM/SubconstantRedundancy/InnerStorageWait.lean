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
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpSwarBTree
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.StorageNode
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
public import CslibFrontier.DataStructure.Memory.TripleFrame
public import CslibFrontier.Foundations.Data.Nat.Bitwise.SwarOnes
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.WramOmega

/-!
# Bitstream-Backed SWAR Lane Locator and Waiting Lists on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 5.2 and 5.3,
`arXiv:2310.20536v1`). Compiles the unsorted unique-match SWAR lane locator (`swarFindEqGenProg`)
and single-word SWAR `WaitingList` (`wait{Clear,Lookup,Push,Remove,Pop}GenProg`) over
`SuccinctWhpSwarProg`, `Bitstream`, and `SwarOnes` into parameter-free (`¬ReadsWidth`) `Memory.Prog`
subroutines with `Memory.FramedTriple` (`cost ≤ 6` lookup, `≤ 12` clear, `≤ 18` push/remove/pop)
and `RealizesBounded`/`Realizes .exact` certificates.

## Main definitions

* `SwarFindEqArgs`, `encSwarFindEqArgs`, `swarEqMask`, `swarFindEq`, `swarFindEqGenProg`,
  `SwarFindEqPre`: unique-match SWAR locator.
* `WaitListEnv`, `encWaitListEnv`, `waitSliceBits`, `waitKeysOff`, `waitValsOff`, `WaitingListRep`:
  `7`-word environment, offsets, and representation invariant for bitstream waiting lists.
* `waitClearGenProg`, `WaitClearPre`, `waitLookupGenProg`, `waitPushGenProg`, `WaitPushPre`,
  `waitRemoveGenProg`, `WaitKeyPre`, `waitPopGenProg`, `WaitPopPre`: `O(1)` waiting-list operations
  and safety preconditions (`WaitKeyPre` is shared by `waitLookupGenProg` and
  `waitRemoveGenProg`).

## Main results

* `swarEqMask_eq_sum`, `swarFindEq_spec`, `realizesBounded_swarFindEqGen`:
  pure and `RealizesBounded .exact` certificates for `swarFindEq`.
* `WaitingListRep.congr`, `waitClear_framedTriple`, `waitLookup_framedTriple`,
  `waitPush_framedTriple`, `waitRemove_framedTriple`, `waitPop_framedTriple`,
  `realizes_waitClearGen`, `realizes_waitLookupGen`, `realizes_waitPushGen`,
  `realizes_waitRemoveGen`, `realizes_waitPopGen`:
  congruence, `Memory.FramedTriple`, and `Realizes .exact` certificates for bitstream waiting
  lists.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.BitString (swarOnes swarOnes_eq_sum swarOnes_lt)
open Finset

/-! ## Section 1: Unsorted unique-match SWAR lane locator (`swarFindEq`) -/

/-- Equality indicator mask `ltMask fpBits m (q + 1) word - ltMask fpBits m q word` across `m`
lanes of width `fpBits + 2`. -/
@[expose] def swarEqMask (fpBits m q word : ℕ) : ℕ :=
  ltMask fpBits m (q + 1) word - ltMask fpBits m q word

/-- Locate the unique lane `j₀ < m` equal to `q` (`(1, j₀)` if present, `(0, 0)` if absent) in
`O(1)` word operations. -/
@[expose] def swarFindEq (fpBits m q word : ℕ) : ℕ × ℕ :=
  if m = 0 then (0, 0)
  else
    let W := fpBits + 2
    let eqm := swarEqMask fpBits m q word
    if eqm = 0 then (0, 0)
    else
      let maskW := 2 ^ W - 1
      let onesJ := (eqm - 1) / maskW
      let onesM := swarOnes W m
      (1, ((onesJ * onesM) >>> ((m - 1) * W)) &&& maskW)

/-- Exact specification of `swarEqMask`: sums `2 ^ (j * (fpBits + 2))` over lanes equal to `q`. -/
theorem swarEqMask_eq_sum {fpBits m q word : ℕ}
    (hq : q < 2 ^ fpBits) (hkw : word < 2 ^ (m * (fpBits + 2)))
    (hlanes : ∀ j < m, laneGet (fpBits + 2) word j < 2 ^ fpBits) :
    swarEqMask fpBits m q word =
      ∑ j ∈ range m,
        (if laneGet (fpBits + 2) word j = q then 1 else 0) * 2 ^ (j * (fpBits + 2)) := by
  dsimp only [swarEqMask]
  rw [ltMask_eq_sum fpBits m (q + 1) word hq hkw hlanes,
    ltMask_eq_sum fpBits m q word hq.le hkw hlanes]
  refine (Nat.eq_sub_of_add_eq ?_).symm
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy (laneGet (fpBits + 2) word j) q with hlt | heq | hgt
  · simp only [hlt.ne, ↓reduceIte, zero_mul, hlt, one_mul, Nat.lt_succ_of_lt hlt, zero_add]
  · simp only [heq, ↓reduceIte, one_mul, lt_self_iff_false, zero_mul, Nat.lt_succ_self, add_zero]
  · simp only [hgt.ne', ↓reduceIte, zero_mul, not_lt.mpr hgt.le,
      not_lt.mpr (Nat.succ_le_of_lt hgt), add_zero]

/-- **Exact specification of `swarFindEq`**: under unique lane occurrence, `swarFindEq` returns
`(1, j₀)` when `j₀ < m` satisfies `laneGet (fpBits + 2) word j₀ = q`, and `(0, 0)` when no lane
`< m` equals `q`. -/
theorem swarFindEq_spec {fpBits m q word : ℕ}
    (hm_pow : m ≤ 2 ^ (fpBits + 2))
    (hq : q < 2 ^ fpBits) (hkw : word < 2 ^ (m * (fpBits + 2)))
    (hlanes : ∀ j < m, laneGet (fpBits + 2) word j < 2 ^ fpBits)
    (huniq : ∀ i < m, ∀ j < m,
      laneGet (fpBits + 2) word i = q → laneGet (fpBits + 2) word j = q → i = j) :
    (∀ j₀ < m, laneGet (fpBits + 2) word j₀ = q →
      swarFindEq fpBits m q word = (1, j₀)) ∧
    ((∀ j < m, laneGet (fpBits + 2) word j ≠ q) →
      swarFindEq fpBits m q word = (0, 0)) := by
  set W := fpBits + 2
  have heqm := swarEqMask_eq_sum hq hkw hlanes
  refine ⟨fun j₀ hj₀ hmatch => ?_, fun hnone => ?_⟩
  · have hsum_single : swarEqMask fpBits m q word = 2 ^ (j₀ * W) := by
      rw [heqm, sum_eq_single j₀]
      · simp [W, hmatch]
      · exact fun j hj hne => by
          rw [ite_eq_right fun h => hne (huniq j (mem_range.mp hj) j₀ hj₀ h hmatch), zero_mul]
      · exact fun hnot => (hnot (mem_range.mpr hj₀)).elim
    have hW : 1 ≤ W := by omega
    have h2W : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
    have hones_lane (k : ℕ) : laneGet W (swarOnes W j₀) k = if k < j₀ then 1 else 0 := by
      have hf1 : swarOnes W j₀ = ∑ j ∈ range j₀, 1 * 2 ^ (j * W) :=
        (swarOnes_eq_sum hW j₀).trans (sum_congr rfl fun _ _ => (one_mul _).symm)
      rw [hf1, laneGet_sum_mul_pow fun _ _ => h2W]
    have hrank_j0 : laneGet W (swarOnes W j₀ * swarOnes W m) (m - 1) = j₀ := by
      rw [laneGet_mul_swarOnes_eq_sum hW (by omega) hj₀.le (swarOnes_lt W j₀)
        (hj₀.trans_le hm_pow) (fun k _ => by
          rw [hones_lane k]
          split_ifs
          omega),
        sum_congr rfl fun k hk => by rw [hones_lane k, ite_eq_left (mem_range.mp hk)]]
      simp only [sum_const, card_range, smul_eq_mul, mul_one]
    dsimp only [swarFindEq]
    rw [ite_eq_right (by omega : m ≠ 0), hsum_single, ite_eq_right (Nat.two_pow_pos _).ne']
    exact Prod.ext rfl hrank_j0
  · dsimp only [swarFindEq]
    by_cases hm0 : m = 0
    · rw [ite_eq_left hm0]
    · have hsum0 : swarEqMask fpBits m q word = 0 :=
        heqm ▸ sum_eq_zero fun j hj => by rw [ite_eq_right (hnone j (mem_range.mp hj)), zero_mul]
      rw [ite_eq_right hm0, hsum0, ite_eq_left rfl]

/-- Argument record `(fpBits, m, q, word)` for `swarFindEqGenProg`: `m` lanes of width
`fpBits + 2` packed in `word`, searching for a unique lane equal to `q`. -/
structure SwarFindEqArgs where
  /-- Fingerprint bit width (`laneWidth = fpBits + 2`). -/
  fpBits : ℕ
  /-- Number of active lanes to inspect. -/
  m : ℕ
  /-- Query fingerprint (`q < 2 ^ fpBits`). -/
  q : ℕ
  /-- Packed word of `m` lanes of width `fpBits + 2`. -/
  word : ℕ
  deriving DecidableEq

/-- Faithful `4`-word encoding of `SwarFindEqArgs`. -/
word_enc_structure encSwarFindEqArgs : SwarFindEqArgs where
  fpBits : wordWords, m : wordWords, q : wordWords, word : wordWords

instance : WordEncoding SwarFindEqArgs := ⟨4, encSwarFindEqArgs⟩

/-- Parameter-free `Memory.Prog` wrapper for `swarFindEq d.fpBits d.m d.q d.word`. -/
def swarFindEqGenProg (d : SwarFindEqArgs) : Memory.Prog (ℕ × ℕ) := do
  if d.m = 0 then pure (0, 0)
  else do
    let W ← pure (d.fpBits + 2)
    let maskW ← pure ((1 <<< W) - 1)
    let onesM ← pure (((1 <<< (d.m * W)) - 1) / maskW)
    let powFp ← pure (1 <<< d.fpBits)
    let lt1 ← pure
      ((((powFp + (d.q + 1)) * onesM - (d.word + onesM)) >>> d.fpBits) &&& onesM)
    let lt0 ← pure
      ((((powFp + d.q) * onesM - (d.word + onesM)) >>> d.fpBits) &&& onesM)
    let eqm ← pure (lt1 - lt0)
    if eqm = 0 then pure (0, 0)
    else do
      let onesJ ← pure ((eqm - 1) / maskW)
      pure (1, ((onesJ * onesM) >>> ((d.m - 1) * W)) &&& maskW)

/-- Pure reduction of `swarFindEqGenProg`. -/
theorem swarFindEqGenProg_eq_pure (d : SwarFindEqArgs) :
    swarFindEqGenProg d = pure (swarFindEq d.fpBits d.m d.q d.word) := by
  dsimp only [swarFindEqGenProg, swarFindEq, swarEqMask, ltMask, swarOnes]
  by_cases hm : d.m = 0
  · simp only [hm, ↓reduceIte]
  · simp only [hm, ↓reduceIte, pure_bind, Nat.one_shiftLeft]
    split_ifs <;> rfl

/-- Pure result equation for `swarFindEqGenProg`. -/
@[simp]
theorem clientResult_swarFindEqGenProg (d : SwarFindEqArgs) (s : Memory.State) :
    (Memory.spec 0).clientResult s (swarFindEqGenProg d) =
      swarFindEq d.fpBits d.m d.q d.word := by
  rw [swarFindEqGenProg_eq_pure, StateTransitionSpec.clientResult_pure]

/-- `swarFindEqGenProg` leaves the memory state unchanged. -/
theorem clientState_swarFindEqGenProg (d : SwarFindEqArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (swarFindEqGenProg d) = s :=
  swarFindEqGenProg_eq_pure d ▸ rfl

/-- `swarFindEqGenProg` issues `0` memory operations. -/
@[simp]
theorem memoryCost_swarFindEqGenProg (d : SwarFindEqArgs) (s : Memory.State) :
    memoryCost (swarFindEqGenProg d) s = 0 :=
  swarFindEqGenProg_eq_pure d ▸ rfl

/-- Safety precondition for `swarFindEqGenProg`. -/
@[expose] def SwarFindEqPre (w : ℕ) (d : SwarFindEqArgs) (_ : Memory.State) : Prop :=
  2 * d.m * (d.fpBits + 2) ≤ w ∧ d.q < 2 ^ d.fpBits ∧
    d.word < 2 ^ (d.m * (d.fpBits + 2)) ∧
    (∀ j < d.m, laneGet (d.fpBits + 2) d.word j < 2 ^ d.fpBits)

private theorem swarFindEq_word_bounds {w fpBits m q word : ℕ}
    (hm_pos : 0 < m) (hmW : 2 * m * (fpBits + 2) ≤ w)
    (hq : q < 2 ^ fpBits) (hword : word < 2 ^ (m * (fpBits + 2)))
    (hlanes : ∀ j < m, laneGet (fpBits + 2) word j < 2 ^ fpBits) :
    let W := fpBits + 2
    let onesM := swarOnes W m
    let lt0 := ltMask fpBits m q word
    let lt1 := ltMask fpBits m (q + 1) word
    m * W < w ∧ W < w ∧ (m - 1) * W < w ∧ 1 < 2 ^ w ∧ 2 ^ W - 1 ≠ 0 ∧ onesM < 2 ^ w ∧
    word + onesM ≤ (2 ^ fpBits + q) * onesM ∧
    (2 ^ fpBits + q) * onesM ≤ (2 ^ fpBits + (q + 1)) * onesM ∧
    (2 ^ fpBits + (q + 1)) * onesM < 2 ^ w ∧ lt0 ≤ lt1 ∧ lt1 < 2 ^ w ∧
    (((lt1 - lt0 - 1) / (2 ^ W - 1)) * onesM) < 2 ^ w ∧
    ((((((lt1 - lt0 - 1) / (2 ^ W - 1)) * onesM) >>> ((m - 1) * W)) &&&
      (2 ^ W - 1)) < 2 ^ w) := by
  intro W onesM lt0 lt1
  have hmW_lt : m * W < w :=
    (one_mul (m * W) ▸ Nat.mul_lt_mul_of_pos_right one_lt_two
      (Nat.mul_pos hm_pos (by omega))).trans_le (Nat.mul_assoc 2 m W ▸ hmW)
  have hW_lt : W < w := (Nat.le_mul_of_pos_left W hm_pos).trans_lt hmW_lt
  have h2W_ge : 4 ≤ 2 ^ W := by
    have := Nat.two_pow_pos fpBits
    rw [show W = fpBits + 2 from rfl, Nat.pow_add]
    omega
  have hmono : lt0 ≤ lt1 := by
    dsimp only [lt0, lt1]
    rw [ltMask_eq_sum fpBits m q word hq.le hword hlanes,
      ltMask_eq_sum fpBits m (q + 1) word hq hword hlanes]
    exact sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by split_ifs <;> omega)
  have hlhs0 := swarRank_lhs_bounds hq.le hword hlanes
  have hlhs1 := swarRank_lhs_bounds hq hword hlanes
  have hlt1_mW : lt1 < 2 ^ (m * W) := ltMask_lt fpBits m (q + 1) word
  have honesJ_mW : (lt1 - lt0 - 1) / (2 ^ W - 1) < 2 ^ (m * W) :=
    (Nat.div_le_self _ _).trans_lt ((Nat.sub_le _ _).trans_lt ((Nat.sub_le _ _).trans_lt hlt1_mW))
  have hprod_lt : ((lt1 - lt0 - 1) / (2 ^ W - 1)) * onesM < 2 ^ w := by
    refine (Nat.mul_lt_mul'' honesJ_mW (swarOnes_lt W m)).trans_le ?_
    rw [← Nat.pow_add, ← two_mul, ← Nat.mul_assoc]
    exact Nat.pow_le_pow_right two_pos hmW
  exact ⟨hmW_lt, hW_lt, (Nat.mul_le_mul_right W (Nat.sub_le m 1)).trans_lt hmW_lt,
    Nat.one_lt_two_pow (by omega), by omega,
    (swarOnes_lt W m).trans (Nat.pow_lt_pow_right Nat.one_lt_two hmW_lt),
    hlhs0.1, Nat.mul_le_mul_right _ (by omega),
    hlhs1.2.trans (Nat.pow_lt_pow_right Nat.one_lt_two hmW_lt), hmono,
    hlt1_mW.trans (Nat.pow_lt_pow_right Nat.one_lt_two hmW_lt), hprod_lt,
    Nat.and_le_right.trans_lt ((Nat.sub_lt (Nat.two_pow_pos W) Nat.one_pos).trans_le
      (Nat.pow_le_pow_right Nat.two_pos hW_lt.le))⟩

/-- Uniform parameter-free frontier-bounded `RealizesBounded .exact` certificate for
`swarFindEqGenProg`. -/
theorem realizesBounded_swarFindEqGen :
    RealizesBounded .exact swarFindEqGenProg
      (WordEncoding.encode (α := SwarFindEqArgs))
      (WordEncoding.encode (α := ℕ × ℕ)) SwarFindEqPre (fun _ _ => 0) := by
  realize
  all_goals
    clear hwords
    obtain ⟨hmW, hq1, hword, hlanes⟩ := h
    have hm_pos : 0 < d.m := by omega
    obtain ⟨hmW_lt, hW_lt, htop_lt, h1_lt, hmsk_ne, honesM_w, hadd0, hle01, hmul1, hmono,
      hlt1_w, hprod_w, hout_w⟩ := swarFindEq_word_bounds hm_pos hmW hq1 hword hlanes
    dsimp only [ltMask, swarOnes, Fits] at *
    try simp only [Nat.one_shiftLeft] at *
    have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
    first
    | exact h1_lt | exact hmsk_ne | exact hadd0 | exact hadd0.trans hle01 | exact hmono
    | omega
    | fits [hmW_lt, hW_lt, htop_lt, honesM_w, hadd0, hle01, hmul1, hmono, hlt1_w, hprod_w, hout_w]

private theorem realizes_swarFindEqGen :
    Realizes .exact swarFindEqGenProg WordEncoding.encode WordEncoding.encode
      SwarFindEqPre (fun _ _ => 0) :=
  realizesBounded_swarFindEqGen.toRealizes

/-! ## Section 2: Bitstream-backed SWAR `WaitingList` (`2 ≤ ℓ ≤ depth`) -/

/-- Runtime environment for a single node's bitstream-backed `WaitingList`. -/
structure WaitListEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Starting bit offset of `cnt` (`keysWord` and `valsWord` follow contiguously). -/
  waitBitOff : ℕ
  /-- Waiting-list capacity `cap = P.waitCap ℓ`. -/
  cap : ℕ
  /-- Bit width storing `cnt` (`cap < 2 ^ cntBits`). -/
  cntBits : ℕ
  /-- Current-level ID bit width `I_cur = P.idBits ℓ`. -/
  idCurBits : ℕ
  /-- Parent-level ID bit width `I_prev = P.idBits (ℓ - 1)`. -/
  idPrevBits : ℕ
  deriving DecidableEq

/-- Faithful `7`-word encoding of `WaitListEnv`. -/
word_enc_structure encWaitListEnv : WaitListEnv where
  w : wordWords, streamBase : wordWords, waitBitOff : wordWords, cap : wordWords,
  cntBits : wordWords, idCurBits : wordWords, idPrevBits : wordWords

instance : WordEncoding WaitListEnv := ⟨7, encWaitListEnv⟩

/-- Total bitstream width `cntBits + cap * (idCurBits + 4) + cap * idPrevBits` of `e`. -/
@[expose] def waitSliceBits (e : WaitListEnv) : ℕ :=
  e.cntBits + e.cap * (e.idCurBits + 4) + e.cap * e.idPrevBits

/-- Bit offset of `keysWord` inside a `WaitListEnv` slice. -/
@[expose] def waitKeysOff (e : WaitListEnv) : ℕ := e.waitBitOff + e.cntBits

/-- Bit offset of `valsWord` inside a `WaitListEnv` slice. -/
@[expose] def waitValsOff (e : WaitListEnv) : ℕ :=
  e.waitBitOff + e.cntBits + e.cap * (e.idCurBits + 4)

attribute [local wram_arith] waitSliceBits waitKeysOff waitValsOff

/-- Pure bitstream representation invariant tying `[e.waitBitOff, e.waitBitOff + waitSliceBits e)`
in `mem` to `wl : WaitingList e.idCurBits e.idPrevBits e.cap` in exact list order. -/
structure WaitingListRep (e : WaitListEnv)
    (wl : WaitingList e.idCurBits e.idPrevBits e.cap) (mem : ℕ → ℕ) : Prop where
  /-- Capacity fits in `cntBits` bits. -/
  cap_lt_pow_cnt : e.cap < 2 ^ e.cntBits
  /-- Parent ID width is positive. -/
  idPrev_pos : 1 ≤ e.idPrevBits
  /-- `cnt` field fits in a machine word. -/
  cntBits_le_w : e.cntBits ≤ e.w
  /-- Double `keysWord` lane span fits in a machine word for `swarFindEqGenProg`. -/
  two_cap_keys_le_w : 2 * (e.cap + 1) * (e.idCurBits + 4) ≤ e.w
  /-- `valsWord` lane span plus one extra lane fits in a machine word. -/
  cap_vals_le_w : (e.cap + 1) * e.idPrevBits ≤ e.w
  /-- Stored count matches `wl.entries.length`. -/
  cnt_eq : readBitsAt e.streamBase e.waitBitOff e.cntBits e.w mem = wl.entries.length
  /-- Packed key lanes fit within `wl.entries.length` lanes. -/
  keys_lt : readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w mem <
    2 ^ (wl.entries.length * (e.idCurBits + 4))
  /-- Packed value lanes fit within `wl.entries.length` lanes. -/
  vals_lt : readBitsAt e.streamBase (waitValsOff e) (e.cap * e.idPrevBits) e.w mem <
    2 ^ (wl.entries.length * e.idPrevBits)
  /-- Each key lane `j` stores `(wl.entries[j]).1.val + 1`. -/
  key_lane_eq : ∀ (j : ℕ) (hj : j < wl.entries.length),
    laneGet (e.idCurBits + 4)
      (readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w mem) j =
      (wl.entries[j]).1.val + 1
  /-- Each value lane `j` stores `(wl.entries[j]).2.val`. -/
  val_lane_eq : ∀ (j : ℕ) (hj : j < wl.entries.length),
    laneGet e.idPrevBits
      (readBitsAt e.streamBase (waitValsOff e) (e.cap * e.idPrevBits) e.w mem) j =
      (wl.entries[j]).2.val

/-- Congruence of `WaitingListRep` under equal bitstream reads in
`[e.waitBitOff, e.waitBitOff + waitSliceBits e)`. -/
theorem WaitingListRep.congr {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {mem mem' : ℕ → ℕ}
    (h : WaitingListRep e wl mem)
    (heq : ∀ off width, e.waitBitOff ≤ off → off + width ≤ e.waitBitOff + waitSliceBits e →
      readBitsAt e.streamBase off width e.w mem' =
        readBitsAt e.streamBase off width e.w mem) :
    WaitingListRep e wl mem' := by
  have hc := heq e.waitBitOff e.cntBits le_rfl (by wram_omega)
  have hk := heq (waitKeysOff e) (e.cap * (e.idCurBits + 4)) (by wram_omega) (by wram_omega)
  have hv := heq (waitValsOff e) (e.cap * e.idPrevBits) (by wram_omega) (by wram_omega)
  exact { h with
    cnt_eq := hc.trans h.cnt_eq, keys_lt := hk ▸ h.keys_lt, vals_lt := hv ▸ h.vals_lt,
    key_lane_eq := fun j hj => hk ▸ h.key_lane_eq j hj,
    val_lane_eq := fun j hj => hv ▸ h.val_lane_eq j hj }

private theorem WaitingListRep.w_pos {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {mem : ℕ → ℕ}
    (h : WaitingListRep e wl mem) : 0 < e.w :=
  lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos _)) (Nat.succ_pos _))
    h.two_cap_keys_le_w

private theorem WaitingListRep.cap_keys_mul_le_w {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {mem : ℕ → ℕ}
    (h : WaitingListRep e wl mem) : e.cap * (e.idCurBits + 4) ≤ e.w :=
  (Nat.mul_le_mul_right _ (by omega : e.cap ≤ 2 * (e.cap + 1))).trans h.two_cap_keys_le_w

private theorem WaitingListRep.cap_vals_mul_le_w {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {mem : ℕ → ℕ}
    (h : WaitingListRep e wl mem) : e.cap * e.idPrevBits ≤ e.w :=
  (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans h.cap_vals_le_w

private def waitWrite3Prog (e : WaitListEnv) (cntVal keysVal valsVal : ℕ) : Memory.Prog Unit := do
  writeBitsAtGenProg (⟨e.streamBase, e.waitBitOff, e.cntBits, e.w⟩, cntVal)
  writeBitsAtGenProg (⟨e.streamBase, waitKeysOff e, e.cap * (e.idCurBits + 4), e.w⟩, keysVal)
  writeBitsAtGenProg (⟨e.streamBase, waitValsOff e, e.cap * e.idPrevBits, e.w⟩, valsVal)

private def waitWrite3Mem (e : WaitListEnv) (mem : ℕ → ℕ) (cntVal keysVal valsVal : ℕ) :
    ℕ → ℕ :=
  writeBitsAt e.streamBase (waitValsOff e) (e.cap * e.idPrevBits) e.w
    (writeBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w
      (writeBitsAt e.streamBase e.waitBitOff e.cntBits e.w mem cntVal) keysVal) valsVal

private theorem waitWrite3_outside {w : ℕ} {e : WaitListEnv} (hew : e.w = w) (hw_pos : 0 < w)
    (mem : ℕ → ℕ) (cntVal keysVal valsVal : ℕ) :
    ∀ off width, (off + width ≤ e.waitBitOff ∨ e.waitBitOff + waitSliceBits e ≤ off) →
      readBitsAt e.streamBase off width w (waitWrite3Mem e mem cntVal keysVal valsVal) =
        readBitsAt e.streamBase off width w mem := by
  intro off width hdisj
  subst hew
  dsimp only [waitWrite3Mem]
  rw [readBitsAt_writeBitsAt_of_disjoint hw_pos
      (hdisj.elim (fun h => Or.inr (by wram_omega)) (fun h => Or.inl (by wram_omega))),
    readBitsAt_writeBitsAt_of_disjoint hw_pos
      (hdisj.elim (fun h => Or.inr (by wram_omega)) (fun h => Or.inl (by wram_omega))),
    readBitsAt_writeBitsAt_of_disjoint hw_pos
      (hdisj.elim Or.inr (fun h => Or.inl (by wram_omega)))]

private theorem waitWrite3_framedTriple {w totalBits : ℕ} {e : WaitListEnv} {s : Memory.State}
    (hew : e.w = w) (hw_pos : 0 < w) (hwf : Memory.WellFormed w s)
    (hc_w : e.cntBits ≤ w) (hk_w : e.cap * (e.idCurBits + 4) ≤ w) (hv_w : e.cap * e.idPrevBits ≤ w)
    (hbd : e.waitBitOff + waitSliceBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (cntVal keysVal valsVal : ℕ) :
    Memory.FramedTriple w s (waitWrite3Prog e cntVal keysVal valsVal) 12
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧ t.mem = waitWrite3Mem e s.mem cntVal keysVal valsVal ∧
      (∀ off width, (off + width ≤ e.waitBitOff ∨ e.waitBitOff + waitSliceBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  subst hew
  have hw1 := writeBitsAtGenProg_framedTriple (a := ⟨e.streamBase, e.waitBitOff, e.cntBits, e.w⟩)
    (val := cntVal) rfl hc_w (by wram_omega) hwf hfr
  have hwf1 := hwf.writeBitsAt (base := e.streamBase) (bitPos := e.waitBitOff) hc_w cntVal
  have hw2 := writeBitsAtGenProg_framedTriple (a := ⟨e.streamBase, waitKeysOff e,
    e.cap * (e.idCurBits + 4), e.w⟩) (val := keysVal) rfl hk_w (by wram_omega) hwf1 hfr
  have hw3 := writeBitsAtGenProg_framedTriple (a := ⟨e.streamBase, waitValsOff e,
    e.cap * e.idPrevBits, e.w⟩) (val := valsVal) rfl hv_w (by wram_omega)
    (hwf1.writeBitsAt (base := e.streamBase) (bitPos := waitKeysOff e) hk_w keysVal) hfr
  refine hw1.call (c₂ := 8) subset_rfl fun _ _ ht1 _ => ?_
  subst ht1
  refine hw2.call (c₂ := 4) subset_rfl fun _ _ ht2 _ => ?_
  subst ht2
  exact hw3.mono le_rfl fun _ _ ht3 =>
    ht3 ▸ ⟨rfl, rfl, waitWrite3_outside rfl hw_pos s.mem cntVal keysVal valsVal⟩

private theorem waitWrite3_rep {e : WaitListEnv}
    {wl' : WaitingList e.idCurBits e.idPrevBits e.cap} (mem : ℕ → ℕ)
    (hcap_cnt : e.cap < 2 ^ e.cntBits) (hip_pos : 1 ≤ e.idPrevBits)
    (hc_w : e.cntBits ≤ e.w) (hk2_w : 2 * (e.cap + 1) * (e.idCurBits + 4) ≤ e.w)
    (hv_w : (e.cap + 1) * e.idPrevBits ≤ e.w)
    {kw' vw' : ℕ} (hkw_lt : kw' < 2 ^ (wl'.entries.length * (e.idCurBits + 4)))
    (hvw_lt : vw' < 2 ^ (wl'.entries.length * e.idPrevBits))
    (hkl : ∀ (j : ℕ) (hj : j < wl'.entries.length),
      laneGet (e.idCurBits + 4) kw' j = (wl'.entries[j]).1.val + 1)
    (hvl : ∀ (j : ℕ) (hj : j < wl'.entries.length),
      laneGet e.idPrevBits vw' j = (wl'.entries[j]).2.val) :
    WaitingListRep e wl' (waitWrite3Mem e mem wl'.entries.length kw' vw') := by
  have hew_pos : 0 < e.w :=
    lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos two_pos (Nat.succ_pos _)) (Nat.succ_pos _)) hk2_w
  have hcnt_rd : readBitsAt e.streamBase e.waitBitOff e.cntBits e.w
      (waitWrite3Mem e mem wl'.entries.length kw' vw') = wl'.entries.length := by
    dsimp only [waitWrite3Mem]
    rw [readBitsAt_writeBitsAt_of_disjoint hew_pos (Or.inr (by wram_omega)),
      readBitsAt_writeBitsAt_of_disjoint hew_pos (Or.inr (by wram_omega)),
      readBitsAt_writeBitsAt_self _ _ _ _ _ (wl'.len_le.trans_lt hcap_cnt)]
  have hkw_rd : readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w
      (waitWrite3Mem e mem wl'.entries.length kw' vw') = kw' := by
    dsimp only [waitWrite3Mem]
    rw [readBitsAt_writeBitsAt_of_disjoint hew_pos (Or.inr (by wram_omega)),
      readBitsAt_writeBitsAt_self _ _ _ _ _
        (hkw_lt.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ wl'.len_le)))]
  have hvw_rd : readBitsAt e.streamBase (waitValsOff e) (e.cap * e.idPrevBits) e.w
      (waitWrite3Mem e mem wl'.entries.length kw' vw') = vw' :=
    readBitsAt_writeBitsAt_self _ _ _ _ _
      (hvw_lt.trans_le (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ wl'.len_le)))
  exact ⟨hcap_cnt, hip_pos, hc_w, hk2_w, hv_w, hcnt_rd, hkw_rd.symm ▸ hkw_lt,
    hvw_rd.symm ▸ hvw_lt, fun j hj => hkw_rd.symm ▸ hkl j hj, fun j hj => hvw_rd.symm ▸ hvl j hj⟩

private def WaitWrite3Pre (w : ℕ) (e : WaitListEnv) (s : Memory.State) : Prop :=
  ∃ totalBits, e.w = w ∧ e.cntBits ≤ w ∧ e.idCurBits + 4 ≤ w ∧ e.idPrevBits ≤ w ∧
    e.cap * (e.idCurBits + 4) ≤ w ∧ e.cap * e.idPrevBits ≤ w ∧
    e.waitBitOff + waitSliceBits e < totalBits ∧ Fits w totalBits ∧
    e.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem realizes_waitWrite3 :
    Realizes .exact
      (fun ((e, cntVal), (keysVal, valsVal)) => waitWrite3Prog e cntVal keysVal valsVal)
      (WordEncoding.encode (α := (WaitListEnv × ℕ) × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w ((e, _), _) s => WaitWrite3Pre w e s) (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨⟨e, _⟩, ⟨_, _⟩⟩
    obtain ⟨totalBits, rfl, hc_w, hic4_w, hip_w, hk_w, hv_w, hbd, hfit_tb, hfr⟩ := h
    have hw_pos : 0 < e.w := Nat.lt_of_lt_of_le (Nat.add_pos_right _ (by decide)) hic4_w
    try repeat rw [clientState_writeBitsAtGenProg] at *
    dsimp only [BitAccessPre, Fits] at *
    first
    | exact ⟨totalBits, rfl, hw_pos, hc_w, by omega, hfr⟩
    | exact ⟨totalBits, rfl, hw_pos, hk_w, by wram_omega, hfr⟩
    | exact ⟨totalBits, rfl, hw_pos, hv_w, by wram_omega, hfr⟩
    | exact hk_w.trans_lt Nat.lt_two_pow_self
    | exact hic4_w.trans_lt Nat.lt_two_pow_self
    | exact hv_w.trans_lt Nat.lt_two_pow_self
    | exact (by wram_omega : waitKeysOff e < totalBits).trans hfit_tb
    | exact (by wram_omega : waitValsOff e < totalBits).trans hfit_tb

private theorem wait_key_lanes_lt {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {mem : ℕ → ℕ}
    (hrep : WaitingListRep e wl mem) :
    ∀ j < wl.entries.length,
      laneGet (e.idCurBits + 4)
        (readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w mem) j <
        2 ^ (e.idCurBits + 2) := fun j hj => by
  rw [hrep.key_lane_eq j hj]
  have := (wl.entries[j]).1.isLt
  rw [Nat.pow_add]
  omega

private theorem wait_key_lanes_uniq {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {mem : ℕ → ℕ}
    (hrep : WaitingListRep e wl mem) (q : ℕ) :
    ∀ i < wl.entries.length, ∀ j < wl.entries.length,
      laneGet (e.idCurBits + 4)
        (readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w mem) i = q →
      laneGet (e.idCurBits + 4)
        (readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w mem) j = q →
      i = j := by
  intro i hi j hj hli hlj
  rw [hrep.key_lane_eq i hi] at hli
  rw [hrep.key_lane_eq j hj] at hlj
  have hnd := List.nodup_iff_injective_getElem.mp wl.nodup_fst
  exact Fin.val_eq_of_eq (@hnd ⟨i, by simpa only [List.length_map] using hi⟩
    ⟨j, by simpa only [List.length_map] using hj⟩ (by
      simpa only [List.getElem_map] using Fin.ext (by
        omega : (wl.entries[i]).1.val = (wl.entries[j]).1.val)))

private theorem WaitingListRep.idPrev_lt_w {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {mem : ℕ → ℕ}
    (hrep : WaitingListRep e wl mem) (hcap : 1 ≤ e.cap) : e.idPrevBits < e.w :=
  (one_mul e.idPrevBits ▸ Nat.mul_lt_mul_of_pos_right (by omega : 1 < e.cap + 1)
    hrep.idPrev_pos).trans_le hrep.cap_vals_le_w

private theorem wait_len_pos_of_nonempty {idCur idPrev cap : ℕ}
    {wl : WaitingList idCur idPrev cap} (hne : wl.dom.Nonempty) : 0 < wl.entries.length := by
  rcases hne with ⟨x, hx⟩
  rw [wl.mem_dom_iff] at hx
  exact List.length_pos_of_ne_nil fun h0 => by simp [h0] at hx

private theorem wait_empty_len (idCur idPrev cap : ℕ) :
    (WaitingList.empty idCur idPrev cap).entries.length = 0 := by
  rw [(WaitingList.empty _ _ _).entries_eq_nil_iff_dom_empty.mpr WaitingList.dom_empty,
    List.length_nil]

private theorem wait_read_bounds {w totalBits : ℕ} {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {s : Memory.State}
    (hew : e.w = w) (hrep : WaitingListRep e wl s.mem)
    (hbd : e.waitBitOff + waitSliceBits e < totalBits) (hfit_tb : Fits w totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    e.idCurBits + 4 < w ∧ WaitWrite3Pre w e s ∧
    BitAccessPre w ⟨e.streamBase, e.waitBitOff, e.cntBits, e.w⟩ s ∧
    BitAccessPre w ⟨e.streamBase, waitKeysOff e, e.cap * (e.idCurBits + 4), e.w⟩ s ∧
    BitAccessPre w ⟨e.streamBase, waitValsOff e, e.cap * e.idPrevBits, e.w⟩ s ∧
    Fits w (waitKeysOff e) ∧ Fits w (waitValsOff e) ∧
    Fits w (e.cap * (e.idCurBits + 4)) ∧ Fits w (e.cap * e.idPrevBits) ∧
    Fits w (e.idCurBits + 2) ∧ Fits w (e.idCurBits + 4) ∧
    (wl.entries.length + 1) * (e.idCurBits + 4) < w ∧ wl.entries.length * e.idPrevBits < w := by
  subst hew
  have hw_pos : 0 < e.w := hrep.w_pos
  have hic4_lt : e.idCurBits + 4 < e.w :=
    (one_mul (e.idCurBits + 4) ▸ Nat.mul_lt_mul_of_pos_right
      (by omega : 1 < 2 * (e.cap + 1)) (Nat.succ_pos _)).trans_le hrep.two_cap_keys_le_w
  have hk_w : e.cap * (e.idCurBits + 4) ≤ e.w := hrep.cap_keys_mul_le_w
  have hv_w : e.cap * e.idPrevBits ≤ e.w := hrep.cap_vals_mul_le_w
  have hip_w : e.idPrevBits ≤ e.w :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hrep.cap_vals_le_w
  have hk_s_lt : (wl.entries.length + 1) * (e.idCurBits + 4) < e.w :=
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ wl.len_le)).trans_lt
      ((Nat.one_mul _ ▸ Nat.mul_lt_mul_of_pos_right one_lt_two
        (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))).trans_le
        (Nat.mul_assoc 2 _ _ ▸ hrep.two_cap_keys_le_w))
  have hv_len_lt : wl.entries.length * e.idPrevBits < e.w :=
    (Nat.mul_le_mul_right _ wl.len_le).trans_lt
      ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hrep.idPrev_pos).trans_le
        hrep.cap_vals_le_w)
  exact ⟨hic4_lt, ⟨totalBits, rfl, hrep.cntBits_le_w, hic4_lt.le, hip_w, hk_w, hv_w, hbd, hfit_tb,
      hfr⟩,
    ⟨totalBits, rfl, hw_pos, hrep.cntBits_le_w, by dsimp only; omega, hfr⟩,
    ⟨totalBits, rfl, hw_pos, hk_w, by wram_omega, hfr⟩,
    ⟨totalBits, rfl, hw_pos, hv_w, by wram_omega, hfr⟩,
    (by wram_omega : waitKeysOff e < totalBits).trans hfit_tb,
    (by wram_omega : waitValsOff e < totalBits).trans hfit_tb,
    hk_w.trans_lt Nat.lt_two_pow_self, hv_w.trans_lt Nat.lt_two_pow_self,
    (by omega : e.idCurBits + 2 ≤ e.w).trans_lt Nat.lt_two_pow_self,
    hic4_lt.le.trans_lt Nat.lt_two_pow_self, hk_s_lt, hv_len_lt⟩

private theorem wait_delete_pres {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {s : Memory.State}
    (hrep : WaitingListRep e wl s.mem) {j₀ : ℕ} (hj₀ : j₀ < wl.entries.length)
    (hk_s_lt : (wl.entries.length + 1) * (e.idCurBits + 4) < e.w)
    (hv_len_lt : wl.entries.length * e.idPrevBits < e.w) :
    (∃ m, 0 < e.idCurBits + 4 ∧ j₀ ≤ m ∧ (m + 1) * (e.idCurBits + 4) < e.w ∧
      readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w s.mem <
        2 ^ ((m + 1) * (e.idCurBits + 4))) ∧
    (∃ m, 0 < e.idPrevBits ∧ j₀ ≤ m ∧ (m + 1) * e.idPrevBits < e.w ∧
      readBitsAt e.streamBase (waitValsOff e) (e.cap * e.idPrevBits) e.w s.mem <
        2 ^ ((m + 1) * e.idPrevBits)) := by
  have hlen1 : wl.entries.length - 1 + 1 = wl.entries.length := by omega
  exact ⟨⟨wl.entries.length - 1, Nat.succ_pos _, by omega,
      (Nat.mul_le_mul_right _ (Nat.le_succ_of_le (Nat.le_of_eq hlen1))).trans_lt hk_s_lt,
      hlen1 ▸ hrep.keys_lt⟩,
    ⟨wl.entries.length - 1, hrep.idPrev_pos, by omega,
      (Nat.mul_le_mul_right _ (Nat.le_of_eq hlen1)).trans_lt hv_len_lt, hlen1 ▸ hrep.vals_lt⟩⟩

private theorem wait_findEq_bounds {w : ℕ} {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {mem : ℕ → ℕ} {k : ℕ}
    (hew : e.w = w) (hrep : WaitingListRep e wl mem) (hk_lt : k < 2 ^ e.idCurBits) :
    let res := swarFindEq (e.idCurBits + 2) wl.entries.length (k + 1)
      (readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) w mem)
    (res = (0, 0) ∧ ∀ j < wl.entries.length,
      laneGet (e.idCurBits + 4)
        (readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) w mem) j ≠ k + 1) ∨
    (∃ j₀ < wl.entries.length, res = (1, j₀) ∧
      laneGet (e.idCurBits + 4)
        (readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) w mem) j₀ =
        k + 1) := by
  subst hew
  have hm_pow : wl.entries.length ≤ 2 ^ (e.idCurBits + 2 + 2) :=
    (wl.card_dom.symm.trans_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))).trans
      (Nat.pow_le_pow_right Nat.two_pos (by omega))
  have hfe_sp := swarFindEq_spec hm_pow
    (by
      rw [Nat.pow_add]
      omega)
    hrep.keys_lt (wait_key_lanes_lt hrep) (wait_key_lanes_uniq hrep (k + 1))
  by_cases hex : ∃ j < wl.entries.length,
      laneGet (e.idCurBits + 4) (readBitsAt e.streamBase (waitKeysOff e)
        (e.cap * (e.idCurBits + 4)) e.w mem) j = k + 1
  · obtain ⟨j₀, hj₀, hmj⟩ := hex
    exact Or.inr ⟨j₀, hj₀, hfe_sp.1 j₀ hj₀ hmj, hmj⟩
  · have hnone : ∀ j < wl.entries.length,
        laneGet (e.idCurBits + 4) (readBitsAt e.streamBase (waitKeysOff e)
          (e.cap * (e.idCurBits + 4)) e.w mem) j ≠ k + 1 := fun j hj h => hex ⟨j, hj, h⟩
    exact Or.inl ⟨hfe_sp.2 hnone, hnone⟩

private theorem wait_findEq_hit {w : ℕ} {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {mem : ℕ → ℕ} {k : ℕ}
    (hew : e.w = w) (hrep : WaitingListRep e wl mem)
    (hk_lt : k < 2 ^ e.idCurBits)
    (hfound : (swarFindEq (e.idCurBits + 2) wl.entries.length (k + 1)
      (readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) w mem)).1 ≠ 0) :
    ∃ j₀ < wl.entries.length,
      swarFindEq (e.idCurBits + 2) wl.entries.length (k + 1)
        (readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) w mem) = (1, j₀) ∧
      1 ≤ e.cap ∧ e.idPrevBits < w ∧ Fits w (j₀ * e.idPrevBits) := by
  subst hew
  rcases wait_findEq_bounds rfl hrep hk_lt with ⟨h0, _⟩ | ⟨j₀, hj₀, hfe, _⟩
  · exact absurd (congrArg Prod.fst h0) hfound
  · have hcap_pos : 1 ≤ e.cap := Nat.one_le_of_lt (hj₀.trans_le wl.len_le)
    have hji_lt : j₀ * e.idPrevBits < e.w :=
      (Nat.mul_lt_mul_of_pos_right (hj₀.trans_le wl.len_le) hrep.idPrev_pos).trans_le
        hrep.cap_vals_mul_le_w
    exact ⟨j₀, hj₀, hfe, hcap_pos, hrep.idPrev_lt_w hcap_pos, hji_lt.trans Nat.lt_two_pow_self⟩

/-- Clear a waiting list in `O(1)` memory operations (`WaitingList.empty`). -/
def waitClearGenProg : WaitListEnv → Memory.Prog Unit
  | e => waitWrite3Prog e 0 0 0

/-- Safety precondition for `waitClearGenProg`. -/
@[expose] def WaitClearPre (w : ℕ) : WaitListEnv → Memory.State → Prop
  | e, s =>
    ∃ totalBits, e.w = w ∧ e.cntBits ≤ w ∧ (e.cap + 1) * (e.idCurBits + 4) ≤ w ∧
      (e.cap + 1) * e.idPrevBits ≤ w ∧ e.waitBitOff + waitSliceBits e < totalBits ∧
      Fits w totalBits ∧ e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `waitClearGenProg`, proving cost `≤ 12`,
bitstream-confined frame, `WaitingList.empty` representation, and disjoint-bit preservation. -/
theorem waitClear_framedTriple {w totalBits : ℕ} {e : WaitListEnv} {s : Memory.State}
    (hew : e.w = w) (hwf : Memory.WellFormed w s)
    (hcap_cnt : e.cap < 2 ^ e.cntBits) (hip_pos : 1 ≤ e.idPrevBits)
    (hc_w : e.cntBits ≤ w) (hk2_w : 2 * (e.cap + 1) * (e.idCurBits + 4) ≤ w)
    (hv_w : (e.cap + 1) * e.idPrevBits ≤ w) (hbd : e.waitBitOff + waitSliceBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) :
    Memory.FramedTriple w s (waitClearGenProg e) 12
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧
      WaitingListRep e (WaitingList.empty e.idCurBits e.idPrevBits e.cap) t.mem ∧
      (∀ off width, (off + width ≤ e.waitBitOff ∨ e.waitBitOff + waitSliceBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  have hw_pos : 0 < w :=
    lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos two_pos (Nat.succ_pos _)) (Nat.succ_pos _)) hk2_w
  have hk_w : e.cap * (e.idCurBits + 4) ≤ w :=
    (Nat.mul_le_mul_right _ (by omega : e.cap ≤ 2 * (e.cap + 1))).trans hk2_w
  have hv_w' : e.cap * e.idPrevBits ≤ w := (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hv_w
  have hnil := wait_empty_len e.idCurBits e.idPrevBits e.cap
  refine (waitWrite3_framedTriple hew hw_pos hwf hc_w hk_w hv_w' hbd hfr 0 0 0).mono le_rfl
    fun _ _ ⟨hfr', hmem', hout⟩ => ⟨hfr', hmem'.symm ▸ hnil ▸
      waitWrite3_rep (wl' := WaitingList.empty e.idCurBits e.idPrevBits e.cap) (kw' := 0) (vw' := 0)
        s.mem hcap_cnt hip_pos (hew ▸ hc_w) (hew ▸ hk2_w) (hew ▸ hv_w)
        (hnil.symm ▸ Nat.two_pow_pos _) (hnil.symm ▸ Nat.two_pow_pos _)
        (fun _ hj => absurd (hnil ▸ hj) (Nat.not_lt_zero _))
        (fun _ hj => absurd (hnil ▸ hj) (Nat.not_lt_zero _)), hout⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `waitClearGenProg`. -/
theorem realizes_waitClearGen :
    Realizes .exact waitClearGenProg (WordEncoding.encode (α := WaitListEnv))
      (WordEncoding.encode (α := Unit)) WaitClearPre (fun _ _ => 0) := by
  realize [realizes_waitWrite3]
  set e := d
  obtain ⟨totalBits, rfl, hc_w, hk1_w, hv1_w, hbd, hfit_tb, hfr⟩ := h
  exact ⟨totalBits, rfl, hc_w,
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hk1_w,
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hv1_w,
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hk1_w,
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hv1_w, hbd, hfit_tb, hfr⟩

private structure WaitFindOut where
  cnt : ℕ
  keysWord : ℕ
  found : ℕ
  idx : ℕ

private word_enc_structure encWaitFindOut : WaitFindOut where
  cnt : wordWords, keysWord : wordWords, found : wordWords, idx : wordWords

private instance : WordEncoding WaitFindOut := ⟨4, encWaitFindOut⟩

private def waitFindGenProg : (WaitListEnv × ℕ) → Memory.Prog WaitFindOut
  | (e, k) => do
    let cnt ← readBitsAtGenProg ⟨e.streamBase, e.waitBitOff, e.cntBits, e.w⟩
    let keysWord ← readBitsAtGenProg ⟨e.streamBase, waitKeysOff e, e.cap * (e.idCurBits + 4), e.w⟩
    let res ← swarFindEqGenProg ⟨e.idCurBits + 2, cnt, k + 1, keysWord⟩
    pure ⟨cnt, keysWord, res.1, res.2⟩

private theorem clientState_waitFindGenProg (e : WaitListEnv) (k : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (waitFindGenProg (e, k)) = s := by
  dsimp only [waitFindGenProg]
  rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
  rw [StateTransitionSpec.clientState_bind, clientState_readBitsAtGenProg]
  rw [StateTransitionSpec.clientState_bind, clientState_swarFindEqGenProg]
  rfl

private theorem clientResult_waitFindGenProg (e : WaitListEnv) (k : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (waitFindGenProg (e, k)) =
      ⟨readBitsAt e.streamBase e.waitBitOff e.cntBits e.w s.mem,
        readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w s.mem,
        (swarFindEq (e.idCurBits + 2)
          (readBitsAt e.streamBase e.waitBitOff e.cntBits e.w s.mem) (k + 1)
          (readBitsAt e.streamBase (waitKeysOff e)
            (e.cap * (e.idCurBits + 4)) e.w s.mem)).1,
        (swarFindEq (e.idCurBits + 2)
          (readBitsAt e.streamBase e.waitBitOff e.cntBits e.w s.mem) (k + 1)
          (readBitsAt e.streamBase (waitKeysOff e)
            (e.cap * (e.idCurBits + 4)) e.w s.mem)).2⟩ := by
  dsimp only [waitFindGenProg]
  rw [StateTransitionSpec.clientResult_bind, clientResult_readBitsAtGenProg,
    clientState_readBitsAtGenProg]
  rw [StateTransitionSpec.clientResult_bind, clientResult_readBitsAtGenProg,
    clientState_readBitsAtGenProg]
  rw [StateTransitionSpec.clientResult_bind, clientResult_swarFindEqGenProg,
    clientState_swarFindEqGenProg]
  rfl

/-- Shared safety precondition for key-indexed `WaitingList` operations (`waitLookupGenProg` and
`waitRemoveGenProg`). -/
@[expose] def WaitKeyPre (w : ℕ) : (WaitListEnv × ℕ) → Memory.State → Prop
  | (e, k), s =>
    ∃ (totalBits : ℕ) (wl : WaitingList e.idCurBits e.idPrevBits e.cap),
      e.w = w ∧ k < 2 ^ e.idCurBits ∧
      WaitingListRep e wl s.mem ∧ e.waitBitOff + waitSliceBits e < totalBits ∧ Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem wait_key_swarPre {w k : ℕ} {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {mem : ℕ → ℕ} (s : Memory.State)
    (hew : e.w = w) (hrep : WaitingListRep e wl mem) (hk_lt : k < 2 ^ e.idCurBits) :
    SwarFindEqPre w ⟨e.idCurBits + 2, wl.entries.length, k + 1,
      readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) w mem⟩ s ∧
    Fits w (k + 1) := by
  subst hew
  have hic4_w : e.idCurBits + 4 ≤ e.w :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * (e.cap + 1))).trans hrep.two_cap_keys_le_w
  have hk1_lt : k + 1 < 2 ^ (e.idCurBits + 2) := by
    rw [Nat.pow_add]
    omega
  have h2m_le : 2 * wl.entries.length * (e.idCurBits + 2 + 2) ≤ e.w :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
      (wl.len_le.trans (Nat.le_succ _)))).trans hrep.two_cap_keys_le_w
  exact ⟨⟨h2m_le, hk1_lt, hrep.keys_lt, wait_key_lanes_lt hrep⟩,
    hk1_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos (by omega : e.idCurBits + 2 ≤ e.w))⟩

private theorem realizes_waitFindGen :
    Realizes .exact waitFindGenProg (WordEncoding.encode (α := WaitListEnv × ℕ))
      (WordEncoding.encode (α := WaitFindOut)) WaitKeyPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_swarFindEqGen]
  all_goals
    rcases d with ⟨e, k⟩
    obtain ⟨totalBits, wl, rfl, hk_lt, hrep, hbd, hfit_tb, hfr⟩ := h
    obtain ⟨_, _, hbc, hbk, _, hko, _, hkb_f, _, hic2_f, hic4_f, _, _⟩ :=
      wait_read_bounds rfl hrep hbd hfit_tb hfr
    obtain ⟨hswar, hk1_fit⟩ := wait_key_swarPre s rfl hrep hk_lt
    simp only [clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg, hrep.cnt_eq]
    first
    | exact hbc | exact hbk | exact hko | exact hkb_f | exact hic2_f | exact hic4_f
    | exact hk1_fit | exact hswar

private theorem wait_find_prefix_framedTriple {w totalBits : ℕ} {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {s : Memory.State}
    (hrep : WaitingListRep e wl s.mem)
    (hbd : e.waitBitOff + waitSliceBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hew : e.w = w)
    (k : Fin (2 ^ e.idCurBits)) {α : Type} {c : ℕ} {S : Set ℕ}
    {cont : WaitFindOut → Memory.Prog α} {Q : α → Memory.State → Prop}
    (hmiss : (∀ j < wl.entries.length,
        laneGet (e.idCurBits + 4)
          (readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w s.mem) j ≠
          k.val + 1) →
      Memory.FramedTriple w s
        (cont ⟨wl.entries.length,
          readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w s.mem,
          0, 0⟩) c S Q)
    (hhit : ∀ j₀ < wl.entries.length,
        laneGet (e.idCurBits + 4)
          (readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w s.mem) j₀ =
          k.val + 1 →
      Memory.FramedTriple w s
        (cont ⟨wl.entries.length,
          readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w s.mem,
          1, j₀⟩) c S Q) :
    Memory.FramedTriple w s (waitFindGenProg (e, k.val) >>= cont) (c + 4) S Q := by
  subst hew
  have hw_pos : 0 < e.w := hrep.w_pos
  dsimp only [waitFindGenProg]
  simp only [bind_assoc, pure_bind]
  rw [show c + 4 = 2 + (2 + c) by omega]
  refine readBitsAtGenProg_framedTriple_bind hw_pos e.streamBase e.waitBitOff e.cntBits (by omega)
    hfr ?_
  rw [hrep.cnt_eq]
  refine readBitsAtGenProg_framedTriple_bind hw_pos e.streamBase (waitKeysOff e)
    (e.cap * (e.idCurBits + 4)) (by wram_omega) hfr ?_
  rw [swarFindEqGenProg_eq_pure, pure_bind]
  rcases wait_findEq_bounds rfl hrep k.isLt with ⟨hfe, hnone⟩ | ⟨j₀, hj₀, hfe, hmj⟩
  · rw [hfe]
    exact hmiss hnone
  · rw [hfe]
    exact hhit j₀ hj₀ hmj

/-- Parameter-free `Memory.Prog` waiting-list lookup `(e, k) ↦ (found, prev)`. -/
def waitLookupGenProg : (WaitListEnv × ℕ) → Memory.Prog (ℕ × ℕ)
  | (e, k) => do
    let r ← waitFindGenProg (e, k)
    if r.found = 0 then pure (0, 0)
    else
      let valsWord ← readBitsAtGenProg ⟨e.streamBase, waitValsOff e, e.cap * e.idPrevBits, e.w⟩
      let v ← laneGetGenProg ((e.idPrevBits, valsWord), r.idx)
      pure (1, v)

/-- `Memory.FramedTriple` specification for `waitLookupGenProg`, proving cost `≤ 6`, read-only
frame (`∅`), and exact agreement with `WaitingList.lookup`. -/
theorem waitLookup_framedTriple {w totalBits : ℕ} {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {s : Memory.State}
    (hew : e.w = w)
    (hrep : WaitingListRep e wl s.mem)
    (hbd : e.waitBitOff + waitSliceBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (k : Fin (2 ^ e.idCurBits)) :
    Memory.FramedTriple w s (waitLookupGenProg (e, k.val)) 6 ∅ fun out t =>
      t = s ∧ match wl.lookup k with | none => out = (0, 0) | some v => out = (1, v.val) := by
  subst hew
  have hw_pos : 0 < e.w := hrep.w_pos
  dsimp only [waitLookupGenProg]
  rw [show (6 : ℕ) = 2 + 4 from rfl]
  refine wait_find_prefix_framedTriple (c := 2) hrep hbd hfr rfl k
    (cont := fun r => if r.found = 0 then pure (0, 0) else do
      let valsWord ← readBitsAtGenProg ⟨e.streamBase, waitValsOff e, e.cap * e.idPrevBits, e.w⟩
      let v ← laneGetGenProg ((e.idPrevBits, valsWord), r.idx)
      pure (1, v))
    (fun hnone => ?_) (fun j₀ hj₀ _ => ?_)
  · rw [ite_eq_left rfl]
    have hlkp : wl.lookup k = none := by
      cases ho : wl.lookup k with
      | none => rfl
      | some v =>
        obtain ⟨j₀, hj₀, hj_eq⟩ := List.mem_iff_getElem.mp ((wl.lookup_eq_some_iff k v).mp ho)
        exact absurd (by rw [hrep.key_lane_eq j₀ hj₀, hj_eq]) (hnone j₀ hj₀)
    rw [hlkp]
    exact (Memory.FramedTriple.pure ⟨rfl, rfl⟩).mono (Nat.zero_le _) fun _ _ h => h
  · rw [ite_eq_right Nat.one_ne_zero]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 0) hw_pos e.streamBase (waitValsOff e)
      (e.cap * e.idPrevBits) (by wram_omega) hfr ?_
    rw [laneGetGenProg_eq_pure, pure_bind, hrep.val_lane_eq j₀ hj₀]
    have hmem : (k, (wl.entries[j₀]).2) ∈ wl.entries := by
      have hk_eq : (wl.entries[j₀]).1 = k := Fin.ext (by
        have := hrep.key_lane_eq j₀ hj₀
        omega)
      have hget := List.getElem_mem hj₀
      rwa [show (k, (wl.entries[j₀]).2) = wl.entries[j₀] from Prod.ext hk_eq.symm rfl]
    rw [(wl.lookup_eq_some_iff k _).mpr hmem]
    exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `waitLookupGenProg`. -/
theorem realizes_waitLookupGen :
    Realizes .exact waitLookupGenProg (WordEncoding.encode (α := WaitListEnv × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ)) WaitKeyPre (fun _ _ => 0) := by
  realize [realizes_waitFindGen, realizes_readBitsAtGen, realizesBounded_laneGetGen.toRealizes]
  all_goals
    rcases d with ⟨e, k⟩
    first
    | exact h
    | (obtain ⟨totalBits, wl, rfl, hk_lt, hrep, hbd, hfit_tb, hfr⟩ := h
       obtain ⟨_, _, _, _, hbv, _, hvo, _, hvb_f, _, hic4_f, _, _⟩ :=
         wait_read_bounds rfl hrep hbd hfit_tb hfr
       simp only [clientState_waitFindGenProg, clientResult_waitFindGenProg, hrep.cnt_eq] at hc ⊢
       first
       | exact hbv | exact hvo | exact hvb_f | exact hic4_f
       | exact Nat.one_lt_two_pow hrep.w_pos.ne'
       | (obtain ⟨_, _, hfe, _, hip_lt, hj_fit⟩ := wait_findEq_hit rfl hrep hk_lt hc
          try rw [hfe]
          first | exact hip_lt | exact hj_fit))

/-- Parameter-free `Memory.Prog` waiting-list push `((e, (k, prev))) ↦ ()`. -/
def waitPushGenProg : (WaitListEnv × (ℕ × ℕ)) → Memory.Prog Unit
  | (e, (k, prev)) => do
    let cnt ← readBitsAtGenProg ⟨e.streamBase, e.waitBitOff, e.cntBits, e.w⟩
    let keysWord ← readBitsAtGenProg
      ⟨e.streamBase, waitKeysOff e, e.cap * (e.idCurBits + 4), e.w⟩
    let valsWord ← readBitsAtGenProg ⟨e.streamBase, waitValsOff e, e.cap * e.idPrevBits, e.w⟩
    let keysWord' ← wordInsertAtGenProg (((e.idCurBits + 4, 0), k + 1), keysWord)
    let valsWord' ← wordInsertAtGenProg (((e.idPrevBits, 0), prev), valsWord)
    waitWrite3Prog e (cnt + 1) keysWord' valsWord'

/-- Safety precondition for `waitPushGenProg`. -/
@[expose] def WaitPushPre (w : ℕ) : (WaitListEnv × (ℕ × ℕ)) → Memory.State → Prop
  | (e, (k, prev)), s =>
    ∃ (totalBits : ℕ) (wl : WaitingList e.idCurBits e.idPrevBits e.cap),
      e.w = w ∧ k < 2 ^ e.idCurBits ∧ prev < 2 ^ e.idPrevBits ∧
      wl.entries.length + 1 ≤ e.cap ∧ WaitingListRep e wl s.mem ∧
      e.waitBitOff + waitSliceBits e < totalBits ∧ Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem laneGet_wordInsertAt_cons {α : Type*} {B x word : ℕ} {a : α} {l : List α}
    (f : α → ℕ) (hx : x < 2 ^ B) (h0 : x = f a)
    (hl : ∀ (j : ℕ) (hj : j < l.length), laneGet B word j = f l[j])
    {j : ℕ} (hj : j < (a :: l).length) :
    laneGet B (wordInsertAt B 0 x word) j = f (a :: l)[j] := by
  rw [laneGet_wordInsertAt hx j]
  rcases j with _ | j'
  · simpa using h0
  · simpa using hl j' (Nat.lt_of_succ_lt_succ hj)

/-- `Memory.FramedTriple` specification for `waitPushGenProg`, proving cost `≤ 18`,
bitstream-confined frame, `WaitingList.push` representation, and disjoint-bit preservation. -/
theorem waitPush_framedTriple {w totalBits : ℕ} {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {s : Memory.State}
    (hew : e.w = w) (hwf : Memory.WellFormed w s)
    (hrep : WaitingListRep e wl s.mem) (hbd : e.waitBitOff + waitSliceBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (k : Fin (2 ^ e.idCurBits)) (prev : Fin (2 ^ e.idPrevBits))
    (hlen : wl.entries.length + 1 ≤ e.cap) (hk : k ∉ wl.dom) :
    Memory.FramedTriple w s (waitPushGenProg (e, (k.val, prev.val))) 18
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧ WaitingListRep e (wl.push k prev hlen hk) t.mem ∧
      (∀ off width, (off + width ≤ e.waitBitOff ∨ e.waitBitOff + waitSliceBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  subst hew
  have hw_pos : 0 < e.w := hrep.w_pos
  have hk1_lt : k.val + 1 < 2 ^ (e.idCurBits + 4) := by
    have := k.isLt
    rw [Nat.pow_add]
    omega
  dsimp only [waitPushGenProg]
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 16) hw_pos e.streamBase e.waitBitOff e.cntBits
    (by omega) hfr ?_
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 14) hw_pos e.streamBase (waitKeysOff e)
    (e.cap * (e.idCurBits + 4)) (by wram_omega) hfr ?_
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 12) hw_pos e.streamBase (waitValsOff e)
    (e.cap * e.idPrevBits) (by wram_omega) hfr ?_
  rw [hrep.cnt_eq, wordInsertAtGenProg_eq_pure, pure_bind, wordInsertAtGenProg_eq_pure, pure_bind]
  have hpush_len : (wl.push k prev hlen hk).entries.length = wl.entries.length + 1 := by
    rw [WaitingList.entries_push, List.length_cons]
  refine (waitWrite3_framedTriple rfl hw_pos hwf hrep.cntBits_le_w hrep.cap_keys_mul_le_w
    hrep.cap_vals_mul_le_w hbd hfr (wl.entries.length + 1) _ _).mono le_rfl
    fun _ _ ⟨hfr', hmem', hout⟩ => ⟨hfr', hmem'.symm ▸ hpush_len ▸
      waitWrite3_rep s.mem hrep.cap_lt_pow_cnt hrep.idPrev_pos hrep.cntBits_le_w
        hrep.two_cap_keys_le_w hrep.cap_vals_le_w
        (hpush_len ▸ wordInsertAt_lt (Nat.zero_le _) hk1_lt hrep.keys_lt)
        (hpush_len ▸ wordInsertAt_lt (Nat.zero_le _) prev.isLt hrep.vals_lt)
        (fun j hj => by
          simpa only [WaitingList.entries_push] using
            laneGet_wordInsertAt_cons (fun p => p.1.val + 1) hk1_lt rfl hrep.key_lane_eq
              (WaitingList.entries_push .. ▸ hj))
        (fun j hj => by
          simpa only [WaitingList.entries_push] using
            laneGet_wordInsertAt_cons (fun p => p.2.val) prev.isLt rfl hrep.val_lane_eq
              (WaitingList.entries_push .. ▸ hj)), hout⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `waitPushGenProg`. -/
theorem realizes_waitPushGen :
    Realizes .exact waitPushGenProg (WordEncoding.encode (α := WaitListEnv × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit)) WaitPushPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizesBounded_wordInsertAtGen.toRealizes, realizes_waitWrite3]
  all_goals
    rcases d with ⟨e, k, prev⟩
    obtain ⟨totalBits, wl, rfl, hk_lt, hp_lt, hlen1, hrep, hbd, hfit_tb, hfr⟩ := h
    obtain ⟨hic4_lt, hww, hbc, hbk, hbv, hko, hvo, hkb_f, hvb_f, _, hic4_f, hk_s_lt, _⟩ :=
      wait_read_bounds rfl hrep hbd hfit_tb hfr
    have hk1_lt : k + 1 < 2 ^ (e.idCurBits + 4) := by
      rw [Nat.pow_add]
      omega
    have hv_s_lt : (wl.entries.length + 1) * e.idPrevBits < e.w :=
      (Nat.mul_le_mul_right _ hlen1).trans_lt
        ((Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hrep.idPrev_pos).trans_le
          hrep.cap_vals_le_w)
    simp only [clientState_readBitsAtGenProg, clientState_wordInsertAtGenProg,
      clientResult_readBitsAtGenProg, hrep.cnt_eq] at *
    first
    | exact hbc | exact hbk | exact hbv | exact hko | exact hvo | exact hkb_f | exact hvb_f
    | exact hic4_f | exact hww
    | exact ⟨wl.entries.length, Nat.zero_le _, hk_s_lt, hk1_lt, hrep.keys_lt⟩
    | exact ⟨wl.entries.length, Nat.zero_le _, hv_s_lt, hp_lt, hrep.vals_lt⟩
    | exact (hlen1.trans_lt hrep.cap_lt_pow_cnt).trans_le
        (Nat.pow_le_pow_right two_pos hrep.cntBits_le_w)
    | exact hk1_lt.trans_le (Nat.pow_le_pow_right two_pos hic4_lt.le)

/-- Parameter-free `Memory.Prog` waiting-list removal `(e, k) ↦ ()` (`WaitingList.remove`). -/
def waitRemoveGenProg : (WaitListEnv × ℕ) → Memory.Prog Unit
  | (e, k) => do
    let r ← waitFindGenProg (e, k)
    if r.found = 0 then pure ()
    else
      let valsWord ← readBitsAtGenProg ⟨e.streamBase, waitValsOff e, e.cap * e.idPrevBits, e.w⟩
      let keysWord' ← wordDeleteAtGenProg ((e.idCurBits + 4, r.idx), r.keysWord)
      let valsWord' ← wordDeleteAtGenProg ((e.idPrevBits, r.idx), valsWord)
      waitWrite3Prog e (r.cnt - 1) keysWord' valsWord'

private theorem filter_ne_eq_eraseIdx_of_nodup_fst {α β : Type*} [DecidableEq α] :
    ∀ (l : List (α × β)) (k : α) (j₀ : ℕ) (hj₀ : j₀ < l.length),
      (l.map Prod.fst).Nodup → (l[j₀]).1 = k → (l.filter fun p => p.1 != k) = l.eraseIdx j₀
  | [], _, _, hj₀, _, _ => nomatch hj₀
  | p :: ps, k, 0, _, hnd, h0 => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hnot : ∀ q ∈ ps, (q.1 != k) = true := fun q hq =>
      bne_iff_ne.mpr fun heq => hnd.1 (h0 ▸ heq ▸ List.mem_map_of_mem hq)
    have hp1 : p.1 = k := h0
    simp only [List.filter_cons, hp1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      List.eraseIdx_zero, List.tail_cons, List.filter_eq_self.mpr hnot]
  | p :: ps, k, j + 1, hj, hnd, hj_eq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hmem : k ∈ ps.map Prod.fst :=
      hj_eq ▸ List.mem_map_of_mem (List.getElem_mem (Nat.lt_of_succ_lt_succ hj))
    have hp_ne : (p.1 != k) = true := bne_iff_ne.mpr fun hp => hnd.1 (hp ▸ hmem)
    simp only [List.filter_cons, hp_ne, ↓reduceIte, List.eraseIdx_cons_succ]
    exact congrArg (p :: ·)
      (filter_ne_eq_eraseIdx_of_nodup_fst ps k j (Nat.lt_of_succ_lt_succ hj) hnd.2 hj_eq)

private theorem waitEraseIdx_rep {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {s : Memory.State}
    (hrep : WaitingListRep e wl s.mem) {wl' : WaitingList e.idCurBits e.idPrevBits e.cap}
    {j₀ : ℕ} (hj₀ : j₀ < wl.entries.length) (hentries : wl'.entries = wl.entries.eraseIdx j₀) :
    let kw := readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w s.mem
    let vw := readBitsAt e.streamBase (waitValsOff e) (e.cap * e.idPrevBits) e.w s.mem
    WaitingListRep e wl' (waitWrite3Mem e s.mem (wl.entries.length - 1)
      (wordDeleteAt (e.idCurBits + 4) j₀ kw) (wordDeleteAt e.idPrevBits j₀ vw)) := by
  intro kw vw
  have hlen : wl'.entries.length = wl.entries.length - 1 := by
    rw [hentries, List.length_eraseIdx_of_lt hj₀]
  have hadd1 : (wl.entries.length - 1) + 1 = wl.entries.length := by omega
  have hkw'_lt : wordDeleteAt (e.idCurBits + 4) j₀ kw <
      2 ^ (wl'.entries.length * (e.idCurBits + 4)) := by
    rw [hlen]
    exact wordDeleteAt_lt (by omega) (hadd1 ▸ hrep.keys_lt)
  have hvw'_lt : wordDeleteAt e.idPrevBits j₀ vw < 2 ^ (wl'.entries.length * e.idPrevBits) := by
    rw [hlen]
    exact wordDeleteAt_lt (by omega) (hadd1 ▸ hrep.vals_lt)
  have hget : ∀ (j : ℕ) (hj : j < wl'.entries.length),
      wl'.entries[j] = wl.entries[if j < j₀ then j else j + 1]'(by
        rw [hlen] at hj
        split_ifs <;> omega) := by
    intro j hj
    have hj_er : j < (wl.entries.eraseIdx j₀).length := hentries ▸ hj
    rw [show wl'.entries[j] = (wl.entries.eraseIdx j₀)[j] from by congr 1, List.getElem_eraseIdx]
    split_ifs <;> rfl
  refine hlen ▸ waitWrite3_rep s.mem hrep.cap_lt_pow_cnt hrep.idPrev_pos
    hrep.cntBits_le_w hrep.two_cap_keys_le_w hrep.cap_vals_le_w (hlen ▸ hkw'_lt) (hlen ▸ hvw'_lt)
    (fun j hj => ?_) (fun j hj => ?_)
  · rw [laneGet_wordDeleteAt, hget j hj]
    split_ifs <;> exact hrep.key_lane_eq _ (by
      have : j < wl.entries.length - 1 := hlen ▸ hj
      omega)
  · rw [laneGet_wordDeleteAt, hget j hj]
    split_ifs <;> exact hrep.val_lane_eq _ (by
      have : j < wl.entries.length - 1 := hlen ▸ hj
      omega)

/-- `Memory.FramedTriple` specification for `waitRemoveGenProg`, proving cost `≤ 18`,
bitstream-confined frame, `WaitingList.remove` representation, and disjoint-bit preservation. -/
theorem waitRemove_framedTriple {w totalBits : ℕ} {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {s : Memory.State}
    (hew : e.w = w) (hwf : Memory.WellFormed w s)
    (hrep : WaitingListRep e wl s.mem)
    (hbd : e.waitBitOff + waitSliceBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (k : Fin (2 ^ e.idCurBits)) :
    Memory.FramedTriple w s (waitRemoveGenProg (e, k.val)) 18
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun _ t =>
      t.frontier = s.frontier ∧ WaitingListRep e (wl.remove k) t.mem ∧
      (∀ off width, (off + width ≤ e.waitBitOff ∨ e.waitBitOff + waitSliceBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  subst hew
  have hw_pos : 0 < e.w := hrep.w_pos
  dsimp only [waitRemoveGenProg]
  rw [show (18 : ℕ) = 4 + 14 from rfl]
  refine wait_find_prefix_framedTriple (c := 14) hrep hbd hfr rfl k
    (cont := fun r => if r.found = 0 then pure () else do
      let valsWord ← readBitsAtGenProg ⟨e.streamBase, waitValsOff e, e.cap * e.idPrevBits, e.w⟩
      let keysWord' ← wordDeleteAtGenProg ((e.idCurBits + 4, r.idx), r.keysWord)
      let valsWord' ← wordDeleteAtGenProg ((e.idPrevBits, r.idx), valsWord)
      waitWrite3Prog e (r.cnt - 1) keysWord' valsWord')
    ?hmiss ?hhit
  case hmiss =>
    intro hnone
    rw [ite_eq_left rfl]
    have hent_eq : (wl.remove k).entries = wl.entries := by
      rw [WaitingList.entries_remove]
      exact List.filter_eq_self.mpr fun p hp => bne_iff_ne.mpr fun heq => by
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hp
        exact hnone j hj (by rw [hrep.key_lane_eq j hj, hget, heq])
    have hlen_eq : (wl.remove k).entries.length = wl.entries.length := congrArg List.length hent_eq
    have hrep_rm : WaitingListRep e (wl.remove k) s.mem :=
      { hrep with
        cnt_eq := hrep.cnt_eq.trans hlen_eq.symm
        keys_lt := hlen_eq ▸ hrep.keys_lt
        vals_lt := hlen_eq ▸ hrep.vals_lt
        key_lane_eq := fun j hj =>
          (hrep.key_lane_eq j (hlen_eq ▸ hj)).trans (by simp only [hent_eq])
        val_lane_eq := fun j hj =>
          (hrep.val_lane_eq j (hlen_eq ▸ hj)).trans (by simp only [hent_eq]) }
    exact (Memory.FramedTriple.pure ⟨rfl, hrep_rm, fun _ _ _ => rfl⟩).mono
      (Nat.zero_le _) fun _ _ h => h
  case hhit =>
    intro j₀ hj₀ hmj
    rw [ite_eq_right Nat.one_ne_zero, show (14 : ℕ) = 2 + 12 from rfl]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := 12) hw_pos e.streamBase (waitValsOff e)
      (e.cap * e.idPrevBits) (by wram_omega) hfr ?_
    rw [wordDeleteAtGenProg_eq_pure, pure_bind, wordDeleteAtGenProg_eq_pure, pure_bind]
    set kw := readBitsAt e.streamBase (waitKeysOff e) (e.cap * (e.idCurBits + 4)) e.w s.mem
    set vw := readBitsAt e.streamBase (waitValsOff e) (e.cap * e.idPrevBits) e.w s.mem
    set kw' := wordDeleteAt (e.idCurBits + 4) j₀ kw
    set vw' := wordDeleteAt e.idPrevBits j₀ vw
    have hentries : (wl.remove k).entries = wl.entries.eraseIdx j₀ := by
      rw [WaitingList.entries_remove]
      exact filter_ne_eq_eraseIdx_of_nodup_fst wl.entries k j₀ hj₀ wl.nodup_fst
        (Fin.ext (by
          have hkl := hrep.key_lane_eq j₀ hj₀
          rw [hmj] at hkl
          omega))
    have hrw := waitEraseIdx_rep (wl' := wl.remove k) hrep hj₀ hentries
    exact (waitWrite3_framedTriple rfl hw_pos hwf hrep.cntBits_le_w hrep.cap_keys_mul_le_w
      hrep.cap_vals_mul_le_w hbd hfr (wl.entries.length - 1) kw' vw').mono le_rfl
      fun _ _ ⟨hfr', hmem', hout⟩ => ⟨hfr', hmem'.symm ▸ hrw, hout⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `waitRemoveGenProg`. -/
theorem realizes_waitRemoveGen :
    Realizes .exact waitRemoveGenProg (WordEncoding.encode (α := WaitListEnv × ℕ))
      (WordEncoding.encode (α := Unit)) WaitKeyPre (fun _ _ => 0) := by
  realize [realizes_waitFindGen, realizes_readBitsAtGen,
    realizesBounded_wordDeleteAtGen.toRealizes, realizes_waitWrite3]
  all_goals
    rcases d with ⟨e, k⟩
    first
    | exact h
    | (obtain ⟨totalBits, wl, rfl, hk_lt, hrep, hbd, hfit_tb, hfr⟩ := h
       obtain ⟨_, hww, _, _, hbv, _, hvo, _, hvb_f, _, hic4_f, hk_s_lt, hv_len_lt⟩ :=
         wait_read_bounds rfl hrep hbd hfit_tb hfr
       simp only [clientState_waitFindGenProg, clientState_readBitsAtGenProg,
         clientState_wordDeleteAtGenProg, clientResult_waitFindGenProg,
         clientResult_readBitsAtGenProg, hrep.cnt_eq] at hc ⊢
       first
       | exact hbv | exact hvo | exact hvb_f | exact hic4_f | exact hww
       | (obtain ⟨j₀, hj₀, hfe, _, _, _⟩ := wait_findEq_hit rfl hrep hk_lt hc
          try rw [hfe]
          have hd := wait_delete_pres hrep hj₀ hk_s_lt hv_len_lt
          first | exact (by omega : 1 ≤ wl.entries.length) | exact hd.1 | exact hd.2))

/-- Parameter-free `Memory.Prog` waiting-list pop `e ↦ (k_head, prev_head)` (`WaitingList.pop`). -/
def waitPopGenProg : WaitListEnv → Memory.Prog (ℕ × ℕ)
  | e => do
    let cnt ← readBitsAtGenProg ⟨e.streamBase, e.waitBitOff, e.cntBits, e.w⟩
    let keysWord ← readBitsAtGenProg
      ⟨e.streamBase, waitKeysOff e, e.cap * (e.idCurBits + 4), e.w⟩
    let valsWord ← readBitsAtGenProg ⟨e.streamBase, waitValsOff e, e.cap * e.idPrevBits, e.w⟩
    let kRaw ← laneGetGenProg ((e.idCurBits + 4, keysWord), 0)
    let v0 ← laneGetGenProg ((e.idPrevBits, valsWord), 0)
    let keysWord' ← wordDeleteAtGenProg ((e.idCurBits + 4, 0), keysWord)
    let valsWord' ← wordDeleteAtGenProg ((e.idPrevBits, 0), valsWord)
    waitWrite3Prog e (cnt - 1) keysWord' valsWord'
    pure (kRaw - 1, v0)

/-- Safety precondition for `waitPopGenProg` (requires nonempty waiting list `wl.dom.Nonempty`). -/
@[expose] def WaitPopPre (w : ℕ) : WaitListEnv → Memory.State → Prop
  | e, s =>
    ∃ (totalBits : ℕ) (wl : WaitingList e.idCurBits e.idPrevBits e.cap),
      e.w = w ∧ wl.dom.Nonempty ∧ WaitingListRep e wl s.mem ∧
      e.waitBitOff + waitSliceBits e < totalBits ∧ Fits w totalBits ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier

/-- `Memory.FramedTriple` specification for `waitPopGenProg`, proving cost `≤ 18`,
bitstream-confined frame, `WaitingList.pop` result and representation, and disjoint-bit
preservation. -/
theorem waitPop_framedTriple {w totalBits : ℕ} {e : WaitListEnv}
    {wl : WaitingList e.idCurBits e.idPrevBits e.cap} {s : Memory.State}
    (hew : e.w = w) (hwf : Memory.WellFormed w s)
    (hrep : WaitingListRep e wl s.mem) (hbd : e.waitBitOff + waitSliceBits e < totalBits)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hne : wl.dom.Nonempty) :
    Memory.FramedTriple w s (waitPopGenProg e) 18
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun out t =>
      match wl.pop hne with
      | ((kPop, vPop), wl') =>
        t.frontier = s.frontier ∧ out = (kPop.val, vPop.val) ∧
        WaitingListRep e wl' t.mem ∧
        (∀ off width, (off + width ≤ e.waitBitOff ∨ e.waitBitOff + waitSliceBits e ≤ off) →
          readBitsAt e.streamBase off width w t.mem =
            readBitsAt e.streamBase off width w s.mem) := by
  subst hew
  have hw_pos : 0 < e.w := hrep.w_pos
  have hcnt_pos : 0 < wl.entries.length := wait_len_pos_of_nonempty hne
  have hhd_eq : (wl.pop hne).1 = wl.entries[0] := by
    rw [WaitingList.pop_eq_head_remove, List.head_eq_getElem]
  have hentries : (wl.pop hne).2.entries = wl.entries.eraseIdx 0 := by
    rw [WaitingList.pop_eq_head_remove, WaitingList.entries_remove, List.head_eq_getElem]
    exact filter_ne_eq_eraseIdx_of_nodup_fst wl.entries _ 0 hcnt_pos wl.nodup_fst rfl
  rcases hpop : wl.pop hne with ⟨⟨kPop, vPop⟩, wl'⟩
  rw [hpop] at hhd_eq hentries
  dsimp only [waitPopGenProg] at hhd_eq hentries ⊢
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 16) hw_pos e.streamBase e.waitBitOff e.cntBits
    (by omega) hfr ?_
  rw [hrep.cnt_eq]
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 14) hw_pos e.streamBase (waitKeysOff e)
    (e.cap * (e.idCurBits + 4)) (by wram_omega) hfr ?_
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 12) hw_pos e.streamBase (waitValsOff e)
    (e.cap * e.idPrevBits) (by wram_omega) hfr ?_
  rw [laneGetGenProg_eq_pure, pure_bind, laneGetGenProg_eq_pure, pure_bind,
    wordDeleteAtGenProg_eq_pure, pure_bind, wordDeleteAtGenProg_eq_pure, pure_bind,
    hrep.key_lane_eq 0 hcnt_pos, hrep.val_lane_eq 0 hcnt_pos]
  exact (waitWrite3_framedTriple rfl hw_pos hwf hrep.cntBits_le_w hrep.cap_keys_mul_le_w
    hrep.cap_vals_mul_le_w hbd hfr (wl.entries.length - 1) _ _).call (c₂ := 0) subset_rfl
    fun _ _ ⟨hfr', hmem', hout⟩ _ => Memory.FramedTriple.pure ⟨hfr',
      by rw [← hhd_eq, Nat.add_one_sub_one], hmem'.symm ▸ waitEraseIdx_rep hrep hcnt_pos hentries,
      hout⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `waitPopGenProg`. -/
theorem realizes_waitPopGen :
    Realizes .exact waitPopGenProg (WordEncoding.encode (α := WaitListEnv))
      (WordEncoding.encode (α := ℕ × ℕ)) WaitPopPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizesBounded_laneGetGen.toRealizes,
    realizesBounded_wordDeleteAtGen.toRealizes, realizes_waitWrite3]
  all_goals
    obtain ⟨totalBits, wl, rfl, hne, hrep, hbd, hfit_tb, hfr⟩ := h
    have hcnt_pos := wait_len_pos_of_nonempty hne
    obtain ⟨hic4_lt, hww, hbc, hbk, hbv, hko, hvo, hkb_f, hvb_f, _, hic4_f, hk_s_lt, hv_len_lt⟩ :=
      wait_read_bounds rfl hrep hbd hfit_tb hfr
    have hd := wait_delete_pres hrep hcnt_pos hk_s_lt hv_len_lt
    simp only [clientState_readBitsAtGenProg, clientState_laneGetGenProg,
      clientState_wordDeleteAtGenProg, clientResult_readBitsAtGenProg,
      clientResult_laneGetGenProg, hrep.cnt_eq] at *
    try rw [hrep.key_lane_eq 0 hcnt_pos] at *
    first
    | exact hbc | exact hbk | exact hbv | exact hko | exact hvo | exact hkb_f | exact hvb_f
    | exact hic4_f | exact hww | exact hcnt_pos | exact Nat.succ_pos _ | exact hic4_lt
    | exact hrep.idPrev_lt_w (hcnt_pos.trans_le wl.len_le)
    | exact (Nat.zero_mul _).symm ▸ Nat.two_pow_pos d.w
    | exact hd.1 | exact hd.2

/-! ## Section 3: Non-vacuous native execution sanity checks -/

private def sampleWaitEnv : WaitListEnv :=
  { w := 64, streamBase := 0, waitBitOff := 0, cap := 2, cntBits := 2,
    idCurBits := 2, idPrevBits := 2 }

private theorem sample_readBits_zero (off width : ℕ) (hoff : off < 32) :
    readBitsAt 0 off width 64 (fun a => if a = 3 then 99 else 0) = 0 := by
  rw [readBitsAt_congr (totalBits := 32) (mem := fun _ => 0) (by decide) hoff fun a _ ha => by
    have : a < 3 := ha.trans_le (by decide)
    simp only [ite_eq_right_iff]
    omega]
  simp only [readBitsAt, readBitSlice, Nat.zero_shiftRight, Nat.zero_and, Nat.zero_shiftLeft,
    Nat.xor_self]

private theorem sample_rep0 :
    WaitingListRep sampleWaitEnv (WaitingList.empty 2 2 2) (fun a => if a = 3 then 99 else 0) := by
  have hnil := wait_empty_len 2 2 2
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_,
    fun _ hj => absurd (hnil ▸ hj) (Nat.not_lt_zero _),
    fun _ hj => absurd (hnil ▸ hj) (Nat.not_lt_zero _)⟩
  · simpa [sampleWaitEnv, hnil] using sample_readBits_zero 0 2 (by decide)
  · simpa [sampleWaitEnv, waitKeysOff, hnil] using sample_readBits_zero 2 12 (by decide)
  · simpa [sampleWaitEnv, waitValsOff, hnil] using sample_readBits_zero 14 4 (by decide)

private example :
    ∃ (e : WaitListEnv) (s0 : Memory.State),
      WaitPushPre 64 (e, (1, 2)) s0 ∧ Memory.WellFormed 64 s0 ∧
        ((Memory.spec 64).clientState s0 (waitPushGenProg (e, (1, 2)))).mem ≠ s0.mem ∧
        ((Memory.spec 64).clientState s0 (waitPushGenProg (e, (1, 2)))).mem 3 = 99 := by
  let wl0 := WaitingList.empty 2 2 2
  have hnil := wait_empty_len 2 2 2
  let s0 : Memory.State := { mem := fun a => if a = 3 then 99 else 0, frontier := 4 }
  have hwf0 : Memory.WellFormed 64 s0 :=
    ⟨by decide, fun a => by
      dsimp only [s0]
      split_ifs <;> decide⟩
  have hlen1 : wl0.entries.length + 1 ≤ 2 := hnil ▸ by decide
  have hdom : (1 : Fin 4) ∉ wl0.dom := WaitingList.dom_empty ▸ Finset.notMem_empty _
  have hft := waitPush_framedTriple (w := 64) (totalBits := 32) (e := sampleWaitEnv) (wl := wl0)
    (s := s0) rfl hwf0 sample_rep0 (by decide) (by decide) 1 2 hlen1 hdom
  refine ⟨sampleWaitEnv, s0, ⟨32, wl0, rfl, by decide, by decide, hlen1, sample_rep0, by decide,
    by decide, by decide⟩, hwf0, fun hm => ?_, (hft.mem_eq_of_frontier_eq hft.post.1 3
      (by decide)).trans (by decide)⟩
  have hpush_len : (wl0.push 1 2 hlen1 hdom).entries.length = 1 := by
    rw [WaitingList.entries_push, List.length_cons, hnil]
  have hcnt : readBitsAt 0 0 2 64
      ((Memory.spec 64).clientState s0 (waitPushGenProg (sampleWaitEnv, (1, 2)))).mem = 1 :=
    hft.post.2.1.cnt_eq.trans hpush_len
  rw [hm] at hcnt
  exact absurd (hcnt.symm.trans (sample_readBits_zero 0 2 (by decide))) (by decide)

private example :
    SwarFindEqPre 64 ⟨4, 2, 2, 129⟩ ⟨fun _ => 0, 0⟩ ∧
      swarFindEq 4 2 2 129 = (1, 1) := by
  have hlanes : ∀ j < 2, laneGet 6 129 j < 2 ^ 4 := fun j hj => by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> decide
  refine ⟨⟨by decide, by decide, by decide, hlanes⟩,
    (swarFindEq_spec (fpBits := 4) (m := 2) (q := 2) (word := 129) (by decide) (by decide)
      (by decide) hlanes fun i hi j hj hli hlj => by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> revert hli hlj <;> decide).1
      1 (by decide) (by decide)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait

end
