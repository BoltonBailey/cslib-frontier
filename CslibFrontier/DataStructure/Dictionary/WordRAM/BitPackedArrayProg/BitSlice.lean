/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.Computability.WordRAM.Realization.RWConfined
public import CslibFrontier.DataStructure.Dictionary.WordRAM.BitPackedArray
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.DataStructure.StateTransition.ClientMap
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Fits

/-!
# Generic `Memory.Prog` Bit-Slice Primitives via `realize`

This module provides overflow-free, parameter-free (`¬ReadsWidth`) `Memory.Prog` leaf accessors
(`readBitSliceGenProg`, `writeBitSliceGenProg`) for reading and writing arbitrary `k`-bit slices
(`k ≤ w`) starting at `(base + wOff, bOff)` over `BitPackedArray.readBitSlice` and
`BitPackedArray.writeBitSlice`, together with their `RealizesBounded .exact`, `Memory.ValidHistory`,
`Memory.FramedTriple`, and `Memory.RWConfined` specifications.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.readBitSliceGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.writeBitSliceGenProg`: parameter-free
  overflow-free bit-slice `Memory.Prog` primitives.
* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.ReadBitSlicePre`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.WriteBitSlicePre`: entry preconditions
  for `readBitSliceGenProg` and `writeBitSliceGenProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.realizesBounded_readBitSliceGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.realizesBounded_writeBitSliceGen`:
  parameter-free `RealizesBounded .exact` (`¬ReadsWidth`) certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.validHistory_readBitSliceGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.validHistory_writeBitSliceGen`:
  `Memory.ValidHistory` admissibility certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.framedTriple_readBitSliceGen`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.framedTriple_writeBitSliceGen`:
  `Memory.FramedTriple` specifications for `readBitSliceGenProg` and `writeBitSliceGenProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.rwConfined_readBitSliceGenProg`,
  `Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.rwConfined_writeBitSliceGenProg`:
  allocation-free `Memory.RWConfined` frame certificates.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory

attribute [local simp] StateTransitionSpec.clientResult_bind
  StateTransitionSpec.clientState_bind StateTransitionSpec.clientResult_pure
  StateTransitionSpec.clientState_pure StateTransitionSpec.clientResult_map
  StateTransitionSpec.clientState_map Realization.memoryCost_bind' Realization.memoryCost_map

/-! ## Section 1: Overflow-Free Bit-Slice `Memory.Prog` Primitives -/

/-- Compute `min a b` in `Memory.Prog`. -/
private def minWidthProg : ℕ × ℕ → Memory.Prog ℕ
  | (a, b) => if a < b then pure a else pure b

@[simp] private theorem clientResult_minWidthProg (a b : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (minWidthProg (a, b)) = min a b := by
  dsimp only [minWidthProg]
  by_cases h : a < b
  · rw [ite_eq_left h, Nat.min_eq_left h.le]
    rfl
  · rw [ite_eq_right h, Nat.min_eq_right (Nat.le_of_not_lt h)]
    rfl

@[simp] private theorem clientState_minWidthProg (p : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (minWidthProg p) = s := by
  rcases p with ⟨a, b⟩
  dsimp only [minWidthProg]
  split_ifs <;> rfl

@[simp] private theorem memoryCost_minWidthProg (p : ℕ × ℕ) (s : Memory.State) :
    memoryCost (minWidthProg p) s = 0 := by
  rcases p with ⟨a, b⟩
  dsimp only [minWidthProg]
  split_ifs <;> rfl

/-- Precondition for `minWidthProg`. -/
private def MinWidthPre (_w : ℕ) (_p : ℕ × ℕ) (_s : Memory.State) : Prop := True

private theorem realizesBounded_minWidth :
    RealizesBounded .exact minWidthProg
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      MinWidthPre (fun _ _ => 0) := by
  realize

/-- Compute `2 ^ k₀ - 1` overflow-free for all `k₀ ≤ w` (`0 < w`). -/
private def maskOfWidthProg (k₀ : ℕ) : Memory.Prog ℕ :=
  if k₀ = 0 then pure 0
  else do
    let half := 1 <<< (k₀ - 1)
    pure (half + (half - 1))

@[simp] private theorem clientResult_maskOfWidthProg (k₀ : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (maskOfWidthProg k₀) = 2 ^ k₀ - 1 := by
  dsimp only [maskOfWidthProg]
  by_cases hk : k₀ = 0
  · subst hk
    rfl
  · rw [ite_eq_right hk]
    exact Nat.two_pow_pred_add_sub_one (Nat.pos_of_ne_zero hk)

@[simp] private theorem clientState_maskOfWidthProg (k₀ : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (maskOfWidthProg k₀) = s := by
  dsimp only [maskOfWidthProg]
  split_ifs <;> rfl

@[simp] private theorem memoryCost_maskOfWidthProg (k₀ : ℕ) (s : Memory.State) :
    memoryCost (maskOfWidthProg k₀) s = 0 := by
  dsimp only [maskOfWidthProg]
  split_ifs <;> rfl

/-- Precondition for `maskOfWidthProg`. -/
private def MaskOfWidthPre (w k₀ : ℕ) (_s : Memory.State) : Prop :=
  0 < w ∧ k₀ ≤ w

private theorem realizesBounded_maskOfWidth :
    RealizesBounded .exact maskOfWidthProg
      (WordEncoding.encode (α := ℕ)) (WordEncoding.encode (α := ℕ))
      MaskOfWidthPre (fun _ _ => 0) := by
  realize
  all_goals obtain ⟨hw, hk⟩ := h
  all_goals try omega
  all_goals try
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.one_le_two_pow
  all_goals fits

/-- Read a `k`-bit slice starting at `(base + wOff, bOff)` in `Memory.Prog`. -/
def readBitSliceGenProg : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.Prog ℕ
  | ((base, (wOff, bOff)), (k, wVal)) => do
    let rem ← pure (wVal - bOff)
    let k₀ ← minWidthProg (k, rem)
    let mask₀ ← maskOfWidthProg k₀
    let word₀ ← Memory.read (base + wOff)
    let word₁ ← Memory.read (base + wOff + 1)
    let low := (word₀ >>> bOff) &&& mask₀
    let high := word₁ &&& ((1 <<< (k - k₀)) - 1)
    pure (low ^^^ (high <<< k₀))

/-- `readBitSliceGenProg` returns `readBitSlice base wOff bOff k w s.mem`. -/
@[simp] theorem clientResult_readBitSliceGenProg (base wOff bOff k w : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (readBitSliceGenProg ((base, (wOff, bOff)), (k, w))) =
      readBitSlice base wOff bOff k w s.mem := by
  simp [readBitSliceGenProg, readBitSlice, Nat.shiftLeft_eq]

/-- `readBitSliceGenProg` leaves the memory state unchanged. -/
@[simp] theorem clientState_readBitSliceGenProg (d : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (readBitSliceGenProg d) = s := by
  rcases d with ⟨⟨base, ⟨wOff, bOff⟩⟩, ⟨k, wVal⟩⟩
  simp [readBitSliceGenProg]

/-- `readBitSliceGenProg` issues exactly `2` memory operations. -/
@[simp] theorem memoryCost_readBitSliceGenProg (d : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) (s : Memory.State) :
    memoryCost (readBitSliceGenProg d) s = 2 := by
  rcases d with ⟨⟨base, ⟨wOff, bOff⟩⟩, ⟨k, wVal⟩⟩
  simp [readBitSliceGenProg]

/-- Precondition for `readBitSliceGenProg`. -/
@[expose] def ReadBitSlicePre (w : ℕ) : (ℕ × (ℕ × ℕ)) × (ℕ × ℕ) → Memory.State → Prop
  | ((base, (wOff, bOff)), (k, wVal)), s =>
    0 < w ∧ w = wVal ∧ k ≤ w ∧ bOff < w ∧ base + wOff + 1 < s.frontier

/-- Parameter-free `RealizesBounded .exact` certificate for `readBitSliceGenProg`. -/
theorem realizesBounded_readBitSliceGen :
    RealizesBounded .exact readBitSliceGenProg
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      ReadBitSlicePre (fun _ _ => 0) := by
  have hmin := realizesBounded_minWidth
  have hmask := realizesBounded_maskOfWidth
  realize
  all_goals (
    rcases d with ⟨⟨base, ⟨wOff, bOff⟩⟩, ⟨k, wVal⟩⟩
    obtain ⟨hw, hwVal, hkw, hbOff, hfr⟩ := h
    subst hwVal
    simp only [clientResult_minWidthProg, clientState_minWidthProg,
      clientResult_maskOfWidthProg, clientState_maskOfWidthProg] at *
    have hk0_le : min k (w - bOff) ≤ k := Nat.min_le_left _ _
    have hk0_le_w : min k (w - bOff) ≤ w := hk0_le.trans hkw
    have hk1_lt : k - min k (w - bOff) < w := by
      by_cases hlt : k ≤ w - bOff
      · rw [Nat.min_eq_left hlt]
        omega
      · rw [Nat.min_eq_right (by omega)]
        omega)
  all_goals try exact trivial
  all_goals try exact ⟨hw, hk0_le_w⟩
  all_goals try omega
  all_goals try
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.one_le_two_pow
  all_goals fits [hmem.frontier_fits]

/-- Write the low `k₀`-bit portion of `val` into `base + wOff` at bit offset `bOff`. -/
private def writeBitSliceLowProg : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | (((base, wOff), (bOff, mask₀)), val) => do
    let word₀ ← Memory.read (base + wOff)
    let old₀ := (word₀ >>> bOff) &&& mask₀
    let val₀ := val &&& mask₀
    Memory.write (base + wOff) (word₀ ^^^ ((old₀ ^^^ val₀) <<< bOff))

private def WriteBitSliceLowPre (w : ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | (((base, wOff), (bOff, mask₀)), _val), s =>
    ∃ k₀, mask₀ = 2 ^ k₀ - 1 ∧ bOff < w ∧ bOff + k₀ ≤ w ∧ base + wOff < s.frontier

private theorem realizesBounded_writeBitSliceLow :
    RealizesBounded .exact writeBitSliceLowProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)) (WordEncoding.encode (α := Unit))
      WriteBitSliceLowPre (fun _ _ => 0) := by
  realize
  all_goals (
    rcases d with ⟨⟨⟨base, wOff⟩, ⟨bOff, mask₀⟩⟩, val⟩
    obtain ⟨k₀, rfl, hbOff, hbk, hfr⟩ := h
    dsimp only at *)
  all_goals fits [hmem.frontier_fits]

/-- Write the high `k₁`-bit portion of `val >>> k₀` into `base + wOff + 1` at bit offset `0`. -/
private def writeBitSliceHighProg : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | (((base, wOff), (k₀, k₁)), val) => do
    let mask₁ := (1 <<< k₁) - 1
    let word₁ ← Memory.read (base + wOff + 1)
    let old₁ := word₁ &&& mask₁
    let val₁ := (val >>> k₀) &&& mask₁
    Memory.write (base + wOff + 1) (word₁ ^^^ (old₁ ^^^ val₁))

private def WriteBitSliceHighPre (w : ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | (((base, wOff), (k₀, k₁)), _val), s =>
    k₀ ≤ w ∧ k₁ < w ∧ base + wOff + 1 < s.frontier

private theorem realizesBounded_writeBitSliceHigh :
    RealizesBounded .exact writeBitSliceHighProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)) (WordEncoding.encode (α := Unit))
      WriteBitSliceHighPre (fun _ _ => 0) := by
  realize
  all_goals (
    rcases d with ⟨⟨⟨base, wOff⟩, ⟨k₀, k₁⟩⟩, val⟩
    obtain ⟨hk0, hk1, hfr⟩ := h
    dsimp only at *)
  all_goals try
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.one_le_two_pow
  all_goals fits [hmem.frontier_fits]

/-- Write `val` into the `k`-bit slice starting at `(base + wOff, bOff)` in `Memory.Prog`. -/
def writeBitSliceGenProg : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | (((base, (wOff, bOff)), (k, wVal)), val) => do
    let rem ← pure (wVal - bOff)
    let k₀ ← minWidthProg (k, rem)
    let mask₀ ← maskOfWidthProg k₀
    writeBitSliceLowProg (((base, wOff), (bOff, mask₀)), val)
    let k₁ ← pure (k - k₀)
    writeBitSliceHighProg (((base, wOff), (k₀, k₁)), val)

/-- `writeBitSliceGenProg` returns `()`. -/
@[simp] theorem clientResult_writeBitSliceGenProg
    (d : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (writeBitSliceGenProg d) = () := by
  rcases d with ⟨⟨⟨base, ⟨wOff, bOff⟩⟩, ⟨k, wVal⟩⟩, val⟩
  simp [writeBitSliceGenProg, writeBitSliceLowProg, writeBitSliceHighProg]

/-- `writeBitSliceGenProg` updates memory via `writeBitSlice` and preserves `s.frontier`. -/
@[simp] theorem clientState_writeBitSliceGenProg
    (base wOff bOff k w val : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (writeBitSliceGenProg (((base, (wOff, bOff)), (k, w)), val)) =
      { mem := writeBitSlice base wOff bOff k w s.mem val, frontier := s.frontier } := by
  simp [writeBitSliceGenProg, writeBitSliceLowProg, writeBitSliceHighProg, writeBitSlice,
    Nat.shiftLeft_eq]

/-- `writeBitSliceGenProg` issues exactly `4` memory operations. -/
@[simp] theorem memoryCost_writeBitSliceGenProg
    (d : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (s : Memory.State) :
    memoryCost (writeBitSliceGenProg d) s = 4 := by
  rcases d with ⟨⟨⟨base, ⟨wOff, bOff⟩⟩, ⟨k, wVal⟩⟩, val⟩
  simp [writeBitSliceGenProg, writeBitSliceLowProg, writeBitSliceHighProg]

/-- Precondition for `writeBitSliceGenProg`. -/
@[expose] def WriteBitSlicePre (w : ℕ) : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | (((base, (wOff, bOff)), (k, wVal)), _val), s =>
    0 < w ∧ w = wVal ∧ k ≤ w ∧ bOff < w ∧ base + wOff + 1 < s.frontier

/-- Parameter-free `RealizesBounded .exact` certificate for `writeBitSliceGenProg`. -/
theorem realizesBounded_writeBitSliceGen :
    RealizesBounded .exact writeBitSliceGenProg
      (WordEncoding.encode (α := ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ)) (WordEncoding.encode (α := Unit))
      WriteBitSlicePre (fun _ _ => 0) := by
  have hmin := realizesBounded_minWidth
  have hmask := realizesBounded_maskOfWidth
  have hlow := realizesBounded_writeBitSliceLow
  have hhigh := realizesBounded_writeBitSliceHigh
  realize
  all_goals (
    rcases d with ⟨⟨⟨base, ⟨wOff, bOff⟩⟩, ⟨k, wVal⟩⟩, val⟩
    obtain ⟨hw, hwVal, hkw, hbOff, hfr⟩ := h
    subst hwVal
    simp only [clientResult_minWidthProg, clientState_minWidthProg,
      clientResult_maskOfWidthProg, clientState_maskOfWidthProg, writeBitSliceLowProg,
      StateTransitionSpec.clientState_bind, clientState_read, clientState_write] at *
    have hk0_le : min k (w - bOff) ≤ k := Nat.min_le_left _ _
    have hk0_le_w : min k (w - bOff) ≤ w := hk0_le.trans hkw
    have hbk0 : bOff + min k (w - bOff) ≤ w := by
      have := Nat.min_le_right k (w - bOff)
      omega
    have hk1_lt : k - min k (w - bOff) < w := by
      by_cases hlt : k ≤ w - bOff
      · rw [Nat.min_eq_left hlt]
        omega
      · rw [Nat.min_eq_right (by omega)]
        omega)
  all_goals try exact trivial
  all_goals try exact ⟨hw, hk0_le_w⟩
  all_goals try exact ⟨min k (w - bOff), rfl, hbOff, hbk0, by omega⟩
  all_goals try exact ⟨hk0_le_w, hk1_lt, hfr⟩
  all_goals omega

/-! ## Section 2: `Memory.ValidHistory`, `Memory.FramedTriple`, and `Memory.RWConfined` -/

/-- `readBitSliceGenProg` has a valid history whenever both accessed words lie below
`s.frontier`. -/
theorem validHistory_readBitSliceGen {w base wOff bOff k wVal : ℕ} {s : Memory.State}
    (hfr : base + wOff + 1 < s.frontier) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s
        (readBitSliceGenProg ((base, (wOff, bOff)), (k, wVal)))) := by
  unfold readBitSliceGenProg
  simp only [pure_bind]
  refine validHistory_bind_step (by dsimp only [minWidthProg]; split_ifs <;> trivial) ?_
  rw [clientState_minWidthProg]
  refine validHistory_bind_step (by dsimp only [maskOfWidthProg]; split_ifs <;> trivial) ?_
  rw [clientState_maskOfWidthProg]
  exact validHistory_read_bind (by omega) (validHistory_read_bind hfr (validHistory_pure ..))

/-- `writeBitSliceGenProg` has a valid history under `Memory.WellFormed` and `WriteBitSlicePre`. -/
theorem validHistory_writeBitSliceGen {w : ℕ} {d : ((ℕ × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s) (h : WriteBitSlicePre w d s) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (writeBitSliceGenProg d)) := by
  rcases d with ⟨⟨⟨base, ⟨wOff, bOff⟩⟩, ⟨k, wVal⟩⟩, val⟩
  obtain ⟨_hw, rfl, hkw, hbOff, hfr⟩ := h
  unfold writeBitSliceGenProg
  simp only [pure_bind]
  refine validHistory_bind_step (by dsimp only [minWidthProg]; split_ifs <;> trivial) ?_
  rw [clientState_minWidthProg, clientResult_minWidthProg]
  refine validHistory_bind_step (by dsimp only [maskOfWidthProg]; split_ifs <;> trivial) ?_
  rw [clientState_maskOfWidthProg, clientResult_maskOfWidthProg]
  set k₀ := min k (w - bOff)
  have hk0_le : k₀ ≤ k := Nat.min_le_left _ _
  have hbk0 : bOff + k₀ ≤ w := by
    have := Nat.min_le_right k (w - bOff)
    omega
  have hk1_lt : k - k₀ < w := by
    by_cases hlt : k ≤ w - bOff
    · dsimp only [k₀]
      rw [Nat.min_eq_left hlt]
      omega
    · dsimp only [k₀]
      rw [Nat.min_eq_right (by omega)]
      omega
  have hv_low : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
      (writeBitSliceLowProg (((base, wOff), (bOff, 2 ^ k₀ - 1)), val))) := by
    change base + wOff < s.frontier ∧ (base + wOff < s.frontier ∧ Fits w _) ∧ True
    exact ⟨by omega, ⟨by omega, by fits⟩, trivial⟩
  change (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
    ((writeBitSliceLowProg (((base, wOff), (bOff, 2 ^ k₀ - 1)), val)).bind fun _ =>
      writeBitSliceHighProg (((base, wOff), (k₀, k - k₀)), val)))
  rw [validHistory_bind]
  refine ⟨hv_low, ?_⟩
  set s₁ := (Memory.spec w).clientState s
    (writeBitSliceLowProg (((base, wOff), (bOff, 2 ^ k₀ - 1)), val))
  have hwf₁ : Memory.WellFormed w s₁ := by
    dsimp only [s₁]
    rw [← (Memory.spec w).run_runClient]
    exact hwf.run hv_low
  have hfr₁ : s₁.frontier = s.frontier := by
    dsimp only [s₁]
    rw [clientState_width]
    rfl
  change base + wOff + 1 < s₁.frontier ∧ (base + wOff + 1 < s₁.frontier ∧ Fits w _) ∧ True
  exact ⟨by omega, ⟨by omega, by fits⟩, trivial⟩

/-- `Memory.FramedTriple` specification for `readBitSliceGenProg`. -/
theorem framedTriple_readBitSliceGen {w base wOff bOff k wVal : ℕ} {s : Memory.State}
    (hfr : base + wOff + 1 < s.frontier) :
    Memory.FramedTriple w s (readBitSliceGenProg ((base, (wOff, bOff)), (k, wVal))) 2 ∅
      fun res s' => s' = s ∧ res = readBitSlice base wOff bOff k wVal s.mem := by
  rw [framedTriple_iff_realization, clientState_readBitSliceGenProg,
    clientResult_readBitSliceGenProg]
  exact ⟨validHistory_readBitSliceGen hfr, (memoryCost_readBitSliceGenProg _ s).le,
    Memory.Modifies.refl ∅ s, rfl, rfl⟩

/-- `Memory.FramedTriple` specification for `writeBitSliceGenProg` confined to
`Set.Ico (base + wOff) (base + wOff + 2)`. -/
theorem framedTriple_writeBitSliceGen {w base wOff bOff k wVal val : ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hpre : WriteBitSlicePre w (((base, (wOff, bOff)), (k, wVal)), val) s) :
    Memory.FramedTriple w s (writeBitSliceGenProg (((base, (wOff, bOff)), (k, wVal)), val)) 4
      (Set.Ico (base + wOff) (base + wOff + 2)) fun _ s' =>
        s' = ⟨writeBitSlice base wOff bOff k wVal s.mem val, s.frontier⟩ := by
  rcases hpre with ⟨hw, rfl, hkw, hbOff, hfr⟩
  rw [framedTriple_iff_realization]
  have hst := clientState_writeBitSliceGenProg base wOff bOff k w val s
  refine ⟨validHistory_writeBitSliceGen hwf ⟨hw, rfl, hkw, hbOff, hfr⟩, by simp,
    ⟨by rw [hst], fun addr _ hnot => ?_⟩, hst⟩
  rw [hst]
  exact writeBitSlice_outside (by simp [Set.mem_Ico] at hnot; omega)
    (by simp [Set.mem_Ico] at hnot; omega)

private theorem rwConfined_minWidthProg (a b : ℕ) {R W : Set ℕ} {s : Memory.State} :
    Memory.RWConfined R W s (minWidthProg (a, b)) := by
  unfold minWidthProg
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _)
    (fun _ => Memory.RWConfined.pure _)

private theorem rwConfined_maskOfWidthProg (k : ℕ) {R W : Set ℕ} {s : Memory.State} :
    Memory.RWConfined R W s (maskOfWidthProg k) := by
  unfold maskOfWidthProg
  exact Memory.RWConfined.ite (fun _ => Memory.RWConfined.pure _)
    (fun _ => Memory.RWConfined.pure _)

/-- Read confinement for `readBitSliceGenProg` on `{base + wOff, base + wOff + 1}`. -/
theorem rwConfined_readBitSliceGenProg {base wOff bOff k w : ℕ} {R : Set ℕ} {s : Memory.State}
    (h0 : base + wOff ∈ R) (h1 : base + wOff + 1 ∈ R) :
    Memory.RWConfined R ∅ s (readBitSliceGenProg ((base, (wOff, bOff)), (k, w))) := by
  unfold readBitSliceGenProg
  simp only [pure_bind]
  refine Memory.RWConfined.bind_same (rwConfined_minWidthProg _ _) ?_
  rw [clientState_minWidthProg, clientResult_minWidthProg]
  refine Memory.RWConfined.bind_same (rwConfined_maskOfWidthProg _) ?_
  rw [clientState_maskOfWidthProg, clientResult_maskOfWidthProg]
  exact Memory.RWConfined.read_bind h0 (Memory.RWConfined.read_bind h1 (Memory.RWConfined.pure _))

/-- Read/write confinement for `writeBitSliceGenProg` on `{base + wOff, base + wOff + 1}`. -/
theorem rwConfined_writeBitSliceGenProg {base wOff bOff k w val : ℕ} {R W : Set ℕ}
    {s : Memory.State} (h0R : base + wOff ∈ R) (h1R : base + wOff + 1 ∈ R)
    (h0W : base + wOff ∈ W) (h1W : base + wOff + 1 ∈ W) :
    Memory.RWConfined R W s (writeBitSliceGenProg (((base, (wOff, bOff)), (k, w)), val)) := by
  unfold writeBitSliceGenProg
  simp only [pure_bind]
  refine Memory.RWConfined.bind_same (rwConfined_minWidthProg _ _) ?_
  rw [clientState_minWidthProg, clientResult_minWidthProg]
  refine Memory.RWConfined.bind_same (rwConfined_maskOfWidthProg _) ?_
  rw [clientState_maskOfWidthProg, clientResult_maskOfWidthProg]
  unfold writeBitSliceLowProg writeBitSliceHighProg
  dsimp only
  refine Memory.RWConfined.bind_same
    (Memory.RWConfined.read_bind h0R (Memory.RWConfined.write_bind h0W
      (Memory.RWConfined.pure _))) ?_
  exact Memory.RWConfined.read_bind h1R (Memory.RWConfined.write_bind h1W
    (Memory.RWConfined.pure _))

end Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
