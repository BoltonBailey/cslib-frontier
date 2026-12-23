/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.FindLeafLoop
import CslibFrontier.Computability.WordRAM.ExactLog
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc

/-!
# Literal, link and gate ranges of a free-diagram window

The local verifier splits the literals of the free diagram into lanes of `twoLow`
consecutive literals. For lane `ℓ` it needs the window of literals the lane covers, the
advice slices of the links and of the gates that the window touches, and the part of the
query slice inside the window. A static 20-word header in memory holds the parameters, and
two tables of subtree widths locate the advice slices with `FindLeafLoop`.

## Main definitions

* `vertBound` bounds the vertex index at a literal address.
* `WindowConfig` is the 20-word header, and `WindowConfig.toList` its memory layout.
* `WindowRanges` holds the eight range words of a lane, and `WindowConfig.ranges`
  computes them.
* `ComputeWindowRanges.code` writes the eight words to an output frame.

## Main results

* `ComputeWindowRanges.exec`: the program writes `WindowConfig.ranges` to the output
  frame within `68 * dSub1 + 330` steps, where `dSub1` is the number of table rows,
  and leaves every other memory cell unchanged.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM

/-- Upper envelope of the vertex index at literal address `a`. Rows of `n` addresses start at
`litBase`; in row `i` the envelope starts at `i * (n / 24)` and grows by one per block of twelve
addresses after a header of `headLen` addresses, capped at `(i + 1) * (n / 24)`, where the next
row starts. -/
@[expose] def vertBound (litBase n headLen a : ℕ) : ℕ :=
  let rel := a - litBase
  (rel / n) * (n / 24) + min (n / 24) (((rel % n) - headLen) / 12)

private theorem vertBound_le_self (litBase n headLen a : ℕ) :
    vertBound litBase n headLen a ≤ a := by
  unfold vertBound
  dsimp only
  have h1 := Nat.mul_le_mul_left ((a - litBase) / n) (Nat.div_le_self n 24)
  have h2 : min (n / 24) (((a - litBase) % n - headLen) / 12) ≤ (a - litBase) % n :=
    (min_le_right ..).trans ((Nat.div_le_self _ 12).trans (Nat.sub_le _ _))
  have h3 := Nat.div_add_mod (a - litBase) n
  rw [Nat.mul_comm] at h3
  omega

/-- The static header of the window computation, with its words in memory order.
`ComputeWindowRanges.code` reads every word except `winConstPtr`, `winConstLen` and `mBase`,
which locate the constant prefix of the window encoding and the query words. -/
structure WindowConfig where
  /-- Address of the constant prefix of the window encoding. -/
  winConstPtr : ℕ
  /-- Length of the constant prefix of the window encoding. -/
  winConstLen : ℕ
  /-- Number of literals; windows are clipped to `[0, mLit)`. -/
  mLit : ℕ
  /-- Lane `ℓ` starts at literal `ℓ * twoLow - pad`. -/
  pad : ℕ
  /-- Number of literals in a lane. -/
  twoLow : ℕ
  /-- Length of the advice; advice positions are clipped to it. -/
  adviceLen : ℕ
  /-- Address of the first literal row, used by `vertBound`. -/
  litBase : ℕ
  /-- Length of a literal row, used by `vertBound`. -/
  nVal : ℕ
  /-- Header length of a literal row, used by `vertBound`. -/
  headLen : ℕ
  /-- Subtracted from vertex indices to get gate indices. -/
  inputs : ℕ
  /-- Subtracted from gate indices before the leaf search in the gate table. -/
  gOff : ℕ
  /-- Subtracted from octet indices before the leaf search in the link table. -/
  kOff : ℕ
  /-- Subtracted from twice a leaf offset to get an advice position. -/
  zPad : ℕ
  /-- Number of rows of each table of subtree widths. -/
  dSub1 : ℕ
  /-- The power `2 ^ dSub1`. -/
  twoPowDSub1 : ℕ
  /-- Address of the table of gate subtree widths. -/
  gateTblPtr : ℕ
  /-- Address of the table of link subtree widths. -/
  argTblPtr : ℕ
  /-- First literal of the query slice. -/
  qBase : ℕ
  /-- Number of literals of the query slice. -/
  qSpan : ℕ
  /-- Address of the query words. -/
  mBase : ℕ

/-- The 20 words of a `WindowConfig` header, in memory order. -/
@[expose] def WindowConfig.toList (c : WindowConfig) : List ℕ :=
  [c.winConstPtr, c.winConstLen, c.mLit, c.pad, c.twoLow,
   c.adviceLen, c.litBase, c.nVal, c.headLen, c.inputs,
   c.gOff, c.kOff, c.zPad, c.dSub1, c.twoPowDSub1,
   c.gateTblPtr, c.argTblPtr, c.qBase, c.qSpan, c.mBase]

/-- The eight range words of a lane. -/
structure WindowRanges where
  /-- First literal of the window. -/
  first : ℕ
  /-- Number of literals in the window. -/
  count : ℕ
  /-- Start of the advice slice of the links. -/
  baseL : ℕ
  /-- Length of the advice slice of the links. -/
  lenL : ℕ
  /-- Start of the advice slice of the gates. -/
  baseG : ℕ
  /-- Length of the advice slice of the gates. -/
  lenG : ℕ
  /-- Offset from `qBase` of the first query literal in the window. -/
  qOff : ℕ
  /-- Number of query literals in the window. -/
  qLen : ℕ

/-- The range words of lane `ℓ`: the literal window `[first, first + count)`, the advice slices
`[baseL, baseL + lenL)` and `[baseG, baseG + lenG)` located with `FindLeafLoop.offset` in
`argTbl` (from the octets of the window) and `gateTbl` (from the vertex index of `first`), and
the part of the query slice `[qBase, qBase + qSpan)` inside the window. -/
@[expose] def WindowConfig.ranges (c : WindowConfig) (argTbl gateTbl : List (ℕ × ℕ)) (ℓ : ℕ) :
    WindowRanges :=
  let base := ℓ * c.twoLow
  let first := min c.mLit (base - c.pad)
  let count := min c.mLit (base + c.twoLow - c.pad) - first
  let kLo := first / 8
  let kHi := (first + count + 7) / 8
  let baseL := min c.adviceLen (2 * (FindLeafLoop.offset argTbl (kLo - c.kOff + 1) - 2) - c.zPad)
  let gLo := vertBound c.litBase c.nVal c.headLen first - c.inputs
  let baseG := min c.adviceLen (2 * (FindLeafLoop.offset gateTbl (gLo - c.gOff + 1) - 1) - c.zPad)
  let qStart := max first c.qBase
  { first, count, baseL, baseG
    lenL := min c.adviceLen
      (2 * FindLeafLoop.offset argTbl (kLo + (kHi - kLo) - c.kOff) - c.zPad) - baseL
    lenG := min c.adviceLen
      (2 * FindLeafLoop.offset gateTbl (gLo + (count + 1) - c.gOff) - c.zPad) - baseG
    qOff := qStart - c.qBase
    qLen := min (first + count) (c.qBase + c.qSpan) - qStart }

/-- Read word `i` of a header. -/
private theorem cfg_get {cfg0 : ℕ} {cfg : WindowConfig} {mem : ℕ → ℕ}
    (h : Block.HoldsList cfg0 cfg.toList mem) (i : ℕ) (hi : i < 20 := by decide) :
    mem (cfg0 + i) = cfg.toList[i]'(by simpa [WindowConfig.toList] using hi) :=
  h.get i _

/-- A block outside the output frame survives writes inside it. -/
private theorem holds_of_frame {mem mem' : ℕ → ℕ} {out0 ptr n : ℕ} {xs : List ℕ}
    (h : Block.HoldsList ptr xs mem) (hn : xs.length = n)
    (disj : ptr + n ≤ out0 ∨ out0 + 8 ≤ ptr)
    (frame : ∀ a, a < out0 ∨ out0 + 8 ≤ a → mem' a = mem a) : Block.HoldsList ptr xs mem' :=
  h.frame fun a h1 h2 => frame a (by omega)

/-- Saturating subtraction `d ← a - b`. -/
private def satSub {r : ℕ} (d a b : Fin r) : Code .exact r :=
  .branch (.lt a b) (.op (.const d 0)) (.op (.exactBin .sub d a b))

private theorem satSub_exec {r w : ℕ} (d a b : Fin r) (x : Data r)
    (h0 : Fits w 0) (hFit : Fits w (x.regs a - x.regs b)) :
    ExecWithin w (satSub d a b) x (x.set d (x.regs a - x.regs b)) 3 := by
  wram_exec [satSub, h0, hFit]
  rw [Nat.sub_eq_zero_of_le hc.le]

/-- In-place minimum `d ← min b d`. -/
private def minInPlace {r : ℕ} (d b : Fin r) : Code .exact r :=
  .branch (.lt b d) (.op (.copy d b)) (.op (.copy d d))

private theorem minInPlace_exec {r w : ℕ} (d b : Fin r) (x : Data r) :
    ExecWithin w (minInPlace d b) x (x.set d (min (x.regs b) (x.regs d))) 3 := by
  wram_exec [minInPlace]
  · rw [min_eq_left hc.le]
  · rw [min_eq_right (Nat.le_of_not_lt hc)]

namespace ComputeWindowRanges

/-- Address of the `WindowConfig` header. -/
abbrev cfgBase : Fin 21 := 0
/-- Address of the eight-word output frame. -/
abbrev outFrame : Fin 21 := 1
/-- The lane. -/
abbrev ell : Fin 21 := 2
private abbrev rFirst : Fin 21 := 3
private abbrev rCount : Fin 21 := 4
private abbrev a : Fin 21 := 5
private abbrev b : Fin 21 := 6
private abbrev c : Fin 21 := 7
private abbrev d : Fin 21 := 8
private abbrev e : Fin 21 := 9
private abbrev bank (i : Fin 11) : Fin 21 := Fin.natAdd 10 i
private abbrev flTab : Fin 21 := bank FindLeafLoop.tabPtr
private abbrev flRem : Fin 21 := bank FindLeafLoop.rem
private abbrev flPow : Fin 21 := bank FindLeafLoop.pow2
private abbrev flG : Fin 21 := bank FindLeafLoop.gReg
private abbrev flAcc : Fin 21 := bank FindLeafLoop.acc

/-- Compute `first` and `count` into `rFirst, rCount`, and store them at `outFrame[0..1]`. -/
private def stepFirstCount : Code .exact 21 :=
  .seq (ram_exact[a ← #2; a ← cfgBase + a; b ← *a;      -- b = mLit
      a ← #3; a ← cfgBase + a; c ← *a;                   -- c = pad
      a ← #4; a ← cfgBase + a; d ← *a;                   -- d = twoLow
      e ← ell * d]) <|                                    -- e = base = ℓ * twoLow
    .seq (satSub rFirst e c) <|                           -- rFirst = base - pad
    .seq (minInPlace rFirst b) <|                         -- rFirst = first
    .seq (ram_exact[rCount ← e + d]) <|
    .seq (satSub rCount rCount c) <|                      -- rCount = base + twoLow - pad
    .seq (minInPlace rCount b) <|                         -- rCount = min mLit (base + twoLow - pad)
    .seq (satSub rCount rCount rFirst) <|                 -- rCount = count
    ram_exact[*outFrame ← rFirst; a ← #1; a ← outFrame + a; *a ← rCount]

/-- Run `FindLeafLoop` on the table at header slot `tblSlot` and clamp
`2 * (offset - subK) - zPad` by `adviceLen` into register `b`. -/
private def leafToAdvice (tblSlot subK : ℕ) : Code .exact 21 :=
  .seq (ram_exact[a ← #tblSlot; a ← cfgBase + a; flTab ← *a;
      a ← #13; a ← cfgBase + a; flRem ← *a;
      a ← #14; a ← cfgBase + a; flPow ← *a]) <|
    .seq (FindLeafLoop.code.rename bank) <|
    .seq (ram_exact[a ← #subK]) <|
    .seq (satSub b flAcc a) <|
    .seq (ram_exact[a ← #2; b ← a * b; a ← #12; a ← cfgBase + a; c ← *a]) <|
    .seq (satSub b b c) <|
    .seq (ram_exact[a ← #5; a ← cfgBase + a; d ← *a]) <|
    minInPlace b d

/-- Look up the leaf after `flG` and store the clamped advice position at `outFrame[outSlot]`. -/
private def leafBaseTail (tblSlot subK outSlot : ℕ) : Code .exact 21 :=
  .seq (ram_exact[a ← #1; flG ← flG + a]) <|
    .seq (leafToAdvice tblSlot subK) <|
    ram_exact[a ← #outSlot; a ← outFrame + a; *a ← b]

/-- Look up the leaf of `flG` and store the slice length from `outFrame[baseSlot]` at
`outFrame[outSlot]`. -/
private def leafLenTail (tblSlot baseSlot outSlot : ℕ) : Code .exact 21 :=
  .seq (leafToAdvice tblSlot 0) <|
    .seq (ram_exact[a ← #baseSlot; a ← outFrame + a; c ← *a]) <|
    .seq (satSub b b c) <|
    ram_exact[a ← #outSlot; a ← outFrame + a; *a ← b]

/-- Compute `kLo = first / 8` into `e` and `kLo + (kHi - kLo)`, where
`kHi = (first + count + 7) / 8`, into `ell`. -/
private def linkPrep : Code .exact 21 :=
  .seq (ram_exact[a ← #8; e ← rFirst / a; c ← #7; d ← rFirst + rCount; d ← d + c; d ← d / a]) <|
    .seq (satSub d d e) (ram_exact[ell ← e + d])

/-- Store at `outFrame[outSlot]` and `outFrame[outSlot + 1]` the advice slice from the leaf after
`e` to the leaf of `ell`, both shifted down by header word `offSlot`, in the table at header word
`tblSlot`. -/
private def slice (offSlot tblSlot subK outSlot : ℕ) : Code .exact 21 :=
  .seq (ram_exact[a ← #offSlot; a ← cfgBase + a; c ← *a]) <|
    .seq (satSub flG e c) <|
    .seq (leafBaseTail tblSlot subK outSlot) <|
    .seq (ram_exact[a ← #offSlot; a ← cfgBase + a; c ← *a]) <|
    .seq (satSub flG ell c) (leafLenTail tblSlot outSlot (outSlot + 1))

/-- Compute `vertBound litBase nVal headLen first - inputs` into register `e`. -/
private def stepGLo : Code .exact 21 :=
  .seq (ram_exact[a ← #6; a ← cfgBase + a; b ← *a]) <|   -- b = litBase
    .seq (satSub c rFirst b) <|                           -- c = rel = first - litBase
    .seq (ram_exact[a ← #7; a ← cfgBase + a; d ← *a;     -- d = nVal
      e ← c / d;                                          -- e = rel / n
      a ← #24; b ← d / a;                                -- b = n / 24
      e ← e * b;                                          -- e = (rel / n) * (n / 24)
      c ← c % d;                                          -- c = rel % n
      a ← #8; a ← cfgBase + a; d ← *a]) <|               -- d = headLen
    .seq (satSub c c d) <|                                -- c = rel % n - headLen
    .seq (ram_exact[a ← #12; c ← c / a]) <|              -- c = (rel % n - headLen) / 12
    .seq (minInPlace c b) <|
    .seq (ram_exact[e ← e + c;                            -- e = vertBound
      a ← #9; a ← cfgBase + a; d ← *a]) <|               -- d = inputs
    satSub e e d                                          -- e = gLo

/-- Compute `gLo + (count + 1)` into `ell`, keeping `gLo` in `e`. -/
private def gatePrep : Code .exact 21 :=
  ram_exact[a ← #1; b ← rCount + a; ell ← e + b]

/-- Store `qOff` at `outFrame[6]` and `qLen` at `outFrame[7]`. -/
private def stepQueryRange : Code .exact 21 :=
  .seq (ram_exact[a ← #17; a ← cfgBase + a; b ← *a;      -- b = qBase
      a ← #18; a ← cfgBase + a; c ← *a;                  -- c = qSpan
      d ← b + c;                                          -- d = qBase + qSpan
      e ← rFirst]) <|                                     -- e = first
    .seq (ExactLog.maxCode e e b) <|                      -- e = qStart = max first qBase
    .seq (ram_exact[c ← rFirst + rCount]) <|              -- c = first + count
    .seq (minInPlace c d) <|                              -- c = qEnd
    .seq (satSub b e b) <|                                -- b = qStart - qBase
    .seq (satSub c c e) <|                                -- c = qEnd - qStart
    ram_exact[a ← #6; a ← outFrame + a; *a ← b;
      a ← #7; a ← outFrame + a; *a ← c]

/-- Compute the eight range words of the lane in `ell` into the frame at `outFrame`. -/
def code : Code .exact 21 :=
  .seq stepFirstCount <| .seq linkPrep <| .seq (slice 11 16 2 2) <| .seq stepGLo <|
    .seq gatePrep <| .seq (slice 10 15 1 4) stepQueryRange

/-- Word-size bounds for `code`: the header, the output frame, the tables and the values
computed from the header fit a word. -/
structure FitsSpec (w cfg0 out0 ℓ : ℕ) (cfg : WindowConfig)
    (argTbl gateTbl : List (ℕ × ℕ)) : Prop where
  /-- The end of the header fits. -/
  fitCfg : Fits w (cfg0 + 20)
  /-- The end of the output frame fits. -/
  fitOut : Fits w (out0 + 8)
  /-- The end of the lane fits. -/
  fitBase : Fits w (ℓ * cfg.twoLow + cfg.twoLow)
  /-- The literal count, plus the rounding to octets, fits. -/
  fitLit : Fits w (cfg.mLit + 7)
  /-- The end of the link table fits. -/
  fitArgTab : Fits w (cfg.argTblPtr + 2 * argTbl.length)
  /-- The end of the gate table fits. -/
  fitGateTab : Fits w (cfg.gateTblPtr + 2 * gateTbl.length)
  /-- Twice the number of leaves fits. -/
  fitPow : Fits w (2 * 2 ^ cfg.dSub1)
  /-- Both widths of a row of the link table fit. -/
  fitArgSums : ∀ p ∈ argTbl, Fits w (p.1 + p.2)
  /-- Both widths of a row of the gate table fit. -/
  fitGateSums : ∀ p ∈ gateTbl, Fits w (p.1 + p.2)
  /-- The end of the query slice fits. -/
  fitQEnd : Fits w (cfg.qBase + cfg.qSpan)

/-- The header and both tables, outside the output frame. -/
private structure Inputs (cfg0 out0 : ℕ) (cfg : WindowConfig) (argTbl gateTbl : List (ℕ × ℕ))
    (mem : ℕ → ℕ) : Prop where
  header : Block.HoldsList cfg0 cfg.toList mem
  args : Block.HoldsList cfg.argTblPtr (Block.pairWords argTbl) mem
  gates : Block.HoldsList cfg.gateTblPtr (Block.pairWords gateTbl) mem
  disjHeader : cfg0 + 20 ≤ out0 ∨ out0 + 8 ≤ cfg0
  disjArgs : cfg.argTblPtr + 2 * argTbl.length ≤ out0 ∨ out0 + 8 ≤ cfg.argTblPtr
  disjGates : cfg.gateTblPtr + 2 * gateTbl.length ≤ out0 ∨ out0 + 8 ≤ cfg.gateTblPtr

/-- Writes inside the output frame keep the inputs. -/
private theorem Inputs.frame {cfg0 out0 : ℕ} {cfg : WindowConfig} {argTbl gateTbl : List (ℕ × ℕ)}
    {mem mem' : ℕ → ℕ} (h : Inputs cfg0 out0 cfg argTbl gateTbl mem)
    (hfr : ∀ a, a < out0 ∨ out0 + 8 ≤ a → mem' a = mem a) :
    Inputs cfg0 out0 cfg argTbl gateTbl mem' :=
  ⟨holds_of_frame h.header (by simp [WindowConfig.toList]) h.disjHeader hfr,
    holds_of_frame h.args (Block.pairWords_length _) h.disjArgs hfr,
    holds_of_frame h.gates (Block.pairWords_length _) h.disjGates hfr,
    h.disjHeader, h.disjArgs, h.disjGates⟩

section StepExec

variable {w cfg0 out0 first count : ℕ} {cfg : WindowConfig}

private theorem stepFirstCount_exec {ℓ : ℕ} (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0) (hEll : x.regs ell = ℓ)
    (hCfgMem : Block.HoldsList cfg0 cfg.toList x.mem)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitBase : Fits w (ℓ * cfg.twoLow + cfg.twoLow)) :
    let first := min cfg.mLit (ℓ * cfg.twoLow - cfg.pad)
    let count := min cfg.mLit (ℓ * cfg.twoLow + cfg.twoLow - cfg.pad) - first
    ∃ y, ExecWithin w stepFirstCount x y 32 ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.regs rFirst = first ∧ y.regs rCount = count ∧
      y.mem out0 = first ∧ y.mem (out0 + 1) = count ∧
      ∀ addr, addr ≠ out0 → addr ≠ out0 + 1 → y.mem addr = x.mem addr := by
  dsimp only
  have hLit : x.mem (cfg0 + 2) = cfg.mLit := cfg_get hCfgMem 2
  have hPad : x.mem (cfg0 + 3) = cfg.pad := cfg_get hCfgMem 3
  have hLow : x.mem (cfg0 + 4) = cfg.twoLow := cfg_get hCfgMem 4
  wram_exec [stepFirstCount, hCfg, hEll, hLit, hPad, hLow]
  wram_call satSub_exec
  wram_call minInPlace_exec
  wram_exec
  wram_call satSub_exec
  wram_call minInPlace_exec
  wram_call satSub_exec
  wram_exec [hOut]
  wram_simp [hCfg, hOut]
  intro addr h h1
  wram_simp

private theorem leafToAdvice_exec {tblPtr g : ℕ} {tbl : List (ℕ × ℕ)}
    (tblSlot subK : ℕ) (hSlot : tblSlot < 20) (hSubK : subK ≤ 2) (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hG : x.regs flG = g)
    (hCfgMem : Block.HoldsList cfg0 cfg.toList x.mem) (hTblPtr : x.mem (cfg0 + tblSlot) = tblPtr)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1) (hTblLen : tbl.length = cfg.dSub1)
    (hTblMem : Block.HoldsList tblPtr (Block.pairWords tbl) x.mem)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20))
    (hFitTab : Fits w (tblPtr + 2 * tbl.length))
    (hFitPow : Fits w (2 * 2 ^ cfg.dSub1)) (hFitSums : ∀ p ∈ tbl, Fits w (p.1 + p.2)) :
    ∃ y, ExecWithin w (leafToAdvice tblSlot subK) x y (17 * cfg.dSub1 + 37) ∧
      y.mem = x.mem ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = x.regs outFrame ∧
      y.regs rFirst = x.regs rFirst ∧ y.regs rCount = x.regs rCount ∧ y.regs e = x.regs e ∧
      y.regs ell = x.regs ell ∧
      y.regs b = min cfg.adviceLen (2 * (FindLeafLoop.offset tbl g - subK) - cfg.zPad) := by
  have hAdvice : x.mem (cfg0 + 5) = cfg.adviceLen := cfg_get hCfgMem 5
  have hPad : x.mem (cfg0 + 12) = cfg.zPad := cfg_get hCfgMem 12
  have hDepth : x.mem (cfg0 + 13) = cfg.dSub1 := cfg_get hCfgMem 13
  have hPower : x.mem (cfg0 + 14) = cfg.twoPowDSub1 := cfg_get hCfgMem 14
  have hLeaf := hTblLen ▸ FindLeafLoop.offset_le tbl g
  wram_exec [leafToAdvice, hCfg, hTblPtr, hDepth, hPower]
  wram_call (FindLeafLoop.exec tblPtr g tbl) renamed [hG, hTblLen, hTwoPow, hTblMem]
    with y ⟨⟨hm, acc⟩, regs⟩
  wram_exec
  wram_call satSub_exec [acc]
  wram_exec [regs, hCfg, hm, hPad, acc]
  wram_call satSub_exec
  wram_exec [regs, hCfg, hm, hAdvice]
  wram_call minInPlace_exec
  exact ⟨by omega, by wram_simp [hm, regs, hCfg]⟩

private theorem leafBaseTail_exec {tblPtr g : ℕ} {tbl : List (ℕ × ℕ)}
    (tblSlot subK outSlot : ℕ) (hSlot : tblSlot < 20) (hSubK : subK ≤ 2) (hOutS : outSlot < 8)
    (x : Data 21) (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hG : x.regs flG = g)
    (hCfgMem : Block.HoldsList cfg0 cfg.toList x.mem) (hTblPtr : x.mem (cfg0 + tblSlot) = tblPtr)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1) (hTblLen : tbl.length = cfg.dSub1)
    (hTblMem : Block.HoldsList tblPtr (Block.pairWords tbl) x.mem)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitG : Fits w (g + 1)) (hFitTab : Fits w (tblPtr + 2 * tbl.length))
    (hFitPow : Fits w (2 * 2 ^ cfg.dSub1)) (hFitSums : ∀ p ∈ tbl, Fits w (p.1 + p.2)) :
    ∃ y, ExecWithin w (leafBaseTail tblSlot subK outSlot) x y (17 * cfg.dSub1 + 42) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.regs rFirst = x.regs rFirst ∧ y.regs rCount = x.regs rCount ∧ y.regs e = x.regs e ∧
      y.regs ell = x.regs ell ∧
      y.mem (out0 + outSlot) =
        min cfg.adviceLen (2 * (FindLeafLoop.offset tbl (g + 1) - subK) - cfg.zPad) ∧
      ∀ addr, addr ≠ out0 + outSlot → y.mem addr = x.mem addr := by
  wram_exec [leafBaseTail, hG]
  wram_call (leafToAdvice_exec (g := g + 1) tblSlot subK hSlot hSubK ..)
    [hCfg, hCfgMem, hTblPtr, hTwoPow, hTblLen, hTblMem, hFitTab]
    with y1 ⟨hm, hC1, hO1, hF1, hCt1, hE1, hL1, hB1⟩
  wram_exec [hO1, hB1]
  wram_simp [hC1, hO1, hF1, hCt1, hE1, hL1, hOut]
  intro addr h
  wram_simp [hm]

private theorem leafLenTail_exec {tblPtr g baseV : ℕ} {tbl : List (ℕ × ℕ)}
    (tblSlot baseSlot outSlot : ℕ) (hSlot : tblSlot < 20) (hBaseS : baseSlot < 8)
    (hOutS : outSlot < 8) (x : Data 21) (hCfg : x.regs cfgBase = cfg0)
    (hOut : x.regs outFrame = out0) (hG : x.regs flG = g)
    (hBase : x.mem (out0 + baseSlot) = baseV) (hCfgMem : Block.HoldsList cfg0 cfg.toList x.mem)
    (hTblPtr : x.mem (cfg0 + tblSlot) = tblPtr) (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1)
    (hTblLen : tbl.length = cfg.dSub1)
    (hTblMem : Block.HoldsList tblPtr (Block.pairWords tbl) x.mem)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitTab : Fits w (tblPtr + 2 * tbl.length))
    (hFitPow : Fits w (2 * 2 ^ cfg.dSub1)) (hFitSums : ∀ p ∈ tbl, Fits w (p.1 + p.2)) :
    ∃ y, ExecWithin w (leafLenTail tblSlot baseSlot outSlot) x y (17 * cfg.dSub1 + 46) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.regs rFirst = x.regs rFirst ∧ y.regs rCount = x.regs rCount ∧ y.regs e = x.regs e ∧
      y.mem (out0 + outSlot) =
        min cfg.adviceLen (2 * FindLeafLoop.offset tbl g - cfg.zPad) - baseV ∧
      ∀ addr, addr ≠ out0 + outSlot → y.mem addr = x.mem addr := by
  have hLeaf := hTblLen ▸ FindLeafLoop.offset_le tbl g
  apply WP.exists_execWithin
  unfold leafLenTail
  wram_call (leafToAdvice_exec (g := g) tblSlot 0 hSlot (by decide) ..)
    [hCfg, hG, hCfgMem, hTblPtr, hTwoPow, hTblLen, hTblMem, hFitTab]
    with y1 ⟨hm, hC1, hO1, hF1, hCt1, hE1, -, hB1⟩
  wram_exec [hm, hO1, hOut, hBase]
  wram_call satSub_exec [hB1]
  wram_exec [hO1, hOut]
  wram_simp [hC1, hO1, hF1, hCt1, hE1, hOut, hB1, Nat.sub_zero]
  intro addr h
  wram_simp [hm]

/-- `slice` writes the advice slice from the leaf after `lo - off` to the leaf of `hi - off`. -/
private theorem slice_exec {tblPtr lo hi off : ℕ} {tbl : List (ℕ × ℕ)}
    (offSlot tblSlot subK outSlot : ℕ) (hOffS : offSlot < 20) (hSlot : tblSlot < 20)
    (hSubK : subK ≤ 2) (hOutS : outSlot + 2 ≤ 8) (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hLo : x.regs e = lo) (hHi : x.regs ell = hi) (hCfgMem : Block.HoldsList cfg0 cfg.toList x.mem)
    (hOffV : x.mem (cfg0 + offSlot) = off) (hTblPtr : x.mem (cfg0 + tblSlot) = tblPtr)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1) (hTblLen : tbl.length = cfg.dSub1)
    (hTblMem : Block.HoldsList tblPtr (Block.pairWords tbl) x.mem)
    (hDisjCfg : cfg0 + 20 ≤ out0 ∨ out0 + 8 ≤ cfg0)
    (hDisjTbl : tblPtr + 2 * tbl.length ≤ out0 ∨ out0 + 8 ≤ tblPtr)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitLo : Fits w (lo + 1)) (hFitHi : Fits w hi) (hFitTab : Fits w (tblPtr + 2 * tbl.length))
    (hFitPow : Fits w (2 * 2 ^ cfg.dSub1)) (hFitSums : ∀ p ∈ tbl, Fits w (p.1 + p.2)) :
    let base := min cfg.adviceLen (2 * (FindLeafLoop.offset tbl (lo - off + 1) - subK) - cfg.zPad)
    ∃ y, ExecWithin w (slice offSlot tblSlot subK outSlot) x y (34 * cfg.dSub1 + 100) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧ y.regs rFirst = x.regs rFirst ∧
      y.regs rCount = x.regs rCount ∧ y.regs e = lo ∧
      Block.HoldsList (out0 + outSlot)
        [base, min cfg.adviceLen (2 * FindLeafLoop.offset tbl (hi - off) - cfg.zPad) - base] y.mem ∧
      ∀ a, a < out0 + outSlot ∨ out0 + outSlot + 2 ≤ a → y.mem a = x.mem a := by
  intro base
  apply WP.exists_execWithin
  unfold slice
  wram_exec [hCfg, hOffV]
  wram_call satSub_exec [hLo]
  wram_call (leafBaseTail_exec (g := lo - off) tblSlot subK outSlot hSlot hSubK (by omega) ..)
    [hCfg, hOut, hCfgMem, hTblPtr, hTwoPow, hTblLen, hTblMem, hFitTab, hFitSums]
    with y1 ⟨hC1, hO1, hF1, hCt1, hE1, hL1, hm1, hFr1⟩
  have hFr1' (a) (ha : a < out0 ∨ out0 + 8 ≤ a) : y1.mem a = x.mem a := hFr1 a (by omega)
  wram_exec [hC1, (hFr1' _ (by omega)).trans hOffV]
  wram_call satSub_exec [hL1, hHi]
  wram_call (leafLenTail_exec (g := hi - off) tblSlot outSlot (outSlot + 1) hSlot (by omega)
      (by omega) ..)
    [hC1, hO1, hm1, holds_of_frame hCfgMem (by simp [WindowConfig.toList]) hDisjCfg hFr1',
      (hFr1' _ (by omega)).trans hTblPtr, hTwoPow, hTblLen,
      holds_of_frame hTblMem (Block.pairWords_length _) hDisjTbl hFr1', hFitTab, hFitSums]
    with y2 ⟨hC2, hO2, hF2, hCt2, hE2, hm2, hFr2⟩
  refine ⟨by omega, by wram_simp [hC2, hC1], by wram_simp [hO2, hO1], by wram_simp [hF2, hF1],
    by wram_simp [hCt2, hCt1], by wram_simp [hE2, hE1, hLo], ?_, fun a ha =>
      (hFr2 a (by omega)).trans (hFr1 a (by omega))⟩
  simp only [Block.holdsList_cons_iff, Block.holdsList_nil, and_true, Nat.add_assoc]
  exact ⟨(hFr2 _ (by omega)).trans hm1, hm2⟩

private theorem stepGLo_exec (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hFirst : x.regs rFirst = first)
    (hCfgMem : Block.HoldsList cfg0 cfg.toList x.mem) (hNPos : 0 < cfg.nVal)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20))
    (hFitFirst : Fits w first) (hFitN : Fits w (cfg.nVal / 24)) :
    ∃ y, ExecWithin w stepGLo x y 34 ∧
      y.mem = x.mem ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = x.regs outFrame ∧
      y.regs rFirst = first ∧ y.regs rCount = x.regs rCount ∧
      y.regs e = vertBound cfg.litBase cfg.nVal cfg.headLen first - cfg.inputs := by
  have hLit : x.mem (cfg0 + 6) = cfg.litBase := cfg_get hCfgMem 6
  have hN : x.mem (cfg0 + 7) = cfg.nVal := cfg_get hCfgMem 7
  have hHead : x.mem (cfg0 + 8) = cfg.headLen := cfg_get hCfgMem 8
  have hInputs : x.mem (cfg0 + 9) = cfg.inputs := cfg_get hCfgMem 9
  have hFitVert := hFitFirst.of_le (vertBound_le_self cfg.litBase cfg.nVal cfg.headLen first)
  unfold vertBound at hFitVert ⊢
  dsimp only at hFitVert ⊢
  wram_exec [stepGLo, hCfg, hLit]
  wram_call satSub_exec [hFirst]
  wram_exec [hCfg, hFirst, hN, hHead]
  wram_call satSub_exec
  wram_exec
  wram_call minInPlace_exec
  wram_exec [hCfg, hInputs]
  wram_call satSub_exec
  wram_simp [hCfg, hFirst]

private theorem stepQueryRange_exec (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hFirst : x.regs rFirst = first) (hCount : x.regs rCount = count)
    (hCfgMem : Block.HoldsList cfg0 cfg.toList x.mem)
    (hFit24 : Fits w 24) (hFitCfg : Fits w (cfg0 + 20)) (hFitOut : Fits w (out0 + 8))
    (hFitFC : Fits w (first + count)) (hFitQEnd : Fits w (cfg.qBase + cfg.qSpan)) :
    let qStart := max first cfg.qBase
    let qEnd := min (first + count) (cfg.qBase + cfg.qSpan)
    ∃ y, ExecWithin w stepQueryRange x y 30 ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      y.mem (out0 + 6) = qStart - cfg.qBase ∧ y.mem (out0 + 7) = qEnd - qStart ∧
      ∀ addr, addr ≠ out0 + 6 → addr ≠ out0 + 7 → y.mem addr = x.mem addr := by
  dsimp only
  have hQuery : x.mem (cfg0 + 17) = cfg.qBase := cfg_get hCfgMem 17
  have hSpan : x.mem (cfg0 + 18) = cfg.qSpan := cfg_get hCfgMem 18
  wram_exec [stepQueryRange, hCfg, hFirst, hQuery, hSpan]
  refine WP.of_execWithin (ExactLog.maxCode_exec _ _ _ _).within ?_
  wram_exec [hFirst, hCount]
  wram_call minInPlace_exec
  wram_call satSub_exec
  wram_call satSub_exec
  wram_exec [hOut]
  rw [min_comm (first + count)]
  wram_simp [hCfg, hOut]
  intro addr h h1
  wram_simp

end StepExec

/-- `code` writes the ranges of lane `ℓ`, `first, count, baseL, lenL, baseG, lenG, qOff, qLen`,
into the eight words at `out0`, in at most `68 * dSub1 + 330` steps, and changes no other
memory cell. The header and both tables of `dSub1` rows lie outside the output frame, the header
gives `twoPowDSub1 = 2 ^ dSub1` and a positive row length `nVal`, and the values in `FitsSpec`
and `nVal / 24` fit a word. -/
theorem exec {w cfg0 out0 ℓ : ℕ} {cfg : WindowConfig} {argTbl gateTbl : List (ℕ × ℕ)} (x : Data 21)
    (hCfg : x.regs cfgBase = cfg0) (hOut : x.regs outFrame = out0) (hEll : x.regs ell = ℓ)
    (hCfgMem : Block.HoldsList cfg0 cfg.toList x.mem)
    (hTwoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1) (hNPos : 0 < cfg.nVal)
    (hArgLen : argTbl.length = cfg.dSub1) (hGateLen : gateTbl.length = cfg.dSub1)
    (hArgMem : Block.HoldsList cfg.argTblPtr (Block.pairWords argTbl) x.mem)
    (hGateMem : Block.HoldsList cfg.gateTblPtr (Block.pairWords gateTbl) x.mem)
    (hDisjCfg : cfg0 + 20 ≤ out0 ∨ out0 + 8 ≤ cfg0)
    (hDisjArg : cfg.argTblPtr + 2 * argTbl.length ≤ out0 ∨ out0 + 8 ≤ cfg.argTblPtr)
    (hDisjGate : cfg.gateTblPtr + 2 * gateTbl.length ≤ out0 ∨ out0 + 8 ≤ cfg.gateTblPtr)
    (hFit : FitsSpec w cfg0 out0 ℓ cfg argTbl gateTbl) (hFitN : Fits w (cfg.nVal / 24)) :
    let r := cfg.ranges argTbl gateTbl ℓ
    ∃ y, ExecWithin w code x y (68 * cfg.dSub1 + 330) ∧
      y.regs cfgBase = cfg0 ∧ y.regs outFrame = out0 ∧
      Block.HoldsList out0 [r.first, r.count, r.baseL, r.lenL, r.baseG, r.lenG, r.qOff, r.qLen]
        y.mem ∧
      ∀ a, a < out0 ∨ out0 + 8 ≤ a → y.mem a = x.mem a := by
  intro r
  have hFit24 : Fits w 24 := by fits [hFit.fitCfg, hFit.fitOut]
  obtain ⟨hFCfg, hFOut, hFBase, hFLit, hFArgTab, hFGateTab, hFPow, hFArgSums, hFGateSums, hFQ⟩ :=
    hFit
  have hIn : Inputs cfg0 out0 cfg argTbl gateTbl x.mem :=
    ⟨hCfgMem, hArgMem, hGateMem, hDisjCfg, hDisjArg, hDisjGate⟩
  apply WP.exists_execWithin
  unfold code
  wram_call (stepFirstCount_exec (cfg := cfg) ..) [hCfg, hOut, hEll, hCfgMem, hFCfg, hFOut, hFBase]
    with y1 ⟨hC1, hO1, hF1, hN1, hm0, hm1, hFr1⟩
  set first := min cfg.mLit (ℓ * cfg.twoLow - cfg.pad)
  set count := min cfg.mLit (ℓ * cfg.twoLow + cfg.twoLow - cfg.pad) - first
  have hLe : first + count ≤ cfg.mLit := by omega
  have hV := vertBound_le_self cfg.litBase cfg.nVal cfg.headLen first
  have hIn1 := hIn.frame fun a ha => hFr1 a (by omega) (by omega)
  wram_exec [linkPrep, hF1, hN1]
  wram_call satSub_exec
  wram_exec
  wram_call (slice_exec (cfg := cfg) (tblPtr := cfg.argTblPtr) (off := cfg.kOff) (tbl := argTbl)
      11 16 2 2 (by decide) (by decide) (by decide) (by decide) ..)
    [hC1, hO1, hIn1.header, cfg_get hIn1.header 11, cfg_get hIn1.header 16, hTwoPow, hArgLen,
      hIn1.args, hDisjCfg, hDisjArg, hFArgTab, hFArgSums]
    with y2 ⟨hC2, hO2, hF2, hN2, -, hL, hFr2⟩
  have hIn2 := hIn1.frame fun a ha => hFr2 a (by omega)
  wram_call (stepGLo_exec (first := first) ..) [hC2, hF2, hF1, hIn2.header, hNPos, hFCfg, hFitN]
    with y3 ⟨hm3, hC3, hO3, hF3, hN3, hE3⟩
  wram_exec [gatePrep, hN3, hN2, hN1, hE3]
  wram_call (slice_exec (cfg := cfg) (tblPtr := cfg.gateTblPtr) (off := cfg.gOff) (tbl := gateTbl)
      10 15 1 4 (by decide) (by decide) (by decide) (by decide) ..)
    [hC3, hO3, hO2, hO1, hE3, hm3 ▸ hIn2.header, cfg_get (hm3 ▸ hIn2.header) 10,
      cfg_get (hm3 ▸ hIn2.header) 15, hTwoPow, hGateLen, hm3 ▸ hIn2.gates, hDisjCfg, hDisjGate,
      hFGateTab, hFGateSums]
    with y4 ⟨hC4, hO4, hF4, hN4, -, hG, hFr4⟩
  wram_call (stepQueryRange_exec (first := first) (count := count) ..)
    [hC4, hO4, hO3, hO2, hO1, hF4, hF3, hN4, hN3, hN2, hN1,
      (hIn2.frame fun a ha => (hFr4 a (by omega)).trans (congrFun hm3 a)).header, hFCfg, hFOut, hFQ]
    with y5 ⟨hC5, hO5, hq6, hq7, hFr5⟩
  have k4 (a) (h : a < out0 + 6 ∨ out0 + 8 ≤ a) : y5.mem a = y4.mem a :=
    hFr5 a (by omega) (by omega)
  have k2 (a) (h : a < out0 + 4 ∨ out0 + 8 ≤ a) : y5.mem a = y2.mem a :=
    (k4 a (by omega)).trans ((hFr4 a (by omega)).trans (congrFun hm3 a))
  have k1 (a) (h : a < out0 + 2 ∨ out0 + 8 ≤ a) : y5.mem a = y1.mem a :=
    (k2 a (by omega)).trans (hFr2 a (by omega))
  simp only [Block.holdsList_cons_iff, Block.holdsList_nil, and_true, Nat.add_assoc,
    Nat.reduceAdd] at hL hG ⊢
  exact ⟨by omega, hC5, hO5, ⟨(k1 _ (by omega)).trans hm0, (k1 _ (by omega)).trans hm1,
    (k2 _ (by omega)).trans hL.1, (k2 _ (by omega)).trans hL.2, (k4 _ (by omega)).trans hG.1,
    (k4 _ (by omega)).trans hG.2, hq6, hq7⟩, fun a ha => (k1 a (by omega)).trans
      (hFr1 a (by omega) (by omega))⟩

end ComputeWindowRanges

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
