/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeWindowWriter
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Computability.WordRAM.CopyDelimitedBits
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.WriteDelimitedLowBits
import CslibFrontier.Tactic.Fits

/-!
# Writing the lane data of a local job

A local job of the local verifier is split into data shared by its base and data that depends on
its lane. The lane data `LocalJobLane` holds the shift of the lane, a run of zeros followed by the
bits of the lane index, and one optional window record `FreeWindowParams` for each seed of the
base. Its encoding `eLocalJobLane` is the delimited shift followed by one entry per seed: `[false]`
for a seed without a window, and `[true, true]` followed by the delimited record otherwise.

`WriteLocalJobLane.code` writes these bits on the word RAM. It writes the shift with
`WriteDelimitedLowBits`, then reads the seed table row by row. A seed with a positive cursor gets
the entry `[false]`. For a seed with cursor zero the program writes the tag `1` into a window
buffer, runs `WriteFreeWindow.code` for the lane of the seed into the cells after it, and copies
the tag and the record from the buffer with `CopyDelimitedBits`, which delimits them into
`[true, true]` followed by the delimited record.

## Main definitions

* `LocalJobLane`: the lane data of a local job, and `eLocalJobLane` its encoding.
* `WriteLocalJobLane.code`: write `eLocalJobLane` of a lane at the output cursor, in
  `WriteLocalJobLane.ticks` steps, with `WriteLocalJobLane.seedTicks` steps for each seed.
* `WriteLocalJobLane.SeedSpec`: what the program reads for one seed, with
  `WriteLocalJobLane.WindowSpec` for a seed with a window and `WriteLocalJobLane.Source` for a
  block it reads.

## Main results

* `eLocalJobLane_eq`: the encoding is the delimited shift followed by the entries of the seeds.
* `WriteLocalJobLane.exec`: the program writes `eLocalJobLane` of the lane at the output cursor in
  `WriteLocalJobLane.ticks` steps, advances the cursor past it and keeps the memory below the
  range frame and above the output.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Cslib.WordRAM Cslib.Encoding Turing.MultiTapeTM

/-- The data of a local job that depends on its lane. -/
structure LocalJobLane where
  /-- The shift of the lane: leading zeros, then the bits of the lane index. -/
  shift : List Bool
  /-- One optional window record for each seed of the job's base. -/
  windowParams : List (Option FreeWindowParams)

/-- Encoding of `LocalJobLane`, with the window records encoded by `eFreeWindowParamsBin`. -/
enc_structure eLocalJobLane : LocalJobLane where
  shift : encBits, windowParams : (encList (encSilentOption eFreeWindowParamsBin))

/-- `eLocalJobLane` is the delimited shift followed by one entry per seed: `[false]` for a seed
without a window and `[true, true]` followed by the delimited record for a seed with one. -/
theorem eLocalJobLane_eq (lane : LocalJobLane) :
    eLocalJobLane lane =
      delimit lane.shift ++
        (lane.windowParams.flatMap fun ow =>
          match ow with
          | none => [false]
          | some win => [true, true] ++ delimit (eFreeWindowParamsBin win)) := by
  rcases lane with ⟨sh, wps⟩
  change delimit sh ++ encList (encSilentOption eFreeWindowParamsBin) wps = _
  refine congrArg (delimit sh ++ ·) ?_
  induction wps with
  | nil => rfl
  | cons ow rest ih => cases ow <;> simp [encList_cons, ih]

namespace WriteLocalJobLane

/-! The caller's arguments are in registers `0` to `9`, which the callees keep. Register `10`
holds zero, and `11` to `14` are scratch. The callees run in registers `11` to `33`, so the
output cursor and the value base of `WriteFreeWindow.code` are registers `32` and `33`. -/

/-- Address of the `WindowConfig` header. -/
abbrev winCfgBase : Fin 34 := 0
/-- Address of the eight-word range frame, where the region the program writes starts. -/
abbrev outFrame : Fin 34 := 1
/-- Base of the advice values: the values of a slice starting at `b` are at `inputBase + b`. -/
abbrev inputBase : Fin 34 := 2
/-- Address of the next row of the seed table. -/
abbrev seedTblPtr : Fin 34 := 3
/-- Number of seeds still to read. -/
abbrev seedRem : Fin 34 := 4
/-- The lane index. -/
abbrev sVal : Fin 34 := 5
/-- Number of leading zeros of the shift. -/
abbrev prefZeros : Fin 34 := 6
/-- Number of bits of the lane index. -/
abbrev rVal : Fin 34 := 7
/-- Address of the window buffer. -/
abbrev winBuf : Fin 34 := 8
/-- Output cursor. -/
abbrev dst : Fin 34 := 9
private abbrev zero : Fin 34 := 10
private abbrev s0 : Fin 34 := 11
private abbrev s1 : Fin 34 := 12
private abbrev s2 : Fin 34 := 13
private abbrev s3 : Fin 34 := 14
private abbrev wDst : Fin 34 := 32
private abbrev wInp : Fin 34 := 33

/-- The callees run in registers `11` to `33`. -/
private abbrev bank {k : ℕ} (h : k ≤ 23) (i : Fin k) : Fin 34 := Fin.natAdd 11 (Fin.castLE h i)

private theorem bank_injective {k : ℕ} (h : k ≤ 23) : Function.Injective (bank h) :=
  fun _ _ e => Fin.castLE_injective h (Fin.natAdd_injective 23 11 e)

/-- Write the delimited shift: `prefZeros` zeros, then the low `rVal` bits of `sVal`. -/
private def stepShift : Code .exact 34 :=
  .seq (ram_exact[zero ← #0; s0 ← prefZeros; s1 ← rVal; s2 ← sVal; s3 ← dst]) <|
    .seq (WriteDelimitedLowBits.code.rename (bank (by decide))) ram_exact[dst ← s3]

/-- Read the cursor and the lane base of the next seed into `s0` and `s2`. -/
private def stepLoadSeed : Code .exact 34 :=
  ram_exact[s0 ← *seedTblPtr; s1 ← #1; seedTblPtr ← seedTblPtr + s1;
    s2 ← *seedTblPtr; seedTblPtr ← seedTblPtr + s1; seedRem ← seedRem - s1]

/-- The entry of a seed without a window. -/
private def branchNone : Code .exact 34 :=
  ram_exact[*dst ← zero; dst ← dst + s1]

/-- Write the tag `1` at the window buffer, then set up `WriteFreeWindow` for the lane
`laneBase ^^^ (sVal <<< prefZeros)` with the cell after the tag as its output. -/
private def branchSomePrep : Code .exact 34 :=
  ram_exact[s3 ← sVal <<< prefZeros; s2 ← s2 ^^^ s3; s0 ← winCfgBase; *winBuf ← s1;
    wDst ← winBuf + s1; s1 ← outFrame; wInp ← inputBase]

/-- Copy the tag and the record from the window buffer to the output, delimited. -/
private def branchSomeFinish : Code .exact 34 :=
  .seq (ram_exact[s0 ← winBuf; s1 ← dst; s2 ← wDst - s0]) <|
    .seq (CopyDelimitedBits.code.rename (bank (by decide))) ram_exact[dst ← s1]

/-- The entry of a seed with a window. -/
private def branchSome : Code .exact 34 :=
  .seq branchSomePrep
    (.seq (WriteFreeWindow.code.rename (bank (by decide))) branchSomeFinish)

/-- One seed: read its row from the seed table, then write its entry at `dst`. -/
private def seedCode : Code .exact 34 :=
  .seq stepLoadSeed (.branch (.lt zero s0) branchNone branchSome)

/-- The callees write only registers `11` to `33`. -/
private theorem bank_preserves {k : ℕ} (h : k ≤ 23) (c : Code .exact k) (i : Fin 34)
    (hi : i.val < 11) : (c.rename (bank h)).Preserves i :=
  c.preserves_rename_of_offset _ (fun _ => rfl) i (.inl hi)

private theorem branchSome_preserves (i : Fin 34) (hi : i.val < 11) (h9 : i.val ≠ 9) :
    branchSome.Preserves i := by
  refine ⟨?_, bank_preserves _ _ i hi, ?_, bank_preserves _ _ i hi, ?_⟩ <;> revert i <;> decide

private theorem seedCode_preserves (i : Fin 34) (hi : i.val < 11) (h3 : i.val ≠ 3)
    (h4 : i.val ≠ 4) (h9 : i.val ≠ 9) : seedCode.Preserves i :=
  ⟨by revert i; decide, by revert i; decide, branchSome_preserves i hi h9⟩

/-- Write `eLocalJobLane` of a lane at `dst` and advance `dst` past it: the delimited shift, then
the entry of each of the `seedRem` seeds in the table at `seedTblPtr`, whose rows are a cursor and
a lane base. -/
def code : Code .exact 34 :=
  .seq stepShift (.loop (.lt zero seedRem) seedCode)

/-- Steps of `code` for the entry of one seed, for `dSub1` table rows and a shared prefix of
`prefLen` bits. -/
@[expose] def seedTicks (dSub1 prefLen : ℕ) : Option FreeWindowParams → ℕ
  | none => 11
  | some win =>
      WriteFreeWindow.ticks dSub1 prefLen win + 9 * (eFreeWindowParamsBin win).length + 36

/-- Steps of `code` for a shift of `pref` zeros and `r` bits and seeds with windows `wps`. -/
@[expose] def ticks (pref r dSub1 prefLen : ℕ) (wps : List (Option FreeWindowParams)) : ℕ :=
  7 * pref + 9 * r + (wps.map (seedTicks dSub1 prefLen)).sum + 16

/-- A block that `code` reads: `xs` is stored at `a`, outside the region `[out0, top)` that the
program writes, and its end fits a word. The region is one interval `[out0, top)` covering the
range frame, the window buffer and the output, so the block survives every seed's writes;
`WriteFreeWindow.Source` excludes only the frame and one call's buffer, and `Source.toWrite` turns
this structure into it for one call. -/
structure Source (w out0 top a : ℕ) (xs : List ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The block holds `xs`. -/
  holds : Block.HoldsList a xs mem
  /-- The block lies outside `[out0, top)`. -/
  apart : a + xs.length ≤ out0 ∨ top ≤ a
  /-- The end of the block fits a word. -/
  fits : Fits w (a + xs.length)

/-- What `code` reads to write the record `win` of lane `ℓ`: the premises of
`WriteFreeWindow.exec`, with the header, the tables, the shared prefix, the advice values and the
query words outside the region `[out0, top)` that the program writes. -/
structure WindowSpec (w cfg0 out0 inp0 top ℓ : ℕ) (cfg : WindowConfig)
    (argTbl gateTbl : List (ℕ × ℕ)) (prefBits : List Bool) (win : FreeWindowParams)
    (mem : ℕ → ℕ) : Prop where
  /-- The header holds `cfg`. -/
  header : Block.HoldsList cfg0 cfg.toList mem
  /-- The header lies outside `[out0, top)`. -/
  headerApart : cfg0 + 20 ≤ out0 ∨ top ≤ cfg0
  /-- The table of link subtree widths. -/
  argTable : Block.HoldsList cfg.argTblPtr (Block.pairWords argTbl) mem
  /-- The link table lies outside `[out0, top)`. -/
  argApart : cfg.argTblPtr + 2 * argTbl.length ≤ out0 ∨ top ≤ cfg.argTblPtr
  /-- The table of gate subtree widths. -/
  gateTable : Block.HoldsList cfg.gateTblPtr (Block.pairWords gateTbl) mem
  /-- The gate table lies outside `[out0, top)`. -/
  gateApart : cfg.gateTblPtr + 2 * gateTbl.length ≤ out0 ∨ top ≤ cfg.gateTblPtr
  /-- The header holds the power `2 ^ dSub1`. -/
  twoPow : cfg.twoPowDSub1 = 2 ^ cfg.dSub1
  /-- The literal rows are not empty. -/
  nPos : 0 < cfg.nVal
  /-- The link table has `dSub1` rows. -/
  argLen : argTbl.length = cfg.dSub1
  /-- The gate table has `dSub1` rows. -/
  gateLen : gateTbl.length = cfg.dSub1
  /-- The shared prefix is the encoding of the shared fields of `win`. -/
  prefEq : prefBits = freeWindowConstPrefix win.w win.n win.t win.pc win.origStartRow
    win.adviceLen win.R win.sz win.wc
  /-- The header holds the length of the shared prefix. -/
  prefLen : cfg.winConstLen = prefBits.length
  /-- The lane fields of `win` match the range words of lane `ℓ`. -/
  ranges : win.HasRanges (cfg.ranges argTbl gateTbl ℓ)
  /-- The shared prefix, at the address in the header. -/
  prefBlock : Source w out0 top cfg.winConstPtr (prefBits.map Bool.toNat) mem
  /-- The advice values of the links. -/
  valsL : Source w out0 top (inp0 + (cfg.ranges argTbl gateTbl ℓ).baseL) win.valsL mem
  /-- The advice values of the gates. -/
  valsG : Source w out0 top (inp0 + (cfg.ranges argTbl gateTbl ℓ).baseG) win.valsG mem
  /-- The query words of the window. -/
  query : Source w out0 top (cfg.mBase + (cfg.ranges argTbl gateTbl ℓ).qOff) win.querySlice mem
  /-- The word-size bounds of `ComputeWindowRanges.exec`. -/
  fitRanges : ComputeWindowRanges.FitsSpec w cfg0 out0 ℓ cfg argTbl gateTbl
  /-- The block size of the literal rows fits a word. -/
  fitN : Fits w (cfg.nVal / 24)
  /-- Half of each advice value and query word fits a word. -/
  half : ∀ v ∈ win.valsL ++ win.valsG ++ win.querySlice, Fits w (v / 2)

/-- What `code` reads for the seed `(cursor, laneBase)` with window `ow`, where `shift` is the
lane index shifted past the leading zeros: no window when the cursor is positive, and when it is
zero, a window `win` of the lane `laneBase ^^^ shift`, which fits a word with `shift`. -/
inductive SeedSpec (w cfg0 out0 inp0 top shift : ℕ) (cfg : WindowConfig)
    (argTbl gateTbl : List (ℕ × ℕ)) (prefBits : List Bool) (mem : ℕ → ℕ)
    (cursor laneBase : ℕ) : Option FreeWindowParams → Prop where
  /-- A seed with a positive cursor has no window. -/
  | mkNone (hCur : 0 < cursor) :
      SeedSpec w cfg0 out0 inp0 top shift cfg argTbl gateTbl prefBits mem cursor laneBase none
  /-- A seed with cursor zero has the window `win` of the lane `laneBase ^^^ shift`. -/
  | mkSome (win : FreeWindowParams) (hCur : cursor = 0) (hShift : Fits w shift)
      (hLane : Fits w (laneBase ^^^ shift))
      (hWin : WindowSpec w cfg0 out0 inp0 top (laneBase ^^^ shift) cfg argTbl gateTbl prefBits
        win mem) :
      SeedSpec w cfg0 out0 inp0 top shift cfg argTbl gateTbl prefBits mem cursor laneBase
        (some win)

/-- The entry of one seed in `eLocalJobLane`: `[false]` without a window, and the delimited tag
`true` and record with one. -/
private def seedEntry (ow : Option FreeWindowParams) : List Bool :=
  delimit (encSilentOption eFreeWindowParamsBin ow)

private theorem eLocalJobLane_eq_seedEntry (lane : LocalJobLane) :
    eLocalJobLane lane = delimit lane.shift ++ lane.windowParams.flatMap seedEntry :=
  rfl

/-- A block outside `[out0, top)` keeps its contents in memory that agrees outside it. -/
private theorem holds_of_agree {out0 top a : ℕ} {xs : List ℕ} {mem mem' : ℕ → ℕ}
    (h : Block.HoldsList a xs mem) (apart : a + xs.length ≤ out0 ∨ top ≤ a)
    (agree : ∀ c, c < out0 ∨ top ≤ c → mem' c = mem c) : Block.HoldsList a xs mem' :=
  h.frame fun c h1 h2 => agree c (by omega)

/-- A block that `code` reads is a block that `WriteFreeWindow.code` reads, with the window
buffer `[b, b + len)` inside `[out0 + 8, top)`. -/
private theorem Source.toWrite {w out0 top a b len : ℕ} {xs : List ℕ} {mem mem' : ℕ → ℕ}
    (h : Source w out0 top a xs mem) (hb : out0 + 8 ≤ b) (hl : b + len ≤ top)
    (agree : ∀ c, c < out0 ∨ top ≤ c → mem' c = mem c) :
    WriteFreeWindow.Source w out0 b len a xs mem' where
  holds := holds_of_agree h.holds h.apart agree
  apart := by rcases h.apart with e | e <;> omega
  fits := h.fits
  apartFrame := by rcases h.apart with e | e <;> omega

/-- `seedCode` reads the row `(cursor, laneBase)` at `tCur`, writes the entry of the window `ow`
at `dCur` and advances the table pointer, the seed counter and `dst`. A window is written by
`WriteFreeWindow.code` after the tag `1` at the window buffer, and the tag and the record are copied
to the output, delimited. It changes no memory cell below `out0`, and none at or past `dst0` except
the entry; the range frame and the window buffer may change. `SeedSpec` relates the row to `ow` for
memory that agrees with the current memory outside `[out0, top)`. When `ow` is a window, the tag
and the record fit in the window buffer between the frame and `dst0`. The entry starts at or above
`dst0` and ends by `top`, and `top`, `tCur + 2` and `remN` fit a word. -/
private theorem seedCode_exec {w cfg0 out0 inp0 top tCur remN sNum pref winBuf0 dst0 dCur cursor
      laneBase : ℕ} {cfg : WindowConfig} {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool}
    {ow : Option FreeWindowParams} {mem : ℕ → ℕ} (z : Data 34)
    (hCfg : z.regs winCfgBase = cfg0) (hOut : z.regs outFrame = out0)
    (hInp : z.regs inputBase = inp0) (hTbl : z.regs seedTblPtr = tCur)
    (hRem : z.regs seedRem = remN + 1) (hS : z.regs sVal = sNum)
    (hPref : z.regs prefZeros = pref) (hWBuf : z.regs winBuf = winBuf0)
    (hDst : z.regs dst = dCur) (hZ : z.regs zero = 0)
    (hCur : z.mem tCur = cursor) (hBase : z.mem (tCur + 1) = laneBase)
    (hSpec : SeedSpec w cfg0 out0 inp0 top (sNum <<< pref) cfg argTbl gateTbl prefBits mem cursor
      laneBase ow)
    (agree : ∀ c, c < out0 ∨ top ≤ c → z.mem c = mem c)
    (hBuf : ∀ win, ow = some win →
      out0 + 8 ≤ winBuf0 ∧ winBuf0 + 1 + (eFreeWindowParamsBin win).length ≤ dst0)
    (hDC : dst0 ≤ dCur) (hTop : dCur + (seedEntry ow).length ≤ top)
    (room : Fits w top) (hFitT : Fits w (tCur + 2)) (hFitRem : Fits w remN) :
    ∃ y, ExecWithin w seedCode z y (seedTicks cfg.dSub1 prefBits.length ow - 2) ∧
      2 ≤ seedTicks cfg.dSub1 prefBits.length ow ∧
      y.regs seedTblPtr = tCur + 2 ∧ y.regs seedRem = remN ∧
      y.regs dst = dCur + (seedEntry ow).length ∧
      Block.HoldsList dCur ((seedEntry ow).map Bool.toNat) y.mem ∧
      ∀ a, a < out0 ∨ dst0 ≤ a → a < dCur ∨ dCur + (seedEntry ow).length ≤ a →
        y.mem a = z.mem a := by
  cases hSpec with
  | mkNone hPos =>
    simp only [seedEntry, encSilentOption_none, delimit_nil, List.length_singleton, seedTicks]
      at hTop ⊢
    wram_exec [seedCode, stepLoadSeed, branchNone, hTbl, hRem, hCur, hBase, hZ, hDst, hPos]
    wram_simp
    refine ⟨Block.holdsList_cons_iff.mpr ⟨by simp, Block.holdsList_nil _ _⟩, fun a _ h => ?_⟩
    wram_simp [Function.update_of_ne (show a ≠ dCur by omega)]
  | mkSome win hZero hShift hLane hWin =>
    subst hZero
    obtain ⟨hBuf, hCap⟩ := hBuf win rfl
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hPE, _, _, _, _, _, _, _, _, _⟩ := hWin
    have hPL : prefBits.length ≤ (eFreeWindowParamsBin win).length := by
      simp [hPE, eFreeWindowParamsBin_eq win]
    have agree1 (c) (h : c < out0 ∨ top ≤ c) : Function.update z.mem winBuf0 1 c = mem c :=
      (Function.update_of_ne (by omega) _ _).trans (agree c h)
    simp only [seedEntry, encSilentOption_some, length_delimit, List.length_cons, seedTicks]
      at hTop ⊢
    wram_exec [seedCode, stepLoadSeed, branchSome, branchSomePrep, branchSomeFinish, hTbl, hRem,
      hCur, hBase, hZ, hCfg, hOut, hInp, hS, hPref, hWBuf, hDst, hShift, hLane]
    wram_call (WriteFreeWindow.exec (cfg0 := cfg0) (out0 := out0) (inp0 := inp0)
        (dst0 := winBuf0 + 1) (ℓ := laneBase ^^^ (sNum <<< pref)) (cfg := cfg) (argTbl := argTbl)
        (gateTbl := gateTbl) (prefBits := prefBits) (win := win))
      renamed (bank_injective _) with y ⟨⟨hd, window, hFr⟩, regs⟩
    · have input : Block.HoldsList winBuf0 ((true :: eFreeWindowParamsBin win).map Bool.toNat)
          y.mem := Block.holdsList_cons_iff.mpr ⟨by wram_simp [hFr winBuf0 (by omega) (by omega),
            Bool.toNat_true], window⟩
      wram_exec * [branchSomeFinish, hd]
      wram_call (CopyDelimitedBits.exec (w := w) (d := dCur) (true :: eFreeWindowParamsBin win))
        renamed (bank_injective _) [input, List.length_cons]
        with v ⟨⟨hd', bits, frame⟩, regs'⟩
      have hd1 : v.regs s1 = dCur + (delimit (true :: eFreeWindowParamsBin win)).length := hd'
      wram_exec * [hd1, List.length_cons, length_delimit]
      wram_simp [regs, regs']
      refine ⟨bits, fun a h1 h3 => ?_⟩
      wram_simp [frame a (by rw [length_delimit, List.length_cons]; omega), hFr a (by omega)
        (by omega), Function.update_of_ne (show a ≠ winBuf0 by omega)]
    all_goals first
      | exact holds_of_agree ‹_› (by first | assumption | rwa [Block.pairWords_length]) agree1
      | exact Source.toWrite ‹_› (by omega) (by omega) agree1

/-- The seed loop of `code`, by induction on the seeds `(cursor, laneBase)` and their windows. -/
private theorem loop_exec {w cfg0 out0 inp0 top sNum pref winBuf0 dst0 : ℕ} {cfg : WindowConfig}
    {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool} {mem : ℕ → ℕ}
    {seeds : List (ℕ × ℕ)} {wps : List (Option FreeWindowParams)}
    (hSeeds : List.Forall₂ (fun p ow => SeedSpec w cfg0 out0 inp0 top (sNum <<< pref) cfg argTbl
      gateTbl prefBits mem p.1 p.2 ow) seeds wps)
    (hWinBuf : ∀ win, some win ∈ wps →
      out0 + 8 ≤ winBuf0 ∧ winBuf0 + 1 + (eFreeWindowParamsBin win).length ≤ dst0)
    (room : Fits w top) (hOutDst : out0 ≤ dst0) (z : Data 34) {tCur dCur : ℕ}
    (hCfg : z.regs winCfgBase = cfg0) (hOut : z.regs outFrame = out0)
    (hInp : z.regs inputBase = inp0) (hTbl : z.regs seedTblPtr = tCur)
    (hRem : z.regs seedRem = seeds.length) (hS : z.regs sVal = sNum)
    (hPref : z.regs prefZeros = pref) (hWBuf : z.regs winBuf = winBuf0)
    (hDst : z.regs dst = dCur) (hZ : z.regs zero = 0)
    (hTable : seeds ≠ [] → Source w out0 top tCur (Block.pairWords seeds) mem)
    (agree : ∀ c, c < out0 ∨ top ≤ c → z.mem c = mem c) (hDC : dst0 ≤ dCur)
    (hTop : dCur + (wps.flatMap seedEntry).length ≤ top) :
    ∃ y, ExecWithin w (.loop (.lt zero seedRem) seedCode) z y
        ((wps.map (seedTicks cfg.dSub1 prefBits.length)).sum + 2) ∧
      y.regs dst = dCur + (wps.flatMap seedEntry).length ∧
      Block.HoldsList dCur ((wps.flatMap seedEntry).map Bool.toNat) y.mem ∧
      ∀ a, a < out0 ∨ dst0 ≤ a → a < dCur ∨ dCur + (wps.flatMap seedEntry).length ≤ a →
        y.mem a = z.mem a := by
  induction hSeeds generalizing z tCur dCur with
  | nil =>
    exact ⟨z, .loop_exit (by simp [Cond.Holds, hZ, hRem]), by simp [hDst],
      Block.holdsList_nil _ _, fun _ _ _ => rfl⟩
  | @cons p ow seeds wps hSpec _ ih =>
    obtain ⟨hold, apart, hfit⟩ := hTable (List.cons_ne_nil _ _)
    rw [Block.pairWords_length, List.length_cons] at apart hfit
    simp only [Block.pairWords, List.flatMap_cons, List.cons_append, List.nil_append,
      Block.holdsList_cons_iff] at hold
    simp only [List.flatMap_cons, List.length_append, List.map_append, List.map_cons,
      List.sum_cons] at hTop ⊢
    refine WP.exists_execWithin (WP.loop_iter (by simp [Cond.Holds, hZ, hRem]) ?_)
    wram_call (seedCode_exec z hCfg hOut hInp hTbl hRem hS hPref hWBuf hDst hZ
      ((agree _ (by omega)).trans hold.1) ((agree _ (by omega)).trans hold.2.1) hSpec agree
      (fun win h => hWinBuf win (by simp [h])) hDC (by omega) room (by fits) (by fits))
      framed with v1 m1 ⟨hT, ht, hr, hd1, hb1, hf1⟩
    have hp (i : Fin 34) (h1 : i.val < 11) (h3 : i.val ≠ 3) (h4 : i.val ≠ 4) (h9 : i.val ≠ 9) :=
      Data.havoc_regs_of_preserves (seedCode_preserves i h1 h3 h4 h9) z v1 m1
    have hpl := Block.pairWords_length seeds
    wram_call (ih (hWinBuf := fun win h => hWinBuf win (.tail _ h))
      (z := z.havoc seedCode v1 m1) (tCur := tCur + 2) (dCur := dCur + (seedEntry ow).length)
      (hTable := fun _ => ⟨hold.2.2, by omega, by fits⟩)
      (agree := fun c h => (congrFun (Data.havoc_mem _ _ _ _) c).trans
        ((hf1 c (by omega) (by omega)).trans (agree c h))) (hTop := by omega) ..)
      framed [hp, hCfg, hOut, hInp, hS, hPref, hWBuf, hZ, ht, hr, hd1]
      with v m ⟨hd, hb, hf⟩
    refine ⟨by omega, by wram_simp [hd]; omega, ?_, fun a h1 h2 => ?_⟩
    · exact (hb1.frame fun a h1 h2 => hf a (by omega) (by simp at h2; omega)).append
        (by rw [List.length_map]; exact hb)
    · rw [hf a h1 (by omega), hf1 a h1 (by omega)]

/-- `code` writes `eLocalJobLane lane` at `dst0` in `ticks pref r cfg.dSub1 prefBits.length
lane.windowParams` steps and leaves `dst` just past it. It changes no memory cell below `out0`,
where the range frame and the region the program writes start, and none past the output. The shift
of `lane` is `pref` zeros followed by the low `r` bits of `v`, least significant first; `sVal` holds
`v` (the lane index) and `rVal` holds `r`. When there are seeds, the seed table at `tbl0` lies
outside the region from `out0` to the end of the output and its end fits a word, and `SeedSpec`
relates its rows `(cursor, laneBase)` to the windows of `lane` for that region. The output starts at
or above `out0`, and the tag and the record of each window of `lane` fit in the window buffer at
`winBuf0`, between the range frame and the output. Half the lane index fits a word when `r` is
positive, and so does the end of the output. -/
theorem exec {w cfg0 out0 inp0 tbl0 pref r winBuf0 dst0 : ℕ} {cfg : WindowConfig}
    {argTbl gateTbl : List (ℕ × ℕ)} {prefBits : List Bool} {v : ℕ}
    {seeds : List (ℕ × ℕ)} {lane : LocalJobLane} (x : Data 34)
    (hShift : lane.shift = List.replicate pref false ++ BitString.lowBits r v)
    (hCfg : x.regs winCfgBase = cfg0) (hOut : x.regs outFrame = out0)
    (hInp : x.regs inputBase = inp0) (hTbl : x.regs seedTblPtr = tbl0)
    (hRem : x.regs seedRem = seeds.length) (hS : x.regs sVal = v)
    (hPref : x.regs prefZeros = pref) (hR : x.regs rVal = r)
    (hWBuf : x.regs winBuf = winBuf0) (hDst : x.regs dst = dst0)
    (hTable : seeds ≠ [] →
      Source w out0 (dst0 + (eLocalJobLane lane).length) tbl0 (Block.pairWords seeds) x.mem)
    (hSeeds : List.Forall₂ (fun p ow => SeedSpec w cfg0 out0 inp0
      (dst0 + (eLocalJobLane lane).length) (v <<< pref) cfg argTbl gateTbl prefBits x.mem p.1 p.2
      ow) seeds lane.windowParams)
    (hWinBuf : ∀ win, some win ∈ lane.windowParams →
      out0 + 8 ≤ winBuf0 ∧ winBuf0 + 1 + (eFreeWindowParamsBin win).length ≤ dst0)
    (hOutDst : out0 ≤ dst0) (half : 0 < r → Fits w (v / 2))
    (room : Fits w (dst0 + (eLocalJobLane lane).length)) :
    ∃ y, ExecWithin w code x y (ticks pref r cfg.dSub1 prefBits.length lane.windowParams) ∧
      y.regs dst = dst0 + (eLocalJobLane lane).length ∧
      Block.HoldsList dst0 ((eLocalJobLane lane).map Bool.toNat) y.mem ∧
      ∀ a, a < out0 ∨ dst0 + (eLocalJobLane lane).length ≤ a → y.mem a = x.mem a := by
  have hE := eLocalJobLane_eq_seedEntry lane
  rw [hShift] at hE
  have hL := congrArg List.length hE
  have hk : (delimit (List.replicate pref false ++ BitString.lowBits r v)).length =
      2 * (pref + r) + 1 := by simp [length_delimit]
  rw [List.length_append] at hL
  wram_exec [code, stepShift, hPref, hR, hS, hDst]
  wram_call (WriteDelimitedLowBits.exec pref r v) renamed
    (bank_injective _) [half, (by fits : Fits w (dst0 + (2 * (pref + r) + 1)))]
    with y ⟨⟨hd, bits, frame⟩, regs⟩
  have hd3 : y.regs s3 =
      dst0 + (delimit (List.replicate pref false ++ BitString.lowBits r v)).length := hd
  wram_exec [hd3]
  wram_call (loop_exec hSeeds hWinBuf room hOutDst (tCur := tbl0)
      (dCur := dst0 + (delimit (List.replicate pref false ++ BitString.lowBits r v)).length)
      (hTable := hTable) (hTop := by omega)
      (agree := fun c h => by wram_simp [frame c (by omega)]) ..)
    framed [regs, hCfg, hOut, hInp, hTbl, hRem, hS, hPref, hWBuf, hDst, hd3]
    with vr m ⟨hd', hb, hf⟩
  simp only [hE, List.length_append, List.map_append]
  refine ⟨by simp only [ticks]; omega, by wram_simp [hd']; omega, ?_, fun a h => ?_⟩
  · exact (bits.frame fun a h1 h2 => by wram_simp [hf a (by omega) (by simp at h2; omega)]).append
      (by rw [List.length_map]; exact hb)
  · exact (hf a (by omega) (by omega)).trans (by wram_simp [frame a (by omega)])

end WriteLocalJobLane

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob
