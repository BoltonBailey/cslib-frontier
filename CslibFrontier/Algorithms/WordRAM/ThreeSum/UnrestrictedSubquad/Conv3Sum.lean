/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.ThreeSum.Convolution
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.BaseCaseBSearch
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.CoordSort
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Preliminaries
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Primitives
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.SlabLoop
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.ZeroTriangle
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
public import CslibFrontier.Computability.WordRAM.Time
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import CslibFrontier.Computability.WordRAM.Compile
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.NatSqrt
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Deterministic Subquadratic Unrestricted-Universe Convolution-3SUM on the Word RAM

This module reduces signed integer one-array Convolution-3SUM on length `N` to
`2 * (⌊√N⌋ + 1)` instances of `t × t` unrestricted Zero-Weight Triangle (`t = ⌊√N⌋ + 1`),
dispatched in-place to `chanDomZeroTriangleSub` via register renaming (`Fin 44 ↪ Fin 52`).
The reduction admits arbitrary integer inputs by choosing a sufficiently large `W`. At fixed
width it requires `W ≥ max 8 (6 * ⌈log₂(N + 2)⌉)` and every magnitude below `2 ^ (W - 6)`
(`conv3SumAdmissible`), leaving room for shifted matrix entries up to `2 * max |input[i]| + 1`.
The program uses no word-width reads and runs in `O(n^2 (log log n)^2 / log n) = o(n^2)`
instructions.

## Main definitions

* `unrestrictedConv3SumSteps`: exact non-asymptotic step bound for `unrestrictedConv3SumProgram`.
* `unrestrictedConv3SumProgram`: compiled flat `Program .standard 52` for unrestricted
  Convolution-3SUM.

## Main results

* `not_readsWidth_unrestrictedConv3SumProgram`, `isRandFree_unrestrictedConv3SumProgram`:
  width-independence and determinism of `unrestrictedConv3SumProgram`.
* `unrestrictedConv3SumProgram_decidesInTime`: non-asymptotic `DecidesInTime` certificate.
* `unrestrictedConv3SumSteps_le_div_log`: asymptotic `O(n^2 (log log n)^2 / log n)` bound.
* `tendsto_unrestrictedConv3SumSteps_div_sq_zero`: subquadratic limit `o(n^2)`.
* `uniformDecidableInO_unrestrictedConv3Sum`: uniform subquadratic `UniformDecidableInO` theorem.

## Implementation notes

The outer 52-register file embeds the 44-register Zero-Weight Triangle engine in registers `0..43`
via `Conv3Reg.chanMap`, keeping outer reduction state in registers `44..51`. Named register and
loop-invariant structures (`ConvFillOuterInv`, `ConvFillInnerInv`, `ConvABRegs`, `ConvBCACRegs`,
`ConvBaseRegs`, `ConvOuterLoopInv`) keep all 2D matrix-population and outer-loop proofs free of
nested tuple projections.

## References

* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
* [V. Vassilevska Williams and R. Williams, *Finding, Minimizing, and Counting Weighted
  Subgraphs*][VassilevskaWilliamsWilliams2013]
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM
open ChanDomReg

/-! ## Register File (`Fin 52`) and Program Definitions -/

namespace Conv3Reg
private abbrev chanMap (i : Fin 44) : Fin 52 := ⟨i.val, by omega⟩
private abbrev sqrtMap (i : Fin 6) : Fin 52 := ⟨i.val + 26, by omega⟩
private abbrev cN : Fin 52 := 44
private abbrev cT : Fin 52 := 45
private abbrev cTwoT : Fin 52 := 46
private abbrev cS : Fin 52 := 47
private abbrev cFillEnc : Fin 52 := 48
private abbrev cM2 : Fin 52 := 49
private abbrev cAns : Fin 52 := 50
private abbrev cOne : Fin 52 := 51
private abbrev cZAns : Fin 52 := chanMap zAns
private abbrev cR0 : Fin 52 := 26
private abbrev cR1 : Fin 52 := 27
private abbrev cR2 : Fin 52 := 28
private abbrev cR3 : Fin 52 := 29
private abbrev cR4 : Fin 52 := 30
private abbrev cR5 : Fin 52 := 31
private abbrev cR6 : Fin 52 := 32
private abbrev cR7 : Fin 52 := 33
private abbrev cR8 : Fin 52 := 34
private abbrev cR9 : Fin 52 := 35
private abbrev cR10 : Fin 52 := 36
end Conv3Reg

open Conv3Reg

private theorem chanMap_injective : Function.Injective chanMap := fun _ _ h =>
  Fin.ext (by
    simp only [chanMap, Fin.mk.injEq] at h
    exact h)

private theorem sqrtMap_injective : Function.Injective sqrtMap := fun _ _ h =>
  Fin.ext (by
    simp only [sqrtMap, Fin.mk.injEq] at h
    omega)

private theorem ne_of_ge_44_lt {r s : Fin 52} (hr : 44 ≤ r.val) (hs : s.val < 44) : r ≠ s :=
  fun e => by
    have := congrArg Fin.val e
    omega

private theorem signed_encode_neg (z : ℤ) :
    Signed.encode (-z) = if Signed.encode z = 0 then 0 else
      if Signed.encode z % 2 = 0 then Signed.encode z + 1 else Signed.encode z - 1 := by
  unfold Signed.encode
  by_cases hz0 : z = 0
  · subst hz0
    simp
  · by_cases hneg : z < 0
    · have hpos : ¬(-z < 0) := by omega
      have hna : (-z).natAbs = z.natAbs := Int.natAbs_neg z
      have hnz : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
      have hne0 : 2 * z.natAbs + 1 ≠ 0 := by omega
      have hmod : (2 * z.natAbs + 1) % 2 ≠ 0 := by omega
      simp only [hneg, hpos, hna, ↓reduceIte, hne0, hmod]
      omega
    · have hpos : -z < 0 := by omega
      have hna : (-z).natAbs = z.natAbs := Int.natAbs_neg z
      have hnz : 0 < z.natAbs := Int.natAbs_pos.mpr hz0
      have hne0 : 2 * z.natAbs ≠ 0 := by omega
      have hmod : 2 * z.natAbs % 2 = 0 := by omega
      simp only [hneg, hpos, hna, Nat.add_zero, ↓reduceIte, hne0, hmod]

private def convFill2DLoop (cell : Code .standard 52) : Code .standard 52 := ram[
  cR0 ← #0;
  while cR0 < cT do [
    cR1 ← #0;
    while cR1 < cT do [
      ⟪cell⟫;
      cR1 ← cR1 + cOne ];
    cR0 ← cR0 + cOne ] ]

private def convABCellCode : Code .standard 52 := ram[
  cR2 ← cR0 * cT; cR2 ← cR2 + cR1;
  if cR2 < cN then [ cR3 ← cR2 + cOne; cR4 ← *cR3 ] else [ cR4 ← cFillEnc ];
  cR5 ← cR9 + cR2; *cR5 ← cR4 ]

private def convBCCellCode : Code .standard 52 := ram[
  cR2 ← cR1 * cT; cR2 ← cR2 + cS;
  if cR2 < cR0 then [ cR4 ← cFillEnc ] else [
    cR3 ← cR2 - cR0;
    if cR3 < cN then [ cR3 ← cR3 + cOne; cR4 ← *cR3 ] else [ cR4 ← cFillEnc ] ];
  cR5 ← cR0 * cT; cR5 ← cR5 + cR1; cR5 ← cR9 + cR5; *cR5 ← cR4 ]

private def convACCellCode : Code .standard 52 := ram[
  cR2 ← cR0 + cR1; cR2 ← cR2 * cT; cR2 ← cR2 + cS;
  if cR2 < cN then [
    cR3 ← cR2 + cOne; cR4 ← *cR3;
    if cR4 = cR8 then [ cR4 ← cR4 ] else [
      cR7 ← cR4 % cR10;
      if cR7 = cR8 then [ cR4 ← cR4 + cOne ] else [ cR4 ← cR4 - cOne ] ] ]
  else [ cR4 ← cFillEnc ];
  cR5 ← cR0 * cT; cR5 ← cR5 + cR1; cR5 ← cR9 + cR5; *cR5 ← cR4 ]

private def convBuildABCode : Code .standard 52 := ram[
  cR9 ← cN + cOne; cR9 ← cR9 + cOne;
  ⟪convFill2DLoop convABCellCode⟫ ]

private def convBuildBCACCode : Code .standard 52 := ram[
  cR8 ← #0; cR10 ← #2;
  cR6 ← cT * cT;
  cR9 ← cN + cOne; cR9 ← cR9 + cOne; cR9 ← cR9 + cR6;
  ⟪convFill2DLoop convBCCellCode⟫;
  cR9 ← cR9 + cR6;
  ⟪convFill2DLoop convACCellCode⟫ ]

private def conv3SumIterCode : Code .standard 52 := ram[
  ⟪convBuildBCACCode⟫;
  cR0 ← cT * cT;
  cR1 ← cN + cOne; cR1 ← cR1 + cOne;
  ⟪.op (.copy (chanMap zT) cT)⟫;
  ⟪.op (.copy (chanMap zBaseAB) cR1)⟫;
  cR1 ← cR1 + cR0;
  ⟪.op (.copy (chanMap zBaseBC) cR1)⟫;
  cR1 ← cR1 + cR0;
  ⟪.op (.copy (chanMap zBaseAC) cR1)⟫;
  cR1 ← cR1 + cR0;
  ⟪.op (.copy (chanMap zWork) cR1)⟫;
  ⟪.op (.copy (chanMap zM) cM2)⟫;
  ⟪.op (.const (chanMap zAns) 0)⟫;
  ⟪chanDomZeroTriangleSub.rename chanMap⟫;
  cR0 ← #1;
  if cR0 = cZAns then [ cAns ← cOne ] else [ cR0 ← cR0 ];
  cS ← cS + cOne ]

private def conv3SumInitCode : Code .standard 52 := ram[
  cR0 ← #0; cN ← *cR0; cOne ← #1; cAns ← #0;
  cR1 ← #1; cR2 ← #2;
  ⟪scanMaxMagCode cR1 cN cR3 cR4 cR5 cR2 cR6⟫;
  cM2 ← cR4 + cR4; cM2 ← cM2 + cOne;
  cFillEnc ← cM2 + cM2;
  cR0 ← cN;
  ⟪NatSqrt.program.rename sqrtMap⟫;
  cT ← cR1 + cOne;
  cTwoT ← cT + cT;
  ⟪convBuildABCode⟫ ]

private def unrestrictedConv3SumCode : Code .standard 52 := ram[
  ⟪conv3SumInitCode⟫;
  cS ← #0;
  while cS < cTwoT do [ ⟪conv3SumIterCode⟫ ] ]

/-- Exact non-asymptotic step bound for `unrestrictedConv3SumProgram` on an array of length `N`. -/
@[expose] def unrestrictedConv3SumSteps (N : ℕ) : ℕ :=
  let t := Nat.sqrt N + 1
  2 * t * (chanDomZeroTriangleSteps t + 64 * t * t + 40 * t + 60) +
    20 * t * t + 20 * N + 20 * t + 100

/-- Compiled flat `Program .standard 52` for unrestricted Convolution-3SUM. -/
def unrestrictedConv3SumProgram : Program .standard 52 :=
  unrestrictedConv3SumCode.program cAns

/-- `unrestrictedConv3SumProgram` never reads the physical word width `W`. -/
theorem not_readsWidth_unrestrictedConv3SumProgram : ¬unrestrictedConv3SumProgram.ReadsWidth :=
  Code.not_readsWidth_program (by
    have hinit : ¬conv3SumInitCode.ReadsWidth := by
      simp only [conv3SumInitCode, Code.ReadsWidth, not_readsWidth_scanMaxMagCode,
        Code.readsWidth_rename, false_or]
      decide
    have hiter : ¬conv3SumIterCode.ReadsWidth := by
      simp only [conv3SumIterCode, Code.ReadsWidth, Code.readsWidth_rename,
        not_readsWidth_chanDomZeroTriangleSub, false_or]
      decide
    simp only [unrestrictedConv3SumCode, Code.ReadsWidth, hinit, hiter, false_or]
    decide) cAns

/-- `unrestrictedConv3SumProgram` is completely deterministic (randomness-free). -/
theorem isRandFree_unrestrictedConv3SumProgram : unrestrictedConv3SumProgram.IsRandFree :=
  Code.isRandFree_program.mpr (by
    have hinit : conv3SumInitCode.IsRandFree := by
      have hsqrt : (NatSqrt.program.rename sqrtMap).IsRandFree := by decide
      have hab : convBuildABCode.IsRandFree := by decide
      simp only [conv3SumInitCode, Code.IsRandFree, isRandFree_scanMaxMagCode, hsqrt, hab,
        and_true]
    have hiter : conv3SumIterCode.IsRandFree := by
      have hbc : convBuildBCACCode.IsRandFree := by decide
      simp only [conv3SumIterCode, Code.IsRandFree, hbc,
        Code.isRandFree_rename _ isRandFree_chanDomZeroTriangleSub, and_true]
    simp only [unrestrictedConv3SumCode, Code.IsRandFree, hinit, hiter, and_self])

/-! ## 2D Matrix-Population Loops (`wAB`, `wBC`, `wAC`) -/

private structure ConvFillOuterInv (t dstBase : ℕ) (F : Finset ℕ) (RegInv : Data 52 → Prop)
    (valFn : Fin t → Fin t → ℕ) (xmem : ℕ → ℕ) (ii : ℕ) (s : Data 52) : Prop where
  reg : RegInv s
  mod : Modifies F xmem s.mem
  outEq : ∀ addr, (∀ a b : Fin t, addr ≠ dstBase + (a.val * t + b.val)) → s.mem addr = xmem addr
  filled : ∀ a : Fin t, a.val < ii → ∀ b : Fin t,
    s.mem (dstBase + (a.val * t + b.val)) = valFn a b

private structure ConvFillInnerInv (t dstBase ii : ℕ) (a : Fin t) (F : Finset ℕ)
    (RegInv : Data 52 → Prop) (valFn : Fin t → Fin t → ℕ) (xmem : ℕ → ℕ) (jj : ℕ)
    (u : Data 52) : Prop where
  reg : RegInv u
  r0 : u.regs cR0 = ii
  mod : Modifies F xmem u.mem
  outEq : ∀ addr, (∀ a' b' : Fin t, addr ≠ dstBase + (a'.val * t + b'.val)) →
    u.mem addr = xmem addr
  filledRows : ∀ a' : Fin t, a'.val < ii → ∀ b : Fin t,
    u.mem (dstBase + (a'.val * t + b.val)) = valFn a' b
  filledRow : ∀ b : Fin t, b.val < jj → u.mem (dstBase + (ii * t + b.val)) = valFn a b

private theorem exec_convFill2DLoop {w t dstBase Tcell : ℕ} {F : Finset ℕ}
    {cell : Code .standard 52} {RegInv : Data 52 → Prop} {valFn : Fin t → Fin t → ℕ} (x : Data 52)
    (hT : ∀ s, RegInv s → s.regs cT = t) (h1 : ∀ s, RegInv s → s.regs cOne = 1)
    (hset0 : ∀ s v, RegInv s → RegInv (s.set cR0 v))
    (hset1 : ∀ s v, RegInv s → RegInv (s.set cR1 v))
    (hown : ∀ a b : Fin t, dstBase + (a.val * t + b.val) ∈ F)
    (hcell : ∀ (u : Data 52) (a b : Fin t), RegInv u → u.regs cR0 = a.val → u.regs cR1 = b.val →
      Modifies F x.mem u.mem →
      ∃ v, ExecWithin w cell u v Tcell ∧ RegInv v ∧ v.regs cR0 = a.val ∧ v.regs cR1 = b.val ∧
        v.mem = Function.update u.mem (dstBase + (a.val * t + b.val)) (valFn a b))
    (hinv0 : RegInv x) (hfit : Fits w (t + 1)) :
    ∃ y, ExecWithin w (convFill2DLoop cell) x y ((Tcell + 3) * t * t + 6 * t + 3) ∧
      RegInv y ∧ Modifies F x.mem y.mem ∧
      (∀ a b : Fin t, y.mem (dstBase + (a.val * t + b.val)) = valFn a b) ∧
      (∀ addr, (∀ a b : Fin t, addr ≠ dstBase + (a.val * t + b.val)) →
        y.mem addr = x.mem addr) := by
  let Po := ConvFillOuterInv t dstBase F RegInv valFn x.mem
  have hrun : ∃ y, ExecWithin w (convFill2DLoop cell) x y ((Tcell + 3) * t * t + 6 * t + 3) ∧
      Po t y := by
    refine WP.exists_execWithin ?_
    unfold convFill2DLoop
    wram_exec
    refine WP.of_spec (ExecWithin.loop_count (index := cR0) (limit := cT) (N := t)
      (T := t * (Tcell + 3) + 4) Po (fun _ hs => hT _ hs.reg) (by
        intro s hs hlt
        set ii := s.regs cR0
        let a : Fin t := ⟨ii, hlt⟩
        let Pi := ConvFillInnerInv t dstBase ii a F RegInv valFn x.mem
        refine WP.exists_execWithin ?_
        wram_exec
        refine WP.of_spec (ExecWithin.loop_count (index := cR1) (limit := cT) (N := t)
          (T := Tcell + 1) Pi (fun _ hu => hT _ hu.reg) (by
            intro u hu hltj
            set jj := u.regs cR1
            let b : Fin t := ⟨jj, hltj⟩
            refine WP.exists_execWithin ?_
            refine WP.seq (WP.of_spec (hcell u a b hu.reg hu.r0 rfl hu.mod) ?_)
            rintro v ⟨hvReg, hv0, hv1, hvm⟩
            wram_exec (disch := first | assumption | fits | omega) [hv1, b, h1 v hvReg]
            refine ⟨⟨hset1 v (jj + 1) hvReg, by wram_simp [hv0, a], ?_, ?_, ?_, ?_⟩,
              by wram_simp [b]⟩
            · intro addr haddr
              have hne : addr ≠ dstBase + (a.val * t + b.val) := fun h => haddr (h ▸ hown a b)
              rw [Data.set_mem, hvm, Function.update_of_ne hne]
              exact hu.mod addr haddr
            · intro addr haddr
              rw [Data.set_mem, hvm, Function.update_of_ne (haddr a b)]
              exact hu.outEq addr haddr
            · intro a' ha' b'
              have hne : a'.val * t + b'.val ≠ ii * t + jj := by
                have := b'.isLt
                have := Nat.mul_le_mul_right t (show a'.val + 1 ≤ ii by omega)
                rw [Nat.add_mul, Nat.one_mul] at this
                omega
              rw [Data.set_mem, hvm, Function.update_of_ne (by dsimp only [a, b]; omega)]
              exact hu.filledRows a' ha' b'
            · intro b' hb'
              rw [Data.set_mem, hvm]
              by_cases hbe : b'.val = jj
              · have ha_eq : a.val = ii := rfl
                have hb_eq : b.val = jj := rfl
                have hfin : b' = b := Fin.ext hbe
                rw [hbe, ha_eq, hb_eq, Function.update_self, hfin]
              · rw [Function.update_of_ne (by dsimp only [a, b]; omega)]
                exact hu.filledRow b' (by omega))
          (by
            wram_simp
            exact Nat.zero_le t)
          ⟨hset1 s 0 hs.reg, by wram_simp [ii], hs.mod, hs.outEq, hs.filled,
           fun _ hb => by wram_simp at hb⟩) ?_
        rintro u₂ ⟨hu2, _⟩
        wram_exec (disch := first | assumption | fits | omega) [hu2.r0, h1 u₂ hu2.reg]
        have hstep_add : Tcell + 1 + 2 = Tcell + 3 := by omega
        refine ⟨by
            wram_simp
            rw [hstep_add]
            omega,
          ⟨hset0 u₂ (ii + 1) hu2.reg, hu2.mod, hu2.outEq, fun a' ha' b' => ?_⟩, by wram_simp [a]⟩
        by_cases hae : a'.val = ii
        · exact (show a' = a from Fin.ext hae) ▸ hu2.filledRow b' b'.isLt
        · exact hu2.filledRows a' (by omega) b')
      (by
        wram_simp
        exact Nat.zero_le t)
      ⟨hset0 x 0 hinv0, Modifies.refl _ _, fun _ _ => rfl, fun _ ha => by wram_simp at ha⟩) ?_
    rintro y ⟨hPy, _⟩
    refine ⟨?_, hPy⟩
    wram_simp
    have : t * (t * (Tcell + 3) + 4 + 2) = (Tcell + 3) * t * t + 6 * t := by ring
    omega
  obtain ⟨y, he, hyInv⟩ := hrun
  exact ⟨y, he, hyInv.reg, hyInv.mod, fun a b => hyInv.filled a a.isLt b, hyInv.outEq⟩

private structure ConvABRegs (N : ℕ) (x : Data 52) (s : Data 52) : Prop where
  regsGe44 : ∀ i : Fin 52, 44 ≤ i.val → s.regs i = x.regs i
  r9 : s.regs cR9 = N + 2

private theorem exec_convBuildABCode {w N t M : ℕ} {input : List ℤ} (x : Data 52)
    (_ : input.length = N) (hinp : ∀ q < N, x.mem (1 + q) = Signed.encode (input.getD q 0))
    (hrN : x.regs cN = N) (hrT : x.regs cT = t)
    (hrFill : x.regs cFillEnc = Signed.encode (2 * (M : ℤ) + 1)) (hr1 : x.regs cOne = 1)
    (hfit : Fits w (N + 2 + t * t + 4)) :
    ∃ y, ExecWithin w convBuildABCode x y (12 * t * t + 8 * t + 8) ∧
      Modifies (Block.mk (N + 2) (t * t)).footprint x.mem y.mem ∧
      (∀ a b : Fin t, y.mem (N + 2 + (a.val * t + b.val)) =
        Signed.encode (Cslib.Algorithms.ThreeSum.weightAB N (fun q => input.getD q 0)
          (2 * (M : ℤ) + 1) a b)) ∧
      ∀ i : Fin 52, 44 ≤ i.val → y.regs i = x.regs i := by
  let arr := fun q => input.getD q 0
  let fill : ℤ := 2 * (M : ℤ) + 1
  have ht_le_tt : t ≤ t * t := Nat.le_mul_self t
  have hReg_set {r : Fin 52} (hr : r.val < 44) (hr9 : r ≠ cR9) (s : Data 52) (v : ℕ)
      (hs : ConvABRegs N x s) : ConvABRegs N x (s.set r v) :=
    ⟨fun i hi => by
      rw [Data.set_regs, Function.update_of_ne (ne_of_ge_44_lt hi hr)]
      exact hs.regsGe44 i hi,
     by
      rw [Data.set_regs, Function.update_of_ne hr9.symm]
      exact hs.r9⟩
  refine WP.exists_execWithin ?_
  unfold convBuildABCode
  wram_exec (disch := first | assumption | fits | omega) [hrN, hr1]
  have hN2 : N + 1 + 1 = N + 2 := by omega
  refine WP.of_spec (exec_convFill2DLoop (t := t) (dstBase := N + 2)
    (F := (Block.mk (N + 2) (t * t)).footprint) (cell := convABCellCode) (Tcell := 9)
    (RegInv := ConvABRegs N x) (valFn := fun a b =>
      Signed.encode (Cslib.Algorithms.ThreeSum.weightAB N arr fill a b)) _
    (fun _ hs => (hs.regsGe44 cT (by decide)).trans hrT)
    (fun _ hs => (hs.regsGe44 cOne (by decide)).trans hr1)
    (hReg_set (by decide) (by decide)) (hReg_set (by decide) (by decide))
    (fun a b => by
      simp only [Block.mem_footprint, Block.Owns]
      have := List.mul_add_lt_sq a.isLt b.isLt
      omega)
    (fun u a b huReg hu0 hu1 huMod => by
      have hlt_tt := List.mul_add_lt_sq a.isLt b.isLt
      have huN := (huReg.regsGe44 cN (by decide)).trans hrN
      have huT := (huReg.regsGe44 cT (by decide)).trans hrT
      have huF := (huReg.regsGe44 cFillEnc (by decide)).trans hrFill
      have hu1' := (huReg.regsGe44 cOne (by decide)).trans hr1
      by_cases hin : a.val * t + b.val < N
      · have hmem_in : u.mem (a.val * t + b.val + 1) = Signed.encode (arr (a.val * t + b.val)) := by
          have hcomm : a.val * t + b.val + 1 = 1 + (a.val * t + b.val) := by omega
          rw [Modifies.block_iff.mp huMod _ (by dsimp only; omega), hcomm]
          exact hinp _ hin
        wram_exec (disch := first | assumption | fits | omega)
          [convABCellCode, hu0, hu1, huT, huN, hu1', huReg.r9, hin, hmem_in]
        refine ⟨⟨fun i hi => by
            update_simp [cR5, cR4, cR3, cR2]
            exact huReg.regsGe44 i hi, by wram_simp [huReg.r9]⟩,
          by wram_simp [hu0], by wram_simp [hu1],
          by wram_simp [Data.write_mem, Cslib.Algorithms.ThreeSum.weightAB, hin, arr]⟩
      · wram_exec (disch := first | assumption | fits | omega)
          [convABCellCode, hu0, hu1, huT, huN, huF, huReg.r9, hin]
        refine ⟨⟨fun i hi => by
            update_simp [cR5, cR4, cR2]
            exact huReg.regsGe44 i hi, by wram_simp [huReg.r9]⟩,
          by wram_simp [hu0], by wram_simp [hu1],
          by wram_simp [Data.write_mem, Cslib.Algorithms.ThreeSum.weightAB, hin, fill]⟩)
    ⟨fun i hi => by
      simp only [Data.set_regs,
        Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR9.val < 44))],
     by wram_simp [hN2]⟩ (by fits)) ?_
  rintro y ⟨hyReg, hyMod, hyAB, _⟩
  refine ⟨?_, hyMod, hyAB, hyReg.regsGe44⟩
  have h12 : (9 + 3) * t * t = 12 * t * t := by ring
  omega

private theorem exec_convCell_regs_eq {w T : ℕ} {c : Code .standard 52} {u v : Data 52}
    (he : ExecWithin w c u v T)
    (hp : ∀ i : Fin 52, i ∈ [44, 45, 46, 47, 48, 49, 50, 51, cR0, cR1, cR6, cR8, cR9, cR10] →
      c.Preserves i)
    (i : Fin 52)
    (hi : 44 ≤ i.val ∨ i = cR0 ∨ i = cR1 ∨ i = cR6 ∨ i = cR8 ∨ i = cR9 ∨ i = cR10) :
    v.regs i = u.regs i := he.regs_eq (hp i (by
  rcases hi with h | rfl | rfl | rfl | rfl | rfl | rfl
  · have hv : i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 := by
      simp only [Fin.ext_iff]
      have := i.isLt
      omega
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  all_goals decide))

private theorem exec_convBCCell {w N t M s : ℕ} {input : List ℤ} {xmem : ℕ → ℕ}
    (u : Data 52) (a b : Fin t)
    (hinp : ∀ q < N, xmem (1 + q) = Signed.encode (input.getD q 0))
    (hs_lt : s < 2 * t) (huN : u.regs cN = N) (huT : u.regs cT = t) (huS : u.regs cS = s)
    (huF : u.regs cFillEnc = Signed.encode (2 * (M : ℤ) + 1)) (hu1 : u.regs cOne = 1)
    (hu0 : u.regs cR0 = a.val) (hu1' : u.regs cR1 = b.val) (hu9 : u.regs cR9 = N + 2 + t * t)
    (huMod : Modifies (Block.mk (N + 2 + t * t) (2 * (t * t))).footprint xmem u.mem)
    (hfit : Fits w (N + 2 + 3 * (t * t) + 2 * t + 4)) :
    ∃ v, ExecWithin w convBCCellCode u v 19 ∧
      (∀ i : Fin 52, (44 ≤ i.val ∨ i = cR0 ∨ i = cR1 ∨ i = cR6 ∨ i = cR8 ∨ i = cR9 ∨ i = cR10) →
        v.regs i = u.regs i) ∧
      v.mem = Function.update u.mem (N + 2 + t * t + (a.val * t + b.val))
        (Signed.encode (Cslib.Algorithms.ThreeSum.weightBC N s (fun q => input.getD q 0)
          (2 * (M : ℤ) + 1) a b)) := by
  let arr := fun q => input.getD q 0
  let fill : ℤ := 2 * (M : ℤ) + 1
  have hlt_tt := List.mul_add_lt_sq a.isLt b.isLt
  have hlt_bt : b.val * t ≤ t * t := Nat.mul_le_mul_right t (le_of_lt b.isLt)
  suffices h : ∃ v, ExecWithin w convBCCellCode u v 19 ∧
      v.mem = Function.update u.mem (N + 2 + t * t + (a.val * t + b.val))
        (Signed.encode (Cslib.Algorithms.ThreeSum.weightBC N s arr fill a b)) by
    obtain ⟨v, he, hm⟩ := h
    exact ⟨v, he, exec_convCell_regs_eq he (by decide), hm⟩
  by_cases hlt_b : b.val * t + s < a.val
  · wram_exec (disch := first | assumption | fits | omega)
      [convBCCellCode, hu0, hu1', huT, huS, huF, hu9, hlt_b]
    simp only [Data.write_mem, Data.set_mem, Cslib.Algorithms.ThreeSum.weightBC, fill]
    split_ifs <;> first | rfl | omega
  · by_cases hin : b.val * t + s - a.val < N
    · have hmem_in : u.mem (b.val * t + s - a.val + 1) =
          Signed.encode (arr (b.val * t + s - a.val)) := by
        have hcomm : b.val * t + s - a.val + 1 = 1 + (b.val * t + s - a.val) := by omega
        rw [Modifies.block_iff.mp huMod _ (by dsimp only; omega), hcomm]
        exact hinp _ hin
      wram_exec (disch := first | assumption | fits | omega)
        [convBCCellCode, hu0, hu1', huT, huS, huN, hu1, hu9, hlt_b, hin, hmem_in]
      simp only [Data.write_mem, Data.set_mem, Cslib.Algorithms.ThreeSum.weightBC, arr]
      split_ifs <;> first | rfl | omega
    · wram_exec (disch := first | assumption | fits | omega)
        [convBCCellCode, hu0, hu1', huT, huS, huN, huF, hu9, hlt_b, hin]
      simp only [Data.write_mem, Data.set_mem, Cslib.Algorithms.ThreeSum.weightBC, fill]
      split_ifs <;> first | rfl | omega

private theorem exec_convACCell {w N t M s : ℕ} {input : List ℤ} {xmem : ℕ → ℕ}
    (u : Data 52) (a c : Fin t)
    (hinp : ∀ q < N, xmem (1 + q) = Signed.encode (input.getD q 0))
    (hs_lt : s < 2 * t) (hbound : ∀ q < N, (input.getD q 0).natAbs ≤ M)
    (huN : u.regs cN = N) (huT : u.regs cT = t) (huS : u.regs cS = s)
    (huF : u.regs cFillEnc = Signed.encode (2 * (M : ℤ) + 1)) (hu1 : u.regs cOne = 1)
    (hu0 : u.regs cR0 = a.val) (hu1' : u.regs cR1 = c.val) (hu8 : u.regs cR8 = 0)
    (hu9 : u.regs cR9 = N + 2 + t * t + t * t) (hu10 : u.regs cR10 = 2)
    (huMod : Modifies (Block.mk (N + 2 + t * t) (2 * (t * t))).footprint xmem u.mem)
    (hfit_val : Fits w (4 * M + 4)) (hfit : Fits w (N + 2 + 3 * (t * t) + 2 * t + 4)) :
    ∃ v, ExecWithin w convACCellCode u v 25 ∧
      (∀ i : Fin 52, (44 ≤ i.val ∨ i = cR0 ∨ i = cR1 ∨ i = cR6 ∨ i = cR8 ∨ i = cR9 ∨ i = cR10) →
        v.regs i = u.regs i) ∧
      v.mem = Function.update u.mem (N + 2 + t * t + t * t + (a.val * t + c.val))
        (Signed.encode (Cslib.Algorithms.ThreeSum.weightAC N s (fun q => input.getD q 0)
          (2 * (M : ℤ) + 1) a c)) := by
  let arr := fun q => input.getD q 0
  let fill : ℤ := 2 * (M : ℤ) + 1
  have hlt_tt := List.mul_add_lt_sq a.isLt c.isLt
  have h2t_le : (a.val + c.val) * t ≤ 2 * (t * t) := by
    have := Nat.mul_le_mul_right t (show a.val + c.val ≤ 2 * t by omega)
    rwa [Nat.mul_assoc] at this
  suffices h : ∃ v, ExecWithin w convACCellCode u v 25 ∧
      v.mem = Function.update u.mem (N + 2 + t * t + t * t + (a.val * t + c.val))
        (Signed.encode (Cslib.Algorithms.ThreeSum.weightAC N s arr fill a c)) by
    obtain ⟨v, he, hm⟩ := h
    exact ⟨v, he, exec_convCell_regs_eq he (by decide), hm⟩
  by_cases hin : (a.val + c.val) * t + s < N
  · set e := Signed.encode (arr ((a.val + c.val) * t + s))
    have he_le : e ≤ 2 * M + 1 := Signed.encode_le_two_mul_add_one (hbound _ hin)
    have hmem_in : u.mem ((a.val + c.val) * t + s + 1) = e := by
      have hcomm : (a.val + c.val) * t + s + 1 = 1 + ((a.val + c.val) * t + s) := by omega
      rw [Modifies.block_iff.mp huMod _ (by dsimp only; omega), hcomm]
      exact hinp _ hin
    have hneg := signed_encode_neg (arr ((a.val + c.val) * t + s))
    have he_def : Signed.encode (arr ((a.val + c.val) * t + s)) = e := rfl
    by_cases he0 : e = 0
    · wram_exec (disch := first | assumption | fits | omega)
        [convACCellCode, hu0, hu1', huT, huS, huN, hu1, hu8, hu9, hin, hmem_in, he0]
      wram_simp [Data.write_mem, Cslib.Algorithms.ThreeSum.weightAC, hin, hneg, he_def, he0]
    · by_cases hmod0 : e % 2 = 0
      · wram_exec (disch := first | assumption | fits | omega)
          [convACCellCode, hu0, hu1', huT, huS, huN, hu1, hu8, hu9, hu10, hin, hmem_in, he0, hmod0]
        wram_simp [Data.write_mem, Cslib.Algorithms.ThreeSum.weightAC, hin, hneg, he_def, he0,
          hmod0]
      · wram_exec (disch := first | assumption | fits | omega)
          [convACCellCode, hu0, hu1', huT, huS, huN, hu1, hu8, hu9, hu10, hin, hmem_in, he0, hmod0]
        wram_simp [Data.write_mem, Cslib.Algorithms.ThreeSum.weightAC, hin, hneg, he_def, he0,
          hmod0]
  · wram_exec (disch := first | assumption | fits | omega)
      [convACCellCode, hu0, hu1', huT, huS, huN, huF, hu9, hin]
    wram_simp [Data.write_mem, Cslib.Algorithms.ThreeSum.weightAC, hin, fill]

private structure ConvBCACRegs (t r9 : ℕ) (x : Data 52) (st : Data 52) : Prop where
  regsGe44 : ∀ i : Fin 52, 44 ≤ i.val → st.regs i = x.regs i
  r6 : st.regs cR6 = t * t
  r8 : st.regs cR8 = 0
  r9Eq : st.regs cR9 = r9
  r10 : st.regs cR10 = 2

private theorem exec_convBuildBCACCode {w N t M s : ℕ} {input : List ℤ} (x : Data 52)
    (hinp : ∀ q < N, x.mem (1 + q) = Signed.encode (input.getD q 0))
    (hs_lt : s < 2 * t) (hbound : ∀ q < N, (input.getD q 0).natAbs ≤ M)
    (hrN : x.regs cN = N) (hrT : x.regs cT = t) (hrS : x.regs cS = s)
    (hrFill : x.regs cFillEnc = Signed.encode (2 * (M : ℤ) + 1)) (hr1 : x.regs cOne = 1)
    (hfit_val : Fits w (4 * M + 4))
    (hfit : Fits w (N + 2 + 3 * (t * t) + 2 * t + 4)) :
    ∃ y, ExecWithin w convBuildBCACCode x y (52 * t * t + 18 * t + 16) ∧
      Modifies (Block.mk (N + 2 + t * t) (2 * (t * t))).footprint x.mem y.mem ∧
      (∀ b c : Fin t, y.mem (N + 2 + t * t + (b.val * t + c.val)) =
        Signed.encode (Cslib.Algorithms.ThreeSum.weightBC N s (fun q => input.getD q 0)
          (2 * (M : ℤ) + 1) b c)) ∧
      (∀ a c : Fin t, y.mem (N + 2 + t * t + t * t + (a.val * t + c.val)) =
        Signed.encode (Cslib.Algorithms.ThreeSum.weightAC N s (fun q => input.getD q 0)
          (2 * (M : ℤ) + 1) a c)) ∧
      ∀ i : Fin 52, 44 ≤ i.val → y.regs i = x.regs i := by
  let arr := fun q => input.getD q 0
  let fill : ℤ := 2 * (M : ℤ) + 1
  set bBC := N + 2 + t * t
  set bAC := bBC + t * t
  let F := (Block.mk bBC (2 * (t * t))).footprint
  have hReg_set {r9 : ℕ} {r : Fin 52} (hr : r = cR0 ∨ r = cR1) (st : Data 52) (v : ℕ)
      (hs : ConvBCACRegs t r9 x st) : ConvBCACRegs t r9 x (st.set r v) := by
    rcases hr with rfl | rfl
    · exact ⟨fun i hi => by
          rw [Data.set_regs, Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR0.val < 44))]
          exact hs.regsGe44 i hi,
        by wram_simp [hs.r6], by wram_simp [hs.r8], by wram_simp [hs.r9Eq], by wram_simp [hs.r10]⟩
    · exact ⟨fun i hi => by
          rw [Data.set_regs, Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR1.val < 44))]
          exact hs.regsGe44 i hi,
        by wram_simp [hs.r6], by wram_simp [hs.r8], by wram_simp [hs.r9Eq], by wram_simp [hs.r10]⟩
  have hN2 : N + 1 + 1 = N + 2 := by omega
  refine WP.exists_execWithin ?_
  unfold convBuildBCACCode
  -- Phase 1: populate `wBC` at `bBC = N + 2 + t^2`.
  wram_exec (disch := first | assumption | fits | omega) [hrT, hrN, hr1, hN2]
  refine WP.of_spec (exec_convFill2DLoop (t := t) (dstBase := bBC) (F := F)
    (cell := convBCCellCode) (Tcell := 19) (RegInv := ConvBCACRegs t bBC x)
    (valFn := fun b c => Signed.encode (Cslib.Algorithms.ThreeSum.weightBC N s arr fill b c)) _
    (fun _ hs => (hs.regsGe44 cT (by decide)).trans hrT)
    (fun _ hs => (hs.regsGe44 cOne (by decide)).trans hr1)
    (hReg_set (Or.inl rfl)) (hReg_set (Or.inr rfl))
    (fun b c => by
      simp only [F, Block.mem_footprint, Block.Owns]
      have := List.mul_add_lt_sq b.isLt c.isLt
      omega)
    (fun u b c huReg hu0 hu1 huMod => by
      obtain ⟨v, hv_ex, hv_r, hv_m⟩ := exec_convBCCell (xmem := x.mem) u b c hinp hs_lt
        ((huReg.regsGe44 cN (by decide)).trans hrN) ((huReg.regsGe44 cT (by decide)).trans hrT)
        ((huReg.regsGe44 cS (by decide)).trans hrS)
        ((huReg.regsGe44 cFillEnc (by decide)).trans hrFill)
        ((huReg.regsGe44 cOne (by decide)).trans hr1) hu0 hu1 huReg.r9Eq huMod hfit
      exact ⟨v, hv_ex, ⟨fun i hi => (hv_r i (Or.inl hi)).trans (huReg.regsGe44 i hi),
        (hv_r cR6 (by decide)).trans huReg.r6, (hv_r cR8 (by decide)).trans huReg.r8,
        (hv_r cR9 (by decide)).trans huReg.r9Eq, (hv_r cR10 (by decide)).trans huReg.r10⟩,
        (hv_r cR0 (by decide)).trans hu0, (hv_r cR1 (by decide)).trans hu1, hv_m⟩)
    ⟨fun i hi => by update_simp [cR9, cR6, cR10, cR8],
      by wram_simp, by wram_simp, by wram_simp [bBC], by wram_simp⟩ (by fits)) ?_
  rintro y₁ ⟨hy1Reg, hy1Mod, hy1BC, _⟩
  -- Phase 2: advance `cR9` by `t^2` and populate `wAC` at `bAC = bBC + t^2`.
  wram_exec (disch := first | assumption | fits | (dsimp only [bBC] at *; omega))
    [hy1Reg.r9Eq, hy1Reg.r6]
  refine WP.of_spec (exec_convFill2DLoop (t := t) (dstBase := bAC) (F := F)
    (cell := convACCellCode) (Tcell := 25) (RegInv := ConvBCACRegs t bAC x)
    (valFn := fun a c => Signed.encode (Cslib.Algorithms.ThreeSum.weightAC N s arr fill a c)) _
    (fun _ hs => (hs.regsGe44 cT (by decide)).trans hrT)
    (fun _ hs => (hs.regsGe44 cOne (by decide)).trans hr1)
    (hReg_set (Or.inl rfl)) (hReg_set (Or.inr rfl))
    (fun a c => by
      simp only [F, Block.mem_footprint, Block.Owns, bAC, bBC]
      have := List.mul_add_lt_sq a.isLt c.isLt
      omega)
    (fun u a c huReg hu0 hu1 huMod => by
      have huModX : Modifies F x.mem u.mem := fun addr haddr =>
        (huMod addr haddr).trans (hy1Mod addr haddr)
      obtain ⟨v, hv_ex, hv_r, hv_m⟩ := exec_convACCell (xmem := x.mem) u a c hinp hs_lt hbound
        ((huReg.regsGe44 cN (by decide)).trans hrN) ((huReg.regsGe44 cT (by decide)).trans hrT)
        ((huReg.regsGe44 cS (by decide)).trans hrS)
        ((huReg.regsGe44 cFillEnc (by decide)).trans hrFill)
        ((huReg.regsGe44 cOne (by decide)).trans hr1) hu0 hu1 huReg.r8 huReg.r9Eq huReg.r10
        huModX hfit_val hfit
      exact ⟨v, hv_ex, ⟨fun i hi => (hv_r i (Or.inl hi)).trans (huReg.regsGe44 i hi),
        (hv_r cR6 (by decide)).trans huReg.r6, (hv_r cR8 (by decide)).trans huReg.r8,
        (hv_r cR9 (by decide)).trans huReg.r9Eq, (hv_r cR10 (by decide)).trans huReg.r10⟩,
        (hv_r cR0 (by decide)).trans hu0, (hv_r cR1 (by decide)).trans hu1, hv_m⟩)
    ⟨fun i hi => by
        rw [Data.set_regs, Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR9.val < 44))]
        exact hy1Reg.regsGe44 i hi,
      by wram_simp [hy1Reg.r6], by wram_simp [hy1Reg.r8], by wram_simp [bAC],
      by wram_simp [hy1Reg.r10]⟩ (by fits)) ?_
  rintro y ⟨hyReg, hyMod, hyAC, hyOut⟩
  refine ⟨?_, fun addr haddr => (hyMod addr haddr).trans (hy1Mod addr haddr), fun b c => ?_, hyAC,
    hyReg.regsGe44⟩
  · have h50 : (19 + 3) * t * t + 6 * t + 3 + ((25 + 3) * t * t + 6 * t + 3) ≤
        52 * t * t + 12 * t + 6 := by nlinarith
    omega
  · rw [hyOut (bBC + (b.val * t + c.val)) (fun a' c' => by
      have := List.mul_add_lt_sq b.isLt c.isLt
      dsimp only [bAC, bBC]
      omega)]
    exact hy1BC b c

/-! ## Outer Convolution-3SUM Reduction Verification -/

private structure ConvBaseRegs (N t M : ℕ) (s : Data 52) : Prop where
  rN : s.regs cN = N
  rT : s.regs cT = t
  rTwoT : s.regs cTwoT = 2 * t
  rFill : s.regs cFillEnc = Signed.encode (2 * (M : ℤ) + 1)
  rM2 : s.regs cM2 = 2 * M + 1
  rOne : s.regs cOne = 1

private theorem ConvBaseRegs.of_regs_ge44 {N t M : ℕ} {s u : Data 52}
    (hs : ConvBaseRegs N t M s)
    (heq : ∀ i : Fin 52, 44 ≤ i.val → i ≠ cS → i ≠ cAns → u.regs i = s.regs i) :
    ConvBaseRegs N t M u :=
  ⟨(heq cN (by decide) (by decide) (by decide)).trans hs.rN,
   (heq cT (by decide) (by decide) (by decide)).trans hs.rT,
   (heq cTwoT (by decide) (by decide) (by decide)).trans hs.rTwoT,
   (heq cFillEnc (by decide) (by decide) (by decide)).trans hs.rFill,
   (heq cM2 (by decide) (by decide) (by decide)).trans hs.rM2,
   (heq cOne (by decide) (by decide) (by decide)).trans hs.rOne⟩

private theorem exec_conv3SumIter {W N t M s : ℕ} {input : List ℤ} (st : Data 52)
    (hs_lt : s < 2 * t)
    (hinp : ∀ q < N, st.mem (1 + q) = Signed.encode (input.getD q 0))
    (hM_bound : ∀ q < N, (input.getD q 0).natAbs ≤ M)
    (hsAB : ∀ a b : Fin t, st.mem (N + 2 + (a.val * t + b.val)) =
      Signed.encode (Cslib.Algorithms.ThreeSum.weightAB N (fun q => input.getD q 0)
        (2 * (M : ℤ) + 1) a b))
    (hreg : ConvBaseRegs N t M st) (hsS : st.regs cS = s) (hsans : st.regs cAns ≤ 1)
    (hfit_val : Fits W (8 * (2 * M + 1) + 4))
    (hfit_addr : Fits W (chanStackBase (N + 2 + 3 * (t * t)) (chanSlabSize t) t +
      3 * chanSlabSize t * t + t * t + 2 * t + 12)) :
    ∃ y : Data 52,
      ExecWithin W conv3SumIterCode st y (chanDomZeroTriangleSteps t + 64 * t * t + 40 * t + 56) ∧
      Modifies (Block.mk (N + 2 + t * t) (2 * (t * t) + 2 * chanSlabSize t + 6 * t +
        chanSlabSize t * (2 * t) + 3 * chanSlabSize t * t)).footprint st.mem y.mem ∧
      ConvBaseRegs N t M y ∧ y.regs cS = s + 1 ∧ y.regs cAns ≤ 1 ∧
      (y.regs cAns = 1 ↔ st.regs cAns = 1 ∨
        ExactTriangle.HasZeroTriangle
          (Cslib.Algorithms.ThreeSum.weightAB (t := t) N (fun q => input.getD q 0)
            (2 * (M : ℤ) + 1))
          (Cslib.Algorithms.ThreeSum.weightBC (t := t) N s (fun q => input.getD q 0)
            (2 * (M : ℤ) + 1))
          (Cslib.Algorithms.ThreeSum.weightAC (t := t) N s (fun q => input.getD q 0)
            (2 * (M : ℤ) + 1))) := by
  let arr : ℕ → ℤ := fun q => input.getD q 0
  set d := chanSlabSize t
  set bAB := N + 2
  set bBC := bAB + t * t
  set bAC := bBC + t * t
  set work := bAC + t * t
  have hfit_flat : Fits W (N + 2 + 3 * (t * t) + 2 * d + 6 * t + d * (2 * t) + 3 * d * t +
      t * t + 2 * t + 12) := hfit_addr
  refine WP.exists_execWithin ?_
  unfold conv3SumIterCode
  -- Phase 1: construct `wBC` and `wAC` for shift `s`.
  refine WP.seq (WP.of_spec (exec_convBuildBCACCode (N := N) (t := t) (M := M) (s := s)
    (input := input) st hinp hs_lt hM_bound hreg.rN hreg.rT hsS hreg.rFill hreg.rOne
    (by fits) (by fits)) ?_)
  rintro v₁ ⟨hv1_mod, hv1_BC, hv1_AC, hv1_r⟩
  -- Phase 2: populate the 44-register Zero-Weight Triangle argument bank and invoke it.
  wram_exec (disch := first | assumption | fits | omega)
    [(hv1_r cT (by decide)).trans hreg.rT, (hv1_r cN (by decide)).trans hreg.rN,
     (hv1_r cOne (by decide)).trans hreg.rOne, (hv1_r cM2 (by decide)).trans hreg.rM2,
     (rfl : N + 1 + 1 = bAB)]
  let Inst : ZeroTriangleInstance :=
    ⟨t, Cslib.Algorithms.ThreeSum.weightAB N arr (2 * (M : ℤ) + 1),
        Cslib.Algorithms.ThreeSum.weightBC N s arr (2 * (M : ℤ) + 1),
        Cslib.Algorithms.ThreeSum.weightAC N s arr (2 * (M : ℤ) + 1)⟩
  have hcast {z : ℤ} (h : |z| ≤ 2 * (M : ℤ) + 1) : z.natAbs ≤ 2 * M + 1 := by
    rw [Int.abs_eq_natAbs] at h
    exact_mod_cast h
  have hw := Cslib.Algorithms.ThreeSum.weights_abs_le (t := t) (s := s) (Nat.cast_nonneg M)
    fun i hi => by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hM_bound i hi
  have hInst_mat : MatrixMem Inst bAB bBC bAC (2 * M + 1) v₁.mem :=
    ⟨fun a b => by
        have hlt := List.mul_add_lt_sq a.isLt b.isLt
        rw [Modifies.block_iff.mp hv1_mod _ (by dsimp only [Inst, bAB] at hlt ⊢; omega)]
        exact hsAB a b,
      hv1_BC, hv1_AC,
      fun a b => hcast (hw a b b).1,
      fun b c => by
        obtain ⟨_, hbc, _⟩ := hw b b c
        exact hcast hbc,
      fun a c => by
        obtain ⟨_, _, hac⟩ := hw a a c
        exact hcast hac⟩
  have hdisj_inst : MatrixBasesBefore Inst.t bAB bBC bAC work :=
    ⟨by dsimp only [Inst, work, bAC, bBC, bAB]; omega,
     by dsimp only [Inst, work, bAC, bBC, bAB]; omega,
     by dsimp only [Inst, work, bAC, bBC, bAB]; omega⟩
  have hwork_eq : work = N + 2 + 3 * (t * t) := by
    dsimp only [work, bAC, bBC, bAB]
    omega
  refine WP.of_spec (ExecWithin.rename_post chanMap_injective
    (exec_chanDomZeroTriangleSub (I := Inst) (bAB := bAB) (bBC := bBC) (bAC := bAC)
      (M := 2 * M + 1) (work := work) _
      (by simpa [Data.comap, Data.set_mem] using hInst_mat)
      (by wram_simp [Data.comap, Function.comp_apply, Inst, chanMap])
      (by wram_simp [Data.comap, Function.comp_apply, bAB, chanMap])
      (by wram_simp [Data.comap, Function.comp_apply, bBC, bAB, chanMap])
      (by wram_simp [Data.comap, Function.comp_apply, bAC, bBC, bAB, chanMap])
      (by wram_simp [Data.comap, Function.comp_apply, chanMap])
      (by wram_simp [Data.comap, Function.comp_apply, work, bAC, bBC, bAB, chanMap])
      (by wram_simp [Data.comap, Function.comp_apply, chanMap])
      hdisj_inst hfit_val (by simpa only [Inst, hwork_eq] using hfit_addr))) ?_
  rintro v₂ ⟨⟨hv2_mod, hv2_ans, hv2_iff⟩, hv2_fr⟩
  -- Phase 3: merge `cZAns` into `cAns` and increment `cS`.
  have hv2_r (i : Fin 52) (hi : 44 ≤ i.val) : v₂.regs i = st.regs i := by
    have h1 := hv2_fr i fun j heq => by
      have := congrArg Fin.val heq
      dsimp only [chanMap] at this
      omega
    have hupd {s : Data 52} {r : Fin 52} {v : ℕ} (hr : r.val < 44) :
        (s.set r v).regs i = s.regs i :=
      Data.set_regs s r v ▸ Function.update_of_ne (ne_of_ge_44_lt hi hr) _ _
    repeat rw [hupd (by decide)] at h1
    exact h1.trans (hv1_r i hi)
  have hv2_mod_all : Modifies (Block.mk (N + 2 + t * t) (2 * (t * t) + 2 * d + 6 * t + d * (2 * t) +
      3 * d * t)).footprint st.mem v₂.mem := fun a ha => by
    simp only [Block.mem_footprint, Block.Owns] at ha
    exact (Modifies.block_iff.mp hv2_mod a
      (by dsimp only [Inst, d, work, bAC, bBC, bAB] at ha ⊢; omega)).trans
      (Modifies.block_iff.mp hv1_mod a (by dsimp only [bAB] at ha ⊢; omega))
  have htime_step : (52 * t * t + 18 * t + 16) + 13 +
      ((t / d + 1) * chanSlabStepBound t d + 12 * t + 120) +
      5 ≤ chanDomZeroTriangleSteps t + 64 * t * t + 40 * t + 56 := by
    dsimp only [chanDomZeroTriangleSteps, chanSlabStepBound, d]
    nlinarith
  have hv2_c1 : v₂.regs cOne = 1 := (hv2_r cOne (by decide)).trans hreg.rOne
  have hv2_cS : v₂.regs cS = s := (hv2_r cS (by decide)).trans hsS
  by_cases hhit : v₂.regs cZAns = 1
  · wram_exec (disch := first | assumption | fits | omega) [hhit, hv2_c1, hv2_cS]
    refine ⟨by dsimp only [Inst, d] at *; linarith, hv2_mod_all,
      hreg.of_regs_ge44 fun i hi hS hA => by
        update_simp [cR0]
        exact hv2_r i hi,
      by wram_simp, by wram_simp, by
      wram_simp
      exact ⟨fun _ => Or.inr (hv2_iff.mp hhit), fun _ => trivial⟩⟩
  · wram_exec (disch := first | assumption | fits | omega) [Ne.symm hhit, hv2_c1, hv2_cS]
    refine ⟨by dsimp only [Inst, d] at *; linarith, hv2_mod_all,
      hreg.of_regs_ge44 fun i hi hS _ => by
        update_simp [cR0]
        exact hv2_r i hi,
      by wram_simp, by wram_simp [hv2_r cAns (by decide), hsans], by
      wram_simp [hv2_r cAns (by decide)]
      exact ⟨Or.inl, fun h => h.elim id fun htri => absurd (hv2_iff.mpr htri) hhit⟩⟩

/-- Maximum input magnitude scanned by `conv3SumInitCode`. -/
private def conv3SumMaxMag (input : List ℤ) : ℕ :=
  prefixMax (fun q => (Data.init (input.map Signed.encode) : Data 52).mem (1 + q) / 2) input.length

private theorem conv3Sum_setup_bounds (input : List ℤ) (W : ℕ)
    (hadm : conv3SumAdmissible input W) :
    Fits W (chanStackBase (input.length + 2 + 3 * ((Nat.sqrt input.length + 1) *
        (Nat.sqrt input.length + 1))) (chanSlabSize (Nat.sqrt input.length + 1))
        (Nat.sqrt input.length + 1) +
      3 * chanSlabSize (Nat.sqrt input.length + 1) * (Nat.sqrt input.length + 1) +
      (Nat.sqrt input.length + 1) * (Nat.sqrt input.length + 1) +
      2 * (Nat.sqrt input.length + 1) + 12) ∧
    (∀ q < input.length, (Data.init (input.map Signed.encode) : Data 52).mem (1 + q) =
      Signed.encode (input.getD q 0)) ∧
    (∀ q < input.length, (input.getD q 0).natAbs ≤ conv3SumMaxMag input) ∧
    Fits W (8 * (2 * conv3SumMaxMag input + 1) + 4) ∧
    Signed.encode (2 * (conv3SumMaxMag input : ℤ) + 1) =
      (2 * conv3SumMaxMag input + 1) + (2 * conv3SumMaxMag input + 1) := by
  obtain ⟨hWle, hbound⟩ := hadm
  have hW8 : 8 ≤ W := le_trans (le_max_left _ _) hWle
  have hWclog : 6 * Nat.clog 2 (input.length + 2) ≤ W := le_trans (le_max_right _ _) hWle
  set N := input.length
  set t := Nat.sqrt N + 1
  set d := chanSlabSize t
  have hpow6 : (N + 2) ^ 6 ≤ 2 ^ W :=
    (two_pow_mul_clog_ge 6 N).trans (Nat.pow_le_pow_right (by decide) hWclog)
  have ht_le : t ≤ N + 1 := by
    have := Nat.sqrt_le_self N
    omega
  have htt_le : t * t ≤ 3 * N + 1 := by
    have h1 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
    have h2 : Nat.sqrt N ≤ N := Nat.sqrt_le_self N
    have : t * t = Nat.sqrt N * Nat.sqrt N + 2 * Nat.sqrt N + 1 := by
      dsimp only [t]
      ring
    omega
  have hd_le_t2 : d ≤ t + 2 := by
    have h1 := chanSlabSize_le_clog_add_one t
    have h2 : Nat.clog 2 (2 * t) ≤ t + 1 := Nat.clog_le_of_le_pow (by
      have := Nat.lt_two_pow_self (n := t)
      rw [pow_succ]
      omega)
    omega
  have hfit_addr :
      Fits W (chanStackBase (N + 2 + 3 * (t * t)) d t + 3 * d * t + t * t + 2 * t + 12) := by
    change _ < 2 ^ W
    have h1 : chanStackBase (N + 2 + 3 * (t * t)) d t + 3 * d * t + t * t + 2 * t + 12 =
        N + 4 * (t * t) + 5 * (d * t) + 8 * t + 2 * d + 14 := by
      dsimp only [chanStackBase]
      ring
    rw [h1]
    have hdt : d * t ≤ (N + 3) * (N + 1) := Nat.mul_le_mul (by omega) (by omega)
    have hdt2 : d * t ≤ (N + 2) * (N + 2) := by
      have : (N + 3) * (N + 1) + 1 = (N + 2) * (N + 2) := by ring
      omega
    have hpow4 : (N + 2) ^ 6 = (N + 2) ^ 2 * (N + 2) ^ 4 := by ring
    have hge16 : 16 ≤ (N + 2) ^ 4 := Nat.pow_le_pow_left (by omega : 2 ≤ N + 2) 4
    have hsq : (N + 2) ^ 2 = (N + 2) * (N + 2) := sq _
    nlinarith
  have hinp_el (q : ℕ) (hq : q < N) : (Data.init (input.map Signed.encode) : Data 52).mem (1 + q) =
      Signed.encode (input.getD q 0) := by
    have h1 := Data.init_mem_succ (r := 52) (input.map Signed.encode) q
    rw [Nat.add_comm] at h1
    rw [h1]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : q < input.length), Option.map_some, Option.getD_some]
  set M := conv3SumMaxMag input
  have hM_bound (q : ℕ) (hq : q < N) : (input.getD q 0).natAbs ≤ M := by
    have h1 := le_prefixMax
      (f := fun q => (Data.init (input.map Signed.encode) : Data 52).mem (1 + q) / 2) hq
    rwa [hinp_el q hq, Signed.encode_div_two] at h1
  have hM_lt : M < 2 ^ (W - 6) := by
    have hpos : 0 < 2 ^ (W - 6) := Nat.two_pow_pos _
    have hle : M ≤ 2 ^ (W - 6) - 1 := prefixMax_le_iff.mpr fun q hq => by
      rw [hinp_el q hq, Signed.encode_div_two]
      have hmem : input.getD q 0 ∈ input := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq, Option.getD_some]
        exact List.getElem_mem hq
      have := hbound _ hmem
      omega
    omega
  refine ⟨hfit_addr, hinp_el, hM_bound,
    (fits_of_mul_add_le_pow (k := 6) (c := 16) (d := 12) (by omega) (by decide) hM_lt
      (by decide)).of_le (by omega), ?_⟩
  unfold Signed.encode
  split_ifs <;> omega

private theorem exec_conv3SumInitCode (input : List ℤ) (W : ℕ)
    (hadm : conv3SumAdmissible input W) :
    ∃ u₃ : Data 52, ExecWithin W conv3SumInitCode (.init (input.map Signed.encode)) u₃
        (12 * (Nat.sqrt input.length + 1) * (Nat.sqrt input.length + 1) +
          14 * input.length + 15 * (Nat.sqrt input.length + 1) + 50) ∧
      Modifies (Block.mk (input.length + 2)
        ((Nat.sqrt input.length + 1) * (Nat.sqrt input.length + 1))).footprint
        (Data.init (input.map Signed.encode) : Data 52).mem u₃.mem ∧
      (∀ a b : Fin (Nat.sqrt input.length + 1),
        u₃.mem (input.length + 2 + (a.val * (Nat.sqrt input.length + 1) + b.val)) =
        Signed.encode (Cslib.Algorithms.ThreeSum.weightAB input.length (fun q => input.getD q 0)
          (2 * (conv3SumMaxMag input : ℤ) + 1) a b)) ∧
      ConvBaseRegs input.length (Nat.sqrt input.length + 1) (conv3SumMaxMag input) u₃ ∧
      u₃.regs cAns = 0 := by
  set N := input.length
  set t := Nat.sqrt N + 1
  set d := chanSlabSize t
  obtain ⟨hfit_addr, hinp_el, hM_bound, hfit_val, hfill_enc⟩ :=
    conv3Sum_setup_bounds input W hadm
  set M := conv3SumMaxMag input
  have hfit_flat : Fits W (N + 2 + 3 * (t * t) + 2 * d + 6 * t + d * (2 * t) + 3 * d * t +
      t * t + 2 * t + 12) := hfit_addr
  have hinp_len : (Data.init (input.map Signed.encode) : Data 52).mem 0 = N := by
    simp [Data.init, N]
  have h2t_eq : t + t = 2 * t := by omega
  have hM2_eq : M + M + 1 = 2 * M + 1 := by omega
  refine WP.exists_execWithin ?_
  unfold conv3SumInitCode
  -- Phase 1: scan `M = conv3SumMaxMag input` and derive sentinel fill value `2 * M + 1`.
  wram_exec (disch := first | assumption | fits | omega) [hinp_len]
  refine WP.of_spec (exec_scanMaxMagCode (b := 1) (N := N) (by decide) _
    (by wram_simp) (by wram_simp) (by fits) (fun q hq => by
      wram_simp [Data.set_mem]
      rw [hinp_el q hq]
      have := Signed.encode_le_two_mul_add_one (hM_bound q hq)
      fits)) ?_
  rintro u₁ ⟨hu1_M, hu1_m, hu1_p⟩
  have hu1_r (r : Fin 52) (hr : 44 ≤ r.val) : u₁.regs r =
      ((((((Data.init (input.map Signed.encode) : Data 52).set cR0 0).set cN N).set cOne 1).set
        cAns 0).set cR1 1 |>.set cR2 2).regs r :=
    hu1_p r (ne_of_ge_44_lt hr (by decide)) (ne_of_ge_44_lt hr (by decide))
      (ne_of_ge_44_lt hr (by decide)) (ne_of_ge_44_lt hr (by decide))
      (ne_of_ge_44_lt hr (by decide))
  have hu1_N : u₁.regs cN = N := (hu1_r cN (by decide)).trans (by wram_simp)
  have hu1_1 : u₁.regs cOne = 1 := (hu1_r cOne (by decide)).trans (by wram_simp)
  have hu1_ans : u₁.regs cAns = 0 := (hu1_r cAns (by decide)).trans (by wram_simp)
  have hu1_M' : u₁.regs cR4 = M := by
    simpa only [Data.set_mem, M, conv3SumMaxMag] using hu1_M
  -- Phase 2: compute `t = ⌊√N⌋ + 1` via `NatSqrt.program`.
  wram_exec (disch := first | assumption | fits | omega) [hu1_M', hu1_1, hu1_N, hM2_eq]
  refine WP.of_spec (ExecWithin.rename_post sqrtMap_injective (NatSqrt.exec (Data.comap sqrtMap _)
    (by
      simp only [Data.comap, Function.comp_apply, sqrtMap, NatSqrt.arg, cR0]
      wram_simp
      have hlt : N < t * t := Nat.lt_succ_sqrt N
      fits))) ?_
  rintro u₂ ⟨⟨hu2_rt, _, hu2_m, _⟩, hu2_fr⟩
  have hu2_r (i : Fin 52) (hi : 44 ≤ i.val) : u₂.regs i =
      (((u₁.set cM2 (2 * M + 1)).set cFillEnc ((2 * M + 1) + (2 * M + 1))).set cR0 N).regs i := by
    have h1 := hu2_fr i fun j heq => by
      have := congrArg Fin.val heq
      dsimp only [sqrtMap] at this
      omega
    simp only [Data.set_regs, Function.update_of_ne (ne_of_ge_44_lt hi (by decide : cR0.val < 44))]
      at h1 ⊢
    by_cases hcf : i = cFillEnc
    · subst hcf
      simpa only [Function.update_self] using h1
    · simp only [Function.update_of_ne hcf] at h1 ⊢
      by_cases hcm : i = cM2
      · subst hcm
        simpa only [Function.update_self] using h1
      · simpa only [Function.update_of_ne hcm] using h1
  have hu2_mem_eq : u₂.mem = (Data.init (input.map Signed.encode) : Data 52).mem := by
    change (u₂.comap sqrtMap).mem = _
    rw [hu2_m]
    wram_simp [Data.comap, Data.set_mem, hu1_m]
  have hu2_N : u₂.regs cN = N := (hu2_r cN (by decide)).trans (by wram_simp [hu1_N])
  have hu2_1 : u₂.regs cOne = 1 := (hu2_r cOne (by decide)).trans (by wram_simp [hu1_1])
  have hu2_F : u₂.regs cFillEnc = Signed.encode (2 * (M : ℤ) + 1) :=
    (hu2_r cFillEnc (by decide)).trans (by wram_simp [hfill_enc])
  have hu2_rt' : u₂.regs cR1 = Nat.sqrt N := by simpa [sqrtMap, cR1] using hu2_rt
  -- Phase 3: build the shift-independent matrix `wAB` at `N + 2`.
  wram_exec (disch := first | assumption | fits | omega) [hu2_rt', hu2_1, h2t_eq]
  refine WP.of_spec (exec_convBuildABCode (N := N) (t := t) (M := M) (input := input) _ rfl
    (fun q hq => by
      wram_simp [Data.set_mem, hu2_mem_eq]
      exact hinp_el q hq)
    (by wram_simp [hu2_N]) (by wram_simp [t]) (by wram_simp [hu2_F]) (by wram_simp [hu2_1])
    (by fits)) ?_
  rintro u₃ ⟨hu3_mod, hu3_AB, hu3_r⟩
  have harg : (Data.comap sqrtMap ((((u₁.set cM2 (M + M)).set cM2 (2 * M + 1)).set
      cFillEnc (2 * M + 1 + (2 * M + 1))).set cR0 N)).regs NatSqrt.arg = N := by
    simp [Data.comap, sqrtMap, NatSqrt.arg, cR0]
  have hsqrt_le : Nat.sqrt N ≤ t := Nat.le_succ _
  refine ⟨by
      rw [harg]
      omega,
    hu2_mem_eq ▸ hu3_mod, hu3_AB,
    ⟨(hu3_r cN (by decide)).trans (by wram_simp [hu2_N]),
     (hu3_r cT (by decide)).trans (by wram_simp [t]),
     (hu3_r cTwoT (by decide)).trans (by wram_simp [h2t_eq, t]),
     (hu3_r cFillEnc (by decide)).trans (by wram_simp [hu2_F]),
     (hu3_r cM2 (by decide)).trans (by wram_simp [hu2_r cM2 (by decide)]),
     (hu3_r cOne (by decide)).trans (by wram_simp [hu2_1])⟩,
    (hu3_r cAns (by decide)).trans (by wram_simp [hu2_r cAns (by decide), hu1_ans])⟩

private structure ConvOuterLoopInv (input : List ℤ) (N t d M : ℕ) (s : ℕ) (st : Data 52) :
    Prop where
  leTwoT : s ≤ 2 * t
  mod : Modifies
    (Block.mk (N + 2) (3 * (t * t) + 2 * d + 6 * t + d * (2 * t) + 3 * d * t)).footprint
    (Data.init (input.map Signed.encode) : Data 52).mem st.mem
  ab : ∀ a b : Fin t, st.mem (N + 2 + (a.val * t + b.val)) =
    Signed.encode (Cslib.Algorithms.ThreeSum.weightAB N (fun q => input.getD q 0)
      (2 * (M : ℤ) + 1) a b)
  baseRegs : ConvBaseRegs N t M st
  rS : st.regs cS = s
  ansLe : st.regs cAns ≤ 1
  ansIff : st.regs cAns = 1 ↔ ∃ s' < s, ExactTriangle.HasZeroTriangle
    (Cslib.Algorithms.ThreeSum.weightAB (t := t) N (fun q => input.getD q 0) (2 * (M : ℤ) + 1))
    (Cslib.Algorithms.ThreeSum.weightBC N s' (fun q => input.getD q 0) (2 * (M : ℤ) + 1))
    (Cslib.Algorithms.ThreeSum.weightAC N s' (fun q => input.getD q 0) (2 * (M : ℤ) + 1))

private theorem exec_unrestrictedConv3SumCode (input : List ℤ) (W : ℕ)
    (hadm : conv3SumAdmissible input W) :
    ∃ y : Data 52, ExecWithin W unrestrictedConv3SumCode (.init (input.map Signed.encode)) y
        (unrestrictedConv3SumSteps input.length) ∧
      y.regs cAns ≤ 1 ∧
      (y.regs cAns = 1 ↔
        Cslib.Algorithms.ThreeSum.Convolution input.length (fun i => input.getD i 0)) := by
  set N := input.length
  set t := Nat.sqrt N + 1
  set d := chanSlabSize t
  let arr := fun q => input.getD q 0
  obtain ⟨hfit_addr, hinp_el, hM_bound, hfit_val, _⟩ := conv3Sum_setup_bounds input W hadm
  set M := conv3SumMaxMag input
  set bAB := N + 2
  let Ploop := ConvOuterLoopInv input N t d M
  refine WP.exists_execWithin ?_
  unfold unrestrictedConv3SumCode
  refine WP.seq (WP.of_spec (exec_conv3SumInitCode input W hadm) ?_)
  rintro u₃ ⟨hu3_mod, hu3_AB, hu3_reg, hu3_ans⟩
  wram_exec
  have hinit_loop : Ploop 0 (u₃.set cS 0) :=
    ⟨Nat.zero_le _, fun a ha => by
      simp only [Data.set_mem, Block.mem_footprint, Block.Owns] at ha ⊢
      exact Modifies.block_iff.mp hu3_mod a (by dsimp only [bAB, t, N] at ha ⊢; omega),
     by simpa only [Data.set_mem] using hu3_AB,
     hu3_reg.of_regs_ge44 fun i _ hS _ => by rw [Data.set_regs, Function.update_of_ne hS],
     by simp, by wram_simp [hu3_ans], by
       wram_simp [hu3_ans]
       simp⟩
  refine WP.of_spec (ExecWithin.loop_count (index := cS) (limit := cTwoT) (N := 2 * t)
    (T := chanDomZeroTriangleSteps t + 64 * t * t + 40 * t + 56) Ploop
    (fun _ hs => hs.baseRegs.rTwoT)
    (fun st hs hlt_s => by
      set s := st.regs cS
      have hst_in (q : ℕ) (hq : q < N) : st.mem (1 + q) = Signed.encode (arr q) := by
        rw [Modifies.block_iff.mp hs.mod _ (by dsimp only [bAB]; omega)]
        exact hinp_el q hq
      have hle := hs.leTwoT
      obtain ⟨y, hy_ex, hy_mod, hyReg, hyS, hyans, hyiff⟩ :=
        exec_conv3SumIter (W := W) (N := N) (t := t) (M := M) (s := s) (input := input) st
          (by omega) hst_in hM_bound hs.ab hs.baseRegs rfl hs.ansLe hfit_val hfit_addr
      refine ⟨y, hy_ex, ⟨by omega, fun a ha => ?_, fun a b => ?_, hyReg, hyS, hyans, ?_⟩, hyS⟩
      · simp only [Block.mem_footprint, Block.Owns] at ha
        exact (Modifies.block_iff.mp hy_mod a (by dsimp only [bAB, d] at ha ⊢; omega)).trans
          (hs.mod a (by simp only [Block.mem_footprint, Block.Owns]; omega))
      · have hlt := List.mul_add_lt_sq a.isLt b.isLt
        rw [Modifies.block_iff.mp hy_mod _ (by dsimp only [bAB]; omega)]
        exact hs.ab a b
      · rw [hyiff, hs.ansIff]
        refine ⟨?_, ?_⟩
        · rintro (⟨s', hs', htr⟩ | htr)
          · exact ⟨s', by omega, htr⟩
          · exact ⟨s, by omega, htr⟩
        · rintro ⟨s', hs', htr⟩
          by_cases hse : s' = s
          · exact Or.inr (hse ▸ htr)
          · exact Or.inl ⟨s', by omega, htr⟩)
    (by
      wram_simp
      exact Nat.zero_le _) hinit_loop) ?_
  rintro y ⟨hyInv, _⟩
  refine ⟨?_, hyInv.ansLe, ?_⟩
  · simp only [Data.set_regs, Function.update_self, Nat.sub_zero]
    dsimp only [unrestrictedConv3SumSteps, t, N]
    have h1 : 2 * (input.length.sqrt + 1) * (chanDomZeroTriangleSteps (input.length.sqrt + 1) +
        64 * (input.length.sqrt + 1) * (input.length.sqrt + 1) +
        40 * (input.length.sqrt + 1) + 56 + 2) ≤
        2 * (input.length.sqrt + 1) * (chanDomZeroTriangleSteps (input.length.sqrt + 1) +
        64 * (input.length.sqrt + 1) * (input.length.sqrt + 1) +
        40 * (input.length.sqrt + 1) + 60) := Nat.mul_le_mul_left _ (by omega)
    have hsq_ge : 12 * (input.length.sqrt + 1) * (input.length.sqrt + 1) ≤
        20 * (input.length.sqrt + 1) * (input.length.sqrt + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    omega
  · rw [hyInv.ansIff]
    exact (Cslib.Algorithms.ThreeSum.convolution_iff_sqrt (Nat.cast_nonneg M)
      (fun i hi => by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hM_bound i hi)).symm

/-! ## Headline Theorems for Unrestricted Convolution-3SUM -/

/-- **Headline Theorem (Unrestricted Convolution-3SUM `DecidesInTime`):**
`unrestrictedConv3SumProgram` decides one-array Convolution-3SUM for inputs satisfying
`conv3SumAdmissible` (`|z| < 2^(W-6)`, `W ≥ max 8 (6 * Nat.clog 2 (n + 2))`) within
`unrestrictedConv3SumSteps input.length + 1` instructions. -/
theorem unrestrictedConv3SumProgram_decidesInTime :
    unrestrictedConv3SumProgram.DecidesInTime (fun _ (input : List ℤ) => input.map Signed.encode)
      {input | Cslib.Algorithms.ThreeSum.Convolution input.length (fun i => input.getD i 0)}
      (fun input _ => unrestrictedConv3SumSteps input.length + 1) conv3SumAdmissible := by
  intro input W hadm _
  obtain ⟨y, ⟨n, hn, he⟩, hans, hiff⟩ := exec_unrestrictedConv3SumCode input W hadm
  exact ⟨y.regs cAns, n + 1, he.executes cAns, by dsimp only; omega, by omega, hiff⟩

/-- **Asymptotic Subquadratic Upper Bound for Unrestricted Convolution-3SUM
(`O(n^2 (log log n)^2 / log n)`):** -/
theorem unrestrictedConv3SumSteps_le_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 256 ≤ n →
      (unrestrictedConv3SumSteps n : ℝ) ≤
        C * (n : ℝ) ^ 2 * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 / Real.log ((n : ℝ) + 4) := by
  obtain ⟨C₀, hC₀, hchan⟩ := chanDomZeroTriangleSteps_le_div_log
  refine ⟨200 * (C₀ + 200), by positivity, fun n hn => ?_⟩
  set t := Nat.sqrt n + 1
  have hsq16 : 16 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have ht16 : 16 ≤ t := by omega
  have ht_le_2sqrt : (t : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
    have h1 : (Nat.sqrt n : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity), sq]
      exact_mod_cast Nat.sqrt_le n
    have h2 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by cast_linarith)
    have ht_r : (t : ℝ) = (Nat.sqrt n : ℝ) + 1 := by simp [t]
    linarith
  have ht4_le : (t : ℝ) ^ 4 ≤ 16 * (n : ℝ) ^ 2 := by
    calc (t : ℝ) ^ 4 ≤ (2 * Real.sqrt (n : ℝ)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) ht_le_2sqrt 4
      _ = 16 * ((Real.sqrt (n : ℝ)) ^ 2) ^ 2 := by ring
      _ = 16 * (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
  have hlog_ge : Real.log ((n : ℝ) + 4) / 2 ≤ Real.log ((t : ℝ) + 4) := by
    have h1 : n < t * t := Nat.lt_succ_sqrt n
    have hlog := Real.log_le_log (by positivity) (show (n : ℝ) + 4 ≤ ((t : ℝ) + 4) ^ 2 by
      cast_nlinarith)
    rw [Real.log_pow] at hlog
    cast_linarith
  have hlog_le : Real.log ((t : ℝ) + 4) ≤ Real.log ((n : ℝ) + 4) := by
    have htle : t ≤ n := by
      have hsq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have h1 : 16 * Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n := Nat.mul_le_mul_right _ hsq16
      omega
    exact Real.log_le_log (by positivity) (by cast_linarith)
  have hlogn_pos := log_add_four_pos (by omega : 16 ≤ n)
  have hlln_ge1 := one_le_log_log_add_four (by omega : 16 ≤ n)
  have hlogt_pos := log_add_four_pos ht16
  have hllt_ge1 := one_le_log_log_add_four ht16
  have hllt_nn : 0 ≤ Real.log (Real.log ((t : ℝ) + 4) + 2) := by linarith
  have hll_le : Real.log (Real.log ((t : ℝ) + 4) + 2) ≤ Real.log (Real.log ((n : ℝ) + 4) + 2) :=
    Real.log_le_log (by linarith) (by linarith)
  have hstep_r : (unrestrictedConv3SumSteps n : ℝ) ≤
      2 * (t : ℝ) * (chanDomZeroTriangleSteps t : ℝ) + 200 * (t : ℝ) ^ 3 := by
    have hnat : unrestrictedConv3SumSteps n ≤
        2 * t * chanDomZeroTriangleSteps t + 200 * (t * t * t) := by
      have hu : unrestrictedConv3SumSteps n =
          2 * t * (chanDomZeroTriangleSteps t + 64 * t * t + 40 * t + 60) +
          20 * t * t + 20 * n + 20 * t + 100 := rfl
      have ht_sq : n ≤ t * t := le_of_lt (Nat.lt_succ_sqrt n)
      have h16t : 16 * t ≤ t * t := Nat.mul_le_mul_right t ht16
      have h16t2 : 16 * (t * t) ≤ t * t * t := by
        simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (t * t) ht16
      have hexp : 2 * t * (chanDomZeroTriangleSteps t + 64 * t * t + 40 * t + 60) =
          2 * t * chanDomZeroTriangleSteps t + 128 * (t * t * t) + 80 * (t * t) + 120 * t := by ring
      have h3 := Nat.mul_le_mul_left 72 h16t2
      have h4 : 20 * t * t = 20 * (t * t) := by ring
      omega
    have hcube : (t : ℝ) * (t : ℝ) * (t : ℝ) = (t : ℝ) ^ 3 := by ring
    have h1 : (unrestrictedConv3SumSteps n : ℝ) ≤
        ((2 * t * chanDomZeroTriangleSteps t + 200 * (t * t * t) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hcube] using h1
  set R := (n : ℝ) ^ 2 * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 / Real.log ((n : ℝ) + 4)
  have hpart1 : 2 * (t : ℝ) * (chanDomZeroTriangleSteps t : ℝ) ≤ 64 * C₀ * R := by
    calc 2 * (t : ℝ) * (chanDomZeroTriangleSteps t : ℝ)
        ≤ 2 * (t : ℝ) * (C₀ * (t : ℝ) ^ 3 * (Real.log (Real.log ((t : ℝ) + 4) + 2)) ^ 2 /
            Real.log ((t : ℝ) + 4)) :=
          mul_le_mul_of_nonneg_left (hchan t ht16) (by positivity)
      _ = 2 * C₀ * (t : ℝ) ^ 4 * (Real.log (Real.log ((t : ℝ) + 4) + 2)) ^ 2 /
            Real.log ((t : ℝ) + 4) := by ring
      _ ≤ 2 * C₀ * (16 * (n : ℝ) ^ 2) * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
            (Real.log ((n : ℝ) + 4) / 2) := by gcongr
      _ = 64 * C₀ * R := by
          dsimp only [R]
          ring
  have hpart2 : 200 * (t : ℝ) ^ 3 ≤ 6400 * R := by
    have hlog_le_t : Real.log ((n : ℝ) + 4) ≤ 2 * (t : ℝ) := by
      have h3 : Real.log ((t : ℝ) + 4) = 2 * Real.log (Real.sqrt ((t : ℝ) + 4)) := by
        rw [Real.log_sqrt (by positivity)]
        ring
      have h4 := Real.log_le_sub_one_of_pos
        (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (t : ℝ) + 4))
      have h5 : Real.sqrt ((t : ℝ) + 4) ≤ (t : ℝ) / 2 + 1 :=
        (Real.sqrt_le_left (by positivity)).mpr (by cast_nlinarith)
      linarith
    have hll_sq : (1 : ℝ) ≤ (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 := by nlinarith
    have hR_mul : 6400 * R =
        6400 * (n : ℝ) ^ 2 * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
          Real.log ((n : ℝ) + 4) := by
      dsimp only [R]
      ring
    rw [hR_mul, le_div_iff₀ hlogn_pos]
    calc 200 * (t : ℝ) ^ 3 * Real.log ((n : ℝ) + 4)
        ≤ 200 * (t : ℝ) ^ 3 * (2 * (t : ℝ)) := by gcongr
      _ = 400 * (t : ℝ) ^ 4 := by ring
      _ ≤ 6400 * (n : ℝ) ^ 2 := by linarith
      _ ≤ 6400 * (n : ℝ) ^ 2 * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 :=
          le_mul_of_one_le_right (by positivity) hll_sq
  have hR_nn : 0 ≤ R := by positivity
  calc (unrestrictedConv3SumSteps n : ℝ)
      ≤ (64 * C₀ + 6400) * R := by linarith
    _ ≤ (200 * C₀ + 40000) * R := by gcongr <;> linarith
    _ = 200 * (C₀ + 200) * (n : ℝ) ^ 2 * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
          Real.log ((n : ℝ) + 4) := by
        dsimp only [R]
        ring

/-- **Subquadratic Limit (`o(n^2)`) for Unrestricted Convolution-3SUM:** -/
theorem tendsto_unrestrictedConv3SumSteps_div_sq_zero :
    Filter.Tendsto (fun n : ℕ => (unrestrictedConv3SumSteps n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  obtain ⟨_, _, hbound⟩ := unrestrictedConv3SumSteps_le_div_log
  exact tendsto_div_pow_zero_of_le_div_log (by decide) hbound

/-- **Headline Theorem (Uniform Subquadratic `UniformDecidableInO` for Unrestricted
  Convolution-3SUM):**
Convolution-3SUM inputs satisfying `conv3SumAdmissible` are uniformly decidable on
`Basis.standard` in `O(n^2 (log log n)^2 / log n)` instructions. -/
theorem uniformDecidableInO_unrestrictedConv3Sum :
    UniformDecidableInO .standard
      {input : List ℤ | Cslib.Algorithms.ThreeSum.Convolution input.length (fun i => input.getD i
        0)}
      (fun _ input => input.map Signed.encode) List.length
      (fun n _ => ⌈(n : ℝ) ^ 2 * (Real.log (Real.log ((n : ℝ) + 4) + 2)) ^ 2 /
        Real.log ((n : ℝ) + 4)⌉₊)
      conv3SumAdmissible := by
  obtain ⟨C, hC, hbound⟩ := unrestrictedConv3SumSteps_le_div_log
  refine ⟨fun input _ => unrestrictedConv3SumSteps input.length + 1,
    ⟨52, unrestrictedConv3SumProgram, unrestrictedConv3SumProgram_decidesInTime,
      inputAdmissible_conv3Sum⟩,
    ⌈C + 1⌉₊, 256, Nat.ceil_pos.mpr (by linarith), fun input _ hn _ => ?_⟩
  exact steps_add_one_le_ceil_mul hC (by omega) le_rfl (hbound input.length hn)

end Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad
