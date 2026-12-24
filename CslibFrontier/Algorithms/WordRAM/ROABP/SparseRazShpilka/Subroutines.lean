/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka.Echelon
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import CslibFrontier.Computability.WordRAM.SymbolicExec.StructFrame
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.Nat.Bits
import CslibFrontier.Tactic.UpdateSimp

/-!
# Internal 28-register Word-RAM code and low-level subroutine contracts

Defines the 28-register standard-basis Word-RAM code (`sparseRazShpilkaCode`) and its register
allocation (`Reg`), memory-view predicates (`VecMem`, `MatMem`, `FrameOutside`, `CoreRegs`,
`WordFit`), and verified execution specifications for the low-level subroutines (`zeroSliceCode`,
`copySliceCode`, `modPowCode`, `reduceRowCode`, `findPivotCode`, `insertPivotCode`, and
`insertRowCode`).

Publicly imported by internal sibling submodule `Execution` and kept out of
`CslibFrontier.Algorithms.WordRAM.ROABP.SparseRazShpilka`'s public API via private imports of
`Execution` and `PolyTime` in `SparseRazShpilka`.

## Implementation notes

* All memory predicates (`VecMem`, `MatMem`, `FrameOutside`) and the fixed register invariant
  `CoreRegs` are `@[expose]`d within `Internal` so `wram_exec`, `struct_frame`, and `update_simp`
  work directly in `Execution`.
* `insertRowCode_spec` accounts for the amortized pivot-normalization cost via
  `rowBaseTime w + (pivotCount st'.has - pivotCount st.has) * pivExtraTime p w`.
-/

public section

namespace Cslib.Algorithms.WordRAM.ROABP.Internal

open Cslib.Algorithms.WordRAM.ROABP Cslib.WordRAM

/-! ## 28-register allocation and Word-RAM code -/

namespace Reg

/-- Constant `0`. -/
abbrev zero : Fin 28 := 0
/-- Constant `1`. -/
abbrev one : Fin 28 := 1
/-- Prime modulus `p`. -/
abbrev pReg : Fin 28 := 2
/-- Effective state width `w`. -/
abbrev wReg : Fin 28 := 3
/-- Square width `w * w`. -/
abbrev w2Reg : Fin 28 := 4
/-- Base address of `currHas[0 .. w - 1]`. -/
abbrev currHasBase : Fin 28 := 5
/-- Base address of `currU[0 .. w * w - 1]`. -/
abbrev currUBase : Fin 28 := 6
/-- Base address of `nextHas[0 .. w - 1]`. -/
abbrev nextHasBase : Fin 28 := 7
/-- Base address of `nextU[0 .. w * w - 1]`. -/
abbrev nextUBase : Fin 28 := 8
/-- Base address of temporary group matrix `W[0 .. w * w - 1]`. -/
abbrev wMatBase : Fin 28 := 9
/-- Stream read cursor into the encoded input array. -/
abbrev cursor : Fin 28 := 10
/-- Remaining layers counter. -/
abbrev layersRem : Fin 28 := 11
/-- Remaining exponent groups in the current layer. -/
abbrev groupsRem : Fin 28 := 12
/-- Remaining sparse terms in the current exponent group. -/
abbrev termsRem : Fin 28 := 13
/-- Row loop index `u`. -/
abbrev uReg : Fin 28 := 14
/-- Pivot column loop index `c`. -/
abbrev cReg : Fin 28 := 15
/-- Inner column loop index `j`. -/
abbrev jReg : Fin 28 := 16
/-- Row base pointer / current term row / copy destination. -/
abbrev rowBase : Fin 28 := 17
/-- Pivot row base pointer / current term col / copy source. -/
abbrev pivBase : Fin 28 := 18
/-- Scratch A: factor, pivot index, term coefficient, or `modPow` base. -/
abbrev tmpA : Fin 28 := 19
/-- Scratch B: negated factor, `W` row pointer, or `modPow` exponent. -/
abbrev tmpB : Fin 28 := 20
/-- Scratch C: slice length, pivot-found flag, or `modPow` result. -/
abbrev tmpC : Fin 28 := 21
/-- Scratch D: `modPow` bit or `currU` row pointer. -/
abbrev tmpD : Fin 28 := 22
/-- Scratch memory address 1. -/
abbrev addr1 : Fin 28 := 23
/-- Scratch memory address 2. -/
abbrev addr2 : Fin 28 := 24
/-- Scratch loaded value 1. -/
abbrev val1 : Fin 28 := 25
/-- Scratch loaded value 2. -/
abbrev val2 : Fin 28 := 26
/-- Halting output register (`1` if polynomial is identically zero, `0` otherwise). -/
abbrev outReg : Fin 28 := 27

end Reg

open Reg

/-- Loop body writing `0` to `rowBase + jReg` and advancing `jReg`. -/
@[expose] def zeroSliceBody : Code .standard 28 := ram[
  addr1 ← rowBase + jReg;
  *addr1 ← zero;
  jReg ← jReg + one ]

/-- Zero `tmpC` consecutive memory words starting at `rowBase`. -/
@[expose] def zeroSliceCode : Code .standard 28 := ram[
  jReg ← zero;
  ⟪.loop (.lt jReg tmpC) zeroSliceBody⟫ ]

/-- Loop body copying one word from `pivBase + jReg` to `rowBase + jReg`. -/
@[expose] def copySliceBody : Code .standard 28 := ram[
  addr1 ← pivBase + jReg;
  val1 ← *addr1;
  addr2 ← rowBase + jReg;
  *addr2 ← val1;
  jReg ← jReg + one ]

/-- Copy `tmpC` consecutive memory words from `pivBase` to `rowBase`. -/
@[expose] def copySliceCode : Code .standard 28 := ram[
  jReg ← zero;
  ⟪.loop (.lt jReg tmpC) copySliceBody⟫ ]

/-- Single square-and-multiply iteration for modular exponentiation modulo `pReg`. -/
@[expose] def modPowBody : Code .standard 28 := ram[
  tmpD ← tmpB &&& one;
  if tmpD = one then [
    tmpC ← tmpC * tmpA;
    tmpC ← tmpC % pReg
  ] else [
    tmpC ← tmpC
  ];
  tmpA ← tmpA * tmpA;
  tmpA ← tmpA % pReg;
  tmpB ← tmpB >>> one ]

/-- Compute `tmpA ^ tmpB % pReg` into `tmpC` by binary exponentiation. -/
@[expose] def modPowCode : Code .standard 28 := ram[
  tmpC ← one;
  ⟪.loop (.lt zero tmpB) modPowBody⟫ ]

/-- Inner loop body performing `row[j] ← (row[j] + tmpB * piv[j]) % pReg`. -/
@[expose] def reduceRowInnerBody : Code .standard 28 := ram[
  addr1 ← pivBase + jReg;
  val1 ← *addr1;
  val1 ← tmpB * val1;
  addr2 ← rowBase + jReg;
  val2 ← *addr2;
  val2 ← val2 + val1;
  val2 ← val2 % pReg;
  *addr2 ← val2;
  jReg ← jReg + one ]

/-- Add `tmpB` times the pivot row at `pivBase` into the row at `rowBase` modulo `pReg`. -/
@[expose] def reduceRowInnerCode : Code .standard 28 := ram[
  jReg ← zero;
  ⟪.loop (.lt jReg wReg) reduceRowInnerBody⟫ ]

/-- Outer loop body eliminating column `cReg` of `rowBase` against an active pivot row. -/
@[expose] def reduceRowOuterBody : Code .standard 28 := ram[
  addr1 ← nextHasBase + cReg;
  val1 ← *addr1;
  if val1 = one then [
    addr2 ← rowBase + cReg;
    tmpA ← *addr2;
    tmpB ← pReg - tmpA;
    tmpB ← tmpB % pReg;
    ⟪reduceRowInnerCode⟫
  ] else [
    tmpA ← tmpA
  ];
  pivBase ← pivBase + wReg;
  cReg ← cReg + one ]

/-- Reduce the row at `rowBase` against all active pivot rows in `(nextHasBase, nextUBase)`. -/
@[expose] def reduceRowCode : Code .standard 28 := ram[
  cReg ← zero;
  pivBase ← nextUBase;
  ⟪.loop (.lt cReg wReg) reduceRowOuterBody⟫ ]

/-- Loop body scanning column `cReg` of `rowBase` for the first nonzero entry. -/
@[expose] def findPivotBody : Code .standard 28 := ram[
  if tmpC = zero then [
    addr1 ← rowBase + cReg;
    val1 ← *addr1;
    if zero < val1 then [
      tmpC ← one;
      tmpA ← cReg
    ] else [
      tmpC ← tmpC
    ]
  ] else [
    tmpC ← tmpC
  ];
  cReg ← cReg + one ]

/-- Locate the first nonzero entry of `rowBase`, setting `tmpC = 1` and `tmpA = c` if found. -/
@[expose] def findPivotCode : Code .standard 28 := ram[
  tmpC ← zero;
  tmpA ← zero;
  cReg ← zero;
  ⟪.loop (.lt cReg wReg) findPivotBody⟫ ]

/-- Loop body writing `(row[j] * tmpC) % pReg` into `pivBase + j`. -/
@[expose] def normRowBody : Code .standard 28 := ram[
  addr1 ← rowBase + jReg;
  val1 ← *addr1;
  val1 ← val1 * tmpC;
  val1 ← val1 % pReg;
  addr2 ← pivBase + jReg;
  *addr2 ← val1;
  jReg ← jReg + one ]

/-- Normalize `rowBase` by the modular inverse of its pivot entry and store it into `nextUBase`. -/
@[expose] def insertPivotCode : Code .standard 28 := ram[
  addr1 ← nextHasBase + tmpA;
  *addr1 ← one;
  val1 ← tmpA * wReg;
  pivBase ← nextUBase + val1;
  addr2 ← rowBase + tmpA;
  tmpA ← *addr2;
  tmpB ← #2;
  tmpB ← pReg - tmpB;
  ⟪modPowCode⟫;
  jReg ← zero;
  ⟪.loop (.lt jReg wReg) normRowBody⟫ ]

/-- Reduce a row at `rowBase` against `(nextHas, nextU)` and insert it if nonzero. -/
@[expose] def insertRowCode : Code .standard 28 := ram[
  ⟪reduceRowCode⟫;
  ⟪findPivotCode⟫;
  if tmpC = one then [
    ⟪insertPivotCode⟫
  ] else [
    tmpC ← tmpC
  ] ]

/-- Inner loop body updating `W[u, t.col] += currU[u, t.row] * t.coeff (mod p)`. -/
@[expose] def termRowBody : Code .standard 28 := ram[
  addr1 ← tmpD + rowBase;
  val1 ← *addr1;
  val1 ← val1 * tmpA;
  val1 ← val1 % pReg;
  addr2 ← tmpB + pivBase;
  val2 ← *addr2;
  val2 ← val2 + val1;
  val2 ← val2 % pReg;
  *addr2 ← val2;
  tmpD ← tmpD + wReg;
  tmpB ← tmpB + wReg;
  uReg ← uReg + one ]

/-- Loop body decoding one `(row, col, coeff)` triple from the stream and accumulating into `W`. -/
@[expose] def termBody : Code .standard 28 := ram[
  rowBase ← *cursor;
  cursor ← cursor + one;
  pivBase ← *cursor;
  cursor ← cursor + one;
  tmpA ← *cursor;
  cursor ← cursor + one;
  uReg ← zero;
  tmpD ← currUBase;
  tmpB ← wMatBase;
  ⟪.loop (.lt uReg wReg) termRowBody⟫;
  termsRem ← termsRem - one ]

/-- Loop body inserting row `u` of `W` into `(nextHas, nextU)`. -/
@[expose] def insertAllRowsBody : Code .standard 28 := ram[
  ⟪insertRowCode⟫;
  rowBase ← rowBase + wReg;
  uReg ← uReg + one ]

/-- Loop body processing one active-exponent group from the stream. -/
@[expose] def groupBody : Code .standard 28 := ram[
  rowBase ← wMatBase;
  tmpC ← w2Reg;
  ⟪zeroSliceCode⟫;
  termsRem ← *cursor;
  cursor ← cursor + one;
  ⟪.loop (.lt zero termsRem) termBody⟫;
  uReg ← zero;
  rowBase ← wMatBase;
  ⟪.loop (.lt uReg wReg) insertAllRowsBody⟫;
  groupsRem ← groupsRem - one ]

/-- Loop body processing one complete layer and copying `next` back to `curr`. -/
@[expose] def layerBody : Code .standard 28 := ram[
  rowBase ← nextHasBase;
  tmpC ← wReg;
  ⟪zeroSliceCode⟫;
  rowBase ← nextUBase;
  tmpC ← w2Reg;
  ⟪zeroSliceCode⟫;
  groupsRem ← *cursor;
  cursor ← cursor + one;
  ⟪.loop (.lt zero groupsRem) groupBody⟫;
  rowBase ← currHasBase;
  pivBase ← nextHasBase;
  tmpC ← wReg;
  ⟪copySliceCode⟫;
  rowBase ← currUBase;
  pivBase ← nextUBase;
  tmpC ← w2Reg;
  ⟪copySliceCode⟫;
  layersRem ← layersRem - one ]

/-- Loop body checking whether entry `(u, snk)` of `currU` is zero. -/
@[expose] def checkSnkBody : Code .standard 28 := ram[
  addr1 ← tmpD + tmpA;
  val1 ← *addr1;
  if zero < val1 then [
    outReg ← zero
  ] else [
    outReg ← outReg
  ];
  tmpD ← tmpD + wReg;
  uReg ← uReg + one ]

/-- Header parsing and workspace initialization for `sparseRazShpilkaCode`. -/
@[expose] def setupCode : Code .standard 28 := ram[
  zero ← #0;
  one ← #1;
  val1 ← *zero;
  pReg ← *one;
  addr1 ← #2;
  wReg ← *addr1;
  addr1 ← #3;
  tmpA ← *addr1;
  addr1 ← #5;
  layersRem ← *addr1;
  w2Reg ← wReg * wReg;
  currHasBase ← val1 + one;
  currUBase ← currHasBase + wReg;
  nextHasBase ← currUBase + w2Reg;
  nextUBase ← nextHasBase + wReg;
  wMatBase ← nextUBase + w2Reg;
  cursor ← #6;
  addr1 ← currHasBase + tmpA;
  *addr1 ← one;
  val2 ← tmpA * wReg;
  addr2 ← currUBase + val2;
  addr2 ← addr2 + tmpA;
  *addr2 ← one ]

/-- Final sink-column scan setting `outReg := 1` iff every entry in column `snk` is `0`. -/
@[expose] def finalCheckCode : Code .standard 28 := ram[
  addr1 ← #4;
  tmpA ← *addr1;
  outReg ← one;
  uReg ← zero;
  tmpD ← currUBase;
  ⟪.loop (.lt uReg wReg) checkSnkBody⟫ ]

/-- Structured 28-register standard-basis WordRAM code for sparse Raz–Shpilka PIT. -/
@[expose] def sparseRazShpilkaCode : Code .standard 28 := ram[
  ⟪setupCode⟫;
  ⟪.loop (.lt zero layersRem) layerBody⟫;
  ⟪finalCheckCode⟫ ]

theorem not_readsWidth_sparseRazShpilkaCode : ¬sparseRazShpilkaCode.ReadsWidth := by
  decide

theorem isRandFree_sparseRazShpilkaCode : sparseRazShpilkaCode.IsRandFree := by
  decide

/-! ## Memory views, register frame, and word-width contract -/

/-- Memory slice `[base, base + len)` agrees with vector `v`. -/
@[expose] def VecMem (mem : ℕ → ℕ) (base len : ℕ) (v : Fin len → ℕ) : Prop :=
  ∀ i : Fin len, mem (base + i.val) = v i

/-- Row-major memory slice `[base, base + w * w)` agrees with matrix `M`. -/
@[expose] def MatMem (mem : ℕ → ℕ) (base w : ℕ) (M : Matrix (Fin w) (Fin w) ℕ) : Prop :=
  ∀ i j : Fin w, mem (base + i.val * w + j.val) = M i j

/-- Memory `mem₁` agrees with `mem₀` everywhere outside `[lo, hi)`. -/
@[expose, scoped grind =] def FrameOutside (lo hi : ℕ) (mem₀ mem₁ : ℕ → ℕ) : Prop :=
  ∀ a, ¬(lo ≤ a ∧ a < hi) → mem₁ a = mem₀ a

theorem vecMem_frame {mem₀ mem₁ : ℕ → ℕ} {base len lo hi : ℕ} {v : Fin len → ℕ}
    (hv : VecMem mem₀ base len v) (hf : FrameOutside lo hi mem₀ mem₁)
    (hdisj : base + len ≤ lo ∨ hi ≤ base) : VecMem mem₁ base len v := fun i => by
  rw [hf (base + i.val) (by omega)]
  exact hv i

theorem matMem_frame {mem₀ mem₁ : ℕ → ℕ} {base w lo hi : ℕ}
    {M : Matrix (Fin w) (Fin w) ℕ} (hM : MatMem mem₀ base w M)
    (hf : FrameOutside lo hi mem₀ mem₁) (hdisj : base + w * w ≤ lo ∨ hi ≤ base) :
    MatMem mem₁ base w M := fun i j => by
  have hlt := List.mul_add_lt_sq i.isLt j.isLt
  rw [hf (base + i.val * w + j.val) (by omega)]
  exact hM i j

theorem holdsList_frame {mem₀ mem₁ : ℕ → ℕ} {base lo hi : ℕ} {xs : List ℕ}
    (hl : Block.HoldsList base xs mem₀) (hf : FrameOutside lo hi mem₀ mem₁)
    (hdisj : base + xs.length ≤ lo ∨ hi ≤ base) : Block.HoldsList base xs mem₁ :=
  hl.frame fun a ha1 ha2 => hf a (by omega)

/-- Fixed header/base register invariant preserved throughout the main loops. -/
structure CoreRegs (p w workBase : ℕ) (x : Data 28) : Prop where
  /-- Register `zero` holds `0`. -/
  hzero : x.regs zero = 0
  /-- Register `one` holds `1`. -/
  hone : x.regs one = 1
  /-- Register `pReg` holds `p`. -/
  hp : x.regs pReg = p
  /-- Register `wReg` holds `w`. -/
  hw : x.regs wReg = w
  /-- Register `w2Reg` holds `w * w`. -/
  hw2 : x.regs w2Reg = w * w
  /-- Register `currHasBase` holds `workBase`. -/
  hch : x.regs currHasBase = workBase
  /-- Register `currUBase` holds `workBase + w`. -/
  hcu : x.regs currUBase = workBase + w
  /-- Register `nextHasBase` holds `workBase + w + w * w`. -/
  hnh : x.regs nextHasBase = workBase + w + w * w
  /-- Register `nextUBase` holds `workBase + 2 * w + w * w`. -/
  hnu : x.regs nextUBase = workBase + 2 * w + w * w
  /-- Register `wMatBase` holds `workBase + 2 * w + 2 * (w * w)`. -/
  hwm : x.regs wMatBase = workBase + 2 * w + 2 * (w * w)

/-- Combined single-word arithmetic and workspace fit contract for `sparseRazShpilkaCode`. -/
@[wram_arith]
abbrev WordFit (ω p w workBase : ℕ) : Prop :=
  Fits ω (p * p + 4 * p + workBase + 2 * w + 3 * (w * w) + 31)

/-! ## Low-level subroutine specifications -/

section SliceAndModPow

theorem zeroSliceCode_spec {ω base len : ℕ} (x : Data 28)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hb : x.regs rowBase = base) (hl : x.regs tmpC = len)
    (hfit : Fits ω (base + len)) :
    ∃ y, ExecWithin ω zeroSliceCode x y (5 * len + 3) ∧
      (∀ k < len, y.mem (base + k) = 0) ∧
      FrameOutside base (base + len) x.mem y.mem := by
  let P (j : ℕ) (s : Data 28) : Prop :=
    (∀ k < j, s.mem (base + k) = 0) ∧ FrameOutside base (base + j) x.mem s.mem
  refine WP.exists_execWithin ?_
  unfold zeroSliceCode
  wram_exec * [hz]
  wram_loop_count P limit len cost 3 [hl]
  · exact fun _ _ => rfl
  · intro j hj v m hj_eq ⟨hpref, hfr⟩
    wram_exec * [zeroSliceBody, hz, ho, hb, hj_eq]
    refine ⟨by wram_simp [hj_eq], fun k hk => ?_, fun a ha => by update_simp using hfr a (by omega)⟩
    rcases eq_or_ne k j with rfl | hkj
    · update_simp
    · update_simp using hpref k (by omega)
  · intro v m _ ⟨hpref, hfr⟩
    exact ⟨by omega, hpref, hfr⟩

theorem copySliceCode_spec {ω dst src len : ℕ} (x : Data 28)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hd : x.regs rowBase = dst) (hs : x.regs pivBase = src) (hl : x.regs tmpC = len)
    (hdisj : dst + len ≤ src ∨ src + len ≤ dst)
    (hfit : Fits ω (max (dst + len) (src + len))) :
    ∃ y, ExecWithin ω copySliceCode x y (7 * len + 3) ∧
      (∀ k < len, y.mem (dst + k) = x.mem (src + k)) ∧
      FrameOutside dst (dst + len) x.mem y.mem := by
  let P (j : ℕ) (s : Data 28) : Prop :=
    (∀ k < j, s.mem (dst + k) = x.mem (src + k)) ∧ FrameOutside dst (dst + j) x.mem s.mem
  refine WP.exists_execWithin ?_
  unfold copySliceCode
  wram_exec * [hz]
  wram_loop_count P limit len cost 5 [hl]
  · exact fun _ _ => rfl
  · intro j hj v m hj_eq ⟨hpref, hfr⟩
    have hsrc_eq : m (src + j) = x.mem (src + j) := by grind
    wram_exec * [copySliceBody, ho, hd, hs, hj_eq, hsrc_eq]
    refine ⟨by wram_simp [hj_eq], fun k hk => ?_, fun a ha => by update_simp using hfr a (by omega)⟩
    rcases eq_or_ne k j with rfl | hkj
    · update_simp
    · update_simp using hpref k (by omega)
  · intro v m _ ⟨hpref, hfr⟩
    exact ⟨by omega, hpref, hfr⟩

private theorem modPowCode_spec {ω p base exp : ℕ} (x : Data 28)
    (hp : 1 < p) (hbase : base < p) (hexp : exp ≤ p)
    (hz : x.regs zero = 0) (ho : x.regs one = 1)
    (hpr : x.regs pReg = p) (ha : x.regs tmpA = base) (hb : x.regs tmpB = exp)
    (hfit : Fits ω (p * p + 4)) :
    ∃ y, ExecWithin ω modPowCode x y (9 * exp.size + 3) ∧
      y.regs tmpC = modPowAux p base exp 1 ∧ y.mem = x.mem := by
  have hp_le : p ≤ p * p := Nat.le_mul_self p
  let I (s : Data 28) : Prop :=
    s.regs tmpA < p ∧ s.regs tmpB ≤ exp ∧ s.regs tmpC < p ∧
    modPowAux p (s.regs tmpA) (s.regs tmpB) (s.regs tmpC) = modPowAux p base exp 1 ∧
    s.mem = x.mem
  let μ (s : Data 28) : ℕ := (s.regs tmpB).size
  refine WP.exists_execWithin ?_
  unfold modPowCode
  wram_exec * [ho]
  wram_loop_invariant I measure μ cost 7 [hz, ha, hb]
  · intro v m ⟨sha, shb, shc, heq, hmem⟩ hcond
    have hbne : v tmpB ≠ 0 := hcond.ne'
    have hca_le : v tmpC * v tmpA ≤ p * p := Nat.mul_le_mul shc.le sha.le
    have haa_le : v tmpA * v tmpA ≤ p * p := Nat.mul_le_mul sha.le sha.le
    have hca_mod : v tmpC * v tmpA % p < p := Nat.mod_lt _ (by omega)
    have haa_mod : v tmpA * v tmpA % p < p := Nat.mod_lt _ (by omega)
    have hand_le : v tmpB &&& 1 ≤ 1 := by
      rw [Nat.and_one_is_mod]
      omega
    have hshr_le : v tmpB >>> 1 ≤ exp := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]
      exact (Nat.div_le_self _ _).trans shb
    have hshr_size : (v tmpB >>> 1).size < (v tmpB).size := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]
      have := Nat.size_div_two_add_one hbne
      omega
    wram_exec * [modPowBody, ho, hpr]
    all_goals
      have hstep_eq : modPowAux p (v tmpA * v tmpA % p) (v tmpB >>> 1)
          (if v tmpB &&& 1 = 1 then v tmpC * v tmpA % p else v tmpC) =
          modPowAux p base exp 1 := by
        rw [← heq]
        conv_rhs => rw [modPowAux]
        simp only [hbne, ↓reduceIte]
      simp only [hc, ↓reduceIte] at hstep_eq
      refine ⟨⟨haa_mod, hshr_le, by first | exact hca_mod | exact shc, hstep_eq,
        by wram_simp [hmem]⟩, ?_⟩
      wram_simp [μ]
      exact hshr_size
  · intro v m ⟨_, _, _, heq, hmem⟩ hstop
    have h0 : v tmpB = 0 := by omega
    rw [h0, modPowAux] at heq
    simp only [↓reduceIte] at heq
    refine ⟨?_, heq, hmem⟩
    wram_simp [μ, hb]
    omega

end SliceAndModPow

/-! ## Row reduction, pivot search, and row insertion specifications -/

section RowSubroutines

variable {ω p w workBase rBase : ℕ}

private theorem reduceRowInnerCode_spec {pBase negF : ℕ} (x : Data 28)
    (hp : 0 < p) (hneg : negF < p)
    {row pivRow : Fin w → ℕ} (hrow_lt : ∀ j, row j < p) (hpiv_lt : ∀ j, pivRow j < p)
    (hdisj : rBase + w ≤ pBase ∨ pBase + w ≤ rBase)
    (hz : x.regs zero = 0) (ho : x.regs one = 1) (hpr : x.regs pReg = p) (hwr : x.regs wReg = w)
    (hrb : x.regs rowBase = rBase) (hpb : x.regs pivBase = pBase) (hnb : x.regs tmpB = negF)
    (hrow_mem : VecMem x.mem rBase w row) (hpiv_mem : VecMem x.mem pBase w pivRow)
    (hfit : Fits ω (p * p + max (rBase + w) (pBase + w) + 4)) :
    ∃ y, ExecWithin ω reduceRowInnerCode x y (11 * w + 3) ∧
      VecMem y.mem rBase w (fun j => (row j + negF * pivRow j) % p) ∧
      FrameOutside rBase (rBase + w) x.mem y.mem := by
  have hp_le : p ≤ p * p := Nat.le_mul_self p
  let P (k : ℕ) (s : Data 28) : Prop :=
    (∀ j : Fin w, s.mem (rBase + j.val) =
      if j.val < k then (row j + negF * pivRow j) % p else row j) ∧
    FrameOutside rBase (rBase + k) x.mem s.mem
  refine WP.exists_execWithin ?_
  unfold reduceRowInnerCode
  wram_exec * [hz]
  wram_loop_count P limit w cost 9 [hwr]
  · exact ⟨fun j => by simpa using hrow_mem j, fun _ _ => rfl⟩
  · intro k hk v m hk_eq ⟨hcur, hfr⟩
    let j₀ : Fin w := ⟨k, hk⟩
    have hpiv_val : m (pBase + k) = pivRow j₀ := (hfr (pBase + k) (by omega)).trans (hpiv_mem j₀)
    have hrow_val : m (rBase + k) = row j₀ := by simpa [j₀] using hcur j₀
    have hprod_le : row j₀ + negF * pivRow j₀ ≤ p * p :=
      calc row j₀ + negF * pivRow j₀ ≤ p + negF * p :=
            Nat.add_le_add (hrow_lt j₀).le (Nat.mul_le_mul_left negF (hpiv_lt j₀).le)
        _ = (negF + 1) * p := by ring
        _ ≤ p * p := Nat.mul_le_mul_right p hneg
    have hmod_lt : (row j₀ + negF * pivRow j₀) % p < p := Nat.mod_lt _ hp
    wram_exec * [reduceRowInnerBody, ho, hpr, hrb, hpb, hnb, hk_eq, hpiv_val, hrow_val]
    refine ⟨by wram_simp [hk_eq], fun j => ?_, fun a ha => by update_simp using hfr a (by omega)⟩
    rcases eq_or_ne j.val k with hjj | hne
    · have : j = j₀ := Fin.ext hjj
      subst this
      update_simp
    · update_simp [hcur j]
      grind
  · intro v m _ ⟨hcur, hfr⟩
    exact ⟨by omega, fun j => by simpa [j.isLt] using hcur j, hfr⟩

private theorem reduceRowOuterBody_spec (s : Data 28)
    (hp : 1 < p) (sc : CoreRegs p w workBase s)
    (srb : s.regs rowBase = rBase) (hlt : s.regs cReg < w)
    (spb : s.regs pivBase = workBase + 2 * w + w * w + s.regs cReg * w)
    (hrb_ge : workBase + 2 * w + 2 * (w * w) ≤ rBase)
    (hrb_le : rBase + w ≤ workBase + 2 * w + 3 * (w * w))
    {st : EchelonState w} {curRow : Fin w → ℕ}
    (hU_lt : ∀ i j, st.mat i j < p) (hcur_lt : ∀ j, curRow j < p)
    (hnh_mem : VecMem s.mem (workBase + w + w * w) w st.has)
    (hnu_mem : MatMem s.mem (workBase + 2 * w + w * w) w st.mat)
    (srow : VecMem s.mem rBase w curRow) (hfit : WordFit ω p w workBase) :
    ∃ z, ExecWithin ω reduceRowOuterBody s z (11 * w + 12) ∧
      z.regs pivBase = workBase + 2 * w + w * w + (s.regs cReg + 1) * w ∧
      z.regs cReg = s.regs cReg + 1 ∧
      VecMem z.mem rBase w (reduceRowStep p st curRow ⟨s.regs cReg, hlt⟩) ∧
      FrameOutside rBase (rBase + w) s.mem z.mem := by
  let c₀ : Fin w := ⟨s.regs cReg, hlt⟩
  have hcw_le : (s.regs cReg + 1) * w ≤ w * w := Nat.mul_le_mul_right w hlt
  have hcw_eq : s.regs cReg * w + w = (s.regs cReg + 1) * w := by ring
  have hnh_val : s.mem (workBase + w + w * w + s.regs cReg) = st.has c₀ := hnh_mem c₀
  have hrc_val : s.mem (rBase + s.regs cReg) = curRow c₀ := srow c₀
  have hrc_lt : curRow c₀ < p := hcur_lt c₀
  have hmod_lt : (p - curRow c₀) % p < p := Nat.mod_lt _ (by omega)
  have hp_le : p ≤ p * p := Nat.le_mul_self p
  refine WP.exists_execWithin ?_
  unfold reduceRowOuterBody
  wram_exec * [sc.hnh, sc.hone, sc.hp, sc.hw, srb, spb, hnh_val, hrc_val]
  · have hpiv_mem : VecMem s.mem (workBase + 2 * w + w * w + s.regs cReg * w) w
        (fun j => st.mat c₀ j) := fun j => hnu_mem c₀ j
    have hmax_le : max (rBase + w) (workBase + 2 * w + w * w + s.regs cReg * w + w) ≤
        workBase + 2 * w + 3 * (w * w) := max_le hrb_le (by nlinarith)
    wram_call (reduceRowInnerCode_spec (negF := (p - curRow c₀) % p) _
        (by omega) hmod_lt hcur_lt (hU_lt c₀) (Or.inr (by nlinarith))
        _ _ _ _ _ _ _ srow hpiv_mem (by wram_omega))
        framed [sc.hzero, sc.hone, sc.hp, sc.hw, srb, spb, hrc_val]
      with v₁ m₁ ⟨hz_row, hz_fr⟩
    wram_exec * [sc.hw, sc.hone, spb]
    refine ⟨?_, by wram_simp, ?_, by wram_simp [hz_fr]⟩
    · wram_simp
      ring
    · intro j
      rw [reduceRowStep_of_has_eq_one hc]
      wram_simp
      exact hz_row j
  · refine ⟨?_, by wram_simp, ?_, fun _ _ => rfl⟩
    · wram_simp
      ring
    · rw [reduceRowStep_of_has_ne_one hc]
      exact srow

private theorem reduceRowCode_spec (x : Data 28)
    (hp : 1 < p) (hcore : CoreRegs p w workBase x) (hrb : x.regs rowBase = rBase)
    (hrb_ge : workBase + 2 * w + 2 * (w * w) ≤ rBase)
    (hrb_le : rBase + w ≤ workBase + 2 * w + 3 * (w * w))
    {st : EchelonState w} {row : Fin w → ℕ}
    (hU_lt : ∀ i j, st.mat i j < p) (hrow_lt : ∀ j, row j < p)
    (hnh_mem : VecMem x.mem (workBase + w + w * w) w st.has)
    (hnu_mem : MatMem x.mem (workBase + 2 * w + w * w) w st.mat)
    (hrow_mem : VecMem x.mem rBase w row)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω reduceRowCode x y (11 * w * w + 14 * w + 4) ∧
      VecMem y.mem rBase w (reduceRowNat p st row) ∧
      FrameOutside rBase (rBase + w) x.mem y.mem := by
  let rowAt (k : ℕ) : Fin w → ℕ :=
    ((List.finRange w).take k).foldl (reduceRowStep p st) row
  have hrowAt_succ (k : ℕ) (hk : k < w) :
      rowAt (k + 1) = reduceRowStep p st (rowAt k) ⟨k, hk⟩ := by
    simp only [rowAt, List.take_succ_finRange hk, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
  have hrowAt_lt : ∀ k ≤ w, ∀ j : Fin w, rowAt k j < p := by
    intro k
    induction k with
    | zero => exact fun _ => hrow_lt
    | succ k ih =>
      intro hk j
      rw [hrowAt_succ k (by omega)]
      exact reduceRowStep_lt (ih (Nat.le_of_succ_le hk)) ⟨k, by omega⟩ j
  let P (k : ℕ) (s : Data 28) : Prop :=
    s.regs pivBase = workBase + 2 * w + w * w + k * w ∧
    VecMem s.mem rBase w (rowAt k) ∧ FrameOutside rBase (rBase + w) x.mem s.mem
  refine WP.exists_execWithin ?_
  unfold reduceRowCode
  wram_exec * [hcore.hzero, hcore.hnu]
  wram_loop_count P limit w cost (11 * w + 12) [hcore.hw]
  · exact ⟨by omega, hrow_mem, fun _ _ => rfl⟩
  · intro k hk v m hk_eq ⟨spb, srow, sfr⟩
    have hk' : (Data.havoc reduceRowOuterBody
        ((x.set cReg 0).set pivBase (workBase + 2 * w + w * w)) v m).regs cReg = k := by
      wram_simp [hk_eq]
    wram_call (reduceRowOuterBody_spec _ hp (by struct_frame hcore) (by wram_simp [hrb])
        (hk' ▸ hk) (by wram_simp [spb, hk_eq]) hrb_ge hrb_le hU_lt (hrowAt_lt k hk.le)
        (by simpa only [Data.havoc_mem] using vecMem_frame hnh_mem sfr (Or.inl (by omega)))
        (by simpa only [Data.havoc_mem] using matMem_frame hnu_mem sfr (Or.inl (by omega)))
        (by simpa only [Data.havoc_mem] using srow) hfit)
      with z ⟨hz_pb, hz_c, hz_row, hz_fr⟩
    wram_simp [hk_eq] at hz_pb hz_c hz_row hz_fr
    exact ⟨le_rfl, hz_c, hz_pb, hrowAt_succ k hk ▸ hz_row, fun a ha => by grind⟩
  · intro v m _ ⟨_, yrow, yfr⟩
    have htake_w : (List.finRange w).take w = List.finRange w := List.take_of_length_le (by simp)
    exact ⟨by nlinarith, by simpa only [rowAt, htake_w, reduceRowNat] using yrow, yfr⟩

private theorem findPivotCode_spec (x : Data 28)
    (hcore : CoreRegs p w workBase x) (hrb : x.regs rowBase = rBase)
    (hrb_le : rBase + w ≤ workBase + 2 * w + 3 * (w * w))
    {row : Fin w → ℕ} (hrow_mem : VecMem x.mem rBase w row)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω findPivotCode x y (9 * w + 5) ∧
      (match firstNonzero? w row with
        | none => y.regs tmpC = 0
        | some piv => y.regs tmpC = 1 ∧ y.regs tmpA = piv.val) ∧
      y.mem = x.mem := by
  let foundAt (k : ℕ) : Option (Fin w) :=
    ((List.finRange w).take k).find? fun c => decide (row c ≠ 0)
  let P (k : ℕ) (s : Data 28) : Prop :=
    s.mem = x.mem ∧
    match foundAt k with
    | none => s.regs tmpC = 0
    | some piv => s.regs tmpC = 1 ∧ s.regs tmpA = piv.val
  refine WP.exists_execWithin ?_
  unfold findPivotCode
  wram_exec * [hcore.hzero]
  wram_loop_count P limit w cost 7 [hcore.hw]
  · simp [foundAt]
  · intro k hk v m hk_eq ⟨smem, hfound⟩
    let c₀ : Fin w := ⟨k, hk⟩
    have hval : m (rBase + k) = row c₀ := smem ▸ hrow_mem c₀
    have hfound_succ : foundAt (k + 1) =
        match foundAt k with
        | some piv => some piv
        | none => if row c₀ ≠ 0 then some c₀ else none := by
      simp only [foundAt, List.take_succ_finRange hk, List.find?_append]
      cases ((List.finRange w).take k).find? fun c => decide (row c ≠ 0) with
      | some piv => rfl
      | none =>
        simp only [Option.none_or, List.find?_cons, List.find?_nil]
        by_cases h0 : row c₀ ≠ 0 <;> simp [h0, c₀]
    wram_exec * [findPivotBody, hcore.hzero, hcore.hone, hrb, hk_eq, hval]
    all_goals
      refine ⟨by wram_simp [hk_eq], by wram_simp [smem], ?_⟩
      rw [hfound_succ]
      cases hf : foundAt k with
      | none =>
        rw [hf] at hfound
        first
        | exact absurd hfound hc
        | (have hne : row c₀ ≠ 0 := by omega
           rw [ite_eq_left hne]
           exact ⟨by wram_simp, by wram_simp [hk_eq, c₀]⟩)
        | (have hz : row c₀ = 0 := by omega
           rw [ite_eq_right (not_not.mpr hz)]
           wram_simp [hfound])
      | some piv =>
        rw [hf] at hfound
        first
        | omega
        | exact ⟨by wram_simp [hfound.1], by wram_simp [hfound.2]⟩
  · intro v m _ ⟨ymem, yfound⟩
    have htake_w : (List.finRange w).take w = List.finRange w := List.take_of_length_le (by simp)
    exact ⟨by omega, by simpa only [foundAt, htake_w, firstNonzero?] using yfound, ymem⟩

private theorem normRowLoop_spec {inv : ℕ} (m : Data 28)
    (hp : 1 < p) (hmc : CoreRegs p w workBase m) (hm_rb : m.regs rowBase = rBase)
    (piv : Fin w) (hm_pb : m.regs pivBase = workBase + 2 * w + w * w + piv.val * w)
    (hm_j : m.regs jReg = 0) (hm_inv : m.regs tmpC = inv) (hinv_lt : inv < p)
    (hrb_ge : workBase + 2 * w + 2 * (w * w) ≤ rBase)
    (hrb_le : rBase + w ≤ workBase + 2 * w + 3 * (w * w))
    {st : EchelonState w} {row : Fin w → ℕ}
    (hrow_lt : ∀ j, row j < p)
    (hnh_mem : VecMem m.mem (workBase + w + w * w) w st.has)
    (hnu_mem : MatMem m.mem (workBase + 2 * w + w * w) w st.mat)
    (hrow_mem : VecMem m.mem rBase w row) (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω (.loop (.lt jReg wReg) normRowBody) m y (9 * w + 2) ∧
      VecMem y.mem (workBase + w + w * w) w st.has ∧
      MatMem y.mem (workBase + 2 * w + w * w) w
        (Matrix.of fun i j => if i = piv then (row j * inv) % p else st.mat i j) ∧
      FrameOutside (workBase + 2 * w + w * w) (workBase + 2 * w + 2 * (w * w)) m.mem y.mem := by
  have hpiv_mul_le : (piv.val + 1) * w ≤ w * w := Nat.mul_le_mul_right w piv.isLt
  have hp_le : p ≤ p * p := Nat.le_mul_self p
  let P (k : ℕ) (s : Data 28) : Prop :=
    VecMem s.mem (workBase + w + w * w) w st.has ∧
    (∀ i j : Fin w, s.mem (workBase + 2 * w + w * w + i.val * w + j.val) =
      if i = piv ∧ j.val < k then (row j * inv) % p else st.mat i j) ∧
    FrameOutside (workBase + 2 * w + w * w) (workBase + 2 * w + 2 * (w * w)) m.mem s.mem
  refine WP.exists_execWithin ?_
  wram_loop_count P limit w cost 7 [hmc.hw, hm_j]
  · exact ⟨hnh_mem, fun i j => by simpa using hnu_mem i j, fun _ _ => rfl⟩
  · intro k hk v mem hk_eq ⟨snh, snu, sfr⟩
    let j₀ : Fin w := ⟨k, hk⟩
    have hrow_j : mem (rBase + k) = row j₀ := (sfr (rBase + k) (by omega)).trans (hrow_mem j₀)
    have hmul_le : row j₀ * inv ≤ p * p := Nat.mul_le_mul (hrow_lt j₀).le hinv_lt.le
    have hmod_lt : row j₀ * inv % p < p := Nat.mod_lt _ (by omega)
    have hlt_addr := List.mul_add_lt_sq piv.isLt hk
    wram_exec * [normRowBody, hmc.hp, hmc.hone, hm_rb, hm_pb, hm_inv, hk_eq, hrow_j]
    refine ⟨by wram_simp [hk_eq], fun c => by update_simp using snh c, fun i j => ?_,
      fun a ha => by update_simp using sfr a ha⟩
    by_cases hij : i = piv ∧ j.val = k
    · obtain ⟨rfl, hjeq⟩ := hij
      have : j = j₀ := Fin.ext hjeq
      subst this
      update_simp
    · have hne : ¬(i.val = piv.val ∧ j.val = k) := by grind
      update_simp [snu i j]
      grind
  · intro v mem _ ⟨ynh, ynu, yfr⟩
    exact ⟨by omega, ynh, fun i j => by simpa [j.isLt] using ynu i j, yfr⟩

private theorem insertPivotCode_spec (x : Data 28)
    (hp : 1 < p) (hcore : CoreRegs p w workBase x) (hrb : x.regs rowBase = rBase)
    (hrb_ge : workBase + 2 * w + 2 * (w * w) ≤ rBase)
    (hrb_le : rBase + w ≤ workBase + 2 * w + 3 * (w * w))
    {st : EchelonState w} {row : Fin w → ℕ}
    (hrow_lt : ∀ j, row j < p) (piv : Fin w) (hpiv_reg : x.regs tmpA = piv.val)
    (hnh_mem : VecMem x.mem (workBase + w + w * w) w st.has)
    (hnu_mem : MatMem x.mem (workBase + 2 * w + w * w) w st.mat)
    (hrow_mem : VecMem x.mem rBase w row)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω insertPivotCode x y (9 * w + 9 * (Nat.log 2 p + 1) + 14) ∧
      VecMem y.mem (workBase + w + w * w) w (Function.update st.has piv 1) ∧
      MatMem y.mem (workBase + 2 * w + w * w) w
        (Matrix.of fun i j =>
          if i = piv then (row j * modPowAux p (row piv) (p - 2) 1) % p else st.mat i j) ∧
      FrameOutside (workBase + w + w * w) (workBase + 2 * w + 2 * (w * w)) x.mem y.mem := by
  have hpiv_mul_le : (piv.val + 1) * w ≤ w * w := Nat.mul_le_mul_right w piv.isLt
  have hpiv_w_le : piv.val * w ≤ w * w := by nlinarith
  have hrow_piv_mem :
      (Function.update x.mem (workBase + w + w * w + piv.val) 1) (rBase + piv.val) = row piv := by
    update_simp using hrow_mem piv
  refine WP.exists_execWithin ?_
  unfold insertPivotCode
  wram_exec * [hcore.hnh, hcore.hone, hcore.hw, hcore.hnu, hcore.hp, hrb, hpiv_reg, hrow_piv_mem]
  let inv := modPowAux p (row piv) (p - 2) 1
  have hinv_lt : inv < p := modPowAux_lt hp (row piv) (p - 2) 1 hp
  wram_call (modPowCode_spec _ hp (hrow_lt piv) (Nat.sub_le p 2) _ _ _ _ _ (by wram_omega))
      framed [hcore.hzero, hcore.hone, hcore.hp, Data.write_mem, hrow_piv_mem, hrow_mem piv]
    with v₁ m₁ ⟨hm_inv, hm_mem⟩
  wram_exec * [hcore.hzero]
  have hm_nh : VecMem m₁ (workBase + w + w * w) w (Function.update st.has piv 1) := fun c => by
    rw [hm_mem]
    by_cases hcp : c = piv
    · subst hcp
      simp
    · update_simp using hnh_mem c
  have hm_nu : MatMem m₁ (workBase + 2 * w + w * w) w st.mat := fun i j => by
    update_simp [hm_mem] using hnu_mem i j
  have hm_row : VecMem m₁ rBase w row := fun j => by
    update_simp [hm_mem] using hrow_mem j
  let st1 : EchelonState w := { has := Function.update st.has piv 1, mat := st.mat }
  wram_call (normRowLoop_spec (st := st1) _ hp (by struct_frame hcore) _ piv _ _ _ hinv_lt
      hrb_ge hrb_le hrow_lt _ _ _ hfit)
      framed [hrb, hm_inv, inv]
    with v₂ m₂ ⟨ynh, ynu, yfr⟩
  have hsize_le : (p - 2).size ≤ Nat.log 2 p + 1 :=
    Nat.size_le.mpr (lt_of_le_of_lt (Nat.sub_le p 2) (Nat.lt_pow_succ_log_self Nat.one_lt_two p))
  refine ⟨by omega, ynh, ynu, fun a ha => ?_⟩
  rw [yfr a (by omega), hm_mem, Function.update_of_ne (by omega)]

/-- Base instruction cost of reducing and scanning a single row in `insertRowCode`. -/
@[expose, local wram_arith] def rowBaseTime (w : ℕ) : ℕ := 11 * w * w + 23 * w + 13

/-- Additional instruction cost paid only when `insertRowCode` installs a new pivot row. -/
@[expose, local wram_arith] def pivExtraTime (p w : ℕ) : ℕ := 9 * w + 9 * (Nat.log 2 p + 1) + 15

theorem insertRowCode_spec (x : Data 28)
    (hprime : p.Prime) (hcore : CoreRegs p w workBase x) (hrb : x.regs rowBase = rBase)
    (hrb_ge : workBase + 2 * w + 2 * (w * w) ≤ rBase)
    (hrb_le : rBase + w ≤ workBase + 2 * w + 3 * (w * w))
    {st : EchelonState w} (hsh : EchelonShape p st)
    {row : Fin w → ℕ} (hrow_lt : ∀ j, row j < p)
    (hnh_mem : VecMem x.mem (workBase + w + w * w) w st.has)
    (hnu_mem : MatMem x.mem (workBase + 2 * w + w * w) w st.mat)
    (hrow_mem : VecMem x.mem rBase w row)
    (hfit : WordFit ω p w workBase) :
    ∃ y, ExecWithin ω insertRowCode x y
        (rowBaseTime w +
          (pivotCount (insertRowNat p st row).has - pivotCount st.has) * pivExtraTime p w) ∧
      VecMem y.mem (workBase + w + w * w) w (insertRowNat p st row).has ∧
      MatMem y.mem (workBase + 2 * w + w * w) w (insertRowNat p st row).mat ∧
      FrameOutside (workBase + w + w * w) (workBase + 2 * w + 3 * (w * w)) x.mem y.mem ∧
      FrameOutside rBase (rBase + w)
        (fun a => if workBase + 2 * w + 2 * (w * w) ≤ a ∧ a < workBase + 2 * w + 3 * (w * w)
          then x.mem a else y.mem a) y.mem := by
  have hp1 : 1 < p := hprime.one_lt
  obtain ⟨hr_lt, _, _⟩ := reduceRowNat_spec hsh hrow_lt
  obtain ⟨_, _, hcnt_match⟩ := echelonShape_insertRowNat hprime hsh hrow_lt
  refine WP.exists_execWithin ?_
  unfold insertRowCode
  wram_call (reduceRowCode_spec x hp1 hcore hrb hrb_ge hrb_le hsh.mat_lt hrow_lt
      hnh_mem hnu_mem hrow_mem hfit) framed
    with v₁ m₁ ⟨hz1_row, hz1_fr⟩
  have hz1_nh : VecMem m₁ (workBase + w + w * w) w st.has :=
    vecMem_frame hnh_mem hz1_fr (Or.inl (by omega))
  have hz1_nu : MatMem m₁ (workBase + 2 * w + w * w) w st.mat :=
    matMem_frame hnu_mem hz1_fr (Or.inl (by omega))
  wram_call (findPivotCode_spec _ (by struct_frame hcore) _ hrb_le _ hfit)
      framed [hrb]
    with v₂ m₂ ⟨hz2_find, hz2_mem⟩
  cases hfn : firstNonzero? w (reduceRowNat p st row) with
  | none =>
    rw [hfn] at hz2_find hcnt_match
    wram_exec * [hz2_find, hcore.hone]
    simp only [insertRowNat_of_firstNonzero?_none hfn, Data.set_mem, Data.havoc_mem, hz2_mem]
    refine ⟨by wram_omega, hz1_nh, hz1_nu, fun a ha => by grind, fun a ha => by grind⟩
  | some piv =>
    rw [hfn] at hz2_find hcnt_match
    wram_exec * [hz2_find.1, hcore.hone]
    wram_call (insertPivotCode_spec _ hp1 (by struct_frame hcore) _ hrb_ge hrb_le
        hr_lt piv _ _ _ _ hfit)
        framed [hrb, hz2_find.2, hz2_mem]
      with v₃ m₃ ⟨hz3_nh, hz3_nu, hz3_fr⟩
    simp only [insertRowNat_has_of_firstNonzero?_some hfn,
      insertRowNat_mat_of_firstNonzero?_some hfn] at hcnt_match ⊢
    have hdiff : pivotCount (Function.update st.has piv 1) - pivotCount st.has = 1 := by omega
    refine ⟨?_, hz3_nh, hz3_nu, fun a ha => by grind, fun a ha => by grind⟩
    rw [hdiff]
    wram_omega

end RowSubroutines

end Cslib.Algorithms.WordRAM.ROABP.Internal
