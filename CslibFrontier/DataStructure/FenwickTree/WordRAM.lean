/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.FenwickTree.Basic
public import CslibFrontier.DataStructure.WordRAM.StateTransition
public import CslibFrontier.DataStructure.WordRAM.SubroutineHelpers
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.MemoryView
import CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc
import Mathlib.Tactic.FinCases

/-!
# Word-RAM Fenwick Trees (Binary Indexed Trees)

This module implements Fenwick trees (`[Fenwick1994]`, pp. 328–332) as fixed bounded-word machine
programs over `Cslib.WordRAM.Basis.exact` (lifted to `Basis.standard` via
`StateTransitionImpl.toStandard`), realizing dynamic prefix sums (`PrefixSums.Op ℕ`,
`PrefixSums.step`) in exact `n` words of memory `[base, base + n)` for any length `n`:

* **Bitwise lowest-set-bit stepping (`and_pred_eq_sub_lowbit`, `sub_and_pred_eq_lowbit`):** on
  unsigned naturals, `m &&& (m - 1) = m - lowbit m` clears the lowest set bit without word-width
  masks, and `m - (m &&& (m - 1)) = lowbit m` isolates it in `O(1)` exact-basis instructions with
  every intermediate value `≤ m`.
* **Overflow-free parent bounds:** upward updates and immediate-parent construction compare
  `n - m < lowbit m` before computing `m + lowbit m`, requiring only `Fits w (base + n)` rather
  than `Fits w (base + 2 * n)`.
* **Logarithmic operations (`opCode`, `impl`, `implStandard`, `certificate`):** a single fixed
  12-register `SubroutineCode .exact 12 1` serves both point increments (`add pos δ`) and prefix
  queries (`sum len`, clamped to `n`) within `13 * Nat.clog 2 (s.length + 1) + 10` body
  instructions (`+ 2` with canonical result recoding and `halt` in `DynamicCertificate`).
* **Linear initialization (`initClear_exec`, `buildCode`, `buildCode_spec`):** dirty-memory zero
  initialization runs in `4 * n + 9` instructions via `SubroutineBase.initClear_exec` (`3`
  instructions on fresh zeroed memory via `initFresh_exec`), and in-place immediate-parent
  propagation `buildCode` converts raw array entries `s` in `[base, base + s.length)` into a valid
  Fenwick tree (`ofList s`) in at most `17 * s.length + 5` exact-basis instructions whenever
  `Fits w s.sum`.

## Main definitions

* `Cslib.DataStructure.FenwickTree.WordRAM.spec`: dynamic prefix-sum `StateTransitionSpec` on
  `List ℕ` with word-width admissibility `valid w`.
* `Cslib.DataStructure.FenwickTree.WordRAM.treeOfMem`, `Rep`: view of `[base, base + n)` as a
  `FenwickTree ℕ` and bounded machine representation invariant.
* `Cslib.DataStructure.FenwickTree.WordRAM.queryLoop`, `updateLoop`, `opCode`, `subroutineCode`:
  exact-basis structured loops, dispatcher, and relocatable `SubroutineCode .exact 12 1`.
* `Cslib.DataStructure.FenwickTree.WordRAM.buildCode`: `O(n)` in-place immediate-parent Fenwick
  tree construction over `Basis.exact`.
* `Cslib.DataStructure.FenwickTree.WordRAM.impl`, `implStandard`, `recoding`, `certificate`:
  `WordRAM.StateTransitionImpl` certificates over `Basis.exact` and `Basis.standard` and standalone
  `DynamicCertificate`.

## Main results

* `Cslib.DataStructure.FenwickTree.and_pred_eq_sub_lowbit`, `sub_and_pred_eq_lowbit`: unsigned
  bitwise identities `m &&& (m - 1) = m - lowbit m` and `m - (m &&& (m - 1)) = lowbit m`.
* `Cslib.DataStructure.FenwickTree.WordRAM.queryLoop_spec`, `updateLoop_spec`, `opCode_spec`:
  logarithmic instruction bounds and memory framing for prefix queries and point increments.
* `Cslib.DataStructure.FenwickTree.WordRAM.buildCode_spec`: in-place immediate-parent construction
  establishes `Rep` for `s` (matching `ofList s`) in at most `17 * s.length + 5` instructions.
* `Cslib.DataStructure.FenwickTree.WordRAM.instruction_bound`, `totalCost_charge`, `client_spec`:
  `13 * Nat.clog 2 (s.length + 1) + 12` per-operation `DynamicProgram` instruction bound and
  adaptive-client execution theorem.

## References

* [P. M. Fenwick, *A New Data Structure for Cumulative Frequency Tables*, pp. 328–332][Fenwick1994]
-/

@[expose] public section

namespace Cslib.DataStructure.FenwickTree

/-! ## Unsigned bitwise `lowbit` identities -/

/-- Clearing the lowest set bit via `m &&& (m - 1)` equals `m - lowbit m` for every `m : ℕ`. -/
theorem and_pred_eq_sub_lowbit (m : ℕ) : m &&& (m - 1) = m - lowbit m := by
  fun_induction lowbit m with
  | case1 => simp only [Nat.zero_sub, Nat.and_zero]
  | case2 m _ hodd =>
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and]
    cases i <;> simp [Nat.testBit_zero, Nat.testBit_succ, hodd,
      show (m - 1) % 2 = 0 by omega, show (m - 1) / 2 = m / 2 by omega]
  | case3 m _ hodd ih =>
    have hle := lowbit_le (m / 2)
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and]
    cases i <;> simp [Nat.testBit_zero, Nat.testBit_succ,
      show m % 2 = 0 by omega, show (m - 2 * lowbit (m / 2)) % 2 = 0 by omega,
      show (m - 1) / 2 = m / 2 - 1 by omega,
      show (m - 2 * lowbit (m / 2)) / 2 = m / 2 - lowbit (m / 2) by omega, ← Nat.testBit_and, ih]

/-- Isolating the lowest set bit via `m - (m &&& (m - 1))` equals `lowbit m` for every `m : ℕ`. -/
theorem sub_and_pred_eq_lowbit (m : ℕ) : m - (m &&& (m - 1)) = lowbit m :=
  and_pred_eq_sub_lowbit m ▸ Nat.sub_sub_self (lowbit_le m)

namespace WordRAM

open Cslib.WordRAM Cslib.DataStructure

/-! ## Word-bounded dynamic prefix-sum specification -/

/-- Word-fit admissibility for `PrefixSums.Op ℕ` at word width `w`: operation arguments fit in a
`w`-bit word, and an in-bounds increment `add pos δ` keeps the total sum below `2 ^ w`. -/
def valid (w : ℕ) (s : List ℕ) : PrefixSums.Op ℕ → Prop
  | .add pos δ => Fits w pos ∧ Fits w δ ∧ (pos < s.length → Fits w (s.sum + δ))
  | .sum len => Fits w len

/-- Dynamic prefix sums on `List ℕ` restricted to `w`-bit fitting operations (`PrefixSums.step`). -/
abbrev spec (w : ℕ) : StateTransitionSpec :=
  StateTransitionSpec.ofFn
    (State := List ℕ) (Op := PrefixSums.Op ℕ) (Result := PrefixSums.Op.Result ℕ)
    PrefixSums.step (valid w)

private theorem sum_addAt_of_lt {s : List ℕ} {pos : ℕ} (δ : ℕ) (hpos : pos < s.length) :
    (PrefixSums.addAt s pos δ).sum = s.sum + δ := by
  have h := congrArg List.sum (List.take_append_drop pos s)
  rw [List.drop_eq_getElem_cons hpos, List.sum_append, List.sum_cons] at h
  simp only [PrefixSums.addAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos,
    Option.getD_some, List.set_eq_take_append_cons_drop, hpos, ↓reduceIte,
    List.sum_append, List.sum_cons]
  omega

/-! ## Memory view as a `FenwickTree ℕ` -/

/-- Extract the `n`-word region `[base, base + n)` of Word-RAM memory as a `FenwickTree ℕ`. -/
def treeOfMem (base n : ℕ) (mem : ℕ → ℕ) : FenwickTree ℕ :=
  ⟨Array.ofFn fun i : Fin n => mem (base + i.val)⟩

@[simp]
theorem size_treeOfMem (base n : ℕ) (mem : ℕ → ℕ) :
    (treeOfMem base n mem).size = n := by
  simp only [FenwickTree.size, treeOfMem, Array.size_ofFn]

@[simp]
theorem size_tree_treeOfMem (base n : ℕ) (mem : ℕ → ℕ) :
    (treeOfMem base n mem).tree.size = n := by
  simp only [treeOfMem, Array.size_ofFn]

@[simp]
theorem getElem_treeOfMem (base n : ℕ) (mem : ℕ → ℕ) (i : ℕ)
    (hi : i < (treeOfMem base n mem).tree.size) :
    (treeOfMem base n mem).tree[i] = mem (base + i) := by
  simp only [treeOfMem, Array.getElem_ofFn]

theorem treeOfMem_congr {base n : ℕ} {mem mem' : ℕ → ℕ}
    (h : ∀ a ∈ (Block.mk base n).footprint, mem' a = mem a) :
    treeOfMem base n mem' = treeOfMem base n mem :=
  congrArg FenwickTree.mk <| Array.ext (by simp) fun i hi _ => by
    simpa only [Array.getElem_ofFn] using
      h (base + i) (Cslib.DataStructure.WordRAM.mem_block_footprint_add (by simpa using hi))

theorem treeOfMem_zeros {base n : ℕ} {mem : ℕ → ℕ}
    (hzero : ∀ a ∈ (Block.mk base n).footprint, mem a = 0) :
    treeOfMem base n mem = FenwickTree.zeros n :=
  congrArg FenwickTree.mk <| Array.ext (by simp) fun i hi _ => by
    simpa only [Array.getElem_ofFn, Array.getElem_replicate] using
      hzero (base + i) (Cslib.DataStructure.WordRAM.mem_block_footprint_add (by simpa using hi))

theorem tree_treeOfMem_update_add {base n idx v : ℕ} {mem : ℕ → ℕ} :
    (treeOfMem base n (Function.update mem (base + idx) (mem (base + idx) + v))).tree =
      (treeOfMem base n mem).tree.modify idx (· + v) := by
  refine Array.ext (by simp) fun i hi _ => ?_
  simp only [getElem_treeOfMem, Array.getElem_modify, Function.update_apply]
  by_cases heq : idx = i
  · subst heq
    simp only [↓reduceIte]
  · rw [ite_eq_right (by omega), ite_eq_right heq]

/-! ## Register assignment and machine programs -/

namespace Reg
/-- Persistent bump-pointer frontier register (`base + n` after initialization). -/
abbrev rFrontier : Fin 12 := 0
/-- Persistent base address of `[base, base + n)`. -/
abbrev rBase : Fin 12 := 1
/-- Persistent array length `n`. -/
abbrev rLen : Fin 12 := 2
/-- Operation tag (`0` for `add`, nonzero for `sum`). -/
abbrev rTag : Fin 12 := 3
/-- Operation `pos` (for `add`) or `len` (for `sum`). -/
abbrev rPos : Fin 12 := 4
/-- Operation increment `δ` (for `add`). -/
abbrev rDelta : Fin 12 := 5
/-- Query accumulator / output register (`curReg` during `initClear`). -/
abbrev rAns : Fin 12 := 6
/-- Traversal index register (`1`-based node `m` or `0`-based counter in `buildCode`). -/
abbrev rIdx : Fin 12 := 7
/-- Constant `0` scratch (`zeroReg` during `initClear`). -/
abbrev rZero : Fin 12 := 8
/-- Constant `1` scratch (`oneReg` during `initClear`). -/
abbrev rOne : Fin 12 := 9
/-- Bitwise / address scratch 1. -/
abbrev rTmp1 : Fin 12 := 10
/-- Address / value scratch 2. -/
abbrev rTmp2 : Fin 12 := 11
end Reg

open Reg

/-- Concrete Fenwick-tree representation invariant at `[base, base + n)` and word width `w`. -/
structure Rep (b n w : ℕ) (s : List ℕ) (x : Data 12) : Prop where
  /-- All registers and memory words fit in `w` bits. -/
  bounded : x.Bounded w
  /-- Persistent base register holds `b`. -/
  base_eq : x.regs rBase = b
  /-- Persistent size register holds `n`. -/
  size_eq : x.regs rLen = n
  /-- Total sum of `s` fits in `w` bits (so no prefix or Fenwick interval sum overflows). -/
  sum_fits : Fits w s.sum
  /-- `[b, b + n)` forms the unique valid Fenwick tree for `s`. -/
  valid_tree : Valid (treeOfMem b n x.mem) s

theorem Rep.length_eq {b n w : ℕ} {s : List ℕ} {x : Data 12} (hr : Rep b n w s x) :
    s.length = n := by
  simpa only [size_treeOfMem] using hr.valid_tree.size_eq.symm

/-! ### Downward prefix-query loop (`queryLoop`) -/

/-- Single downward Fenwick query step: adds `mem[rBase + (rIdx - 1)]` to `rAns` and clears the
lowest set bit of `rIdx` (`rIdx ← rIdx &&& (rIdx - 1)`). -/
def queryBody : Code .exact 12 := ram_exact[
  rTmp1 ← rIdx - rOne;
  rTmp2 ← rBase + rTmp1;
  rTmp2 ← *rTmp2;
  rAns ← rAns + rTmp2;
  rIdx ← rIdx &&& rTmp1 ]

/-- Downward Fenwick prefix-query loop (`while 0 < rIdx`). -/
def queryLoop : Code .exact 12 := ram_exact[while rZero < rIdx do [⟪queryBody⟫]]

/-- `queryLoop` accumulates `(s.take m).sum` into `rAns` in `7 * (downChain m).length + 2`
instructions (`≤ 7 * Nat.clog 2 (n + 1) + 2`), preserving memory and persistent registers. -/
theorem queryLoop_spec {w b n m a : ℕ} {s : List ℕ} {x : Data 12}
    (hvt : Valid (treeOfMem b n x.mem) s)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1) (hb : x.regs rBase = b)
    (hm_reg : x.regs rIdx = m) (ha_reg : x.regs rAns = a)
    (hm_le : m ≤ n)
    (hfit_addr : Fits w (b + n))
    (hfit_sum : Fits w (a + (s.take m).sum)) :
    ∃ y, ExecWithin w queryLoop x y (7 * (downChain m).length + 2) ∧
      y.regs rAns = a + (s.take m).sum ∧
      y.regs rBase = b ∧
      y.regs rLen = x.regs rLen ∧
      y.regs rFrontier = x.regs rFrontier ∧
      y.mem = x.mem := by
  refine WP.exists_execWithin ?_
  unfold queryLoop
  wram_loop_invariant (fun z => z.regs rIdx ≤ n ∧
      z.regs rAns + (s.take (z.regs rIdx)).sum = a + (s.take m).sum ∧ z.mem = x.mem)
    measure (fun z => (downChain (z.regs rIdx)).length) cost 5 [hz, ho, hb, hm_reg, ha_reg]
  · intro v mem ⟨hk_le, hacc, hmem⟩ hpos
    have hcell :
        mem (b + (v rIdx - 1)) = ((s.take (v rIdx)).drop (v rIdx - lowbit (v rIdx))).sum := by
      simpa only [hmem, getElem_treeOfMem] using hvt.2 (v rIdx) hpos (by simpa using hk_le)
    have hsplit := congrArg List.sum
      (List.take_append_drop (v rIdx - lowbit (v rIdx)) (s.take (v rIdx)))
    rw [List.take_take, Nat.min_eq_left (Nat.sub_le _ _), List.sum_append] at hsplit
    have hfit_step : Fits w (v rAns + mem (b + (v rIdx - 1))) := by fits
    wram_exec * [queryBody, ho, hb, hfit_step]
    wram_simp [and_pred_eq_sub_lowbit (v rIdx)]
    refine ⟨⟨by omega, by omega, hmem⟩, ?_⟩
    conv_rhs => rw [downChain, dite_eq_left hpos, List.length_cons]
    omega
  · intro v mem ⟨_, hacc, hmem⟩ hstop
    exact ⟨by omega,
      by simpa only [show v rIdx = 0 by omega, List.take_zero, List.sum_nil, add_zero] using hacc,
      hmem⟩

/-! ### Upward point-update loop (`updateLoop`) -/

/-- Single upward Fenwick update step: adds `rDelta` to `mem[rBase + (rIdx - 1)]`, isolates
`lb = lowbit rIdx` via `rIdx - (rIdx &&& (rIdx - 1))`, and either exits (`rIdx ← 0`) when
`rLen - rIdx < lb` or advances `rIdx ← rIdx + lb`. -/
def updateBody : Code .exact 12 := ram_exact[
  rTmp1 ← rIdx - rOne;
  rTmp2 ← rBase + rTmp1;
  rAns ← *rTmp2;
  rAns ← rAns + rDelta;
  *rTmp2 ← rAns;
  rTmp1 ← rIdx &&& rTmp1;
  rTmp1 ← rIdx - rTmp1;
  rTmp2 ← rLen - rIdx;
  if rTmp2 < rTmp1 then [rIdx ← #0] else [rIdx ← rIdx + rTmp1] ]

/-- Upward Fenwick point-update loop (`while 0 < rIdx`). -/
def updateLoop : Code .exact 12 := ram_exact[while rZero < rIdx do [⟪updateBody⟫]]

/-- `updateLoop` performs `addLoop n m δ` in-place on `[b, b + n)` in at most
`13 * (upChain n m).length + 2` instructions (`≤ 13 * Nat.clog 2 (n + 1) + 2`), preserving
outside memory and persistent registers. -/
theorem updateLoop_spec {w b n m δ S : ℕ} {x : Data 12}
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1) (hb : x.regs rBase = b) (hsz : x.regs rLen = n)
    (hm_reg : x.regs rIdx = m) (hd_reg : x.regs rDelta = δ)
    (hm_pos : 0 < m) (hm_le : m ≤ n)
    (hfit_addr : Fits w (b + n))
    (hfit_sum : Fits w (S + δ))
    (hcells : ∀ k, m ≤ k → k ≤ n → x.mem (b + (k - 1)) ≤ S) :
    ∃ y, ExecWithin w updateLoop x y (13 * (upChain n m).length + 2) ∧
      (treeOfMem b n y.mem).tree = addLoop n m δ (treeOfMem b n x.mem).tree ∧
      Modifies (Block.mk b n).footprint x.mem y.mem ∧
      y.regs rBase = b ∧
      y.regs rLen = n ∧
      y.regs rFrontier = x.regs rFrontier := by
  refine WP.exists_execWithin ?_
  unfold updateLoop
  wram_loop_invariant (fun z => z.regs rIdx ≤ n ∧
      addLoop n (z.regs rIdx) δ (treeOfMem b n z.mem).tree =
        addLoop n m δ (treeOfMem b n x.mem).tree ∧
      Modifies (Block.mk b n).footprint x.mem z.mem ∧
      (z.regs rIdx = 0 ∨
        (0 < z.regs rIdx ∧ ∀ k, z.regs rIdx ≤ k → k ≤ n → z.mem (b + (k - 1)) ≤ S)))
    measure (fun z => (upChain n (z.regs rIdx)).length) cost 11 [hz, ho, hb, hsz, hm_reg, hd_reg]
  · exact ⟨hm_le, Modifies.refl _ _, Or.inr ⟨hm_pos, hcells⟩⟩
  · intro v mem ⟨hk_le, htree, hmod, hcs⟩ hpos
    have hcs := (hcs.resolve_left (by omega)).2
    have hlb_pos := lowbit_pos hpos
    have hand_eq := and_pred_eq_sub_lowbit (v rIdx)
    have hlb_eq : v rIdx - (v rIdx - lowbit (v rIdx)) = lowbit (v rIdx) :=
      Nat.sub_sub_self (lowbit_le _)
    have := hcs (v rIdx) le_rfl hk_le
    have hfit_val : Fits w (mem (b + (v rIdx - 1)) + δ) := by fits
    have hchain :
        (upChain n (v rIdx)).length = (upChain n (v rIdx + lowbit (v rIdx))).length + 1 := by
      rw [upChain, dite_eq_left ⟨hpos, hk_le⟩, List.length_cons]
    have hadd : addLoop n (v rIdx) δ (treeOfMem b n mem).tree =
        addLoop n (v rIdx + lowbit (v rIdx)) δ
          ((treeOfMem b n mem).tree.modify (v rIdx - 1) (· + δ)) := by
      rw [addLoop, dite_eq_left ⟨hpos, hk_le⟩]
    have hmod' := hmod.trans_self (Modifies.write_of_owns (a := b + (v rIdx - 1)) (by omega)
      (mem (b + (v rIdx - 1)) + δ))
    wram_exec * [updateBody, ho, hb, hsz, hd_reg, hfit_val, hand_eq, hlb_eq]
    · wram_simp [Data.write_mem, hand_eq, hlb_eq] at hc ⊢
      refine ⟨⟨Nat.zero_le _, ?_, hmod', Or.inl trivial⟩, ?_⟩
      · rw [tree_treeOfMem_update_add, addLoop, dite_eq_right (by omega), ← htree, hadd,
          addLoop, dite_eq_right (by omega)]
      · rw [upChain, dite_eq_right (by omega), List.length_nil]
        omega
    · wram_simp [Data.write_mem, hand_eq, hlb_eq] at hc ⊢
      refine ⟨⟨by omega, ?_, hmod', Or.inr ⟨by omega, fun j hj1 hj2 => ?_⟩⟩, by omega⟩
      · rw [tree_treeOfMem_update_add, ← hadd, htree]
      · rw [Function.update_of_ne (by omega)]
        exact hcs j (by omega) hj2
  · intro v mem ⟨_, htree, hmod, _⟩ hstop
    rw [show v rIdx = 0 by omega, addLoop, dite_eq_right (by omega)] at htree
    exact ⟨by omega, htree, hmod⟩

/-! ### Operation dispatcher and `StateTransitionImpl` -/

/-- Constant-register initialization prefix of `opCode`. -/
def opSetup : Code .exact 12 := ram_exact[
  rZero ← #0;
  rOne ← #1;
  rAns ← #0 ]

/-- Unified operation dispatcher for `add` (`rTag = 0`) and `sum` (`rTag ≠ 0`) over
`Basis.exact`. -/
def opCode : Code .exact 12 := ram_exact[
  ⟪opSetup⟫;
  if rTag = rZero then [
    if rPos < rLen then [
      rIdx ← rPos + rOne;
      ⟪updateLoop⟫
    ] else [
      rIdx ← #0
    ]
  ] else [
    if rLen < rPos then [
      rIdx ← rLen
    ] else [
      rIdx ← rPos
    ];
    ⟪queryLoop⟫
  ] ]

/-- Allocate `[rFrontier, rFrontier + rLen)` by copying `rFrontier` to `rBase` and advancing
`rFrontier` by `rLen`. -/
def allocSpanCode : Code .exact 12 :=
  Cslib.DataStructure.WordRAM.allocSpanBump rBase rFrontier rLen

/-- Trivial post-zeroed scalar setup. -/
def initSetupCode : Code .exact 12 := ram_exact[
  rZero ← #0 ]

/-- Relocatable `SubroutineCode` over `Basis.exact` for Fenwick-tree dynamic prefix sums. -/
def subroutineCode : SubroutineCode .exact 12 1 where
  allocSpan := allocSpanCode
  initSetup := initSetupCode
  code := opCode
  frontierReg := rFrontier
  baseReg := rBase
  initParams := ![rLen]
  curReg := rAns
  zeroReg := rZero
  oneReg := rOne
  incCur := .exactBin .add rAns rAns rOne
  input i := !(i == rFrontier || i == rBase || i == rLen)
  output := rAns

/-- Encode `PrefixSums.Op ℕ` into caller-supplied input registers (`rTag`, `rPos`, `rDelta`). -/
def encodeOp (o : PrefixSums.Op ℕ) (i : Fin 12) : ℕ :=
  match o with
  | .add pos δ =>
      if i = rTag then 0
      else if i = rPos then pos
      else if i = rDelta then δ
      else 0
  | .sum len =>
      if i = rTag then 1
      else if i = rPos then len
      else 0

/-- Register calling convention matching `encodeOp` on `rTag`, `rPos`, and `rDelta`. -/
def argMatch (o : PrefixSums.Op ℕ) (regs : Fin 12 → ℕ) : Prop :=
  match o with
  | .add pos δ => regs rTag = 0 ∧ regs rPos = pos ∧ regs rDelta = δ
  | .sum len => regs rTag ≠ 0 ∧ regs rPos = len

/-- Decode the typed result of `PrefixSums.Op ℕ` from `rAns`. -/
def decodeOp : (o : PrefixSums.Op ℕ) → (Fin 12 → ℕ) → Option (PrefixSums.Op.Result ℕ o)
  | .add _ _, _ => some ()
  | .sum _, regs => some (regs rAns)

/-- Representation-independent per-operation instruction budget `13 * ⌈log₂ (|s| + 1)⌉ + 10`. -/
def charge (s : List ℕ) (_ : PrefixSums.Op ℕ) : ℕ :=
  13 * Nat.clog 2 (s.length + 1) + 10

/-- Because every `PrefixSums.Op ℕ` preserves `s.length`, `totalCost` along any `k`-operation
history simplifies to `k * (13 * Nat.clog 2 (s.length + 1) + 10 + c)` for any constant offset
`c`. -/
private theorem totalCost_charge_add (w c : ℕ) (s : List ℕ) (os : List (PrefixSums.Op ℕ)) :
    (spec w).totalCost (fun st o => charge st o + c) s os =
      os.length * (13 * Nat.clog 2 (s.length + 1) + 10 + c) := by
  induction os generalizing s with
  | nil => simp only [StateTransitionSpec.totalCost_nil, List.length_nil, Nat.zero_mul]
  | cons o os ih =>
    rw [StateTransitionSpec.totalCost_cons, ih ((spec w).stepFn s o).1, PrefixSums.length_stepFn]
    simp only [charge, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm, Nat.add_assoc]

theorem totalCost_charge (w : ℕ) (s : List ℕ) (os : List (PrefixSums.Op ℕ)) :
    (spec w).totalCost charge s os =
      os.length * (13 * Nat.clog 2 (s.length + 1) + 10) := by
  simpa only [Nat.add_zero] using totalCost_charge_add w 0 s os

/-- Per-operation execution theorem for `opCode` over `Basis.exact`. -/
theorem opCode_spec {w b n : ℕ} (hw : 0 < w) (hfit_addr : Fits w (b + n))
    {s : List ℕ} {x : Data 12} (o : PrefixSums.Op ℕ)
    (hr : Rep b n w s x) (hv : (spec w).valid s o) (harg : argMatch o x.regs) :
    ∃ y t, Exec w opCode x y t ∧
      decodeOp o y.regs = some ((spec w).stepFn s o).2 ∧
      Rep b n w ((spec w).stepFn s o).1 y ∧
      Modifies (Block.mk b n).footprint x.mem y.mem ∧
      y.regs rFrontier = x.regs rFrontier ∧
      t ≤ charge s o := by
  suffices WP w opCode x fun y t => t ≤ charge s o ∧
      decodeOp o y.regs = some ((spec w).stepFn s o).2 ∧
      Rep b n w ((spec w).stepFn s o).1 y ∧
      Modifies (Block.mk b n).footprint x.mem y.mem ∧
      y.regs rFrontier = x.regs rFrontier by
    obtain ⟨y, _, ⟨t, ht, he⟩, hT, hdec, hrep, hmod, hfr⟩ := this
    exact ⟨y, t, he, hdec, hrep, hmod, hfr, ht.trans hT⟩
  have hf1 : Fits w 1 := fits_one (Nat.ne_of_gt hw)
  have hlen_s : s.length = n := hr.length_eq
  refine WP.bounded hr.bounded ?_
  cases o with
  | add pos δ =>
    obtain ⟨htag, hpos_reg, hdelta_reg⟩ := harg
    wram_exec * [opCode, opSetup, htag, hpos_reg, hr.size_eq]
    · have hpos_s : pos < s.length := hlen_s ▸ hc
      have hfit_tot : Fits w (s.sum + δ) := hv.2.2 hpos_s
      have hcells : ∀ k, pos + 1 ≤ k → k ≤ n → x.mem (b + (k - 1)) ≤ s.sum := fun k _ hk2 => by
        have hle := hr.valid_tree.getElem_le_sum (i := k - 1) (by rw [size_tree_treeOfMem]; omega)
        simpa only [getElem_treeOfMem] using hle
      wram_call (updateLoop_spec (w := w) (b := b) (n := n) (m := pos + 1) (δ := δ) (S := s.sum)
        rfl rfl hr.base_eq hr.size_eq rfl hdelta_reg (Nat.succ_pos pos) hc hfit_addr hfit_tot
        hcells) framed with v mem ⟨htree, hmod, _⟩
      intro hbdd
      have hup_le := length_upChain_le_clog n (pos + 1)
      have htree_eq : treeOfMem b n mem = FenwickTree.add (treeOfMem b n x.mem) pos δ := by
        simpa only [FenwickTree.add, size_tree_treeOfMem, hc, ↓reduceIte] using
          congrArg FenwickTree.mk htree
      refine ⟨?_, rfl,
        ⟨hbdd, by wram_simp [hr.base_eq], by wram_simp [hr.size_eq],
          (sum_addAt_of_lt δ hpos_s).symm ▸ hfit_tot,
          Data.havoc_mem .. ▸ htree_eq ▸ valid_add hr.valid_tree pos δ⟩,
        hmod⟩
      simp only [charge, hlen_s]
      omega
    · intro hbdd
      refine ⟨?_, rfl, ?_, Modifies.refl _ _, rfl⟩
      · simp only [charge]
        omega
      · change Rep b n w (PrefixSums.addAt s pos δ) _
        rw [PrefixSums.addAt_of_length_le δ (by omega)]
        exact ⟨hbdd, hr.base_eq, hr.size_eq, hr.sum_fits, hr.valid_tree⟩
  | sum len =>
    obtain ⟨htag, hlen_reg⟩ := harg
    wram_exec * -split [opCode, opSetup, htag]
    refine WP.cut
      (fun y t => t ≤ 3 ∧ y = (((x.set rZero 0).set rOne 1).set rAns 0).set rIdx (min len n))
      ?_ ?_
    · wram_exec * [hr.size_eq, hlen_reg]
      · rw [Nat.min_eq_right (by omega)]
      · rw [Nat.min_eq_left (by omega)]
    · rintro _ t ⟨ht, rfl⟩
      have hsum_take := congrArg List.sum (List.take_append_drop (min len n) s)
      rw [List.sum_append] at hsum_take
      have hfit_m : Fits w (0 + (s.take (min len n)).sum) := by fits [hr.sum_fits]
      wram_call (queryLoop_spec (w := w) (b := b) (n := n) (m := min len n) (a := 0) hr.valid_tree
        rfl rfl hr.base_eq rfl rfl (Nat.min_le_right _ _) hfit_addr hfit_m) framed
        with v mem ⟨hans, _, rfl⟩
      intro hbdd
      have hdown_le := length_downChain_le_clog (Nat.min_le_right len n)
      refine ⟨?_, ?_,
        ⟨hbdd, by wram_simp [hr.base_eq], by wram_simp [hr.size_eq],
          hr.sum_fits, Data.havoc_mem .. ▸ hr.valid_tree⟩,
        Modifies.refl _ _⟩
      · simp only [charge, hlen_s]
        omega
      · change some ((Data.havoc queryLoop _ v x.mem).regs rAns) = some (s.take len).sum
        wram_simp [hans, ← List.take_take, ← hlen_s, List.take_length]

private theorem impl_arguments_fit {w : ℕ} (hw : 0 < w) {s : List ℕ} (o : PrefixSums.Op ℕ)
    (hv : (spec w).valid s o) (i : Fin 12) :
    Fits w (encodeOp o i) := by
  have := fits_one (Nat.ne_of_gt hw)
  cases o <;> simp only [encodeOp] <;> split_ifs <;>
    first | exact hv | fits [hv.1, hv.2.1] | fits

private theorem impl_rep_supported {w b n : ℕ} {s : List ℕ} {x x' : Data 12}
    (hreg : ∀ i, subroutineCode.input i = false → x'.regs i = x.regs i)
    (hmem : ∀ a ∈ (Block.mk b n).footprint, x'.mem a = x.mem a)
    (hbdd : x'.Bounded w) (hr : Rep b n w s x) : Rep b n w s x' :=
  ⟨hbdd, (hreg rBase rfl).trans hr.base_eq, (hreg rLen rfl).trans hr.size_eq, hr.sum_fits,
    treeOfMem_congr hmem ▸ hr.valid_tree⟩

private theorem impl_setup_exec {w b n : ℕ} {x₁ : Data 12} (hbdd₁ : x₁.Bounded w)
    (hb₁ : x₁.regs subroutineCode.baseReg = b)
    (hfr₁ : x₁.regs subroutineCode.frontierReg = b + n)
    (hpar₁ : ∀ j : Fin 1, x₁.regs (subroutineCode.initParams j) = (![n] : Fin 1 → ℕ) j)
    (hzero : ∀ a ∈ (Block.mk b n).footprint, x₁.mem a = 0) :
    ∃ y, ExecWithin w subroutineCode.initSetup x₁ y 1 ∧
      y.regs subroutineCode.frontierReg = b + n ∧
      Rep b n w (List.replicate n 0) y ∧
      0 ≤ 0 ∧ Modifies (Block.mk b n).footprint x₁.mem y.mem :=
  ⟨x₁.set rZero 0, ExecWithin.const (fits_zero w),
    by simpa +decide [subroutineCode] using hfr₁,
    ⟨hbdd₁.set (fits_zero w), by simpa +decide [subroutineCode] using hb₁,
      by simpa +decide [subroutineCode] using hpar₁ 0,
      by simp only [List.sum_replicate, smul_zero, fits_zero],
      show Valid (treeOfMem b n x₁.mem) _ from treeOfMem_zeros hzero ▸ valid_zeros n⟩,
    le_rfl, Modifies.refl _ _⟩

/-- Unified `WordRAM.StateTransitionImpl` certificate over `Basis.exact` for Fenwick-tree dynamic
prefix sums of length `n` starting from `List.replicate n 0`. -/
def impl {w b n : ℕ} (hw : 0 < w) (hfit_addr : Fits w (b + n)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode (spec w) w b ![n]
      (List.replicate n 0) :=
  Cslib.DataStructure.WordRAM.StateTransitionImpl.ofFn
    (space := n) (spanTime := 2) (setupTime := 1) (initPotential := 0)
    (charge := charge)
    (rep := Rep b n w)
    (potential := fun _ => 0)
    (encode := encodeOp)
    (argMatch := argMatch)
    (decode := decodeOp)
    (bounded := Rep.bounded)
    (arguments_fit := fun o hv i _ => by exact impl_arguments_fit hw o hv i)
    (encode_matches := fun o regs => by cases o <;> simp +decide [argMatch, encodeOp])
    (rep_supported := fun hreg hmem hbdd hr => by exact impl_rep_supported hreg hmem hbdd hr)
    (potential_supported := fun _ _ _ => rfl)
    (clear_nodup := by decide)
    (params_not_clear := fun j => by fin_cases j; decide)
    (incCur_eval := fun h1 hfit => by exact Cslib.DataStructure.WordRAM.incCurAdd_eval h1 hfit)
    (span_exec := fun _ hfr hpar => by
      exact Cslib.DataStructure.WordRAM.execWithin_allocSpanBump hfit_addr hfr (hpar 0) hpar)
    (setup_exec := fun hbdd₁ hb₁ hfr₁ hpar₁ hzero => by
      exact impl_setup_exec hbdd₁ hb₁ hfr₁ hpar₁ hzero)
    (step_exec := fun o hr hv harg => by
      obtain ⟨y, t, he, hdec, hrep, hmod, _, ht⟩ := opCode_spec hw hfit_addr o hr hv harg
      exact ⟨y, t, he, hdec, hrep, hmod, by omega⟩)

/-- Standard-basis Fenwick-tree `WordRAM.StateTransitionImpl`, lifted from `Basis.exact`. -/
abbrev implStandard {w b n : ℕ} (hw : 0 < w) (hfit_addr : Fits w (b + n)) :
    Cslib.DataStructure.WordRAM.StateTransitionImpl subroutineCode.toStandard (spec w) w b ![n]
      (List.replicate n 0) :=
  (impl hw hfit_addr).toStandard

/-- Canonical native result format for `PrefixSums.Op.Result ℕ`. -/
def resultType : PrefixSums.Op ℕ → ResultType
  | .add _ _ => .unit
  | .sum _ => .nat

theorem resultType_eq (o : PrefixSums.Op ℕ) :
    PrefixSums.Op.Result ℕ o = (resultType o).Value := by
  cases o <;> rfl

/-- Paid 1-instruction canonical result recoding for standalone `DynamicProgram` projection. -/
def recoding {w b n : ℕ} (hw : 0 < w) (hfit_addr : Fits w (b + n)) :
    NativeResultRecoding (PrefixSums.Op.Result ℕ) .standard 12 w
      (implStandard hw hfit_addr).decode (implStandard hw hfit_addr).rep
      (implStandard hw hfit_addr).potential :=
  NativeResultRecoding.ofCanonical rAns (fun _ => rAns) resultType resultType_eq
    fun {s x} o a _ hd => by
      cases o with
      | add pos δ =>
        cases a
        rfl
      | sum len =>
        change some (x.regs rAns) = some a at hd
        cases hd
        rfl

/-- Standalone `DynamicCertificate` over `Basis.standard` for Fenwick-tree dynamic prefix sums. -/
def certificate {w b n : ℕ} (hw : 0 < w) (hfit_addr : Fits w (b + n)) :
    DynamicCertificate (D := spec w)
      ((implStandard hw hfit_addr).toDynamicProgram (recoding hw hfit_addr)) w :=
  (implStandard hw hfit_addr).toCertificate (recoding hw hfit_addr) (fun _ _ _ _ => trivial)

/-- Worst-case instruction bound `13 * Nat.clog 2 (s.length + 1) + 12` per `DynamicProgram` call
(including 1-instruction canonical recoding and final `halt`). -/
theorem instruction_bound {w b n : ℕ} (hw : 0 < w) (hfit_addr : Fits w (b + n)) :
    DataStructure.Bound (certificate hw hfit_addr).impl
      DynamicProgram.OperationTrace.instructions
      (fun s _ => 13 * Nat.clog 2 (s.length + 1) + 12) :=
  (implStandard hw hfit_addr).toBound (recoding hw hfit_addr) (fun _ _ _ _ => trivial)
    (fun _ => rfl)

/-- Every admissible adaptive client executes on the Word-RAM Fenwick tree from any valid
representation `Rep b n w s x` (whether zero-initialized or constructed in `O(n)` instructions by
`buildCode_spec`), returning `(spec w).clientResult s p` in at most
`history.length * (13 * Nat.clog 2 (s.length + 1) + 12)` total instructions. -/
theorem client_spec {w b n : ℕ} (hw : 0 < w) (hfit_addr : Fits w (b + n))
    {β : Type*} (p : (spec w).Client β) {s : List ℕ} {x : Data 12}
    (hr : Rep b n w s x) (hv : (spec w).ValidHistory s ((spec w).clientHistory s p)) :
    ∃ y traces,
      DataStructure.Executes
        (((implStandard hw hfit_addr).toDynamicProgram (recoding hw hfit_addr)).ExecOp w)
        p x ((spec w).clientResult s p) y traces ∧
      Rep b n w ((spec w).clientState s p) y ∧
      DataStructure.total DynamicProgram.OperationTrace.instructions traces ≤
        ((spec w).clientHistory s p).length * (13 * Nat.clog 2 (s.length + 1) + 12) := by
  obtain ⟨y, traces, he, hy, htot⟩ :=
    (implStandard hw hfit_addr).run_client_bound (recoding hw hfit_addr)
      (fun _ _ _ _ => trivial) (fun _ => rfl) p hr hv
  exact ⟨y, traces, he, hy, htot.trans (le_of_eq (totalCost_charge_add w 2 s _))⟩

/-! ## `O(n)` in-place Word-RAM immediate-parent construction (`buildCode`) -/

/-- Single immediate-parent propagation iteration (`m = rIdx + 1`): adds `mem[rBase + rIdx]` into
`mem[rBase + (m + lowbit m - 1)]` when `m + lowbit m ≤ rLen`, then increments `rIdx`. -/
def buildBody : Code .exact 12 := ram_exact[
  rAns ← rIdx + rOne;
  rTmp1 ← rAns &&& rIdx;
  rTmp1 ← rAns - rTmp1;
  rTmp2 ← rLen - rAns;
  if rTmp2 < rTmp1 then [
    rZero ← #0
  ] else [
    rTmp1 ← rAns + rTmp1;
    rTmp1 ← rTmp1 - rOne;
    rTmp1 ← rBase + rTmp1;
    rTmp2 ← rBase + rIdx;
    rTmp2 ← *rTmp2;
    rAns ← *rTmp1;
    rAns ← rAns + rTmp2;
    *rTmp1 ← rAns
  ];
  rIdx ← rIdx + rOne ]

/-- In-place `O(n)` Fenwick-tree construction over `Basis.exact`: transforms an array of `n` raw
values in `[rBase, rBase + n)` into its Fenwick tree (`ofList s`). -/
def buildCode : Code .exact 12 := ram_exact[
  rZero ← #0;
  rOne ← #1;
  rIdx ← #0;
  while rIdx < rLen do [⟪buildBody⟫] ]

/-- In-place immediate-parent propagation `buildCode` transforms raw entries `s` in
`[b, b + s.length)` into a valid `Rep b s.length w s y` (whose memory equals `ofList s`) within
`17 * s.length + 5` exact-basis instructions, preserving outside memory and persistent registers. -/
theorem buildCode_spec {w b : ℕ} {s : List ℕ} {x : Data 12}
    (hw : 0 < w) (hfit_addr : Fits w (b + s.length)) (hfit_sum : Fits w s.sum)
    (hbdd : x.Bounded w) (hb : x.regs rBase = b) (hsz : x.regs rLen = s.length)
    (hmem : ∀ i (hi : i < s.length), x.mem (b + i) = s[i]) :
    ∃ y, ExecWithin w buildCode x y (17 * s.length + 5) ∧
      Rep b s.length w s y ∧
      treeOfMem b s.length y.mem = ofList s ∧
      Modifies (Block.mk b s.length).footprint x.mem y.mem ∧
      y.regs rFrontier = x.regs rFrontier := by
  set n := s.length
  have hf1 : Fits w 1 := fits_one (Nat.ne_of_gt hw)
  have htree_init : (treeOfMem b n x.mem).tree = s.toArray :=
    Array.ext (by simp [n]) fun i hi _ => by
      simpa only [getElem_treeOfMem, List.getElem_toArray] using hmem i (by simpa using hi)
  refine WP.exists_execWithin (WP.bounded hbdd ?_)
  wram_exec * [buildCode]
  wram_loop_count (fun j z => Modifies (Block.mk b n).footprint x.mem z.mem ∧
    BuildInv s (j + 1) (treeOfMem b n z.mem).tree) limit n cost 15 [hsz]
  · exact ⟨Modifies.refl _ _, by
      simpa only [htree_init, List.toList_toArray] using buildInv_init s.toArray⟩
  · intro j hj_lt v m hidx ⟨hmod_z, hinv_z⟩
    have hand_eq : (j + 1) &&& j = j + 1 - lowbit (j + 1) := by
      simpa only [Nat.add_sub_cancel] using and_pred_eq_sub_lowbit (j + 1)
    have hlb_eq : j + 1 - (j + 1 - lowbit (j + 1)) = lowbit (j + 1) :=
      Nat.sub_sub_self (lowbit_le (j + 1))
    have hlb_pos : 0 < lowbit (j + 1) := lowbit_pos (by omega)
    have hstep_inv := hinv_z.step (by omega : 1 ≤ j + 1) hj_lt
    by_cases hlt : n - (j + 1) < lowbit (j + 1)
    · wram_exec * [buildBody, hb, hsz, hidx, hand_eq, hlb_eq, hlt]
      wram_simp
      exact ⟨hmod_z,
        by simpa only [show ¬ (j + 1 + lowbit (j + 1) ≤ s.length) by omega, ↓reduceIte] using
          hstep_inv⟩
    · have hsum_le : m (b + (j + 1 + lowbit (j + 1) - 1)) + m (b + j) ≤ s.sum := by
        simpa only [getElem_treeOfMem, Nat.add_sub_cancel] using
          hinv_z.parent_add_le_sum (by omega : 1 ≤ j + 1) hj_lt (by omega)
      have hfit_val : Fits w (m (b + (j + 1 + lowbit (j + 1) - 1)) + m (b + j)) := by fits
      wram_exec * [buildBody, hb, hsz, hidx, hand_eq, hlb_eq, hlt, hfit_val]
      wram_simp [Data.write_mem]
      refine ⟨hmod_z.trans_self (Modifies.write_of_owns (by omega) _), ?_⟩
      simp only [show j + 1 + lowbit (j + 1) ≤ s.length by omega, ↓reduceIte,
        Nat.add_sub_cancel, getElem_treeOfMem] at hstep_inv
      rwa [tree_treeOfMem_update_add]
  · intro v m _ ⟨hmod_y, hinv_n⟩ hbdd_y
    have hvalid_y : Valid (treeOfMem b n m) s := hinv_n.to_valid
    exact ⟨by omega,
      ⟨hbdd_y, by wram_simp [hb], by wram_simp [hsz], hfit_sum, by wram_simp [hvalid_y]⟩,
      by wram_simp [hvalid_y.unique (valid_ofList s)], hmod_y⟩

end WordRAM

end Cslib.DataStructure.FenwickTree
