/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad.Preliminaries
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Structured

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.GhostLoop
import CslibFrontier.Computability.WordRAM.NatLog
import CslibFrontier.Computability.WordRAM.Subroutine
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.Width
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.UpdateSimp

/-!
# Reusable Word-RAM Primitives and Fisher–Yates Decoder for Unrestricted 3SUM

This module provides the low-level unsigned-shifted Word-RAM building blocks and the 44-register
bank (`ChanDomReg`) shared across the `[Chan2008]` Zero-Weight Triangle engine and the
unrestricted Convolution-3SUM reduction:

1. **Generic Word-RAM building blocks:** `decodeShiftCode` (decoding `Signed.encode z` into
   `shiftSigned M z`) and `scanMaxMagCode` (computing `prefixMax` of encoded magnitudes).
2. **Loop and array helpers:** `loop_pot_state_spec`, `perm_range_getD_lt`, `holdsList_getD`,
   `modifies_update_of_mem`, and `holdsList_append_singleton_update`.
3. **Register file and slab initialization:** `ChanDomReg` (`Fin 44`), `computeChanSlabSizeCode`,
   `fillRangeLoop`, and `fyDecodeCode` (in-place Fisher–Yates decoding into `work[0..ds)`).

## Main definitions

* `decodeShiftCode`, `scanMaxMagCode`, `prefixMax`: generic unsigned-shifted Word-RAM subroutines
  parameterized over register banks.
* Register bank (`0..43`): namespace `ChanDomReg` partitioning outer loop state (`0..25`) from the
  18-register scratch bank (`26..43`) used by renamed `NatLog` and `MergeSort` calls.
* `computeChanSlabSizeCode`, `fillRangeLoop`, `fyDecodeCode`: Word-RAM realizations of
  `chanSlabSize`, `List.range`, and `fyDecode`.

## Main results

* `exec_decodeShiftCode`, `exec_scanMaxMagCode`: execution and step bounds for the generic
  subroutines.
* `exec_computeChanSlabSizeCode`, `exec_fillRangeLoop`, `exec_fyDecodeCode`: execution,
  memory-footprint, and register-preservation specs for slab-size and permutation initialization.

## Implementation notes

Every structured `Code` block exports a dedicated `preserves_*` lemma so composite modules
establish `Code.Preserves` compositionally without unfolding nested instruction sequences. Loop
invariants for `scanMaxMagCode`, `fillRangeLoop`, and `fyDecodeCode` are packaged as private
named structures (with `FyIterState` replacing a nested triple) to keep state projections explicit.

## References

* [T. M. Chan, *All-Pairs Shortest Paths with Real Weights in O(n³ / log n) Time*][Chan2008]
-/

public section

namespace Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad

open Cslib.WordRAM

/-! ## Generic Unsigned-Shifted Word-RAM Building Blocks -/

/-- Decodes `src = Signed.encode z` into `dst = shiftSigned M z` using scratch registers
`mag` and `sgn` and constants `zero = 0`, `two = 2`, `M`. -/
def decodeShiftCode {r : ℕ} (src dst mag sgn zero two M : Fin r) : Code .standard r :=
  ram[
    mag ← src / two;
    sgn ← src % two;
    if sgn = zero then [ dst ← M + mag ] else [ dst ← M - mag ] ]

/-- `decodeShiftCode` never reads word width. -/
theorem not_readsWidth_decodeShiftCode {r : ℕ} (src dst mag sgn zero two M : Fin r) :
    ¬(decodeShiftCode src dst mag sgn zero two M).ReadsWidth := by
  simp [decodeShiftCode, Code.ReadsWidth, Op.bin, Op.ReadsWidth]

/-- `decodeShiftCode` is randomness-free. -/
theorem isRandFree_decodeShiftCode {r : ℕ} (src dst mag sgn zero two M : Fin r) :
    (decodeShiftCode src dst mag sgn zero two M).IsRandFree := by
  simp [decodeShiftCode, Code.IsRandFree]

/-- `decodeShiftCode` preserves every register outside `{dst, mag, sgn}`. -/
theorem preserves_decodeShiftCode {r : ℕ} {src dst mag sgn zero two M i : Fin r}
    (hdst : i ≠ dst) (hmag : i ≠ mag) (hsgn : i ≠ sgn) :
    (decodeShiftCode src dst mag sgn zero two M).Preserves i := by
  simp only [decodeShiftCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq]
  exact ⟨Ne.symm hmag, Ne.symm hsgn, Ne.symm hdst, Ne.symm hdst⟩

/-- Executing `decodeShiftCode` computes `shiftSigned M z` in at most `7` steps without touching
memory or registers outside `{dst, mag, sgn}`. -/
theorem exec_decodeShiftCode {r w M : ℕ} {src dst mag sgn zero two regM : Fin r}
    (hnd : [src, dst, mag, sgn, zero, two, regM].Nodup)
    (x : Data r) {z : ℤ} (hsrc : x.regs src = Signed.encode z) (hz : z.natAbs ≤ M)
    (hzero : x.regs zero = 0) (htwo : x.regs two = 2) (hM : x.regs regM = M)
    (hfit : Fits w (2 * M)) :
    ∃ y, ExecWithin w (decodeShiftCode src dst mag sgn zero two regM) x y 7 ∧
      y.regs dst = shiftSigned M z ∧ y.mem = x.mem ∧
      ∀ i, i ≠ dst → i ≠ mag → i ≠ sgn → y.regs i = x.regs i := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, h_sm, _, _, _, _⟩, ⟨_, _, _, _, _⟩,
    ⟨h_ms, h_mz, h_mt, h_mM⟩, ⟨h_sz', _, h_sM'⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := hnd
  have h1 : Exec w (.op (.bin .div mag src two)) x (x.set mag z.natAbs) 1 := by
    have hdiv : x.regs src / x.regs two = z.natAbs := by
      rw [hsrc, htwo, Signed.encode_div_two]
    simpa only [BinOp.eval, hdiv] using
      Exec.bin (w := w) (x := x) (f := .div) (d := mag) (i := src) (j := two)
        (by
          simp only [BinOp.eval, hdiv]
          fits)
  set x₁ := x.set mag z.natAbs
  have hfit_sgn : Fits w (if z < 0 then 1 else 0) := by
    split_ifs with hzneg
    · have : 1 ≤ M := (Int.natAbs_pos.mpr (ne_of_lt hzneg)).trans_le hz
      fits
    · exact fits_zero w
  have h2 : Exec w (.op (.bin .mod sgn src two)) x₁
      (x₁.set sgn (if z < 0 then 1 else 0)) 1 := by
    have hmod : x₁.regs src % x₁.regs two = if z < 0 then 1 else 0 := by
      simp only [x₁, Data.set_regs, Function.update_of_ne h_sm,
        Function.update_of_ne (Ne.symm h_mt), hsrc, htwo, Signed.encode_mod_two]
    simpa only [BinOp.eval, hmod] using
      Exec.bin (w := w) (x := x₁) (f := .mod) (d := sgn) (i := src) (j := two)
        (by simp only [BinOp.eval, hmod, hfit_sgn])
  set x₂ := x₁.set sgn (if z < 0 then 1 else 0)
  have hx₂_sgn : x₂.regs sgn = if z < 0 then 1 else 0 := by simp [x₂]
  have hx₂_zero : x₂.regs zero = 0 := by simp [x₂, x₁, Ne.symm h_sz', Ne.symm h_mz, hzero]
  have hx₂_M : x₂.regs regM = M := by simp [x₂, x₁, Ne.symm h_sM', Ne.symm h_mM, hM]
  have hx₂_mag : x₂.regs mag = z.natAbs := by simp [x₂, x₁, h_ms]
  have hrun : ∃ y, ExecWithin w (decodeShiftCode src dst mag sgn zero two regM) x y 7 ∧
      y.regs dst = shiftSigned M z ∧ y.mem = x.mem := by
    by_cases hneg : z < 0
    · have hc : ¬(Cond.eq sgn zero).Holds x₂ := by
        simp only [Cond.holds_eq, hx₂_sgn, hx₂_zero, hneg, ↓reduceIte]
        omega
      have h3 : Exec w (.op (.bin .sub dst regM mag)) x₂ (x₂.set dst (M - z.natAbs)) 1 := by
        have hv : x₂.regs regM - x₂.regs mag = M - z.natAbs := by rw [hx₂_M, hx₂_mag]
        simpa only [BinOp.eval, hv] using
          Exec.bin (w := w) (x := x₂) (f := .sub) (d := dst) (i := regM) (j := mag)
            (by
              simp only [BinOp.eval, hv]
              fits)
      refine ⟨x₂.set dst (M - z.natAbs),
        (Exec.seq h1 (Exec.seq h2 (Exec.branch_neg hc h3))).within.mono (by decide), ?_, rfl⟩
      simp [shiftSigned, hneg]
    · have hc : (Cond.eq sgn zero).Holds x₂ := by
        simp only [Cond.holds_eq, hx₂_sgn, hx₂_zero, hneg, ↓reduceIte]
      have h3 : Exec w (.op (.bin .add dst regM mag)) x₂ (x₂.set dst (M + z.natAbs)) 1 := by
        have hv : x₂.regs regM + x₂.regs mag = M + z.natAbs := by rw [hx₂_M, hx₂_mag]
        simpa only [BinOp.eval, hv] using
          Exec.bin (w := w) (x := x₂) (f := .add) (d := dst) (i := regM) (j := mag)
            (by
              simp only [BinOp.eval, hv]
              fits)
      refine ⟨x₂.set dst (M + z.natAbs),
        (Exec.seq h1 (Exec.seq h2 (Exec.branch_pos hc h3))).within.mono (by decide), ?_, rfl⟩
      simp [shiftSigned, hneg]
  obtain ⟨y, he, hd, hm⟩ := hrun
  exact ⟨y, he, hd, hm, fun i hi1 hi2 hi3 =>
    he.regs_eq (preserves_decodeShiftCode hi1 hi2 hi3)⟩

/-- Scans `mem[base .. base + len)` and stores `max_{i < len} (mem (base + i) / 2)` in `maxR`. -/
def scanMaxMagCode {r : ℕ} (base len idx maxR cur two one : Fin r) : Code .standard r :=
  ram[
    maxR ← #0; idx ← #0; one ← #1; two ← #2;
    while idx < len do [
      cur ← base + idx; cur ← *cur; cur ← cur / two;
      if maxR < cur then [ maxR ← cur ] else [ maxR ← maxR ];
      idx ← idx + one ] ]

/-- `scanMaxMagCode` never reads word width. -/
theorem not_readsWidth_scanMaxMagCode {r : ℕ} (base len idx maxR cur two one : Fin r) :
    ¬(scanMaxMagCode base len idx maxR cur two one).ReadsWidth := by
  simp [scanMaxMagCode, Code.ReadsWidth, Op.bin, Op.ReadsWidth]

/-- `scanMaxMagCode` is randomness-free. -/
theorem isRandFree_scanMaxMagCode {r : ℕ} (base len idx maxR cur two one : Fin r) :
    (scanMaxMagCode base len idx maxR cur two one).IsRandFree := by
  simp [scanMaxMagCode, Code.IsRandFree]

/-- `scanMaxMagCode` preserves every register outside `{idx, maxR, cur, two, one}`. -/
private theorem preserves_scanMaxMagCode {r : ℕ} {base len idx maxR cur two one i : Fin r}
    (hidx : i ≠ idx) (hmaxR : i ≠ maxR) (hcur : i ≠ cur) (htwo : i ≠ two) (hone : i ≠ one) :
    (scanMaxMagCode base len idx maxR cur two one).Preserves i := by
  simp only [scanMaxMagCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq]
  exact ⟨Ne.symm hmaxR, Ne.symm hidx, Ne.symm hone, Ne.symm htwo,
    Ne.symm hcur, Ne.symm hcur, Ne.symm hcur, ⟨Ne.symm hmaxR, Ne.symm hmaxR⟩, Ne.symm hidx⟩

/-- Maximum value of `f` on `[0, k)`. -/
@[expose] def prefixMax (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (prefixMax f k) (f k)

/-- Every entry `f i` with `i < k` is bounded by `prefixMax f k`. -/
theorem le_prefixMax {f : ℕ → ℕ} {i k : ℕ} (hi : i < k) : f i ≤ prefixMax f k := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold prefixMax
    by_cases hik : i = k
    · subst hik
      exact le_max_right _ _
    · exact (ih (by omega)).trans (le_max_left _ _)

/-- `prefixMax f k ≤ M` iff every `f i` for `i < k` is at most `M`. -/
theorem prefixMax_le_iff {f : ℕ → ℕ} {k M : ℕ} :
    prefixMax f k ≤ M ↔ ∀ i < k, f i ≤ M := by
  induction k with
  | zero => simp only [prefixMax, Nat.zero_le, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true]
  | succ k ih =>
    simp only [prefixMax, Nat.max_le, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases hik : i = k
      · subst hik
        exact h2
      · exact h1 i (by omega)
    · exact fun h => ⟨fun i hi => h i (by omega), h k (Nat.lt_succ_self k)⟩

private structure ScanMaxMagInv {r : ℕ} (base len maxR two one : Fin r)
    (b N : ℕ) (xmem : ℕ → ℕ) (k : ℕ) (s : Data r) : Prop where
  rBase : s.regs base = b
  rLen : s.regs len = N
  rOne : s.regs one = 1
  rTwo : s.regs two = 2
  rMax : s.regs maxR = prefixMax (fun i => xmem (b + i) / 2) k
  hmem : s.mem = xmem

/-- Executing `scanMaxMagCode` computes `prefixMax` of half-entries in `10 * N + 6` steps,
requiring every scanned full word `x.mem (b + i)` to fit in `w`-bit words. -/
theorem exec_scanMaxMagCode {r w b N : ℕ} {base len idx maxR cur two one : Fin r}
    (hnd : [base, len, idx, maxR, cur, two, one].Nodup)
    (x : Data r) (hbase : x.regs base = b) (hlen : x.regs len = N)
    (hfit_addr : Fits w (b + N + 2))
    (hfit_vals : ∀ i < N, Fits w (x.mem (b + i))) :
    ∃ y, ExecWithin w (scanMaxMagCode base len idx maxR cur two one) x y (10 * N + 6) ∧
      y.regs maxR = prefixMax (fun i => x.mem (b + i) / 2) N ∧
      y.mem = x.mem ∧
      ∀ i, i ≠ idx → i ≠ maxR → i ≠ cur → i ≠ two → i ≠ one → y.regs i = x.regs i := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, h_bi, h_bm, h_bc, h_bt, h_bo⟩, ⟨h_li, h_lm, h_lc, h_lt, h_lo⟩,
    ⟨h_im, _, h_it, h_io⟩, ⟨_, h_mt, h_mo⟩, ⟨h_ct, h_co⟩, ⟨h_to, _⟩⟩ := hnd
  have hne_tc : two ≠ cur := Ne.symm h_ct
  have hne_oc : one ≠ cur := Ne.symm h_co
  have hne_om : one ≠ maxR := Ne.symm h_mo
  have hne_ot : one ≠ two := Ne.symm h_to
  let f : ℕ → ℕ := fun i => x.mem (b + i) / 2
  let P := ScanMaxMagInv base len maxR two one b N x.mem
  have hrun : ∃ y, ExecWithin w (scanMaxMagCode base len idx maxR cur two one) x y (10 * N + 6) ∧
      y.regs maxR = prefixMax f N ∧ y.mem = x.mem := by
    refine WP.exists_execWithin (w := w) ?_
    wram_exec (disch := first | assumption | fits | omega) [scanMaxMagCode]
    refine WP.of_spec (ExecWithin.loop_count (B := .standard) (w := w) (index := idx)
      (limit := len) (N := N) (T := 8) P (fun _ hs => hs.rLen) (by
        intro s hs hlt
        set k := s.regs idx with hk_eq
        symm at hk_eq
        have hfit_cur : Fits w (f k) := (hfit_vals k hlt).of_le (Nat.div_le_self _ _)
        have hmem_k : s.mem (b + k) = x.mem (b + k) := congrFun hs.hmem (b + k)
        refine WP.exists_execWithin (w := w) ?_
        by_cases hlt_mc : prefixMax f k < f k
        · wram_exec (disch := first | assumption | fits | omega)
            [hs.rBase, hs.rOne, hs.rTwo, hs.rMax, hk_eq, hmem_k, hlt_mc]
          refine ⟨⟨by simp [h_bi, h_bm, h_bc, hs.rBase], by simp [h_li, h_lm, h_lc, hs.rLen],
            by simp [Ne.symm h_io, hne_om, hne_oc, hs.rOne],
            by simp [Ne.symm h_it, Ne.symm h_mt, hne_tc, hs.rTwo], ?_, hs.hmem⟩, by simp⟩
          simp [Ne.symm h_im, prefixMax, Nat.max_eq_right (le_of_lt hlt_mc), f]
        · wram_exec (disch := first | assumption | fits | omega)
            [hs.rBase, hs.rOne, hs.rTwo, hs.rMax, hk_eq, hmem_k, hlt_mc]
          refine ⟨⟨by simp [h_bi, h_bm, h_bc, hs.rBase], by simp [h_li, h_lm, h_lc, hs.rLen],
            by simp [Ne.symm h_io, hne_om, hne_oc, hs.rOne],
            by simp [Ne.symm h_it, Ne.symm h_mt, hne_tc, hs.rTwo], ?_, hs.hmem⟩, by simp⟩
          simp [Ne.symm h_im, prefixMax, Nat.max_eq_left (Nat.le_of_not_lt hlt_mc), f])
      (by simp [h_it, h_io])
      ⟨by simp [h_bt, h_bo, h_bi, h_bm, hbase], by simp [h_lt, h_lo, h_li, h_lm, hlen],
        by simp [hne_ot], by simp, by simp [h_mt, h_mo, Ne.symm h_im, h_it, h_io, prefixMax], rfl⟩)
      fun y ⟨hPy, _⟩ => by
        refine ⟨?_, hPy.rMax, hPy.hmem⟩
        simp only [Data.set_regs, Function.update_of_ne h_it, Function.update_of_ne h_io,
          Function.update_self]
        omega
  obtain ⟨y, he, hm, hmem⟩ := hrun
  exact ⟨y, he, hm, hmem, fun i h1 h2 h3 h4 h5 =>
    he.regs_eq (preserves_scanMaxMagCode h1 h2 h3 h4 h5)⟩

/-! ## Loop and Memory Frame Helpers -/

/-- Existential-witness form of `ExecWithin.loop_potential_state`. -/
theorem loop_pot_state_spec {B : Basis} {r w : ℕ} {σ : Type*}
    (I : σ → Data r → Prop) (μ : σ → ℕ) {cond : Cond r} {body : Code B r}
    (hbody : ∀ s x, I s x → cond.Holds x →
      ∃ s' y t, ExecWithin w body x y t ∧ I s' y ∧ t + 2 + μ s' ≤ μ s)
    {s : σ} {x : Data r} (hx : I s x) :
    ∃ y, ExecWithin w (.loop cond body) x y (μ s + 2) ∧
      (∃ s', I s' y) ∧ ¬cond.Holds y := by
  obtain ⟨s', y, he, hI, hc⟩ := ExecWithin.loop_potential_state I μ hbody hx
  exact ⟨y, he, ⟨s', hI⟩, hc⟩

/-- Every entry of a permutation of `List.range n` has length `n` and values `< n`. -/
theorem perm_range_getD_lt {π : List ℕ} {n : ℕ} (h : π.Perm (List.range n)) :
    π.length = n ∧ ∀ r < n, π.getD r 0 < n := by
  have hlen : π.length = n := by rw [h.length_eq, List.length_range]
  refine ⟨hlen, fun r hr => ?_⟩
  have hr_len : r < π.length := by omega
  have hm : π[r]'hr_len ∈ List.range n := h.subset (List.getElem_mem hr_len)
  rw [List.mem_range] at hm
  simpa [List.getD_eq_getElem?_getD, hr_len] using hm

/-- Reading slot `pb + k` from a block holding `L` returns `L.getD k 0`. -/
theorem holdsList_getD {pb k : ℕ} {L : List ℕ} {mem : ℕ → ℕ}
    (h : Block.HoldsList pb L mem) (hk : k < L.length) : mem (pb + k) = L.getD k 0 := by
  rw [h.get k hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- Updating an address inside `[base, base + len)` preserves a `Modifies` certificate on that
block's footprint. -/
theorem modifies_update_of_mem {base len a v : ℕ} {m0 m : ℕ → ℕ}
    (hmod : Modifies (Block.mk base len).footprint m0 m) (hla : base ≤ a) (hal : a < base + len) :
    Modifies (Block.mk base len).footprint m0 (Function.update m a v) := by
  rw [Modifies.block_iff]
  intro q hq
  dsimp only at hq
  rw [Function.update_of_ne (by omega)]
  have hq' : q < base ∨ base + len ≤ q := by omega
  exact Modifies.block_iff.mp hmod q hq'

/-- Writing `v` immediately after a block holding `L` yields a block holding `L ++ [v]`. -/
theorem holdsList_append_singleton_update {base v : ℕ} {L : List ℕ} {m : ℕ → ℕ}
    (h : Block.HoldsList base L m) :
    Block.HoldsList base (L ++ [v]) (Function.update m (base + L.length) v) := by
  intro i
  have hi : i.val < L.length + 1 := by simpa using i.isLt
  change Function.update m (base + L.length) v (base + i.val) = (L ++ [v])[i.val]
  by_cases hlt : i.val < L.length
  · rw [Function.update_of_ne (by omega), h.get i.val hlt, List.getElem_append_left hlt]
  · have heq : i.val = L.length := by omega
    simp only [heq, Function.update_self, List.getElem_append_right (le_refl L.length),
      Nat.sub_self, List.getElem_singleton]

/-! ## Register File (`Fin 44`) for `[Chan2008]` Dominance Zero-Weight Triangle -/

/-! Register file (`Fin 44`) for the `[Chan2008]` dominance Zero-Weight Triangle engine.
Registers `0..25` hold outer loop state while registers `26..43` form a disjoint 18-register
scratch bank so renamed `NatLog` and `MergeSort` calls preserve outer state automatically. -/
namespace ChanDomReg

/-- Matrix dimension `t`. -/
abbrev zT : Fin 44 := 0
/-- Base address of encoded `wAB`. -/
abbrev zBaseAB : Fin 44 := 1
/-- Base address of encoded `wBC`. -/
abbrev zBaseBC : Fin 44 := 2
/-- Base address of encoded `wAC`. -/
abbrev zBaseAC : Fin 44 := 3
/-- Maximum weight magnitude `M`. -/
abbrev zM : Fin 44 := 4
/-- Base address of working memory. -/
abbrev zWork : Fin 44 := 5
/-- Boolean answer accumulator (`0` or `1`). -/
abbrev zAns : Fin 44 := 6
/-- Constant `0`. -/
abbrev zZero : Fin 44 := 7
/-- Constant `1`. -/
abbrev zOne : Fin 44 := 8
/-- Constant `2`. -/
abbrev zTwo : Fin 44 := 9
/-- Precomputed `2 * M`. -/
abbrev zTwoM : Fin 44 := 10
/-- Precomputed `3 * M`. -/
abbrev zThreeM : Fin 44 := 11
/-- Slab size `d = chanSlabSize t`. -/
abbrev zD : Fin 44 := 12
/-- Current slab start index `b0`. -/
abbrev zB0 : Fin 44 := 13
/-- Current slab width `ds = min d (t - b0)`. -/
abbrev zDs : Fin 44 := 14
/-- Factorial `ds!`. -/
abbrev zFact : Fin 44 := 15
/-- Current permutation index `pIdx < ds!`. -/
abbrev zPIdx : Fin 44 := 16
/-- Number of dominance coordinates `m = ds - 1`. -/
abbrev zMCoord : Fin 44 := 17
/-- Dominance DFS stack pointer. -/
abbrev zSp : Fin 44 := 18
/-- Current DFS frame coordinate index `c`. -/
abbrev zCoord : Fin 44 := 19
/-- Current DFS frame left endpoint `l`. -/
abbrev zL : Fin 44 := 20
/-- Current DFS frame right endpoint `r`. -/
abbrev zR : Fin 44 := 21
/-- Current DFS frame midpoint `mid`. -/
abbrev zMid : Fin 44 := 22
/-- Outer loop index `i`. -/
abbrev zI : Fin 44 := 23
/-- Inner loop index `j`. -/
abbrev zJ : Fin 44 := 24
/-- Auxiliary loop index `k`. -/
abbrev zK : Fin 44 := 25

/-- Register embedding of `MergeSort.mergeSortPerm` (`Fin 18`) into scratch bank `26..43`. -/
@[expose] def msMap : Fin 18 → Fin 44
  | 0 => 26
  | 1 => 40
  | 2 => 41
  | 3 => 43
  | 17 => 42
  | ⟨i, hi⟩ => ⟨i + 23, by omega⟩

/-- Register embedding of `NatLog.program` (`Fin 4`) into scratch bank `26..29`. -/
private abbrev logMap (i : Fin 4) : Fin 44 := ⟨i.val + 26, by omega⟩

/-- Scratch register `26`. -/
abbrev zS0 : Fin 44 := 26
/-- Scratch register `27`. -/
abbrev zS1 : Fin 44 := 27
/-- Scratch register `28`. -/
abbrev zS2 : Fin 44 := 28
/-- Scratch register `29`. -/
abbrev zS3 : Fin 44 := 29
/-- Scratch register `30`. -/
abbrev zS4 : Fin 44 := 30
/-- Scratch register `31`. -/
abbrev zS5 : Fin 44 := 31
/-- Scratch register `32`. -/
abbrev zS6 : Fin 44 := 32
/-- Scratch register `33`. -/
abbrev zS7 : Fin 44 := 33
/-- Scratch register `34`. -/
abbrev zS8 : Fin 44 := 34
/-- Scratch register `35`. -/
abbrev zS9 : Fin 44 := 35
/-- Scratch register `36`. -/
abbrev zS10 : Fin 44 := 36
/-- Scratch register `37`. -/
abbrev zS11 : Fin 44 := 37
/-- Scratch register `40`. -/
abbrev zS14 : Fin 44 := 40
/-- Scratch register `41`. -/
abbrev zS15 : Fin 44 := 41
/-- Scratch register `42`. -/
abbrev zS16 : Fin 44 := 42
/-- Scratch register `43`. -/
abbrev zS17 : Fin 44 := 43

end ChanDomReg

open ChanDomReg

/-- Any outer register `< 26` is distinct from any scratch register `≥ 26`. -/
theorem ne_of_lt_26_le {r s : Fin 44} (hr : r.val < 26) (hs : 26 ≤ s.val) : r ≠ s :=
  fun e => by
    subst e
    omega

/-- `msMap` embeds `Fin 18` injectively into `Fin 44`. -/
theorem msMap_injective : Function.Injective msMap := by decide

/-- Every image of `msMap` lies in the scratch bank `26..43`. -/
theorem msMap_ge_26 : ∀ j : Fin 18, 26 ≤ (msMap j).val := by decide

private theorem logMap_injective : Function.Injective logMap := by
  intro a b h
  simp only [logMap, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

/-- Word-RAM subroutine computing `zD ← chanSlabSize zT` via two calls to `NatLog.program`. -/
def computeChanSlabSizeCode : Code .standard 44 := ram[
  zS0 ← zT + zTwo;
  ⟪NatLog.program.rename logMap⟫;
  zD ← zS1;
  zS0 ← zS1 + zTwo;
  ⟪NatLog.program.rename logMap⟫;
  zS2 ← #3;
  zS2 ← zS2 * zS1;
  zD ← zD / zS2;
  if zD < zOne then [ zD ← #1 ] else [ zD ← zD ] ]

/-- `computeChanSlabSizeCode` never reads word width. -/
theorem not_readsWidth_computeChanSlabSizeCode : ¬computeChanSlabSizeCode.ReadsWidth := by
  simp only [computeChanSlabSizeCode, Code.ReadsWidth, Code.readsWidth_rename]
  decide

/-- `computeChanSlabSizeCode` is randomness-free. -/
theorem isRandFree_computeChanSlabSizeCode : computeChanSlabSizeCode.IsRandFree := by
  simp only [computeChanSlabSizeCode, Code.IsRandFree]
  decide

/-- `computeChanSlabSizeCode` preserves every outer register `< 26` other than `zD`. -/
private theorem preserves_computeChanSlabSizeCode {i : Fin 44} (hi : i.val < 26) (hne : i ≠ zD) :
    computeChanSlabSizeCode.Preserves i := by
  have hlog_ne : ∀ j : Fin 4, logMap j ≠ i := fun j heq => by
    have : (logMap j).val = i.val := congrArg Fin.val heq
    dsimp only [logMap] at this
    omega
  have hpres_log : (NatLog.program.rename logMap).Preserves i :=
    Code.preserves_rename_of_forall_ne NatLog.program logMap i hlog_ne
  have hne' : i.val ≠ 12 := fun h => hne (Fin.ext h)
  simp only [computeChanSlabSizeCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    hpres_log, true_and, Fin.ext_iff, zS0, zS1, zS2, zD]
  omega

/-- Execution spec for `computeChanSlabSizeCode`. -/
theorem exec_computeChanSlabSizeCode {w t : ℕ} (x : Data 44)
    (ht : x.regs zT = t) (ho : x.regs zOne = 1) (htwo : x.regs zTwo = 2)
    (hfit : Fits w (3 * (t + 2) + 4)) :
    ∃ y, ExecWithin w computeChanSlabSizeCode x y (8 * Nat.log 2 (t + 2) + 30) ∧
      y.regs zD = chanSlabSize t ∧ y.mem = x.mem ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zD → y.regs i = x.regs i := by
  set b := Nat.log 2 (t + 2)
  set ll := Nat.log 2 (b + 2)
  have hb_le : b ≤ t + 2 := Nat.log_le_self 2 (t + 2)
  have hll_le : ll ≤ b + 2 := Nat.log_le_self 2 (b + 2)
  have hll_le_b : ll ≤ b := by
    rcases (by omega : b = 0 ∨ b = 1 ∨ 2 ≤ b) with hb0 | hb1 | hb2
    · have h1 : 1 ≤ b := Nat.le_log_of_pow_le Nat.one_lt_two (by omega : 2 ^ 1 ≤ t + 2)
      omega
    · simp only [ll, hb1]
      decide
    · have h1 : b + 2 < 2 ^ (b + 1) := by
        have hlt : b < 2 ^ b := Nat.lt_two_pow_self
        have hpos : 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ b)
        rw [pow_succ]
        omega
      exact Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow Nat.one_lt_two (by omega)).mpr h1)
  have hlog_ne (r : Fin 44) (hr : r.val < 26) : ∀ j : Fin 4, logMap j ≠ r := fun j heq => by
    have : (logMap j).val = r.val := congrArg Fin.val heq
    dsimp only [logMap] at this
    omega
  have hfit2 : Fits w 2 := by fits
  have hfit_div : Fits w (b / (3 * ll)) := hfit.of_le ((Nat.div_le_self _ _).trans (by omega))
  -- Phase 1: first `NatLog` call for `b = ⌊log₂(t + 2)⌋`, then second for `ll = ⌊log₂(b + 2)⌋`.
  have hrun : ∃ y, ExecWithin w computeChanSlabSizeCode x y (8 * b + 30) ∧
      y.regs zD = chanSlabSize t ∧ y.mem = x.mem := by
    refine WP.exists_execWithin ?_
    unfold computeChanSlabSizeCode
    wram_exec (disch := first | assumption | fits | omega) [ht, htwo]
    refine WP.of_spec (ExecWithin.rename_post logMap_injective
      (NatLog.exec ((x.set zS0 (t + 2)).comap logMap) hfit2
        (by simp [Data.comap, logMap, NatLog.arg, hfit.of_le (by omega : t + 2 ≤ _)])
        (by simp [Data.comap, logMap, NatLog.arg, b, hfit.of_le (by omega : b + 1 ≤ _)]))) ?_
    rintro y₁ ⟨⟨hy1_res, hy1_mem, _, _⟩, hy1_frame⟩
    have hy1_b : y₁.regs zS1 = b := by
      simpa [Data.comap, logMap, NatLog.result, NatLog.arg, b] using hy1_res
    have hy1_two : y₁.regs zTwo = 2 := by
      have hf := hy1_frame zTwo (hlog_ne zTwo (by decide))
      wram_simp [htwo] at hf
      exact hf
    have hy1_one : y₁.regs zOne = 1 := by
      have hf := hy1_frame zOne (hlog_ne zOne (by decide))
      wram_simp [ho] at hf
      exact hf
    wram_exec (disch := first | assumption | fits | omega) [hy1_b, hy1_two]
    refine WP.of_spec (ExecWithin.rename_post logMap_injective
      (NatLog.exec (((y₁.set zD b).set zS0 (b + 2)).comap logMap) hfit2
        (by simp [Data.comap, logMap, NatLog.arg, hfit.of_le (by omega : b + 2 ≤ _)])
        (by simp [Data.comap, logMap, NatLog.arg, ll, hfit.of_le (by omega : ll + 1 ≤ _)]))) ?_
    rintro y₂ ⟨⟨hy2_res, hy2_mem, _, _⟩, hy2_frame⟩
    have hy2_ll : y₂.regs zS1 = ll := by
      simpa [Data.comap, logMap, NatLog.result, NatLog.arg, ll] using hy2_res
    have hy2_D : y₂.regs zD = b := by
      have hf := hy2_frame zD (hlog_ne zD (by decide))
      wram_simp at hf
      exact hf
    have hy2_one : y₂.regs zOne = 1 := by
      have hf := hy2_frame zOne (hlog_ne zOne (by decide))
      wram_simp [hy1_one] at hf
      exact hf
    have hy2_m : y₂.mem = x.mem := hy2_mem.trans hy1_mem
    have harg1 : ((x.set zS0 (t + 2)).comap logMap).regs NatLog.arg = t + 2 := by
      simp [Data.comap, logMap, NatLog.arg]
    have harg2 : (((y₁.set zD b).set zS0 (b + 2)).comap logMap).regs NatLog.arg = b + 2 := by
      simp [Data.comap, logMap, NatLog.arg]
    wram_exec (disch := first | assumption | fits | omega) [hy2_ll, hy2_D, hy2_one, hfit_div]
    · refine ⟨?_, ?_, by wram_simp [hy2_m]⟩
      · rw [harg1, harg2]
        omega
      · wram_simp [chanSlabSize]
        change 1 = max 1 (b / (3 * ll))
        exact (Nat.max_eq_left (by omega)).symm
    · refine ⟨?_, ?_, by wram_simp [hy2_m]⟩
      · rw [harg1, harg2]
        omega
      · wram_simp [chanSlabSize]
        change b / (3 * ll) = max 1 (b / (3 * ll))
        exact (Nat.max_eq_right (by omega)).symm
  obtain ⟨y, he, hyD, hymem⟩ := hrun
  exact ⟨y, he, hyD, hymem, fun i hi hne =>
    he.regs_eq (preserves_computeChanSlabSizeCode hi hne)⟩

/-! ## Range-Fill and Fisher–Yates Decoding Subroutines in Word-RAM -/

/-- Writes `List.range rLim` into memory starting at `rBase`. -/
def fillRangeLoop (rBase rLim rIdx rOne rTmp : Fin 44) : Code .standard 44 := ram[
  rIdx ← #0;
  while rIdx < rLim do [
    rTmp ← rBase + rIdx;
    *rTmp ← rIdx;
    rIdx ← rIdx + rOne ] ]

/-- `fillRangeLoop` never reads word width. -/
theorem not_readsWidth_fillRangeLoop (rBase rLim rIdx rOne rTmp : Fin 44) :
    ¬(fillRangeLoop rBase rLim rIdx rOne rTmp).ReadsWidth := by
  simp [fillRangeLoop, Code.ReadsWidth, Op.bin, Op.ReadsWidth]

/-- `fillRangeLoop` is randomness-free. -/
theorem isRandFree_fillRangeLoop (rBase rLim rIdx rOne rTmp : Fin 44) :
    (fillRangeLoop rBase rLim rIdx rOne rTmp).IsRandFree := by
  simp [fillRangeLoop, Code.IsRandFree]

/-- `fillRangeLoop` preserves every register other than `rIdx` and `rTmp`. -/
private theorem preserves_fillRangeLoop {rBase rLim rIdx rOne rTmp i : Fin 44}
    (hidx : i ≠ rIdx) (htmp : i ≠ rTmp) :
    (fillRangeLoop rBase rLim rIdx rOne rTmp).Preserves i := by
  simp only [fillRangeLoop, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    reduceCtorEq, not_false_eq_true, true_and]
  exact ⟨hidx.symm, htmp.symm, hidx.symm⟩

private structure FillRangeInv (rBase rLim rOne : Fin 44) (base N : ℕ)
    (xmem : ℕ → ℕ) (k : ℕ) (s : Data 44) : Prop where
  rB : s.regs rBase = base
  rL : s.regs rLim = N
  rO : s.regs rOne = 1
  mod : Modifies (Block.mk base N).footprint xmem s.mem
  hold : Block.HoldsList base (List.range k) s.mem

/-- Execution spec for `fillRangeLoop`: populates `[base, base + N)` with `0, 1, ..., N - 1`. -/
theorem exec_fillRangeLoop {w base N : ℕ} {rBase rLim rIdx rOne rTmp : Fin 44}
    (hnd : [rBase, rLim, rIdx, rOne, rTmp].Nodup)
    (x : Data 44) (hB : x.regs rBase = base) (hL : x.regs rLim = N) (hO : x.regs rOne = 1)
    (hfit : Fits w (base + N + 1)) :
    ∃ y, ExecWithin w (fillRangeLoop rBase rLim rIdx rOne rTmp) x y (5 * N + 3) ∧
      Modifies (Block.mk base N).footprint x.mem y.mem ∧
      Block.HoldsList base (List.range N) y.mem ∧
      ∀ i : Fin 44, i ≠ rIdx → i ≠ rTmp → y.regs i = x.regs i := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨_, h_bi, _, h_bt⟩, ⟨h_li, _, h_lt⟩, ⟨h_io, h_it⟩, ⟨h_ot, _⟩⟩ := hnd
  have h1 : rIdx ≠ rBase := Ne.symm h_bi
  have h2 : rIdx ≠ rLim := Ne.symm h_li
  have h3 : rIdx ≠ rOne := h_io
  have h4 : rIdx ≠ rTmp := h_it
  have h5 : rTmp ≠ rBase := Ne.symm h_bt
  have h6 : rTmp ≠ rLim := Ne.symm h_lt
  have h7 : rTmp ≠ rOne := Ne.symm h_ot
  let P := FillRangeInv rBase rLim rOne base N x.mem
  have hrun : ∃ y, ExecWithin w (fillRangeLoop rBase rLim rIdx rOne rTmp) x y (5 * N + 3) ∧
      P N y := by
    refine WP.exists_execWithin ?_
    unfold fillRangeLoop
    wram_exec
    refine WP.of_spec (ExecWithin.loop_count (index := rIdx) (limit := rLim) (N := N) (T := 3) P
      (fun _ hs => hs.rL) (by
        intro s hs hlt
        set k := s.regs rIdx
        have he1 : Exec (B := .standard) w (.op (.bin .add rTmp rBase rIdx)) s
            (s.set rTmp (base + k)) 1 := by
          simpa [hs.rB, BinOp.eval, k] using Exec.bin (w := w) (x := s) (f := .add)
            (d := rTmp) (i := rBase) (j := rIdx) (by
              simp only [hs.rB, BinOp.eval]
              fits)
        have he2 : Exec (B := .standard) w (.op (.store rTmp rIdx)) (s.set rTmp (base + k))
            ((s.set rTmp (base + k)).write (base + k) k) 1 :=
          Exec.op (by simp [Op.eval, h4, k])
        have he3 : Exec (B := .standard) w (.op (.bin .add rIdx rIdx rOne))
            ((s.set rTmp (base + k)).write (base + k) k)
            (((s.set rTmp (base + k)).write (base + k) k).set rIdx (k + 1)) 1 := by
          simpa [h4, h7.symm, hs.rO, BinOp.eval, k] using
            Exec.bin (w := w) (x := (s.set rTmp (base + k)).write (base + k) k)
              (f := .add) (d := rIdx) (i := rIdx) (j := rOne)
              (by
                simp only [Data.write_regs, Data.set_regs, Function.update_of_ne h4,
                  Function.update_of_ne h7.symm, hs.rO, BinOp.eval]
                fits)
        refine ⟨_, (he1.seq (he2.seq he3)).within,
          ⟨by simp [Data.set_regs, Data.write_regs, h1.symm, h5.symm, hs.rB],
           by simp [Data.set_regs, Data.write_regs, h2.symm, h6.symm, hs.rL],
           by simp [Data.set_regs, Data.write_regs, h3.symm, h7.symm, hs.rO],
           by simpa [Data.write_mem] using modifies_update_of_mem hs.mod (by omega) (by omega),
           by
             rw [List.range_succ]
             simpa [Data.write_mem, List.length_range] using
               holdsList_append_singleton_update (v := k) hs.hold⟩,
          by simp [Data.set_regs, Data.write_regs]⟩)
      (by simp)
      ⟨by simp [Data.set_regs, h1.symm, hB], by simp [Data.set_regs, h2.symm, hL],
       by simp [Data.set_regs, h3.symm, hO], Modifies.refl _ _,
       fun q => by
         have hlt := q.isLt
         simp at hlt⟩) ?_
    rintro y ⟨hPy, _⟩
    refine ⟨?_, hPy⟩
    simp only [Data.set_regs, Function.update_self]
    omega
  obtain ⟨y, he, hPy⟩ := hrun
  exact ⟨y, he, hPy.mod, hPy.hold, fun i hi1 hi2 =>
    he.regs_eq (preserves_fillRangeLoop hi1 hi2)⟩

/-- Word-RAM Fisher–Yates decoder writing `fyDecode zDs zPIdx` into `work[0..ds)` using scratch
pool memory `work[d..d+ds)`. -/
def fyDecodeCode : Code .standard 44 := ram[
  zS0 ← zWork + zD;
  ⟪fillRangeLoop zS0 zDs zI zOne zS1⟫;
  zS1 ← zPIdx;
  zI ← #0;
  while zI < zDs do [
    zS2 ← zDs - zI;
    zS3 ← zS1 % zS2;
    zS1 ← zS1 / zS2;
    zS4 ← zS0 + zS3;
    zS5 ← *zS4;
    zS6 ← zWork + zI;
    *zS6 ← zS5;
    zS2 ← zS2 - zOne;
    zS6 ← zS0 + zS2;
    zS5 ← *zS6;
    *zS4 ← zS5;
    zI ← zI + zOne ] ]

/-- `fyDecodeCode` never reads word width. -/
theorem not_readsWidth_fyDecodeCode : ¬fyDecodeCode.ReadsWidth := by
  simp only [fyDecodeCode, Code.ReadsWidth, not_readsWidth_fillRangeLoop, false_or]
  decide

/-- `fyDecodeCode` is randomness-free. -/
theorem isRandFree_fyDecodeCode : fyDecodeCode.IsRandFree := by
  simp only [fyDecodeCode, Code.IsRandFree, isRandFree_fillRangeLoop, and_true]

/-- `fyDecodeCode` preserves every outer register `< 26` other than `zI`. -/
private theorem preserves_fyDecodeCode {i : Fin 44} (hi : i.val < 26) (hne : i ≠ zI) :
    fyDecodeCode.Preserves i := by
  have hne' : i.val ≠ 23 := fun h => hne (Fin.ext h)
  have hfill : (fillRangeLoop zS0 zDs zI zOne zS1).Preserves i :=
    preserves_fillRangeLoop hne (ne_of_lt_26_le hi (by decide))
  simp only [fyDecodeCode, Code.Preserves, Op.bin, Op.dest, ne_eq, Option.some.injEq,
    reduceCtorEq, not_false_eq_true, true_and, hfill, Fin.ext_iff,
    zS0, zS1, zS2, zS3, zS4, zS5, zS6, zI]
  omega

/-- Ghost state after `k` steps of iterative Fisher–Yates decoding. -/
private structure FyIterState where
  out : List ℕ
  pool : List ℕ
  rem : ℕ

private def fyIterState : ℕ → ℕ → List ℕ → ℕ → FyIterState
  | 0, _, pool, rem => ⟨[], pool, rem⟩
  | k + 1, ds, pool, rem =>
    let len := ds - k
    let prev := fyIterState k ds pool rem
    let q := prev.rem % len
    let step := fyStep prev.pool q
    ⟨prev.out ++ [step.1], step.2, prev.rem / len⟩

private theorem fyIterState_append (k ds : ℕ) (pool : List ℕ) (rem : ℕ) (hds : k ≤ ds)
    (hlen : pool.length = ds) :
    (fyIterState k ds pool rem).out.length = k ∧
      (fyIterState k ds pool rem).pool.length = ds - k ∧
      (fyIterState k ds pool rem).out ++
        fyDecodeLoop (ds - k) (fyIterState k ds pool rem).pool (fyIterState k ds pool rem).rem =
        fyDecodeLoop ds pool rem := by
  induction k with
  | zero =>
    simp only [fyIterState, Nat.sub_zero, List.length_nil, List.nil_append, hlen, and_self]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    dsimp only [fyIterState]
    set st := fyIterState k ds pool rem
    have hsub : ds - k = (ds - (k + 1)) + 1 := by omega
    have hq_lt : st.rem % (ds - k) < st.pool.length := by
      rw [h2]
      exact Nat.mod_lt _ (by omega)
    obtain ⟨_, hstep_len⟩ := fyStep_perm hq_lt
    refine ⟨by simp [h1], ?_, ?_⟩
    · rw [hstep_len, h2]
      omega
    rw [List.append_assoc, List.singleton_append]
    have hloop : fyDecodeLoop (ds - k) st.pool st.rem =
        (fyStep st.pool (st.rem % (ds - k))).1 ::
          fyDecodeLoop (ds - (k + 1)) (fyStep st.pool (st.rem % (ds - k))).2
            (st.rem / (ds - k)) := by
      conv_lhs => rw [hsub, fyDecodeLoop]
      simp only [← hsub]
    rw [← hloop, h3]

private structure FyDecodeInv (work d ds idx : ℕ) (xmem : ℕ → ℕ) (k : ℕ) (s : Data 44) : Prop where
  rWork : s.regs zWork = work
  rDs : s.regs zDs = ds
  rOne : s.regs zOne = 1
  rPoolBase : s.regs zS0 = work + d
  rRem : s.regs zS1 = (fyIterState k ds (List.range ds) idx).rem
  mod : Modifies (Block.mk work (2 * d)).footprint xmem s.mem
  holdOut : Block.HoldsList work (fyIterState k ds (List.range ds) idx).out s.mem
  holdPool : Block.HoldsList (work + d) (fyIterState k ds (List.range ds) idx).pool s.mem

/-- Executing `fyDecodeCode` writes `fyDecode ds idx` into `[work, work + ds)` within
`20 * ds + 10` steps, modifying only `[work, work + 2 * d)`. -/
theorem exec_fyDecodeCode {w work d ds idx : ℕ} (x : Data 44)
    (hwork : x.regs zWork = work) (hd : x.regs zD = d) (hds : x.regs zDs = ds)
    (hidx : x.regs zPIdx = idx) (ho : x.regs zOne = 1) (hds_le : ds ≤ d)
    (hfit : Fits w (work + 2 * d + 2)) (hfit_idx : Fits w idx) :
    ∃ y, ExecWithin w fyDecodeCode x y (20 * ds + 10) ∧
      Modifies (Block.mk work (2 * d)).footprint x.mem y.mem ∧
      Block.HoldsList work (fyDecode ds idx) y.mem ∧
      ∀ i : Fin 44, i.val < 26 → i ≠ zI → y.regs i = x.regs i := by
  let poolBase := work + d
  let P2 := FyDecodeInv work d ds idx x.mem
  have hrun : ∃ y, ExecWithin w fyDecodeCode x y (20 * ds + 10) ∧ P2 ds y := by
    refine WP.exists_execWithin ?_
    unfold fyDecodeCode
    wram_exec (disch := first | assumption | fits | omega) [hwork, hd]
    -- Phase 1: initialize the scratch pool `[work + d, work + d + ds)` to `List.range ds`.
    refine WP.of_spec (exec_fillRangeLoop (base := poolBase) (N := ds) (by decide) _
      (by wram_simp [poolBase]) (by wram_simp [hds]) (by wram_simp [ho])
      (by
        dsimp only [poolBase]
        fits)) ?_
    rintro y₁ ⟨hmod1, hpool1, hy1_r⟩
    have hmod1' : Modifies (Block.mk work (2 * d)).footprint x.mem y₁.mem := fun a ha => by
      simp only [Block.mem_footprint, Block.Owns] at ha
      exact Modifies.block_iff.mp hmod1 a (by
        dsimp only [poolBase]
        omega)
    wram_exec [hy1_r zPIdx (by decide) (by decide), hidx]
    -- Phase 2: iterative swap-and-pop decoding loop over `k = 0 .. ds - 1`.
    refine WP.of_spec (ExecWithin.loop_count (index := zI) (limit := zDs) (N := ds) (T := 13) P2
      (fun _ hs => hs.rDs) (by
        intro s hs hlt
        set k := s.regs zI
        set st := fyIterState k ds (List.range ds) idx
        set len := ds - k
        obtain ⟨hst1_len, hst2_len, _⟩ := fyIterState_append k ds (List.range ds) idx
          (by omega) List.length_range
        have hrem_le : ∀ j, (fyIterState j ds (List.range ds) idx).rem ≤ idx := fun j =>
          Nat.rec le_rfl (fun _ ih => (Nat.div_le_self _ _).trans ih) j
        have hq_lt : st.rem % len < len := Nat.mod_lt _ (by omega)
        have hrem_k : st.rem ≤ idx := hrem_le k
        have hfit_div : Fits w (st.rem / len) := hfit_idx.of_le ((Nat.div_le_self _ _).trans hrem_k)
        have hfit_mod : Fits w (st.rem % len) := hfit.of_le (by omega)
        have hfit_paddr : Fits w (poolBase + st.rem % len) := hfit.of_le (by
          dsimp only [poolBase, len] at *
          omega)
        have hv_mem : s.mem (poolBase + st.rem % len) = st.pool.getD (st.rem % len) 0 :=
          holdsList_getD hs.holdPool (by
            dsimp only [st, len] at *
            omega)
        have hlast_mem : s.mem (poolBase + (len - 1)) = st.pool.getD (len - 1) 0 :=
          holdsList_getD hs.holdPool (by
            dsimp only [st, len] at *
            omega)
        have hss1 : s.regs zS1 = st.rem := hs.rRem
        wram_exec (disch := first | assumption | fits | (dsimp only [poolBase, len] at *; omega))
          [hs.rWork, hs.rDs, hs.rOne, hs.rPoolBase, hss1, hv_mem, hfit_div, hfit_mod, hfit_paddr]
        refine ⟨⟨by wram_simp [hs.rWork], by wram_simp [hs.rDs], by wram_simp [hs.rOne],
          by wram_simp [hs.rPoolBase], ?_, ?_, ?_, ?_⟩, by wram_simp [k]⟩
        · wram_simp
          dsimp only [fyIterState, k, st, len]
        · wram_simp [Data.write_mem]
          exact modifies_update_of_mem
            (modifies_update_of_mem hs.mod (by omega) (by omega))
            (by
              dsimp only [poolBase, len, k] at *
              omega)
            (by
              dsimp only [poolBase, len, k] at *
              omega)
        · have h1 := holdsList_append_singleton_update (v := (fyStep st.pool (st.rem % len)).1)
            hs.holdOut
          intro j
          have hj_lt : j.val < st.out.length + 1 := by simpa [fyIterState, st] using j.isLt
          have hne_addr : work + j.val ≠ poolBase + st.rem % len := by
            dsimp only [poolBase, st, len, k] at *
            omega
          dsimp only [Block.read]
          wram_simp [Data.write_mem]
          rw [Function.update_of_ne hne_addr]
          have hmem_eq : s.mem (poolBase + st.rem % len) = st.pool.getD (st.rem % len) 0 := hv_mem
          rw [hmem_eq, Fin.getElem_fin]
          simpa only [fyIterState, fyStep, st, len, k, hst1_len] using
            h1.get j.val (by simpa using hj_lt)
        · intro j
          have hj_lt : j.val < len - 1 := by
            simpa [fyIterState, fyStep, hst2_len, st, len] using j.isLt
          dsimp only [Block.read]
          wram_simp [Data.write_mem]
          rw [Fin.getElem_fin]
          simp only [fyIterState, fyStep, hst2_len, List.getElem_take, List.getElem_set]
          by_cases hjq : j.val = st.rem % len
          · have haddr_eq : poolBase + j.val = poolBase + st.rem % len := by omega
            rw [haddr_eq, Function.update_self, hlast_mem, ite_eq_left hjq.symm]
          · rw [ite_eq_right (Ne.symm hjq)]
            update_simp [poolBase, len, k]
            exact hs.holdPool.get j.val (by
              dsimp only [st, len] at *
              omega))
      (by
        wram_simp
        omega)
      ⟨by wram_simp [hy1_r zWork (by decide) (by decide), hwork],
       by wram_simp [hy1_r zDs (by decide) (by decide), hds],
       by wram_simp [hy1_r zOne (by decide) (by decide), ho],
       by wram_simp [hy1_r zS0 (by decide) (by decide), poolBase],
       by wram_simp [fyIterState], hmod1', fun j => Fin.elim0 j,
       by simpa [fyIterState] using hpool1⟩) ?_
    rintro y ⟨hPy, _⟩
    refine ⟨?_, hPy⟩
    wram_simp
    omega
  obtain ⟨y, he, hPy⟩ := hrun
  obtain ⟨_, _, hfy_out⟩ := fyIterState_append ds ds (List.range ds) idx le_rfl List.length_range
  have heq_fy : (fyIterState ds ds (List.range ds) idx).out = fyDecode ds idx := by
    simpa only [fyDecode, Nat.sub_self, fyDecodeLoop, List.append_nil] using hfy_out
  exact ⟨y, he, hPy.mod, heq_fy ▸ hPy.holdOut, fun i hi hne =>
    he.regs_eq (preserves_fyDecodeCode hi hne)⟩

end Cslib.Algorithms.WordRAM.ThreeSum.UnrestrictedSubquad
