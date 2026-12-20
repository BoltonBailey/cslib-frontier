/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Multiword.Exact
public import CslibFrontier.Computability.WordRAM.WordSize.BitStream
import CslibFrontier.Tactic.FinIndex
import CslibFrontier.Tactic.Fits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Word-RAM word-size helpers and limb/word conversion routines

Basis parameterization (`wordBasis`), literal bit-length accounting (`maxConstBits`), arithmetic
and register-map transport helpers, and register-only word/limb conversion subroutines
(`loadWordConstCode`, `radixSetupCode`, `splitWordCode`, `loadConstCode`, `assembleSatCode`,
`assembleLimbsCode`).

## Main definitions

* `Cslib.WordRAM.WordSize.wordBasis`, `maxConstBits`, `loadWordConstCode`, `radixSetupCode`,
  `splitWordIn`, `splitWordOut`, `splitWordCode`, `loadConstCode`, `assembleLim`, `assembleOut`,
  `assembleSat`, `assembleIn`, `assembleSatCode`, `assembleLimbsCode`.

## Main results

* `two_pow_le_radix_pow`, `le_packedWords_of_le`, `bounded_of_map_eq`, `value_of_map_eq`,
  `eq_zero_of_add_mul_lt`, `isRegOnlyCode_rename`,
  `loadWordConstCode_exec`, `radixSetupCode_exec`, `splitWordCode_exec`, `loadConstCode_exec`,
  `assembleSatCode_exec`, `assembleLimbsCode_exec`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_cons value_congr value_eq_zero_of_forall
  one_lt_radix radix_sq_le radix_fits)
open Cslib.WordRAM.Multiword.Workspace (total carry base zero IsDigit digit_ne)
open Cslib.WordRAM.Multiword.Schoolbook (registers registers_bounds nodup_registers)
open Cslib.WordRAM.Multiword.Exact

/-! ## Section 1: Shared basis parameter and arithmetic helpers -/

/-- Select the exact (`true`) or standard (`false`) Word-RAM operation basis so both share one
compiler and simulation proof. -/
@[expose] def wordBasis (isExact : Bool) : Basis :=
  match isExact with
  | true => .exact
  | false => .standard

/-- Evaluate a binary operation under `wordBasis isExact`. -/
@[expose] def evalWordBin (isExact : Bool) (f : BinOp) (a b : ℕ) : Option ℕ :=
  if isExact then f.evalExact a b else some (f.eval a b)

/-- Maximum `Nat.log 2 c + 1` across all `Op.const` literals in a structured program (`0` if the
program contains no constant instructions). -/
@[expose] def maxConstBits {B : Basis} {r : ℕ} : Code B r → ℕ
  | .op (.const _ v) => Nat.log 2 v + 1
  | .seq c₁ c₂ | .branch _ c₁ c₂ => max (maxConstBits c₁) (maxConstBits c₂)
  | .loop _ body | .loopUntil _ body => maxConstBits body
  | .skip | .op _ | .rand _ _ => 0

private theorem log2_div_two_add_one {c : ℕ} (hc : 4 ≤ c) :
    Nat.log 2 (c / 2) + 1 = Nat.log 2 c := by
  conv_rhs => rw [Nat.log_of_one_lt_of_le Nat.one_lt_two (by omega)]

/-- Any `d` little-endian `Multiword.radix w₂` digits span at least `2 ^ w₁` values once
`w₁ ≤ d * (w₂ / 2)`. -/
theorem two_pow_le_radix_pow {d w₁ w₂ : ℕ} (hcap : w₁ ≤ d * (w₂ / 2)) :
    2 ^ w₁ ≤ radix w₂ ^ d := by
  rw [radix, ← pow_mul, Nat.mul_comm]
  exact Nat.pow_le_pow_right Nat.two_pos hcap

/-- Packing `S` words at least as wide as the target word width `w₂ > 0` requires at least `S`
physical words. -/
theorem le_packedWords_of_le {S w₁ w₂ : ℕ} (hw₂ : 0 < w₂) (hle : w₂ ≤ w₁) :
    S ≤ packedWords S w₁ w₂ := by
  have h1 : S * w₂ ≤ S * w₁ := Nat.mul_le_mul_left S hle
  have h2 : S * w₁ ≤ w₂ * packedWords S w₁ w₂ := mul_le_mul_packedWords hw₂
  exact Nat.le_of_mul_le_mul_left (by nlinarith) hw₂

/-- Any in-bounds logical address `idx < S` fits in a target `w₂`-bit word. -/
theorem fits_idx_of_packed {base S w₁ w₂ idx : ℕ} (hw₂ : 0 < w₂)
    (hidx_lt : Fits w₁ idx) (hidx : idx < S) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) :
    Fits w₂ idx := by
  rcases le_or_gt w₁ w₂ with hle | hgt
  · exact hidx_lt.mono hle
  · exact lt_of_lt_of_le hidx ((le_packedWords_of_le hw₂ hgt.le).trans (by omega))

private theorem value_reverse_aux {r : ℕ} (β : ℕ) (x : Data r) (ds : List (Fin r)) (acc : ℕ) :
    ds.reverse.foldl (fun a i => a * β + x.regs i) acc =
      acc * β ^ ds.length + value β x ds := by
  induction ds generalizing acc with
  | nil => simp [value]
  | cons d ds ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      value_cons, List.length_cons, pow_succ, ih]
    ring

/-- Transport limb digit-boundedness across register lists holding identical values. -/
theorem bounded_of_map_eq {r₁ r₂ β : ℕ} {x₁ : Data r₁} {x₂ : Data r₂}
    {ds₁ : List (Fin r₁)} {ds₂ : List (Fin r₂)} (hmap : ds₂.map x₂.regs = ds₁.map x₁.regs)
    (hbd : Bounded β x₁ ds₁) : Bounded β x₂ ds₂ := fun _ ha => by
  have hm := hmap ▸ List.mem_map_of_mem (f := x₂.regs) ha
  obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hm
  exact hbe ▸ hbd b hb

/-- Transport reconstructed radix value across register lists holding identical values. -/
theorem value_of_map_eq {r₁ r₂ β : ℕ} {x₁ : Data r₁} {x₂ : Data r₂}
    {ds₁ : List (Fin r₁)} {ds₂ : List (Fin r₂)} (hmap : ds₂.map x₂.regs = ds₁.map x₁.regs) :
    value β x₂ ds₂ = value β x₁ ds₁ :=
  congrArg (Nat.ofDigits β) hmap

/-- If `a + c * b < b` in `ℕ`, then the high coefficient `c` is zero. -/
theorem eq_zero_of_add_mul_lt {a c b : ℕ} (heq : a + c * b < b) : c = 0 := by
  by_contra hne
  have := Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero hne)
  omega

/-- Exact static instruction count of `copyBank`. -/
theorem copyBank_size {B : Basis} {r k : ℕ} (src dst : Fin k → Fin r) (idle : Fin r) :
    (copyBank (B := B) src dst idle).size = k + 1 := by
  induction k with
  | zero => rfl
  | succ n ih => simp [copyBank, ih, Nat.add_comm]

private theorem exactBinWithin {r w : ℕ} {f : BinOp} {d i j : Fin r} {x : Data r} {v : ℕ}
    (hf : f.evalExact (x.regs i) (x.regs j) = some v) (hv : Fits w v) :
    ExecWithin (B := .exact) w (.op (.exactBin f d i j)) x (x.set d v) 1 :=
  ExecWithin.op (by
    simp only [Op.eval_exactBin, hf, Option.bind_some]
    exact Data.put_of_fits hv)

/-- One-step `ExecBounded` rule for a register-only exact binary operation. -/
theorem exactBinBounded {r w L : ℕ} {f : BinOp} {d i j : Fin r} {x : Data r} {v : ℕ}
    (hf : f.evalExact (x.regs i) (x.regs j) = some v) (hv : Fits w v) :
    ExecBounded (B := .exact) w L (.op (.exactBin f d i j)) x (x.set d v) 1 :=
  ExecBounded.op trivial
    (by
      simp only [Op.eval_exactBin, hf, Option.bind_some]
      exact Data.put_of_fits hv)

/-- One-step `ExecBounded` rule for copying a register with a known value. -/
theorem copyEq {r w L : ℕ} {d s : Fin r} {x : Data r} {v : ℕ} (h : x.regs s = v) :
    ExecBounded (B := .exact) w L (.op (.copy d s)) x (x.set d v) 1 :=
  h ▸ ExecBounded.copy

private theorem two_pow_pred_add_pred {w : ℕ} (hw : 1 ≤ w) :
    2 ^ (w - 1) + (2 ^ (w - 1) - 1) = 2 ^ w - 1 := by
  have h : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
    rw [← Nat.two_mul, ← pow_succ', Nat.sub_add_cancel hw]
  have hp : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
  omega

/-! ## Section 2: Single-word and multi-limb register conversion helpers -/

/-- Synthesize literal `c` in register `dst` using scratch register `tmp`: emits a single direct
`.const` for `c < 4` and builds larger literals MSB-first in base `2`. -/
def loadWordConstCode {r : ℕ} (dst tmp : Fin r) (c : ℕ) : Code .exact r :=
  if _ : c < 4 then
    .op (.const dst c)
  else
    .seq (loadWordConstCode dst tmp (c / 2))
      (.seq (.op (.exactBin .add dst dst dst))
        (if c % 2 = 1 then
          .seq (.op (.const tmp 1)) (.op (.exactBin .add dst dst tmp))
        else .skip))
termination_by c

/-- `loadWordConstCode` uses only register instructions. -/
theorem loadWordConstCode_isRegOnlyCode {r : ℕ} (dst tmp : Fin r) (c : ℕ) :
    IsRegOnlyCode (loadWordConstCode dst tmp c) := by
  unfold loadWordConstCode
  split_ifs
  · trivial
  · exact ⟨loadWordConstCode_isRegOnlyCode dst tmp (c / 2), trivial, trivial, trivial⟩
  · exact ⟨loadWordConstCode_isRegOnlyCode dst tmp (c / 2), trivial, trivial⟩
termination_by c

/-- `loadWordConstCode dst tmp c` loads any word-fitting literal `c` (`Fits w c`) in at most
`3 * (Nat.log 2 c + 1)` exact-basis instructions, preserving `mem` and all registers other than
`dst` and `tmp`. -/
theorem loadWordConstCode_exec {r w : ℕ} {dst tmp : Fin r} (hne : dst ≠ tmp) (c : ℕ)
    (hc : Fits w c) (x : Data r) :
    ∃ y, ExecWithin w (loadWordConstCode dst tmp c) x y (3 * (Nat.log 2 c + 1)) ∧
      y.regs dst = c ∧ y.mem = x.mem ∧ ∀ i, i ≠ dst → i ≠ tmp → y.regs i = x.regs i := by
  unfold loadWordConstCode
  by_cases h4 : c < 4
  · rw [dite_eq_left h4]
    exact ⟨x.set dst c, (ExecWithin.const hc).mono (by omega), by simp, rfl,
      fun i hd _ => by simp [hd]⟩
  · rw [dite_eq_right h4]
    have hlog := log2_div_two_add_one (by omega : 4 ≤ c)
    obtain ⟨z, hz, hzd, hzm, hzf⟩ := loadWordConstCode_exec hne (c / 2)
      (hc.of_le (Nat.div_le_self _ _)) x
    have hdbl : ExecWithin (B := .exact) w (.op (.exactBin .add dst dst dst)) z
        (z.set dst (c / 2 + c / 2)) 1 :=
      exactBinWithin (by simp [hzd]) (by fits)
    have h1f : Fits w 1 := by fits
    split_ifs with hodd
    · let u := (z.set dst (c / 2 + c / 2)).set tmp 1
      have hadd1 : ExecWithin (B := .exact) w (.op (.exactBin .add dst dst tmp)) u
          (u.set dst c) 1 :=
        exactBinWithin (by simp [u, hne, show c / 2 + c / 2 + 1 = c by omega]) hc
      exact ⟨u.set dst c, (hz.seq (hdbl.seq ((ExecWithin.const h1f).seq hadd1))).mono (by omega),
        by simp, hzm, fun i hd ht => by simp [u, hd, ht, hzf i hd ht]⟩
    · have heq : c / 2 + c / 2 = c := by omega
      exact ⟨z.set dst c,
        (hz.seq ((heq ▸ hdbl).seq (Cslib.Program.ExecWithin.skip (T := 0)))).mono (by omega),
        by simp, hzm, fun i hd ht => by simp [hd, hzf i hd ht]⟩
termination_by c

/-- Five-instruction exact-basis runtime radix setup (`base := radix w`, `carry := 1`). -/
def radixSetupCode {r : ℕ} : Code .exact (r + 4) :=
  .seq (.op (.exactWidth total)) <|
  .seq (.op (.const carry 2)) <|
  .seq (.op (.exactBin .div zero total carry)) <|
  .seq (.op (.const carry 1)) <|
  .op (.exactBin .shiftLeft base carry zero)

/-- `radixSetupCode` uses only register instructions. -/
theorem radixSetupCode_isRegOnlyCode {r : ℕ} : IsRegOnlyCode (radixSetupCode (r := r)) := by
  simp [radixSetupCode, IsRegOnlyCode, IsRegOnlyOp, Op.exactWidth, Op.exactBin]

private structure RadixSetupPost {r : ℕ} (w : ℕ) (x y : Data (r + 4)) : Prop where
  base_eq : y.regs base = radix w
  carry_eq : y.regs carry = 1
  mem : y.mem = x.mem
  frame : ∀ i, IsDigit i → y.regs i = x.regs i

private theorem radixSetupCode_spec {r w : ℕ} (hw : 2 ≤ w) (x : Data (r + 4)) :
    ∃ y, ExecWithin w radixSetupCode x y 5 ∧ RadixSetupPost w x y := by
  have hsh : 1 <<< (w / 2) = radix w := by
    rw [Nat.shiftLeft_eq, one_mul]
    rfl
  have h2 : Fits w 2 := by fits
  have h1 : Fits w 1 := by fits
  have hh : Fits w (w / 2) := by fits [fits_self w]
  wram_exec [radixSetupCode, fits_self w, h2, h1, hh, radix_fits hw, hsh]
  refine ⟨by wram_simp, by wram_simp, rfl, fun i hi => ?_⟩
  obtain ⟨ht, hc, hb, hz⟩ := digit_ne hi
  wram_simp

/-- Execute `radixSetupCode` in at most `5` steps installing `radix w` and `1`. -/
theorem radixSetupCode_exec {r w : ℕ} (hw : 2 ≤ w) (x : Data (r + 4)) :
    ∃ y, ExecWithin w radixSetupCode x y 5 ∧
      y.regs base = radix w ∧ y.regs carry = 1 ∧ y.mem = x.mem ∧
      ∀ i, IsDigit i → y.regs i = x.regs i :=
  let ⟨y, hy, hp⟩ := radixSetupCode_spec hw x
  ⟨y, hy, hp.base_eq, hp.carry_eq, hp.mem, hp.frame⟩

/-- Input word register for `splitWordCode`. -/
abbrev splitWordIn (d : ℕ) : Fin (d + 5) := ⟨4, by omega⟩

/-- Output little-endian `Multiword.radix w₂` limb registers for `splitWordCode`. -/
abbrev splitWordOut (d : ℕ) : List (Fin (d + 5)) :=
  registers (r := d + 1) 1 d (by omega)

/-- Membership in `splitWordOut d` is equivalent to register index `≥ 5`. -/
@[scoped grind =] theorem mem_splitWordOut_iff {d : ℕ} {i : Fin (d + 5)} :
    i ∈ splitWordOut d ↔ 5 ≤ i.val := by
  constructor
  · intro hi
    have := registers_bounds hi
    omega
  · intro hi
    exact List.mem_ofFn.mpr ⟨⟨i.val - 5, by omega⟩, Fin.ext (by dsimp; omega)⟩

private def splitWordLoop {r : ℕ} : List (Fin (r + 4)) → Code .exact (r + 4)
  | [] => .skip
  | a :: as =>
    .seq (.op (.exactBin .mod a zero base))
      (.seq (.op (.exactBin .div zero zero base)) (splitWordLoop as))

private theorem splitWordLoop_isRegOnlyCode {r : ℕ} (ds : List (Fin (r + 4))) :
    IsRegOnlyCode (splitWordLoop ds) := by
  induction ds with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, trivial, ih⟩

private structure SplitWordLoopPost {r : ℕ} (w : ℕ) (ds : List (Fin (r + 4)))
    (x y : Data (r + 4)) : Prop where
  bdd : Bounded (radix w) y ds
  val : value (radix w) y ds = x.regs zero % radix w ^ ds.length
  base_eq : y.regs base = radix w
  mem : y.mem = x.mem
  frame : ∀ i, i ≠ zero → i ∉ ds → y.regs i = x.regs i

private theorem splitWordLoop_exec {r w : ℕ} (ds : List (Fin (r + 4)))
    (hdig : ∀ i ∈ ds, IsDigit i) (hnd : ds.Nodup) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hzfit : Fits w (x.regs zero)) :
    ∃ y, ExecWithin w (splitWordLoop ds) x y (2 * ds.length) ∧
      SplitWordLoopPost w ds x y := by
  induction ds generalizing x with
  | nil =>
    exact ⟨x, Cslib.Program.ExecWithin.skip,
      ⟨by simp [Bounded], by simp [value, Nat.mod_one], hbase, rfl, fun _ _ _ => rfl⟩⟩
  | cons d ds ih =>
    have hβ : 0 < radix w := Nat.two_pow_pos _
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨_, _, hdb, hdz⟩ := digit_ne (hdig d List.mem_cons_self)
    let x₀ := x.set d (x.regs zero % radix w)
    let x₁ := x₀.set zero (x.regs zero / radix w)
    have hs1 : ExecWithin (B := .exact) w (.op (.exactBin .mod d zero base)) x x₀ 1 :=
      exactBinWithin (by simp [hbase, hβ.ne']) (by fits)
    have hs2 : ExecWithin (B := .exact) w (.op (.exactBin .div zero zero base)) x₀ x₁ 1 :=
      exactBinWithin (by simp [x₀, hbase, hβ.ne', hdb.symm, hdz.symm]) (by fits)
    obtain ⟨y, hy, hp⟩ := ih (fun i hi => hdig i (List.mem_cons_of_mem d hi)) hnd' x₁
      (by simp [x₁, x₀, hdb.symm, hbase])
      (by simp only [x₁, Data.set_regs, Function.update_self]; fits)
    have hyd : y.regs d = x.regs zero % radix w := by
      rw [hp.frame d hdz hdnot]
      simp [x₁, x₀, hdz]
    refine ⟨y, (hs1.seq (hs2.seq hy)).mono (by simp only [List.length_cons]; omega),
      ⟨fun i hi => (List.mem_cons.mp hi).elim (fun h => h ▸ hyd ▸ Nat.mod_lt _ hβ) (hp.bdd i),
        by
          rw [value_cons, hyd, hp.val]
          simp [x₁, pow_succ', Nat.mod_mul],
        hp.base_eq, hp.mem, fun i hiz hid => by
          rw [hp.frame i hiz (List.not_mem_of_not_mem_cons hid)]
          simp [x₁, x₀, hiz, List.ne_of_not_mem_cons hid]⟩⟩

/-- Split a single physical `w₂`-bit word in `splitWordIn d` into `d` little-endian
`Multiword.radix w₂` digits in `splitWordOut d`. -/
def splitWordCode (d : ℕ) : Code .exact (d + 5) :=
  .seq radixSetupCode (.seq (.op (.copy zero (splitWordIn d))) (splitWordLoop (splitWordOut d)))

/-- `splitWordCode` performs no memory accesses or random sampling. -/
theorem splitWordCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (splitWordCode d) :=
  ⟨radixSetupCode_isRegOnlyCode, trivial, splitWordLoop_isRegOnlyCode _⟩

/-- `splitWordCode d` decomposes `x.regs (splitWordIn d)` modulo `radix w₂ ^ d` in `2 * d + 6`
instructions for `2 ≤ w₂`, preserving `mem` and `splitWordIn d`. -/
theorem splitWordCode_exec {w₂ : ℕ} (hw₂ : 2 ≤ w₂) (d : ℕ) (x : Data (d + 5))
    (hfit : Fits w₂ (x.regs (splitWordIn d))) :
    ∃ y, ExecWithin w₂ (splitWordCode d) x y (2 * d + 6) ∧
      Bounded (radix w₂) y (splitWordOut d) ∧
      value (radix w₂) y (splitWordOut d) = x.regs (splitWordIn d) % radix w₂ ^ d ∧
      y.mem = x.mem ∧ y.regs (splitWordIn d) = x.regs (splitWordIn d) := by
  obtain ⟨u, hu, hru⟩ := radixSetupCode_spec hw₂ x
  have huin : u.regs (splitWordIn d) = x.regs (splitWordIn d) := hru.frame _ (by simp [IsDigit])
  obtain ⟨y, hy, hp⟩ := splitWordLoop_exec (w := w₂) (splitWordOut d)
    (by grind [IsDigit]) (Multiword.Schoolbook.nodup_registers 1 d _)
    (u.set zero (u.regs (splitWordIn d))) (by simp [hru.base_eq]) (by simp [huin, hfit])
  exact ⟨y, (hu.seq (ExecWithin.copy.seq hy)).mono (by
      rw [show (splitWordOut d).length = d from List.length_ofFn]
      omega),
    hp.bdd, by simpa [huin, splitWordOut, registers] using hp.val, hp.mem.trans hru.mem,
    by grind [hp.frame]⟩

private def doubleAddBitLoop {r : ℕ} : List (Fin (r + 4)) → Code .exact (r + 4)
  | [] => .skip
  | a :: as =>
    .seq (.op (.exactBin .add total a a)) <|
    .seq (.op (.exactBin .add total total carry)) <|
    .seq (.op (.exactBin .mod a total base)) <|
    .seq (.op (.exactBin .div carry total base)) <|
    doubleAddBitLoop as

private theorem doubleAddBitLoop_isRegOnlyCode {r : ℕ} (ds : List (Fin (r + 4))) :
    IsRegOnlyCode (doubleAddBitLoop ds) := by
  induction ds with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, trivial, trivial, trivial, ih⟩

private theorem doubleAddBitLoop_exec {r w : ℕ} (hw : 2 ≤ w) (ds : List (Fin (r + 4)))
    (hdig : ∀ i ∈ ds, IsDigit i) (hnd : ds.Nodup) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hbd : Bounded (radix w) x ds) (hc : x.regs carry ≤ 1) :
    ∃ y, ExecWithin w (doubleAddBitLoop ds) x y (4 * ds.length) ∧
      Bounded (radix w) y ds ∧
      value (radix w) y ds + y.regs carry * radix w ^ ds.length =
        2 * value (radix w) x ds + x.regs carry ∧
      (y.regs base = radix w ∧ y.mem = x.mem ∧
        ∀ i, i ≠ total → i ≠ carry → i ∉ ds → y.regs i = x.regs i) := by
  induction ds generalizing x with
  | nil =>
    exact ⟨x, Cslib.Program.ExecWithin.skip, by simp [Bounded], by simp [value],
      hbase, rfl, fun _ _ _ _ => rfl⟩
  | cons d ds ih =>
    have hβ : 2 ≤ radix w := one_lt_radix hw
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hdt, hdc, hdb, _⟩ := digit_ne (hdig d List.mem_cons_self)
    have ha : x.regs d < radix w := hbd d List.mem_cons_self
    set t := x.regs d + x.regs d + x.regs carry
    have htfit : Fits w t := lt_of_lt_of_le (by
        have : t = x.regs d + x.regs d + x.regs carry := rfl
        nlinarith) (radix_sq_le w)
    let x₄ := (((x.set total (x.regs d + x.regs d)).set total t).set d (t % radix w)).set carry
      (t / radix w)
    have hx₁ds : ∀ i ∈ ds, x₄.regs i = x.regs i := fun i hi => by
      obtain ⟨hit, hic, _, _⟩ := digit_ne (hdig i (List.mem_cons_of_mem d hi))
      have hne : i ≠ d := fun h => hdnot (h ▸ hi)
      wram_simp [x₄]
    have hqle : t / radix w ≤ 1 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
    obtain ⟨y, hy, hyb, hyeq, hrest⟩ := ih (fun i hi => hdig i (List.mem_cons_of_mem d hi)) hnd' x₄
      (by
        have hdb' : base ≠ d := hdb.symm
        wram_simp [x₄, hbase])
      (fun i hi => hx₁ds i hi ▸ hbd i (List.mem_cons_of_mem d hi)) (by simp [x₄, hqle])
    obtain ⟨hybase, hymem, hyfr⟩ := hrest
    have hyd : y.regs d = t % radix w := (hyfr d hdt hdc hdnot).trans (by wram_simp [x₄])
    have h4 : ExecWithin (B := .exact) w (doubleAddBitLoop (d :: ds)) x y
        (1 + (1 + (1 + (1 + 4 * ds.length)))) :=
      (exactBinWithin rfl (by fits)).seq <|
      (exactBinWithin (by simp [total, carry, t]) htfit).seq <|
      (exactBinWithin (by simp [Fin.ext_iff, total, base, hbase, show radix w ≠ 0 by omega])
        (by fits)).seq <|
      (exactBinWithin (by
        have hdt' : total ≠ d := hdt.symm
        have hdb' : base ≠ d := hdb.symm
        wram_simp [hbase, show radix w ≠ 0 by omega]) (by fits)).seq hy
    refine ⟨y, h4.mono (by
        rw [List.length_cons]
        omega),
      fun i hi => (List.mem_cons.mp hi).elim
        (fun h => h ▸ hyd ▸ Nat.mod_lt t (by omega)) (hyb i),
      ?_, hybase, hymem, fun i hit hic hid =>
        (hyfr i hit hic (List.not_mem_of_not_mem_cons hid)).trans (by
          have hne := List.ne_of_not_mem_cons hid
          wram_simp [x₄])⟩
    rw [value_congr hx₁ds, show x₄.regs carry = t / radix w from by simp [x₄]] at hyeq
    rw [value_cons, value_cons, hyd, List.length_cons, pow_succ]
    have hmd := Nat.mod_add_div t (radix w)
    have htd : t = x.regs d + x.regs d + x.regs carry := rfl
    nlinarith

private def loadConstBits (d c : ℕ) : Code .exact (d + 5) :=
  if _ : c < 4 then
    .seq (.op (.const zero c)) (splitWordLoop (splitWordOut d))
  else
    .seq (loadConstBits d (c / 2))
      (.seq (.op (.const carry (c % 2))) (doubleAddBitLoop (splitWordOut d)))
termination_by c

private theorem loadConstBits_isRegOnlyCode (d c : ℕ) : IsRegOnlyCode (loadConstBits d c) := by
  unfold loadConstBits
  split_ifs
  · exact ⟨trivial, splitWordLoop_isRegOnlyCode _⟩
  · exact ⟨loadConstBits_isRegOnlyCode d (c / 2), trivial, doubleAddBitLoop_isRegOnlyCode _⟩
termination_by c

private theorem loadConstBits_exec {w₂ : ℕ} (hw₂ : 2 ≤ w₂) (d c : ℕ) (hc : c < radix w₂ ^ d)
    (x : Data (d + 5)) (hbase : x.regs base = radix w₂) :
    ∃ y, ExecWithin w₂ (loadConstBits d c) x y ((4 * d + 1) * (Nat.log 2 c + 1) + 2 * d + 1) ∧
      Bounded (radix w₂) y (splitWordOut d) ∧ value (radix w₂) y (splitWordOut d) = c ∧
      (y.regs base = radix w₂ ∧ y.mem = x.mem) := by
  have hdig : ∀ i ∈ splitWordOut d, IsDigit i := by grind [IsDigit]
  have hnd := Multiword.Schoolbook.nodup_registers (r := d + 1) 1 d (by omega)
  unfold loadConstBits
  by_cases h4 : c < 4
  · rw [dite_eq_left h4]
    have hcf : Fits w₂ c :=
      lt_of_lt_of_le h4 (le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw₂))
    obtain ⟨y, hy, hp⟩ := splitWordLoop_exec (w := w₂) (splitWordOut d) hdig hnd
      (x.set zero c) (by simp [hbase]) (by simp [hcf])
    exact ⟨y, ((ExecWithin.const hcf).seq hy).mono (by simp [splitWordOut, registers]; omega),
      hp.bdd, by simpa [splitWordOut, registers, Nat.mod_eq_of_lt hc] using hp.val,
      hp.base_eq, hp.mem⟩
  · rw [dite_eq_right h4]
    have hlog := log2_div_two_add_one (by omega : 4 ≤ c)
    obtain ⟨z, hz, hzb, hzval, hzbm⟩ :=
      loadConstBits_exec hw₂ d (c / 2) (lt_of_le_of_lt (Nat.div_le_self _ _) hc) x hbase
    have hzeq : ∀ i ∈ splitWordOut d, (z.set carry (c % 2)).regs i = z.regs i := fun i hi =>
      Function.update_of_ne (digit_ne (hdig i hi)).2.1 _ _
    obtain ⟨y, hy, hyb, hyeq, hrest⟩ := doubleAddBitLoop_exec hw₂ (splitWordOut d) hdig hnd
      (z.set carry (c % 2)) (by simp [hzbm.1]) (fun i hi => hzeq i hi ▸ hzb i hi)
      (by
        simp only [Data.set_regs, Function.update_self]
        omega)
    obtain ⟨hybase, hymem, _⟩ := hrest
    have hlen_out : (splitWordOut d).length = d := List.length_ofFn
    rw [value_congr hzeq, hzval, show (z.set carry (c % 2)).regs carry = c % 2 from by simp,
      hlen_out, Nat.div_add_mod c 2] at hyeq
    have hcarry0 : y.regs carry = 0 := eq_zero_of_add_mul_lt (hyeq.symm ▸ hc)
    rw [hcarry0, zero_mul, add_zero] at hyeq
    exact ⟨y, (hz.seq ((ExecWithin.const (by fits)).seq hy)).mono (by
        rw [hlen_out, ← hlog]
        nlinarith),
      hyb, hyeq, hybase, hymem.trans hzbm.2⟩
termination_by c

/-- Synthesize a compile-time multi-limb constant `c` in `d` half-word limbs. -/
def loadConstCode (d c : ℕ) : Code .exact (d + 5) :=
  if c < 4 then
    .seq (.op (.const (splitWordIn d) c)) (splitWordCode d)
  else
    .seq radixSetupCode (loadConstBits d c)

/-- `loadConstCode` uses only register instructions. -/
theorem loadConstCode_isRegOnlyCode (d c : ℕ) : IsRegOnlyCode (loadConstCode d c) := by
  unfold loadConstCode
  split_ifs
  · exact ⟨trivial, splitWordCode_isRegOnlyCode d⟩
  · exact ⟨radixSetupCode_isRegOnlyCode, loadConstBits_isRegOnlyCode d c⟩

/-- Execute `loadConstCode` loading `c` into `splitWordOut d`. -/
theorem loadConstCode_exec {w₂ : ℕ} (hw₂ : 2 ≤ w₂) (d c : ℕ) (hc : c < radix w₂ ^ d)
    (x : Data (d + 5)) :
    ∃ y, ExecWithin w₂ (loadConstCode d c) x y ((4 * d + 1) * (Nat.log 2 c + 1) + 2 * d + 7) ∧
      Bounded (radix w₂) y (splitWordOut d) ∧ value (radix w₂) y (splitWordOut d) = c ∧
      y.mem = x.mem := by
  unfold loadConstCode
  split_ifs with h4
  · have hcf : Fits w₂ c :=
      lt_of_lt_of_le h4 (le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right Nat.two_pos hw₂))
    obtain ⟨y, hy, hyb, hyval, hrest⟩ :=
      splitWordCode_exec hw₂ d (x.set (splitWordIn d) c) (by simp [hcf])
    exact ⟨y, ((ExecWithin.const hcf).seq hy).mono (by omega), hyb,
      by simpa [Nat.mod_eq_of_lt hc] using hyval, hrest.1⟩
  · obtain ⟨u, hu, hru⟩ := radixSetupCode_spec hw₂ x
    obtain ⟨y, hy, hyb, hyval, hybm⟩ := loadConstBits_exec hw₂ d c hc u hru.base_eq
    exact ⟨y, (hu.seq hy).mono (by omega), hyb, hyval, hybm.2.trans hru.mem⟩

/-- Saturation threshold register for `assembleSatCode` and `assembleLimbsCode`. -/
abbrev assembleLim (d : ℕ) : Fin (d + 9) := ⟨4, by omega⟩

/-- Output register for `assembleLimbsCode`. -/
abbrev assembleOut (d : ℕ) : Fin (d + 9) := ⟨5, by omega⟩

/-- Overflow/saturation flag (`0` iff value fits in `w₂` bits, `1` otherwise) for
`assembleLimbsCode`. -/
abbrev assembleSat (d : ℕ) : Fin (d + 9) := ⟨6, by omega⟩

private abbrev assembleQuot (d : ℕ) : Fin (d + 9) := ⟨7, by omega⟩
private abbrev assembleRem (d : ℕ) : Fin (d + 9) := ⟨8, by omega⟩

/-- Input little-endian `Multiword.radix w₂` limb slice for `assembleLimbsCode`. -/
abbrev assembleIn (d : ℕ) : List (Fin (d + 9)) :=
  registers (r := d + 5) 5 d (by omega)

/-- Membership in `assembleIn d` is equivalent to register index `≥ 9`. -/
@[scoped grind =] theorem mem_assembleIn_iff {d : ℕ} {i : Fin (d + 9)} :
    i ∈ assembleIn d ↔ 9 ≤ i.val := by
  constructor
  · intro hi
    have := registers_bounds hi
    omega
  · intro hi
    exact List.mem_ofFn.mpr ⟨⟨i.val - 9, by omega⟩, Fin.ext (by dsimp; omega)⟩

private def assembleSetSat (d : ℕ) : Code .exact (d + 9) :=
  .seq (.op (.const (assembleSat d) 1)) (.op (.copy (assembleOut d) (assembleLim d)))

private def assembleMulAdd (d : ℕ) (a : Fin (d + 9)) : Code .exact (d + 9) :=
  .seq (.op (.exactBin .mul total (assembleOut d) base))
    (.op (.exactBin .add (assembleOut d) total a))

private def assembleStep (d : ℕ) (a : Fin (d + 9)) : Code .exact (d + 9) :=
  .branch (.eq (assembleSat d) carry) .skip
    (.branch (.lt (assembleQuot d) (assembleOut d)) (assembleSetSat d)
      (.branch (.eq (assembleOut d) (assembleQuot d))
        (.branch (.lt (assembleRem d) a) (assembleSetSat d) (assembleMulAdd d a))
        (assembleMulAdd d a)))

private def assembleLoop (d : ℕ) : List (Fin (d + 9)) → Code .exact (d + 9)
  | [] => .skip
  | a :: as => .seq (assembleStep d a) (assembleLoop d as)

private theorem assembleLoop_isRegOnlyCode (d : ℕ) (ds : List (Fin (d + 9))) :
    IsRegOnlyCode (assembleLoop d ds) := by
  induction ds with
  | nil => trivial
  | cons _ _ ih => exact ⟨⟨trivial, ⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, trivial, trivial⟩,
    trivial, trivial⟩, ih⟩

private structure AssembleLoopPost (d lim val : ℕ) (x y : Data (d + 9)) : Prop where
  sat_le : y.regs (assembleSat d) ≤ 1
  sat_iff : y.regs (assembleSat d) = 0 ↔ val ≤ lim
  out_eq : y.regs (assembleOut d) = min val lim
  mem : y.mem = x.mem
  frame : ∀ i : Fin (d + 9), 9 ≤ i.val → y.regs i = x.regs i

private theorem assembleStep_exec {w₂ d lim acc : ℕ} (hw₂ : 2 ≤ w₂) (hlim : Fits w₂ lim)
    {a : Fin (d + 9)} (ha9 : 9 ≤ a.val) {x : Data (d + 9)}
    (hbase : x.regs base = radix w₂) (hcarry : x.regs carry = 1)
    (hlimr : x.regs (assembleLim d) = lim) (hq : x.regs (assembleQuot d) = lim / radix w₂)
    (hrem : x.regs (assembleRem d) = lim % radix w₂) (ha : x.regs a < radix w₂)
    (hsat_le : x.regs (assembleSat d) ≤ 1) (hsat : x.regs (assembleSat d) = 0 ↔ acc ≤ lim)
    (hout : x.regs (assembleOut d) = min acc lim) :
    let acc' := acc * radix w₂ + x.regs a
    ∃ y, ExecWithin w₂ (assembleStep d a) x y 9 ∧
      (y.regs (assembleSat d) ≤ 1 ∧ (y.regs (assembleSat d) = 0 ↔ acc' ≤ lim)) ∧
      y.regs (assembleOut d) = min acc' lim ∧
      (y.mem = x.mem ∧
        ∀ i : Fin (d + 9), i ≠ total → i ≠ assembleOut d → i ≠ assembleSat d →
          y.regs i = x.regs i) := by
  intro acc'
  have hacc' : acc' = acc * radix w₂ + x.regs a := rfl
  let Post (y : Data (d + 9)) : Prop :=
    (y.regs (assembleSat d) ≤ 1 ∧ (y.regs (assembleSat d) = 0 ↔ acc' ≤ lim)) ∧
      y.regs (assembleOut d) = min acc' lim ∧
      (y.mem = x.mem ∧
        ∀ i : Fin (d + 9), i ≠ total → i ≠ assembleOut d → i ≠ assembleSat d → y.regs i = x.regs i)
  have hβ : 2 ≤ radix w₂ := one_lt_radix hw₂
  have hdm : lim = lim / radix w₂ * radix w₂ + lim % radix w₂ :=
    Nat.mul_comm _ _ ▸ (Nat.div_add_mod lim (radix w₂)).symm
  have hsat_code (hgt : lim < acc') :
      ∃ y, ExecWithin w₂ (assembleSetSat d) x y 2 ∧ Post y := by
    let u := x.set (assembleSat d) 1
    have h1 : ExecWithin (B := .exact) w₂ (.op (.const (assembleSat d) 1)) x u 1 :=
      ExecWithin.const (fits_one (by omega))
    have h2 : ExecWithin (B := .exact) w₂ (.op (.copy (assembleOut d) (assembleLim d))) u
        (u.set (assembleOut d) lim) 1 := (by simp [u, hlimr] : u.regs (assembleLim d) = lim) ▸ .copy
    exact ⟨_, h1.seq h2, ⟨by simp [u], by simp [u, Nat.not_le.mpr hgt]⟩,
      by simp [u, Nat.min_eq_right hgt.le], rfl, fun i _ ho hs => by simp [u, ho, hs]⟩
  have hmul_code (heq : x.regs (assembleOut d) = acc) (hle : acc' ≤ lim) :
      ∃ y, ExecWithin w₂ (assembleMulAdd d a) x y 2 ∧ Post y := by
    have hne : a ≠ total := by fin_index [total]
    have hmle : acc * radix w₂ ≤ lim := Nat.le_trans (Nat.le_add_right _ _) hle
    have hns0 : x.regs (assembleSat d) = 0 := hsat.mpr (by nlinarith)
    exact ⟨_, (exactBinWithin (by simp [heq, hbase]) (hlim.of_le hmle)).seq
        (exactBinWithin (by wram_simp [acc']) (hlim.of_le hle)),
      ⟨by wram_simp [hns0], by wram_simp [hns0, hle]⟩, by wram_simp [Nat.min_eq_left hle], rfl,
      fun i ht ho _ => by wram_simp⟩
  by_cases hs1 : x.regs (assembleSat d) = 1
  · have hgt : lim < acc := Nat.lt_of_not_ge fun h => absurd (hsat.mpr h) (by omega)
    have hgt' : lim < acc' := by nlinarith
    exact ⟨x, (ExecWithin.branch_pos (by simp only [Cond.Holds, hs1, hcarry])
      (Cslib.Program.ExecWithin.skip (T := 0))).mono (by decide),
      ⟨hsat_le, by simp [hs1, Nat.not_le.mpr hgt']⟩,
      by rw [hout, Nat.min_eq_right hgt.le, Nat.min_eq_right hgt'.le], rfl, fun _ _ _ _ => rfl⟩
  · have hout_eq : x.regs (assembleOut d) = acc := by
      rw [hout, Nat.min_eq_left (hsat.mp (by omega))]
    have hns1 : ¬(Cond.eq (assembleSat d) carry).Holds x := by
      simp only [Cond.Holds, hcarry, hs1, not_false_eq_true]
    by_cases h1 : lim / radix w₂ < acc
    · obtain ⟨y, hy, hr⟩ := hsat_code (by nlinarith [Nat.mod_lt lim (by omega : 0 < radix w₂)])
      exact ⟨y, (ExecWithin.branch_neg hns1
        (.branch_pos (by simp [Cond.Holds, hq, hout_eq, h1]) hy)).mono (by decide), hr⟩
    · have hn1 : ¬(Cond.lt (assembleQuot d) (assembleOut d)).Holds x := by
        simp [Cond.Holds, hq, hout_eq, h1]
      by_cases h2 : acc = lim / radix w₂
      · have hy2 : (Cond.eq (assembleOut d) (assembleQuot d)).Holds x := by
          simp [Cond.Holds, hq, hout_eq, h2]
        by_cases h3 : lim % radix w₂ < x.regs a
        · obtain ⟨y, hy, hr⟩ := hsat_code (by nlinarith)
          exact ⟨y, (ExecWithin.branch_neg hns1 (.branch_neg hn1 (.branch_pos hy2
            (.branch_pos (by simp [Cond.Holds, hrem, h3]) hy)))).mono (by decide), hr⟩
        · obtain ⟨y, hy, hr⟩ := hmul_code hout_eq (by nlinarith)
          exact ⟨y, (ExecWithin.branch_neg hns1 (.branch_neg hn1 (.branch_pos hy2
            (.branch_neg (by simp [Cond.Holds, hrem, h3]) hy)))).mono (by decide), hr⟩
      · obtain ⟨y, hy, hr⟩ := hmul_code hout_eq
          (by nlinarith [show acc + 1 ≤ lim / radix w₂ by omega])
        exact ⟨y, (ExecWithin.branch_neg hns1 (.branch_neg hn1
          (.branch_neg (by simp [Cond.Holds, hq, hout_eq, h2]) hy))).mono (by decide), hr⟩

private theorem assembleLoop_exec {w₂ d lim : ℕ} (hw₂ : 2 ≤ w₂) (hlim : Fits w₂ lim)
    (ds : List (Fin (d + 9))) (hds : ∀ i ∈ ds, 9 ≤ i.val) (acc : ℕ) (x : Data (d + 9))
    (hbase : x.regs base = radix w₂) (hcarry : x.regs carry = 1)
    (hlimr : x.regs (assembleLim d) = lim) (hq : x.regs (assembleQuot d) = lim / radix w₂)
    (hrem : x.regs (assembleRem d) = lim % radix w₂) (hbd : Bounded (radix w₂) x ds)
    (hsat_le : x.regs (assembleSat d) ≤ 1) (hsat : x.regs (assembleSat d) = 0 ↔ acc ≤ lim)
    (hout : x.regs (assembleOut d) = min acc lim) :
    ∃ y, ExecWithin w₂ (assembleLoop d ds) x y (9 * ds.length) ∧
      AssembleLoopPost d lim (ds.foldl (fun a i => a * radix w₂ + x.regs i) acc) x y := by
  induction ds generalizing acc x with
  | nil => exact ⟨x, Cslib.Program.ExecWithin.skip, ⟨hsat_le, hsat, hout, rfl, fun _ _ => rfl⟩⟩
  | cons a ds ih =>
    obtain ⟨z, hz, hzs, hzo, hzmf⟩ := assembleStep_exec hw₂ hlim (hds a List.mem_cons_self) hbase
      hcarry hlimr hq hrem (hbd a List.mem_cons_self) hsat_le hsat hout
    have hfr9 : ∀ i : Fin (d + 9), 9 ≤ i.val → z.regs i = x.regs i := by grind [hzmf.2]
    have hds' : ∀ i ∈ ds, 9 ≤ i.val := fun i hi => hds i (List.mem_cons_of_mem a hi)
    obtain ⟨y, hy, hpy⟩ := ih hds' (acc * radix w₂ + x.regs a) z
      (by grind [hzmf.2]) (by grind [hzmf.2]) (by grind [hzmf.2])
      (by grind [hzmf.2]) (by grind [hzmf.2])
      (fun i hi => hfr9 i (hds' i hi) ▸ hbd i (List.mem_cons_of_mem a hi))
      hzs.1 hzs.2 hzo
    have hfe : ds.foldl (fun u i => u * radix w₂ + z.regs i) (acc * radix w₂ + x.regs a) =
        ds.foldl (fun u i => u * radix w₂ + x.regs i) (acc * radix w₂ + x.regs a) :=
      List.foldl_ext _ _ _ fun _ i hi => by rw [hfr9 i (hds' i hi)]
    exact ⟨y, (hz.seq hy).mono (by
        rw [List.length_cons]
        omega),
      ⟨hpy.sat_le, hfe ▸ hpy.sat_iff, hfe ▸ hpy.out_eq, hpy.mem.trans hzmf.1,
        fun i hi => (hpy.frame i hi).trans (hfr9 i hi)⟩⟩

/-- Saturating Horner assembly of `assembleIn d` capped at `assembleLim d`. -/
def assembleSatCode (d : ℕ) : Code .exact (d + 9) :=
  .seq radixSetupCode <|
  .seq (.op (.exactBin .div (assembleQuot d) (assembleLim d) base)) <|
  .seq (.op (.exactBin .mod (assembleRem d) (assembleLim d) base)) <|
  .seq (.op (.const (assembleOut d) 0)) <|
  .seq (.op (.const (assembleSat d) 0)) <|
  assembleLoop d (assembleIn d).reverse

/-- `assembleSatCode` uses only register instructions. -/
theorem assembleSatCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (assembleSatCode d) :=
  ⟨radixSetupCode_isRegOnlyCode, trivial, trivial, trivial, trivial, assembleLoop_isRegOnlyCode _ _⟩

private theorem assembleSatCode_spec {w₂ d : ℕ} (hw₂ : 2 ≤ w₂) (x : Data (d + 9))
    (hlim : Fits w₂ (x.regs (assembleLim d))) (hbd : Bounded (radix w₂) x (assembleIn d)) :
    ∃ y, ExecWithin w₂ (assembleSatCode d) x y (9 * d + 9) ∧
      AssembleLoopPost d (x.regs (assembleLim d)) (value (radix w₂) x (assembleIn d)) x y := by
  set lim := x.regs (assembleLim d)
  have hβ : 0 < radix w₂ := Nat.two_pow_pos _
  obtain ⟨u, hu, hru⟩ := radixSetupCode_spec hw₂ x
  have h9 : ∀ i : Fin (d + 9), 9 ≤ i.val → u.regs i = x.regs i := by grind [IsDigit, hru.frame]
  have hul : u.regs (assembleLim d) = lim := hru.frame _ (by simp [IsDigit])
  let u₁ := u.set (assembleQuot d) (lim / radix w₂)
  let u₂ := u₁.set (assembleRem d) (lim % radix w₂)
  let u₃ := u₂.set (assembleOut d) 0
  let u₄ := u₃.set (assembleSat d) 0
  have hu₄9 : ∀ i : Fin (d + 9), 9 ≤ i.val → u₄.regs i = x.regs i := by grind
  have hds9 : ∀ i ∈ (assembleIn d).reverse, 9 ≤ i.val := by grind
  obtain ⟨y, hy, hpy⟩ := assembleLoop_exec hw₂ hlim (assembleIn d).reverse hds9 0 u₄
    (by grind [hru.base_eq]) (by grind [hru.carry_eq]) (by grind) (by grind) (by grind)
    (fun i hi => hu₄9 i (hds9 i hi) ▸ hbd i (List.mem_reverse.mp hi))
    (by simp [u₄]) (by simp [u₄]) (by grind)
  have h14 : ExecWithin (B := .exact) w₂ (assembleSatCode d) x y
      (5 + (1 + (1 + (1 + (1 + 9 * (assembleIn d).reverse.length))))) :=
    hu.seq <|
    (exactBinWithin (by simp [hul, hru.base_eq, hβ.ne']) (hlim.of_le (Nat.div_le_self _ _))).seq <|
    (exactBinWithin (by simp [Function.update_of_ne, Fin.ext_iff, hul, hru.base_eq, hβ.ne'])
      (hlim.of_le (Nat.mod_le _ _))).seq <|
    (ExecWithin.const (fits_zero w₂)).seq <|
    (ExecWithin.const (fits_zero w₂)).seq hy
  have hval_eq : (assembleIn d).reverse.foldl (fun a i => a * radix w₂ + u₄.regs i) 0 =
      value (radix w₂) x (assembleIn d) := by
    rw [value_reverse_aux, Nat.zero_mul, Nat.zero_add]
    exact value_congr (by grind)
  exact ⟨y, h14.mono (by
      rw [List.length_reverse, show (assembleIn d).length = d from List.length_ofFn]
      omega),
    ⟨hpy.sat_le, hval_eq ▸ hpy.sat_iff, hval_eq ▸ hpy.out_eq, hpy.mem.trans hru.mem,
      fun i hi => (hpy.frame i hi).trans (hu₄9 i hi)⟩⟩

/-- Execute `assembleSatCode` returning `min v lim` and saturation flag. -/
theorem assembleSatCode_exec {w₂ d : ℕ} (hw₂ : 2 ≤ w₂) (x : Data (d + 9))
    (hlim : Fits w₂ (x.regs (assembleLim d))) (hbd : Bounded (radix w₂) x (assembleIn d)) :
    let v := value (radix w₂) x (assembleIn d)
    let lim := x.regs (assembleLim d)
    ∃ y, ExecWithin w₂ (assembleSatCode d) x y (9 * d + 9) ∧
      y.regs (assembleSat d) ≤ 1 ∧ (y.regs (assembleSat d) = 0 ↔ v ≤ lim) ∧
      y.regs (assembleOut d) = min v lim ∧ y.mem = x.mem ∧
      ∀ i ∈ assembleIn d, y.regs i = x.regs i :=
  let ⟨y, hy, hp⟩ := assembleSatCode_spec hw₂ x hlim hbd
  ⟨y, hy, hp.sat_le, hp.sat_iff, hp.out_eq, hp.mem, fun _ hi => hp.frame _ (by grind)⟩

/-- Assemble `d` little-endian `Multiword.radix w₂` digits in `assembleIn d` into a single `w₂`-bit
word in `assembleOut d`, setting `assembleSat d = 0` iff the represented value fits in `w₂` bits
(saturating at `2 ^ w₂ - 1` otherwise). -/
def assembleLimbsCode (d : ℕ) : Code .exact (d + 9) :=
  .seq (.op (.exactWidth total)) <|
  .seq (.op (.const carry 1)) <|
  .seq (.op (.exactBin .sub total total carry)) <|
  .seq (.op (.exactBin .shiftLeft base carry total)) <|
  .seq (.op (.exactBin .sub total base carry)) <|
  .seq (.op (.exactBin .add (assembleLim d) base total)) <|
  assembleSatCode d

/-- `assembleLimbsCode` performs no memory accesses or random sampling. -/
theorem assembleLimbsCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (assembleLimbsCode d) :=
  ⟨trivial, trivial, trivial, trivial, trivial, trivial, assembleSatCode_isRegOnlyCode d⟩

/-- `assembleLimbsCode d` runs in `9 * d + 15` instructions for `2 ≤ w₂` and returns the saturated
value `min (value (radix w₂) x (assembleIn d)) (2 ^ w₂ - 1)` in `assembleOut d`. -/
theorem assembleLimbsCode_exec {w₂ d : ℕ} (hw₂ : 2 ≤ w₂) (x : Data (d + 9))
    (hbd : Bounded (radix w₂) x (assembleIn d)) :
    let v := value (radix w₂) x (assembleIn d)
    ∃ y, ExecWithin w₂ (assembleLimbsCode d) x y (9 * d + 15) ∧
      y.regs (assembleSat d) ≤ 1 ∧ (y.regs (assembleSat d) = 0 ↔ Fits w₂ v) ∧
      y.regs (assembleOut d) = min v (2 ^ w₂ - 1) ∧ y.mem = x.mem ∧
      ∀ i ∈ assembleIn d, y.regs i = x.regs i := by
  have hp := two_pow_pred_add_pred (show 1 ≤ w₂ by omega)
  have hsh : 1 <<< (w₂ - 1) = 2 ^ (w₂ - 1) := by rw [Nat.shiftLeft_eq, one_mul]
  have h1le : 1 ≤ 2 ^ (w₂ - 1) := Nat.one_le_two_pow
  have hmax : Fits w₂ (2 ^ w₂ - 1) := Nat.sub_lt (Nat.two_pow_pos w₂) Nat.zero_lt_one
  have hpowf : Fits w₂ (2 ^ (w₂ - 1)) := by fits
  have h1f : Fits w₂ 1 := by fits
  have hsubf : Fits w₂ (w₂ - 1) := by fits [fits_self w₂]
  have hsubp : Fits w₂ (2 ^ (w₂ - 1) - 1) := by fits
  wram_exec [assembleLimbsCode, fits_self w₂, h1f, hsubf, hsh, hpowf, h1le, hsubp, hp, hmax]
  let x₆ := (((((x.set total w₂).set carry 1).set total (w₂ - 1)).set base (2 ^ (w₂ - 1))).set total
    (2 ^ (w₂ - 1) - 1)).set (assembleLim d) (2 ^ w₂ - 1)
  have hx₆in : ∀ i ∈ assembleIn d, x₆.regs i = x.regs i := by grind
  obtain ⟨y, hy, hpy⟩ := assembleSatCode_spec hw₂ x₆ (by simp [x₆, hmax])
    (fun i hi => hx₆in i hi ▸ hbd i hi)
  have hv := value_congr (β := radix w₂) hx₆in
  have hsat' := hpy.sat_iff
  have hout' := hpy.out_eq
  rw [hv] at hsat' hout'
  exact WP.of_execWithin hy ⟨by omega, hpy.sat_le,
    by simpa [x₆, Fits, Nat.le_sub_one_iff_lt (Nat.two_pow_pos w₂)] using hsat',
    by simpa [x₆] using hout', hpy.mem, fun _ hi => (hpy.frame _ (by grind)).trans (hx₆in _ hi)⟩


/-- Renaming registers preserves `IsRegOnlyCode`. -/
theorem isRegOnlyCode_rename {B : Basis} {m n : ℕ} (f : Fin m → Fin n) (c : Code B m)
    (h : IsRegOnlyCode c) : IsRegOnlyCode (c.rename f) := by
  induction c with
  | op o => cases o <;> exact h
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | skip => trivial
  | loop _ _ ih | loopUntil _ _ ih => exact ih h
  | rand => exact h

end Cslib.WordRAM.WordSize
