/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.Multiword.Mul
import CslibFrontier.Computability.WordRAM.ExactNotation

/-!
# Shared core primitives for runtime-width exact multiword arithmetic

Workspace setup, register-list zeroing/copying/padding, slice layout helpers, and high-to-low
scalar division shared across the exact-basis multiword arithmetic modules.

## Main definitions

* `Cslib.WordRAM.Multiword.Exact.setupCode`: runtime workspace initialization (`base := radix w`,
  `zero := w / 2`, `carry := 1`).
* `Cslib.WordRAM.Multiword.Exact.clearCode`, `copyCode`, `copyPadCode`: register-list zeroing,
  disjoint equal-length copying, and zero-padded copying with no workspace writes.
* `Cslib.WordRAM.Multiword.Exact.divScalarCell`, `divScalarDigits`: high-to-low scalar division
  shared by right shifts and normalized long division.

## Main results

* `isRegOnly_setupCode`, `exec_setupCode`, `isRegOnly_clearCode`, `exec_clearCode`,
  `isRegOnly_copyCode`, `exec_copyCode`, `isRegOnly_copyPadCode`, `exec_copyPadCode`,
  `isRegOnly_divScalarDigits`, `exec_divScalarDigits`.
-/

public section

namespace Cslib.WordRAM.Multiword.Exact

open Workspace
open scoped Schoolbook

section Core

variable {r : ℕ}

/-- The largest half-word digit `radix w - 1` fits in a `w`-bit word for `2 ≤ w`. -/
theorem fits_pred_radix {w : ℕ} (hw : 2 ≤ w) : Fits w (radix w - 1) :=
  (radix_fits hw).of_le (Nat.sub_le _ _)

/-- The sum of two half-word digits and a carry bit fits in a `w`-bit word. -/
theorem two_mul_pred_add_one_fits {w : ℕ} (hw : 2 ≤ w) {a b c : ℕ}
    (ha : a < radix w) (hb : b < radix w) (hc : c ≤ 1) : Fits w (a + b + c) := by
  have hβ : 2 ≤ radix w := one_lt_radix hw
  have hsq : radix w ^ 2 ≤ 2 ^ w := radix_sq_le w
  change a + b + c < 2 ^ w
  nlinarith


/-- Splitting a list of length `k + 1` into its `k`-prefix and last element. -/
theorem take_append_getElem_eq_self {α : Type*} {xs : List α} {k : ℕ}
    (hlen : xs.length = k + 1) : xs.take k ++ [xs[k]] = xs := by
  rw [← List.take_succ_eq_append_getElem (by omega), ← hlen, List.take_length]

/-- Dropping a zero top limb preserves the reconstructed multiword value. -/
theorem value_take_eq_of_getLast_zero {β : ℕ} {x : Data r} {ds : List (Fin r)} {k : ℕ}
    (hlen : ds.length = k + 1) (hz : x.regs ds[k] = 0) :
    value β x (ds.take k) = value β x ds := by
  conv_rhs => rw [← take_append_getElem_eq_self hlen]
  rw [value_append, value_singleton, hz, mul_zero, add_zero]

/-- Every register in a `Schoolbook.registers` slice is a non-workspace digit register. -/
theorem slice_isDigit {start len : ℕ} (h : start + len ≤ r) :
    ∀ i ∈ Schoolbook.registers start len h, IsDigit i :=
  fun _ _ => by grind

/-- Non-overlapping `Schoolbook.registers` slices are disjoint. -/
theorem slice_disjoint {s₁ l₁ s₂ l₂ : ℕ} {h₁ : s₁ + l₁ ≤ r} {h₂ : s₂ + l₂ ≤ r}
    (hsep : s₁ + l₁ ≤ s₂ ∨ s₂ + l₂ ≤ s₁) :
    List.Disjoint (Schoolbook.registers s₁ l₁ h₁) (Schoolbook.registers s₂ l₂ h₂) :=
  List.disjoint_left.mpr fun _ _ _ => by grind

/-- A physical register outside the index range of a `Schoolbook.registers` slice
is not a member. -/
theorem slice_not_mem_slot {s l p : ℕ} {hs : s + l ≤ r} {hp : 4 + p < r + 4}
    (hsep : p < s ∨ s + l ≤ p) :
    (⟨4 + p, hp⟩ : Fin (r + 4)) ∉ Schoolbook.registers s l hs := by
  grind

/-- Index bounds for members of a prefix of a `Schoolbook.registers` slice. -/
theorem mem_take_slice {s l t : ℕ} {h : s + l ≤ r} {i : Fin (r + 4)}
    (hi : i ∈ (Schoolbook.registers s l h).take t) : 4 + s ≤ i.val ∧ i.val < 4 + s + l := by
  grind

/-- Index bounds for members of a suffix of a `Schoolbook.registers` slice. -/
theorem mem_drop_slice {s l t : ℕ} {h : s + l ≤ r} {i : Fin (r + 4)}
    (hi : i ∈ (Schoolbook.registers s l h).drop t) : 4 + s ≤ i.val ∧ i.val < 4 + s + l := by
  grind

/-! ### Shared private exact-basis building blocks -/

/-- Workspace `total` is distinct from `carry`. -/
@[wram_simps] theorem total_ne_carry : (total : Fin (r + 4)) ≠ carry := by simp
/-- Workspace `carry` is distinct from `total`. -/
@[wram_simps] theorem carry_ne_total : (carry : Fin (r + 4)) ≠ total := total_ne_carry.symm
/-- Workspace `total` is distinct from `base`. -/
@[wram_simps] theorem total_ne_base : (total : Fin (r + 4)) ≠ base := by simp
/-- Workspace `base` is distinct from `total`. -/
@[wram_simps] theorem base_ne_total : (base : Fin (r + 4)) ≠ total := total_ne_base.symm
/-- Workspace `total` is distinct from `zero`. -/
@[wram_simps] theorem total_ne_zero : (total : Fin (r + 4)) ≠ zero := by simp
/-- Workspace `zero` is distinct from `total`. -/
@[wram_simps] theorem zero_ne_total : (zero : Fin (r + 4)) ≠ total := total_ne_zero.symm
/-- Workspace `carry` is distinct from `base`. -/
@[wram_simps] theorem carry_ne_base : (carry : Fin (r + 4)) ≠ base := by simp
/-- Workspace `base` is distinct from `carry`. -/
@[wram_simps] theorem base_ne_carry : (base : Fin (r + 4)) ≠ carry := carry_ne_base.symm
/-- Workspace `carry` is distinct from `zero`. -/
@[wram_simps] theorem carry_ne_zero : (carry : Fin (r + 4)) ≠ zero := by simp
/-- Workspace `zero` is distinct from `carry`. -/
@[wram_simps] theorem zero_ne_carry : (zero : Fin (r + 4)) ≠ carry := carry_ne_zero.symm
/-- Workspace `base` is distinct from `zero`. -/
@[wram_simps] theorem base_ne_zero : (base : Fin (r + 4)) ≠ zero := by simp

/-- Initialize workspace `zero := w / 2`, `carry := 1`, and `base := radix w` at runtime. -/
@[expose] def setupCode : Code .exact (r + 4) := ram_exact[
  total ← width%;
  carry ← #2;
  zero ← total / carry;
  carry ← #1;
  base ← carry <<< zero ]

/-- `setupCode` uses only register instructions. -/
theorem isRegOnly_setupCode : IsRegOnlyCode (setupCode (r := r)) := by
  simp [setupCode, IsRegOnlyCode, IsRegOnlyOp, Op.exactWidth, Op.exactBin]

/-- Execute `setupCode` in at most `5` exact instructions, installing `radix w`, `w / 2`,
and `1`. -/
theorem exec_setupCode {w : ℕ} (hw : 2 ≤ w) (x : Data (r + 4)) :
    ∃ y, ExecWithin w setupCode x y 5 ∧
      y.regs base = radix w ∧ y.regs zero = w / 2 ∧ y.regs carry = 1 ∧
      y.mem = x.mem ∧ ∀ i, IsDigit i → y.regs i = x.regs i := by
  have h2 := fits_two hw
  have h1 : Fits w 1 := fits_one (by omega)
  have hh : Fits w (w / 2) := (fits_self w).of_le (Nat.div_le_self w 2)
  wram_exec [setupCode, fits_self w, h2, h1, hh, radix_fits hw, one_shiftLeft_half_eq_radix w]
  refine ⟨by wram_simp, by wram_simp, by wram_simp, rfl, fun i hi => ?_⟩
  obtain ⟨ht, hc, hb, hz⟩ := digit_ne hi
  wram_simp

/-- Zero a list of registers with no workspace writes. -/
@[expose] def clearCode {n : ℕ} : List (Fin n) → Code .exact n
  | [] => .skip
  | d :: ds => .seq (.op (.const d 0)) (clearCode ds)

/-- `clearCode` uses only register instructions. -/
theorem isRegOnly_clearCode {n : ℕ} (ds : List (Fin n)) : IsRegOnlyCode (clearCode ds) := by
  induction ds with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, ih⟩

/-- Executing `clearCode ds` zeroes every register in `ds` within `ds.length` steps while
preserving memory and all other registers. -/
theorem exec_clearCode {n w : ℕ} (ds : List (Fin n)) (x : Data n) :
    ∃ y, ExecWithin w (clearCode ds) x y ds.length ∧
      (∀ d ∈ ds, y.regs d = 0) ∧ y.mem = x.mem ∧ ∀ i ∉ ds, y.regs i = x.regs i := by
  induction ds generalizing x with
  | nil => exact ⟨x, Cslib.Program.ExecWithin.skip, by simp, rfl, fun _ _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨y, hy, hy0, hym, hyf⟩ := ih (x.set d 0)
    refine ⟨y, ?_, fun i hi => ?_, hym, fun i hi => ?_⟩
    · simpa [clearCode, Nat.add_comm] using
        (ExecWithin.const (B := .exact) (fits_zero w)).seq hy
    · rcases List.mem_cons.mp hi with rfl | hi
      · by_cases hd : i ∈ ds
        · exact hy0 i hd
        · rw [hyf i hd]
          simp
      · exact hy0 i hi
    · rw [hyf i (List.not_mem_of_not_mem_cons hi)]
      simp [List.ne_of_not_mem_cons hi]

/-- Copy equal-length disjoint register lists with no workspace writes. -/
@[expose] def copyCode {n : ℕ} : List (Fin n) → List (Fin n) → Code .exact n
  | a :: as, d :: ds => .seq (.op (.copy d a)) (copyCode as ds)
  | _, _ => .skip

/-- `copyCode` uses only register instructions. -/
theorem isRegOnly_copyCode {n : ℕ} (as ds : List (Fin n)) :
    IsRegOnlyCode (copyCode as ds) := by
  induction as generalizing ds with
  | nil => trivial
  | cons _ _ ih =>
    cases ds with
    | nil => trivial
    | cons _ ds => exact ⟨trivial, ih ds⟩

/-- Executing `copyCode as ds` on equal-length lists with `ds` duplicate-free and disjoint from `as`
copies the register values of `as` into `ds` within `ds.length` steps while preserving memory and
all registers outside `ds`. -/
theorem exec_copyCode {n w : ℕ} (as ds : List (Fin n))
    (hlen : as.length = ds.length) (hnd : ds.Nodup) (hdis : List.Disjoint ds as) (x : Data n) :
    ∃ y, ExecWithin w (copyCode as ds) x y ds.length ∧
      ds.map y.regs = as.map x.regs ∧ y.mem = x.mem ∧ ∀ i ∉ ds, y.regs i = x.regs i := by
  induction as generalizing ds x with
  | nil =>
    obtain rfl : ds = [] := List.eq_nil_of_length_eq_zero hlen.symm
    exact ⟨x, Cslib.Program.ExecWithin.skip, rfl, rfl, fun _ _ => rfl⟩
  | cons a as ih =>
    obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdis' : List.Disjoint ds as :=
      fun i hi hj => hdis (List.mem_cons_of_mem d hi) (List.mem_cons_of_mem a hj)
    obtain ⟨y, hy, hymap, hym, hyf⟩ := ih ds (by simpa using hlen) hnd' hdis' (x.set d (x.regs a))
    refine ⟨y, ?_, ?_, hym, fun i hi => ?_⟩
    · simpa [copyCode, Nat.add_comm] using (ExecWithin.copy (B := .exact)).seq hy
    · refine congrArg₂ List.cons ?_ (hymap.trans ?_)
      · rw [hyf d hdnot]
        simp
      refine List.map_congr_left fun i hi => ?_
      have hne : i ≠ d := fun h => hdis (h ▸ List.mem_cons_self) (List.mem_cons_of_mem a hi)
      simp [hne]
    · rw [hyf i (List.not_mem_of_not_mem_cons hi)]
      simp [List.ne_of_not_mem_cons hi]

/-- Copy `src` into `dst.take src.length` and zero `dst.drop src.length`. -/
@[expose] def copyPadCode {n : ℕ} (src dst : List (Fin n)) : Code .exact n :=
  .seq (copyCode src (dst.take src.length)) (clearCode (dst.drop src.length))

/-- `copyPadCode` uses only register instructions. -/
theorem isRegOnly_copyPadCode {n : ℕ} (src dst : List (Fin n)) :
    IsRegOnlyCode (copyPadCode src dst) :=
  ⟨isRegOnly_copyCode _ _, isRegOnly_clearCode _⟩

/-- Executing `copyPadCode src dst` with `src.length ≤ dst.length` and `dst` duplicate-free and
disjoint from `src` copies radix-bounded `src` into `dst` zero-padded within `dst.length` steps,
preserving memory and all registers outside `dst`. -/
theorem exec_copyPadCode {n w : ℕ} (src dst : List (Fin n))
    (hlen : src.length ≤ dst.length) (hnd : dst.Nodup) (hdis : List.Disjoint dst src)
    (x : Data n) (hsrc : Bounded (radix w) x src) :
    ∃ y, ExecWithin w (copyPadCode src dst) x y dst.length ∧
      Bounded (radix w) y dst ∧ value (radix w) y dst = value (radix w) x src ∧
      y.mem = x.mem ∧ ∀ i ∉ dst, y.regs i = x.regs i := by
  have hsplit : dst.take src.length ++ dst.drop src.length = dst := List.take_append_drop _ _
  have hnd' := List.nodup_append.mp (hsplit ▸ hnd)
  have hlt : (dst.take src.length).length = src.length := List.length_take_of_le hlen
  obtain ⟨z, hz, hzmap, hzm, hzf⟩ := exec_copyCode (w := w) src (dst.take src.length) hlt.symm
    hnd'.1 (fun i hi hj => hdis (List.mem_of_mem_take hi) hj) x
  obtain ⟨y, hy, hy0, hym, hyf⟩ := exec_clearCode (w := w) (dst.drop src.length) z
  have hlo : (dst.take src.length).map y.regs = src.map x.regs := by
    rw [← hzmap]
    exact List.map_congr_left fun i hi => hyf i fun hd => hnd'.2.2 i hi i hd rfl
  refine ⟨y, (hz.seq hy).mono (by simp; omega), fun i hi => ?_, ?_, hym.trans hzm, fun i hi => ?_⟩
  · rw [← hsplit, List.mem_append] at hi
    rcases hi with hi | hi
    · obtain ⟨j, hj, hjeq⟩ := List.mem_map.mp (hlo ▸ List.mem_map_of_mem (f := y.regs) hi)
      exact hjeq ▸ hsrc j hj
    · rw [hy0 i hi]
      exact Nat.two_pow_pos _
  · conv_lhs => rw [← hsplit]
    rw [value_append, value, hlo, value_eq_zero_of_forall hy0, mul_zero, add_zero]
    rfl
  · rw [hyf i (fun hm => hi (List.mem_of_mem_drop hm)),
      hzf i (fun hm => hi (List.mem_of_mem_take hm))]


/-! ### High-to-low scalar division (shared by `shiftRightCode` and `divModCode`) -/

/-- Single-limb step of high-to-low exact scalar division by register `zero`. -/
@[expose] def divScalarCell (a dst : Fin (r + 4)) : Code .exact (r + 4) := ram_exact[
  carry ← carry * base;
  carry ← carry + a;
  dst ← carry / zero;
  carry ← carry % zero ]

private theorem exec_divScalarCell {w : ℕ} (x : Data (r + 4)) (a dst : Fin (r + 4))
    (ha_d : IsDigit a) (hd_d : IsDigit dst) (hbase : x.regs base = radix w)
    (hs_pos : 0 < x.regs zero) (hs_le : x.regs zero ≤ radix w)
    (ha : x.regs a < radix w) (hc : x.regs carry < x.regs zero) :
    ∃ y, ExecWithin w (divScalarCell a dst) x y 4 ∧
      y.regs dst < radix w ∧ y.regs carry < x.regs zero ∧
      y.regs dst * x.regs zero + y.regs carry = x.regs carry * radix w + x.regs a ∧
      Frame x y [dst] := by
  obtain ⟨_, hac, _, _⟩ := digit_ne ha_d
  obtain ⟨hdt, hdc, hdb, hdz⟩ := digit_ne hd_d
  set s := x.regs zero
  have hβ : 0 < radix w := Nat.two_pow_pos _
  have hlt : x.regs carry * radix w + x.regs a < s * radix w := by nlinarith
  have hfit : Fits w (x.regs carry * radix w + x.regs a) :=
    (hlt.trans_le (Nat.mul_le_mul_right _ hs_le)).trans_le
      (by simpa only [pow_two] using radix_sq_le w)
  have hfit1 : Fits w (x.regs carry * radix w) := by fits
  have hq : (x.regs carry * radix w + x.regs a) / s < radix w :=
    (Nat.div_lt_iff_lt_mul hs_pos).mpr (by linarith)
  have hm : (x.regs carry * radix w + x.regs a) % s < s := Nat.mod_lt _ hs_pos
  have hfitq : Fits w ((x.regs carry * radix w + x.regs a) / s) := hfit.of_le (Nat.div_le_self _ _)
  have hfitm : Fits w ((x.regs carry * radix w + x.regs a) % s) := hfit.of_le (Nat.mod_le _ _)
  wram_exec [divScalarCell, hbase, hs_pos.ne', hfit, hfit1, hfitq, hfitm]
  refine ⟨?_, ?_, ?_, rfl, fun i hi _ _ => ?_⟩
  · wram_simp
    exact hq
  · wram_simp
    exact hm
  · wram_simp
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.mod_add_div _ _
  · simp only [List.mem_singleton] at hi
    wram_simp

/-- High-to-low exact scalar division of a digit list by the scalar in `zero`. -/
@[expose] def divScalarDigits :
    List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | a :: as, d :: ds => .seq (divScalarDigits as ds) (divScalarCell a d)
  | [], d :: ds => .seq (divScalarDigits [] ds) (.op (.const d 0))
  | _, [] => .op (.const carry 0)

/-- `divScalarDigits` uses only register instructions. -/
theorem isRegOnly_divScalarDigits (as ds : List (Fin (r + 4))) :
    IsRegOnlyCode (divScalarDigits as ds) := by
  induction ds generalizing as with
  | nil => cases as <;> trivial
  | cons _ _ ih =>
    cases as with
    | nil => exact ⟨ih [], trivial⟩
    | cons _ as =>
      exact ⟨ih as, by simp [divScalarCell, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin]⟩

/-- Execute `divScalarDigits` with exact quotient, remainder, and frame guarantees. -/
theorem exec_divScalarDigits {w : ℕ} (as ds : List (Fin (r + 4)))
    (hlen : as.length ≤ ds.length) (hin : ∀ i ∈ as, IsDigit i) (hout : ∀ i ∈ ds, IsDigit i)
    (hnd : ds.Nodup) (hdis : List.Disjoint ds as)
    (x : Data (r + 4)) (hbase : x.regs base = radix w)
    (hs_pos : 0 < x.regs zero) (hs_le : x.regs zero ≤ radix w)
    (ha : Bounded (radix w) x as) :
    ∃ y, ExecWithin w (divScalarDigits as ds) x y (ds.length + 3 * as.length + 1) ∧
      Bounded (radix w) y ds ∧ y.regs carry < x.regs zero ∧
      value (radix w) y ds * x.regs zero + y.regs carry = value (radix w) x as ∧
      Frame x y ds := by
  induction ds generalizing as x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact ⟨x.set carry 0, ExecWithin.const (fits_zero w), by simp [Bounded], by simp [hs_pos],
      by simp, frame_set_carry x 0 []⟩
  | cons d ds ih =>
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hds : ∀ i ∈ ds, IsDigit i := fun i hi => hout i (List.mem_cons_of_mem d hi)
    cases as with
    | nil =>
      obtain ⟨z, hz, hzb, hzc, hzv, hzf⟩ := ih [] (Nat.zero_le _) (by simp) hds hnd' (by simp)
        x hbase hs_pos hs_le (by simp [Bounded])
      obtain ⟨hyb, hyv, hyframe⟩ := hzf.step_cons (frame_set_mem (d := d) z 0) hds hdnot hzb
        (by wram_simp [radix, Nat.two_pow_pos])
      have hne_c : carry ≠ d := (digit_ne (hout d List.mem_cons_self)).2.1.symm
      refine ⟨z.set d 0, (hz.seq (ExecWithin.const (fits_zero w))).mono
          (by simp only [List.length_cons, List.length_nil]; omega),
        hyb,
        by
          rw [Data.set_regs, Function.update_of_ne hne_c]
          exact hzc,
        ?_, hyframe⟩
      rw [value_cons, hyv]
      have hz0 : value (radix w) z ds = 0 ∧ z.regs carry = 0 := by
        simpa [value, hs_pos.ne'] using hzv
      rw [Data.set_regs, Function.update_self, Function.update_of_ne hne_c, hz0.1, hz0.2]
      simp
    | cons a as =>
      have hdis' : List.Disjoint ds as := fun i hi hj =>
        hdis (List.mem_cons_of_mem d hi) (List.mem_cons_of_mem a hj)
      obtain ⟨z, hz, hzb, hzc, hzv, hzf⟩ := ih as (by simpa using hlen)
        (fun i hi => hin i (List.mem_cons_of_mem a hi)) hds hnd' hdis' x hbase hs_pos hs_le
        (fun i hi => ha i (List.mem_cons_of_mem a hi))
      have hza : z.regs a = x.regs a := hzf.digit_regs (hin a List.mem_cons_self)
        (fun hi => hdis (List.mem_cons_of_mem d hi) List.mem_cons_self)
      have hzz : z.regs zero = x.regs zero := hzf.zero_regs hds
      obtain ⟨y, hy, hyd, hyc, hyv, hyf⟩ := exec_divScalarCell z a d
        (hin a List.mem_cons_self) (hout d List.mem_cons_self)
        ((hzf.base_regs hds).trans hbase) (hzz ▸ hs_pos) (hzz ▸ hs_le)
        (hza ▸ ha a List.mem_cons_self) (hzz ▸ hzc)
      obtain ⟨hyb, hyval, hyframe⟩ := hzf.step_cons hyf hds hdnot hzb hyd
      rw [hzz] at hyc
      rw [hzz, hza] at hyv
      refine ⟨y, (hz.seq hy).mono (by simp; omega), hyb, hyc, ?_, hyframe⟩
      rw [value_cons, value_cons, hyval]
      nlinarith [congrArg (radix w * ·) hzv]


end Core

end Cslib.WordRAM.Multiword.Exact
