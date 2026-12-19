/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Multiword.Exact.Core
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call

/-!
# Runtime-width exact multiword overflow-checked left shift

Uniform, register-only `Code .exact` routine for overflow-checked variable left shift
(`shiftLeftCode`) by a physical-word shift amount.

## Main definitions

* `Cslib.WordRAM.Multiword.Exact.shlIn`, `shlAmt`, `shlOut`, `shlOverflow`, `shiftLeftCode`:
  `d`-limb overflow-checked variable left shift.

## Main results

* `shiftLeftCode_isRegOnlyCode`, `shiftLeftCode_exec`.
-/

public section

namespace Cslib.WordRAM.Multiword.Exact

open Workspace
open scoped Schoolbook

section ShiftLeft

variable {r : ℕ}

/-! ### Variable left shift with overflow detection -/

/-- Single-limb exact left shift by residual bit offset `total` with carry propagation. -/
@[expose] def shlCell (a dst : Fin (r + 4)) : Code .exact (r + 4) := ram_exact[
  zero ← a <<< total;
  zero ← zero + carry;
  dst ← zero % base;
  carry ← zero / base ]

private theorem exec_shlCell {w : ℕ} (x : Data (r + 4)) (a dst : Fin (r + 4))
    (ha_d : IsDigit a) (hd_d : IsDigit dst) (hbase : x.regs base = radix w)
    (hs : x.regs total < w / 2) (ha : x.regs a < radix w) (hc : x.regs carry < 2 ^ x.regs total) :
    ∃ y, ExecWithin w (shlCell a dst) x y 4 ∧
      y.regs dst < radix w ∧ y.regs carry < 2 ^ x.regs total ∧
      y.regs dst + radix w * y.regs carry = x.regs a * 2 ^ x.regs total + x.regs carry ∧
      y.regs total = x.regs total ∧ y.mem = x.mem ∧
      ∀ i, IsDigit i → i ≠ dst → y.regs i = x.regs i := by
  obtain ⟨hat, hac, _, haz⟩ := digit_ne ha_d
  obtain ⟨hdt, hdc, hdb, hdz⟩ := digit_ne hd_d
  have hβ : 0 < radix w := Nat.two_pow_pos _
  have hp : 2 ^ x.regs total ≤ radix w := Nat.pow_le_pow_right (by decide) hs.le
  have hlt : x.regs a * 2 ^ x.regs total + x.regs carry < radix w * 2 ^ x.regs total := by nlinarith
  have hfit : Fits w (x.regs a * 2 ^ x.regs total + x.regs carry) :=
    (hlt.trans_le (Nat.mul_le_mul_left _ hp)).trans_le (by simpa only [pow_two] using radix_sq_le w)
  have hsh : x.regs a <<< x.regs total = x.regs a * 2 ^ x.regs total := Nat.shiftLeft_eq _ _
  have hfit1 : Fits w (x.regs a * 2 ^ x.regs total) := by fits
  wram_exec [shlCell, hbase, hsh, hfit, hfit1]
  refine ⟨?_, ?_, ?_, by wram_simp, rfl, fun i hi hne => ?_⟩
  · wram_simp
    exact Nat.mod_lt _ hβ
  · wram_simp
    exact (Nat.div_lt_iff_lt_mul hβ).mpr (by linarith)
  · wram_simp
    exact Nat.mod_add_div _ _
  · obtain ⟨_, hic, _, hiz⟩ := digit_ne hi
    wram_simp

/-- Low-to-high exact left-shift across digit slices. -/
@[expose] def shlDigits :
    List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | a :: as, d :: ds => .seq (shlCell a d) (shlDigits as ds)
  | _, _ => .skip

private theorem isRegOnly_shlDigits (as ds : List (Fin (r + 4))) :
    IsRegOnlyCode (shlDigits as ds) := by
  induction as generalizing ds with
  | nil => trivial
  | cons _ _ ih =>
    cases ds with
    | nil => trivial
    | cons _ ds =>
      exact ⟨by simp [shlCell, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin], ih ds⟩

private theorem exec_shlDigits {w : ℕ} (as ds : List (Fin (r + 4)))
    (hlen : as.length = ds.length) (hin : ∀ i ∈ as, IsDigit i) (hout : ∀ i ∈ ds, IsDigit i)
    (hnd : ds.Nodup) (hdis : List.Disjoint ds as) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hs : x.regs total < w / 2)
    (ha : Bounded (radix w) x as) (hc : x.regs carry < 2 ^ x.regs total) :
    ∃ y, ExecWithin w (shlDigits as ds) x y (4 * ds.length) ∧
      Bounded (radix w) y ds ∧ y.regs carry < 2 ^ x.regs total ∧
      value (radix w) y ds + y.regs carry * radix w ^ ds.length =
        value (radix w) x as * 2 ^ x.regs total + x.regs carry ∧
      y.mem = x.mem ∧ ∀ i, IsDigit i → i ∉ ds → y.regs i = x.regs i := by
  induction ds generalizing as x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    exact ⟨x, Cslib.Program.ExecWithin.skip, by simp, hc, by simp, rfl,
      fun _ _ _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd0 := hout d List.mem_cons_self
    have hds : ∀ i ∈ ds, IsDigit i := fun i hi => hout i (List.mem_cons_of_mem d hi)
    obtain ⟨z, hz, hzd, hzc, hzeq, hzt, hzm, hzf⟩ := exec_shlCell x a d (hin a List.mem_cons_self)
      hd0 hbase hs (ha a List.mem_cons_self) hc
    have hzb_reg : z.regs base = radix w := by
      have hpres : (shlCell a d).Preserves base := by
        obtain ⟨_, _, hdb, _⟩ := digit_ne hd0
        simp [shlCell, Code.Preserves, Op.dest, Op.exactBin, hdb]
      exact (hz.regs_eq hpres).trans hbase
    have hza : ∀ i ∈ as, z.regs i = x.regs i := fun i hi =>
      hzf i (hin i (List.mem_cons_of_mem a hi))
        (fun he => hdis (he ▸ List.mem_cons_self) (List.mem_cons_of_mem a hi))
    obtain ⟨y, hy, hyb, hyc, hyeq, hym, hyf⟩ := ih as (by simpa using hlen)
      (fun i hi => hin i (List.mem_cons_of_mem a hi)) hds hnd'
      (fun i hi hj => hdis (List.mem_cons_of_mem d hi) (List.mem_cons_of_mem a hj)) z hzb_reg
      (hzt ▸ hs) (fun i hi => hza i hi ▸ ha i (List.mem_cons_of_mem a hi)) (hzt ▸ hzc)
    have hyd0 : y.regs d = z.regs d := hyf d hd0 hdnot
    rw [hzt] at hyc hyeq
    rw [value_congr hza] at hyeq
    refine ⟨y, (hz.seq hy).mono (by simp; omega), fun i hi => ?_, hyc, ?_, hym.trans hzm,
      fun i hi hni => (hyf i hi (List.not_mem_of_not_mem_cons hni)).trans
        (hzf i hi (List.ne_of_not_mem_cons hni))⟩
    · rcases List.mem_cons.mp hi with rfl | hi
      · exact hyd0 ▸ hzd
      · exact hyb i hi
    · rw [value_cons, value_cons, hyd0, List.length_cons, pow_succ]
      nlinarith [congrArg (radix w * ·) hyeq]

/-- Clear dropped low limbs, apply residual sub-limb shift, and record overflow. -/
@[expose] def shlFinish (inLo zeros outHi : List (Fin (r + 4))) (ov : Fin (r + 4)) :
    Code .exact (r + 4) :=
  .seq (clearCode zeros)
    (.seq (.op (.const carry 0))
      (.seq (shlDigits inLo outHi)
        (.seq (.op (.const zero 0))
          (.branch (.eq carry zero) .skip (.op (.const ov 1))))))

/-- Dispatch whole-limb left shifts while tracking nonzero dropped high limbs. -/
@[expose] def shlDispatch (ov : Fin (r + 4)) :
    List (Fin (r + 4)) → List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | [], zeros, [] => clearCode zeros.reverse
  | hi :: inLoRev, zeros, z :: outHi =>
    .branch (.lt total zero)
      (shlFinish (hi :: inLoRev).reverse zeros.reverse (z :: outHi) ov)
      (.seq (ram_exact[ total ← total - zero; carry ← #0 ])
        (.seq (.branch (.eq hi carry) .skip (.op (.const ov 1)))
          (shlDispatch ov inLoRev (z :: zeros) outHi)))
  | _, _, _ => .skip

private theorem isRegOnly_shlDispatch (ov : Fin (r + 4))
    (inLoRev zeros outHi : List (Fin (r + 4))) :
    IsRegOnlyCode (shlDispatch ov inLoRev zeros outHi) := by
  induction inLoRev generalizing zeros outHi with
  | nil =>
    cases outHi with
    | nil => exact isRegOnly_clearCode _
    | cons _ _ => trivial
  | cons _ _ ih =>
    cases outHi with
    | nil => trivial
    | cons _ _ =>
      exact ⟨⟨isRegOnly_clearCode _, trivial, isRegOnly_shlDigits _ _, trivial, trivial, trivial⟩,
        ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ih _ _⟩

private theorem exec_shlFinish {w : ℕ} (inLo zeros outHi : List (Fin (r + 4)))
    (ov : Fin (r + 4)) (hlen : inLo.length = outHi.length)
    (hin : ∀ i ∈ inLo, IsDigit i) (hout : ∀ i ∈ zeros ++ outHi, IsDigit i) (hov_d : IsDigit ov)
    (hnd : (zeros ++ outHi).Nodup) (hov_not : ov ∉ zeros ++ outHi)
    (hdis : List.Disjoint (zeros ++ outHi) inLo) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hs : x.regs total < w / 2)
    (ha : Bounded (radix w) x inLo) (hov : x.regs ov ≤ 1) :
    ∃ y, ExecWithin w (shlFinish inLo zeros outHi ov) x y (zeros.length + 4 * outHi.length + 5) ∧
      Bounded (radix w) y (zeros ++ outHi) ∧ y.regs ov ≤ 1 ∧
      (y.regs ov = 0 ↔
        x.regs ov = 0 ∧ value (radix w) x inLo <<< x.regs total < radix w ^ outHi.length) ∧
      (y.regs ov = 0 → value (radix w) y (zeros ++ outHi) =
        radix w ^ zeros.length * (value (radix w) x inLo <<< x.regs total)) ∧
      y.mem = x.mem ∧ ∀ i, IsDigit i → i ∉ zeros ++ outHi → i ≠ ov → y.regs i = x.regs i := by
  have hnd' := List.nodup_append.mp hnd
  have hz_d : ∀ i ∈ zeros, IsDigit i := fun i hi => hout i (List.mem_append_left _ hi)
  have hhi_d : ∀ i ∈ outHi, IsDigit i := fun i hi => hout i (List.mem_append_right _ hi)
  have hov_ne := (digit_ne hov_d).2.2.2
  have h1 : Fits w 1 := fits_one (by omega)
  refine WP.exists_execWithin ?_
  dsimp only [shlFinish]
  wram_call (exec_clearCode (w := w) zeros x) with u ⟨hu0, hum, huf⟩
  have hfu : Frame x u zeros := ⟨hum, fun i hi _ _ => huf i hi⟩
  have hut : u.regs total = x.regs total := huf total fun hm => (digit_ne (hz_d total hm)).1 rfl
  have hu_in : ∀ i ∈ inLo, u.regs i = x.regs i := fun i hi =>
    hfu.digit_regs (hin i hi) fun hm => hdis (List.mem_append_left _ hm) hi
  wram_exec
  refine WP.name fun uc huc => ?_
  have hfc : Frame u uc [] := huc ▸ frame_set_carry u 0 []
  wram_call (exec_shlDigits (w := w) inLo outHi hlen hin hhi_d hnd'.2.1
    (fun i hi hj => hdis (List.mem_append_right _ hi) hj) uc
    (by
      rw [huc]
      wram_simp [(hfu.base_regs hz_d).trans hbase])
    (by
      rw [huc]
      wram_simp [hut, hs])
    (hfc.bounded_of_digits hin (by simp) fun i hi => hu_in i hi ▸ ha i hi)
    (by
      rw [huc]
      wram_simp
      exact Nat.two_pow_pos _)) with z ⟨hzb, _, hzeq, hzm, hzf⟩
  have huct : uc.regs total = x.regs total := by
    rw [huc]
    wram_simp [hut]
  have hzeq' : value (radix w) z outHi + z.regs carry * radix w ^ outHi.length =
      value (radix w) x inLo * 2 ^ x.regs total := by
    rw [hfc.value_eq_of_digits hin (by simp), value_congr hu_in, huct, huc] at hzeq
    simpa only [Data.set_regs, Function.update_self, add_zero] using hzeq
  have hz_keep : ∀ i, IsDigit i → i ∉ outHi → z.regs i = u.regs i := fun i hi hni =>
    (hzf i hi hni).trans (hfc.digit_regs hi (by simp))
  have hc_iff : z.regs carry = 0 ↔
      value (radix w) x inLo <<< x.regs total < radix w ^ outHi.length := by
    have hlt_out := value_lt_pow hzb
    rw [Nat.shiftLeft_eq]
    constructor
    · intro h0
      rw [h0, zero_mul, add_zero] at hzeq'
      rwa [← hzeq']
    · intro hlt
      by_contra hne
      have := Nat.le_mul_of_pos_left (radix w ^ outHi.length) (Nat.pos_of_ne_zero hne)
      omega
  have hpost (y : Data (r + 4)) (hyov : y.regs ov = if z.regs carry = 0 then x.regs ov else 1)
      (hym : y.mem = z.mem) (hy_d : ∀ i, IsDigit i → i ≠ ov → y.regs i = z.regs i) :
      Bounded (radix w) y (zeros ++ outHi) ∧ y.regs ov ≤ 1 ∧
        (y.regs ov = 0 ↔
          x.regs ov = 0 ∧ value (radix w) x inLo <<< x.regs total < radix w ^ outHi.length) ∧
        (y.regs ov = 0 → value (radix w) y (zeros ++ outHi) =
          radix w ^ zeros.length * (value (radix w) x inLo <<< x.regs total)) ∧
        y.mem = x.mem ∧ ∀ i, IsDigit i → i ∉ zeros ++ outHi → i ≠ ov → y.regs i = x.regs i := by
    have hy_z : ∀ i ∈ zeros, y.regs i = 0 := fun i hi => by
      rw [hy_d i (hz_d i hi) (by grind), hz_keep i (hz_d i hi) (fun hm => hnd'.2.2 i hi i hm rfl),
        hu0 i hi]
    refine ⟨fun i hi => (List.mem_append.mp hi).elim (fun h => hy_z i h ▸ Nat.two_pow_pos _)
        (fun h => hy_d i (hhi_d i h) (by grind) ▸ hzb i h),
      by grind, by grind, fun h0 => ?_, hym.trans (hzm.trans (hfc.1.trans hum)),
      fun i hi hni hne => by
        rw [hy_d i hi hne, hz_keep i hi (by grind), huf i (by grind)]⟩
    have hc0 : z.regs carry = 0 := by grind
    rw [value_append, value_eq_zero_of_forall hy_z, zero_add,
      value_congr fun i hi => hy_d i (hhi_d i hi) (by grind), Nat.shiftLeft_eq, ← hzeq', hc0,
      zero_mul, add_zero]
  wram_exec [h1]
  · refine hpost (z.set zero 0) ?_ rfl fun i hi _ => by wram_simp [(digit_ne hi).2.2.2]
    have hzov := hz_keep ov hov_d (by grind)
    have huov := huf ov (by grind)
    wram_simp [hov_ne, hzov, huov, hc]
  · refine hpost ((z.set zero 0).set ov 1) (by wram_simp [hc]) rfl fun i hi hne => ?_
    wram_simp [(digit_ne hi).2.2.2, hne]

private theorem shl_limb_drop_arith {w len lo hi sh ov : ℕ} (hsh : w / 2 ≤ sh) :
    let full := lo + radix w ^ len * hi
    full <<< sh = (lo <<< (sh - w / 2) + radix w ^ len * (hi <<< (sh - w / 2))) * radix w ∧
      (((if hi = 0 then ov else 1) = 0 ∧ lo <<< (sh - w / 2) < radix w ^ len) ↔
        ov = 0 ∧ full <<< sh < radix w ^ (len + 1)) := by
  intro full
  have hsh_eq : sh = sh - w / 2 + w / 2 := by omega
  have hsplit :
      full <<< sh = (lo <<< (sh - w / 2) + radix w ^ len * (hi <<< (sh - w / 2))) * radix w := by
    simp only [full, Nat.shiftLeft_eq]
    conv_lhs => rw [hsh_eq]
    rw [pow_add]
    simp only [radix]
    ring
  refine ⟨hsplit, ?_⟩
  rw [hsplit, pow_succ]
  have hβ : 0 < radix w := Nat.two_pow_pos (w / 2)
  by_cases hhi0 : hi = 0
  · simp only [hhi0, ↓reduceIte, Nat.zero_shiftLeft, mul_zero, add_zero, Nat.mul_lt_mul_right hβ]
  · have hge : radix w ^ len ≤ radix w ^ len * (hi <<< (sh - w / 2)) := by
      rw [Nat.shiftLeft_eq]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.pos_of_ne_zero hhi0) (Nat.two_pow_pos _))
    simp only [hhi0, ↓reduceIte, one_ne_zero, false_and, false_iff]
    exact not_and.mpr fun _ => not_lt.mpr
      (Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans' hge))

private theorem exec_shlDispatch {w : ℕ} (hw : 2 ≤ w) (ov : Fin (r + 4))
    (inLoRev zeros outHi : List (Fin (r + 4))) (hlen : inLoRev.length = outHi.length)
    (hin : ∀ i ∈ inLoRev, IsDigit i) (hout : ∀ i ∈ zeros.reverse ++ outHi, IsDigit i)
    (hov_d : IsDigit ov) (hnd : (zeros.reverse ++ outHi).Nodup)
    (hov_not : ov ∉ zeros.reverse ++ outHi) (hov_in : ov ∉ inLoRev)
    (hdis : List.Disjoint (zeros.reverse ++ outHi) inLoRev) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hz : x.regs zero = w / 2)
    (hfit : Fits w (x.regs total)) (ha : Bounded (radix w) x inLoRev) (hov : x.regs ov ≤ 1) :
    ∃ y, ExecWithin w (shlDispatch ov inLoRev zeros outHi) x y
        (zeros.length + 8 * outHi.length + 6) ∧
      Bounded (radix w) y (zeros.reverse ++ outHi) ∧ y.regs ov ≤ 1 ∧
      (y.regs ov = 0 ↔ x.regs ov = 0 ∧
        value (radix w) x inLoRev.reverse <<< x.regs total < radix w ^ outHi.length) ∧
      (y.regs ov = 0 → value (radix w) y (zeros.reverse ++ outHi) =
        radix w ^ zeros.length * (value (radix w) x inLoRev.reverse <<< x.regs total)) ∧
      y.mem = x.mem ∧ ∀ i, IsDigit i → i ∉ zeros.reverse ++ outHi → i ≠ ov →
        y.regs i = x.regs i := by
  induction inLoRev generalizing zeros outHi x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    obtain ⟨y, hy, hy0, hym, hyf⟩ := exec_clearCode (w := w) zeros.reverse x
    refine ⟨y, hy.mono (by simp only [List.length_reverse, List.length_nil]; omega),
      by simpa using bounded_zero_of_forall (β := radix w) (Nat.two_pow_pos _) hy0,
      (hyf ov (by simpa using hov_not)).symm ▸ hov,
      by
        rw [hyf ov (by simpa using hov_not)]
        simp,
      fun _ => by simpa [value] using value_eq_zero_of_forall hy0, hym,
      fun i _ hni _ => hyf i (by simpa using hni)⟩
  | cons hi inLoRev ih =>
    obtain ⟨z, outHi, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    have hsub_fit : Fits w (x.regs total - w / 2) := hfit.of_le (Nat.sub_le _ _)
    have h1 : Fits w 1 := fits_one (by omega)
    obtain ⟨hbt, hbc, hbb, hbz⟩ := digit_ne hov_d
    obtain ⟨hit, hic, _, _⟩ := digit_ne (hin hi List.mem_cons_self)
    have hcont (x₂ : Data (r + 4)) (hx₂b : x₂.regs base = radix w) (hx₂z : x₂.regs zero = w / 2)
        (hx₂t : x₂.regs total = x.regs total - w / 2)
        (hx₂ov : x₂.regs ov = if x.regs hi = 0 then x.regs ov else 1) (hx₂m : x₂.mem = x.mem)
        (hx₂d : ∀ i, IsDigit i → i ≠ ov → x₂.regs i = x.regs i) (hge : ¬x.regs total < w / 2) :
        WP w (shlDispatch ov inLoRev (z :: zeros) outHi) x₂ fun y t₂ =>
          t₂ ≤ zeros.length + 8 * outHi.length + 7 ∧
          Bounded (radix w) y (zeros.reverse ++ z :: outHi) ∧ y.regs ov ≤ 1 ∧
          (y.regs ov = 0 ↔ x.regs ov = 0 ∧
            value (radix w) x (hi :: inLoRev).reverse <<< x.regs total <
              radix w ^ (z :: outHi).length) ∧
          (y.regs ov = 0 → value (radix w) y (zeros.reverse ++ z :: outHi) =
            radix w ^ zeros.length *
              (value (radix w) x (hi :: inLoRev).reverse <<< x.regs total)) ∧
          y.mem = x.mem ∧ ∀ i, IsDigit i → i ∉ zeros.reverse ++ z :: outHi → i ≠ ov →
            y.regs i = x.regs i := by
      have hreassoc : (z :: zeros).reverse ++ outHi = zeros.reverse ++ z :: outHi := by simp
      have hx₂_in : ∀ i ∈ inLoRev, x₂.regs i = x.regs i := fun i hm =>
        hx₂d i (hin i (by simp [hm])) fun h => hov_in (List.mem_cons_of_mem hi (h ▸ hm))
      wram_call (ih (z :: zeros) outHi (by simpa using hlen) (fun i hm => hin i (by simp [hm]))
        (hreassoc.symm ▸ hout) (hreassoc.symm ▸ hnd) (hreassoc.symm ▸ hov_not)
        (List.not_mem_of_not_mem_cons hov_in)
        (fun i hm hmi => hdis (hreassoc ▸ hm) (by simp [hmi])) x₂ hx₂b hx₂z (hx₂t ▸ hsub_fit)
        (fun i hm => hx₂_in i hm ▸ ha i (by simp [hm]))
        (by
          rw [hx₂ov]
          split_ifs <;> omega)) with
        y ⟨hyb, hyov, hyiff, hyval, hym, hyf⟩
      have hval_rev : value (radix w) x (hi :: inLoRev).reverse =
          value (radix w) x inLoRev.reverse + radix w ^ outHi.length * x.regs hi := by
        have hlen' : inLoRev.length = outHi.length := by simpa using hlen
        rw [List.reverse_cons, value_append, value_singleton, List.length_reverse, hlen']
      obtain ⟨hsplit, hiff⟩ := shl_limb_drop_arith (w := w) (len := outHi.length)
        (lo := value (radix w) x inLoRev.reverse) (hi := x.regs hi) (sh := x.regs total)
        (ov := x.regs ov) (by omega)
      rw [← hval_rev] at hsplit hiff
      rw [hreassoc] at hyb hyval hyf
      rw [hx₂ov, hx₂t, value_congr fun i hm => hx₂_in i (List.mem_reverse.mp hm)] at hyiff
      rw [hx₂t, value_congr fun i hm => hx₂_in i (List.mem_reverse.mp hm)] at hyval
      refine ⟨by simp only [List.length_cons]; omega, hyb, hyov, hyiff.trans hiff, fun h0 => ?_,
        hym.trans hx₂m, fun i hid hni hne => (hyf i hid hni hne).trans (hx₂d i hid hne)⟩
      have hhi0 : x.regs hi = 0 := by
        rw [hyiff] at h0
        by_contra hne
        simp [hne] at h0
      rw [hyval h0, hsplit, hhi0, Nat.zero_shiftLeft, mul_zero, add_zero, List.length_cons,
        pow_succ]
      ring
    refine WP.exists_execWithin ?_
    wram_exec [shlDispatch, hz, hsub_fit, h1, hit, hic]
    · wram_call (exec_shlFinish (hi :: inLoRev).reverse zeros.reverse (z :: outHi) ov
        (by
          simp only [List.length_reverse]
          exact hlen)
        (fun i hm => hin i (List.mem_reverse.mp hm)) hout hov_d hnd hov_not
        (fun i hm hmj => hdis hm (List.mem_reverse.mp hmj)) x hbase (by assumption)
        (fun i hm => ha i (List.mem_reverse.mp hm)) hov) with
        y ⟨hyb, hyov, hyiff, hyval, hym, hyf⟩
      exact ⟨by simp only [List.length_reverse, List.length_cons]; omega, hyb, hyov, hyiff,
        by simpa only [List.length_reverse] using hyval, hym, hyf⟩
    · refine WP.mono (hcont _ (by wram_simp [hbase]) (by wram_simp [hz]) (by wram_simp)
        (by
          wram_simp [hbt, hbc]
          simp [*])
        rfl (fun i hid _ => by
          wram_simp [(digit_ne hid).1, (digit_ne hid).2.1]) (by assumption))
        fun y t ⟨ht, hr⟩ => ⟨by simp only [List.length_cons]; omega, hr⟩
    · refine WP.mono (hcont _ (by wram_simp [hbase, hbb.symm]) (by wram_simp [hz, hbz.symm])
        (by wram_simp [hbt.symm])
        (by
          wram_simp
          simp [*])
        rfl (fun i hid hne => by
          wram_simp [(digit_ne hid).1, (digit_ne hid).2.1, hne]) (by assumption))
        fun y t ⟨ht, hr⟩ => ⟨by simp only [List.length_cons]; omega, hr⟩


/-! ### Overflow-checked variable left shift (`2 * d + 6` registers) -/

/-- `d`-limb input slice of `shiftLeftCode d` (preserved). -/
abbrev shlIn (d : ℕ) : List (Fin (2 * d + 6)) :=
  Schoolbook.registers (r := 2 * d + 2) 0 d (by omega)

/-- Physical-word shift-amount register of `shiftLeftCode d` (preserved). -/
abbrev shlAmt (d : ℕ) : Fin (2 * d + 6) := ⟨4 + d, by omega⟩

/-- `d`-limb output slice of `shiftLeftCode d`. -/
abbrev shlOut (d : ℕ) : List (Fin (2 * d + 6)) :=
  Schoolbook.registers (r := 2 * d + 2) (d + 1) d (by omega)

/-- Overflow indicator register (`0` iff `value a <<< sh < radix w ^ d`) of `shiftLeftCode d`. -/
abbrev shlOverflow (d : ℕ) : Fin (2 * d + 6) := ⟨4 + 2 * d + 1, by omega⟩

/-- Uniform runtime-width variable left shift with overflow indicator. -/
@[expose] def shiftLeftCode (d : ℕ) : Code .exact (2 * d + 6) :=
  .seq setupCode
    (.seq (.seq (.op (.copy total (shlAmt d))) (.op (.const (shlOverflow d) 0)))
      (shlDispatch (shlOverflow d) (shlIn d).reverse [] (shlOut d)))

/-- `shiftLeftCode d` uses only register instructions. -/
theorem shiftLeftCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (shiftLeftCode d) :=
  ⟨isRegOnly_setupCode, ⟨trivial, trivial⟩, isRegOnly_shlDispatch _ _ _ _⟩

/-- Execute `shiftLeftCode d` in at most `8 * d + 13` exact instructions for any `2 ≤ w`. -/
theorem shiftLeftCode_exec {w : ℕ} (hw : 2 ≤ w) (d : ℕ) (x : Data (2 * d + 6))
    (ha : Bounded (radix w) x (shlIn d)) (hs : Fits w (x.regs (shlAmt d))) :
    ∃ y, ExecWithin w (shiftLeftCode d) x y (8 * d + 13) ∧
      Bounded (radix w) y (shlOut d) ∧ y.regs (shlOverflow d) ≤ 1 ∧
      (y.regs (shlOverflow d) = 0 ↔
        value (radix w) x (shlIn d) <<< x.regs (shlAmt d) < radix w ^ d) ∧
      (y.regs (shlOverflow d) = 0 →
        value (radix w) y (shlOut d) = value (radix w) x (shlIn d) <<< x.regs (shlAmt d)) ∧
      y.mem = x.mem ∧ y.regs (shlAmt d) = x.regs (shlAmt d) ∧
      ∀ i ∈ shlIn d, y.regs i = x.regs i := by
  obtain ⟨u, hu, hub, huz, _, hum, huf⟩ := exec_setupCode hw x
  let z := (u.set total (u.regs (shlAmt d))).set (shlOverflow d) 0
  have hsh : u.regs (shlAmt d) = x.regs (shlAmt d) := huf _ (by grind)
  have hzd : ∀ i, IsDigit i → i ≠ shlOverflow d → z.regs i = x.regs i := fun i hi hne =>
    (show z.regs i = u.regs i by grind).trans (huf i hi)
  obtain ⟨y, hy, hyb, hyov, hyiff, hyval, hym, hyf⟩ := exec_shlDispatch hw (shlOverflow d)
    (shlIn d).reverse [] (shlOut d) (by simp) (fun _ _ => by grind) (fun _ _ => by grind)
    (by grind) (by simp) (by grind) (by grind)
    (List.disjoint_left.mpr fun _ _ _ => by grind) z (by grind) (by grind)
    ((show z.regs total = x.regs (shlAmt d) by grind).symm ▸ hs)
    (fun i hi => hzd i (by grind) (by grind) ▸ ha i (List.mem_reverse.mp hi)) (by grind)
  have hzval : value (radix w) z (shlIn d) = value (radix w) x (shlIn d) :=
    value_congr fun i hi => hzd i (by grind) (by grind)
  simp only [List.reverse_nil, List.nil_append, List.reverse_reverse, List.length_nil, pow_zero,
    one_mul, Schoolbook.length_registers, show z.regs (shlOverflow d) = 0 by grind,
    show z.regs total = x.regs (shlAmt d) by grind, true_and, hzval] at hyb hyiff hyval
  exact ⟨y, (hu.seq ((ExecWithin.copy.seq (ExecWithin.const (fits_zero w))).seq hy)).mono
      (by simp; omega),
    hyb, hyov, hyiff, hyval, hym.trans hum,
    (hyf _ (by grind) (by grind) (by grind)).trans (hzd _ (by grind) (by grind)),
    fun i hi => (hyf i (by grind) (by grind) (by grind)).trans (hzd i (by grind) (by grind))⟩


end ShiftLeft

end Cslib.WordRAM.Multiword.Exact
