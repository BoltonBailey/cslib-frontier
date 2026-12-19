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
import CslibFrontier.Tactic.StrideOmega

/-!
# Runtime-width exact multiword right shift and power-of-two builder

Uniform, register-only `Code .exact` routines for variable right shift (`shiftRightCode`) and
runtime `(d + 1)`-limb power-of-two encoding (`pow2Code`).

## Main definitions

* `Cslib.WordRAM.Multiword.Exact.shrIn`, `shrAmt`, `shrOut`, `shiftRightCode`:
  variable `d`-limb right shift.
* `Cslib.WordRAM.Multiword.Exact.pow2Exp`, `pow2Out`, `pow2Code`:
  `(d + 1)`-limb encoding of `2 ^ k` for runtime `k < (d + 1) * (w / 2)`.

## Main results

* `shiftRightCode_isRegOnlyCode`, `shiftRightCode_exec`, `pow2Code_isRegOnlyCode`, `pow2Code_exec`.
-/

public section

namespace Cslib.WordRAM.Multiword.Exact

open Workspace
open scoped Schoolbook

section ShiftRightPow2

variable {r : ℕ}

/-! ### Variable right shift -/

/-- Finish an exact right shift by dividing by `2 ^ total` across limbs. -/
@[expose] def shrFinish (as ds : List (Fin (r + 4))) : Code .exact (r + 4) :=
  .seq (ram_exact[ zero ← #1; zero ← zero <<< total ]) (divScalarDigits as ds)

/-- Dispatch whole-limb right shifts before invoking `shrFinish`. -/
@[expose] def shrDispatch :
    List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | [], ds => clearCode ds
  | a :: as, ds => .branch (.lt total zero) (shrFinish (a :: as) ds)
      (.seq (.op (.exactBin .sub total total zero)) (shrDispatch as ds))

private theorem isRegOnly_shrDispatch (as ds : List (Fin (r + 4))) :
    IsRegOnlyCode (shrDispatch as ds) := by
  induction as with
  | nil => exact isRegOnly_clearCode ds
  | cons _ _ ih => exact ⟨⟨⟨trivial, trivial⟩, isRegOnly_divScalarDigits _ _⟩, ⟨trivial, ih⟩⟩

private theorem exec_shrFinish {w : ℕ} (as ds : List (Fin (r + 4)))
    (hlen : as.length ≤ ds.length) (hin : ∀ i ∈ as, IsDigit i) (hout : ∀ i ∈ ds, IsDigit i)
    (hnd : ds.Nodup) (hdis : List.Disjoint ds as) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hs : x.regs total < w / 2) (ha : Bounded (radix w) x as) :
    ∃ y, ExecWithin w (shrFinish as ds) x y (ds.length + 3 * as.length + 3) ∧
      Bounded (radix w) y ds ∧ value (radix w) y ds = value (radix w) x as >>> x.regs total ∧
      y.mem = x.mem ∧ ∀ i, IsDigit i → i ∉ ds → y.regs i = x.regs i := by
  have hw : 2 ≤ w := by omega
  have hple : 2 ^ x.regs total ≤ radix w := Nat.pow_le_pow_right (by decide) hs.le
  have hpow : Fits w (2 ^ x.regs total) := (radix_fits hw).of_le hple
  have hsh : 1 <<< x.regs total = 2 ^ x.regs total := by rw [Nat.shiftLeft_eq, one_mul]
  let z := (x.set zero 1).set zero (2 ^ x.regs total)
  have hz : ExecWithin w (ram_exact[ zero ← #1; zero ← zero <<< total ]) x z 2 := by
    wram_exec [fits_one (by omega : w ≠ 0), hpow, hsh]
  have hzd : ∀ i, IsDigit i → z.regs i = x.regs i := fun i hi => by
    simp [z, (digit_ne hi).2.2.2]
  obtain ⟨y, hy, hyb, hyc, hyv, hyf⟩ := exec_divScalarDigits (w := w) as ds hlen hin hout hnd hdis z
    (by wram_simp [z, hbase]) (by wram_simp [z, Nat.two_pow_pos])
    (by
      wram_simp [z]
      exact hple)
    (fun i hi => hzd i (hin i hi) ▸ ha i hi)
  simp only [z, Data.set_regs, Function.update_self] at hyc hyv
  rw [value_congr fun i hi => hzd i (hin i hi)] at hyv
  refine ⟨y, (hz.seq hy).mono (by omega), hyb, ?_, hyf.1,
    fun i hi hni => (hyf.digit_regs hi hni).trans (hzd i hi)⟩
  rw [Nat.shiftRight_eq_div_pow]
  exact (Nat.div_eq_of_lt_le (by omega) (by nlinarith)).symm

private theorem exec_shrDispatch {w : ℕ} (as ds : List (Fin (r + 4)))
    (hlen : as.length ≤ ds.length) (hin : ∀ i ∈ as, IsDigit i) (hout : ∀ i ∈ ds, IsDigit i)
    (hnd : ds.Nodup) (hdis : List.Disjoint ds as) (x : Data (r + 4))
    (hbase : x.regs base = radix w) (hz : x.regs zero = w / 2)
    (hfit : Fits w (x.regs total)) (ha : Bounded (radix w) x as) :
    ∃ y, ExecWithin w (shrDispatch as ds) x y (ds.length + 3 * as.length + 4) ∧
      Bounded (radix w) y ds ∧ value (radix w) y ds = value (radix w) x as >>> x.regs total ∧
      y.mem = x.mem ∧ ∀ i, IsDigit i → i ∉ ds → y.regs i = x.regs i := by
  induction as generalizing x with
  | nil =>
    obtain ⟨y, hy, hy0, hym, hyf⟩ := exec_clearCode (w := w) ds x
    refine ⟨y, hy.mono (by omega), bounded_zero_of_forall (β := radix w) (Nat.two_pow_pos _) hy0,
      by
        rw [value_eq_zero_of_forall hy0]
        simp,
      hym, fun i _ hni => hyf i hni⟩
  | cons a as ih =>
    by_cases hlt : x.regs total < w / 2
    · obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := exec_shrFinish (a :: as) ds hlen hin hout hnd hdis
        x hbase hlt ha
      exact ⟨y, (ExecWithin.branch_pos (by simp only [Cond.holds_lt, hz, hlt]) hy).mono
        (by simp only [List.length_cons]; omega), hyb, hyv, hym, hyf⟩
    · have hsub_fit : Fits w (x.regs total - w / 2) := hfit.of_le (Nat.sub_le _ _)
      let x₁ := x.set total (x.regs total - w / 2)
      have hx₁ : ExecWithin w (.op (.exactBin .sub total total zero)) x x₁ 1 := by
        wram_exec [hz, show w / 2 ≤ x.regs total by omega, hsub_fit]
      have hd_eq : ∀ i, IsDigit i → x₁.regs i = x.regs i := fun i hi => by
        wram_simp [x₁, (digit_ne hi).1]
      obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := ih (by simp only [List.length_cons] at hlen; omega)
        (fun i hi => hin i (List.mem_cons_of_mem a hi))
        (fun i hi hj => hdis hi (List.mem_cons_of_mem a hj)) x₁
        (by wram_simp [x₁, hbase]) (by wram_simp [x₁, hz])
        (by
          wram_simp [x₁]
          exact hsub_fit)
        (fun i hi => hd_eq i (hin i (List.mem_cons_of_mem a hi)) ▸ ha i (List.mem_cons_of_mem a hi))
      have hdrop : value (radix w) x (a :: as) >>> (w / 2) = value (radix w) x as := by
        have ha0 : x.regs a < radix w := ha a List.mem_cons_self
        rw [Nat.shiftRight_eq_div_pow, value_cons]
        change (x.regs a + radix w * value (radix w) x as) / radix w = _
        stride_omega
      refine ⟨y,
        (ExecWithin.branch_neg (by
          simp only [Cond.holds_lt, hz]
          exact hlt) (hx₁.seq hy)).mono
          (by simp only [List.length_cons]; omega),
        hyb, ?_, hym, fun i hi hni => (hyf i hi hni).trans (hd_eq i hi)⟩
      rw [show x.regs total = w / 2 + (x.regs total - w / 2) by omega, Nat.shiftRight_add, hdrop,
        ← value_congr fun i hi => hd_eq i (hin i (List.mem_cons_of_mem a hi))]
      rw [show x₁.regs total = x.regs total - w / 2 by wram_simp [x₁]] at hyv
      exact hyv


/-! ### Runtime power of two -/

/-- Write `2 ^ total` into the unique limb covering bit `total`, zeroing all other limbs. -/
@[expose] def pow2Aux : List (Fin (r + 4)) → Code .exact (r + 4)
  | [] => .skip
  | dst :: ds =>
    .seq
      (.branch (.eq base carry)
        (.op (.const dst 0))
        (.branch (.lt total zero)
          (ram_exact[ dst ← carry <<< total; base ← #1 ])
          (ram_exact[ dst ← #0; total ← total - zero ])))
      (pow2Aux ds)

private theorem isRegOnly_pow2Aux (ds : List (Fin (r + 4))) : IsRegOnlyCode (pow2Aux ds) := by
  induction ds with
  | nil => trivial
  | cons _ _ ih => exact ⟨⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩⟩, ih⟩

private theorem exec_pow2Aux {w : ℕ} (hw : 2 ≤ w) (ds : List (Fin (r + 4)))
    (hds : ∀ i ∈ ds, IsDigit i) (hnd : ds.Nodup) (x : Data (r + 4))
    (hc : x.regs carry = 1) (hz : x.regs zero = w / 2)
    (hb : x.regs base = 0 ∨ x.regs base = 1)
    (hk : x.regs base = 0 → x.regs total < ds.length * (w / 2) ∧ Fits w (x.regs total)) :
    ∃ y, ExecWithin w (pow2Aux ds) x y (6 * ds.length) ∧
      Bounded (radix w) y ds ∧
      value (radix w) y ds = (if x.regs base = 1 then 0 else 2 ^ x.regs total) ∧
      y.mem = x.mem ∧ ∀ i, IsDigit i → i ∉ ds → y.regs i = x.regs i := by
  induction ds generalizing x with
  | nil =>
    have hb1 : x.regs base = 1 := by
      rcases hb with h0 | h1
      · have := (hk h0).1
        simp at this
      · exact h1
    exact ⟨x, Cslib.Program.ExecWithin.skip, by simp, by simp [hb1], rfl,
      fun _ _ _ => rfl⟩
  | cons dst ds ih =>
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd0 := hds dst List.mem_cons_self
    have hds' : ∀ i ∈ ds, IsDigit i := fun i hi => hds i (List.mem_cons_of_mem dst hi)
    obtain ⟨hdt, hdc, hdb, hdz⟩ := digit_ne hd0
    refine WP.exists_execWithin ?_
    dsimp only [pow2Aux]
    refine WP.seq (WP.mono (Q := fun x₁ t => t ≤ 6 ∧ x₁.regs carry = 1 ∧ x₁.regs zero = w / 2 ∧
        (x₁.regs base = 0 ∨ x₁.regs base = 1) ∧
        (x₁.regs base = 0 → x₁.regs total < ds.length * (w / 2) ∧ Fits w (x₁.regs total)) ∧
        x₁.regs dst < radix w ∧
        x₁.regs dst + radix w * (if x₁.regs base = 1 then 0 else 2 ^ x₁.regs total) =
          (if x.regs base = 1 then 0 else 2 ^ x.regs total) ∧
        x₁.mem = x.mem ∧ ∀ i, IsDigit i → i ≠ dst → x₁.regs i = x.regs i) ?_ ?_)
    · rcases hb with hb0 | hb1
      · obtain ⟨hklt, hkfit⟩ := hk hb0
        by_cases hlt : x.regs total < w / 2
        · have hlt_β : 2 ^ x.regs total < radix w := Nat.pow_lt_pow_right (by decide) hlt
          have hsh : 1 <<< x.regs total = 2 ^ x.regs total := by
            rw [Nat.shiftLeft_eq, one_mul]
          have h1 : Fits w 1 := fits_one (by omega)
          wram_exec [hb0, hc, hz, hlt, hsh, hlt_β.trans (radix_fits hw), h1]
          exact ⟨by wram_simp [hdc.symm, hc], by wram_simp [hdz.symm, hz], Or.inr (by wram_simp),
            fun h => by wram_simp at h, by wram_simp [hdb, hlt_β],
            by wram_simp [hdb, hb0, mul_zero, add_zero], rfl,
            fun i hi hne => by wram_simp [(digit_ne hi).2.2.1, hne]⟩
        · have hsub_fit : Fits w (x.regs total - w / 2) := hkfit.of_le (Nat.sub_le _ _)
          wram_exec [hb0, hc, hz, hlt, show w / 2 ≤ x.regs total by omega, hsub_fit]
          refine ⟨by wram_simp [hdc.symm, hc], by wram_simp [hdz.symm, hz],
            Or.inl (by wram_simp [hdb.symm, hb0]), fun _ => ⟨?_, by wram_simp [hsub_fit]⟩,
            by wram_simp [hdt, radix, Nat.two_pow_pos], ?_, rfl,
            fun i hi hne => by wram_simp [(digit_ne hi).1, hne]⟩
          · rw [List.length_cons, Nat.add_mul, one_mul] at hklt
            wram_simp
            omega
          · wram_simp [hdt, hdb.symm, hb0, radix]
            rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      · wram_exec [hb1, hc]
        exact ⟨by wram_simp [hdc.symm, hc], by wram_simp [hdz.symm, hz],
          Or.inr (by wram_simp [hdb.symm, hb1]), fun h => by wram_simp [hdb.symm, hb1] at h,
          by wram_simp [radix, Nat.two_pow_pos], by wram_simp [hdb.symm, hb1, mul_zero], rfl,
          fun i _ hne => by wram_simp [hne]⟩
    · intro x₁ t ⟨ht, hc₁, hz₁, hb₁, hk₁, hd₁, hval₁, hm₁, hf₁⟩
      wram_call (ih hds' hnd' x₁ hc₁ hz₁ hb₁ hk₁) with y ⟨hyb, hyv, hym, hyf⟩
      have hyd : y.regs dst = x₁.regs dst := hyf dst hd0 hdnot
      refine ⟨by simp only [List.length_cons]; omega,
        fun i hi => (List.mem_cons.mp hi).elim (fun h => h ▸ hyd ▸ hd₁) (hyb i),
        by rw [value_cons, hyd, hyv, hval₁], hym.trans hm₁,
        fun i hi hni => (hyf i hi (List.not_mem_of_not_mem_cons hni)).trans
          (hf₁ i hi (List.ne_of_not_mem_cons hni))⟩


/-! ### Variable right shift (`2 * d + 5` registers) -/

/-- `d`-limb input slice of `shiftRightCode d` (preserved). -/
abbrev shrIn (d : ℕ) : List (Fin (2 * d + 5)) :=
  Schoolbook.registers (r := 2 * d + 1) 0 d (by omega)

/-- Physical-word shift-amount register of `shiftRightCode d` (preserved). -/
abbrev shrAmt (d : ℕ) : Fin (2 * d + 5) := ⟨4 + d, by omega⟩

/-- `d`-limb output slice of `shiftRightCode d`. -/
abbrev shrOut (d : ℕ) : List (Fin (2 * d + 5)) :=
  Schoolbook.registers (r := 2 * d + 1) (d + 1) d (by omega)

/-- Uniform runtime-width variable right shift of a `d`-limb integer by a physical word. -/
@[expose] def shiftRightCode (d : ℕ) : Code .exact (2 * d + 5) :=
  .seq setupCode (.seq (.op (.copy total (shrAmt d))) (shrDispatch (shrIn d) (shrOut d)))

/-- `shiftRightCode d` uses only register instructions. -/
theorem shiftRightCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (shiftRightCode d) :=
  ⟨isRegOnly_setupCode, trivial, isRegOnly_shrDispatch _ _⟩

/-- Execute `shiftRightCode d` in at most `4 * d + 10` exact instructions for any `2 ≤ w`. -/
theorem shiftRightCode_exec {w : ℕ} (hw : 2 ≤ w) (d : ℕ) (x : Data (2 * d + 5))
    (ha : Bounded (radix w) x (shrIn d)) (hs : Fits w (x.regs (shrAmt d))) :
    ∃ y, ExecWithin w (shiftRightCode d) x y (4 * d + 10) ∧
      Bounded (radix w) y (shrOut d) ∧
      value (radix w) y (shrOut d) = value (radix w) x (shrIn d) >>> x.regs (shrAmt d) ∧
      y.mem = x.mem ∧ y.regs (shrAmt d) = x.regs (shrAmt d) ∧
      ∀ i ∈ shrIn d, y.regs i = x.regs i := by
  obtain ⟨u, hu, hub, huz, _, hum, huf⟩ := exec_setupCode hw x
  let z := u.set total (u.regs (shrAmt d))
  have hsh : u.regs (shrAmt d) = x.regs (shrAmt d) := huf _ (by grind)
  have hzd : ∀ i, IsDigit i → z.regs i = x.regs i := fun i hi =>
    (show z.regs i = u.regs i by grind).trans (huf i hi)
  obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := exec_shrDispatch (shrIn d) (shrOut d) (by simp)
    (fun _ _ => by grind) (fun _ _ => by grind) (by simp)
    (List.disjoint_left.mpr fun _ _ _ => by grind) z (by grind) (by grind)
    ((show z.regs total = x.regs (shrAmt d) by grind).symm ▸ hs)
    (fun i hi => hzd i (by grind) ▸ ha i hi)
  rw [value_congr fun i hi => hzd i (by grind), show z.regs total = x.regs (shrAmt d) by grind]
    at hyv
  exact ⟨y, (hu.seq (ExecWithin.copy.seq hy)).mono (by simp; omega), hyb, hyv, hym.trans hum,
    (hyf _ (by grind) (by grind)).trans (hzd _ (by grind)),
    fun i hi => (hyf i (by grind) (by grind)).trans (hzd i (by grind))⟩


/-! ### Runtime power of two (`d + 6` registers) -/

/-- Exponent input register `k` of `pow2Code d` (preserved). -/
abbrev pow2Exp (d : ℕ) : Fin (d + 6) := ⟨4, by omega⟩

/-- `(d + 1)`-limb output slice holding `2 ^ k` for `pow2Code d`. -/
abbrev pow2Out (d : ℕ) : List (Fin (d + 6)) :=
  Schoolbook.registers (r := d + 2) 1 (d + 1) (by omega)

/-- Uniform runtime-width constructor of the `(d + 1)`-limb representation of `2 ^ k`. -/
@[expose] def pow2Code (d : ℕ) : Code .exact (d + 6) :=
  .seq setupCode
    (.seq (.seq (.op (.copy total (pow2Exp d))) (.op (.const base 0))) (pow2Aux (pow2Out d)))

/-- `pow2Code d` uses only register instructions. -/
theorem pow2Code_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (pow2Code d) :=
  ⟨isRegOnly_setupCode, ⟨trivial, trivial⟩, isRegOnly_pow2Aux _⟩

/-- Execute `pow2Code d` in at most `6 * d + 13` exact instructions for `2 ≤ w` and
`k < (d + 1) * (w / 2)` fitting in a physical word. -/
theorem pow2Code_exec {w : ℕ} (hw : 2 ≤ w) (d : ℕ) (x : Data (d + 6))
    (hk : x.regs (pow2Exp d) < (d + 1) * (w / 2)) (hfit : Fits w (x.regs (pow2Exp d))) :
    ∃ y, ExecWithin w (pow2Code d) x y (6 * d + 13) ∧
      Bounded (radix w) y (pow2Out d) ∧
      value (radix w) y (pow2Out d) = 2 ^ x.regs (pow2Exp d) ∧
      y.mem = x.mem ∧ y.regs (pow2Exp d) = x.regs (pow2Exp d) := by
  obtain ⟨u, hu, _, huz, huc, hum, huf⟩ := exec_setupCode hw x
  let z := (u.set total (u.regs (pow2Exp d))).set base 0
  have huk : u.regs (pow2Exp d) = x.regs (pow2Exp d) := huf _ (by grind)
  obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := exec_pow2Aux hw (pow2Out d) (fun _ _ => by grind)
    (by simp) z (by grind) (by grind) (Or.inl (by grind))
    (fun _ => by
      rw [show z.regs total = x.regs (pow2Exp d) by grind]
      exact ⟨by simpa using hk, hfit⟩)
  exact ⟨y, (hu.seq ((ExecWithin.copy.seq (ExecWithin.const (fits_zero w))).seq hy)).mono
      (by simp; omega),
    hyb, by
      simpa only [show z.regs base = 0 by grind, show z.regs total = x.regs (pow2Exp d) by grind,
        Nat.zero_ne_one, ↓reduceIte] using hyv,
    hym.trans hum, (hyf _ (by grind) (by grind)).trans (by grind)⟩


end ShiftRightPow2

end Cslib.WordRAM.Multiword.Exact
