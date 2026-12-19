/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Multiword.Bitwise
public import CslibFrontier.Computability.WordRAM.Multiword.Exact.Core

/-!
# Runtime-width exact multiword comparisons and bitwise operations

Uniform, register-only `Code .exact` routines for zero-testing, equality, strict comparison,
and limbwise Boolean operations (`and`, `or`, `xor`), requiring no `ExactNotation`,
`SymbolicExec`, or `StrideOmega`.

## Main definitions

* `Cslib.WordRAM.Multiword.Exact.isZeroIn`, `isZeroOut`, `isZeroCode`: `d`-limb zero test.
* `Cslib.WordRAM.Multiword.Exact.cmpLeft`, `cmpRight`, `cmpOut`, `eqCode`, `ltCode`:
  `d`-limb equality and strict order comparisons.
* `Cslib.WordRAM.Multiword.Exact.bitwiseLeft`, `bitwiseRight`, `bitwiseOut`, `bitwiseCode`:
  limbwise Boolean operations for `Bitwise.Supported`.

## Main results

* `isZeroCode_isRegOnlyCode`, `eqCode_isRegOnlyCode`, `ltCode_isRegOnlyCode`,
  `bitwiseCode_isRegOnlyCode`, `isZeroCode_exec`, `eqCode_exec`, `ltCode_exec`,
  `bitwiseCode_exec`.
-/

public section

namespace Cslib.WordRAM.Multiword.Exact

open Workspace
open scoped Schoolbook

section CmpBitwise

variable {r : ℕ}

/-! ### Comparisons -/

/-- Clear flag `out` if any pair of limbs in `as` and `bs` differs. -/
@[expose] def eqAux (out : Fin (r + 4)) :
    List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | a :: as, b :: bs => .seq (.branch (.eq a b) .skip (.op (.const out 0))) (eqAux out as bs)
  | _, _ => .skip

private theorem isRegOnly_eqAux (out : Fin (r + 4)) (as bs : List (Fin (r + 4))) :
    IsRegOnlyCode (eqAux out as bs) := by
  induction as generalizing bs with
  | nil => trivial
  | cons _ _ ih =>
    cases bs with
    | nil => trivial
    | cons _ bs => exact ⟨⟨trivial, trivial⟩, ih bs⟩

private theorem exec_eqAux {w : ℕ} (out : Fin (r + 4)) (as bs : List (Fin (r + 4)))
    (hlen : as.length = bs.length) (hdis : out ∉ as ++ bs)
    (x : Data (r + 4)) (ho : x.regs out ≤ 1) :
    ∃ y, ExecWithin w (eqAux out as bs) x y (3 * as.length) ∧
      y.regs out ≤ 1 ∧ (y.regs out = 1 ↔ x.regs out = 1 ∧ as.map x.regs = bs.map x.regs) ∧
      y.mem = x.mem ∧ ∀ i, i ≠ out → y.regs i = x.regs i := by
  induction as generalizing bs x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    exact ⟨x, Cslib.Program.ExecWithin.skip, ho, by simp, rfl, fun _ _ => rfl⟩
  | cons a as ih =>
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    have hnot : out ∉ as ++ bs := fun h =>
      hdis (by simp only [List.mem_append, List.mem_cons] at h ⊢; tauto)
    let x₁ := if x.regs a = x.regs b then x else x.set out 0
    have hstep : ExecWithin (B := .exact) w
        (.branch (.eq a b) .skip (.op (.const out 0))) x x₁ 3 := by
      by_cases hab : x.regs a = x.regs b
      · simpa [x₁, hab] using
          (ExecWithin.branch_pos (B := .exact) (by simp [hab])
            (Cslib.Program.ExecWithin.skip (T := 0))).mono (by omega)
      · simpa [x₁, hab] using
          ExecWithin.branch_neg (B := .exact) (by simp [hab]) (ExecWithin.const (fits_zero w))
    have hx₁f : ∀ i, i ≠ out → x₁.regs i = x.regs i := fun i hi => by
      by_cases hab : x.regs a = x.regs b <;> simp [x₁, hab, hi]
    obtain ⟨y, hy, hyo, hyiff, hym, hyf⟩ := ih bs (by simpa using hlen) hnot x₁
      (by by_cases hab : x.regs a = x.regs b <;> simp [x₁, hab, ho])
    have hma : as.map x₁.regs = as.map x.regs :=
      List.map_congr_left fun i hi => hx₁f i (fun h => hnot (h ▸ List.mem_append_left _ hi))
    have hmb : bs.map x₁.regs = bs.map x.regs :=
      List.map_congr_left fun i hi => hx₁f i (fun h => hnot (h ▸ List.mem_append_right _ hi))
    refine ⟨y, (hstep.seq hy).mono (by simp; omega), hyo, ?_, ?_,
      fun i hi => (hyf i hi).trans (hx₁f i hi)⟩
    · rw [hyiff, hma, hmb]
      by_cases hab : x.regs a = x.regs b <;> simp [x₁, hab]
    · by_cases hab : x.regs a = x.regs b <;> simpa [x₁, hab] using hym

/-- Low-to-high strict comparison updating `out` with the tie-breaking state from lower limbs. -/
@[expose] def ltAux (out : Fin (r + 4)) :
    List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | a :: as, b :: bs =>
    .seq (.branch (.lt a b) (.op (.const out 1))
      (.branch (.lt b a) (.op (.const out 0)) .skip))
      (ltAux out as bs)
  | _, _ => .skip

/-- `ltAux` uses only register instructions. -/
theorem isRegOnly_ltAux (out : Fin (r + 4)) (as bs : List (Fin (r + 4))) :
    IsRegOnlyCode (ltAux out as bs) := by
  induction as generalizing bs with
  | nil => trivial
  | cons _ _ ih =>
    cases bs with
    | nil => trivial
    | cons _ bs => exact ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ih bs⟩

private theorem exec_ltAux {w : ℕ} (out : Fin (r + 4))
    (as bs : List (Fin (r + 4))) (hlen : as.length = bs.length) (hdis : out ∉ as ++ bs)
    (x : Data (r + 4)) (ha : Bounded (radix w) x as) (hb : Bounded (radix w) x bs)
    (ho : x.regs out ≤ 1) :
    ∃ y, ExecWithin w (ltAux out as bs) x y (4 * as.length) ∧
      y.regs out ≤ 1 ∧
      (y.regs out = 1 ↔ value (radix w) x as < value (radix w) x bs ∨
        (value (radix w) x as = value (radix w) x bs ∧ x.regs out = 1)) ∧
      y.mem = x.mem ∧ ∀ i, i ≠ out → y.regs i = x.regs i := by
  induction as generalizing bs x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    exact ⟨x, Cslib.Program.ExecWithin.skip, ho, by simp, rfl, fun _ _ => rfl⟩
  | cons a as ih =>
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    have hnot : out ∉ as ++ bs := fun h =>
      hdis (by simp only [List.mem_append, List.mem_cons] at h ⊢; tauto)
    have ha0 := ha a List.mem_cons_self
    have hb0 := hb b List.mem_cons_self
    let x₁ := if x.regs a < x.regs b then x.set out 1
      else if x.regs b < x.regs a then x.set out 0 else x
    have hstep : ExecWithin (B := .exact) w (.branch (.lt a b) (.op (.const out 1))
        (.branch (.lt b a) (.op (.const out 0)) .skip)) x x₁ 4 := by
      dsimp only [x₁]
      split_ifs with h1 h2
      · exact (ExecWithin.branch_pos (by simp [h1])
          (ExecWithin.const (fits_one (by
            intro hw0
            subst hw0
            simp [radix] at hb0
            omega)))).mono
          (by omega)
      · exact ExecWithin.branch_neg (by simp [h1])
          (ExecWithin.branch_pos (by simp [h2]) (ExecWithin.const (fits_zero w)))
      · exact ExecWithin.branch_neg (by simp [h1])
          (ExecWithin.branch_neg (by simp [h2]) Cslib.Program.ExecWithin.skip)
    have hx₁f : ∀ i, i ≠ out → x₁.regs i = x.regs i := fun i hi => by
      dsimp only [x₁]
      split_ifs <;> simp [hi]
    have hx₁a : ∀ i ∈ as, x₁.regs i = x.regs i := fun i hi =>
      hx₁f i (fun h => hnot (h ▸ List.mem_append_left _ hi))
    have hx₁b : ∀ i ∈ bs, x₁.regs i = x.regs i := fun i hi =>
      hx₁f i (fun h => hnot (h ▸ List.mem_append_right _ hi))
    obtain ⟨y, hy, hyo, hyiff, hym, hyf⟩ := ih bs (by simpa using hlen) hnot x₁
      (fun i hi => hx₁a i hi ▸ ha i (List.mem_cons_of_mem a hi))
      (fun i hi => hx₁b i hi ▸ hb i (List.mem_cons_of_mem b hi))
      (by
        dsimp only [x₁]
        split_ifs <;> simp [ho])
    refine ⟨y, (hstep.seq hy).mono (by simp; omega), hyo, ?_, ?_,
      fun i hi => (hyf i hi).trans (hx₁f i hi)⟩
    · rw [hyiff, value_congr hx₁a, value_congr hx₁b, value_cons, value_cons]
      have step_lt {a' b' hi₁ hi₂ : ℕ} (ha' : a' < radix w) (hlt : hi₁ < hi₂) :
          a' + radix w * hi₁ < b' + radix w * hi₂ := by
        nlinarith
      dsimp only [x₁]
      rcases lt_trichotomy (value (radix w) x as) (value (radix w) x bs) with hlt | heq | hgt
      · have hlt_val := step_lt (b' := x.regs b) ha0 hlt
        split_ifs <;> simp [hlt, hlt_val]
      · rw [heq]
        split_ifs with h1 h2
        · simp [h1]
        · simp
          omega
        · simp [show x.regs a = x.regs b by omega]
      · have hgt_val := step_lt (b' := x.regs a) hb0 hgt
        split_ifs <;> simp [hgt.not_gt, hgt.ne', hgt_val.not_gt, hgt_val.ne']
    · dsimp only [x₁] at hym
      split_ifs at hym <;> exact hym

/-- Strict less-than comparison of two equal-length digit slices into `out`. -/
@[expose] def cmpLtCode (as bs : List (Fin (r + 4))) (out : Fin (r + 4)) :
    Code .exact (r + 4) :=
  .seq (.op (.const out 0)) (ltAux out as bs)

/-- Execute `cmpLtCode` with exact `<` equivalence and register preservation. -/
theorem exec_cmpLtCode {w : ℕ} (as bs : List (Fin (r + 4)))
    (out : Fin (r + 4)) (hlen : as.length = bs.length) (hdis : out ∉ as ++ bs)
    (x : Data (r + 4)) (ha : Bounded (radix w) x as) (hb : Bounded (radix w) x bs) :
    ∃ y, ExecWithin w (cmpLtCode as bs out) x y (4 * as.length + 1) ∧
      y.regs out ≤ 1 ∧ (y.regs out = 1 ↔ value (radix w) x as < value (radix w) x bs) ∧
      y.mem = x.mem ∧ ∀ i, i ≠ out → y.regs i = x.regs i := by
  have hxa : ∀ i ∈ as, (x.set out 0).regs i = x.regs i := fun i hi => by
    have : i ≠ out := fun h => hdis (h ▸ List.mem_append_left _ hi)
    simp [this]
  have hxb : ∀ i ∈ bs, (x.set out 0).regs i = x.regs i := fun i hi => by
    have : i ≠ out := fun h => hdis (h ▸ List.mem_append_right _ hi)
    simp [this]
  obtain ⟨y, hy, hyo, hyiff, hym, hyf⟩ := exec_ltAux out as bs hlen hdis (x.set out 0)
    (fun i hi => hxa i hi ▸ ha i hi) (fun i hi => hxb i hi ▸ hb i hi) (by simp)
  rw [value_congr hxa, value_congr hxb] at hyiff
  refine ⟨y, ((ExecWithin.const (fits_zero w)).seq hy).mono (by omega), hyo,
    by simpa using hyiff, hym, fun i hi => (hyf i hi).trans (by simp [hi])⟩


/-! ### Bitwise -/

/-- Apply exact bitwise binary operation `f` limb-by-limb across `as`, `bs`, and `ds`. -/
@[expose] def bitwiseAux (f : BinOp) :
    List (Fin (r + 4)) → List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | a :: as, b :: bs, d :: ds => .seq (.op (.exactBin f d a b)) (bitwiseAux f as bs ds)
  | _, _, _ => .skip

private theorem isRegOnly_bitwiseAux (f : BinOp) (as bs ds : List (Fin (r + 4))) :
    IsRegOnlyCode (bitwiseAux f as bs ds) := by
  induction as generalizing bs ds with
  | nil => trivial
  | cons _ _ ih =>
    cases bs <;> cases ds <;> first | trivial | exact ⟨trivial, ih _ _⟩

private theorem evalExact_of_supported {f : BinOp} (hf : Bitwise.Supported f) (a b : ℕ) :
    f.evalExact a b = some (f.eval a b) := by
  rcases hf with rfl | rfl | rfl <;> rfl

private theorem exec_bitwiseAux {w : ℕ} {f : BinOp} (hf : Bitwise.Supported f)
    (as bs ds : List (Fin (r + 4))) (hab : as.length = ds.length) (hbb : bs.length = ds.length)
    (hnd : ds.Nodup) (hdis : List.Disjoint ds (as ++ bs))
    (x : Data (r + 4)) (ha : Bounded (radix w) x as) (hb : Bounded (radix w) x bs) :
    ∃ y, ExecWithin w (bitwiseAux f as bs ds) x y ds.length ∧
      Bounded (radix w) y ds ∧
      value (radix w) y ds = f.eval (value (radix w) x as) (value (radix w) x bs) ∧
      y.mem = x.mem ∧ ∀ i ∉ ds, y.regs i = x.regs i := by
  induction ds generalizing as bs x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hab
    obtain rfl := List.eq_nil_of_length_eq_zero hbb
    rcases hf with rfl | rfl | rfl <;>
      exact ⟨x, Cslib.Program.ExecWithin.skip, by simp, by simp [BinOp.eval], rfl, fun _ _ => rfl⟩
  | cons d ds ih =>
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_length_eq_add_one hab
    obtain ⟨b, bs, rfl⟩ := List.exists_cons_of_length_eq_add_one hbb
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hlt := Bitwise.eval_lt hf (ha a List.mem_cons_self) (hb b List.mem_cons_self)
    have hfit : Fits w (f.eval (x.regs a) (x.regs b)) :=
      hlt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.div_le_self w 2))
    let z := x.set d (f.eval (x.regs a) (x.regs b))
    have hz : ExecWithin w (.op (.exactBin f d a b)) x z 1 :=
      ExecWithin.op (by
        rw [Op.eval_exactBin, evalExact_of_supported hf]
        exact Data.put_of_fits hfit)
    have hza : ∀ i ∈ as, z.regs i = x.regs i := fun i hi => by
      have : i ≠ d := by
        rintro rfl
        exact hdis List.mem_cons_self (by grind)
      grind
    have hzb : ∀ i ∈ bs, z.regs i = x.regs i := fun i hi => by
      have : i ≠ d := by
        rintro rfl
        exact hdis List.mem_cons_self (by grind)
      grind
    obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := ih as bs (by simpa using hab) (by simpa using hbb)
      hnd' (fun i hi hj => hdis (List.mem_cons_of_mem d hi) (by grind)) z
      (fun i hi => hza i hi ▸ ha i (by grind)) (fun i hi => hzb i hi ▸ hb i (by grind))
    have hyd : y.regs d = f.eval (x.regs a) (x.regs b) := (hyf d hdnot).trans (by grind)
    refine ⟨y, (hz.seq hy).mono (by simp; omega), (bounded_cons ..).mpr ⟨hyd ▸ hlt, hyb⟩, ?_, hym,
      fun i hi => (hyf i (by grind)).trans (by grind)⟩
    rw [value_cons, value_cons, value_cons, hyd, hyv, value_congr hza, value_congr hzb]
    exact (Bitwise.eval_cons hf (ha a List.mem_cons_self) (hb b List.mem_cons_self) _ _).symm


/-! ### Zero test and order comparisons -/

/-- `d`-limb input slice of `isZeroCode d` (preserved). -/
abbrev isZeroIn (d : ℕ) : List (Fin (d + 5)) :=
  Schoolbook.registers (r := d + 1) 0 d (by omega)

/-- Output indicator register (`1` iff value is `0`) of `isZeroCode d`. -/
abbrev isZeroOut (d : ℕ) : Fin (d + 5) := ⟨4 + d, by omega⟩

/-- Uniform `d`-limb zero test returning `1` when the encoded value is zero and `0` otherwise. -/
@[expose] def isZeroCode (d : ℕ) : Code .exact (d + 5) :=
  .seq (.seq (.op (.const zero 0)) (.op (.const (isZeroOut d) 1)))
    (eqAux (isZeroOut d) (isZeroIn d) (List.replicate d zero))

/-- `isZeroCode d` uses only register instructions. -/
theorem isZeroCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (isZeroCode d) :=
  ⟨⟨trivial, trivial⟩, isRegOnly_eqAux _ _ _⟩

/-- Execute `isZeroCode d` in at most `3 * d + 2` exact instructions for any `1 ≤ w`. -/
theorem isZeroCode_exec {w : ℕ} (hw : 1 ≤ w) (d : ℕ) (x : Data (d + 5)) :
    ∃ y, ExecWithin w (isZeroCode d) x y (3 * d + 2) ∧
      y.regs (isZeroOut d) ≤ 1 ∧
      (y.regs (isZeroOut d) = 1 ↔ value (radix w) x (isZeroIn d) = 0) ∧
      y.mem = x.mem ∧ ∀ i ∈ isZeroIn d, y.regs i = x.regs i := by
  let z := (x.set zero 0).set (isZeroOut d) 1
  have hz : ExecWithin (B := .exact) w
      (.seq (.op (.const zero 0)) (.op (.const (isZeroOut d) 1))) x z 2 :=
    (ExecWithin.const (fits_zero w)).seq (ExecWithin.const (fits_one (by omega)))
  have hzd : ∀ i ∈ isZeroIn d, z.regs i = x.regs i := fun _ _ => by grind
  obtain ⟨y, hy, hyo, hyiff, hym, hyf⟩ := exec_eqAux (w := w) (isZeroOut d) (isZeroIn d)
    (List.replicate d zero) (by simp) (by simp; grind) z (by grind)
  refine ⟨y, (hz.seq hy).mono (by simp; omega), hyo, ?_, hym,
    fun i hi => (hyf i (by grind)).trans (hzd i hi)⟩
  rw [hyiff, List.map_congr_left hzd, List.map_replicate, show z.regs zero = 0 by grind,
    List.eq_replicate_iff, value_eq_zero_iff (radix_pos w)]
  simp [show z.regs (isZeroOut d) = 1 by grind]

/-- First `d`-limb operand of `eqCode d` and `ltCode d` (preserved). -/
abbrev cmpLeft (d : ℕ) : List (Fin (2 * d + 5)) :=
  Schoolbook.registers (r := 2 * d + 1) 0 d (by omega)

/-- Second `d`-limb operand of `eqCode d` and `ltCode d` (preserved). -/
abbrev cmpRight (d : ℕ) : List (Fin (2 * d + 5)) :=
  Schoolbook.registers (r := 2 * d + 1) d d (by omega)

/-- Output indicator register (`0` or `1`) of `eqCode d` and `ltCode d`. -/
abbrev cmpOut (d : ℕ) : Fin (2 * d + 5) := ⟨4 + 2 * d, by omega⟩

/-- Uniform `d`-limb equality comparison returning `1` when values agree and `0` otherwise. -/
@[expose] def eqCode (d : ℕ) : Code .exact (2 * d + 5) :=
  .seq (.op (.const (cmpOut d) 1)) (eqAux (cmpOut d) (cmpLeft d) (cmpRight d))

/-- `eqCode d` uses only register instructions. -/
theorem eqCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (eqCode d) :=
  ⟨trivial, isRegOnly_eqAux _ _ _⟩

/-- Execute `eqCode d` in at most `3 * d + 1` exact instructions for any `1 ≤ w`. -/
theorem eqCode_exec {w : ℕ} (hw : 1 ≤ w) (d : ℕ) (x : Data (2 * d + 5))
    (ha : Bounded (radix w) x (cmpLeft d)) (hb : Bounded (radix w) x (cmpRight d)) :
    ∃ y, ExecWithin w (eqCode d) x y (3 * d + 1) ∧
      y.regs (cmpOut d) ≤ 1 ∧
      (y.regs (cmpOut d) = 1 ↔ value (radix w) x (cmpLeft d) = value (radix w) x (cmpRight d)) ∧
      y.mem = x.mem ∧ ∀ i ∈ cmpLeft d ++ cmpRight d, y.regs i = x.regs i := by
  have hzd : ∀ i ∈ cmpLeft d ++ cmpRight d, (x.set (cmpOut d) 1).regs i = x.regs i :=
    fun _ _ => by grind
  obtain ⟨y, hy, hyo, hyiff, hym, hyf⟩ := exec_eqAux (w := w) (cmpOut d) (cmpLeft d) (cmpRight d)
    (by simp) (by grind) (x.set (cmpOut d) 1) (by grind)
  refine ⟨y, ((ExecWithin.const (fits_one (by omega))).seq hy).mono (by simp; omega),
    hyo, ?_, hym, fun i hi => (hyf i (by grind)).trans (hzd i hi)⟩
  rw [hyiff, List.map_congr_left fun i hi => hzd i (by grind),
    List.map_congr_left fun i hi => hzd i (by grind)]
  simp only [show (x.set (cmpOut d) 1).regs (cmpOut d) = 1 by grind, true_and]
  constructor
  · intro h
    simp [value, h]
  · intro h
    rcases eq_or_lt_of_le hw with rfl | hw2
    · refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
      have h1 := ha _ (List.getElem_mem (by simpa using hi1))
      have h2 := hb _ (List.getElem_mem (by simpa using hi2))
      have h1z : x.regs _ = 0 := Nat.lt_one_iff.mp h1
      have h2z : x.regs _ = 0 := Nat.lt_one_iff.mp h2
      simp only [List.getElem_map]
      rw [h1z, h2z]
    · exact Nat.ofDigits_inj_of_len_eq (one_lt_radix hw2) (by simp)
        (List.forall_mem_map.mpr ha) (List.forall_mem_map.mpr hb) h

/-- Uniform `d`-limb strict less-than comparison returning `1` iff `value a < value b`. -/
@[expose] def ltCode (d : ℕ) : Code .exact (2 * d + 5) :=
  cmpLtCode (cmpLeft d) (cmpRight d) (cmpOut d)

/-- `ltCode d` uses only register instructions. -/
theorem ltCode_isRegOnlyCode (d : ℕ) : IsRegOnlyCode (ltCode d) :=
  ⟨trivial, isRegOnly_ltAux _ _ _⟩

/-- Execute `ltCode d` in at most `4 * d + 1` exact instructions for any word width `w`. -/
theorem ltCode_exec {w : ℕ} (d : ℕ) (x : Data (2 * d + 5))
    (ha : Bounded (radix w) x (cmpLeft d)) (hb : Bounded (radix w) x (cmpRight d)) :
    ∃ y, ExecWithin w (ltCode d) x y (4 * d + 1) ∧
      y.regs (cmpOut d) ≤ 1 ∧
      (y.regs (cmpOut d) = 1 ↔ value (radix w) x (cmpLeft d) < value (radix w) x (cmpRight d)) ∧
      y.mem = x.mem ∧ ∀ i ∈ cmpLeft d ++ cmpRight d, y.regs i = x.regs i := by
  obtain ⟨y, hy, hyo, hyiff, hym, hyf⟩ := exec_cmpLtCode (cmpLeft d) (cmpRight d) (cmpOut d)
    (by simp) (by grind) x ha hb
  exact ⟨y, by simpa [ltCode] using hy, hyo, hyiff, hym, fun i hi => hyf i (by grind)⟩


/-! ### Limbwise bitwise operations (`3 * d + 4` registers) -/

/-- First `d`-limb operand of `bitwiseCode f d` (preserved). -/
abbrev bitwiseLeft (d : ℕ) : List (Fin (3 * d + 4)) :=
  Schoolbook.registers (r := 3 * d) 0 d (by omega)

/-- Second `d`-limb operand of `bitwiseCode f d` (preserved). -/
abbrev bitwiseRight (d : ℕ) : List (Fin (3 * d + 4)) :=
  Schoolbook.registers (r := 3 * d) d d (by omega)

/-- `d`-limb output slice of `bitwiseCode f d`. -/
abbrev bitwiseOut (d : ℕ) : List (Fin (3 * d + 4)) :=
  Schoolbook.registers (r := 3 * d) (2 * d) d (by omega)

/-- Uniform `d`-limb bitwise operation (`and`, `or`, or `xor`) over `Basis.exact`. -/
@[expose] def bitwiseCode (f : BinOp) (d : ℕ) : Code .exact (3 * d + 4) :=
  bitwiseAux f (bitwiseLeft d) (bitwiseRight d) (bitwiseOut d)

/-- `bitwiseCode f d` uses only register instructions. -/
theorem bitwiseCode_isRegOnlyCode (f : BinOp) (d : ℕ) : IsRegOnlyCode (bitwiseCode f d) :=
  isRegOnly_bitwiseAux f _ _ _

/-- Execute `bitwiseCode f d` in at most `d` exact instructions for any `Bitwise.Supported f`. -/
theorem bitwiseCode_exec {w : ℕ} {f : BinOp} (hf : Bitwise.Supported f) (d : ℕ)
    (x : Data (3 * d + 4)) (ha : Bounded (radix w) x (bitwiseLeft d))
    (hb : Bounded (radix w) x (bitwiseRight d)) :
    ∃ y, ExecWithin w (bitwiseCode f d) x y d ∧
      Bounded (radix w) y (bitwiseOut d) ∧
      value (radix w) y (bitwiseOut d) =
        f.eval (value (radix w) x (bitwiseLeft d)) (value (radix w) x (bitwiseRight d)) ∧
      y.mem = x.mem ∧ ∀ i ∈ bitwiseLeft d ++ bitwiseRight d, y.regs i = x.regs i := by
  obtain ⟨y, hy, hyb, hyv, hym, hyf⟩ := exec_bitwiseAux (w := w) hf (bitwiseLeft d) (bitwiseRight d)
    (bitwiseOut d) (by simp) (by simp) (by simp) (List.disjoint_left.mpr fun _ _ _ => by grind)
    x ha hb
  exact ⟨y, by simpa [bitwiseCode] using hy, hyb, hyv, hym, fun i hi => hyf i (by grind)⟩


end CmpBitwise

end Cslib.WordRAM.Multiword.Exact
