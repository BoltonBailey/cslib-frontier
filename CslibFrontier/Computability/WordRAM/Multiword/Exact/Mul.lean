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
# Runtime-width exact multiword schoolbook multiplication

Uniform, register-only `Code .exact` routines for scalar-by-multiword multiplication
(`mulScalarCode`) and full `m`-by-`n`-limb schoolbook multiplication (`mulCode`).

## Main definitions

* `Cslib.WordRAM.Multiword.Exact.mulAddCell`, `mulAddRow`, `mulScalarCode`, `mulRows`:
  exact-basis multiply-add building blocks shared with normalized long division.
* `Cslib.WordRAM.Multiword.Exact.mulCode`: uniform `m`-by-`n`-limb multiplication reusing
  `Schoolbook.leftRegs`, `Schoolbook.rightRegs`, and `Schoolbook.outputRegs`.

## Main results

* `isRegOnly_mulScalarCode`, `exec_mulScalarCode`, `mulCode_isRegOnlyCode`, `mulCode_exec`.
-/

public section

namespace Cslib.WordRAM.Multiword.Exact

open Workspace
open scoped Schoolbook

section Mul

variable {r : ℕ}

/-! ### Multiply-add row and schoolbook rows -/

/-- Single-limb exact multiply-add cell with carry propagation. -/
@[expose] def mulAddCell (a b dst : Fin (r + 4)) : Code .exact (r + 4) := ram_exact[
  total ← a * b;
  total ← total + dst;
  total ← total + carry;
  dst ← total % base;
  carry ← total / base ]

private theorem exec_mulAddCell {w : ℕ} (x : Data (r + 4)) (a b dst : Fin (r + 4))
    (hd : IsDigit dst) (hbase : x.regs base = radix w)
    (ha : x.regs a < radix w) (hb : x.regs b < radix w)
    (hx : x.regs dst < radix w) (hc : x.regs carry < radix w) :
    ∃ y, ExecWithin w (mulAddCell a b dst) x y 5 ∧
      y.regs dst < radix w ∧ y.regs carry < radix w ∧
      y.regs dst + radix w * y.regs carry = x.regs a * x.regs b + x.regs dst + x.regs carry ∧
      Frame x y [dst] := by
  obtain ⟨hdt, hdc, hdb, _⟩ := digit_ne hd
  have hβ : 0 < radix w := Nat.two_pow_pos _
  have hs := limb_update_fits ha hb hx hc
  have h1 : Fits w (x.regs a * x.regs b) := hs.of_le (by omega)
  have h2 : Fits w (x.regs a * x.regs b + x.regs dst) := hs.of_le (by omega)
  wram_exec [mulAddCell, hbase, hs, h1, h2]
  refine ⟨?_, ?_, ?_, rfl, fun i hi _ _ => ?_⟩
  · wram_simp
    exact Nat.mod_lt _ hβ
  · wram_simp
    exact (Nat.div_lt_iff_lt_mul hβ).mpr
      (by simpa only [pow_two] using limb_update_lt_sq ha hb hx hc)
  · wram_simp
    exact Nat.mod_add_div _ _
  · simp only [List.mem_singleton] at hi
    wram_simp

/-- Unrolled multiply-add row adding `a * bs` into accumulator `ds`. -/
@[expose] def mulAddRow (a : Fin (r + 4)) :
    List (Fin (r + 4)) → List (Fin (r + 4)) → Code .exact (r + 4)
  | b :: bs, d :: ds => .seq (mulAddCell a b d) (mulAddRow a bs ds)
  | _, _ => .skip

/-- `mulAddRow` uses only register instructions. -/
theorem isRegOnly_mulAddRow (a : Fin (r + 4)) (bs ds : List (Fin (r + 4))) :
    IsRegOnlyCode (mulAddRow a bs ds) := by
  induction bs generalizing ds with
  | nil => trivial
  | cons _ _ ih =>
    cases ds with
    | nil => trivial
    | cons _ ds =>
      exact ⟨by simp [mulAddCell, IsRegOnlyCode, IsRegOnlyOp, Op.exactBin], ih ds⟩

/-- Execute `mulAddRow` with exact multiply-accumulate identity and framing. -/
theorem exec_mulAddRow {w : ℕ} (a : Fin (r + 4)) (bs ds : List (Fin (r + 4)))
    (hlen : bs.length = ds.length) (ha_d : IsDigit a) (hbs : ∀ b ∈ bs, IsDigit b)
    (hds : ∀ d ∈ ds, IsDigit d) (hnd : ds.Nodup) (ha_not : a ∉ ds)
    (hdis : List.Disjoint ds bs) (x : Data (r + 4)) (hbase : x.regs base = radix w)
    (ha : x.regs a < radix w) (hb : Bounded (radix w) x bs)
    (hd : Bounded (radix w) x ds) (hc : x.regs carry < radix w) :
    ∃ y, ExecWithin w (mulAddRow a bs ds) x y (5 * ds.length) ∧
      Bounded (radix w) y ds ∧ y.regs carry < radix w ∧
      value (radix w) y ds + radix w ^ ds.length * y.regs carry =
        x.regs a * value (radix w) x bs + value (radix w) x ds + x.regs carry ∧
      Frame x y ds := by
  induction bs generalizing ds x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen.symm
    exact ⟨x, Cslib.Program.ExecWithin.skip, by simp, hc, by simp, Frame.refl x []⟩
  | cons b bs ih =>
    obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_length_eq_add_one hlen.symm
    obtain ⟨hdnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hd0 : IsDigit d := hds d List.mem_cons_self
    have hds' : ∀ i ∈ ds, IsDigit i := fun i hi => hds i (by grind)
    obtain ⟨z, hz, hzd, hzc, hzeq, hzf⟩ := exec_mulAddCell x a b d hd0 hbase ha
      (hb b List.mem_cons_self) (hd d List.mem_cons_self) hc
    have hza : z.regs a = x.regs a := by grind
    have hzb : ∀ i ∈ bs, z.regs i = x.regs i := fun i hi => by
      have : i ≠ d := by
        rintro rfl
        exact hdis List.mem_cons_self (by grind)
      have : IsDigit i := hbs i (by grind)
      grind
    obtain ⟨y, hy, hyd, hyc, hyeq, hyf⟩ := ih ds (by simpa using hlen)
      (fun i hi => hbs i (by grind)) hds' hnd' (by grind)
      (fun i hi hj => hdis (List.mem_cons_of_mem d hi) (List.mem_cons_of_mem b hj)) z (by grind)
      (hza ▸ ha) (fun i hi => hzb i hi ▸ hb i (by grind))
      (fun i hi => by
        have := hds' i hi
        have : i ≠ d := by grind
        grind) hzc
    obtain ⟨hyd0, hvalds, hyb, hyframe⟩ := hzf.cons_step hyf hd0 hds' hdnot hzd hyd
    rw [hza, value_congr hzb, hvalds] at hyeq
    refine ⟨y, (hz.seq hy).mono (by simp; omega), hyb, hyc, ?_, hyframe⟩
    rw [value_cons, value_cons, value_cons, hyd0, List.length_cons, pow_succ]
    linarith [congrArg (radix w * ·) hyeq]

/-- Compute `dst = s * src` into a destination one limb wider than `src`. -/
@[expose] def mulScalarCode (s : Fin (r + 4)) (src dstLo : List (Fin (r + 4)))
    (dstHi : Fin (r + 4)) : Code .exact (r + 4) :=
  .seq (clearCode dstLo)
    (.seq (.op (.const carry 0))
      (.seq (mulAddRow s src dstLo) (.op (.copy dstHi carry))))

/-- `mulScalarCode` uses only register instructions. -/
theorem isRegOnly_mulScalarCode (s : Fin (r + 4)) (src dstLo : List (Fin (r + 4)))
    (dstHi : Fin (r + 4)) : IsRegOnlyCode (mulScalarCode s src dstLo dstHi) :=
  ⟨isRegOnly_clearCode _, trivial, isRegOnly_mulAddRow _ _ _, trivial⟩

/-- Execute `mulScalarCode` computing `s * value src` into `dstLo ++ [dstHi]`. -/
theorem exec_mulScalarCode {w : ℕ} (s : Fin (r + 4)) (src dstLo : List (Fin (r + 4)))
    (dstHi : Fin (r + 4)) (hlen : src.length = dstLo.length) (hs_d : IsDigit s)
    (hsrc_d : ∀ i ∈ src, IsDigit i) (hdst_d : ∀ i ∈ dstLo ++ [dstHi], IsDigit i)
    (hnd : (dstLo ++ [dstHi]).Nodup) (hs_not : s ∉ dstLo ++ [dstHi])
    (hdis : List.Disjoint (dstLo ++ [dstHi]) src)
    (x : Data (r + 4)) (hbase : x.regs base = radix w)
    (hs : x.regs s < radix w) (hsrc : Bounded (radix w) x src) :
    ∃ y, ExecWithin w (mulScalarCode s src dstLo dstHi) x y (6 * dstLo.length + 2) ∧
      Bounded (radix w) y (dstLo ++ [dstHi]) ∧
      value (radix w) y (dstLo ++ [dstHi]) = x.regs s * value (radix w) x src ∧
      Frame x y (dstLo ++ [dstHi]) := by
  have hnd' := List.nodup_append.mp hnd
  have hlo_d : ∀ i ∈ dstLo, IsDigit i := fun i hi => hdst_d i (by grind)
  have hhi_not : dstHi ∉ dstLo := fun hi => hnd'.2.2 dstHi hi dstHi List.mem_cons_self rfl
  obtain ⟨u, hu, hu0, hum, huf⟩ := exec_clearCode (w := w) dstLo x
  have hfu : Frame x u dstLo := ⟨hum, fun i hi _ _ => huf i hi⟩
  have hdis_lo : List.Disjoint dstLo src := fun i hi hj => hdis (List.mem_append_left _ hi) hj
  have hbase_u : (u.set carry 0).regs base = radix w :=
    (show (u.set carry 0).regs base = u.regs base by grind).trans
      ((hfu.base_regs hlo_d).trans hbase)
  have hus : (u.set carry 0).regs s = x.regs s :=
    (show (u.set carry 0).regs s = u.regs s by grind).trans (hfu.digit_regs hs_d (by grind))
  have husrc : ∀ i ∈ src, (u.set carry 0).regs i = x.regs i := fun i hi => by
    have := hsrc_d i hi
    exact (show (u.set carry 0).regs i = u.regs i by grind).trans
      (huf i fun hm => hdis_lo hm hi)
  have hulo : ∀ i ∈ dstLo, (u.set carry 0).regs i = 0 := fun i hi => by
    have := hlo_d i hi
    exact (show (u.set carry 0).regs i = u.regs i by grind).trans (hu0 i hi)
  obtain ⟨z, hz, hzb, hzc, hzeq, hzf⟩ := exec_mulAddRow (w := w) s src dstLo hlen
    hs_d hsrc_d hlo_d hnd'.1 (by grind) hdis_lo (u.set carry 0) hbase_u
    (hus ▸ hs) (fun i hi => husrc i hi ▸ hsrc i hi)
    (bounded_zero_of_forall (radix_pos w) hulo) (radix_pos w)
  let y := z.set dstHi (z.regs carry)
  have hfy : Frame z y [dstHi] := frame_set_mem z _
  have hframe : Frame x y (dstLo ++ [dstHi]) :=
    frame_trans (frame_mono (frame_trans hfu (frame_trans (frame_set_carry u 0 dstLo) hzf))
      (List.subset_append_left _ _)) (frame_mono hfy (List.subset_append_right _ _))
  have hlo_val : value (radix w) y dstLo = value (radix w) z dstLo :=
    value_congr fun i hi => by
      have : i ≠ dstHi := by grind
      grind
  refine ⟨y, (hu.seq ((ExecWithin.const (fits_zero w)).seq
      (hz.seq ExecWithin.copy))).mono (by omega),
    (bounded_append ..).mpr ⟨fun i hi => by
      have : i ≠ dstHi := by grind
      have := hzb i hi
      grind, (bounded_cons ..).mpr ⟨by grind, bounded_nil _ _⟩⟩, ?_, hframe⟩
  rw [value_append, value_singleton, hlo_val, show y.regs dstHi = z.regs carry by grind, hzeq,
    value_congr husrc, value_eq_zero_of_forall hulo, hus,
    show (u.set carry 0).regs carry = 0 by grind]
  simp

/-- Unrolled schoolbook multiplication rows over exact-basis instructions. -/
@[expose] def mulRows :
    List (Fin (r + 4)) → List (Fin (r + 4)) → List (Fin (r + 4)) → List (Fin (r + 4)) →
      Code .exact (r + 4)
  | a :: as, bs, d :: ds', hi :: os =>
    .seq (.op (.const carry 0))
      (.seq (mulAddRow a bs (d :: ds'))
        (.seq (.op (.copy hi carry))
          (mulRows as bs (ds' ++ [hi]) os)))
  | _, _, _, _ => .skip

private theorem isRegOnly_mulRows (as bs ds os : List (Fin (r + 4))) :
    IsRegOnlyCode (mulRows as bs ds os) := by
  induction as generalizing ds os with
  | nil => trivial
  | cons _ _ ih =>
    cases ds with
    | nil => trivial
    | cons _ _ =>
      cases os with
      | nil => trivial
      | cons _ _ => exact ⟨trivial, isRegOnly_mulAddRow _ _ _, trivial, ih _ _⟩

private theorem exec_mulRows {w : ℕ} (as bs ds os : List (Fin (r + 4)))
    (hbs_ne : bs ≠ []) (hlen : bs.length = ds.length) (hos : os.length = as.length)
    (has : ∀ i ∈ as, IsDigit i) (hbs : ∀ i ∈ bs, IsDigit i)
    (hout : ∀ i ∈ ds ++ os, IsDigit i) (hnd : (ds ++ os).Nodup)
    (hdis : List.Disjoint (ds ++ os) (as ++ bs))
    (x : Data (r + 4)) (hbase : x.regs base = radix w)
    (ha : Bounded (radix w) x as) (hb : Bounded (radix w) x bs) (hd : Bounded (radix w) x ds) :
    ∃ y, ExecWithin w (mulRows as bs ds os) x y (as.length * (5 * bs.length + 2)) ∧
      Bounded (radix w) y (ds ++ os) ∧
      value (radix w) y (ds ++ os) =
        value (radix w) x ds + value (radix w) x as * value (radix w) x bs ∧
      Frame x y (ds ++ os) := by
  induction as generalizing ds os x with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero hos
    refine ⟨x, ?_, by simpa using hd, by simp, Frame.refl x _⟩
    dsimp only [mulRows]
    exact Cslib.Program.ExecWithin.skip
  | cons a as ih =>
    obtain ⟨d₀, ds', rfl⟩ := List.exists_cons_of_ne_nil (l := ds) fun h =>
      hbs_ne (List.eq_nil_of_length_eq_zero (by
        rw [hlen, h]
        rfl))
    obtain ⟨hi, os, rfl⟩ := List.exists_cons_of_length_eq_add_one hos
    set ds := d₀ :: ds'
    have hnd' := List.nodup_append.mp hnd
    have hds_d : ∀ i ∈ ds, IsDigit i := fun i hm => hout i (List.mem_append_left _ hm)
    have hhi_not : hi ∉ ds := fun hm => hnd'.2.2 hi hm hi List.mem_cons_self rfl
    have hdis_hi : ∀ i ∈ ds, i ∉ [hi] := fun i hm hme => hhi_not (List.mem_singleton.mp hme ▸ hm)
    have hreassoc : (ds' ++ [hi]) ++ os = ds' ++ hi :: os := by simp
    have hnd_tail := List.nodup_cons.mp (show (d₀ :: (ds' ++ hi :: os)).Nodup from hnd)
    have hx₀ : Frame x (x.set carry 0) [] := frame_set_carry x 0 []
    refine WP.exists_execWithin ?_
    wram_exec [mulRows]
    wram_call (exec_mulAddRow (w := w) a bs ds hlen (has a List.mem_cons_self) hbs hds_d hnd'.1
      (fun hm => hdis (List.mem_append_left _ hm) List.mem_cons_self)
      (fun i hm hmb => hdis (List.mem_append_left _ hm) (List.mem_append_right _ hmb)) _
      (by wram_simp [hbase])
      (hx₀.digit_regs (has a List.mem_cons_self) (by simp) ▸ ha a List.mem_cons_self)
      (hx₀.bounded_of_digits hbs (by simp) hb) (hx₀.bounded_of_digits hds_d (by simp) hd)
      (Nat.two_pow_pos _)) with z ⟨hzb, hzc, hzeq, hzf⟩
    wram_exec
    refine WP.name fun u hux => ?_
    have hfz : Frame z u [hi] := hux ▸ frame_set_mem z _
    have hfxu : Frame x u (ds ++ [hi]) :=
      frame_trans (frame_mono (frame_trans (frame_mono hx₀ (by simp)) hzf) (by simp))
        (frame_mono hfz (by simp))
    have hu_in : ∀ i ∈ as ++ bs, u.regs i = x.regs i := fun i hm =>
      hfxu.digit_regs ((List.mem_append.mp hm).elim (fun h => has i (by simp [h])) (hbs i))
        fun hmo => hdis (by simp only [ds, List.mem_append, List.mem_cons] at hmo ⊢; tauto)
          ((List.mem_append.mp hm).elim (fun h => List.mem_append_left _ (List.mem_cons_of_mem a h))
            (List.mem_append_right _))
    have hu_b : Bounded (radix w) u (ds ++ [hi]) := fun i hm =>
      (List.mem_append.mp hm).elim (hfz.bounded_of_digits hds_d hdis_hi hzb i) fun h => by
        rw [List.mem_singleton.mp h, hux]
        wram_simp [hzc]
    have hu_v : value (radix w) u (ds ++ [hi]) =
        value (radix w) x ds + x.regs a * value (radix w) x bs := by
      rw [value_append, value_singleton, hfz.value_eq_of_digits hds_d hdis_hi, hux]
      wram_simp [hzeq, hx₀.digit_regs (has a List.mem_cons_self) (by simp),
        hx₀.value_eq_of_digits hbs (by simp), hx₀.value_eq_of_digits hds_d (by simp)]
      ring
    wram_call (ih (ds' ++ [hi]) os (by simpa [ds] using hlen) (by simpa using hos)
      (fun i hm => has i (by simp [hm]))
      (fun i hm => hout i (List.mem_cons_of_mem d₀ (show i ∈ ds' ++ hi :: os by rwa [← hreassoc])))
      (hreassoc ▸ hnd_tail.2)
      (fun i hm hmi => hdis (List.mem_cons_of_mem d₀ (show i ∈ ds' ++ hi :: os by rwa [← hreassoc]))
        (by simp only [List.mem_append, List.mem_cons] at hmi ⊢; tauto)) u
      ((hfxu.base_regs fun i hm => hout i (by
        simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto)).trans hbase)
      (fun i hm => hu_in i (List.mem_append_left _ hm) ▸ ha i (by simp [hm]))
      (fun i hm => hu_in i (List.mem_append_right _ hm) ▸ hb i hm)
      (fun i hm => hu_b i (List.mem_cons_of_mem d₀ hm))) with y ⟨hyb, hyv, hyf⟩
    have hyd0 : y.regs d₀ = u.regs d₀ :=
      hyf.digit_regs (hout d₀ List.mem_cons_self) (hreassoc ▸ hnd_tail.1)
    rw [hreassoc] at hyb hyv hyf
    rw [value_congr fun i hm => hu_in i (List.mem_append_left _ hm),
      value_congr fun i hm => hu_in i (List.mem_append_right _ hm)] at hyv
    refine ⟨Nat.le_of_eq (by simp only [List.length_cons, ds, hlen]; ring),
      fun i hm => (List.mem_cons.mp hm).elim
        (fun h => h ▸ hyd0 ▸ hu_b d₀ List.mem_cons_self) (hyb i),
      ?_, frame_trans (frame_mono hfxu fun i hm => by
          simp only [List.mem_append, List.mem_cons] at hm ⊢; tauto)
        (frame_mono hyf fun i hm => List.mem_cons_of_mem d₀ hm)⟩
    have hu_split : u.regs d₀ + radix w * value (radix w) u (ds' ++ [hi]) =
        x.regs d₀ + radix w * value (radix w) x ds' + x.regs a * value (radix w) x bs := by
      simpa [ds, value_cons] using hu_v
    change y.regs d₀ + radix w * value (radix w) y (ds' ++ hi :: os) = _
    rw [hyd0, hyv, value_cons, value_cons]
    ring_nf at hu_split ⊢
    linarith


/-! ### Schoolbook multiplication (`2 * (m + n) + 4` registers) -/

/-- Uniform runtime-width schoolbook multiplication reusing `Schoolbook.leftRegs`,
`Schoolbook.rightRegs`, and `Schoolbook.outputRegs`. -/
@[expose] def mulCode (m n : ℕ) : Code .exact (2 * (m + n) + 4) :=
  if n = 0 then
    clearCode (Schoolbook.outputRegs m n)
  else
    .seq setupCode
      (.seq (clearCode (Schoolbook.lowRegs m n))
        (mulRows (Schoolbook.leftRegs m n) (Schoolbook.rightRegs m n)
          (Schoolbook.lowRegs m n) (Schoolbook.highRegs m n)))

/-- `mulCode m n` uses only register instructions. -/
theorem mulCode_isRegOnlyCode (m n : ℕ) : IsRegOnlyCode (mulCode m n) := by
  unfold mulCode
  split_ifs
  · exact isRegOnly_clearCode _
  · exact ⟨isRegOnly_setupCode, isRegOnly_clearCode _, isRegOnly_mulRows _ _ _ _⟩

/-- Execute `m`-by-`n`-limb schoolbook multiplication in at most `m * (5 * n + 2) + n + 5` exact
instructions for any `2 ≤ w`. -/
theorem mulCode_exec {w : ℕ} (hw : 2 ≤ w) (m n : ℕ) (x : Data (2 * (m + n) + 4))
    (ha : Bounded (radix w) x (Schoolbook.leftRegs m n))
    (hb : Bounded (radix w) x (Schoolbook.rightRegs m n)) :
    ∃ y, ExecWithin w (mulCode m n) x y (m * (5 * n + 2) + n + 5) ∧
      Bounded (radix w) y (Schoolbook.outputRegs m n) ∧
      value (radix w) y (Schoolbook.outputRegs m n) =
        value (radix w) x (Schoolbook.leftRegs m n) * value (radix w) x (Schoolbook.rightRegs m n) ∧
      y.mem = x.mem ∧ ∀ i ∈ Schoolbook.leftRegs m n ++ Schoolbook.rightRegs m n,
        y.regs i = x.regs i := by
  unfold mulCode
  split_ifs with hn0
  · subst hn0
    obtain ⟨y, hy, hy0, hym, hyf⟩ := exec_clearCode (w := w) (Schoolbook.outputRegs m 0) x
    refine ⟨y, hy.mono (by simp; omega), bounded_zero_of_forall (radix_pos w) hy0, ?_,
      hym, fun i hi => hyf i (by grind)⟩
    rw [value_eq_zero_of_forall hy0]
    simp [Schoolbook.rightRegs, Schoolbook.registers]
  refine WP.exists_execWithin ?_
  wram_call (exec_setupCode hw x) with u ⟨hub, _, _, hum, huf⟩
  wram_call (exec_clearCode (w := w) (Schoolbook.lowRegs m n) u) with z ⟨hz0, hzm, hzf⟩
  have hzin : ∀ i ∈ Schoolbook.leftRegs m n ++ Schoolbook.rightRegs m n, z.regs i = x.regs i :=
    fun i hi => (hzf i (by grind)).trans (huf i (by grind))
  wram_call (exec_mulRows (w := w) (Schoolbook.leftRegs m n) (Schoolbook.rightRegs m n)
    (Schoolbook.lowRegs m n) (Schoolbook.highRegs m n)
    (by simp [Schoolbook.rightRegs, Schoolbook.registers, hn0]) (by simp) (by simp)
    (fun _ _ => by grind) (fun _ _ => by grind) (fun _ _ => by grind)
    (by simp [Schoolbook.outputRegs]) (List.disjoint_left.mpr fun _ _ _ => by grind) z
    ((hzf base (by grind)).trans hub)
    (fun i hi => hzin i (by grind) ▸ ha i hi) (fun i hi => hzin i (by grind) ▸ hb i hi)
    (bounded_zero_of_forall (radix_pos w) hz0)) with y ⟨hyb, hyv, hyf⟩
  simp only [Schoolbook.lowRegs_append_highRegs] at hyb hyv hyf
  rw [value_eq_zero_of_forall hz0, zero_add,
    value_congr fun i hi => hzin i (by grind), value_congr fun i hi => hzin i (by grind)] at hyv
  exact ⟨by simp, hyb, hyv, by grind,
    fun i hi => (hyf.digit_regs (by grind) (by grind)).trans (hzin i hi)⟩


end Mul

end Cslib.WordRAM.Multiword.Exact
