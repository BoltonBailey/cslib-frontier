/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Compile.MultiBase
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Linarith

/-!
# Multi-limb Word-RAM word-size operation and code compiler (`w₁ ≤ C * w₂`)

Operation compiler (`compileOpMulti`) and structured code compiler (`compileCodeMultiWithRand`,
`compileCodeMulti`) simulating `w₁`-bit Word-RAM operations in `3 * C` half-word limbs at runtime
width `w₂ ≥ 2`.

## Main definitions

* `Cslib.WordRAM.WordSize.compileOpMulti`, `compileCodeMultiWithRand`, `compileCodeMulti`.

## Main results

* `compileOpMulti_load_storeFree`, `compileOpMulti_execBounded`,
  `compileCodeMultiWithRand_execBounded`, `compileCodeMulti_execBounded`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_cons value_congr value_eq_zero_of_forall
  one_lt_radix radix_sq_le radix_fits)
open Cslib.WordRAM.Multiword.Workspace (total carry base zero IsDigit digit_ne)
open Cslib.WordRAM.Multiword.Schoolbook (registers registers_bounds nodup_registers outputRegs)
open Cslib.WordRAM.Multiword.Exact

attribute [local wram_arith] divModSteps

private def clearLogical (r d : ℕ) (dst : Fin r) : Code .exact (multiRegs r d) :=
  (multiLimbList r d dst).foldr (fun reg acc => .seq (.op (.const reg 0)) acc) .skip

private theorem clearLogical_exec {r d base S w₁ w₂ L : ℕ} {src : Data r}
    {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) (dst : Fin r) :
    ∃ y, ExecBounded w₂ L (clearLogical r d dst) x y d ∧
      MultiRel r d base S w₁ w₂ (src.set dst 0) y ∧ y.mem = x.mem := by
  have go (l : List (Fin (multiRegs r d))) (hnd : l.Nodup) (x₀ : Data (multiRegs r d)) :
      ∃ y, ExecBounded (B := .exact) w₂ L
          (l.foldr (fun reg acc => Code.seq (.op (.const reg 0)) acc) .skip) x₀ y l.length ∧
        (∀ a ∈ l, y.regs a = 0) ∧ y.mem = x₀.mem ∧ ∀ a ∉ l, y.regs a = x₀.regs a := by
    induction l generalizing x₀ with
    | nil => exact ⟨x₀, ExecBoundedExact.skip.within, by simp, rfl, fun _ _ => rfl⟩
    | cons a l ih =>
      obtain ⟨hanot, hnd'⟩ := List.nodup_cons.mp hnd
      obtain ⟨y, hy, hy0, hym, hyf⟩ := ih hnd' (x₀.set a 0)
      exact ⟨y, ((ExecBounded.const (fits_zero w₂)).seq hy).mono (by simp [Nat.add_comm]),
        fun b hb => (List.mem_cons.mp hb).elim (fun h => h ▸ (hyf a hanot).trans (by simp)) (hy0 b),
        hym, fun b hb => (hyf b (List.not_mem_of_not_mem_cons hb)).trans
          (by simp [List.ne_of_not_mem_cons hb])⟩
  obtain ⟨y, hy, hy0, hym, hyf⟩ := go (multiLimbList r d dst)
    (List.nodup_ofFn_ofInjective (multiLimb_injective r d dst)) x
  exact ⟨y, by simpa [clearLogical, List.length_ofFn] using hy,
    multiRel_update_limb hrel dst (fits_zero w₁) (hy.bounded hrel.tgt_bounded) hym
      (fun a ha => hyf a fun hm => by
        obtain ⟨l, hl⟩ := List.mem_ofFn.mp hm
        exact ha l hl)
      (fun a ha => hy0 a ha ▸ Nat.two_pow_pos _) (Multiword.value_eq_zero_of_forall hy0), hym⟩

private def compileDivModMulti (isExact isMod : Bool) {r d : ℕ} (dst i j : Fin r) :
    Code .exact (multiRegs r d) :=
  let outOff := if isMod then 4 + 3 * d else 4 + 2 * d
  let doDiv := runBinaryLimb (r := r) (d := d) (m := divModRegs d d) (by grind) outOff (by grind)
    (divModCode d d) dst i j
  let onZero := if isMod then
      .seq (copyToScratch r d i 4 (by omega)) (copyFromScratch r d 4 (by omega) dst)
    else clearLogical r d dst
  if isExact then doDiv
  else
    .seq (copyToScratch r d j 4 (by omega)) <|
    .seq ((isZeroCode d).rename (scratchEmbed r d (d + 5) (by omega))) <|
    .seq (.op (.const (multiOneReg r d) 1)) <|
    .branch (.eq (multiScratch r d ⟨4 + d, by grind⟩) (multiOneReg r d)) onZero doDiv

private def compileShiftMulti (isLeft : Bool) {r d : ℕ} (dst i j : Fin r) :
    Code .exact (multiRegs r d) :=
  let shiftExec := if isLeft then
      (shiftLeftCode d).rename (scratchEmbed r d (2 * d + 6) (by omega))
    else
      (shiftRightCode d).rename (scratchEmbed r d (2 * d + 5) (by omega))
  .seq (copyToScratch r d j 9 (by omega)) <|
  .seq (.op (.copy (multiScratch r d ⟨4, by grind⟩) (multiWidthReg r d))) <|
  .seq ((assembleSatCode d).rename (scratchEmbed r d (d + 9) (by omega))) <|
  .seq (.op (.copy (multiScratch r d ⟨4 + 2 * d + 6, by grind⟩)
    (multiScratch r d ⟨5, by grind⟩))) <|
  .seq (copyToScratch r d i 4 (by omega)) <|
  .seq (.op (.copy (multiScratch r d ⟨4 + d, by grind⟩)
    (multiScratch r d ⟨4 + 2 * d + 6, by grind⟩))) <|
  .seq shiftExec <|
  copyFromScratch r d (4 + d + 1) (by omega) dst

private def compileBinMulti (isExact : Bool) {r d : ℕ} (f : BinOp) (dst i j : Fin r) :
    Code .exact (multiRegs r d) :=
  match f with
  | .add => runBinaryLimb (by omega) (4 + 2 * d) (by omega) (addCode d) dst i j
  | .sub => runBinaryLimb (by omega) (4 + 2 * d) (by omega)
      (if isExact then subCode d else truncSubCode d) dst i j
  | .mul => runBinaryLimb (by omega) (4 + 2 * d) (by omega) (mulCode d d) dst i j
  | .div => compileDivModMulti isExact false dst i j
  | .mod => compileDivModMulti isExact true dst i j
  | .and | .or | .xor => runBinaryLimb (by omega) (4 + 2 * d) (by omega) (bitwiseCode f d) dst i j
  | .shiftLeft => compileShiftMulti true dst i j
  | .shiftRight => compileShiftMulti false dst i j

private def compileStandardOpMulti (isExact : Bool) {r d : ℕ} :
    (f : StandardOp) → Fin r → (Fin f.arity → Fin r) → Code .exact (multiRegs r d)
  | .bin f, dst, args => compileBinMulti isExact f dst (args (0 : Fin 2)) (args (1 : Fin 2))
  | .width, dst, _ =>
    .seq (.op (.copy (multiScratch r d ⟨4, by grind⟩) (multiWidthReg r d))) <|
    .seq ((splitWordCode d).rename (scratchEmbed r d (d + 5) (by omega))) <|
    copyFromScratch r d 5 (by omega) dst

private def setupAddrMulti (r d : ℕ) (a : Fin r) : Code .exact (multiRegs r d) :=
  .seq (copyToScratch r d a 9 (by omega)) <|
  .seq ((assembleLimbsCode d).rename (scratchEmbed r d (d + 9) (by omega))) <|
  .seq (.op (.copy (multiScratch r d ⟨1, by grind⟩) (multiScratch r d ⟨5, by grind⟩))) <|
  .seq (.op (.copy (multiScratch r d ⟨0, by grind⟩) (multiBaseReg r d))) <|
  .op (.copy (multiScratch r d ⟨10, by grind⟩) (multiWidthReg r d))

/-- Compile one source data instruction onto the multi-limb layout (`d = 3 * C` digits per logical
register). -/
def compileOpMulti (isExact : Bool) (C : ℕ) {r : ℕ} :
    Op (wordBasis isExact) r → Code .exact (multiRegs r (3 * C)) :=
  let d := 3 * C
  fun
  | .const dst v =>
    .seq ((loadConstCode d v).rename (scratchEmbed r d (d + 5) (by omega))) <|
    copyFromScratch r d 5 (by omega) dst
  | .copy dst s =>
    .seq (copyToScratch r d s 4 (by omega)) (copyFromScratch r d 4 (by omega) dst)
  | .alu f dst args =>
    match isExact, f, args with
    | true, f, args => compileStandardOpMulti true f dst args
    | false, f, args => compileStandardOpMulti false f dst args
  | .load dst a =>
    .seq (setupAddrMulti r d a) <|
    .seq ((readWordLimbsCode d).rename (scratchEmbed r d (14 + d) (by omega))) <|
    copyFromScratch r d 14 (by omega) dst
  | .store a s =>
    .seq (setupAddrMulti r d a) <|
    .seq (copyToScratch r d s 14 (by omega)) <|
    (writeWordLimbsCode d).rename (scratchEmbed r d (14 + d) (by omega))

private theorem storeFree_of_isRegOnlyCode {B : Basis} {m : ℕ} {c : Code B m}
    (h : IsRegOnlyCode c) : c.StoreFree := by
  induction c with
  | op o => cases o <;> trivial
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | loop _ _ ih | loopUntil _ _ ih => exact ih h
  | skip => trivial
  | rand _ _ => exact h.elim

/-- Compiling a source `load` via `compileOpMulti` emits no `store` instruction and therefore lifts
onto read-only address-space ports. -/
theorem compileOpMulti_load_storeFree (isExact : Bool) (C : ℕ) {r : ℕ} (dst a : Fin r) :
    (compileOpMulti isExact C (.load dst a)).StoreFree :=
  ⟨⟨storeFree_of_isRegOnlyCode (copyToScratch_isRegOnlyCode r (3 * C) a 9 (by omega)),
    (storeFree_of_isRegOnlyCode (assembleLimbsCode_isRegOnlyCode (3 * C))).rename,
    trivial, trivial, trivial⟩,
   (readWordLimbsCode_storeFree (3 * C)).rename,
   storeFree_of_isRegOnlyCode (copyFromScratch_isRegOnlyCode r (3 * C) 14 (by omega) dst)⟩

private theorem copyWidthScratch_exec {r d base S w₁ w₂ L : ℕ} {src : Data r}
    {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) :
    let s4 := multiScratch r d ⟨4, by wram_omega⟩
    let u := x.set s4 w₁
    ExecBounded (B := .exact) w₂ L (.op (.copy s4 (multiWidthReg r d))) x u 1 ∧
      MultiRel r d base S w₁ w₂ src u ∧ Fits w₂ w₁ := by
  have hw := hrel.width_eq ▸ hrel.tgt_bounded.1 (multiWidthReg r d)
  exact ⟨copyEq (w := w₂) (L := L) hrel.width_eq, multiRel_set_scratch hrel ⟨4, by wram_omega⟩ hw,
    hw⟩

private theorem finishScratchLimbs_exec {r d base S w₁ w₂ L m outOff T v : ℕ}
    (hm : m ≤ 7 * d + 14) (hout : outOff + d ≤ m) {sub : Code .exact m} (hreg : IsRegOnlyCode sub)
    (dst : Fin r) {src : Data r} {u : Data (multiRegs r d)} {z : Data m}
    (hru : MultiRel r d base S w₁ w₂ src u) (hv : Fits w₁ v)
    (hz : ExecWithin w₂ sub (u.comap (scratchEmbed r d m hm)) z T)
    (hzb : Bounded (radix w₂) z (List.ofFn fun k : Fin d => ⟨outOff + k.val, by omega⟩))
    (hzval : value (radix w₂) z (List.ofFn fun k : Fin d => ⟨outOff + k.val, by omega⟩) = v)
    (hzm : z.mem = u.mem) :
    ∃ y, ExecBounded w₂ L (.seq (sub.rename (scratchEmbed r d m hm))
        (copyFromScratch r d outOff (by omega) dst)) u y (T + (d + 1)) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = u.mem := by
  obtain ⟨h₁, hr₁⟩ := execScratchRegOnly (L := L) hm hreg hru hz hzm
  have hext := extend_slice_map hm hout z u
  obtain ⟨y, h₂, hr₂, hm₂⟩ := copyFromScratch_exec (L := L) (by omega) hr₁ dst hv
    (bounded_of_map_eq hext hzb) ((value_of_map_eq hext).trans hzval)
  exact ⟨y, h₁.seq h₂, hr₂, hm₂.trans hzm⟩

private structure CopyScratchPost {r d base S w₁ w₂ L off : ℕ}
    (h : off + d ≤ 7 * d + 14) (src : Data r) (x : Data (multiRegs r d)) (i : Fin r)
    (y : Data (multiRegs r d)) : Prop where
  exec : ExecBounded w₂ L (copyToScratch r d i off h) x y (d + 1)
  rel : MultiRel r d base S w₁ w₂ src y
  mem : y.mem = x.mem
  map : (List.ofFn (scratchSlice r d off d h)).map y.regs = (multiLimbList r d i).map x.regs
  frame : ∀ j : Fin (multiRegs r d), j.val < r * d + 4 + off ∨ r * d + 4 + off + d ≤ j.val →
    y.regs j = x.regs j

private theorem copyToScratch_rel_spec {r d base S w₁ w₂ L off : ℕ}
    (h : off + d ≤ 7 * d + 14) {src : Data r} {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) (i : Fin r) :
    ∃ y, CopyScratchPost (base := base) (S := S) (w₁ := w₁) (w₂ := w₂) (L := L) h src x i y :=
  let ⟨y, hy, hr, hrest⟩ := copyToScratch_rel_exec (L := L) h hrel i
  let ⟨hm, hmap, hfr⟩ := hrest
  ⟨y, hy, hr, hm, hmap, hfr⟩

private theorem compileShiftMulti_execBounded {r d base S w₁ w₂ L : ℕ}
    (hw₂ : 2 ≤ w₂) (hcap : w₁ ≤ d * (w₂ / 2)) (isLeft : Bool) (dst i j : Fin r)
    {src : Data r} {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) {v : ℕ}
    (hev : (if isLeft then src.regs i <<< src.regs j else src.regs i >>> src.regs j) = v)
    (hv : Fits w₁ v) :
    ∃ y, ExecBounded w₂ L (compileShiftMulti isLeft dst i j) x y (20 * d + 34) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
  have hcap2 := two_pow_le_radix_pow hcap
  obtain ⟨x₁, hp₁⟩ := copyToScratch_rel_spec (L := L) (by omega : 9 + d ≤ _) hrel j
  obtain ⟨h₂, hr₂, hw₁fit⟩ := copyWidthScratch_exec (L := L) hp₁.rel
  set x₂ := x₁.set (multiScratch r d ⟨4, by grind⟩) w₁
  let hmA : d + 9 ≤ 7 * d + 14 := by omega
  have hmapA := (comap_slice_map hmA (show 9 + d ≤ d + 9 by omega) x₂).trans
    ((List.map_congr_left fun k hk => by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hk
      grind).trans hp₁.map)
  obtain ⟨za, hza, _, _, hrestA⟩ := assembleSatCode_exec hw₂
    (x₂.comap (scratchEmbed r d _ hmA)) (by grind)
    (bounded_of_map_eq hmapA (hrel.limbs_bounded j))
  obtain ⟨hza_out, hzam, _⟩ := hrestA
  obtain ⟨h₃, hr₃⟩ := execScratchRegOnly (L := L) hmA (assembleSatCode_isRegOnlyCode d) hr₂ hza hzam
  set s := min (src.regs j) w₁
  have hval_j : value (radix w₂) (x₂.comap (scratchEmbed r d _ hmA)) (assembleIn d) = src.regs j :=
    (value_of_map_eq hmapA).trans (hrel.reg_eq j)
  let saveSlot := multiScratch r d ⟨4 + 2 * d + 6, by grind⟩
  let x₄ := (za.extend (scratchEmbed r d _ hmA) x₂).set saveSlot s
  have hsfit : Fits w₂ s := hw₁fit.of_le (Nat.min_le_right _ _)
  have h₄ := copyEq (w := w₂) (L := L) (d := saveSlot)
    (by grind : (za.extend (scratchEmbed r d _ hmA) x₂).regs (multiScratch r d ⟨5, by grind⟩) = s)
  have hr₄ := multiRel_set_scratch hr₃ ⟨4 + 2 * d + 6, by grind⟩ hsfit
  obtain ⟨x₅, hp₅⟩ := copyToScratch_rel_spec (L := L) (by omega : 4 + d ≤ _) hr₄ i
  let x₆ := x₅.set (multiScratch r d ⟨4 + d, by grind⟩) s
  have h₆ := copyEq (w := w₂) (L := L) (d := multiScratch r d ⟨4 + d, by grind⟩)
    ((hp₅.frame saveSlot (.inr (by grind))).trans (by grind) : x₅.regs saveSlot = s)
  have hr₆ := multiRel_set_scratch hp₅.rel ⟨4 + d, by grind⟩ hsfit
  have hmapI (m : ℕ) (hm : m ≤ 7 * d + 14) (hi : 4 + d ≤ m) :
      (List.ofFn fun k : Fin d => (⟨4 + k.val, by omega⟩ : Fin m)).map
        (x₆.comap (scratchEmbed r d m hm)).regs = (multiLimbList r d i).map x₄.regs :=
    (comap_slice_map hm hi x₆).trans ((List.map_congr_left fun k hk => by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hk
      grind).trans hp₅.map)
  have hfin {m T} (hm : m ≤ 7 * d + 14) (hout : 4 + d + 1 + d ≤ m) {sub : Code .exact m}
      (hreg : IsRegOnlyCode sub) {zs : Data m} (hzs : ExecWithin w₂ sub (x₆.comap _) zs T)
      (hzb : Bounded (radix w₂) zs (List.ofFn fun k : Fin d => ⟨4 + d + 1 + k.val, by omega⟩))
      (hzv : value (radix w₂) zs (List.ofFn fun k : Fin d => ⟨4 + d + 1 + k.val, by omega⟩) = v)
      (hzm : zs.mem = x₆.mem) (hT : T ≤ 8 * d + 19) :=
    let ⟨y, hy, hry, hym⟩ :=
      finishScratchLimbs_exec (L := L) hm hout hreg dst hr₆ hv hzs hzb hzv hzm
    Exists.intro y (And.intro
      ((hp₁.exec.seq <| h₂.seq <| h₃.seq <| h₄.seq <| hp₅.exec.seq <| h₆.seq hy).mono
        (show _ ≤ 20 * d + 34 by omega))
      (And.intro hry (hym.trans (hp₅.mem.trans (hzam.trans hp₁.mem)))))
  cases isLeft
  · simp only [Bool.false_eq_true, ↓reduceIte] at hev
    let hmR : 2 * d + 5 ≤ 7 * d + 14 := by omega
    have hmi := hmapI _ hmR (by omega)
    obtain ⟨zs, hzs, hzsb, hzsval, hrestS⟩ := shiftRightCode_exec hw₂ d
      (x₆.comap (scratchEmbed r d _ hmR)) (bounded_of_map_eq hmi (hr₄.limbs_bounded i))
      (by simpa [scratchEmbed, x₆, multiScratch] using hsfit)
    exact hfin hmR (by omega) (shiftRightCode_isRegOnlyCode d) hzs hzsb (hzsval.trans <| by
      rw [show value (radix w₂) _ (shrIn d) = src.regs i from
          (value_of_map_eq hmi).trans (hr₄.reg_eq i),
        show (x₆.comap _).regs (shrAmt d) = s by simp [x₆, shrAmt], ← hev,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      dsimp only [s]
      rcases le_or_gt (src.regs j) w₁ with hle | hgt
      · rw [Nat.min_eq_left hle]
      · rw [Nat.min_eq_right hgt.le, Nat.div_eq_of_lt (hrel.src_regs_lt i),
          Nat.div_eq_of_lt ((hrel.src_regs_lt i).trans (Nat.pow_lt_pow_right Nat.one_lt_two hgt))])
      hrestS.1 (by omega)
  · simp only [↓reduceIte] at hev
    let hmL : 2 * d + 6 ≤ 7 * d + 14 := by omega
    have hmi := hmapI _ hmL (by omega)
    obtain ⟨zs, hzs, hzsb, _, hrestS⟩ := shiftLeftCode_exec hw₂ d
      (x₆.comap (scratchEmbed r d _ hmL)) (bounded_of_map_eq hmi (hr₄.limbs_bounded i))
      (by simpa [scratchEmbed, x₆, multiScratch] using hsfit)
    obtain ⟨hzo, hzsval, hzsm, _⟩ := hrestS
    have hsh_eq : src.regs i <<< s = v := by
      rw [← hev, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      dsimp only [s]
      rcases Nat.eq_zero_or_pos (src.regs i) with hi0 | hipos
      · simp [hi0]
      · rw [Nat.min_eq_left (hv.lt_of_pow_le (hev ▸ Nat.shiftLeft_eq _ _ ▸
          Nat.le_mul_of_pos_left _ hipos)).le]
    have hvi : value (radix w₂) (x₆.comap (scratchEmbed r d _ hmL)) (shlIn d) = src.regs i :=
      (value_of_map_eq hmi).trans (hr₄.reg_eq i)
    exact hfin hmL (by omega) (shiftLeftCode_isRegOnlyCode d) hzs hzsb
      ((hzsval (hzo.mpr (by
        simpa [hvi, x₆, scratchEmbed, multiScratch, hsh_eq] using lt_of_lt_of_le hv hcap2))).trans
        (by simpa [hvi, x₆, shlAmt] using hsh_eq)) hzsm (by omega)

private theorem divModSteps_ge (d : ℕ) :
    d * (5 * d + 2) + d + 5 ≤ divModSteps d d + 16 * d + 26 := by
  dsimp only [divModSteps]
  nlinarith

private theorem compileDivModMulti_execBounded {r d base S w₁ w₂ L : ℕ}
    (hw₂ : 2 ≤ w₂) (isExact isMod : Bool) (dst i j : Fin r)
    {src : Data r} {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) {v : ℕ}
    (hev : evalWordBin isExact (if isMod then .mod else .div) (src.regs i) (src.regs j) = some v)
    (hv : Fits w₁ v) :
    ∃ y, ExecBounded w₂ L (compileDivModMulti isExact isMod dst i j) x y
        (divModSteps d d + 7 * d + 9) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
  let outOff := if isMod then 4 + 3 * d else 4 + 2 * d
  have hdiv {z : Data (multiRegs r d)} (hrz : MultiRel r d base S w₁ w₂ src z)
      (hpos : 0 < src.regs j)
      (hveq : (if isMod then src.regs i % src.regs j else src.regs i / src.regs j) = v) :
      ∃ y, ExecBounded w₂ L (runBinaryLimb (by grind) outOff (by grind) (divModCode d d) dst i j)
          z y (divModSteps d d + 3 * d + 3) ∧
        MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = z.mem := by
    refine runBinaryLimb_exec (by grind) (by grind) (by grind) (divModCode_isRegOnlyCode d d)
      dst i j hrz hv fun u ha hb hva hvb => ?_
    obtain ⟨q, hq, hqb, hrb, hrest⟩ := divModCode_exec hw₂ d d u ha hb (hvb ▸ hpos)
    obtain ⟨hqv, hrv, hqm, _⟩ := hrest
    let outRegs : List (Fin (divModRegs d d)) :=
      List.ofFn fun k : Fin d => ⟨outOff + k.val, by grind⟩
    have hreg {regs : List (Fin (divModRegs d d))} (h : regs = outRegs)
        (hb' : Bounded (radix w₂) q regs) (hv' : value (radix w₂) q regs =
          if isMod then value (radix w₂) u (divModDividend d d) %
              value (radix w₂) u (divModDivisor d d)
          else value (radix w₂) u (divModDividend d d) /
              value (radix w₂) u (divModDivisor d d)) :
        ∃ q', ExecWithin w₂ (divModCode d d) u q' (divModSteps d d) ∧
          Bounded (radix w₂) q' outRegs ∧ value (radix w₂) q' outRegs = v ∧ q'.mem = u.mem :=
      ⟨q, hq, h ▸ hb', h ▸ hv'.trans (by
        rw [show value (radix w₂) u (divModDividend d d) = src.regs i from hva,
          show value (radix w₂) u (divModDivisor d d) = src.regs j from hvb]
        exact hveq), hqm⟩
    cases isMod
    · exact hreg (List.ext_getElem (by simp [outRegs, divModQuot, registers]) fun _ _ _ =>
        Fin.ext (by grind [registers])) hqb hqv
    · exact hreg (List.ext_getElem (by simp [outRegs, divModRem, registers]) fun _ _ _ =>
        Fin.ext (by grind [registers])) hrb hrv
  cases isExact
  · simp only [evalWordBin, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hev
    obtain ⟨x₁, hp₁⟩ := copyToScratch_rel_spec (L := L) (by omega : 4 + d ≤ _) hrel j
    let hmZ : d + 5 ≤ 7 * d + 14 := by omega
    have hmz := (comap_slice_map hmZ (show 4 + d ≤ d + 5 by omega) x₁).trans hp₁.map
    obtain ⟨zz, hzz, _, hziff, hrestZ⟩ := isZeroCode_exec (Nat.le_of_succ_le hw₂) d
      (x₁.comap (scratchEmbed r d _ hmZ))
    obtain ⟨h₂, hr₂⟩ :=
      execScratchRegOnly (L := L) hmZ (isZeroCode_isRegOnlyCode d) hp₁.rel hzz hrestZ.1
    let x₃ := (zz.extend (scratchEmbed r d _ hmZ) x₁).set (multiOneReg r d) 1
    have h₃ : ExecBounded (B := .exact) w₂ L (.op (.const (multiOneReg r d) 1)) _ x₃ 1 :=
      ExecBounded.const (by fits)
    have hr₃ := multiRel_set_of_ge hr₂ (j := multiOneReg r d) (v := 1) (by grind) (by fits)
    have hflag : x₃.regs (multiScratch r d ⟨4 + d, by grind⟩) = 1 ↔ src.regs j = 0 := by
      rw [show x₃.regs (multiScratch r d ⟨4 + d, by grind⟩) = zz.regs (isZeroOut d) by grind,
        hziff, show isZeroIn d = List.ofFn fun k : Fin d => ⟨4 + k.val, by omega⟩ from rfl,
        (value_of_map_eq hmz).trans (hrel.reg_eq j)]
    have hx3_1 : x₃.regs (multiOneReg r d) = 1 := by simp [x₃]
    by_cases hj0 : src.regs j = 0
    · have hcond : Cond.Holds (.eq (multiScratch r d ⟨4 + d, by wram_omega⟩) (multiOneReg r d))
          x₃ := by simp [Cond.Holds, hx3_1, hflag.mpr hj0]
      cases isMod
      · obtain ⟨y, hy, hry, hym⟩ := clearLogical_exec (L := L) hr₃ dst
        exact ⟨y, (hp₁.exec.seq <| h₂.seq <| h₃.seq <| .branch_pos hcond hy).mono (by omega),
          (by simpa [hj0] using hev.symm : v = 0) ▸ hry, hym.trans (hrestZ.1.trans hp₁.mem)⟩
      · obtain ⟨u, hpu⟩ := copyToScratch_rel_spec (L := L) (by omega : 4 + d ≤ _) hr₃ i
        obtain ⟨y, hy, hry, hym⟩ := copyFromScratch_exec (L := L) (by omega : 4 + d ≤ _) hpu.rel dst
          hv (bounded_of_map_eq hpu.map (hr₃.limbs_bounded i))
          (((value_of_map_eq hpu.map).trans (hr₃.reg_eq i)).trans (by simpa [hj0] using hev))
        exact ⟨y, (hp₁.exec.seq <| h₂.seq <| h₃.seq <| .branch_pos hcond (hpu.exec.seq hy)).mono
            (by omega), hry, hym.trans (hpu.mem.trans (hrestZ.1.trans hp₁.mem))⟩
    · obtain ⟨y, hy, hry, hym⟩ :=
        hdiv hr₃ (Nat.pos_of_ne_zero hj0) (by cases isMod <;> simpa using hev)
      exact ⟨y, (hp₁.exec.seq <| h₂.seq <| h₃.seq <| .branch_neg
          (by simp [Cond.Holds, hx3_1, mt hflag.mp hj0]) hy).mono (by omega),
        hry, hym.trans (hrestZ.1.trans hp₁.mem)⟩
  · cases isMod <;>
    · simp only [evalWordBin, ↓reduceIte, Bool.false_eq_true, BinOp.evalExact,
        Option.ite_none_left_eq_some, Option.some.injEq] at hev
      obtain ⟨y, hy, hry, hym⟩ := hdiv hrel (Nat.pos_of_ne_zero hev.1) (by simpa using hev.2)
      exact ⟨y, hy.mono (by omega), hry, hym⟩

private theorem compileBinMulti_execBounded {r d base S w₁ w₂ L : ℕ}
    (hw₂ : 2 ≤ w₂) (hcap : w₁ ≤ d * (w₂ / 2)) (isExact : Bool) (f : BinOp) (dst i j : Fin r)
    {src : Data r} {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) {v : ℕ}
    (hev : evalWordBin isExact f (src.regs i) (src.regs j) = some v) (hv : Fits w₁ v) :
    ∃ y, ExecBounded w₂ L (compileBinMulti isExact f dst i j) x y (divModSteps d d + 19 * d + 29) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
  have hcap2 := two_pow_le_radix_pow hcap
  have hdm := divModSteps_ge d
  have hB {c : Code .exact _} {T P y} (h : T ≤ divModSteps d d + 19 * d + 29)
      (t : ExecBounded w₂ L c x y T ∧ P) :
      ExecBounded w₂ L c x y (divModSteps d d + 19 * d + 29) ∧ P := ⟨t.1.mono h, t.2⟩
  let sl {m} o (h : o + d ≤ m) := List.ofFn fun k : Fin d => (⟨o + k.val, by omega⟩ : Fin m)
  have hbin {m T} (hm : m ≤ 7 * d + 14) (hin : 4 + d + d ≤ m) (hout : 4 + 2 * d + d ≤ m)
      (lregs rregs : List (Fin m)) (hl : lregs = sl 4 (by omega) := by rfl)
      (hr : rregs = sl (4 + d) (by omega) := by rfl) (sub : Code .exact m)
      (hreg : IsRegOnlyCode sub)
      (hspec : ∀ u : Data m, Bounded (radix w₂) u lregs → Bounded (radix w₂) u rregs →
        value (radix w₂) u lregs = src.regs i → value (radix w₂) u rregs = src.regs j →
        ∃ z, ExecWithin w₂ sub u z T ∧ Bounded (radix w₂) z (sl (4 + 2 * d) hout) ∧
          value (radix w₂) z (sl (4 + 2 * d) hout) = v ∧ z.mem = u.mem)
      (hT : T + (3 * d + 3) ≤ divModSteps d d + 19 * d + 29) :=
    (runBinaryLimb_exec (L := L) (outOff := 4 + 2 * d) hm hin hout hreg dst i j hrel hv
      fun u ha hb hva hvb => hspec u (hl ▸ ha) (hr ▸ hb) (hl ▸ hva) (hr ▸ hvb)).imp fun _ => hB hT
  cases f with
  | add =>
    have hv' : src.regs i + src.regs j = v := by cases isExact <;> simpa [evalWordBin] using hev
    exact hbin (by omega) (by omega) (by omega) (binFlagLeft d) (binFlagRight d) rfl rfl _
      (addCode_isRegOnlyCode d) (fun u ha hb hva hvb => by
        obtain ⟨z, hz, hzb, _, hrest⟩ := addCode_exec hw₂ d u ha hb
        obtain ⟨heq, hzm, _⟩ := hrest
        rw [hva, hvb, hv'] at heq
        have hc0 := eq_zero_of_add_mul_lt (heq.symm ▸ lt_of_lt_of_le hv hcap2)
        rw [hc0, zero_mul, add_zero] at heq
        exact ⟨z, hz, hzb, heq, hzm⟩) (by omega)
  | sub =>
    cases isExact
    · have hv' : src.regs i - src.regs j = v := by simpa [evalWordBin] using hev
      exact hbin (by omega) (by omega) (by omega) (binFlagLeft d) (binFlagRight d) rfl rfl _
        (truncSubCode_isRegOnlyCode d) (fun u ha hb hva hvb => by
          obtain ⟨z, hz, hzb, _, hrest⟩ := truncSubCode_exec hw₂ d u ha hb
          obtain ⟨_, heq, hzm, _⟩ := hrest
          exact ⟨z, hz, hzb, by rwa [hva, hvb, hv'] at heq, hzm⟩) (by omega)
    · simp only [evalWordBin, ↓reduceIte, BinOp.evalExact, Option.ite_none_right_eq_some,
        Option.some.injEq] at hev
      exact hbin (by omega) (by omega) (by omega) (binFlagLeft d) (binFlagRight d) rfl rfl _
        (subCode_isRegOnlyCode d) (fun u ha hb hva hvb => by
          obtain ⟨z, hz, hzb, _, hrest⟩ := subCode_exec hw₂ d u ha hb
          obtain ⟨hiff, heq, hzm, _⟩ := hrest
          have hbit : z.regs (binFlagBit d) = 0 := hiff.mpr (hva.symm ▸ hvb.symm ▸ hev.1)
          rw [hva, hvb, hbit, zero_mul, add_zero] at heq
          exact ⟨z, hz, hzb, show value (radix w₂) z (binFlagOut d) = v by omega, hzm⟩) (by omega)
  | mul =>
    exact hbin (by omega) (by omega) (by omega) (Multiword.Schoolbook.leftRegs d d)
      (Multiword.Schoolbook.rightRegs d d) rfl rfl _ (mulCode_isRegOnlyCode d d)
      (fun u ha hb hva hvb => by
        have hv' : src.regs i * src.regs j = v := by cases isExact <;> simpa [evalWordBin] using hev
        obtain ⟨z, hz, hzb, heq, hrest⟩ := mulCode_exec hw₂ d d u ha hb
        have htake : (outputRegs d d).take d = sl (4 + 2 * d) (by omega) :=
          List.ext_getElem (by simp [sl, outputRegs, registers]) fun k hk _ => by
            grind [outputRegs, registers]
        have hsplit := htake ▸ (List.take_append_drop d (outputRegs d d)).symm
        rw [hsplit, value, List.map_append, Nat.ofDigits_append, List.length_map, List.length_ofFn,
          hva, hvb, hv'] at heq
        have hhi0 := eq_zero_of_add_mul_lt ((Nat.mul_comm (radix w₂ ^ d) _ ▸ heq).symm ▸
          lt_of_lt_of_le hv hcap2)
        rw [hhi0, mul_zero, add_zero] at heq
        exact ⟨z, hz, fun k hk => hzb k (hsplit ▸ List.mem_append_left _ hk), heq, hrest.1⟩)
      (by omega)
  | div | mod =>
    let f' m h := (compileDivModMulti_execBounded (L := L) hw₂ isExact m dst i j hrel h hv).imp
      fun _ => hB (by omega)
    first | exact f' false hev | exact f' true hev
  | and | or | xor =>
    have hbit op (hsup : Multiword.Bitwise.Supported op)
        (hev' : evalWordBin isExact op (src.regs i) (src.regs j) = some v) :=
      hbin (by omega) (by omega) (by omega) (bitwiseLeft d) (bitwiseRight d) rfl rfl
        (bitwiseCode op d) (bitwiseCode_isRegOnlyCode op d) (fun u ha hb hva hvb => by
          obtain ⟨z, hz, hzb, heq, hrest⟩ := bitwiseCode_exec hsup d u ha hb
          have hv' : op.eval (src.regs i) (src.regs j) = v := by
            rcases hsup with rfl | rfl | rfl <;> cases isExact <;>
              simpa [evalWordBin, BinOp.eval] using hev'
          exact ⟨z, hz, hzb, by rwa [hva, hvb, hv'] at heq, hrest.1⟩) (by omega)
    first | exact hbit .and (.inl rfl) hev | exact hbit .or (.inr (.inl rfl)) hev
          | exact hbit .xor (.inr (.inr rfl)) hev
  | shiftLeft | shiftRight =>
    have hsh b (hev' : (if b then src.regs i <<< src.regs j else src.regs i >>> src.regs j) = v) :=
      (compileShiftMulti_execBounded (L := L) hw₂ hcap b dst i j hrel hev' hv).imp
        fun _ => hB (by
          dsimp only [divModSteps] at hdm ⊢
          nlinarith)
    first
      | exact hsh true (by cases isExact <;> simpa [evalWordBin] using hev)
      | exact hsh false (by cases isExact <;> simpa [evalWordBin] using hev)

private structure SetupAddrPost {r d base S w₁ w₂ : ℕ} (a : Fin r) (src : Data r)
    (x u : Data (multiRegs r d)) : Prop where
  exec : ExecBounded w₂ (base + packedWords S w₁ w₂) (setupAddrMulti r d a) x u (10 * d + 19)
  rel : MultiRel r d base S w₁ w₂ src u
  mem : u.mem = x.mem
  r0 : u.regs (multiScratch r d ⟨0, by wram_omega⟩) = base
  r1 : u.regs (multiScratch r d ⟨1, by wram_omega⟩) = src.regs a
  r10 : u.regs (multiScratch r d ⟨10, by wram_omega⟩) = w₁

private theorem setupAddrMulti_exec {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂) (a : Fin r) {src : Data r}
    {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) (hidx : src.regs a < S) :
    ∃ u, SetupAddrPost (base := base) (S := S) (w₁ := w₁) (w₂ := w₂) a src x u := by
  let L := base + packedWords S w₁ w₂
  obtain ⟨x₁, hp₁⟩ := copyToScratch_rel_spec (L := L) (by omega : 9 + d ≤ _) hrel a
  let hmA : d + 9 ≤ 7 * d + 14 := by omega
  have hma := (comap_slice_map hmA (show 9 + d ≤ d + 9 by omega) x₁).trans hp₁.map
  obtain ⟨z, hz, _, _, hrestA⟩ := assembleLimbsCode_exec hw₂
    (x₁.comap (scratchEmbed r d _ hmA)) (bounded_of_map_eq hma (hrel.limbs_bounded a))
  obtain ⟨hzout, hzm, _⟩ := hrestA
  obtain ⟨h₂, hr₂⟩ :=
    execScratchRegOnly (L := L) hmA (assembleLimbsCode_isRegOnlyCode d) hp₁.rel hz hzm
  have ha_fit : Fits w₂ (src.regs a) := fits_idx_of_packed (by omega) (hrel.src_regs_lt a) hidx hfit
  have ha_le : src.regs a ≤ 2 ^ w₂ - 1 := Nat.le_sub_one_of_lt ha_fit
  have hval : (z.extend (scratchEmbed r d _ hmA) x₁).regs
      (multiScratch r d ⟨5, by grind⟩) = src.regs a := by
    have hv : value (radix w₂) (x₁.comap (scratchEmbed r d _ hmA)) (assembleIn d) = src.regs a :=
      (value_of_map_eq hma).trans (hrel.reg_eq a)
    grind [Nat.min_eq_left ha_le]
  let hr3a := multiRel_set_scratch hr₂ ⟨1, by grind⟩ ha_fit
  let hr3b := multiRel_set_scratch hr3a ⟨0, by grind⟩
    (hr3a.base_eq ▸ hr3a.tgt_bounded.1 (multiBaseReg r d))
  let hr3c := multiRel_set_scratch hr3b ⟨10, by grind⟩
    (hr3b.width_eq ▸ hr3b.tgt_bounded.1 (multiWidthReg r d))
  have h₃ := (copyEq (w := w₂) (L := L) (d := multiScratch r d ⟨1, by grind⟩) hval).seq <|
    (copyEq (w := w₂) (L := L) (d := multiScratch r d ⟨0, by grind⟩) hr3a.base_eq).seq <|
    copyEq (w := w₂) (L := L) (d := multiScratch r d ⟨10, by grind⟩) hr3b.width_eq
  exact ⟨_, (hp₁.exec.seq (h₂.seq h₃)).mono (by omega), hr3c, hzm.trans hp₁.mem,
    by grind, by grind, by grind⟩

/-- Every frontier-bounded source data instruction over `wordBasis isExact` is simulated by
`compileOpMulti` under the tight frontier `base + packedWords S w₁ w₂` whenever `2 ≤ w₂` and
`w₁ ≤ C * w₂`, preserving all memory strictly below `base`. -/
theorem compileOpMulti_execBounded {isExact : Bool} {C r base S w₁ w₂ maxBits : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {o : Op (wordBasis isExact) r} (hbits : maxConstBits (.op o) ≤ maxBits)
    {src src' : Data r} {tgt : Data (multiRegs r (3 * C))}
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src tgt) (hb : o.BoundedAccess S src)
    (he : o.eval w₁ src = some src') :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileOpMulti isExact C o) tgt y
        (multiStepFactor C maxBits) ∧
      MultiRel r (3 * C) base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
  let d := 3 * C
  let L := base + packedWords S w₁ w₂
  have hcap : w₁ ≤ d * (w₂ / 2) := width_le_three_mul_half hw₂ hC
  have hcap2 := two_pow_le_radix_pow hcap
  have hdm := divModSteps_ge d
  cases o with
  | const dst v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp he
    obtain ⟨z, hz, hzb, hzval, hzm⟩ := loadConstCode_exec hw₂ d v (lt_of_lt_of_le hv hcap2)
      (tgt.comap (scratchEmbed r d (d + 5) (by omega)))
    obtain ⟨y, hy, hry, hym⟩ := finishScratchLimbs_exec (L := L) (by omega : d + 5 ≤ _) (by omega)
      (loadConstCode_isRegOnlyCode d v) dst hrel hv hz hzb hzval hzm
    have := Nat.mul_le_mul_left (4 * (3 * C) + 1) (by simpa only [maxConstBits] using hbits)
    exact ⟨y, hy.mono (by wram_omega [d]), hry, fun addr _ => congrFun hym addr⟩
  | copy dst s =>
    cases he
    obtain ⟨u, hpu⟩ := copyToScratch_rel_spec (L := L) (by omega : 4 + d ≤ _) hrel s
    obtain ⟨y, hy, hry, hym⟩ := copyFromScratch_exec (L := L) (by omega) hpu.rel dst
      (hrel.src_regs_lt s) (bounded_of_map_eq hpu.map (hrel.limbs_bounded s))
      ((value_of_map_eq hpu.map).trans (hrel.reg_eq s))
    exact ⟨y, (hpu.exec.seq hy).mono (by wram_omega), hry,
      fun addr _ => congrFun (hym.trans hpu.mem) addr⟩
  | alu f dst args =>
    obtain ⟨v, hv_int, hv, rfl⟩ := Op.eval_alu_eq_some.mp he
    cases isExact <;> cases f with
    | width =>
      cases hv_int
      obtain ⟨h₁, hru, hw₁fit⟩ := copyWidthScratch_exec (L := L) hrel
      set u := tgt.set (multiScratch r d ⟨4, by wram_omega⟩) w₁
      obtain ⟨z, hz, hzb, hzval, hrestS⟩ := splitWordCode_exec hw₂ d
        (u.comap (scratchEmbed r d (d + 5) (by omega)))
        (by simpa [scratchEmbed, u, multiScratch] using hw₁fit)
      have hmod_w := Nat.mod_eq_of_lt (lt_of_lt_of_le (fits_self w₁) hcap2)
      obtain ⟨y, hy, hry, hym⟩ := finishScratchLimbs_exec (L := L) (by omega : d + 5 ≤ _) (by omega)
        (splitWordCode_isRegOnlyCode d) dst hru hv hz hzb
        (by simpa [splitWordOut, registers, scratchEmbed, u, multiScratch, hmod_w] using hzval)
        hrestS.1
      exact ⟨y, (h₁.seq hy).mono (by wram_omega), hry, fun addr _ => congrFun hym addr⟩
    | bin f =>
      first
      | exact (compileBinMulti_execBounded (L := L) hw₂ hcap false f dst (args (0 : Fin 2))
          (args (1 : Fin 2)) hrel hv_int hv).imp fun _ ⟨hy, hr, hm⟩ =>
          ⟨hy.mono (by wram_omega [d]), hr, fun addr _ => congrFun hm addr⟩
      | exact (compileBinMulti_execBounded (L := L) hw₂ hcap true f dst (args (0 : Fin 2))
          (args (1 : Fin 2)) hrel hv_int hv).imp fun _ ⟨hy, hr, hm⟩ =>
          ⟨hy.mono (by wram_omega [d]), hr, fun addr _ => congrFun hm addr⟩
  | load dst a =>
    cases he
    obtain ⟨u, hpu⟩ := setupAddrMulti_exec hw₂ hfit a hrel hb
    let hm : 14 + d ≤ 7 * d + 14 := by omega
    obtain ⟨z, hz, hzm, hrestR⟩ := readWordLimbsCode_execBounded (d := d)
      (x := u.comap (scratchEmbed r d _ hm)) hw₂ hcap hb hfit (hpu.rel.tgt_bounded.comap _)
      hpu.r0 hpu.r1 hpu.r10
    obtain ⟨_, _, _, hzb, hzval⟩ := hrestR
    have h₂ := hz.rename (scratchEmbed_injective r d _ hm)
    have hr₂ := multiRel_frame_ge hpu.rel (h₂.bounded hpu.rel.tgt_bounded) (fun _ _ => by grind) hzm
    have hext := extend_slice_map hm (show 14 + d ≤ 14 + d by omega) z u
    obtain ⟨y, h₃, hr₃, hm₃⟩ := copyFromScratch_exec (L := L) (by omega) hr₂ dst
      (hrel.packed.read_eq _ hb ▸ readWord_lt base w₁ w₂ tgt.mem (src.regs a))
      (bounded_of_map_eq hext hzb)
      ((value_of_map_eq hext).trans
        (hzval.trans (by simpa [hpu.mem] using hrel.packed.read_eq _ hb)))
    exact ⟨y, (hpu.exec.seq (h₂.seq h₃)).mono (by wram_omega), hr₃,
      fun addr _ => congrFun (hm₃.trans (hzm.trans hpu.mem)) addr⟩
  | store a s =>
    cases he
    obtain ⟨u, hpu⟩ := setupAddrMulti_exec hw₂ hfit a hrel hb
    obtain ⟨v, hpv⟩ := copyToScratch_rel_spec (L := L) (by omega : 14 + d ≤ _) hpu.rel s
    let hm : 14 + d ≤ 7 * d + 14 := by omega
    have hms := (comap_slice_map hm (show 14 + d ≤ 14 + d by omega) v).trans hpv.map
    obtain ⟨z, hz, hzm, _⟩ := writeWordLimbsCode_execBounded (d := d)
      (x := v.comap (scratchEmbed r d _ hm)) hw₂ hcap hb hfit (hpv.rel.tgt_bounded.comap _)
      (bounded_of_map_eq hms (hpu.rel.limbs_bounded s))
      ((hpv.frame _ (.inl (by grind))).trans hpu.r0)
      ((hpv.frame _ (.inl (by grind))).trans hpu.r1)
      ((hpv.frame _ (.inl (by grind))).trans hpu.r10)
    have h₂ := hz.rename (scratchEmbed_injective r d _ hm)
    have hwm : z.mem = writeWord base w₁ w₂ tgt.mem (src.regs a) (src.regs s) := by
      rw [hzm, Data.comap_mem, hpv.mem, hpu.mem,
        show limbRegs d = List.ofFn fun k : Fin d => ⟨14 + k.val, by omega⟩ from rfl,
        (value_of_map_eq hms).trans (hpu.rel.reg_eq s)]
    have hfr := multiRel_frame_ge hpv.rel (y := ⟨(z.extend (scratchEmbed r d _ hm) v).regs, v.mem⟩)
      ⟨(h₂.bounded hpv.rel.tgt_bounded).1, hpv.rel.tgt_bounded.2⟩ (fun _ _ => by grind) rfl
    exact ⟨_, (hpu.exec.seq (hpv.exec.seq h₂)).mono (by wram_omega),
      { hfr with tgt_bounded := h₂.bounded hpv.rel.tgt_bounded
                 packed := hwm ▸ hrel.packed.write (by omega) hb (hrel.src_regs_lt s) },
      fun addr ha => hwm ▸ writeWord_outside (by omega) tgt.mem hb (src.regs s) (.inl ha)⟩

/-- Compile a structured program onto the multi-limb layout (`3 * C` digits per source register)
using caller-supplied `compileRand` for `Code.rand` nodes (reused by randomized word-size
simulation). -/
def compileCodeMultiWithRand (isExact : Bool) (C : ℕ) {r : ℕ}
    (compileRand : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) :
    Code (wordBasis isExact) r → Code .exact (multiRegs r (3 * C))
  | .skip => .skip
  | .op o => compileOpMulti isExact C o
  | .rand d s => compileRand d s
  | .seq c₁ c₂ =>
    .seq (compileCodeMultiWithRand isExact C compileRand c₁)
      (compileCodeMultiWithRand isExact C compileRand c₂)
  | .branch t p q =>
    .seq (compileCondMulti r (3 * C) t)
      (.branch (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C)))
        (compileCodeMultiWithRand isExact C compileRand p)
        (compileCodeMultiWithRand isExact C compileRand q))
  | .loop t body =>
    .seq (compileCondMulti r (3 * C) t)
      (.loop (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C)))
        (.seq (compileCodeMultiWithRand isExact C compileRand body) (compileCondMulti r (3 * C) t)))
  | .loopUntil t body =>
    .seq (compileCondMulti r (3 * C) t)
      (.loopUntil (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C)))
        (.seq (compileCodeMultiWithRand isExact C compileRand body) (compileCondMulti r (3 * C) t)))

/-- Equation lemma for `compileCodeMultiWithRand` on `Code.skip`. -/
@[simp] theorem compileCodeMultiWithRand_skip (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) :
    compileCodeMultiWithRand isExact C f .skip = .skip := by rw [compileCodeMultiWithRand]

/-- Equation lemma for `compileCodeMultiWithRand` on `Code.op`. -/
@[simp] theorem compileCodeMultiWithRand_op (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) (o : Op (wordBasis isExact) r) :
    compileCodeMultiWithRand isExact C f (.op o) = compileOpMulti isExact C o := by
  rw [compileCodeMultiWithRand]

/-- Equation lemma for `compileCodeMultiWithRand` on `Code.rand`. -/
@[simp] theorem compileCodeMultiWithRand_rand (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) (d s : Fin r) :
    compileCodeMultiWithRand isExact C f (.rand d s) = f d s := by rw [compileCodeMultiWithRand]

/-- Equation lemma for `compileCodeMultiWithRand` on `Code.seq`. -/
@[simp] theorem compileCodeMultiWithRand_seq (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) (c₁ c₂ : Code (wordBasis isExact) r) :
    compileCodeMultiWithRand isExact C f (.seq c₁ c₂) =
      .seq (compileCodeMultiWithRand isExact C f c₁)
        (compileCodeMultiWithRand isExact C f c₂) := by rw [compileCodeMultiWithRand]

/-- Equation lemma for `compileCodeMultiWithRand` on `Code.branch`. -/
@[simp] theorem compileCodeMultiWithRand_branch (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) (t : Cond r)
    (p q : Code (wordBasis isExact) r) :
    compileCodeMultiWithRand isExact C f (.branch t p q) =
      .seq (compileCondMulti r (3 * C) t)
        (.branch (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C)))
          (compileCodeMultiWithRand isExact C f p)
          (compileCodeMultiWithRand isExact C f q)) := by rw [compileCodeMultiWithRand]

/-- Equation lemma for `compileCodeMultiWithRand` on `Code.loop`. -/
@[simp] theorem compileCodeMultiWithRand_loop (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) (t : Cond r)
    (body : Code (wordBasis isExact) r) :
    compileCodeMultiWithRand isExact C f (.loop t body) =
      .seq (compileCondMulti r (3 * C) t)
        (.loop (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C)))
          (.seq (compileCodeMultiWithRand isExact C f body) (compileCondMulti r (3 * C) t))) := by
  rw [compileCodeMultiWithRand]

/-- Equation lemma for `compileCodeMultiWithRand` on `Code.loopUntil`. -/
@[simp] theorem compileCodeMultiWithRand_loopUntil (isExact : Bool) (C : ℕ) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (multiRegs r (3 * C))) (t : Cond r)
    (body : Code (wordBasis isExact) r) :
    compileCodeMultiWithRand isExact C f (.loopUntil t body) =
      .seq (compileCondMulti r (3 * C) t)
        (.loopUntil (.eq (multiCondReg r (3 * C)) (multiOneReg r (3 * C)))
          (.seq (compileCodeMultiWithRand isExact C f body) (compileCondMulti r (3 * C) t))) := by
  rw [compileCodeMultiWithRand]

/-- Deterministic specialization of `compileCodeMultiWithRand`, emitting a faulting target `rand`
placeholder on `Code.rand`. -/
def compileCodeMulti (isExact : Bool) (C : ℕ) {r : ℕ} :
    Code (wordBasis isExact) r → Code .exact (multiRegs r (3 * C)) :=
  compileCodeMultiWithRand isExact C fun _ _ => .rand ⟨0, by grind⟩ ⟨0, by grind⟩

private abbrev mkLoop {B : Basis} {r : ℕ} (isUntil : Bool) : Cond r → Code B r → Code B r :=
  if isUntil then .loopUntil else .loop

private theorem compileCodeMulti_exec_aux {isExact : Bool} {C r base S w₁ w₂ maxBits n : ℕ}
    (compileRand : Fin r → Fin r → Code .exact (multiRegs r (3 * C)))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} (hbits : maxConstBits c ≤ maxBits)
    {src src' : Data r} (h : ExecBoundedExact w₁ S c src src' n) :
    let K := multiStepFactor C maxBits
    let L := base + packedWords S w₁ w₂
    let d := 3 * C
    let cc := compileCodeMultiWithRand isExact C compileRand
    (∀ tgt, MultiRel r d base S w₁ w₂ src tgt →
      ∃ y, ExecBounded w₂ L (cc c) tgt y (K * n) ∧
        MultiRel r d base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr) ∧
    (∀ (isUntil : Bool) t body, c = mkLoop isUntil t body → ∀ tgt,
      MultiRel r d base S w₁ w₂ src tgt →
      tgt.regs (multiOneReg r d) = 1 → (tgt.regs (multiCondReg r d) = 1 ↔ t.Holds src) →
      ∃ y m, m + (6 * d + 5) ≤ K * n ∧
        ExecBoundedExact w₂ L (mkLoop isUntil (.eq (multiCondReg r d) (multiOneReg r d))
          (.seq (cc body) (compileCondMulti r d t))) tgt y m ∧
        MultiRel r d base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr) := by
  intro K L d cc
  let flag : Cond (multiRegs r d) := .eq (multiCondReg r d) (multiOneReg r d)
  let loopOf isU t body := mkLoop isU flag (.seq (cc body) (compileCondMulti r d t))
  let postOf (b : Data r) (tgt y : Data (multiRegs r d)) : Prop :=
    MultiRel r d base S w₁ w₂ b y ∧ ∀ addr < base, y.mem addr = tgt.mem addr
  let loopSpec isU t body a b steps : Prop :=
    ∀ tgt, MultiRel r d base S w₁ w₂ a tgt → tgt.regs (multiOneReg r d) = 1 →
      (tgt.regs (multiCondReg r d) = 1 ↔ t.Holds a) →
      ∃ y m, m + (6 * d + 5) ≤ K * steps ∧ ExecBoundedExact w₂ L (loopOf isU t body) tgt y m ∧
        postOf b tgt y
  have hw1 : 1 ≤ w₂ := by omega
  have hKc : 6 * d + 7 ≤ K := by
    have := divModSteps_ge d
    dsimp only [K, multiStepFactor, d] at *
    nlinarith
  have hwrap isU t body {a b : Data r} {steps : ℕ} (hinner : loopSpec isU t body a b steps) :
      (∀ tgt, MultiRel r d base S w₁ w₂ a tgt →
        ∃ y, ExecBounded w₂ L (cc (mkLoop isU t body)) tgt y (K * steps) ∧ postOf b tgt y) ∧
      (∀ isU' t' body', mkLoop isU t body = mkLoop isU' t' body' →
        loopSpec isU' t' body' a b steps) := by
    refine ⟨fun tgt hr => ?_, fun isU' t' body' heq => by
      cases isU <;> cases isU' <;> cases heq <;> exact hinner⟩
    obtain ⟨u, hu, hru, hrest⟩ := compileCondMulti_execBounded (L := L) hw1 t hr
    obtain ⟨hmu, h1, _, hiff⟩ := hrest
    obtain ⟨y, m, hm, he, hpost⟩ := hinner u hru h1 hiff
    have hcode : cc (mkLoop isU t body) = .seq (compileCondMulti r d t) (loopOf isU t body) := by
      cases isU <;> rfl
    exact ⟨y, hcode ▸ (hu.seq ⟨m, le_rfl, he⟩).mono (by omega), hpost.1,
      fun addr ha => (hpost.2 addr ha).trans (congrFun hmu addr)⟩
  have hiter isU t body {a b z : Data r} {n₀ m₀ : ℕ}
      (ihb : ∀ tgt, MultiRel r d base S w₁ w₂ a tgt →
        ∃ u, ExecBounded w₂ L (cc body) tgt u (K * n₀) ∧ postOf b tgt u)
      (ihl : loopSpec isU t body b z m₀)
      (hstep : ∀ {tgt v y : Data (multiRegs r d)} {s₁ s₂ : ℕ},
        tgt.regs (multiOneReg r d) = 1 → (tgt.regs (multiCondReg r d) = 1 ↔ t.Holds a) →
        ExecBoundedExact w₂ L (.seq (cc body) (compileCondMulti r d t)) tgt v s₁ →
        ExecBoundedExact w₂ L (loopOf isU t body) v y s₂ →
        ExecBoundedExact w₂ L (loopOf isU t body) tgt y (s₁ + s₂ + 2)) :=
    hwrap isU t body (steps := n₀ + m₀ + 2) fun tgt hr h1 hiff => by
      obtain ⟨u, ⟨s₀, hs₀, he₀⟩, hru, hmu⟩ := ihb tgt hr
      obtain ⟨v, ⟨s₁, hs₁, he₁⟩, hrv, hrest⟩ := compileCondMulti_execBounded (L := L) hw1 t hru
      obtain ⟨hmv, h1v, _, hiffv⟩ := hrest
      obtain ⟨y, s₂, hs₂, he₂, hpost⟩ := ihl v hrv h1v hiffv
      exact ⟨y, s₀ + s₁ + s₂ + 2, by
          dsimp only [K, d] at *
          linarith,
        hstep h1 hiff (he₀.seq he₁) he₂, hpost.1,
        fun addr ha => (hpost.2 addr ha).trans (hmv ▸ hmu addr ha)⟩
  induction h with
  | skip =>
    exact ⟨fun tgt hr => ⟨tgt, ExecBoundedExact.skip.within, hr, fun _ _ => rfl⟩,
      fun b _ _ h => by cases b <;> cases h⟩
  | op hb ho =>
    exact ⟨fun tgt hr => by simpa [Nat.mul_one, K, L, d, cc] using
      compileOpMulti_execBounded hw₂ hC hfit hbits hr hb ho,
      fun b _ _ h => by cases b <;> cases h⟩
  | seq _ _ ih₁ ih₂ =>
    simp only [maxConstBits, Nat.max_le] at hbits
    refine ⟨fun tgt hr => ?_, fun b _ _ h => by cases b <;> cases h⟩
    obtain ⟨u, hu, hru, hmu⟩ := (ih₁ hbits.1).1 tgt hr
    obtain ⟨y, hy, hry, hmy⟩ := (ih₂ hbits.2).1 u hru
    exact ⟨y, (hu.seq hy).mono (by nlinarith), hry, fun a ha => (hmy a ha).trans (hmu a ha)⟩
  | branch_pos ht _ ih | branch_neg ht _ ih =>
    simp only [maxConstBits, Nat.max_le] at hbits
    refine ⟨fun tgt hr => ?_, fun b _ _ h => by cases b <;> cases h⟩
    obtain ⟨u, hu, hru, hrest⟩ := compileCondMulti_execBounded (L := L) hw1 _ hr
    obtain ⟨hmu, h1, _, hiff⟩ := hrest
    have hbr_le {n₀ s} (hs1 : 1 ≤ s) (hs2 : s ≤ 2) : (6 * d + 5) + (K * n₀ + s) ≤ K * (n₀ + s) := by
      dsimp only [K, d] at hKc ⊢
      nlinarith
    first
      | obtain ⟨y, hy, hry, hmy⟩ := (ih hbits.1).1 u hru
        exact ⟨y, (hu.seq (.branch_pos (by simp [Cond.Holds, d, h1, hiff.mpr ht]) hy)).mono
          (hbr_le le_rfl (by omega)), hry, fun a ha => (hmy a ha).trans (congrFun hmu a)⟩
      | obtain ⟨y, hy, hry, hmy⟩ := (ih hbits.2).1 u hru
        exact ⟨y, (hu.seq (.branch_neg
          (by simp [Cond.Holds, d, h1, mt hiff.mp ht]) hy)).mono (hbr_le (by omega) le_rfl),
          hry, fun a ha => (hmy a ha).trans (congrFun hmu a)⟩
  | @loop_exit t body a ht =>
    exact hwrap false t body fun tgt hr h1 hiff =>
      ⟨tgt, 2, by omega, .loop_exit (by simp [flag, h1, mt hiff.mp ht]), hr, fun _ _ => rfl⟩
  | @loop_iter t body _ _ _ _ _ ht _ _ ihb ihl =>
    exact hiter false t body (ihb hbits).1 ((ihl hbits).2 false _ _ rfl)
      fun h1 hiff => .loop_iter (by simp [flag, h1, hiff.mpr ht])
  | @loopUntil_exit t body a ht =>
    exact hwrap true t body fun tgt hr h1 hiff =>
      ⟨tgt, 1, by omega, .loopUntil_exit (by simp [flag, h1, hiff.mpr ht]), hr, fun _ _ => rfl⟩
  | @loopUntil_iter t body _ _ _ _ _ ht _ _ ihb ihl =>
    exact hiter true t body (ihb hbits).1 ((ihl hbits).2 true _ _ rfl)
      fun h1 hiff => .loopUntil_iter (by simp [flag, h1, mt hiff.mp ht])

/-- Frontier-bounded simulation of `compileCodeMultiWithRand` for `2 ≤ w₂` and `w₁ ≤ C * w₂` (valid
for any `compileRand` hook, since `ExecBoundedExact` never executes `Code.rand`). -/
theorem compileCodeMultiWithRand_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (compileRand : Fin r → Fin r → Code .exact (multiRegs r (3 * C)))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (multiRegs r (3 * C))}
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src tgt) (h : ExecBoundedExact w₁ S c src src' n) :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeMultiWithRand isExact C compileRand c) tgt y
        (multiStepFactor C (maxConstBits c) * n) ∧
      MultiRel r (3 * C) base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr :=
  (compileCodeMulti_exec_aux compileRand hw₂ hC hfit le_rfl h).1 tgt hrel

/-- Frontier-bounded simulation of deterministic `compileCodeMulti` for `2 ≤ w₂` and
`w₁ ≤ C * w₂`. -/
theorem compileCodeMulti_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (multiRegs r (3 * C))}
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src tgt) (h : ExecBoundedExact w₁ S c src src' n) :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileCodeMulti isExact C c) tgt y
        (multiStepFactor C (maxConstBits c) * n) ∧
      MultiRel r (3 * C) base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr :=
  compileCodeMultiWithRand_execBounded _ hw₂ hC hfit hrel h


end Cslib.WordRAM.WordSize
