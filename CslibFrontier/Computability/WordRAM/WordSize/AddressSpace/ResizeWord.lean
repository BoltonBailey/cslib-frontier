/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.AddressSpace.Structured
public import CslibFrontier.Computability.WordRAM.WordSize.BitStream
import CslibFrontier.Computability.WordRAM.AddressSpace.Lift
import CslibFrontier.Computability.WordRAM.AddressSpace.Resize
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Tactic.Fits

/-!
# Port-parametric packed single-word grow and shrink for address-space word RAMs

This module composes `packedEndCode` and `maskTailCode` from `WordSize.BitStream` with
`AddressSpace.growCode` and `AddressSpace.shrinkCode` on `Code σ .exact 12` to grow or shrink
a tightly packed `w₁`-bit prefix on any appropriately capable `w₂`-wide port `t : ι` of an
address-space signature `σ`. Writability for stores in `maskTailCode` and lifted offset code is
derived from `canGrow` or `canShrink`.

Because `Data.Bounded w₂` does not bound frontiers by the CPU width nor equate any port width with
`w₂`, specifications take `(x.addressSpaces t).width = w₂` and the upper packed-end fit
`Fits w₂ (base + packedWords (S + 1) w₁ w₂)` explicitly. Both routines execute `Op.exactWidth`
inside `packedEndCode` and therefore satisfy `Code.ReadsWidth`.

## Main definitions

* `Cslib.WordRAM.WordSize.AddressSpace.growWordCode`,
  `Cslib.WordRAM.WordSize.AddressSpace.shrinkWordCode`: port-parametric runtime-width single logical
  word boundary adjustment on `Data ι 12`.

## Main results

* `Cslib.WordRAM.WordSize.AddressSpace.growWordCode_exec`,
  `Cslib.WordRAM.WordSize.AddressSpace.shrinkWordCode_exec`: `CodeExecPeak` specifications with
  `PackedMem` transitions, disjoint-port framing, `width = w₂` preservation, and exact per-port peak
  frontiers.
-/

public section

namespace Cslib.WordRAM.WordSize.AddressSpace

open Cslib.WordRAM.AddressSpace

variable {ι : Type*} {σ : AddressSpaceSig ι}

private abbrev embed12 (i : Fin 10) : Fin 12 := Fin.castAdd 2 i

private theorem embed12_inj : Function.Injective embed12 := Fin.castAdd_injective 10 2

private def liftEnd (t : ι) (ht : (σ t).canWrite = true) (c : WordRAM.Code .exact 10) :
    AddressSpace.Code σ .exact 12 :=
  AddressSpace.Code.ofCode t ht (c.rename embed12)

private def resizeCode (t : ι) (ht : (σ t).canWrite = true) (stepOp : BinOp)
    (diffA diffB : Fin 12) (mid : AddressSpace.Code σ .exact 12) : AddressSpace.Code σ .exact 12 :=
  .seq (.op (.addressSpaceLen 11 t)) <|
  .seq (.op (.const 4 1)) <|
  .seq (.op (.exactBin stepOp 1 10 4)) <|
  .seq (liftEnd t ht packedEndCode) <|
  .seq (.op (.exactBin .sub 11 diffA diffB)) <|
  .seq mid (liftEnd t ht maskTailCode)

/-- Runtime-width exact-basis subroutine on `AddressSpace.Data ι 12` growing the packed prefix on
growable port `t` from `S` (`reg 10`) to `S + 1` logical `w₁`-bit (`reg 9`) words anchored at `base`
(`reg 0`), clearing trailing bits via `maskTailCode`. Preserves registers `0`, `9`, `10` and every
port `t' ≠ t`. -/
def growWordCode (t : ι) (hg : (σ t).canGrow = true) : AddressSpace.Code σ .exact 12 :=
  resizeCode t (AddressSpaceMode.canWrite_of_canGrow hg) .add 6 11
    (growCode t hg 11 4 6 7 2)

/-- Runtime-width exact-basis subroutine on `AddressSpace.Data ι 12` shrinking the packed prefix on
shrinkable port `t` from `S + 1` (`reg 10`) to `S` logical `w₁`-bit (`reg 9`) words anchored at
`base` (`reg 0`), clearing trailing bits via `maskTailCode`. Preserves registers `0`, `9`, `10` and
every port `t' ≠ t`. -/
def shrinkWordCode (t : ι) (hs : (σ t).canShrink = true) : AddressSpace.Code σ .exact 12 :=
  resizeCode t (AddressSpaceMode.canWrite_of_canShrink hs) .sub 11 6
    (shrinkCode t hs 11 4 2)

private theorem liftEnd_exec [DecidableEq ι] {c : WordRAM.Code .exact 10} {w₂ L T : ℕ}
    {t : ι} (ht : (σ t).canWrite = true) {x : AddressSpace.Data ι 12} {z : WordRAM.Data 10}
    (hx : x.Bounded w₂) (hwt : (x.addressSpaces t).width = w₂)
    (hL : L ≤ (x.addressSpaces t).frontier)
    (hz : ExecBounded w₂ L c ((x.toWordRAMData t).comap embed12) z T) :
    let zd := z.extend embed12 (x.toWordRAMData t)
    let y := x.embedWordRAM t zd
    CodeExecPeak w₂ (liftEnd t ht c) x
      (fun u peak => u = y ∧ ∀ p, peak p = (x.addressSpaces p).frontier) T ∧
    y.Bounded w₂ ∧
    y.addressSpaces t = ⟨w₂, (x.addressSpaces t).frontier, z.mem⟩ ∧
    (∀ t', t' ≠ t → y.addressSpaces t' = x.addressSpaces t') ∧
    (∀ i : Fin 10, y.regs (embed12 i) = z.regs i) ∧
    (∀ i : Fin 12, 10 ≤ i.val → y.regs i = x.regs i) := by
  have hrun := CodeExecPeak.of_execBounded ht (fun _ => hwt.symm.le) hL (fun _ => hx.1)
    (fun a _ => hwt ▸ (hx.2 t).mem_fits a) (hz.rename embed12_inj)
  obtain ⟨_, _, ⟨rfl, _⟩, hyb⟩ := (hrun.post_bounded hx).exists_post
  exact ⟨hrun, hyb, by simp [hwt],
    fun t' hne => AddressSpace.Data.embedWordRAM_addressSpaces_ne hne x _,
    fun i => embed12_inj.extend_apply z.regs x.regs i,
    fun i hi => Function.extend_apply' z.regs x.regs i fun ⟨_, hj⟩ => by grind⟩

private theorem liftPackedEnd_exec [DecidableEq ι] {base N w₁ w₂ : ℕ} {t : ι}
    (ht : (σ t).canWrite = true) {x : AddressSpace.Data ι 12} (hw₂ : 0 < w₂) (hx : x.Bounded w₂)
    (hwt : (x.addressSpaces t).width = w₂) (hr0 : x.regs 0 = base) (hr1 : x.regs 1 = N)
    (hr9 : x.regs 9 = w₁) (hfit : Fits w₂ (base + packedWords N w₁ w₂)) :
    ∃ y : AddressSpace.Data ι 12,
      CodeExecPeak w₂ (liftEnd t ht packedEndCode) x
        (fun u peak => u = y ∧ ∀ p, peak p = (x.addressSpaces p).frontier) 18 ∧
      y.Bounded w₂ ∧ y.addressSpaces = x.addressSpaces ∧
      y.regs 0 = base ∧ y.regs 9 = w₁ ∧ y.regs 10 = x.regs 10 ∧ y.regs 11 = x.regs 11 ∧
      y.regs 3 = base + (N * w₁) / w₂ ∧ y.regs 5 = (N * w₁) % w₂ ∧
      y.regs 6 = base + packedWords N w₁ w₂ := by
  obtain ⟨z, hz, hzm, hz0, _, hz9, hz3, hz5, hz6⟩ := packedEndCode_execBounded (L := 0)
    (x := (x.toWordRAMData t).comap embed12) hw₂ ((hx.toWordRAMData hwt.le).comap _)
    hr0 hr1 hr9 hfit
  obtain ⟨hrun, hyb, hyt, hyo, hin, hout⟩ := liftEnd_exec ht hx hwt (Nat.zero_le _) hz
  have has : (x.embedWordRAM t (z.extend embed12 (x.toWordRAMData t))).addressSpaces =
      x.addressSpaces := funext fun p => by
    rcases eq_or_ne p t with rfl | hne
    · rw [hyt, hzm, ← hwt]
      rfl
    · exact hyo p hne
  exact ⟨_, hrun, hyb, has, (hin 0).trans hz0, (hin 9).trans hz9,
    hout 10 (by decide), hout 11 (by decide), (hin 3).trans hz3, (hin 5).trans hz5,
    (hin 6).trans hz6⟩

private theorem liftMaskTail_exec [DecidableEq ι] {base N w₁ w₂ : ℕ} {t : ι}
    (ht : (σ t).canWrite = true) {x : AddressSpace.Data ι 12} (hw₂ : 0 < w₂) (hx : x.Bounded w₂)
    (hwt : (x.addressSpaces t).width = w₂)
    (hfr : (x.addressSpaces t).frontier = base + packedWords N w₁ w₂)
    (hr3 : x.regs 3 = base + (N * w₁) / w₂) (hr5 : x.regs 5 = (N * w₁) % w₂) :
    ∃ y : AddressSpace.Data ι 12,
      CodeExecPeak w₂ (liftEnd t ht maskTailCode) x
        (fun u peak => u = y ∧ ∀ p, peak p = (x.addressSpaces p).frontier) 9 ∧
      y.Bounded w₂ ∧
      y.addressSpaces t =
        ⟨w₂, base + packedWords N w₁ w₂, clearTailMem base N w₁ w₂ (x.addressSpaces t).mem⟩ ∧
      (∀ t', t' ≠ t → y.addressSpaces t' = x.addressSpaces t') ∧
      y.regs 0 = x.regs 0 ∧ y.regs 9 = x.regs 9 ∧ y.regs 10 = x.regs 10 := by
  obtain ⟨z, hz, hzm, hz0, hz9⟩ := maskTailCode_execBounded
    (x := (x.toWordRAMData t).comap embed12) hw₂ ((hx.toWordRAMData hwt.le).comap _) hr3 hr5
  obtain ⟨hrun, hyb, hyt, hyo, hin, hout⟩ := liftEnd_exec ht hx hwt hfr.symm.le hz
  exact ⟨_, hrun, hyb, by
      rw [hyt, hfr, hzm]
      rfl,
    hyo, (hin 0).trans hz0, (hin 9).trans hz9, hout 10 (by decide)⟩

private theorem resizeCode_exec [DecidableEq ι] {t : ι} {ht : (σ t).canWrite = true}
    {stepOp : BinOp} {diffA diffB : Fin 12} {mid : AddressSpace.Code σ .exact 12}
    {base n₀ n₁ w₁ w₂ Tmid delta : ℕ} {x : AddressSpace.Data ι 12}
    {P : AddressSpace.Data ι 12 → (ι → ℕ) → Prop}
    (hw₂ : 0 < w₂) (hx : x.Bounded w₂) (hwt : (x.addressSpaces t).width = w₂)
    (hr0 : x.regs 0 = base) (hr9 : x.regs 9 = w₁) (hr10 : x.regs 10 = n₀)
    (hfr : (x.addressSpaces t).frontier = base + packedWords n₀ w₁ w₂)
    (hfit0 : Fits w₂ (base + packedWords n₀ w₁ w₂))
    (hfit1 : Fits w₂ (base + packedWords n₁ w₁ w₂))
    (hstep : stepOp.evalExact n₀ 1 = some n₁) (hfitn₁ : Fits w₂ n₁)
    (hdiff : ∀ rg : Fin 12 → ℕ, rg 6 = base + packedWords n₁ w₁ w₂ →
      rg 11 = base + packedWords n₀ w₁ w₂ →
      BinOp.sub.evalExact (rg diffA) (rg diffB) = some delta)
    (hfitd : Fits w₂ delta)
    (hmid : ∀ x₇ : AddressSpace.Data ι 12, x₇.Bounded w₂ → x₇.addressSpaces = x.addressSpaces →
      x₇.regs 0 = base → x₇.regs 3 = base + (n₁ * w₁) / w₂ → x₇.regs 5 = (n₁ * w₁) % w₂ →
      x₇.regs 9 = w₁ → x₇.regs 10 = n₀ → x₇.regs 11 = delta →
      CodeExecPeak w₂ mid x₇ (fun x₈ pk =>
        x₈.Bounded w₂ ∧ (x₈.addressSpaces t).width = w₂ ∧
        (x₈.addressSpaces t).frontier = base + packedWords n₁ w₁ w₂ ∧
        x₈.regs 0 = base ∧ x₈.regs 3 = base + (n₁ * w₁) / w₂ ∧ x₈.regs 5 = (n₁ * w₁) % w₂ ∧
        x₈.regs 9 = w₁ ∧ x₈.regs 10 = n₀ ∧
        ∀ y : AddressSpace.Data ι 12, y.Bounded w₂ →
          y.addressSpaces t = ⟨w₂, base + packedWords n₁ w₁ w₂,
            clearTailMem base n₁ w₁ w₂ (x₈.addressSpaces t).mem⟩ →
          (∀ t', t' ≠ t → y.addressSpaces t' = x₈.addressSpaces t') →
          y.regs 0 = base → y.regs 9 = w₁ → y.regs 10 = n₀ → P y pk) Tmid) :
    CodeExecPeak w₂ (resizeCode t ht stepOp diffA diffB mid) x P (Tmid + 31) := by
  have h1 : Fits w₂ 1 := Nat.one_lt_two_pow hw₂.ne'
  have hfitF : Fits w₂ (x.addressSpaces t).frontier := hfr ▸ hfit0
  let x₄ := (x.set 11 (x.addressSpaces t).frontier).set 4 1
  have e5 : CodeExecPeak (σ := σ) w₂ (.op (.exactBin stepOp 1 10 4)) x₄
      (fun u pk => u = x₄.set 1 n₁ ∧ ∀ p, pk p = (x₄.addressSpaces p).frontier) 1 :=
    CodeExecPeak.exactBin (by simpa [x₄, AddressSpace.Data.set, hr10] using hstep) hfitn₁
  obtain ⟨x₆, e6, hx6, has6, h60, h69, h610, h611, h63, h65, h66⟩ := liftPackedEnd_exec ht
    (x := x₄.set 1 n₁) hw₂ (((hx.set hfitF).set h1).set hfitn₁) hwt
    (by simp [x₄, AddressSpace.Data.set, hr0]) (by simp [AddressSpace.Data.set])
    (by simp [x₄, AddressSpace.Data.set, hr9]) hfit1
  have e7 : CodeExecPeak (σ := σ) w₂ (.op (.exactBin .sub 11 diffA diffB)) x₆
      (fun u pk => u = x₆.set 11 delta ∧ ∀ p, pk p = (x₆.addressSpaces p).frontier) 1 :=
    CodeExecPeak.exactBin
      (hdiff x₆.regs h66 (by simpa [x₄, AddressSpace.Data.set, hfr] using h611)) hfitd
  have hm := hmid (x₆.set 11 delta) (hx6.set hfitd) has6
    (by simp [AddressSpace.Data.set, h60]) (by simp [AddressSpace.Data.set, h63])
    (by simp [AddressSpace.Data.set, h65]) (by simp [AddressSpace.Data.set, h69])
    (by simp [x₄, AddressSpace.Data.set, h610, hr10]) (by simp [AddressSpace.Data.set])
  have htail : CodeExecPeak w₂ (.seq mid (liftEnd t ht maskTailCode)) (x₆.set 11 delta) P
      (Tmid + 9) :=
    hm.frontier_le.seq fun x₈ pk₁ ⟨⟨hx8, hwt8, hf8, h80, h83, h85, h89, h810, hp⟩, hle8⟩ => by
      obtain ⟨y, e9, hyb, hyt, hyo, hy0, hy9, hy10⟩ :=
        liftMaskTail_exec ht hw₂ hx8 hwt8 hf8 h83 h85
      refine e9.mono (fun _ pk₂ ⟨hu, hpk₂⟩ => ?_) le_rfl
      rw [show (fun p => max (pk₁ p) (pk₂ p)) = pk₁ from
        funext fun p => Nat.max_eq_left ((hpk₂ p).le.trans (hle8 p))]
      exact hu ▸ hp y hyb hyt hyo (hy0.trans h80) (hy9.trans h89) (hy10.trans h810)
  exact (CodeExecPeak.seq_eq_same (CodeExecPeak.addressSpaceLen hfitF) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same (CodeExecPeak.const h1) (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same e5 (fun _ => le_rfl) <|
    CodeExecPeak.seq_eq_same e6 (fun p => by rw [has6]) <|
    CodeExecPeak.seq_eq_same e7 (fun _ => le_rfl) htail).mono_bound (by omega)

/-- `growWordCode t hg` advances port `t`'s frontier from `base + packedWords S w₁ w₂` to
`base + packedWords (S + 1) w₁ w₂` in at most
`4 * (packedWords (S + 1) w₁ w₂ - packedWords S w₁ w₂) + 36` steps, with exact peak
`base + packedWords (S + 1) w₁ w₂` on `t` and initial frontiers on all other ports. Because newly
grown physical words and prior trailing bits are zero, the new logical word `S` is `0`, extending
`PackedMem` to `Function.update src S 0` while preserving `t`'s width, cells below `base`, and every
disjoint port. -/
theorem growWordCode_exec [DecidableEq ι] {base S w₁ w₂ : ℕ} {src : ℕ → ℕ} {t : ι}
    {hg : (σ t).canGrow = true} {x : AddressSpace.Data ι 12}
    (hx : x.Bounded w₂) (hwt : (x.addressSpaces t).width = w₂)
    (hr0 : x.regs 0 = base) (hr9 : x.regs 9 = w₁) (hr10 : x.regs 10 = S)
    (hfr : (x.addressSpaces t).frontier = base + packedWords S w₁ w₂)
    (hpack : PackedMem base S w₁ w₂ src (x.addressSpaces t).mem)
    (hfitS : Fits w₂ (S + 1)) (hfitEnd : Fits w₂ (base + packedWords (S + 1) w₁ w₂)) :
    CodeExecPeak w₂ (growWordCode t hg) x (fun y peak =>
      y.Bounded w₂ ∧ (y.addressSpaces t).width = w₂ ∧
      (y.addressSpaces t).frontier = base + packedWords (S + 1) w₁ w₂ ∧
      (∀ t', t' ≠ t → y.addressSpaces t' = x.addressSpaces t') ∧
      y.regs 0 = base ∧ y.regs 9 = w₁ ∧ y.regs 10 = S ∧
      PackedMem base (S + 1) w₁ w₂ (Function.update src S 0) (y.addressSpaces t).mem ∧
      (∀ addr < base, (y.addressSpaces t).mem addr = (x.addressSpaces t).mem addr) ∧
      peak t = base + packedWords (S + 1) w₁ w₂ ∧
      ∀ t', t' ≠ t → peak t' = (x.addressSpaces t').frontier)
      (4 * (packedWords (S + 1) w₁ w₂ - packedWords S w₁ w₂) + 36) := by
  have hw₂ : 0 < w₂ := Nat.pos_of_ne_zero fun h => by simp [Fits, h] at hfitS
  have hle : packedWords S w₁ w₂ ≤ packedWords (S + 1) w₁ w₂ :=
    packedWords_mono (Nat.le_succ S) le_rfl
  set delta := packedWords (S + 1) w₁ w₂ - packedWords S w₁ w₂
  refine (resizeCode_exec (n₀ := S) (n₁ := S + 1) (Tmid := 4 * delta + 5) (delta := delta)
    hw₂ hx hwt hr0 hr9 hr10 hfr (by fits) hfitEnd rfl hfitS
    (fun rg h6 h11 => by
      simp only [BinOp.evalExact, h6, h11,
        show base + packedWords S w₁ w₂ ≤ base + packedWords (S + 1) w₁ w₂ by omega,
        ↓reduceIte, Option.some.injEq, delta]
      omega)
    (by fits) fun x₇ hx7 has7 h70 h73 h75 h79 h710 h711 => ?_).mono_bound (by omega)
  have hf7 : (x₇.addressSpaces t).frontier = base + packedWords S w₁ w₂ := has7 ▸ hfr
  have hsum : (x₇.addressSpaces t).frontier + x₇.regs 11 = base + packedWords (S + 1) w₁ w₂ := by
    omega
  have h1 : Fits w₂ 1 := Nat.one_lt_two_pow hw₂.ne'
  have hg_exec := growCode_exec (hg := hg) (count := (11 : Fin 12)) (result := 4) (cur := 6)
    (idx := 7) (one := 2) (hx7.2 t).2 (by decide) h1 (hsum ▸ hfitEnd)
  refine hg_exec.mono (fun _ pk ⟨hx8_eq, hpk⟩ => ?_) (by rw [h711])
  subst hx8_eq
  have hx8 := growPost_bounded (t := t) (count := (11 : Fin 12)) (result := 4) (cur := 6)
    (idx := 7) (one := 2) hx7 h1 (hsum ▸ hfitEnd)
  have hwt8 : ((growPost t 11 4 6 7 2 x₇).addressSpaces t).width = w₂ := by
    simpa [growPost, has7] using hwt
  have hf8 : ((growPost t 11 4 6 7 2 x₇).addressSpaces t).frontier =
      base + packedWords (S + 1) w₁ w₂ := by
    simpa [growPost] using hsum
  refine ⟨hx8, hwt8, hf8, by simpa [growPost] using h70, by simpa [growPost] using h73,
    by simpa [growPost] using h75, by simpa [growPost] using h79,
    by simpa [growPost] using h710, fun y hyb hyt hyo hy0 hy9 hy10 => ?_⟩
  have hcs := clearTailMem_spec (base := base) (N := S + 1) (w₁ := w₁) hw₂ (x.addressSpaces t).mem
  have hym : (y.addressSpaces t).mem = clearTailMem base (S + 1) w₁ w₂ (x.addressSpaces t).mem := by
    simpa [growPost, has7] using congrArg AddressSpace.mem hyt
  refine ⟨hyb, congrArg AddressSpace.width hyt, congrArg AddressSpace.frontier hyt,
    fun t' hne => (hyo t' hne).trans (by simp [growPost, hne, has7]), hy0, hy9, hy10,
    ⟨fun i hi => ?_, fun a _ _ => hym ▸ hcs.2.2.1 a (hwt ▸ (hx.2 t).mem_fits a),
      hym ▸ hcs.2.2.2.2⟩,
    fun a ha => (congrFun hym a).trans (hcs.1 a ha),
    (hpk t).trans hf8, fun t' hne => (hpk t').trans (by simp [growPost, hne, has7])⟩
  rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hi) with rfl | hlti
  · rw [Function.update_self, hym, readWord_clearTailMem_eq hw₂ _ hi]
    refine Nat.eq_of_testBit_eq fun j => ?_
    rw [testBit_readWord, Nat.zero_testBit]
    by_cases hj : j < w₁
    · simp only [hj, decide_true, Bool.true_and]
      by_cases hbit : i * w₁ + j < packedWords i w₁ w₂ * w₂
      · exact hpack.trailing _ (Nat.le_add_right _ _) hbit
      · have hge : (x.addressSpaces t).frontier ≤ base + (i * w₁ + j) / w₂ :=
          hfr ▸ Nat.add_le_add_left ((Nat.le_div_iff_mul_le hw₂).mpr (Nat.le_of_not_lt hbit)) base
        simp [readBit_eq_testBit hw₂, (hx.2 t).zero_above hge]
    · simp [hj]
  · rw [Function.update_of_ne hlti.ne, hym, readWord_clearTailMem_eq hw₂ _ hi]
    exact hpack.read_eq i hlti

/-- `shrinkWordCode t hs` retreats port `t`'s frontier from `base + packedWords (S + 1) w₁ w₂` to
`base + packedWords S w₁ w₂` in at most
`4 * (packedWords (S + 1) w₁ w₂ - packedWords S w₁ w₂) + 35` steps, with exact initial frontier
peaks, preserving `PackedMem` on `[0, S)`, `t`'s width, cells below `base`, and every disjoint
port. -/
theorem shrinkWordCode_exec [DecidableEq ι] {base S w₁ w₂ : ℕ} {src : ℕ → ℕ} {t : ι}
    {hs : (σ t).canShrink = true} {x : AddressSpace.Data ι 12}
    (hx : x.Bounded w₂) (hwt : (x.addressSpaces t).width = w₂)
    (hr0 : x.regs 0 = base) (hr9 : x.regs 9 = w₁) (hr10 : x.regs 10 = S + 1)
    (hfr : (x.addressSpaces t).frontier = base + packedWords (S + 1) w₁ w₂)
    (hpack : PackedMem base (S + 1) w₁ w₂ src (x.addressSpaces t).mem)
    (hfitEnd : Fits w₂ (base + packedWords (S + 1) w₁ w₂)) :
    CodeExecPeak w₂ (shrinkWordCode t hs) x (fun y peak =>
      y.Bounded w₂ ∧ (y.addressSpaces t).width = w₂ ∧
      (y.addressSpaces t).frontier = base + packedWords S w₁ w₂ ∧
      (∀ t', t' ≠ t → y.addressSpaces t' = x.addressSpaces t') ∧
      y.regs 0 = base ∧ y.regs 9 = w₁ ∧ y.regs 10 = S + 1 ∧
      PackedMem base S w₁ w₂ src (y.addressSpaces t).mem ∧
      (∀ addr < base, (y.addressSpaces t).mem addr = (x.addressSpaces t).mem addr) ∧
      ∀ p, peak p = (x.addressSpaces p).frontier)
      (4 * (packedWords (S + 1) w₁ w₂ - packedWords S w₁ w₂) + 35) := by
  have hfitSucc : Fits w₂ (S + 1) := hr10 ▸ hx.1 10
  have hw₂ : 0 < w₂ := Nat.pos_of_ne_zero fun h => by simp [Fits, h] at hfitSucc
  have hle : packedWords S w₁ w₂ ≤ packedWords (S + 1) w₁ w₂ :=
    packedWords_mono (Nat.le_succ S) le_rfl
  have h1 : Fits w₂ 1 := Nat.one_lt_two_pow hw₂.ne'
  set delta := packedWords (S + 1) w₁ w₂ - packedWords S w₁ w₂
  refine (resizeCode_exec (n₀ := S + 1) (n₁ := S) (Tmid := 4 * delta + 4) (delta := delta)
    hw₂ hx hwt hr0 hr9 hr10 hfr hfitEnd (by fits) (by simp [BinOp.evalExact])
    (hfitSucc.of_le (Nat.le_succ S))
    (fun rg h6 h11 => by
      simp only [BinOp.evalExact, h6, h11,
        show base + packedWords S w₁ w₂ ≤ base + packedWords (S + 1) w₁ w₂ by omega,
        ↓reduceIte, Option.some.injEq, delta]
      omega)
    (by fits) fun x₇ hx7 has7 h70 h73 h75 h79 h710 h711 => ?_).mono_bound (by omega)
  have hf7 : (x₇.addressSpaces t).frontier = base + packedWords (S + 1) w₁ w₂ := has7 ▸ hfr
  have hsh := shrinkCode_exec (hs := hs) (count := (11 : Fin 12)) (idx := 4) (one := 2) (x := x₇)
    (by decide) h1 (hx7.1 11) (by omega)
  refine hsh.mono (fun _ pk ⟨hx8_eq, hpk⟩ => ?_) (by rw [h711])
  subst hx8_eq
  have hx8 := shrinkPost_bounded (t := t) (count := (11 : Fin 12)) (idx := 4) (one := 2) hx7 h1
  have hwt8 : ((shrinkPost t 11 4 2 x₇).addressSpaces t).width = w₂ := by
    simpa [shrinkPost, has7] using hwt
  have hf8 : ((shrinkPost t 11 4 2 x₇).addressSpaces t).frontier =
      base + packedWords S w₁ w₂ := by
    simp only [shrinkPost, Function.update_self]
    omega
  refine ⟨hx8, hwt8, hf8, by simpa [shrinkPost] using h70, by simpa [shrinkPost] using h73,
    by simpa [shrinkPost] using h75, by simpa [shrinkPost] using h79,
    by simpa [shrinkPost] using h710, fun y hyb hyt hyo hy0 hy9 hy10 => ?_⟩
  have hcs := clearTailMem_spec (base := base) (N := S) (w₁ := w₁) hw₂
    ((shrinkPost t 11 4 2 x₇).addressSpaces t).mem
  have hym : (y.addressSpaces t).mem =
      clearTailMem base S w₁ w₂ ((shrinkPost t 11 4 2 x₇).addressSpaces t).mem :=
    congrArg AddressSpace.mem hyt
  have hlt (a : ℕ) (ha : a < base + packedWords S w₁ w₂) :
      ((shrinkPost t 11 4 2 x₇).addressSpaces t).mem a = (x.addressSpaces t).mem a := by
    simp only [shrinkPost, Function.update_self]
    rw [clear_of_not_owns fun ⟨hlo, _⟩ => by
      dsimp only at hlo
      omega, has7]
  exact ⟨hyb, congrArg AddressSpace.width hyt, congrArg AddressSpace.frontier hyt,
    fun t' hne => (hyo t' hne).trans (by simp [shrinkPost, Function.update_of_ne hne, has7]),
    hy0, hy9, hy10,
    ⟨fun i hi => by
      rw [hym, readWord_clearTailMem_eq hw₂ _ hi, readWord_congr hw₂ (fun a _ ha => hlt a ha) hi]
      exact hpack.read_eq i (Nat.lt_succ_of_lt hi),
      fun a _ _ => hym ▸ hcs.2.2.1 a (hwt8 ▸ (hx8.2 t).mem_fits a), hym ▸ hcs.2.2.2.2⟩,
    fun a ha => (congrFun hym a).trans ((hcs.1 a ha).trans (hlt a (by omega))),
    fun p => (hpk p).trans (by rw [has7])⟩

/-! ## Boundary witnesses -/

section Examples

private def exGrowInit : AddressSpace.Data Unit 12 :=
  (AddressSpace.Data.init fun () => AddressSpace.ofList 4 []).set 9 5

private theorem exGrowInit_bounded : exGrowInit.Bounded 4 :=
  (AddressSpace.Data.bounded_init 4 fun () =>
    AddressSpace.bounded_ofList_iff.mpr (by decide)).set (by decide)

-- Boundary: `w₁ = 5 > w₂ = 4` growing from `S = 0` allocates `delta = 2` physical words.
private example : CodeExecPeak (σ := singleResizableSig) 4 (growWordCode () rfl) exGrowInit
    (fun y pk => y.Bounded 4 ∧ (y.addressSpaces ()).frontier = 2 ∧
      PackedMem 0 1 5 4 (fun _ => 0) (y.addressSpaces ()).mem ∧ pk () = 2) 44 := by
  have hp : PackedMem 0 0 5 4 (fun _ => 0) (exGrowInit.addressSpaces ()).mem :=
    packedMem_zero (by decide) fun _ _ hi => by simp at hi
  exact (growWordCode_exec (σ := singleResizableSig) (hg := rfl) exGrowInit_bounded rfl rfl rfl rfl
    (by decide) hp (by decide) (by decide)).mono
    (fun _ _ ⟨hb, _, hf, _, _, _, _, hpk', _, hpkt, _⟩ =>
      ⟨hb, hf, by
        rw [Function.update_eq_self] at hpk'
        exact hpk', hpkt⟩) le_rfl

private def exShrinkInit : AddressSpace.Data Unit 12 :=
  ((AddressSpace.Data.init fun () => AddressSpace.ofList 4 [0]).set 9 2).set 10 2

private theorem exShrinkInit_bounded : exShrinkInit.Bounded 4 :=
  ((AddressSpace.Data.bounded_init 4 fun () =>
    AddressSpace.bounded_ofList_iff.mpr (by decide)).set (by decide)).set (by decide)

-- Boundary: shrinking `S + 1 = 2` to `S = 1` at `w₁ = 2 < w₂ = 4` has `delta = 0`.
private example : CodeExecPeak (σ := singleResizableSig) 4 (shrinkWordCode () rfl) exShrinkInit
    (fun y pk => y.Bounded 4 ∧ (y.addressSpaces ()).frontier = 1 ∧
      PackedMem 0 1 2 4 (fun _ => 0) (y.addressSpaces ()).mem ∧ pk () = 1) 35 := by
  have hp : PackedMem 0 2 2 4 (fun _ => 0) (exShrinkInit.addressSpaces ()).mem :=
    packedMem_zero (by decide) fun a _ ha => by
      change a < 1 at ha
      obtain rfl : a = 0 := by omega
      rfl
  exact (shrinkWordCode_exec (σ := singleResizableSig) (hs := rfl) (S := 1) exShrinkInit_bounded
    rfl rfl rfl rfl (by decide) hp (by decide)).mono
    (fun _ _ ⟨hb, _, hf, _, _, _, _, hpk', _, hpkp⟩ => ⟨hb, hf, hpk', hpkp ()⟩) le_rfl

end Examples

end Cslib.WordRAM.WordSize.AddressSpace

end
