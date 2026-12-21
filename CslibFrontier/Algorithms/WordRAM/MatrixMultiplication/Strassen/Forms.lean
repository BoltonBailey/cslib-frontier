/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MatrixMultiplication.Strassen.State
import CslibFrontier.Computability.GenericRAM.Signed.Fits
import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.Signed.ArrayArithmetic.Exec
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame
import CslibFrontier.Tactic.StrideOmega

/-!
# Strassen quadrant addressing, operand forms, accumulation, and child preparation

Internal execution lemmas for the array and stack primitives beneath each nonleaf Strassen stage:
contiguous quadrant addressing, single-quadrant copying and two-quadrant signed arithmetic forms,
in-place signed accumulation, child-buffer address calculation, seven-word child frame pushes,
and full two-operand child preparation for each of the seven Strassen products.

## Main definitions

* `PushLocal`: register footprint modified by `push`.
* `ChildBuffers`: child quadrant/scratch/depth register invariant produced by `locateChild`.

## Main results

* `exec_quadrant`: contiguous quadrant address calculation.
* `exec_copyForm`, `exec_arithmeticForm`, `exec_form`: uniform execution of operand forms.
* `exec_accumulate`: in-place signed accumulation of a child product into one output quarter.
* `exec_locateChild`, `exec_locateChild_header`, `exec_push`: child buffer derivation and push.
* `exec_prepare`, `exec_prepareChild`: full operand materialization and child-frame push.
-/

public section

namespace Cslib.Algorithms.WordRAM.Strassen

open Cslib.WordRAM Cslib.WordRAM.Signed

attribute [local wram_arith] addressBound

/-- Compute one of the four actual contiguous-quadrant pointers, preserving memory and
every register except the chosen low argument and the offset temporary. -/
theorem exec_quadrant {w t : ℕ} (base dst : Fin 64) (x : Data 64)
    (hbt : base ≠ Reg.temporary) (ht : t < 4)
    (hw : Fits w (x.regs base + 4 * x.regs Reg.quarter + 4)) :
    ∃ y, ExecWithin w (quadrant base dst t) x y 3 ∧ y.mem = x.mem ∧
      y.regs dst = x.regs base + t * x.regs Reg.quarter ∧
      ∀ i, i ≠ dst → i ≠ Reg.temporary → y.regs i = x.regs i := by
  have hmul : t * x.regs Reg.quarter ≤ 3 * x.regs Reg.quarter := by stride_omega
  unfold quadrant
  split_ifs with ht0
  · wram_exec
    exact ⟨rfl, by wram_simp [ht0, Nat.zero_mul], fun i hi _ => by wram_simp⟩
  · wram_exec [show Fits w (t * x.regs Reg.quarter) by fits [hmul],
      show Fits w (x.regs base + t * x.regs Reg.quarter) by fits [hmul]]
    exact ⟨rfl, by wram_simp, fun i hi htemp => by wram_simp⟩

/-- Copy one real quadrant, including its computed source pointer, argument setup and every
native copy-loop instruction. All high controller fields except the offset temporary survive. -/
theorem exec_copyForm {w q t : ℕ} (base dst : Fin 64) (x : Data 64)
    (hd : 32 ≤ dst.val)
    (hbt : base ≠ Reg.temporary) (hdt : dst ≠ Reg.temporary)
    (hq : x.regs Reg.quarter = q) (ht : t < 4)
    (hw : Fits w (x.regs base + 4 * q + x.regs dst + q + 8))
    (hsep : x.regs base + 4 * q ≤ x.regs dst ∨ x.regs dst + q ≤ x.regs base) :
    ∃ y, ExecWithin w (form base dst t 0 0) x y (7 * q + 9) ∧
      (∀ j < q, y.mem (x.regs dst + j) = x.mem (x.regs base + t * q + j)) ∧
      (∀ a, a < x.regs dst ∨ x.regs dst + q ≤ a → y.mem a = x.mem a) ∧
      ∀ i, 32 ≤ i.val → i ≠ Reg.temporary → y.regs i = x.regs i := by
  have hqfit : Fits w (x.regs base + 4 * x.regs Reg.quarter + 4) := by rw [hq]; fits
  apply WP.exists_execWithin
  simp only [form, ite_true]
  wram_call (exec_quadrant base Reg.copySource x hbt ht hqfit) with s ⟨hsm, hsrc, hsr⟩
  have hsd : s.regs dst = x.regs dst := hsr dst (by grind) hdt
  wram_exec * [hq, hsd]
  have hs0 : Fin.castLE (by decide : 7 ≤ 64) ArrayCopy.src = Reg.copySource := rfl
  have hd0 : Fin.castLE (by decide : 7 ≤ 64) ArrayCopy.dst = Reg.copyTarget := rfl
  have hl0 : Fin.castLE (by decide : 7 ≤ 64) ArrayCopy.len = Reg.copyLength := rfl
  wram_call ArrayCopy.exec_of_separated_or_eq renamed [hq, hsrc, hsd, hs0, hd0, hl0] with
    y ⟨⟨hum, _, _, _⟩, hframe⟩
  · wram_simp [hs0, hd0, hl0, hsrc, hq, hsm] at hum ⊢
    exact ⟨by omega,
      fun j hj => hum ▸ ArrayCopy.copyPrefix_read hj,
      fun a ha => hum ▸ ArrayCopy.copyPrefix_outside (by omega),
      fun i hi htemp => (hframe i fun j => Fin.ne_of_val_ne (by dsimp; omega)).trans (by
        rw [Data.set_regs_of_ne (by grind), Data.set_regs_of_ne (by grind)]
        exact hsr i (by grind) htemp)⟩
  · wram_simp [Data.comap_regs, hs0, hl0, hsrc, hq]
    exact hw.of_le (by stride_omega)
  · wram_simp [Data.comap_regs, hs0, hd0, hl0, hsrc, hq]
    stride_omega

/-- Register-cast identities between `Signed.ArrayArithmetic.Reg` and `Strassen.Reg`. -/
private theorem castLE_arithRegs_eq :
    Fin.castLE (by decide : 16 ≤ 64) Signed.ArrayArithmetic.Reg.inputA = Reg.operandA ∧
    Fin.castLE (by decide : 16 ≤ 64) Signed.ArrayArithmetic.Reg.inputB = Reg.operandB ∧
    Fin.castLE (by decide : 16 ≤ 64) Signed.ArrayArithmetic.Reg.output = Reg.target :=
  ⟨rfl, rfl, rfl⟩

/-- Materialize a signed sum/difference of two actual matrix quarters in a disjoint buffer,
charging all address multiplication, argument copies and vector instructions. -/
theorem exec_arithmeticForm {w q t₁ t₂ A : ℕ} (base dst : Fin 64) (sign : ℤ)
    (x : Data 64) (u : ℕ → ℤ)
    (hb : 32 ≤ base.val) (hd : 32 ≤ dst.val)
    (hbt : base ≠ Reg.temporary) (hdt : dst ≠ Reg.temporary)
    (hq : x.regs Reg.quarter = q) (ht₁ : t₁ < 4) (ht₂ : t₂ < 4) (hsign : sign ≠ 0)
    (hbound : GenericRAM.Signed.Fits w ((A + A : ℕ) : ℤ))
    (hu : ∀ j < 4 * q, (u j).natAbs ≤ A)
    (hinput : ∀ j < 4 * q, x.mem (x.regs base + j) = encode (u j))
    (hw : Fits (w + 2) (x.regs base + 4 * q + x.regs dst + q + 8))
    (hsep : x.regs base + 4 * q ≤ x.regs dst ∨ x.regs dst + q ≤ x.regs base) :
    ∃ y, ExecWithin (w + 2) (form base dst t₁ t₂ sign) x y (26 * q + 12) ∧
      (∀ j < q, y.mem (x.regs dst + j) = encode
        (if sign < 0 then u (t₁ * q + j) - u (t₂ * q + j)
          else u (t₁ * q + j) + u (t₂ * q + j))) ∧
      (∀ a, a < x.regs dst ∨ x.regs dst + q ≤ a → y.mem a = x.mem a) ∧
      ∀ i, 32 ≤ i.val → i ≠ Reg.temporary → y.regs i = x.regs i := by
  have hqfit : Fits (w + 2) (x.regs base + 4 * x.regs Reg.quarter + 4) := by rw [hq]; fits
  have hq₁ : t₁ * q + q ≤ 4 * q := by stride_omega
  have hq₂ : t₂ * q + q ≤ 4 * q := by stride_omega
  apply WP.exists_execWithin
  simp only [form, ite_eq_right hsign]
  wram_call (exec_quadrant base Reg.operandA x hbt ht₁ hqfit) with r ⟨hrmem, hra, hrr⟩
  have hrb : r.regs base = x.regs base := hrr base (by grind) hbt
  wram_call (exec_quadrant base Reg.operandB r hbt ht₂
      (by simpa only [hrb, show r.regs Reg.quarter = x.regs Reg.quarter by regs_frame] using hqfit))
    with s ⟨hsmem, hsb, hsr⟩
  have hsd : s.regs dst = x.regs dst := (hsr dst (by grind) hdt).trans (hrr dst (by grind) hdt)
  wram_exec * [hq, hsd]
  obtain ⟨ha0, hb0, ho0⟩ := castLE_arithRegs_eq
  have hsa : s.regs Reg.operandA = x.regs base + t₁ * q := by regs_frame
  have hsb' : s.regs Reg.operandB = x.regs base + t₂ * q := by regs_frame
  wram_call (Signed.ArrayArithmetic.exec (A := A) (B := A) (decide (sign < 0)) _
      (fun j => u (t₁ * q + j)) (fun j => u (t₂ * q + j)))
    renamed [hq, hq₁, hq₂, ha0, hb0, ho0, hsa, hsb'] with y ⟨⟨values, frame, _⟩, hframe⟩
  · wram_simp [ho0] at values frame
    exact ⟨by omega, fun j hj => by simpa only [decide_eq_true_eq] using values j hj,
      by mem_frame, fun i hi htemp =>
        (hframe i fun j => Fin.ne_of_val_ne (by dsimp; omega)).trans (by
          rw [Data.set_regs_of_ne (by grind), Data.set_regs_of_ne (by grind)]
          exact (hsr i (by grind) htemp).trans (hrr i (by grind) htemp))⟩
  · exact fun j hj => by
      wram_simp [Data.comap_mem, Data.comap_regs, ha0, hsa, hsmem, hrmem, Nat.add_assoc,
        hinput (t₁ * q + j) (by omega)]
  · exact fun j hj => by
      wram_simp [Data.comap_mem, Data.comap_regs, hb0, hsb', hsmem, hrmem, Nat.add_assoc,
        hinput (t₂ * q + j) (by omega)]

/-- The actual form code has one uniform bound for copying, addition and subtraction. -/
theorem exec_form {w q t₁ t₂ A : ℕ} (base dst : Fin 64) (sign : ℤ) (x : Data 64) (u : ℕ → ℤ)
    (hb : 32 ≤ base.val) (hd : 32 ≤ dst.val)
    (hbt : base ≠ Reg.temporary) (hdt : dst ≠ Reg.temporary)
    (hq : x.regs Reg.quarter = q) (ht₁ : t₁ < 4) (ht₂ : t₂ < 4)
    (hbound : GenericRAM.Signed.Fits w ((A + A : ℕ) : ℤ))
    (hu : ∀ j < 4 * q, (u j).natAbs ≤ A)
    (hinput : ∀ j < 4 * q, x.mem (x.regs base + j) = encode (u j))
    (hw : Fits (w + 2) (x.regs base + 4 * q + x.regs dst + q + 8))
    (hsep : x.regs base + 4 * q ≤ x.regs dst ∨ x.regs dst + q ≤ x.regs base) :
    ∃ y, ExecWithin (w + 2) (form base dst t₁ t₂ sign) x y (26 * q + 12) ∧
      (∀ j < q, y.mem (x.regs dst + j) = encode
        (if sign = 0 then u (t₁ * q + j) else if sign < 0 then
          u (t₁ * q + j) - u (t₂ * q + j) else u (t₁ * q + j) + u (t₂ * q + j))) ∧
      (∀ a, a < x.regs dst ∨ x.regs dst + q ≤ a → y.mem a = x.mem a) ∧
      ∀ i, 32 ≤ i.val → i ≠ Reg.temporary → y.regs i = x.regs i := by
  by_cases hs : sign = 0
  · obtain ⟨y, hy, values, frame, regs⟩ := exec_copyForm base dst x hd hbt hdt hq ht₁ hw hsep
    refine ⟨y, by simpa only [form, hs, ite_true] using hy.mono (by omega : 7 * q + 9 ≤ _),
      fun j hj => by
        simpa [hs, Nat.add_assoc, hinput (t₁ * q + j) (by stride_omega)] using values j hj,
      frame, regs⟩
  · obtain ⟨y, hy, values, frame, regs⟩ :=
      exec_arithmeticForm base dst sign x u hb hd hbt hdt hq ht₁ ht₂ hs hbound hu hinput hw hsep
    exact ⟨y, hy, by simpa only [ite_eq_right hs] using values, frame, regs⟩

/-- Add/subtract one actual child result in place, charging the selected-quadrant address,
all three argument copies, and the complete signed vector loop. -/
theorem exec_accumulate {w q t A B : ℕ} (subtract : Bool) (x : Data 64) (u v : ℕ → ℤ)
    (hq : x.regs Reg.quarter = q) (ht : t < 4)
    (hbound : GenericRAM.Signed.Fits w ((A + B : ℕ) : ℤ))
    (hu : ∀ j < q, (u j).natAbs ≤ A) (hv : ∀ j < q, (v j).natAbs ≤ B)
    (hout : ∀ j < q, x.mem (x.regs Reg.output + t * q + j) = encode (u j))
    (hprod : ∀ j < q, x.mem (x.regs Reg.product + j) = encode (v j))
    (hw : Fits (w + 2) (x.regs Reg.output + 4 * q + x.regs Reg.product + q + 8))
    (hsep : x.regs Reg.product + q ≤ x.regs Reg.output ∨
      x.regs Reg.output + 4 * q ≤ x.regs Reg.product) :
    ∃ y, ExecWithin (w + 2) (accumulate t subtract) x y (26 * q + 10) ∧
      (∀ j < q, y.mem (x.regs Reg.output + t * q + j) =
        encode (if subtract then u j - v j else u j + v j)) ∧
      (∀ a, a < x.regs Reg.output + t * q ∨ x.regs Reg.output + t * q + q ≤ a →
        y.mem a = x.mem a) ∧
      ∀ i, 32 ≤ i.val → i ≠ Reg.temporary → y.regs i = x.regs i := by
  have hqfit : Fits (w + 2) (x.regs Reg.output + 4 * x.regs Reg.quarter + 4) := by rw [hq]; fits
  have hquarter : t * q + q ≤ 4 * q := by stride_omega
  apply WP.exists_execWithin
  unfold accumulate
  wram_call (exec_quadrant Reg.output Reg.operandA x (by decide) ht hqfit) with s ⟨hsm, hsrc, hsr⟩
  wram_exec * [hq]
  obtain ⟨ha0, hb0, ho0⟩ := castLE_arithRegs_eq
  wram_call (Signed.ArrayArithmetic.exec (A := A) (B := B) subtract _ u v)
    renamed [hq, hquarter, ha0, hb0, ho0, hsrc] with y ⟨⟨values, frame, _⟩, hframe⟩
  · wram_simp [ho0] at values frame
    exact ⟨by omega, values, by mem_frame, fun i hi htemp =>
      (hframe i fun j => Fin.ne_of_val_ne (by dsimp; omega)).trans (by
        rw [Data.set_regs_of_ne (by grind), Data.set_regs_of_ne (by grind),
          Data.set_regs_of_ne (by grind)]
        exact hsr i (by grind) htemp)⟩
  · exact fun j hj => by wram_simp [Data.comap_mem, Data.comap_regs, ha0, hsrc, hq, hsm, hout j hj]
  · exact fun j hj => by wram_simp [Data.comap_mem, Data.comap_regs, hb0, hsm, hprod j hj]
  · exact Or.inr (Or.inr (by wram_simp [Data.comap_regs, ha0, ho0, hsrc, hq]))

/-- Six native arithmetic/copy instructions derive every child buffer and depth. -/
theorem exec_locateChild {w : ℕ} (x : Data 64) (h1 : x.regs Reg.one = 1)
    (h4 : x.regs Reg.four = 4)
    (hw : Fits w (x.regs Reg.scratch + x.regs Reg.size + x.regs Reg.depth + 4)) :
    ∃ y, ExecWithin w locateChild x y 6 ∧ y.mem = x.mem ∧
      y.regs Reg.quarter = x.regs Reg.size / 4 ∧
      y.regs Reg.formA = x.regs Reg.scratch ∧
      y.regs Reg.formB = x.regs Reg.scratch + x.regs Reg.size / 4 ∧
      y.regs Reg.product = x.regs Reg.scratch + 2 * (x.regs Reg.size / 4) ∧
      y.regs Reg.childScratch = x.regs Reg.scratch + 3 * (x.regs Reg.size / 4) ∧
      y.regs Reg.childDepth = x.regs Reg.depth - 1 ∧
      ∀ i, i ≠ Reg.quarter → i ≠ Reg.formA → i ≠ Reg.formB → i ≠ Reg.product →
        i ≠ Reg.childScratch → i ≠ Reg.childDepth → y.regs i = x.regs i := by
  wram_exec * [locateChild]
  wram_simp
  exact ⟨by omega, by omega, fun i h1' h2' h3' h4' h5' h6' => by wram_simp⟩

/-- Only current frame fields, its pointer, address scratch and dispatch tag change on push. -/
@[expose] def PushLocal (i : Fin 64) : Prop :=
  (32 ≤ i.val ∧ i.val ≤ 39) ∨ i = Reg.address ∨ i = Reg.tag

instance (i : Fin 64) : Decidable (PushLocal i) :=
  inferInstanceAs (Decidable ((32 ≤ i.val ∧ i.val ≤ 39) ∨ i = Reg.address ∨ i = Reg.tag))

private theorem push_preserves (phase : Fin 8) (i : Fin 64) :
    ¬PushLocal i → (push phase.val).Preserves i := by decide +kernel +revert

/-- Push a real child in twenty-six instructions, preserving the old parent fields except
its phase and writing the entire new frame. All child fields come from actual controller words. -/
theorem exec_push {w : ℕ} (phase : Fin 8) (x : Data 64)
    (h1 : x.regs Reg.one = 1) (h7 : x.regs Reg.frameWidth = 7)
    (hw : Fits w (x.regs Reg.frame + 14)) :
    ∃ y, ExecWithin w (push phase.val) x y 26 ∧
      y.regs Reg.frame = x.regs Reg.frame + 7 ∧
      y.regs Reg.inputA = x.regs Reg.formA ∧ y.regs Reg.inputB = x.regs Reg.formB ∧
      y.regs Reg.output = x.regs Reg.product ∧ y.regs Reg.scratch = x.regs Reg.childScratch ∧
      y.regs Reg.depth = x.regs Reg.childDepth ∧ y.regs Reg.size = x.regs Reg.quarter ∧
      y.regs Reg.phase = 0 ∧
      (∀ j : Fin 7, y.mem (y.regs Reg.frame + j.val) = y.regs (field j)) ∧
      y.mem (x.regs Reg.frame + 6) = phase.val ∧
      (∀ a, a < x.regs Reg.frame + 6 ∨ x.regs Reg.frame + 14 ≤ a → y.mem a = x.mem a) ∧
      ∀ i, ¬PushLocal i → y.regs i = x.regs i := by
  refine WP.exists_execWithin_preserves (push_preserves phase) ?_
  wram_exec * [push, pushArguments]
  wram_call exec_storeFrame with y ⟨hymem, hymod, hyregs⟩
  wram_simp at hymem hymod
  exact ⟨by omega, fun hregs => ⟨by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    by regs_frame, by regs_frame, by regs_frame, by regs_frame,
    fun j => by rw [show y.regs Reg.frame = x.regs Reg.frame + 7 by regs_frame,
      hymem j, hyregs (field j) (by fin_cases j <;> decide)],
    by mem_frame, by mem_frame, hregs⟩⟩

/-- Exact child words computed by the native six-instruction buffer calculation. -/
structure ChildBuffers (p k scratch : ℕ) (x : Data 64) : Prop where
  /-- Runtime quarter length. -/
  quarter_eq : x.regs Reg.quarter = 4 ^ k * p
  /-- Actual first form buffer. -/
  formA_eq : x.regs Reg.formA = scratch
  /-- Actual second form buffer. -/
  formB_eq : x.regs Reg.formB = scratch + 4 ^ k * p
  /-- Actual child output buffer. -/
  product_eq : x.regs Reg.product = scratch + 2 * (4 ^ k * p)
  /-- Remaining scratch begins after the three real buffers. -/
  scratch_eq : x.regs Reg.childScratch = scratch + 3 * (4 ^ k * p)
  /-- Actual child depth. -/
  depth_eq : x.regs Reg.childDepth = k

/-- The low-bank operand kernels preserve every computed child-buffer register. -/
theorem ChildBuffers.of_regs_eq {p k scratch : ℕ} {x y : Data 64}
    (h : ChildBuffers p k scratch x)
    (hr : ∀ i, 50 ≤ i.val → i.val < 56 → y.regs i = x.regs i) :
    ChildBuffers p k scratch y := by regs_frame

/-- The native block derives all child buffer words and preserves the parent header/phase,
using only the original node address envelope for every arithmetic fit. -/
theorem exec_locateChild_header {w p k a b out scratch frames frame : ℕ}
    (x : Data 64) (hx : NodeHeader p (k + 1) a b out scratch frames frame x)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (haddr : Fits w (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin w locateChild x y 6 ∧
      NodeHeader p (k + 1) a b out scratch frames frame y ∧
      ChildBuffers p k scratch y ∧ y.mem = x.mem ∧
      ∀ i, i.val < 50 → y.regs i = x.regs i := by
  have hsize : 4 ^ (k + 1) * p = 4 * (4 ^ k * p) := by rw [pow_succ]; ring
  have hq : x.regs Reg.size / 4 = 4 ^ k * p := by rw [hx.size_eq, hsize]; omega
  have := hl.scratch_before
  obtain ⟨y, hy, hm, hquarter, ha, hb, hp, hs, hd, hr⟩ :=
    exec_locateChild (w := w) x hx.one_eq hx.four_eq <|
      by
        rw [hx.scratch_eq, hx.size_eq, hx.depth_eq]
        wram_omega
  exact ⟨y, hy, by regs_frame,
    ⟨hquarter.trans hq, by rw [ha, hx.scratch_eq], by rw [hb, hx.scratch_eq, hq],
      by rw [hp, hx.scratch_eq, hq], by rw [hs, hx.scratch_eq, hq], by rw [hd, hx.depth_eq]; omega⟩,
    hm, fun i hi => hr i (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)⟩

/-- Produce two actual operand forms and a complete child frame. Every form, argument,
pointer, store and push instruction is charged, including single-quadrant copies. -/
theorem exec_prepare {w p k A B a b out scratch frames frame a₁ a₂ b₁ b₂ : ℕ}
    (phase : Fin 7) (asign bsign : ℤ) (x : Data 64) (u v : ℕ → ℤ)
    (hx : NodeHeader p (k + 1) a b out scratch frames frame x)
    (hc : ChildBuffers p k scratch x)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (ha₁ : a₁ < 4) (ha₂ : a₂ < 4) (hb₁ : b₁ < 4) (hb₂ : b₂ < 4)
    (hu : ∀ i < 4 ^ (k + 1) * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ (k + 1) * p, (v i).natAbs ≤ B)
    (hleft : ∀ i < 4 ^ (k + 1) * p, x.mem (a + i) = encode (u i))
    (hright : ∀ i < 4 ^ (k + 1) * p, x.mem (b + i) = encode (v i))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B (k + 1) : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin (w + 2)
        (prepare (phase.val + 1) a₁ a₂ asign b₁ b₂ bsign) x y (52 * (4 ^ k * p) + 50) ∧
      NodeReady p k scratch (scratch + 4 ^ k * p) (scratch + 2 * (4 ^ k * p))
        (scratch + 3 * (4 ^ k * p)) frames (frame + 7) y ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + j) = encode
        (if asign = 0 then u (a₁ * (4 ^ k * p) + j) else if asign < 0 then
          u (a₁ * (4 ^ k * p) + j) - u (a₂ * (4 ^ k * p) + j)
          else u (a₁ * (4 ^ k * p) + j) + u (a₂ * (4 ^ k * p) + j))) ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + 4 ^ k * p + j) = encode
        (if bsign = 0 then v (b₁ * (4 ^ k * p) + j) else if bsign < 0 then
          v (b₁ * (4 ^ k * p) + j) - v (b₂ * (4 ^ k * p) + j)
          else v (b₁ * (4 ^ k * p) + j) + v (b₂ * (4 ^ k * p) + j))) ∧
      y.mem (frame + 6) = phase.val + 1 ∧
      ∀ q, (q < scratch ∨ scratch + 2 * (4 ^ k * p) ≤ q) →
        (q < frame + 6 ∨ frame + 14 ≤ q) → y.mem q = x.mem q := by
  let q := 4 ^ k * p
  have hsize : 4 ^ (k + 1) * p = 4 * q := by dsimp [q]; rw [pow_succ]; ring
  obtain ⟨-, habefore, hbbefore, -, hsbefore, hfbefore, -, -⟩ := hl
  rw [hsize] at hu hv hleft hright habefore hbbefore hsbefore
  rw [← hx.inputA_eq] at hleft
  unfold addressBound at haddr
  have hfitA := hmag.of_natAbs_le <|
    (Int.natAbs_natCast _).trans_le (forms_le_magnitudeBound p A B (k + 1)).1
  have hfitB := hmag.of_natAbs_le <|
    (Int.natAbs_natCast _).trans_le (forms_le_magnitudeBound p A B (k + 1)).2
  apply WP.exists_execWithin
  unfold prepare
  wram_call (exec_form Reg.inputA Reg.formA asign _ u (A := A)) with
    s ⟨leftValues, leftFrame, leftRegs⟩
  rw [hc.formA_eq] at leftValues leftFrame
  have hright' : ∀ i < 4 * q, s.mem (s.regs Reg.inputB + i) = encode (v i) := fun i hi => by
    rw [show s.regs Reg.inputB = b by regs_frame, leftFrame _ (Or.inl (by omega))]
    exact hright i hi
  wram_call (exec_form Reg.inputB Reg.formB bsign _ v (A := B)) with
    r ⟨rightValues, rightFrame, rightRegs⟩
  rw [show s.regs Reg.formB = scratch + q by regs_frame] at rightValues rightFrame
  wram_call (exec_push phase.succ) with
    y ⟨hyf, hya, hyb, hyo, hys, hyd, hysz, hyp, hywords, hyparent, hyframe, hyregs⟩
  rw [show r.regs Reg.frame = frame by regs_frame] at hyframe hyparent
  exact ⟨by omega,
    ⟨by regs_frame, hyp,
      by simpa only [show y.regs Reg.frame = frame + 7 by regs_frame] using hywords⟩,
    fun j hj => by mem_frame, fun j hj => by mem_frame, by mem_frame, by mem_frame⟩

/-- Each static child dispatch produces exactly the operand pair of the existing finite
Strassen recurrence. Its readiness and input meanings follow from the two real form loops
and frame push; no precomputed operand array is assumed. -/
theorem exec_prepareChild {w p k A B a b out scratch frames frame : ℕ}
    (phase : Fin 7) (x : Data 64) (u v : ℕ → ℤ)
    (hx : NodeHeader p (k + 1) a b out scratch frames frame x)
    (hc : ChildBuffers p k scratch x)
    (hl : NodeLayout p (k + 1) a b out scratch frames frame)
    (hu : ∀ i < 4 ^ (k + 1) * p, (u i).natAbs ≤ A)
    (hv : ∀ i < 4 ^ (k + 1) * p, (v i).natAbs ≤ B)
    (hleft : ∀ i < 4 ^ (k + 1) * p, x.mem (a + i) = encode (u i))
    (hright : ∀ i < 4 ^ (k + 1) * p, x.mem (b + i) = encode (v i))
    (hmag : GenericRAM.Signed.Fits w (magnitudeBound p A B (k + 1) : ℤ))
    (haddr : Fits (w + 2) (addressBound frames frame (k + 1))) :
    ∃ y, ExecWithin (w + 2) (prepareChild phase) x y (52 * (4 ^ k * p) + 50) ∧
      NodeReady p k scratch (scratch + 4 ^ k * p) (scratch + 2 * (4 ^ k * p))
        (scratch + 3 * (4 ^ k * p)) frames (frame + 7) y ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + j) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.leftOperand p k u phase j)) ∧
      (∀ j < 4 ^ k * p, y.mem (scratch + 4 ^ k * p + j) = encode
        (Cslib.Algorithms.MatrixMultiplication.Strassen.rightOperand p k v phase j)) ∧
      y.mem (frame + 6) = phase.val + 1 ∧
      ∀ q, (q < scratch ∨ scratch + 2 * (4 ^ k * p) ≤ q) →
        (q < frame + 6 ∨ frame + 14 ≤ q) → y.mem q = x.mem q := by
  have h (ph : Fin 7) (as bs : ℤ) {a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ < 4 := by decide)
      (ha₂ : a₂ < 4 := by decide) (hb₁ : b₁ < 4 := by decide) (hb₂ : b₂ < 4 := by decide) :=
    exec_prepare ph as bs x u v hx hc hl ha₁ ha₂ hb₁ hb₂ hu hv hleft hright hmag haddr
  fin_cases phase <;> simp only [prepareChild]
  all_goals first
    | exact h 0 1 1 | exact h 1 1 0 | exact h 2 0 (-1) | exact h 3 0 (-1) | exact h 4 1 0
    | exact h 5 (-1) 1 | exact h 6 (-1) 1

end Cslib.Algorithms.WordRAM.Strassen
