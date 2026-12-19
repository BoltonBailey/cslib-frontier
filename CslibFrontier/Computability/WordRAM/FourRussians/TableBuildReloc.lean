/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate
public import CslibFrontier.Init
import CslibFrontier.Computability.WordRAM.BoundedAllocation
public import CslibFrontier.Computability.WordRAM.FourRussians.Expand
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.UpdateSimp

/-!
# Scratch-Relocated Evaluation

Implements runtime scratch-base relocation for `Cslib.WordRAM.FourRussians.ofProgramCode`,
composing `Cslib.WordRAM.readAt` and `Cslib.WordRAM.writeAt` from
`CslibFrontier/Computability/WordRAM/Allocation.lean` (using their frontier-bounded specs from
`CslibFrontier/Computability/WordRAM/BoundedAllocation.lean`) with scratch-address reset.

## Main definitions

* `Cslib.WordRAM.FourRussians.relocateEvalCode`: relocates all loads and stores of
  `Cslib.WordRAM.FourRussians.ofProgramCode p` by a runtime scratch base register `rScrBase`,
  leaving all memory outside `[scrBase, scrBase + 2 ^ w₀)` unchanged.

## Main results

* `Cslib.WordRAM.FourRussians.initPair_bounded`,
  `Cslib.WordRAM.FourRussians.initPairMem_eq`,
  `Cslib.WordRAM.FourRussians.relocateEvalCode_not_readsWidth`,
  `Cslib.WordRAM.FourRussians.relocateEvalCode_execBounded`,
  `Cslib.WordRAM.FourRussians.relocateDispatchStep_next_execBounded`,
  `Cslib.WordRAM.FourRussians.relocateDispatchStep_halt_execBounded`: initial-pair
  boundedness, memory-slice equality, width-independence, and bounded relocated execution of
  `relocateEvalCode p` (within `3 * ((2 * p.length + 6) * t)`) and single-step `dispatchList 0 p`
  (within `3 * (2 * p.length + 3)`), admitting `p.length ≤ 2 ^ w` (`1 ≤ w`) and slices reaching
  `scrBase + 2 ^ w₀ ≤ 2 ^ w`.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM

attribute [local grind =] Data.set_regs_of_eq Data.set_regs_of_ne

/-- Relocate `.load` and `.store` operations of `ofProgramCode p` by adding register `rScrBase`
(`r_p + 3`), using `rAddr` (`r_p + 4`, kept `0` on entry and exit) as scratch address register. -/
@[expose] def relocateEvalOp (r_p : ℕ) : Op .standard (r_p + 3) → Code .standard (r_p + 5)
  | .load d a =>
    let lift := Fin.castAdd 2
    let rScrBase : Fin (r_p + 5) := ⟨r_p + 3, by omega⟩
    let rAddr : Fin (r_p + 5) := ⟨r_p + 4, by omega⟩
    .seq (readAt rAddr (lift d) rScrBase (lift a)) (.op (.const rAddr 0))
  | .store a s =>
    let lift := Fin.castAdd 2
    let rScrBase : Fin (r_p + 5) := ⟨r_p + 3, by omega⟩
    let rAddr : Fin (r_p + 5) := ⟨r_p + 4, by omega⟩
    .seq (writeAt rAddr rScrBase (lift a) (lift s)) (.op (.const rAddr 0))
  | o => .op (o.rename (Fin.castAdd 2))

/-- Structured Word-RAM evaluation wrapper that runs `ofProgramCode p` inside caller memory
slice `[rScrBase, rScrBase + 2 ^ w₀)` without modifying memory outside that slice. -/
def relocateEvalCode {r_p : ℕ} (p : Program .standard r_p) : Code .standard (r_p + 5) :=
  expandCode (relocateEvalOp r_p) (Fin.castAdd 2) (ofProgramCode p)

/-- Relocating a width-blind operator preserves width-blindness. -/
theorem relocateEvalOp_not_readsWidth {r_p : ℕ} {o : Op .standard (r_p + 3)}
    (ho : ¬o.ReadsWidth) : ¬(relocateEvalOp r_p o).ReadsWidth := by
  cases o with
  | load | store => simp [relocateEvalOp, readAt, writeAt, Code.ReadsWidth, Op.ReadsWidth, Op.bin]
  | const | copy => simp [relocateEvalOp, Code.ReadsWidth, Op.ReadsWidth, Op.rename]
  | alu => exact ho

theorem relocateEvalCode_not_readsWidth {r_p : ℕ} {p : Program .standard r_p}
    (hp : ¬p.ReadsWidth) : ¬(relocateEvalCode p).ReadsWidth :=
  expandCode_not_readsWidth (fun _ => relocateEvalOp_not_readsWidth)
    (ofProgramCode_not_readsWidth hp)

/-- The initial Word-RAM state `Data.init [k, xVal]` (zeroed registers and memory input slice
`[2, k, xVal]`) is word-bounded at width `cMax * (k + 1)` whenever `2 ≤ cMax` and
`xVal < 2 ^ k`. -/
theorem initPair_bounded {r cMax k xVal : ℕ} (hc2 : 2 ≤ cMax) (hx : xVal < 2 ^ k) :
    (Data.init (r := r) [k, xVal]).Bounded (cMax * (k + 1)) := by
  have h2 : 2 ≤ cMax * (k + 1) := hc2.trans (Nat.le_mul_of_pos_right cMax (Nat.succ_pos k))
  have hk : k ≤ cMax * (k + 1) :=
    (Nat.le_add_right k 1).trans (Nat.le_mul_of_pos_left (k + 1) (by omega))
  refine Data.Bounded.init ⟨(by decide : 2 < 2 ^ 2).trans_le (Nat.pow_le_pow_right two_pos h2),
    fun v hv => ?_⟩
  rcases List.mem_cons.mp hv with rfl | hv'
  · exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos hk)
  · rw [List.mem_singleton.mp hv']
    exact hx.trans_le (Nat.pow_le_pow_right two_pos hk)

/-- Writing `[2, k, xVal]` at `[scrBase, scrBase + 3)` into zeroed scratch memory `baseMem`
(zero on `[scrBase, hi)`) produces `Data.init (r := r_p) [k, xVal]` below `hi`, zeros on
`[scrBase + 3, hi)`, and preserves `baseMem` outside `[scrBase, hi)` when `scrBase + 3 ≤ hi`. -/
theorem initPairMem_eq {r_p : ℕ} {mem baseMem : ℕ → ℕ} {scrBase k xVal hi : ℕ}
    (hmem : mem = Function.update (Function.update (Function.update baseMem scrBase 2)
      (scrBase + 1) k) (scrBase + 2) xVal)
    (hzero : ∀ a, scrBase ≤ a → a < hi → baseMem a = 0) (hhi : scrBase + 3 ≤ hi) :
    (∀ a, scrBase + a < hi → mem (scrBase + a) = (Data.init (r := r_p) [k, xVal]).mem a) ∧
      (∀ a, scrBase + 3 ≤ a → a < hi → mem a = 0) ∧
      (∀ a, a < scrBase ∨ hi ≤ a → mem a = baseMem a) := by
  refine ⟨fun a ha => ?_, fun a ha1 ha2 => ?_, fun a ha => ?_⟩
  · rcases a with _ | _ | _ | a'
    · simp only [Nat.add_zero, Data.init_mem_zero, List.length_cons, List.length_nil]
      update_simp [hmem]
    · simp only [Data.init_mem_succ, List.getD_cons_zero]
      update_simp [hmem]
    · simp only [Data.init_mem_succ, List.getD_cons_succ, List.getD_cons_zero]
      update_simp [hmem]
    · update_simp [hmem]
      rw [hzero _ (by omega) ha]
      simp only [Data.init_mem_succ, List.getD_cons_succ, List.getD_nil]
  · update_simp [hmem]
    exact hzero a (by omega) ha2
  · update_simp [hmem]

private def relocEvalEmb {r_p : ℕ} (scrBase len : ℕ) (baseMem : ℕ → ℕ)
    (u : Data (r_p + 3)) : Data (r_p + 5) :=
  { embedData ![scrBase, 0] u with
    mem := fun a => if scrBase ≤ a ∧ a < scrBase + len then u.mem (a - scrBase) else baseMem a }

@[local grind =]
private theorem relocEvalEmb_mem {r_p : ℕ} (scrBase len : ℕ) (baseMem : ℕ → ℕ)
    (u : Data (r_p + 3)) (a : ℕ) :
    (relocEvalEmb scrBase len baseMem u).mem a =
      if scrBase ≤ a ∧ a < scrBase + len then u.mem (a - scrBase) else baseMem a := rfl

private theorem relocEvalEmb_set_regs {r_p : ℕ} (scrBase len : ℕ) (baseMem : ℕ → ℕ)
    (u : Data (r_p + 3)) (d : Fin (r_p + 3)) (v : ℕ) :
    (relocEvalEmb scrBase len baseMem u).set (Fin.castAdd 2 d) v =
      relocEvalEmb scrBase len baseMem (u.set d v) :=
  Data.ext (congrArg Data.regs (embedData_set ![scrBase, 0] u d v)).symm rfl

private theorem relocEvalEmb_reset_addr {r_p scrBase len addr : ℕ} {baseMem : ℕ → ℕ}
    {u : Data (r_p + 3)} :
    let rAddr : Fin (r_p + 5) := Fin.natAdd (r_p + 3) (1 : Fin 2)
    ((relocEvalEmb scrBase len baseMem u).set rAddr addr).set rAddr 0 =
      relocEvalEmb scrBase len baseMem u := by
  refine Data.ext (funext fun reg => ?_) rfl
  have hr0 : (relocEvalEmb scrBase len baseMem u).regs (Fin.natAdd (r_p + 3) (1 : Fin 2)) = 0 := by
    simp [relocEvalEmb]
  grind

private theorem relocEval_const0_seq {r_p w L : ℕ} (c₁ : Code .standard (r_p + 5))
    {x₀ s₁ y : Data (r_p + 5)} (h12 : ExecBounded w L c₁ x₀ s₁ 2)
    (heq : s₁.set (Fin.natAdd (r_p + 3) (1 : Fin 2)) 0 = y) :
    ExecBounded w L (.seq c₁ (.op (.const (Fin.natAdd (r_p + 3) (1 : Fin 2)) 0))) x₀ y 3 :=
  h12.seq (heq ▸ (ExecBounded.const (fits_zero w) :
    ExecBounded (B := .standard) w L (.op (.const (Fin.natAdd (r_p + 3) (1 : Fin 2)) 0)) s₁
      (s₁.set (Fin.natAdd (r_p + 3) (1 : Fin 2)) 0) 1))

private theorem relocEvalEmb_store_eq {r_p scrBase len : ℕ} {baseMem : ℕ → ℕ}
    {u : Data (r_p + 3)} {a s : Fin (r_p + 3)} (ha : u.regs a < len) :
    let x₀ := relocEvalEmb scrBase len baseMem u
    let rAddr : Fin (r_p + 5) := Fin.natAdd (r_p + 3) (1 : Fin 2)
    ((x₀.set rAddr (scrBase + u.regs a)).write (scrBase + u.regs a) (u.regs s)).set rAddr 0 =
      relocEvalEmb scrBase len baseMem (u.write (u.regs a) (u.regs s)) := by
  intro x₀ rAddr
  refine Data.ext (show ((x₀.set rAddr (scrBase + u.regs a)).set rAddr 0).regs = x₀.regs from
      congrArg Data.regs relocEvalEmb_reset_addr) (funext fun b => ?_)
  simp only [x₀, relocEvalEmb_mem, Data.set_mem, Data.write_mem, Function.update_apply]
  grind

private theorem relocEvalOp_execBounded {r_p w L scrBase len : ℕ} (baseMem : ℕ → ℕ)
    (hbound : len = 0 ∨ scrBase + len ≤ L) (htop : len = 0 ∨ scrBase + len ≤ 2 ^ w)
    (o : Op .standard (r_p + 3)) (u u' : Data (r_p + 3))
    (hb : o.BoundedAccess len u) (ho : o.eval w u = some u') :
    ExecBounded w L (relocateEvalOp r_p o)
      (relocEvalEmb scrBase len baseMem u) (relocEvalEmb scrBase len baseMem u') 3 := by
  let rScrBase : Fin (r_p + 5) := Fin.natAdd (r_p + 3) (0 : Fin 2)
  let rAddr : Fin (r_p + 5) := Fin.natAdd (r_p + 3) (1 : Fin 2)
  let x₀ := relocEvalEmb scrBase len baseMem u
  have hrAddr_ne (j : Fin (r_p + 3)) : Fin.castAdd 2 j ≠ rAddr :=
    Fin.ne_of_val_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt j.isLt))
  have hx₀_reg (i : Fin (r_p + 3)) : x₀.regs (Fin.castAdd 2 i) = u.regs i :=
    embedData_regs_castAdd ![scrBase, 0] u i
  have hsum (a : Fin (r_p + 3)) :
      x₀.regs rScrBase + x₀.regs (Fin.castAdd 2 a) = scrBase + u.regs a := by
    simp [x₀, rScrBase, relocEvalEmb]
  cases o with
  | load d a =>
    obtain rfl := Option.some.inj ho
    have hha : u.regs a < len := hb
    dsimp only [relocateEvalOp]
    refine relocEval_const0_seq _ (hsum a ▸ readAt_execBounded (w := w) (L := L)
      (tmp := rAddr) (dst := Fin.castAdd 2 d) (ptr := rScrBase) (idx := Fin.castAdd 2 a)
      (x := x₀) (by grind) (by grind [hsum a, Fits])) ?_
    have hcomm : (((x₀.set rAddr (scrBase + u.regs a)).set (Fin.castAdd 2 d)
        (x₀.mem (scrBase + u.regs a))).set rAddr 0) =
        ((x₀.set rAddr (scrBase + u.regs a)).set rAddr 0).set (Fin.castAdd 2 d)
          (x₀.mem (scrBase + u.regs a)) :=
      Data.ext (Function.update_comm (hrAddr_ne d) _ _ _) rfl
    rw [hcomm, relocEvalEmb_reset_addr, relocEvalEmb_set_regs]
    simp [x₀, relocEvalEmb, hha]
  | store a s =>
    obtain rfl := Option.some.inj ho
    have hha : u.regs a < len := hb
    dsimp only [relocateEvalOp]
    exact relocEval_const0_seq _ (hsum a ▸ hx₀_reg s ▸ writeAt_execBounded (w := w) (L := L)
      (tmp := rAddr) (ptr := rScrBase) (idx := Fin.castAdd 2 a) (src := Fin.castAdd 2 s)
      (x := x₀) (hrAddr_ne s) (by grind)
      (by grind [hsum a, Fits])) (relocEvalEmb_store_eq hha)
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp ho
    exact (relocEvalEmb_set_regs scrBase len baseMem u d v ▸
      (.const hv : ExecBounded (B := .standard) w L _ x₀ _ 1)).mono (by omega)
  | copy d s =>
    obtain rfl := Option.some.inj ho
    exact ((relocEvalEmb_set_regs scrBase len baseMem u d (u.regs s) ▸
      hx₀_reg s ▸ (.copy : ExecBounded (B := .standard) w L _ x₀ _ 1))).mono (by omega)
  | alu f d args =>
    obtain ⟨v, hf, hv, rfl⟩ := Op.eval_alu_eq_some.mp ho
    have hcomp : x₀.regs ∘ (Fin.castAdd 2 ∘ args) = u.regs ∘ args :=
      funext fun j => hx₀_reg (args j)
    exact (relocEvalEmb_set_regs scrBase len baseMem u d v ▸
      (.alu (hcomp ▸ hf) hv : ExecBounded (B := .standard) w L _ x₀ _ 1)).mono (by omega)

private theorem relocEvalEmb_cond {r_p : ℕ} (scrBase len : ℕ) (baseMem : ℕ → ℕ)
    (c : Cond (r_p + 3)) (z : Data (r_p + 3)) :
    (c.rename (Fin.castAdd 2)).Holds (relocEvalEmb scrBase len baseMem z) ↔ c.Holds z := by
  rw [Cond.holds_rename]
  cases c <;> simp only [Cond.Holds, Data.comap_regs, relocEvalEmb, embedData_regs_castAdd]

private theorem relocEvalEmb_init {r_p : ℕ} (scrBase len pc halt out : ℕ) (baseMem : ℕ → ℕ)
    (d : Data r_p) (hmem : ∀ a < len, baseMem (scrBase + a) = d.mem a) :
    relocEvalEmb scrBase len baseMem (embedData ![pc, halt, out] d) =
      { embedData ![scrBase, 0] (embedData ![pc, halt, out] d) with mem := baseMem } := by
  refine Data.ext rfl (funext fun a => ?_)
  have := hmem (a - scrBase)
  grind

/-- Run `relocateEvalCode p` on caller memory `baseMem` with `[scrBase, scrBase + 2 ^ w₀)`
initialized to `d.mem` within `3 * ((2 * p.length + 6) * t)` instructions. Only addresses inside
`[scrBase, scrBase + 2 ^ w₀)` may be modified; admits `p.length ≤ 2 ^ w` (`1 ≤ w`) and slices
reaching `scrBase + 2 ^ w₀ ≤ 2 ^ w`. -/
theorem relocateEvalCode_execBounded {r_p w₀ w L scrBase v t : ℕ} {p : Program .standard r_p}
    (hnw : ¬p.ReadsWidth) (hw : 1 ≤ w) (hlen : p.length ≤ 2 ^ w)
    (hbound : scrBase + 2 ^ w₀ ≤ L) (htop : scrBase + 2 ^ w₀ ≤ 2 ^ w)
    {d : Data r_p} (hd0 : d.Bounded w₀) (baseMem : ℕ → ℕ)
    (hmem : ∀ a < 2 ^ w₀, baseMem (scrBase + a) = d.mem a)
    (he : Executes w₀ p ⟨0, d⟩ v t) :
    ∃ y, ExecBounded w L (relocateEvalCode p)
        { embedData ![scrBase, 0] (embedData ![0, 0, 0] d) with mem := baseMem } y
        (3 * ((2 * p.length + 6) * t)) ∧
      (∀ a, a < scrBase ∨ scrBase + 2 ^ w₀ ≤ a → y.mem a = baseMem a) ∧
      y.regs ⟨r_p + 2, by omega⟩ = v ∧ y.regs ⟨r_p + 3, by omega⟩ = scrBase ∧
      y.regs ⟨r_p + 4, by omega⟩ = 0 ∧ ∀ j : Fin 5, Fits w (y.regs ⟨r_p + j.val, by omega⟩) := by
  have hw0 : w₀ ≤ w := (Nat.pow_le_pow_iff_right one_lt_two).mp ((Nat.le_add_left _ _).trans htop)
  have hfitBase : Fits w scrBase :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos w₀)) htop
  obtain ⟨u, hex, _, hv, hufit⟩ := ofProgramCode_execBounded hnw hw hw0 hlen hd0 he
  have hy := expandCode_execBounded (relocEvalEmb scrBase (2 ^ w₀) baseMem)
    (by omega : 1 ≤ 3) (relocEvalEmb_cond scrBase (2 ^ w₀) baseMem)
    (relocEvalOp_execBounded baseMem (Or.inr hbound) (Or.inr htop)) hex
  rw [relocEvalEmb_init scrBase (2 ^ w₀) 0 0 0 baseMem d hmem] at hy
  have hr2 : (relocEvalEmb scrBase (2 ^ w₀) baseMem u).regs ⟨r_p + 2, by omega⟩ = v := by
    simpa [relocEvalEmb] using (embedData_regs_castAdd ![scrBase, 0] u ⟨r_p + 2, by omega⟩).trans hv
  have hr3 : (relocEvalEmb scrBase (2 ^ w₀) baseMem u).regs ⟨r_p + 3, by omega⟩ = scrBase :=
    embedData_regs_natAdd ![scrBase, 0] u (0 : Fin 2)
  have hr4 : (relocEvalEmb scrBase (2 ^ w₀) baseMem u).regs ⟨r_p + 4, by omega⟩ = 0 :=
    embedData_regs_natAdd ![scrBase, 0] u (1 : Fin 2)
  refine ⟨relocEvalEmb scrBase (2 ^ w₀) baseMem u, hy, fun a ha => by grind, hr2, hr3, hr4,
    fun j => ?_⟩
  by_cases hj3 : j.val < 3
  · simpa [relocEvalEmb] using (embedData_regs_castAdd ![scrBase, 0] u ⟨r_p + j.val, by omega⟩) ▸
      hufit ⟨j.val, hj3⟩
  · rcases (by omega : j.val = 3 ∨ j.val = 4) with hj | hj
    · simpa [hj, hr3] using hfitBase
    · simp [hj, hr4, fits_zero]

/-- Execute one non-halting step of `p` via relocated `dispatchList 0 p` within
`3 * (2 * p.length + 3)` instructions, preserving memory outside `[scrBase, scrBase + 2 ^ w₀)`. -/
theorem relocateDispatchStep_next_execBounded {r_p w₀ w L scrBase pc out : ℕ}
    {p : Program .standard r_p} {d : Data r_p} {i : Instr .standard r_p} {s' : State r_p}
    (hlen : p.length ≤ 2 ^ w)
    (hbound : scrBase + 2 ^ w₀ ≤ L) (htop : scrBase + 2 ^ w₀ ≤ 2 ^ w)
    (hd0 : d.Bounded w₀) (hp : p[pc]? = some i) (hi_nw : ¬i.ReadsWidth)
    (hs' : step w₀ p ⟨pc, d⟩ = .next s') (htfit : Fits w s'.pc)
    (baseMem : ℕ → ℕ) (hmem : ∀ a < 2 ^ w₀, baseMem (scrBase + a) = d.mem a) :
    ∃ out' mem',
      ExecBounded w L
          (expandCode (relocateEvalOp r_p) (Fin.castAdd 2) (dispatchList 0 p))
          { embedData ![scrBase, 0] (embedData ![pc, 0, out] d) with mem := baseMem }
          { embedData ![scrBase, 0] (embedData ![s'.pc, 0, out'] s'.data) with mem := mem' }
          (3 * (2 * p.length + 3)) ∧
        s'.data.Bounded w₀ ∧
        (∀ a < 2 ^ w₀, mem' (scrBase + a) = s'.data.mem a) ∧
        (∀ a, a < scrBase ∨ scrBase + 2 ^ w₀ ≤ a → mem' a = baseMem a) := by
  have hw0 : w₀ ≤ w := (Nat.pow_le_pow_iff_right one_lt_two).mp ((Nat.le_add_left _ _).trans htop)
  obtain ⟨out', hbody, hd0'⟩ :=
    dispatchList_exec_next (out := out) hw0 hlen hd0 hp hi_nw hs' htfit
  have hy := expandCode_execBounded (relocEvalEmb scrBase (2 ^ w₀) baseMem)
    (by decide : 1 ≤ 3) (relocEvalEmb_cond scrBase (2 ^ w₀) baseMem)
    (relocEvalOp_execBounded baseMem (Or.inr hbound) (Or.inr htop)) hbody
  rw [relocEvalEmb_init scrBase (2 ^ w₀) pc 0 out baseMem d hmem] at hy
  refine ⟨out', (relocEvalEmb scrBase (2 ^ w₀) baseMem (embedData ![s'.pc, 0, out'] s'.data)).mem,
    hy, hd0', fun a ha => by simp [relocEvalEmb, ha], fun a ha => by grind⟩

/-- Execute one halting step of `p` via relocated `dispatchList 0 p` within
`3 * (2 * p.length + 3)` instructions, leaving memory unchanged and setting `[0, 1, v]`. -/
theorem relocateDispatchStep_halt_execBounded {r_p w₀ w L scrBase pc out v : ℕ}
    {p : Program .standard r_p} {d : Data r_p}
    (hw : 1 ≤ w) (hw0 : w₀ ≤ w) (hlen : p.length ≤ 2 ^ w) (hd0 : d.Bounded w₀)
    (hhalt : step w₀ p ⟨pc, d⟩ = .halt v) (baseMem : ℕ → ℕ) :
    ExecBounded w L
        (expandCode (relocateEvalOp r_p) (Fin.castAdd 2) (dispatchList 0 p))
        { embedData ![scrBase, 0] (embedData ![pc, 0, out] d) with mem := baseMem }
        { embedData ![scrBase, 0] (embedData ![0, 1, v] d) with mem := baseMem }
        (3 * (2 * p.length + 3)) ∧
      Fits w v := by
  obtain ⟨hbody, hfv⟩ := dispatchList_exec_halt (L := 0) (out := out) hw hw0 hlen hd0 hhalt
  have hy := expandCode_execBounded (relocEvalEmb scrBase 0 baseMem)
    (by decide : 1 ≤ 3) (relocEvalEmb_cond scrBase 0 baseMem)
    (relocEvalOp_execBounded (L := L) baseMem (Or.inl rfl) (Or.inl rfl)) hbody
  have hmem0 : ∀ a < 0, baseMem (scrBase + a) = d.mem a := fun _ ha => absurd ha (Nat.not_lt_zero _)
  rw [relocEvalEmb_init scrBase 0 pc 0 out baseMem d hmem0,
    relocEvalEmb_init scrBase 0 0 1 v baseMem d hmem0] at hy
  exact ⟨hy, hfv⟩

end Cslib.WordRAM.FourRussians
