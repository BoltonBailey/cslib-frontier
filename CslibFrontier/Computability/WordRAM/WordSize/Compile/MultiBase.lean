/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Compile.Limbs
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega

/-!
# Multi-limb register layout, scratch transfers, and condition compiler

Register layout (`multiRegs`, `multiLimb`, `multiLimbList`, `scratchEmbed`, `scratchSlice`),
multi-limb simulation invariant (`MultiRel`), scratch transfer helpers (`copyToScratch`,
`copyFromScratch`, `runBinaryLimb`), and multi-limb condition evaluation (`compileCondMulti`).

## Main definitions

* `Cslib.WordRAM.WordSize.multiScratchCount`, `multiRegs`, `multiLimb`, `multiLimbList`,
  `multiBaseReg`, `multiWidthReg`, `multiCondReg`, `multiOneReg`, `multiScratch`, `scratchEmbed`,
  `scratchSlice`, `copyToScratch`, `copyFromScratch`, `multiStepFactor`, `MultiRel`,
  `multiEncodeRegs`, `runBinaryLimb`, `compileCondMulti`.

## Main results

* `scratchEmbed_injective`, `extend_scratchEmbed_of_mem`, `extend_scratchEmbed_of_outside`,
  `multiLimb_lt`, `multiLimb_injective`, `multiLimb_ne_of_ne`, `multiLimb_div_mod`,
  `multiEncodeRegs_fits`, `multiEncodeRegs_multiRel`, `multiRel_frame_ge`, `multiRel_set_of_ge`,
  `copyToScratch_exec`, `copyFromScratch_exec`, `comap_slice_map`, `extend_slice_map`,
  `runBinaryLimb_exec`, `compileCondMulti_execBounded`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_cons value_congr value_eq_zero_of_forall
  one_lt_radix radix_sq_le radix_fits)
open Cslib.WordRAM.Multiword.Workspace (total carry base zero IsDigit digit_ne)
open Cslib.WordRAM.Multiword.Schoolbook (registers registers_bounds nodup_registers)
open Cslib.WordRAM.Multiword.Exact

/-! ## Section 4: Multi-limb general / shrinking path (`w₁ ≤ C * w₂`, `2 ≤ w₂`) -/

/-- Scratch register count shared by every multi-limb subroutine of limb width `d`. -/
@[wram_arith] abbrev multiScratchCount (d : ℕ) : ℕ := 7 * d + 14

/-- Total physical registers for `r` logical registers stored as `d` half-word limbs each. -/
@[wram_arith] abbrev multiRegs (r d : ℕ) : ℕ := r * d + 4 + multiScratchCount d

/-- Physical register storing limb `k` (little-endian) of logical register `i`. -/
abbrev multiLimb (r d : ℕ) (i : Fin r) (k : Fin d) : Fin (multiRegs r d) :=
  ⟨i.val * d + k.val, by
    have : (i.val + 1) * d ≤ r * d := Nat.mul_le_mul_right d i.isLt
    rw [Nat.add_one_mul] at this
    grind⟩

/-- Little-endian list of the `d` limb registers backing logical register `i`. -/
abbrev multiLimbList (r d : ℕ) (i : Fin r) : List (Fin (multiRegs r d)) :=
  List.ofFn (multiLimb r d i)

/-- Physical register storing packed-memory anchor `base` on the multi-limb path. -/
abbrev multiBaseReg (r d : ℕ) : Fin (multiRegs r d) := ⟨r * d, by grind⟩

/-- Physical register storing logical width `w₁` on the multi-limb path. -/
abbrev multiWidthReg (r d : ℕ) : Fin (multiRegs r d) := ⟨r * d + 1, by grind⟩

/-- Physical register receiving the Boolean condition flag (`0` or `1`) in `compileCondMulti`. -/
abbrev multiCondReg (r d : ℕ) : Fin (multiRegs r d) := ⟨r * d + 2, by grind⟩

/-- Physical register set to `1` alongside `multiCondReg` by `compileCondMulti`. -/
abbrev multiOneReg (r d : ℕ) : Fin (multiRegs r d) := ⟨r * d + 3, by grind⟩

/-- Scratch window of `multiScratchCount d` registers disjoint from all logical limbs and control
registers. -/
abbrev multiScratch (r d : ℕ) (k : Fin (multiScratchCount d)) : Fin (multiRegs r d) :=
  ⟨r * d + 4 + k.val, by grind⟩

/-- Embed an `m`-register multi-limb subroutine prefix (`m ≤ multiScratchCount d`) into the
scratch window of `multiRegs r d`. -/
abbrev scratchEmbed (r d m : ℕ) (hm : m ≤ 7 * d + 14) : Fin m → Fin (multiRegs r d) :=
  fun k => ⟨r * d + 4 + k.val, by grind⟩

/-- `scratchEmbed r d m hm` is injective. -/
theorem scratchEmbed_injective (r d m : ℕ) (hm : m ≤ 7 * d + 14) :
    Function.Injective (scratchEmbed r d m hm) :=
  fun _ _ h => Fin.ext (by grind)

/-- Reading inside the embedded scratch window (`r * d + 4 ≤ j < r * d + 4 + m`) after
`Data.extend` returns the subroutine register at offset `j - (r * d + 4)`. -/
@[scoped grind =] theorem extend_scratchEmbed_of_mem {r d m : ℕ} (hm : m ≤ 7 * d + 14)
    (z : Data m) (x : Data (multiRegs r d)) {j : Fin (multiRegs r d)}
    (hlo : r * d + 4 ≤ j.val) (hhi : j.val < r * d + 4 + m) :
    (z.extend (scratchEmbed r d m hm) x).regs j = z.regs ⟨j.val - (r * d + 4), by omega⟩ := by
  have heq : j = scratchEmbed r d m hm ⟨j.val - (r * d + 4), by omega⟩ := Fin.ext (by grind)
  conv_lhs => rw [heq]
  exact (scratchEmbed_injective r d m hm).extend_apply z.regs x.regs _

/-- Reading outside the embedded scratch window (`j < r * d + 4` or `r * d + 4 + m ≤ j`) after
`Data.extend` preserves the ambient register value. -/
@[scoped grind =] theorem extend_scratchEmbed_of_outside {r d m : ℕ} (hm : m ≤ 7 * d + 14)
    (z : Data m) (x : Data (multiRegs r d)) {j : Fin (multiRegs r d)}
    (hj : j.val < r * d + 4 ∨ r * d + 4 + m ≤ j.val) :
    (z.extend (scratchEmbed r d m hm) x).regs j = x.regs j :=
  Function.extend_apply' z.regs x.regs j fun ⟨_, h⟩ => by
    have := congrArg Fin.val h
    grind

/-- Every logical limb register lies strictly below index `r * d`. -/
theorem multiLimb_lt (r d : ℕ) (i : Fin r) (k : Fin d) : (multiLimb r d i k).val < r * d := by
  dsimp only [multiLimb]
  stride_omega

scoped grind_pattern multiLimb_lt => multiLimb r d i k

/-- `multiLimb r d i` is injective across the `d` limb positions. -/
theorem multiLimb_injective (r d : ℕ) (i : Fin r) : Function.Injective (multiLimb r d i) :=
  fun _ _ h => Fin.ext (by grind)

/-- Distinct logical registers occupy disjoint limb registers. -/
theorem multiLimb_ne_of_ne (r d : ℕ) {i j : Fin r} (hne : i ≠ j) (k l : Fin d) :
    multiLimb r d i k ≠ multiLimb r d j l := by
  intro h
  have hv : i.val * d + k.val = j.val * d + l.val := congrArg Fin.val h
  have hne' : i.val ≠ j.val := Fin.val_ne_of_ne hne
  stride_omega

/-- Contiguous `len`-register slice inside the scratch window of `multiRegs r d` starting at
offset `off`. -/
abbrev scratchSlice (r d off len : ℕ) (h : off + len ≤ 7 * d + 14) :
    Fin len → Fin (multiRegs r d) :=
  fun k => ⟨r * d + 4 + off + k.val, by grind⟩

private theorem scratchSlice_injective (r d off len : ℕ) (h : off + len ≤ 7 * d + 14) :
    Function.Injective (scratchSlice r d off len h) :=
  fun _ _ h => Fin.ext (by grind)

/-- Copy logical register `i`'s `d` limbs into scratch slots `off .. off + d - 1`. -/
@[expose] def copyToScratch (r d : ℕ) (i : Fin r) (off : ℕ) (h : off + d ≤ 7 * d + 14) :
    Code .exact (multiRegs r d) :=
  copyBank (multiLimb r d i) (scratchSlice r d off d h) (multiScratch r d ⟨0, by grind⟩)

/-- Copy scratch slots `off .. off + d - 1` into logical register `dst`'s `d` limbs. -/
@[expose] def copyFromScratch (r d : ℕ) (off : ℕ) (h : off + d ≤ 7 * d + 14) (dst : Fin r) :
    Code .exact (multiRegs r d) :=
  copyBank (scratchSlice r d off d h) (multiLimb r d dst) (multiScratch r d ⟨0, by grind⟩)

/-- Compiled instruction count of `copyToScratch`. -/
@[simp] theorem copyToScratch_size (r d : ℕ) (i : Fin r) (off : ℕ)
    (h : off + d ≤ 7 * d + 14) : (copyToScratch r d i off h).size = d + 1 :=
  copyBank_size _ _ _

/-- `copyToScratch` uses only register instructions. -/
theorem copyToScratch_isRegOnlyCode (r d : ℕ) (i : Fin r) (off : ℕ)
    (h : off + d ≤ 7 * d + 14) : IsRegOnlyCode (copyToScratch r d i off h) :=
  copyBank_isRegOnlyCode _ _ _

/-- `copyFromScratch` uses only register instructions. -/
theorem copyFromScratch_isRegOnlyCode (r d : ℕ) (off : ℕ) (h : off + d ≤ 7 * d + 14)
    (dst : Fin r) : IsRegOnlyCode (copyFromScratch r d off h dst) :=
  copyBank_isRegOnlyCode _ _ _

/-- Worst-case instruction dilation per source step on the multi-limb path for ratio bound `C`
(`d = 3 * C` limbs) and compile-time literal bit-length cap `maxBits` (`maxConstBits c`). -/
@[expose, wram_arith] def multiStepFactor (C maxBits : ℕ) : ℕ :=
  let d := 3 * C
  divModSteps d d + 65 * d + (4 * d + 1) * maxBits + 40

/-- Simulation invariant connecting source state `src : Data r` at width `w₁` and active prefix `S`
to multi-limb target state `tgt : Data (multiRegs r d)` at width `w₂`. -/
structure MultiRel (r d base S w₁ w₂ : ℕ) (src : Data r) (tgt : Data (multiRegs r d)) : Prop where
  /-- Target registers and memory fit in `w₂` bits. -/
  tgt_bounded : tgt.Bounded w₂
  /-- Each source register holds a `w₁`-bit word. -/
  src_regs_lt : ∀ i : Fin r, Fits w₁ (src.regs i)
  /-- Base register stores `base`. -/
  base_eq : tgt.regs (multiBaseReg r d) = base
  /-- Logical width register stores `w₁`. -/
  width_eq : tgt.regs (multiWidthReg r d) = w₁
  /-- Every logical register's `d` limbs are digits strictly below `Multiword.radix w₂`. -/
  limbs_bounded : ∀ i : Fin r, Bounded (radix w₂) tgt (multiLimbList r d i)
  /-- Every logical register's `d` little-endian digits decode to `src.regs i`. -/
  reg_eq : ∀ i : Fin r, value (radix w₂) tgt (multiLimbList r d i) = src.regs i
  /-- Target memory `[base, base + packedWords S w₁ w₂)` tightly packs `src.mem[0, S)`. -/
  packed : PackedMem base S w₁ w₂ src.mem tgt.mem

/-- `MultiRel` is preserved when memory and registers strictly below `r * d + 2` are unchanged. -/
theorem multiRel_frame_ge {r d base S w₁ w₂ : ℕ} {src : Data r}
    {x y : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) (hyb : y.Bounded w₂)
    (hregs : ∀ j : Fin (multiRegs r d), j.val < r * d + 2 → y.regs j = x.regs j)
    (hmem : y.mem = x.mem) : MultiRel r d base S w₁ w₂ src y where
  tgt_bounded := hyb
  src_regs_lt := hrel.src_regs_lt
  base_eq := (hregs _ (by simp)).trans hrel.base_eq
  width_eq := (hregs _ (by simp)).trans hrel.width_eq
  limbs_bounded i j hj := by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
    rw [hregs _ (Nat.lt_trans (multiLimb_lt r d i k) (by omega))]
    exact hrel.limbs_bounded i _ hj
  reg_eq i := (value_congr fun j hj => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
    exact hregs _ (Nat.lt_trans (multiLimb_lt r d i k) (by omega))).trans (hrel.reg_eq i)
  packed := hmem ▸ hrel.packed

attribute [local wram_arith] divModSteps

/-- `copyToScratch` copies logical register `i`'s `d` limbs into `scratchSlice r d off d h` in
`d + 1` register-only instructions, preserving memory and all registers outside that slice. -/
theorem copyToScratch_exec {r d w₂ L off : ℕ} (h : off + d ≤ 7 * d + 14) (i : Fin r)
    (x : Data (multiRegs r d)) :
    ∃ y, ExecBounded w₂ L (copyToScratch r d i off h) x y (d + 1) ∧ y.mem = x.mem ∧
      (List.ofFn (scratchSlice r d off d h)).map y.regs = (multiLimbList r d i).map x.regs ∧
      ∀ j : Fin (multiRegs r d), j.val < r * d + 4 + off ∨ r * d + 4 + off + d ≤ j.val →
        y.regs j = x.regs j := by
  obtain ⟨y, hy, hm, hout, hfr⟩ := copyBank_execBounded (multiLimb r d i) (scratchSlice r d off d h)
    (multiScratch r d ⟨0, by grind⟩) (scratchSlice_injective r d off d h)
    (fun _ _ _ => by grind) w₂ L x
  exact ⟨y, hy, hm, by simp [List.map_ofFn, Function.comp_def, hout],
    fun j hj => hfr j fun _ _ => by grind⟩

/-- Execute `copyToScratch` under `MultiRel`, preserving the relation. -/
theorem copyToScratch_rel_exec {r d base S w₁ w₂ L off : ℕ}
    (h : off + d ≤ 7 * d + 14) {src : Data r} {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) (i : Fin r) :
    ∃ y, ExecBounded w₂ L (copyToScratch r d i off h) x y (d + 1) ∧
      MultiRel r d base S w₁ w₂ src y ∧ y.mem = x.mem ∧
      (List.ofFn (scratchSlice r d off d h)).map y.regs = (multiLimbList r d i).map x.regs ∧
      ∀ j : Fin (multiRegs r d), j.val < r * d + 4 + off ∨ r * d + 4 + off + d ≤ j.val →
        y.regs j = x.regs j := by
  obtain ⟨y, hy, hm, hmap, hfr⟩ := copyToScratch_exec (w₂ := w₂) (L := L) h i x
  exact ⟨y, hy, multiRel_frame_ge hrel (hy.bounded hrel.tgt_bounded)
    (fun j hj => hfr j (.inl (by omega))) hm, hm, hmap, hfr⟩

/-- Writing any register at index `≥ r * d + 2` (condition flag, `one` slot, or scratch) preserves
`MultiRel`. -/
theorem multiRel_set_of_ge {r d base S w₁ w₂ : ℕ} {src : Data r}
    {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x)
    {j : Fin (multiRegs r d)} (hj : r * d + 2 ≤ j.val) {v : ℕ} (hv : Fits w₂ v) :
    MultiRel r d base S w₁ w₂ src (x.set j v) :=
  multiRel_frame_ge hrel (hrel.tgt_bounded.set hv) (fun _ _ => by grind) rfl

/-- Writing a single scratch register preserves `MultiRel`. -/
theorem multiRel_set_scratch {r d base S w₁ w₂ : ℕ} {src : Data r}
    {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) (k : Fin (multiScratchCount d)) {v : ℕ}
    (hv : Fits w₂ v) : MultiRel r d base S w₁ w₂ src (x.set (multiScratch r d k) v) :=
  multiRel_set_of_ge hrel (by grind) hv

/-- Updating one logical register's limb slice updates `MultiRel` accordingly. -/
theorem multiRel_update_limb {r d base S w₁ w₂ : ℕ} {src : Data r}
    {x y : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x) (dst : Fin r) {v : ℕ}
    (hv : Fits w₁ v) (hyb : y.Bounded w₂) (hym : y.mem = x.mem)
    (hfr : ∀ a : Fin (multiRegs r d), (∀ l : Fin d, multiLimb r d dst l ≠ a) → y.regs a = x.regs a)
    (hbd : Bounded (radix w₂) y (multiLimbList r d dst))
    (hval : value (radix w₂) y (multiLimbList r d dst) = v) :
    MultiRel r d base S w₁ w₂ (src.set dst v) y where
  tgt_bounded := hyb
  src_regs_lt i := by by_cases hi : i = dst <;> simp [hi, hv, hrel.src_regs_lt]
  base_eq := (hfr _ fun _ _ => by grind).trans hrel.base_eq
  width_eq := (hfr _ fun _ _ => by grind).trans hrel.width_eq
  limbs_bounded i := by
    by_cases hi : i = dst
    · subst hi
      exact hbd
    · intro j hj
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      rw [hfr _ fun l => multiLimb_ne_of_ne r d (Ne.symm hi) l k]
      exact hrel.limbs_bounded i _ hj
  reg_eq i := by
    by_cases hi : i = dst
    · subst hi
      simpa using hval
    · simpa [hi] using (value_congr fun j hj => by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
        exact hfr _ fun l => multiLimb_ne_of_ne r d (Ne.symm hi) l k).trans (hrel.reg_eq i)
  packed := hym ▸ hrel.packed

/-- `copyFromScratch` writes the `d` radix digits stored in `scratchSlice r d off d h` into logical
register `dst`, updating `MultiRel` to `src.set dst v` in `d + 1` instructions. -/
theorem copyFromScratch_exec {r d base S w₁ w₂ L off v : ℕ}
    (h : off + d ≤ 7 * d + 14) {src : Data r} {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) (dst : Fin r) (hv : Fits w₁ v)
    (hbd : Bounded (radix w₂) x (List.ofFn (scratchSlice r d off d h)))
    (hval : value (radix w₂) x (List.ofFn (scratchSlice r d off d h)) = v) :
    ∃ y, ExecBounded w₂ L (copyFromScratch r d off h dst) x y (d + 1) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
  obtain ⟨y, hy, hm, hout, hfr⟩ := copyBank_execBounded (scratchSlice r d off d h)
    (multiLimb r d dst) (multiScratch r d ⟨0, by grind⟩) (multiLimb_injective r d dst)
    (fun _ _ _ => by grind) w₂ L x
  have hmap : (multiLimbList r d dst).map y.regs =
      (List.ofFn (scratchSlice r d off d h)).map x.regs := by
    simp [List.map_ofFn, Function.comp_def, hout]
  exact ⟨y, hy, multiRel_update_limb hrel dst hv (hy.bounded hrel.tgt_bounded) hm hfr
    (bounded_of_map_eq hmap hbd) ((value_of_map_eq hmap).trans hval), hm⟩

/-- Reading a contiguous slice through `x.comap (scratchEmbed r d m hm)` matches `scratchSlice`. -/
theorem comap_slice_map {r d m off len : ℕ} (hm : m ≤ 7 * d + 14)
    (hoff : off + len ≤ m) (x : Data (multiRegs r d)) :
    (List.ofFn fun k : Fin len => (⟨off + k.val, by omega⟩ : Fin m)).map
        (x.comap (scratchEmbed r d m hm)).regs =
      (List.ofFn (scratchSlice r d off len (by omega))).map x.regs := by
  simp [List.map_ofFn, Function.comp_def, scratchEmbed, scratchSlice, Nat.add_assoc]

/-- Reading `scratchSlice` after extending along `scratchEmbed r d m hm` matches the inner slice. -/
theorem extend_slice_map {r d m off len : ℕ} (hm : m ≤ 7 * d + 14)
    (hoff : off + len ≤ m) (y : Data m) (x : Data (multiRegs r d)) :
    (List.ofFn (scratchSlice r d off len (by omega))).map
        (y.extend (scratchEmbed r d m hm) x).regs =
      (List.ofFn fun k : Fin len => (⟨off + k.val, by omega⟩ : Fin m)).map y.regs := by
  simp only [List.map_ofFn, Function.comp_def]
  congr 1 with k
  grind

/-- Lift a register-only scratch subroutine execution across `scratchEmbed`. -/
theorem execScratchRegOnly {r d m base S w₁ w₂ L T : ℕ} (hm : m ≤ 7 * d + 14)
    {sub : Code .exact m} (hreg : IsRegOnlyCode sub) {src : Data r} {x : Data (multiRegs r d)}
    {y : Data m} (hrel : MultiRel r d base S w₁ w₂ src x)
    (hex : ExecWithin w₂ sub (x.comap (scratchEmbed r d m hm)) y T) (hym : y.mem = x.mem) :
    ExecBounded w₂ L (sub.rename (scratchEmbed r d m hm)) x (y.extend (scratchEmbed r d m hm) x) T ∧
      MultiRel r d base S w₁ w₂ src (y.extend (scratchEmbed r d m hm) x) := by
  have heb := (ExecBounded.of_execWithin_regOnly (L := L) hreg hex).rename
    (scratchEmbed_injective r d m hm)
  exact ⟨heb, multiRel_frame_ge hrel (heb.bounded hrel.tgt_bounded) (fun _ _ => by grind) hym⟩

private structure CopyPairPost {r d m base S w₁ w₂ L : ℕ} (hm : m ≤ 7 * d + 14)
    (hin : 4 + d + d ≤ m) (src : Data r) (x : Data (multiRegs r d)) (i j : Fin r)
    (x₁ x₂ : Data (multiRegs r d)) : Prop where
  h₁ : ExecBounded w₂ L (copyToScratch r d i 4 (by omega)) x x₁ (d + 1)
  h₂ : ExecBounded w₂ L (copyToScratch r d j (4 + d) (by omega)) x₁ x₂ (d + 1)
  rel : MultiRel r d base S w₁ w₂ src x₂
  mem : x₂.mem = x.mem
  bddL : Bounded (radix w₂) (x₂.comap (scratchEmbed r d m hm))
    (List.ofFn fun k : Fin d => ⟨4 + k.val, by omega⟩)
  bddR : Bounded (radix w₂) (x₂.comap (scratchEmbed r d m hm))
    (List.ofFn fun k : Fin d => ⟨4 + d + k.val, by omega⟩)
  valL : value (radix w₂) (x₂.comap (scratchEmbed r d m hm))
    (List.ofFn fun k : Fin d => ⟨4 + k.val, by omega⟩) = src.regs i
  valR : value (radix w₂) (x₂.comap (scratchEmbed r d m hm))
    (List.ofFn fun k : Fin d => ⟨4 + d + k.val, by omega⟩) = src.regs j

private theorem copyPairToScratch_exec {r d m base S w₁ w₂ L : ℕ} (hm : m ≤ 7 * d + 14)
    (hin : 4 + d + d ≤ m) {src : Data r} {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) (i j : Fin r) :
    ∃ x₁ x₂, CopyPairPost (base := base) (S := S) (w₁ := w₁) (w₂ := w₂) (L := L)
      hm hin src x i j x₁ x₂ := by
  obtain ⟨x₁, h₁, hm₁, hmap₁, hfr₁⟩ :=
    copyToScratch_exec (w₂ := w₂) (L := L) (by omega : 4 + d ≤ _) i x
  obtain ⟨x₂, h₂, hm₂, hmap₂, hfr₂⟩ :=
    copyToScratch_exec (w₂ := w₂) (L := L) (by omega : 4 + d + d ≤ _) j x₁
  have hcl := (comap_slice_map hm (show 4 + d ≤ m by omega) x₂).trans
    ((List.map_congr_left fun k hk => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hk
      exact hfr₂ _ (.inl (by simp; omega))).trans hmap₁)
  have hcr := (comap_slice_map hm hin x₂).trans
    (hmap₂.trans (List.map_congr_left fun k hk => by
      obtain ⟨l, rfl⟩ := List.mem_ofFn.mp hk
      exact hfr₁ _ (.inl (Nat.lt_trans (multiLimb_lt r d j l) (by omega)))))
  have hrel₂ := multiRel_frame_ge hrel ((h₁.seq h₂).bounded hrel.tgt_bounded)
    (fun q hq => (hfr₂ q (.inl (by omega))).trans (hfr₁ q (.inl (by omega)))) (hm₂.trans hm₁)
  exact ⟨x₁, x₂, h₁, h₂, hrel₂, hm₂.trans hm₁,
    bounded_of_map_eq hcl (hrel.limbs_bounded i), bounded_of_map_eq hcr (hrel.limbs_bounded j),
    (value_of_map_eq hcl).trans (hrel.reg_eq i), (value_of_map_eq hcr).trans (hrel.reg_eq j)⟩

/-- Copy two logical registers into scratch, run a binary limb routine, and copy back. -/
@[expose] def runBinaryLimb {r d m : ℕ} (hm : m ≤ 7 * d + 14) (outOff : ℕ)
    (hout : outOff + d ≤ m) (sub : Code .exact m) (dst i j : Fin r) :
    Code .exact (multiRegs r d) :=
  .seq (copyToScratch r d i 4 (by omega)) <|
  .seq (copyToScratch r d j (4 + d) (by omega)) <|
  .seq (sub.rename (scratchEmbed r d m hm)) <|
  copyFromScratch r d outOff (by omega) dst

/-- Execute `runBinaryLimb` under `MultiRel` with exact result and framing. -/
theorem runBinaryLimb_exec {r d m base S w₁ w₂ L T outOff v : ℕ}
    (hm : m ≤ 7 * d + 14) (hin : 4 + d + d ≤ m) (hout : outOff + d ≤ m)
    {sub : Code .exact m} (hreg : IsRegOnlyCode sub) (dst i j : Fin r)
    {src : Data r} {x : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src x)
    (hv : Fits w₁ v)
    (hspec : ∀ u : Data m,
      Bounded (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + k.val, by omega⟩) →
      Bounded (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + d + k.val, by omega⟩) →
      value (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + k.val, by omega⟩) = src.regs i →
      value (radix w₂) u (List.ofFn fun k : Fin d => ⟨4 + d + k.val, by omega⟩) = src.regs j →
      ∃ z, ExecWithin w₂ sub u z T ∧
        Bounded (radix w₂) z (List.ofFn fun k : Fin d => ⟨outOff + k.val, by omega⟩) ∧
        value (radix w₂) z (List.ofFn fun k : Fin d => ⟨outOff + k.val, by omega⟩) = v ∧
        z.mem = u.mem) :
    ∃ y, ExecBounded w₂ L (runBinaryLimb hm outOff hout sub dst i j) x y (T + 3 * d + 3) ∧
      MultiRel r d base S w₁ w₂ (src.set dst v) y ∧ y.mem = x.mem := by
  obtain ⟨_, x₂, hp⟩ := copyPairToScratch_exec (L := L) hm hin hrel i j
  obtain ⟨z, hz, hzb, hzval, hzm⟩ :=
    hspec (x₂.comap (scratchEmbed r d m hm)) hp.bddL hp.bddR hp.valL hp.valR
  obtain ⟨h₃, hr₃⟩ := execScratchRegOnly (L := L) hm hreg hp.rel hz hzm
  have hext := extend_slice_map hm hout z x₂
  obtain ⟨y, h₄, hr₄, hm₄⟩ := copyFromScratch_exec (L := L) (by omega) hr₃ dst hv
    (bounded_of_map_eq hext hzb) ((value_of_map_eq hext).trans hzval)
  exact ⟨y, (hp.h₁.seq (hp.h₂.seq (h₃.seq h₄))).mono (by omega), hr₄, hm₄.trans (hzm.trans hp.mem)⟩

/-- Evaluate a source comparison condition `cond : Cond r` on the multi-limb layout, placing the
result bit (`1` iff `cond.Holds src`) in `multiCondReg r d` and `1` in `multiOneReg r d`. -/
def compileCondMulti (r d : ℕ) (cond : Cond r) : Code .exact (multiRegs r d) :=
  let (sub, i, j) := match cond with
    | .eq i j => (eqCode d, i, j)
    | .lt i j => (ltCode d, i, j)
  .seq (copyToScratch r d i 4 (by omega)) <|
  .seq (copyToScratch r d j (4 + d) (by omega)) <|
  .seq (sub.rename (scratchEmbed r d (2 * d + 5) (by omega))) <|
  .seq (.op (.copy (multiCondReg r d) (multiScratch r d ⟨4 + 2 * d, by grind⟩))) <|
  .op (.const (multiOneReg r d) 1)

/-- `compileCondMulti` is memory-free and executes within `6 * d + 5` instructions for `1 ≤ w₂`,
preserving `MultiRel` and `mem` and writing a Boolean (`≤ 1`) flag into `multiCondReg r d`. -/
theorem compileCondMulti_execBounded {r d base S w₁ w₂ L : ℕ} (hw₂ : 1 ≤ w₂)
    (cond : Cond r) {src : Data r} {x : Data (multiRegs r d)}
    (hrel : MultiRel r d base S w₁ w₂ src x) :
    ∃ y, ExecBounded w₂ L (compileCondMulti r d cond) x y (6 * d + 5) ∧
      MultiRel r d base S w₁ w₂ src y ∧ y.mem = x.mem ∧
      y.regs (multiOneReg r d) = 1 ∧ y.regs (multiCondReg r d) ≤ 1 ∧
      (y.regs (multiCondReg r d) = 1 ↔ cond.Holds src) := by
  let run (sub : Code .exact (2 * d + 5)) (hreg : IsRegOnlyCode sub) (i j : Fin r) (P : Prop)
      (hspec : ∀ u : Data (2 * d + 5), Bounded (radix w₂) u (cmpLeft d) →
        Bounded (radix w₂) u (cmpRight d) →
        value (radix w₂) u (cmpLeft d) = src.regs i →
        value (radix w₂) u (cmpRight d) = src.regs j →
        ∃ z, ExecWithin w₂ sub u z (4 * d + 1) ∧ z.regs (cmpOut d) ≤ 1 ∧
          (z.regs (cmpOut d) = 1 ↔ P) ∧ z.mem = u.mem) :
      ∃ y, ExecBounded w₂ L
          (.seq (copyToScratch r d i 4 (by omega)) <|
           .seq (copyToScratch r d j (4 + d) (by omega)) <|
           .seq (sub.rename (scratchEmbed r d (2 * d + 5) (by omega))) <|
           .seq (.op (.copy (multiCondReg r d) (multiScratch r d ⟨4 + 2 * d, by wram_omega⟩))) <|
           .op (.const (multiOneReg r d) 1)) x y (6 * d + 5) ∧
        MultiRel r d base S w₁ w₂ src y ∧ y.mem = x.mem ∧
        y.regs (multiOneReg r d) = 1 ∧ y.regs (multiCondReg r d) ≤ 1 ∧
        (y.regs (multiCondReg r d) = 1 ↔ P) := by
    let hm : 2 * d + 5 ≤ 7 * d + 14 := by omega
    obtain ⟨_, x₂, hp⟩ := copyPairToScratch_exec (L := L) hm (by omega) hrel i j
    obtain ⟨z, hz, hzle, hziff, hzm⟩ := hspec _ hp.bddL hp.bddR hp.valL hp.valR
    obtain ⟨h₃, hr₃⟩ := execScratchRegOnly (L := L) hm hreg hp.rel hz hzm
    have hc_eq : (z.extend (scratchEmbed r d (2 * d + 5) hm) x₂).regs
        (multiScratch r d ⟨4 + 2 * d, by grind⟩) = z.regs (cmpOut d) := by grind
    have h4 := copyEq (w := w₂) (L := L) (d := multiCondReg r d) hc_eq
    have h5 : ExecBounded (B := .exact) w₂ L (.op (.const (multiOneReg r d) 1)) _
        (((z.extend (scratchEmbed r d (2 * d + 5) hm) x₂).set (multiCondReg r d)
          (z.regs (cmpOut d))).set (multiOneReg r d) 1) 1 := ExecBounded.const (by fits)
    have hr4 := multiRel_set_of_ge hr₃ (j := multiCondReg r d) (by grind)
      (hc_eq ▸ hr₃.tgt_bounded.1 (multiScratch r d ⟨4 + 2 * d, by grind⟩))
    have hr45 := multiRel_set_of_ge hr4 (j := multiOneReg r d) (v := 1) (by grind) (by fits)
    exact ⟨_, (hp.h₁.seq (hp.h₂.seq (h₃.seq (h4.seq h5)))).mono (by omega),
      hr45, hzm.trans hp.mem, by grind, by grind, by grind⟩
  cases cond with
  | eq i j =>
    exact run (eqCode d) (eqCode_isRegOnlyCode d) i j (src.regs i = src.regs j)
      fun u ha hb hva hvb => by
        obtain ⟨z, hz, hle, hiff, hrest⟩ := eqCode_exec hw₂ d u ha hb
        exact ⟨z, hz.mono (by omega), hle, by simpa [hva, hvb] using hiff, hrest.1⟩
  | lt i j =>
    exact run (ltCode d) (ltCode_isRegOnlyCode d) i j (src.regs i < src.regs j)
      fun u ha hb hva hvb => by
        obtain ⟨z, hz, hle, hiff, hrest⟩ := ltCode_exec d u ha hb
        exact ⟨z, hz, hle, by simpa [hva, hvb] using hiff, hrest.1⟩

/-- Recover the logical register index and limb offset encoded by `multiLimb r d i k`. -/
theorem multiLimb_div_mod (r d : ℕ) (i : Fin r) (k : Fin d) :
    (multiLimb r d i k).val / d = i.val ∧ (multiLimb r d i k).val % d = k.val := by
  have := k.isLt
  dsimp only [multiLimb]
  stride_omega

/-- Canonical multi-limb register value at index `q` encoding `srcRegs` (`d` radix-`w₂` digits per
register), target base `base` at `r * d`, logical width `w₁` at `r * d + 1`, and `0` elsewhere. -/
@[expose] def multiEncodeRegs (r d base w₁ w₂ : ℕ) (srcRegs : Fin r → ℕ) (q : ℕ) : ℕ :=
  if h : q < r * d then
    (srcRegs ⟨q / d, Nat.div_lt_of_lt_mul (Nat.mul_comm r d ▸ h)⟩ /
      radix w₂ ^ (q % d)) % radix w₂
  else if q = r * d then base
  else if q = r * d + 1 then w₁
  else 0

/-- Every entry of `multiEncodeRegs` fits in `w₂` bits once `base` and `w₁` do. -/
theorem multiEncodeRegs_fits {r d base w₁ w₂ : ℕ} (hbase : Fits w₂ base)
    (hw₁ : Fits w₂ w₁) (srcRegs : Fin r → ℕ) (q : ℕ) :
    Fits w₂ (multiEncodeRegs r d base w₁ w₂ srcRegs q) := by
  have hrad : 0 < radix w₂ := Nat.two_pow_pos _
  dsimp only [multiEncodeRegs]
  split_ifs
  · exact lt_of_lt_of_le (Nat.mod_lt _ hrad)
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_self w₂ 2))
  · exact hbase
  · exact hw₁
  · exact fits_zero w₂

/-- Any `w₂`-bounded `Data (multiRegs r d)` matching `multiEncodeRegs` below `r * d + 2` and
carrying a valid `PackedMem` image satisfies `MultiRel`. -/
theorem multiEncodeRegs_multiRel {r d base S w₁ w₂ : ℕ}
    (hcap : 2 ^ w₁ ≤ radix w₂ ^ d) {src : Data r} {tgt : Data (multiRegs r d)}
    (htb : tgt.Bounded w₂) (hsrc : ∀ i, Fits w₁ (src.regs i))
    (hregs : ∀ j : Fin (multiRegs r d), j.val < r * d + 2 →
      tgt.regs j = multiEncodeRegs r d base w₁ w₂ src.regs j.val)
    (hpack : PackedMem base S w₁ w₂ src.mem tgt.mem) :
    MultiRel r d base S w₁ w₂ src tgt := by
  have hrad : 0 < radix w₂ := Nat.two_pow_pos _
  have hdig (i : Fin r) (k : Fin d) :
      tgt.regs (multiLimb r d i k) = (src.regs i / radix w₂ ^ k.val) % radix w₂ := by
    have hlt := multiLimb_lt r d i k
    have ⟨hdiv, hmod⟩ := multiLimb_div_mod r d i k
    rw [hregs _ (Nat.lt_trans hlt (Nat.lt_add_of_pos_right (by decide)))]
    simp [multiEncodeRegs, hlt, hdiv, hmod]
  refine ⟨htb, hsrc,
    by simpa [multiBaseReg, multiEncodeRegs] using hregs (multiBaseReg r d) (by simp),
    by simpa [multiWidthReg, multiEncodeRegs] using hregs (multiWidthReg r d) (by simp),
    fun i j hj => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hj
      simpa only [hdig i k] using Nat.mod_lt _ hrad,
    fun i => by
      obtain ⟨cs, hcs, hval⟩ := Nat.exists_ofDigits_ofFn (lt_of_lt_of_le (hsrc i) hcap)
      simp only [value, multiLimbList, List.map_ofFn, Function.comp_def, hdig]
      simpa only [funext fun k => hval ▸ Nat.ofDigits_ofFn_div_mod cs hcs k] using hval,
    hpack⟩

end Cslib.WordRAM.WordSize
