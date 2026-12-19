/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.CellProbe.Defs
public import CslibFrontier.Computability.WordRAM.Subroutine
public import CslibFrontier.Computability.WordRAM.Word
import CslibFrontier.Tactic.StrideOmega

/-!
# Register Layouts and Memory Packing for Word-RAM-to-Cell-Probe Simulation

Persistent-register accounting (`persRegs`, `persCount`, `persistentRegCount`), `zeroOutside`
footprint framing, standard `w`-bit and wide-cell base-`2 ^ w` codecs, multi-cell
`readFin`/`writeFin` probe trees, and the unified `RegLayout` interface (`standardLayout`,
`wideLayout`).

## Main definitions

* `Cslib.CellProbe.persRegs`, `Cslib.CellProbe.persCount`,
  `Cslib.CellProbe.persistentRegCount`: persistent register set and count (`input i = false`).
* `Cslib.CellProbe.zeroOutside`: zero Word-RAM memory outside `[base, base + S)`.
* `Cslib.CellProbe.packMem`, `Cslib.CellProbe.unpackData`: standard `w`-bit packing.
* `Cslib.CellProbe.wideWidth`, `Cslib.CellProbe.wideSubroutineWidth`,
  `Cslib.CellProbe.DataCellsBounded`, `Cslib.CellProbe.packMemWide`,
  `Cslib.CellProbe.unpackDataWide`: single-cell base-`2 ^ w` register packing.
* `Cslib.CellProbe.RegLayout`, `Cslib.CellProbe.standardLayout`, `Cslib.CellProbe.wideLayout`:
  unified cell-layout interface shared by deterministic and randomized simulators.

## Main results

* `Cslib.CellProbe.persistentRegCount_eq_zero_of_all_input`,
  `Cslib.CellProbe.persistentRegCount_le`: zero-overhead specialization and register-count bound.
* `Cslib.CellProbe.standardLayout_overhead`, `Cslib.CellProbe.wideLayout_overhead`,
  `Cslib.CellProbe.wideLayout_overhead_le`: per-operation reload/spill probe overhead bounds.
-/

public section

namespace Cslib.CellProbe

open Cslib.WordRAM

/-! ### 1. Persistent register accounting -/

/-- Subset of registers `i : Fin r` that persist across calls (`input i = false`). -/
@[expose] def persRegs {r : ℕ} (input : Fin r → Bool) : Finset (Fin r) :=
  Finset.univ.filter fun i => !input i

/-- Number of persistent registers (`input i = false`) under calling-convention mask `input`. -/
@[expose] def persCount {r : ℕ} (input : Fin r → Bool) : ℕ :=
  (persRegs input).card

@[simp]
theorem mem_persRegs {r : ℕ} {input : Fin r → Bool} {i : Fin r} :
    i ∈ persRegs input ↔ input i = false := by
  simp [persRegs]

@[simp]
theorem persCount_eq_zero_of_all_input {r : ℕ} {input : Fin r → Bool}
    (h : ∀ i, input i = true) : persCount input = 0 := by
  simp [persCount, persRegs, h]

theorem persCount_le {r : ℕ} (input : Fin r → Bool) : persCount input ≤ r :=
  (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)

private theorem input_eq_true_of_persCount_eq_zero {r : ℕ} {input : Fin r → Bool}
    (h0 : persCount input = 0) (i : Fin r) : input i = true := by
  by_contra hi
  exact Finset.notMem_empty i
    (Finset.card_eq_zero.mp h0 ▸ mem_persRegs.mpr (Bool.eq_false_iff.mpr hi))

/-- Number of persistent registers (`P.input i = false`) of a `WordRAM.SubroutineCode`. -/
@[expose] def persistentRegCount {B : Basis} {r k_init : ℕ} (P : SubroutineCode B r k_init) : ℕ :=
  (Finset.univ.filter fun i : Fin r => !P.input i).card

theorem persistentRegCount_eq_persCount {B : Basis} {r k_init : ℕ}
    (P : SubroutineCode B r k_init) : persistentRegCount P = persCount P.input :=
  rfl

@[simp]
theorem persistentRegCount_eq_zero_of_all_input {B : Basis} {r k_init : ℕ}
    {P : SubroutineCode B r k_init} (h : ∀ i, P.input i = true) :
    persistentRegCount P = 0 :=
  persCount_eq_zero_of_all_input h

theorem persistentRegCount_le {B : Basis} {r k_init : ℕ} (P : SubroutineCode B r k_init) :
    persistentRegCount P ≤ r :=
  persCount_le P.input

/-- Canonical order-preserving enumeration of persistent registers
`Fin (persCount input) → Fin r`. -/
def persReg {r : ℕ} (input : Fin r → Bool) (k : Fin (persCount input)) : Fin r :=
  ((persRegs input).orderIsoOfFin rfl k).val

theorem persReg_input_eq_false {r : ℕ} (input : Fin r → Bool) (k : Fin (persCount input)) :
    input (persReg input k) = false :=
  mem_persRegs.mp ((persRegs input).orderIsoOfFin rfl k).property

theorem persReg_injective {r : ℕ} (input : Fin r → Bool) :
    Function.Injective (persReg input) := fun _ _ h =>
  ((persRegs input).orderIsoOfFin rfl).injective (Subtype.ext h)

/-- Inverse index of a persistent register `i : Fin r` (`input i = false`) in
`Fin (persCount input)`. -/
def persIdx {r : ℕ} (input : Fin r → Bool) (i : Fin r) (hi : input i = false) :
    Fin (persCount input) :=
  ((persRegs input).orderIsoOfFin rfl).symm ⟨i, mem_persRegs.mpr hi⟩

@[simp]
theorem persReg_persIdx {r : ℕ} (input : Fin r → Bool) (i : Fin r) (hi : input i = false) :
    persReg input (persIdx input i hi) = i := by
  simp [persReg, persIdx]

@[simp]
theorem persIdx_persReg {r : ℕ} (input : Fin r → Bool) (k : Fin (persCount input)) :
    persIdx input (persReg input k) (persReg_input_eq_false input k) = k :=
  OrderIso.symm_apply_apply ((persRegs input).orderIsoOfFin rfl) k

/-! ### 2. `zeroOutside` framing and standard / wide-cell memory packing -/

/-- Replace Word-RAM memory outside `[base, base + S)` with `0`, preserving registers and
`[base, base + S)`. -/
@[expose] def zeroOutside {r : ℕ} (base S : ℕ) (x : Data r) : Data r where
  regs := x.regs
  mem a := if base ≤ a ∧ a < base + S then x.mem a else 0

@[simp]
theorem zeroOutside_regs {r : ℕ} (base S : ℕ) (x : Data r) :
    (zeroOutside base S x).regs = x.regs :=
  rfl

theorem zeroOutside_mem_of_mem_footprint {r : ℕ} {base S a : ℕ} (x : Data r)
    (ha : a ∈ (Block.mk base S).footprint) :
    (zeroOutside base S x).mem a = x.mem a := by
  have hown : base ≤ a ∧ a < base + S := Block.mem_footprint.mp ha
  simp [zeroOutside, hown]

theorem zeroOutside_mem_of_not_owns {r : ℕ} {base S a : ℕ} (x : Data r)
    (ha : ¬(base ≤ a ∧ a < base + S)) :
    (zeroOutside base S x).mem a = 0 := by
  simp [zeroOutside, ha]

theorem zeroOutside_bounded {r w : ℕ} (base S : ℕ) {x : Data r} (hx : x.Bounded w) :
    (zeroOutside base S x).Bounded w := by
  refine ⟨hx.1, fun a => ?_⟩
  dsimp only [zeroOutside]
  split_ifs
  exacts [hx.2 a, fits_zero w]

/-- Pack `x : Data r` (`[base, base + S)` plus persistent registers) into
`Mem (S + persCount input) w`. -/
@[expose] def packMem {r : ℕ} (input : Fin r → Bool) (base S w : ℕ) (x : Data r) :
    Mem (S + persCount input) w := fun c =>
  if hc : c.val < S then
    BitVec.ofFin (wordOfNat w (x.mem (base + c.val)))
  else
    BitVec.ofFin (wordOfNat w (x.regs (persReg input ⟨c.val - S, by omega⟩)))

/-- Unpack `m : Mem (S + persCount input) w` with caller-supplied input registers `argRegs` into
`Data r` (with `0` outside `[base, base + S)`). -/
@[expose] def unpackData {r : ℕ} (input : Fin r → Bool) (argRegs : Fin r → ℕ) (base S w : ℕ)
    (m : Mem (S + persCount input) w) : Data r where
  regs i :=
    if hi : input i = true then argRegs i
    else (m (Fin.natAdd S (persIdx input i (Bool.eq_false_iff.mpr hi)))).toNat
  mem a :=
    if ha : base ≤ a ∧ a < base + S then
      (m (Fin.castAdd (persCount input) ⟨a - base, by omega⟩)).toNat
    else 0

theorem unpackData_packMem_regs {r : ℕ} {input : Fin r → Bool} {argRegs : Fin r → ℕ}
    {base S w : ℕ} {x : Data r} (hx : x.Bounded w) (i : Fin r) :
    (unpackData input argRegs base S w (packMem input base S w x)).regs i =
      if input i then argRegs i else x.regs i := by
  dsimp only [unpackData]
  split_ifs with hi
  · rfl
  · simp [packMem, wordOfNat_val_of_lt (hx.1 i)]

/-! #### Wide-cell base-`2 ^ w` persistent-register codec (`wideLayout`) -/

/-- Wide cell bit-width `max (persCount input) 1 * w` packing all persistent registers into `1`
cell while remaining at least `w` bits wide when `persCount input = 0`. -/
@[expose] def wideWidth {r : ℕ} (input : Fin r → Bool) (w : ℕ) : ℕ :=
  max (persCount input) 1 * w

/-- Subroutine specialization `max (persistentRegCount P) 1 * w` of `wideWidth`. -/
@[expose] def wideSubroutineWidth {B : Basis} {r k_init : ℕ}
    (P : SubroutineCode B r k_init) (w : ℕ) : ℕ :=
  max (persistentRegCount P) 1 * w

theorem le_wideWidth {r : ℕ} (input : Fin r → Bool) (w : ℕ) : w ≤ wideWidth input w :=
  Nat.le_mul_of_pos_left w (lt_max_of_lt_right Nat.one_pos)

theorem persCount_mul_le_wideWidth {r : ℕ} (input : Fin r → Bool) (w : ℕ) :
    persCount input * w ≤ wideWidth input w :=
  Nat.mul_le_mul_right w (le_max_left _ _)

/-- Encode `k` `w`-bit words as a single natural number `< 2 ^ (k * w)` in base `2 ^ w`. -/
def packDigits : (k w : ℕ) → (Fin k → BitVec w) → ℕ
  | 0, _, _ => 0
  | k + 1, w, f => (f 0).toNat + 2 ^ w * packDigits k w (fun j => f j.succ)

theorem packDigits_lt : ∀ (k w : ℕ) (f : Fin k → BitVec w), packDigits k w f < 2 ^ (k * w)
  | 0, _, _ => by simp [packDigits]
  | k + 1, w, f => by
    rw [packDigits, Nat.succ_mul, Nat.pow_add]
    nlinarith [(f 0).isLt, packDigits_lt k w fun j => f j.succ]

/-- Decode `k` `w`-bit words in base `2 ^ w` from a natural number `val`. -/
def unpackDigits : (k w val : ℕ) → Fin k → BitVec w
  | 0, _, _ => Fin.elim0
  | k + 1, w, val =>
    Fin.cons (BitVec.ofNat w val) (unpackDigits k w (val / 2 ^ w))

@[simp]
theorem unpackDigits_packDigits :
    ∀ (k w : ℕ) (f : Fin k → BitVec w), unpackDigits k w (packDigits k w f) = f
  | 0, _, f => funext fun j => j.elim0
  | k + 1, w, f => funext fun j => j.cases
    (BitVec.eq_of_toNat_eq (by simp [packDigits, unpackDigits, Nat.mod_eq_of_lt (f 0).isLt]))
    fun i => by
      have := (f 0).isLt
      have hdiv : ((f 0).toNat + 2 ^ w * packDigits k w fun j => f j.succ) / 2 ^ w =
          packDigits k w fun j => f j.succ := by
        stride_omega
      simp [packDigits, unpackDigits, hdiv, unpackDigits_packDigits k w]

theorem packDigits_eq_zero_of_zero {k w : ℕ} (hk : k = 0) (f : Fin k → BitVec w) :
    packDigits k w f = 0 := by
  subst hk
  rfl

/-- Invariant asserting that data cells `0 .. S - 1` of a wide-cell memory hold `w`-bit values. -/
@[expose] def DataCellsBounded (S w wCell : ℕ) (m : Mem (S + 1) wCell) : Prop :=
  ∀ j : Fin S, (m (Fin.castAdd 1 j)).toNat < 2 ^ w

/-- Pack `x : Data r` into `Mem (S + 1) (wideWidth input w)`: cells `0 .. S - 1` hold
`x.mem (base + j)`, and cell `S` holds all `persCount input` persistent registers in base `2 ^ w`.
-/
@[expose] def packMemWide {r : ℕ} (input : Fin r → Bool) (base S w : ℕ) (x : Data r) :
    Mem (S + 1) (wideWidth input w) := fun c =>
  if c.val < S then
    BitVec.setWidth (wideWidth input w) (BitVec.ofFin (wordOfNat w (x.mem (base + c.val))))
  else
    BitVec.ofNat (wideWidth input w)
      (packDigits (persCount input) w
        (fun k => BitVec.ofFin (wordOfNat w (x.regs (persReg input k)))))

theorem dataCellsBounded_packMemWide {r : ℕ} (input : Fin r → Bool) (base S w : ℕ) (x : Data r) :
    DataCellsBounded S w (wideWidth input w) (packMemWide input base S w x) := fun j => by
  simp [packMemWide, j.isLt, BitVec.toNat_setWidth_of_le (le_wideWidth input w)]

/-- Unpack `m : Mem (S + 1) (wideWidth input w)` with `argRegs` into `Data r`. -/
@[expose] def unpackDataWide {r : ℕ} (input : Fin r → Bool) (argRegs : Fin r → ℕ) (base S w : ℕ)
    (m : Mem (S + 1) (wideWidth input w)) : Data r where
  regs i :=
    if hi : input i = true then argRegs i
    else
      (unpackDigits (persCount input) w (m (Fin.last S)).toNat
        (persIdx input i (Bool.eq_false_iff.mpr hi))).toNat
  mem a :=
    if ha : base ≤ a ∧ a < base + S then
      (m (Fin.castAdd 1 ⟨a - base, by omega⟩)).toNat % 2 ^ w
    else 0

theorem unpackDataWide_packMemWide_regs {r : ℕ} {input : Fin r → Bool} {argRegs : Fin r → ℕ}
    {base S w : ℕ} {x : Data r} (hx : x.Bounded w) (i : Fin r) :
    (unpackDataWide input argRegs base S w (packMemWide input base S w x)).regs i =
      if input i then argRegs i else x.regs i := by
  dsimp only [unpackDataWide]
  split_ifs with hi
  · rfl
  · have hlt : packDigits (persCount input) w
        (fun k => BitVec.ofFin (wordOfNat w (x.regs (persReg input k)))) <
        2 ^ wideWidth input w :=
      lt_of_lt_of_le (packDigits_lt _ _ _)
        (Nat.pow_le_pow_right (by omega) (persCount_mul_le_wideWidth input w))
    simp [packMemWide, Nat.mod_eq_of_lt hlt, wordOfNat_val_of_lt (hx.1 i)]

/-! ### 3. Finite multi-cell read/write helpers and unified `RegLayout` -/

/-- Read `n` cells `idx 0, …, idx (n - 1)` sequentially in `n` probes without mutating memory. -/
def readFin {cells wCell : ℕ} :
    ∀ {n : ℕ}, (Fin n → Fin cells) → ProbeTree cells wCell (Fin n → BitVec wCell)
  | 0, _ => pure Fin.elim0
  | _ + 1, idx => do
      let v₀ ← ProbeTree.read (idx 0)
      let rest ← readFin (fun j => idx j.succ)
      pure (Fin.cons v₀ rest)

@[simp]
theorem run_readFin {cells wCell : ℕ} :
    ∀ {n : ℕ} (idx : Fin n → Fin cells) (m : Mem cells wCell),
      (readFin idx).run m = (fun j => m (idx j), m)
  | 0, _, m => Prod.ext (funext fun j => j.elim0) rfl
  | _ + 1, idx, m => by
    simp only [readFin, ProbeTree.run_bind, ProbeTree.run_read, run_readFin, ProbeTree.run_pure]
    exact Prod.ext (funext fun j => j.cases rfl fun _ => rfl) rfl

@[simp]
theorem probes_readFin {cells wCell : ℕ} :
    ∀ {n : ℕ} (idx : Fin n → Fin cells) (m : Mem cells wCell),
      (readFin idx).probes m = n
  | 0, _, _ => rfl
  | _ + 1, _, _ => by simp [readFin, probes_readFin, Nat.add_comm]

/-- Write `vals 0, …, vals (n - 1)` to `idx 0, …, idx (n - 1)` sequentially in `n` probes. -/
def writeFin {cells wCell : ℕ} :
    ∀ {n : ℕ}, (Fin n → Fin cells) → (Fin n → BitVec wCell) → ProbeTree cells wCell PUnit
  | 0, _, _ => pure PUnit.unit
  | _ + 1, idx, vals => do
      let _ ← ProbeTree.write (idx 0) (vals 0)
      writeFin (fun j => idx j.succ) (fun j => vals j.succ)

@[simp]
theorem probes_writeFin {cells wCell : ℕ} :
    ∀ {n : ℕ} (idx : Fin n → Fin cells) (vals : Fin n → BitVec wCell) (m : Mem cells wCell),
      (writeFin idx vals).probes m = n
  | 0, _, _, _ => rfl
  | _ + 1, _, _, _ => by simp [writeFin, probes_writeFin, Nat.add_comm]

theorem nextMem_writeFin_of_forall_ne {cells wCell : ℕ} :
    ∀ {n : ℕ} (idx : Fin n → Fin cells) (vals : Fin n → BitVec wCell)
      (m : Mem cells wCell) (c : Fin cells),
      (∀ j, c ≠ idx j) → ((writeFin idx vals).run m).2 c = m c
  | 0, _, _, _, _, _ => rfl
  | _ + 1, idx, vals, m, c, hne => by
    simp [writeFin, nextMem_writeFin_of_forall_ne _ _ _ c fun j => hne j.succ,
      Function.update_of_ne (hne 0)]

theorem nextMem_writeFin_apply {cells wCell : ℕ} :
    ∀ {n : ℕ} {idx : Fin n → Fin cells}, Function.Injective idx →
      ∀ (vals : Fin n → BitVec wCell) (m : Mem cells wCell) (j : Fin n),
        ((writeFin idx vals).run m).2 (idx j) = vals j
  | 0, _, _, _, _, j => j.elim0
  | n + 1, idx, hinj, vals, m, j => by
    simp only [writeFin, ProbeTree.run_bind, ProbeTree.run_write]
    refine j.cases ?_ (fun i => ?_)
    · rw [nextMem_writeFin_of_forall_ne _ _ _ (idx 0) fun a h => Fin.succ_ne_zero a (hinj h.symm),
        Function.update_self]
    · exact nextMem_writeFin_apply (fun a b h => Fin.succ_injective _ (hinj h))
        (fun a : Fin n => vals a.succ) (Function.update m (idx 0) (vals 0)) i

theorem nextMem_writeFin_id {cells wCell : ℕ} (vals m : Mem cells wCell) :
    ((writeFin (fun i : Fin cells => i) vals).run m).2 = vals :=
  funext fun j => nextMem_writeFin_apply (fun _ _ h => h) vals m j

/-- Unified register/memory layout for Word-RAM-to-cell-probe simulation over `S + regCells` cells
of width `wCell` (`w ≤ wCell`). Instantiated by `standardLayout` (`regCells = persCount input`,
`wCell = w`) and `wideLayout` (`regCells = 1`, `wCell = wideWidth input w`). -/
structure RegLayout (r : ℕ) (input : Fin r → Bool) (base S w regCells wCell : ℕ) where
  /-- Cell width is at least the Word-RAM word width `w`. -/
  hw : w ≤ wCell
  /-- Number of probes used to reload persistent registers at operation entry. -/
  reloadProbes : ℕ
  /-- Number of probes used to spill persistent registers at operation exit. -/
  spillProbes : ℕ
  /-- Reload persistent registers and install caller arguments `argRegs` on `input` registers. -/
  reload : (Fin r → ℕ) → ProbeTree (S + regCells) wCell (Fin r → ℕ)
  /-- Spill persistent registers from final `regs` back to dedicated register cells. -/
  spill : (Fin r → ℕ) → ProbeTree (S + regCells) wCell PUnit
  /-- Pack a Word-RAM `Data r` state into `Mem (S + regCells) wCell`. -/
  pack : Data r → Mem (S + regCells) wCell
  /-- Unpack `Mem (S + regCells) wCell` with `argRegs` into `Data r` (`0` outside `[base, base+S)`).
  -/
  unpack : (Fin r → ℕ) → Mem (S + regCells) wCell → Data r
  /-- Well-formedness of `m` on untouched data/register cells (`True` on `standardLayout`). -/
  ValidMem : Mem (S + regCells) wCell → Prop
  validMem_pack : ∀ (y : Data r), ValidMem (pack y)
  validMem_data : ∀ {m : Mem (S + regCells) wCell}, ValidMem m →
    ∀ idx : Fin S, (m (Fin.castAdd regCells idx)).toNat < 2 ^ w
  unpack_pers_fits : ∀ (argRegs : Fin r → ℕ) (m : Mem (S + regCells) wCell) (i : Fin r),
    input i = false → Fits w ((unpack argRegs m).regs i)
  run_reload : ∀ (argRegs : Fin r → ℕ) (m : Mem (S + regCells) wCell),
    (reload argRegs).run m = ((unpack argRegs m).regs, m)
  probes_reload : ∀ (argRegs : Fin r → ℕ) (m : Mem (S + regCells) wCell),
    (reload argRegs).probes m = reloadProbes
  probes_spill : ∀ (regs : Fin r → ℕ) (m : Mem (S + regCells) wCell),
    (spill regs).probes m = spillProbes
  nextMem_spill_data : ∀ (regs : Fin r → ℕ) (m : Mem (S + regCells) wCell) (idx : Fin S),
    ((spill regs).run m).2 (Fin.castAdd regCells idx) = m (Fin.castAdd regCells idx)
  nextMem_spill_reg : ∀ (y : Data r) (m : Mem (S + regCells) wCell) (c : Fin (S + regCells)),
    (persCount input = 0 → ∀ d : Fin (S + regCells), S ≤ d.val → m d = pack y d) →
    S ≤ c.val → ((spill y.regs).run m).2 c = pack y c
  validMem_reg_zero : ∀ {m : Mem (S + regCells) wCell}, ValidMem m →
    persCount input = 0 → ∀ (y : Data r) (d : Fin (S + regCells)), S ≤ d.val → m d = pack y d
  pack_data : ∀ (y : Data r) (idx : Fin S),
    pack y (Fin.castAdd regCells idx) =
      BitVec.setWidth wCell (BitVec.ofFin (wordOfNat w (y.mem (base + idx.val))))
  unpack_mem : ∀ (argRegs : Fin r → ℕ) (m : Mem (S + regCells) wCell) (a : ℕ),
    (unpack argRegs m).mem a =
      if ha : base ≤ a ∧ a < base + S then
        (m (Fin.castAdd regCells ⟨a - base, by omega⟩)).toNat % 2 ^ w
      else 0
  unpack_regs_input : ∀ (argRegs : Fin r → ℕ) (m : Mem (S + regCells) wCell) (i : Fin r),
    input i = true → (unpack argRegs m).regs i = argRegs i
  unpack_regs_pers : ∀ (argRegs₁ argRegs₂ : Fin r → ℕ) (m : Mem (S + regCells) wCell) (i : Fin r),
    input i = false → (unpack argRegs₁ m).regs i = (unpack argRegs₂ m).regs i
  unpack_pack_regs : ∀ (argRegs : Fin r → ℕ) {x : Data r}, x.Bounded w → ∀ i : Fin r,
    (unpack argRegs (pack x)).regs i = if input i then argRegs i else x.regs i

namespace RegLayout

variable {r : ℕ} {input : Fin r → Bool} {base S w regCells wCell : ℕ}

/-- Total reload + spill probe overhead per operation. -/
@[expose] def overhead (L : RegLayout r input base S w regCells wCell) : ℕ :=
  L.reloadProbes + L.spillProbes

theorem unpack_bounded (L : RegLayout r input base S w regCells wCell)
    {argRegs : Fin r → ℕ} (harg : ∀ i, input i = true → Fits w (argRegs i))
    (m : Mem (S + regCells) wCell) :
    (L.unpack argRegs m).Bounded w := by
  refine ⟨fun i => ?_, fun a => ?_⟩
  · by_cases hi : input i = true
    · exact L.unpack_regs_input argRegs m i hi ▸ harg i hi
    · exact L.unpack_pers_fits argRegs m i (Bool.eq_false_iff.mpr hi)
  · rw [L.unpack_mem]
    split_ifs
    exacts [Nat.mod_lt _ (Nat.two_pow_pos w), fits_zero w]

theorem unpack_pack_mem (L : RegLayout r input base S w regCells wCell)
    (argRegs : Fin r → ℕ) {x : Data r} (hx : x.Bounded w) (a : ℕ) :
    (L.unpack argRegs (L.pack x)).mem a = (zeroOutside base S x).mem a := by
  rw [L.unpack_mem]
  dsimp only [zeroOutside]
  split_ifs with ha
  · rw [L.pack_data x ⟨a - base, by omega⟩]
    simp [show base + (a - base) = a by omega, BitVec.toNat_setWidth_of_le L.hw,
      wordOfNat_val_of_lt (hx.2 a), Nat.mod_eq_of_lt (hx.2 a)]
  · rfl

end RegLayout

/-! ### 4. Standard and wide-cell `RegLayout` instances -/

/-- Standard `w`-bit cell layout over `S + persCount input` cells (`overhead = 2 * persCount input`,
equal to `0` when `∀ i, input i = true`). -/
def standardLayout {r : ℕ} (input : Fin r → Bool) (base S w : ℕ) :
    RegLayout r input base S w (persCount input) w where
  hw := le_rfl
  reloadProbes := persCount input
  spillProbes := persCount input
  reload argRegs := do
    let vals ← readFin (fun k : Fin (persCount input) => Fin.natAdd S k)
    pure fun i =>
      if hi : input i = true then argRegs i
      else (vals (persIdx input i (Bool.eq_false_iff.mpr hi))).toNat
  spill regs :=
    writeFin (fun k : Fin (persCount input) => Fin.natAdd S k)
      (fun k => BitVec.ofFin (wordOfNat w (regs (persReg input k))))
  pack := packMem input base S w
  unpack argRegs m := unpackData input argRegs base S w m
  ValidMem _ := True
  validMem_pack _ := trivial
  validMem_data {m} _ idx := (m (Fin.castAdd (persCount input) idx)).isLt
  unpack_pers_fits argRegs m i hi := by simp [unpackData, hi, Fits, BitVec.isLt]
  run_reload argRegs m := by simp [unpackData]
  probes_reload argRegs m := by simp
  probes_spill regs m := probes_writeFin _ _ m
  nextMem_spill_data regs m idx := nextMem_writeFin_of_forall_ne _ _ m _ fun k =>
    Fin.ne_of_val_ne (Nat.ne_of_lt (idx.isLt.trans_le (Nat.le_add_right S k.val)))
  nextMem_spill_reg y m c _ hc := by
    rw [show c = Fin.natAdd S ⟨c.val - S, by omega⟩ from Fin.ext (Nat.add_sub_of_le hc).symm,
      nextMem_writeFin_apply (fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))]
    simp [packMem]
  validMem_reg_zero _ h0 _ d hd := absurd hd (Nat.not_le.mpr (by simpa [h0] using d.isLt))
  pack_data y idx := by simp [packMem]
  unpack_mem argRegs m a := by
    dsimp only [unpackData]
    split_ifs
    · exact (Nat.mod_eq_of_lt (m _).isLt).symm
    · rfl
  unpack_regs_input argRegs m i hi := by simp [unpackData, hi]
  unpack_regs_pers _ _ m i hi := by simp [unpackData, hi]
  unpack_pack_regs argRegs {_} hx i := unpackData_packMem_regs hx i

@[simp]
theorem standardLayout_overhead {r : ℕ} (input : Fin r → Bool) (base S w : ℕ) :
    (standardLayout input base S w).overhead = 2 * persCount input := by
  simp [RegLayout.overhead, standardLayout, two_mul]

@[simp]
theorem standardLayout_spillProbes {r : ℕ} (input : Fin r → Bool) (base S w : ℕ) :
    (standardLayout input base S w).spillProbes = persCount input := by
  simp [standardLayout]

theorem standardLayout_validMem {r : ℕ} (input : Fin r → Bool) (base S w : ℕ)
    (m : Mem (S + persCount input) w) :
    (standardLayout input base S w).ValidMem m := by
  simp [standardLayout]

@[simp]
theorem standardLayout_pack {r : ℕ} (input : Fin r → Bool) (base S w : ℕ) :
    (standardLayout input base S w).pack = packMem input base S w := by
  simp [standardLayout]

@[simp]
theorem standardLayout_unpack {r : ℕ} (input : Fin r → Bool) (base S w : ℕ) :
    (standardLayout input base S w).unpack =
      fun argRegs m => unpackData input argRegs base S w m := by
  simp [standardLayout]

theorem unpackData_bounded {r : ℕ} {input : Fin r → Bool} {argRegs : Fin r → ℕ}
    {base S w : ℕ} (harg : ∀ i, input i = true → Fits w (argRegs i))
    (m : Mem (S + persCount input) w) :
    (unpackData input argRegs base S w m).Bounded w :=
  (standardLayout input base S w).unpack_bounded harg m

theorem unpackData_packMem_mem {r : ℕ} {input : Fin r → Bool} {argRegs : Fin r → ℕ}
    {base S w : ℕ} {x : Data r} (hx : x.Bounded w) (a : ℕ) :
    (unpackData input argRegs base S w (packMem input base S w x)).mem a =
      (zeroOutside base S x).mem a :=
  (standardLayout input base S w).unpack_pack_mem argRegs hx a

private abbrev wideReload {r : ℕ} (input : Fin r → Bool) (S w : ℕ) (argRegs : Fin r → ℕ) :
    ProbeTree (S + 1) (wideWidth input w) (Fin r → ℕ) :=
  if persCount input = 0 then
    pure argRegs
  else do
    let cellVal ← ProbeTree.read (Fin.last S)
    pure fun i =>
      if hi : input i = true then argRegs i
      else
        (unpackDigits (persCount input) w cellVal.toNat
          (persIdx input i (Bool.eq_false_iff.mpr hi))).toNat

private abbrev wideSpill {r : ℕ} (input : Fin r → Bool) (S w : ℕ) (regs : Fin r → ℕ) :
    ProbeTree (S + 1) (wideWidth input w) PUnit :=
  if persCount input = 0 then
    pure PUnit.unit
  else
    ProbeTree.write (Fin.last S)
      (BitVec.ofNat (wideWidth input w)
        (packDigits (persCount input) w
          (fun k => BitVec.ofFin (wordOfNat w (regs (persReg input k))))))

private theorem wideLayout_run_reload {r : ℕ} (input : Fin r → Bool) (base S w : ℕ)
    (argRegs : Fin r → ℕ) (m : Mem (S + 1) (wideWidth input w)) :
    (wideReload input S w argRegs).run m = ((unpackDataWide input argRegs base S w m).regs, m) := by
  by_cases h0 : persCount input = 0
  · simp only [wideReload, h0, ↓reduceIte, ProbeTree.run_pure]
    exact Prod.ext
      (funext fun i => by simp [unpackDataWide, input_eq_true_of_persCount_eq_zero h0 i]) rfl
  · simp [wideReload, h0, unpackDataWide]

/-- Wide-cell single-spill layout over `S + 1` cells of width `wideWidth input w` (`0` probes for
reload + spill when `persCount input = 0`, `2` probes when `persCount input > 0`). -/
def wideLayout {r : ℕ} (input : Fin r → Bool) (base S w : ℕ) :
    RegLayout r input base S w 1 (wideWidth input w) where
  hw := le_wideWidth input w
  reloadProbes := if persCount input = 0 then 0 else 1
  spillProbes := if persCount input = 0 then 0 else 1
  reload := wideReload input S w
  spill := wideSpill input S w
  pack := packMemWide input base S w
  unpack argRegs m := unpackDataWide input argRegs base S w m
  ValidMem m := DataCellsBounded S w (wideWidth input w) m ∧
    (persCount input = 0 → (m (Fin.last S)).toNat = 0)
  validMem_pack y := ⟨dataCellsBounded_packMemWide input base S w y, fun h0 => by
    simp [packMemWide, packDigits_eq_zero_of_zero h0]⟩
  validMem_data hm := hm.1
  unpack_pers_fits argRegs m i hi := by simp [unpackDataWide, hi, Fits, BitVec.isLt]
  run_reload := wideLayout_run_reload input base S w
  probes_reload argRegs m := by by_cases h0 : persCount input = 0 <;> simp [wideReload, h0]
  probes_spill regs m := by by_cases h0 : persCount input = 0 <;> simp [wideSpill, h0]
  nextMem_spill_data regs m idx := by
    have hne : Fin.castAdd 1 idx ≠ Fin.last S := Fin.ne_of_val_ne idx.isLt.ne
    by_cases h0 : persCount input = 0 <;> simp [wideSpill, h0, Function.update_of_ne hne]
  nextMem_spill_reg y m c hzero hc := by
    obtain rfl : c = Fin.last S := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ c.isLt) hc)
    by_cases h0 : persCount input = 0 <;> simp [wideSpill, h0, hzero, packMemWide]
  validMem_reg_zero hm h0 y d hd := by
    obtain rfl : d = Fin.last S := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ d.isLt) hd)
    exact BitVec.eq_of_toNat_eq (by simp [hm.2 h0, packMemWide, packDigits_eq_zero_of_zero h0])
  pack_data y idx := by simp [packMemWide]
  unpack_mem _ _ _ := rfl
  unpack_regs_input argRegs m i hi := by simp [unpackDataWide, hi]
  unpack_regs_pers _ _ m i hi := by simp [unpackDataWide, hi]
  unpack_pack_regs argRegs {_} hx i := unpackDataWide_packMemWide_regs hx i

@[simp]
theorem wideLayout_overhead {r : ℕ} (input : Fin r → Bool) (base S w : ℕ) :
    (wideLayout input base S w).overhead = if persCount input = 0 then 0 else 2 := by
  by_cases h0 : persCount input = 0 <;> simp [RegLayout.overhead, wideLayout, h0]

theorem wideLayout_overhead_le {r : ℕ} (input : Fin r → Bool) (base S w : ℕ) :
    (wideLayout input base S w).overhead ≤ 2 := by
  rw [wideLayout_overhead]
  split_ifs <;> omega

@[simp]
theorem wideLayout_pack {r : ℕ} (input : Fin r → Bool) (base S w : ℕ) :
    (wideLayout input base S w).pack = packMemWide input base S w := by
  simp [wideLayout]

@[simp]
theorem wideLayout_unpack {r : ℕ} (input : Fin r → Bool) (base S w : ℕ) :
    (wideLayout input base S w).unpack =
      fun argRegs m => unpackDataWide input argRegs base S w m := by
  simp [wideLayout]

@[simp]
theorem wideLayout_validMem_iff {r : ℕ} (input : Fin r → Bool) (base S w : ℕ)
    (m : Mem (S + 1) (wideWidth input w)) :
    (wideLayout input base S w).ValidMem m ↔
      DataCellsBounded S w (wideWidth input w) m ∧
        (persCount input = 0 → (m (Fin.last S)).toNat = 0) := by
  simp [wideLayout]

theorem unpackDataWide_bounded {r : ℕ} {input : Fin r → Bool} {argRegs : Fin r → ℕ}
    {base S w : ℕ} (harg : ∀ i, input i = true → Fits w (argRegs i))
    (m : Mem (S + 1) (wideWidth input w)) :
    (unpackDataWide input argRegs base S w m).Bounded w :=
  (wideLayout input base S w).unpack_bounded harg m

theorem unpackDataWide_packMemWide_mem {r : ℕ} {input : Fin r → Bool} {argRegs : Fin r → ℕ}
    {base S w : ℕ} {x : Data r} (hx : x.Bounded w) (a : ℕ) :
    (unpackDataWide input argRegs base S w (packMemWide input base S w x)).mem a =
      (zeroOutside base S x).mem a :=
  (wideLayout input base S w).unpack_pack_mem argRegs hx a

end Cslib.CellProbe
