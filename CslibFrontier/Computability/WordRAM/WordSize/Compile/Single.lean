/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Compile.Limbs
import CslibFrontier.Computability.WordRAM.BoundedExecRename

/-!
# Growing fast-path Word-RAM word-size compiler (`w₁ ≤ w₂`)

Single-register word-size simulation (`SingleRel`, `compileOpSingle`, `compileCodeSingleWithRand`,
`compileCodeSingle`) when the logical width fits in one target word (`w₁ ≤ w₂`).

## Main definitions

* `Cslib.WordRAM.WordSize.singleRegs`, `singleReg`, `singleBaseReg`, `singleWidthReg`,
  `singleScratch`, `singleStepFactor`, `SingleRel`.
* `Cslib.WordRAM.WordSize.compileOpSingle`, `compileCodeSingleWithRand`, `compileCodeSingle`.

## Main results

* `compileOpSingle_storeFree`, `singleRel_set`, `compileOpSingle_execBounded`,
  `compileCodeSingleWithRand_execBounded`, `compileCodeSingle_execBounded`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_cons value_congr value_eq_zero_of_forall
  one_lt_radix radix_sq_le radix_fits)
open Cslib.WordRAM.Multiword.Workspace (total carry base zero IsDigit digit_ne)
open Cslib.WordRAM.Multiword.Schoolbook (registers registers_bounds nodup_registers)
open Cslib.WordRAM.Multiword.Exact

/-! ## Section 3: Growing fast path (`w₁ ≤ w₂`) -/

/-- Number of physical registers used by the single-register growing compiler. -/
abbrev singleRegs (r : ℕ) : ℕ := r + 12

/-- Physical register holding logical source register `i` on the growing path. -/
abbrev singleReg (r : ℕ) (i : Fin r) : Fin (singleRegs r) :=
  ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right r 12)⟩

/-- Physical register holding packed-memory anchor `base` on the growing path. -/
abbrev singleBaseReg (r : ℕ) : Fin (singleRegs r) := ⟨r, Nat.lt_add_of_pos_right (by decide)⟩

/-- Physical register holding logical source width `w₁` on the growing path. -/
abbrev singleWidthReg (r : ℕ) : Fin (singleRegs r) := ⟨r + 1, by grind⟩

/-- Scratch window (`10` registers) disjoint from logical registers, `base`, and `w₁`. -/
abbrev singleScratch (r : ℕ) (k : Fin 10) : Fin (singleRegs r) :=
  ⟨r + 2 + k.val, by grind⟩

/-- `singleScratch r` is injective across the ten scratch slots. -/
theorem singleScratch_injective (r : ℕ) : Function.Injective (singleScratch r) :=
  fun _ _ h => Fin.ext (by grind)

/-- Reading a scratch register after extending along `singleScratch r` returns the inner
register. -/
@[scoped grind =] theorem extend_singleScratch_apply {r : ℕ} (y : Data 10) (x : Data (singleRegs r))
    (k : Fin 10) : (y.extend (singleScratch r) x).regs (singleScratch r k) = y.regs k :=
  (singleScratch_injective r).extend_apply y.regs x.regs k

/-- Extending along `singleScratch r` preserves every register strictly below `r + 2`. -/
@[scoped grind =] theorem extend_singleScratch_of_lt {r : ℕ} (y : Data 10) (x : Data (singleRegs r))
    {a : Fin (singleRegs r)} (ha : a.val < r + 2) :
    (y.extend (singleScratch r) x).regs a = x.regs a :=
  Function.extend_apply' y.regs x.regs a fun ⟨_, hk⟩ => by grind

/-- Worst-case instruction dilation per source step on the growing single-register path. -/
abbrev singleStepFactor : ℕ := 57

/-- Simulation invariant connecting source state `src : Data r` at width `w₁` and active prefix `S`
to target state `tgt : Data (singleRegs r)` at width `w₂` (`w₁ ≤ w₂`). -/
structure SingleRel (r base S w₁ w₂ : ℕ) (src : Data r) (tgt : Data (singleRegs r)) : Prop where
  /-- Target registers and memory fit in `w₂` bits. -/
  tgt_bounded : tgt.Bounded w₂
  /-- Source registers fit in `w₁` bits. -/
  src_regs_lt : ∀ i : Fin r, Fits w₁ (src.regs i)
  /-- Base register stores `base`. -/
  base_eq : tgt.regs (singleBaseReg r) = base
  /-- Logical width register stores `w₁`. -/
  width_eq : tgt.regs (singleWidthReg r) = w₁
  /-- Each logical register mirrors its source word verbatim. -/
  reg_eq : ∀ i : Fin r, tgt.regs (singleReg r i) = src.regs i
  /-- Target memory `[base, base + packedWords S w₁ w₂)` tightly packs `src.mem[0, S)`. -/
  packed : PackedMem base S w₁ w₂ src.mem tgt.mem

private def compileBinSingle (isExact : Bool) {r : ℕ} (f : BinOp) (d i j : Fin r) :
    Code .exact (singleRegs r) :=
  let rd := singleReg r d
  let ri := singleReg r i
  let rj := singleReg r j
  let s0 := singleScratch r 0
  if isExact then .op (.exactBin f rd ri rj)
  else match f with
    | .sub => .branch (.lt ri rj) (.op (.const rd 0)) (.op (.exactBin .sub rd ri rj))
    | .div => .seq (.op (.const s0 0))
        (.branch (.eq rj s0) (.op (.const rd 0)) (.op (.exactBin .div rd ri rj)))
    | .mod => .seq (.op (.const s0 0))
        (.branch (.eq rj s0) (.op (.copy rd ri)) (.op (.exactBin .mod rd ri rj)))
    | _ => .op (.exactBin f rd ri rj)

private def compileStandardOpSingle (isExact : Bool) {r : ℕ} :
    (f : StandardOp) → Fin r → (Fin f.arity → Fin r) → Code .exact (singleRegs r)
  | .bin f, d, args => compileBinSingle isExact f d (args (0 : Fin 2)) (args (1 : Fin 2))
  | .width, d, _ => .op (.copy (singleReg r d) (singleWidthReg r))

/-- Compile one source data instruction onto the single-register growing layout (`Code .exact`). -/
def compileOpSingle (isExact : Bool) {r : ℕ} :
    Op (wordBasis isExact) r → Code .exact (singleRegs r)
  | .const d v => .op (.const (singleReg r d) v)
  | .copy d s => .op (.copy (singleReg r d) (singleReg r s))
  | .alu f d args =>
    match isExact, f, args with
    | true, f, args => compileStandardOpSingle true f d args
    | false, f, args => compileStandardOpSingle false f d args
  | .load d a =>
    .seq (.op (.copy (singleScratch r 0) (singleBaseReg r))) <|
    .seq (.op (.copy (singleScratch r 1) (singleReg r a))) <|
    .seq (.op (.copy (singleScratch r 9) (singleWidthReg r))) <|
    .seq (readWordSingleCode.rename (singleScratch r)) <|
    .op (.copy (singleReg r d) (singleScratch r 2))
  | .store a s =>
    .seq (.op (.copy (singleScratch r 0) (singleBaseReg r))) <|
    .seq (.op (.copy (singleScratch r 1) (singleReg r a))) <|
    .seq (.op (.copy (singleScratch r 2) (singleReg r s))) <|
    .seq (.op (.copy (singleScratch r 9) (singleWidthReg r))) <|
    writeWordSingleCode.rename (singleScratch r)

/-- Compiling a store-free source data instruction yields store-free target code. -/
theorem compileOpSingle_storeFree {isExact : Bool} {r : ℕ} {o : Op (wordBasis isExact) r}
    (ho : o.StoreFree) : (compileOpSingle isExact o).StoreFree := by
  cases o with
  | const | copy => trivial
  | alu f d args =>
    cases isExact <;> cases f with
    | width => trivial
    | bin b =>
      cases b <;>
        simp [compileOpSingle, compileStandardOpSingle, compileBinSingle, Code.StoreFree,
          Op.StoreFree, Op.exactBin]
  | load =>
    exact ⟨trivial, trivial, trivial, readWordSingleCode_storeFree.rename, trivial⟩
  | store => exact ho.elim

/-- Writing a `w₁`-fitting value to register `d` preserves `SingleRel` when `w₁ ≤ w₂`. -/
theorem singleRel_set {r base S w₁ w₂ : ℕ} (hle : w₁ ≤ w₂) {src : Data r}
    {tgt : Data (singleRegs r)} (hrel : SingleRel r base S w₁ w₂ src tgt) (d : Fin r) {v : ℕ}
    (hv : Fits w₁ v) : SingleRel r base S w₁ w₂ (src.set d v) (tgt.set (singleReg r d) v) where
  tgt_bounded := hrel.tgt_bounded.set (hv.mono hle)
  src_regs_lt i := by by_cases h : i = d <;> simp [h, hv, hrel.src_regs_lt]
  base_eq := by grind [hrel.base_eq]
  width_eq := by grind [hrel.width_eq]
  reg_eq i := by grind [hrel.reg_eq i]
  packed := hrel.packed

private theorem singleRel_set_scratch {r base S w₁ w₂ : ℕ} {src : Data r}
    {tgt : Data (singleRegs r)} (hrel : SingleRel r base S w₁ w₂ src tgt) (k : Fin 10) {v : ℕ}
    (hv : Fits w₂ v) : SingleRel r base S w₁ w₂ src (tgt.set (singleScratch r k) v) where
  tgt_bounded := hrel.tgt_bounded.set hv
  src_regs_lt := hrel.src_regs_lt
  base_eq := by grind [hrel.base_eq]
  width_eq := by grind [hrel.width_eq]
  reg_eq i := by grind [hrel.reg_eq i]
  packed := hrel.packed

private theorem compileBinSingle_execBounded {isExact : Bool} {r base S w₁ w₂ : ℕ}
    (hle : w₁ ≤ w₂) (f : BinOp) (d i j : Fin r) {src : Data r} {tgt : Data (singleRegs r)}
    (hrel : SingleRel r base S w₁ w₂ src tgt) {v : ℕ}
    (hev : evalWordBin isExact f (src.regs i) (src.regs j) = some v) (hv : Fits w₁ v) :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileBinSingle isExact f d i j) tgt y 4 ∧
      SingleRel r base S w₁ w₂ (src.set d v) y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
  let L := base + packedWords S w₁ w₂
  have hexact (hf : f.evalExact (src.regs i) (src.regs j) = some v) :
      ∃ y, ExecBounded w₂ L (.op (.exactBin f (singleReg r d) (singleReg r i) (singleReg r j)))
          tgt y 4 ∧
        SingleRel r base S w₁ w₂ (src.set d v) y ∧ ∀ addr < base, y.mem addr = tgt.mem addr :=
    ⟨_, (exactBinBounded (by
        rw [hrel.reg_eq, hrel.reg_eq]
        exact hf) (hv.mono hle)).mono
        (by omega), singleRel_set hle hrel d hv, fun _ _ => rfl⟩
  have hdivMod (zCode : Code .exact (singleRegs r)) (zVal : ℕ) (hzf : Fits w₁ zVal)
      (hzeq : src.regs j = 0 → v = zVal)
      (hnzeq : src.regs j ≠ 0 → f.evalExact (src.regs i) (src.regs j) = some v)
      (hzexec : ∀ t0 : Data (singleRegs r), SingleRel r base S w₁ w₂ src t0 →
        ExecBounded w₂ L zCode t0 (t0.set (singleReg r d) zVal) 1) :
      ∃ y, ExecBounded w₂ L (.seq (.op (.const (singleScratch r 0) 0))
          (.branch (.eq (singleReg r j) (singleScratch r 0)) zCode
            (.op (.exactBin f (singleReg r d) (singleReg r i) (singleReg r j))))) tgt y 4 ∧
        SingleRel r base S w₁ w₂ (src.set d v) y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
    let t0 := tgt.set (singleScratch r 0) 0
    have ht0 := singleRel_set_scratch hrel 0 (fits_zero w₂)
    by_cases hz : src.regs j = 0
    · rw [hzeq hz]
      exact ⟨_, ((ExecBounded.const (fits_zero w₂)).seq
        (.branch_pos (by simp [ht0.reg_eq, hz]) (hzexec t0 ht0))).mono (by omega),
        singleRel_set hle ht0 d hzf, fun _ _ => rfl⟩
    · exact ⟨_, ((ExecBounded.const (fits_zero w₂)).seq
        (.branch_neg (by simp [ht0.reg_eq, hz])
          (exactBinBounded (by
            rw [ht0.reg_eq, ht0.reg_eq]
            exact hnzeq hz) (hv.mono hle)))).mono
        (by omega), singleRel_set hle ht0 d hv, fun _ _ => rfl⟩
  cases isExact
  · simp only [evalWordBin, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hev
    subst hev
    cases f with
    | sub =>
      by_cases hlt : src.regs i < src.regs j
      · rw [show BinOp.sub.eval (src.regs i) (src.regs j) = 0 by simp; omega]
        exact ⟨_, (ExecBounded.branch_pos (by simp [hrel.reg_eq, hlt])
          (ExecBounded.const (fits_zero w₂))).mono (by omega),
          singleRel_set hle hrel d (fits_zero w₁), fun _ _ => rfl⟩
      · exact ⟨_, (ExecBounded.branch_neg (by simp [hrel.reg_eq, hlt])
          (exactBinBounded (by
            rw [hrel.reg_eq, hrel.reg_eq]
            simp only [BinOp.evalExact, BinOp.eval, Nat.le_of_not_lt hlt, ↓reduceIte])
            (hv.mono hle))).mono (by omega), singleRel_set hle hrel d hv, fun _ _ => rfl⟩
    | div =>
      exact hdivMod _ 0 (fits_zero w₁) (fun hz => by simp [hz]) (fun hz => by simp [hz])
        (fun _ _ => ExecBounded.const (fits_zero w₂))
    | mod =>
      exact hdivMod _ (src.regs i) (hrel.src_regs_lt i) (fun hz => by simp [hz])
        (fun hz => by simp [hz]) (fun _ ht0 => copyEq (ht0.reg_eq i))
    | add | mul | and | or | xor | shiftLeft | shiftRight => exact hexact rfl
  · simp only [evalWordBin, ↓reduceIte] at hev
    exact hexact hev

private theorem singleRel_of_scratch {r base S w₁ w₂ : ℕ} {src src' : Data r}
    {tgt : Data (singleRegs r)} {y : Data 10} (hrel : SingleRel r base S w₁ w₂ src tgt)
    (hyb : (y.extend (singleScratch r) tgt).Bounded w₂) (hsrc' : ∀ i, Fits w₁ (src'.regs i))
    (hregs : ∀ i, src'.regs i = src.regs i) (hpack : PackedMem base S w₁ w₂ src'.mem y.mem) :
    SingleRel r base S w₁ w₂ src' (y.extend (singleScratch r) tgt) where
  tgt_bounded := hyb
  src_regs_lt := hsrc'
  base_eq := by grind [hrel.base_eq]
  width_eq := by grind [hrel.width_eq]
  reg_eq i := by grind [hrel.reg_eq i]
  packed := hpack

private theorem singleCopyScratch_exec {r base S w₁ w₂ L : ℕ} {src : Data r}
    {tgt : Data (singleRegs r)} (hrel : SingleRel r base S w₁ w₂ src tgt) (k : Fin 10)
    (s : Fin (singleRegs r)) {v : ℕ} (hs : tgt.regs s = v) :
    ExecBounded (B := .exact) w₂ L (.op (.copy (singleScratch r k) s)) tgt
      (tgt.set (singleScratch r k) v) 1 ∧
      SingleRel r base S w₁ w₂ src (tgt.set (singleScratch r k) v) :=
  ⟨copyEq hs, singleRel_set_scratch hrel k (hs ▸ hrel.tgt_bounded.1 s)⟩

/-- Every frontier-bounded source data instruction over `wordBasis isExact` is simulated by
`compileOpSingle` within `singleStepFactor` (`57`) exact-basis instructions under the tight frontier
`base + packedWords S w₁ w₂`, preserving all memory strictly below `base`. -/
theorem compileOpSingle_execBounded {isExact : Bool} {r base S w₁ w₂ : ℕ}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {o : Op (wordBasis isExact) r} {src src' : Data r} {tgt : Data (singleRegs r)}
    (hrel : SingleRel r base S w₁ w₂ src tgt) (hb : o.BoundedAccess S src)
    (he : o.eval w₁ src = some src') :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileOpSingle isExact o) tgt y
        singleStepFactor ∧
      SingleRel r base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
  let L := base + packedWords S w₁ w₂
  have hsinj := singleScratch_injective r
  cases o with
  | const d v =>
    obtain ⟨hv, rfl⟩ := Data.put_eq_some.mp he
    exact ⟨_, (ExecBounded.const (hv.mono hle)).mono (by decide),
      singleRel_set hle hrel d hv, fun _ _ => rfl⟩
  | copy d s =>
    cases he
    exact ⟨_, (hrel.reg_eq s ▸ ExecBounded.copy).mono (by decide),
      singleRel_set hle hrel d (hrel.src_regs_lt s), fun _ _ => rfl⟩
  | alu f d args =>
    obtain ⟨v, hv_int, hv, rfl⟩ := Op.eval_alu_eq_some.mp he
    cases isExact <;> cases f with
    | width =>
      cases hv_int
      exact ⟨_, (copyEq hrel.width_eq).mono (by decide),
        singleRel_set hle hrel d hv, fun _ _ => rfl⟩
    | bin f =>
      first
      | exact (compileBinSingle_execBounded (isExact := false) hle f d (args (0 : Fin 2))
          (args (1 : Fin 2)) hrel hv_int hv).imp fun _ ⟨hx, hr, hm⟩ => ⟨hx.mono (by decide), hr, hm⟩
      | exact (compileBinSingle_execBounded (isExact := true) hle f d (args (0 : Fin 2))
          (args (1 : Fin 2)) hrel hv_int hv).imp fun _ ⟨hx, hr, hm⟩ => ⟨hx.mono (by decide), hr, hm⟩
  | load d a =>
    cases he
    obtain ⟨h0, hr0⟩ := singleCopyScratch_exec (L := L) hrel 0 _ hrel.base_eq
    obtain ⟨h1, hr1⟩ := singleCopyScratch_exec (L := L) hr0 1 _ (hr0.reg_eq a)
    obtain ⟨h2, hr2⟩ := singleCopyScratch_exec (L := L) hr1 9 _ hr1.width_eq
    set t2 := ((tgt.set (singleScratch r 0) base).set (singleScratch r 1) (src.regs a)).set
      (singleScratch r 9) w₁
    obtain ⟨y, hy, hym, _, _, hy2⟩ := readWordSingleCode_execBounded
      (x := t2.comap (singleScratch r)) hw₂ hle hb hfit (hr2.tgt_bounded.comap _)
      (by grind) (by grind) (by grind)
    have hrn := hy.rename hsinj
    have hrel' := singleRel_of_scratch (src' := src) hr2 (hrn.bounded hr2.tgt_bounded)
      hrel.src_regs_lt (fun _ => rfl) (by simpa [t2, hym] using hrel.packed)
    have hext2 : (y.extend (singleScratch r) t2).regs (singleScratch r 2) = src.mem (src.regs a) :=
      by grind [Data.comap_mem, Data.set_mem, hrel.packed.read_eq _ hb]
    exact ⟨_, (h0.seq (h1.seq (h2.seq (hrn.seq (copyEq (d := singleReg r d) hext2))))).mono
        (by decide),
      singleRel_set hle hrel' d (hrel.packed.read_eq _ hb ▸ readWord_lt base w₁ w₂ tgt.mem _),
      fun _ _ => by simp [t2, hym]⟩
  | store a s =>
    cases he
    obtain ⟨h0, hr0⟩ := singleCopyScratch_exec (L := L) hrel 0 _ hrel.base_eq
    obtain ⟨h1, hr1⟩ := singleCopyScratch_exec (L := L) hr0 1 _ (hr0.reg_eq a)
    obtain ⟨h2, hr2⟩ := singleCopyScratch_exec (L := L) hr1 2 _ (hr1.reg_eq s)
    obtain ⟨h3, hr3⟩ := singleCopyScratch_exec (L := L) hr2 9 _ hr2.width_eq
    set t3 := (((tgt.set (singleScratch r 0) base).set (singleScratch r 1) (src.regs a)).set
      (singleScratch r 2) (src.regs s)).set (singleScratch r 9) w₁
    obtain ⟨y, hy, hym, _⟩ := writeWordSingleCode_execBounded (val := src.regs s)
      (x := t3.comap (singleScratch r)) hw₂ hle hb hfit (hr3.tgt_bounded.comap _)
      (by grind) (by grind) (by grind) (by grind)
    have hrn := h0.seq (h1.seq (h2.seq (h3.seq (hy.rename hsinj))))
    exact ⟨_, hrn.mono (by decide),
      singleRel_of_scratch hr3 (hrn.bounded hrel.tgt_bounded) hrel.src_regs_lt (fun _ => rfl)
        (by simpa [t3, hym] using hrel.packed.write hw₂ hb (hrel.src_regs_lt s)),
      fun _ ha => by simpa [t3, hym] using writeWord_outside hw₂ tgt.mem hb (src.regs s) (.inl ha)⟩

/-- Compile a structured program onto the single-register growing layout using caller-supplied
`compileRand` for `Code.rand` nodes (reused by randomized word-size simulation). -/
def compileCodeSingleWithRand (isExact : Bool) {r : ℕ}
    (compileRand : Fin r → Fin r → Code .exact (singleRegs r)) :
    Code (wordBasis isExact) r → Code .exact (singleRegs r)
  | .skip => .skip
  | .op o => compileOpSingle isExact o
  | .rand d s => compileRand d s
  | .seq c₁ c₂ =>
    .seq (compileCodeSingleWithRand isExact compileRand c₁)
      (compileCodeSingleWithRand isExact compileRand c₂)
  | .branch t p q =>
    .branch (t.rename (singleReg r)) (compileCodeSingleWithRand isExact compileRand p)
      (compileCodeSingleWithRand isExact compileRand q)
  | .loop t body =>
    .loop (t.rename (singleReg r)) (compileCodeSingleWithRand isExact compileRand body)
  | .loopUntil t body =>
    .loopUntil (t.rename (singleReg r)) (compileCodeSingleWithRand isExact compileRand body)

/-- Equation lemma for `compileCodeSingleWithRand` on `Code.skip`. -/
@[simp] theorem compileCodeSingleWithRand_skip (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (singleRegs r)) :
    compileCodeSingleWithRand isExact f .skip = .skip := by
  unfold compileCodeSingleWithRand
  rfl

/-- Equation lemma for `compileCodeSingleWithRand` on `Code.op`. -/
@[simp] theorem compileCodeSingleWithRand_op (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (singleRegs r)) (o : Op (wordBasis isExact) r) :
    compileCodeSingleWithRand isExact f (.op o) = compileOpSingle isExact o := by
  unfold compileCodeSingleWithRand
  rfl

/-- Equation lemma for `compileCodeSingleWithRand` on `Code.rand`. -/
@[simp] theorem compileCodeSingleWithRand_rand (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (singleRegs r)) (d s : Fin r) :
    compileCodeSingleWithRand isExact f (.rand d s) = f d s := by
  unfold compileCodeSingleWithRand
  rfl

/-- Equation lemma for `compileCodeSingleWithRand` on `Code.seq`. -/
@[simp] theorem compileCodeSingleWithRand_seq (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (singleRegs r)) (c₁ c₂ : Code (wordBasis isExact) r) :
    compileCodeSingleWithRand isExact f (.seq c₁ c₂) =
      .seq (compileCodeSingleWithRand isExact f c₁) (compileCodeSingleWithRand isExact f c₂) := by
  rw [compileCodeSingleWithRand]

/-- Equation lemma for `compileCodeSingleWithRand` on `Code.branch`. -/
@[simp] theorem compileCodeSingleWithRand_branch (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (singleRegs r)) (t : Cond r)
    (p q : Code (wordBasis isExact) r) :
    compileCodeSingleWithRand isExact f (.branch t p q) =
      .branch (t.rename (singleReg r)) (compileCodeSingleWithRand isExact f p)
        (compileCodeSingleWithRand isExact f q) := by
  rw [compileCodeSingleWithRand]

/-- Equation lemma for `compileCodeSingleWithRand` on `Code.loop`. -/
@[simp] theorem compileCodeSingleWithRand_loop (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (singleRegs r)) (t : Cond r)
    (body : Code (wordBasis isExact) r) :
    compileCodeSingleWithRand isExact f (.loop t body) =
      .loop (t.rename (singleReg r)) (compileCodeSingleWithRand isExact f body) := by
  rw [compileCodeSingleWithRand]

/-- Equation lemma for `compileCodeSingleWithRand` on `Code.loopUntil`. -/
@[simp] theorem compileCodeSingleWithRand_loopUntil (isExact : Bool) {r : ℕ}
    (f : Fin r → Fin r → Code .exact (singleRegs r)) (t : Cond r)
    (body : Code (wordBasis isExact) r) :
    compileCodeSingleWithRand isExact f (.loopUntil t body) =
      .loopUntil (t.rename (singleReg r)) (compileCodeSingleWithRand isExact f body) := by
  rw [compileCodeSingleWithRand]

/-- Deterministic specialization of `compileCodeSingleWithRand`, forwarding `Code.rand` to a target
`Code.rand` instruction (which faults under deterministic execution). -/
def compileCodeSingle (isExact : Bool) {r : ℕ} :
    Code (wordBasis isExact) r → Code .exact (singleRegs r) :=
  compileCodeSingleWithRand isExact fun d s => .rand (singleReg r d) (singleReg r s)

/-- Condition truth is preserved across `singleReg` renaming under `SingleRel`. -/
theorem cond_holds_single {r base S w₁ w₂ : ℕ} {src : Data r} {tgt : Data (singleRegs r)}
    (hrel : SingleRel r base S w₁ w₂ src tgt) (t : Cond r) :
    (t.rename (singleReg r)).Holds tgt ↔ t.Holds src := by
  cases t <;> simp [Cond.rename, Cond.Holds, hrel.reg_eq]

/-- Frontier-bounded simulation of `compileCodeSingleWithRand` for `w₁ ≤ w₂` and `0 < w₂` (valid for
any `compileRand` hook, since `ExecBoundedExact` never executes `Code.rand`). -/
theorem compileCodeSingleWithRand_execBounded {isExact : Bool} {r base S w₁ w₂ n : ℕ}
    (compileRand : Fin r → Fin r → Code .exact (singleRegs r))
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (singleRegs r)}
    (hrel : SingleRel r base S w₁ w₂ src tgt) (h : ExecBoundedExact w₁ S c src src' n) :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeSingleWithRand isExact compileRand c) tgt y (singleStepFactor * n) ∧
      SingleRel r base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr := by
  induction h generalizing tgt with
  | skip => exact ⟨tgt, ExecBoundedExact.skip.within, hrel, fun _ _ => rfl⟩
  | op hb ho =>
    simpa [Nat.mul_one] using compileOpSingle_execBounded hw₂ hle hfit hrel hb ho
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨u, hu, hru, hmu⟩ := ih₁ hrel
    obtain ⟨y, hy, hry, hmy⟩ := ih₂ hru
    exact ⟨y, (hu.seq hy).mono (by grind), hry, fun a ha => (hmy a ha).trans (hmu a ha)⟩
  | branch_pos ht _ ih =>
    obtain ⟨y, hy, hry, hmy⟩ := ih hrel
    exact ⟨y, (ExecBounded.branch_pos ((cond_holds_single hrel _).mpr ht) hy).mono (by grind),
      hry, hmy⟩
  | branch_neg ht _ ih =>
    obtain ⟨y, hy, hry, hmy⟩ := ih hrel
    exact ⟨y, (ExecBounded.branch_neg (mt (cond_holds_single hrel _).mp ht) hy).mono (by grind),
      hry, hmy⟩
  | loop_exit ht =>
    exact ⟨tgt, (ExecBounded.loop_exit (mt (cond_holds_single hrel _).mp ht)).mono (by decide),
      hrel, fun _ _ => rfl⟩
  | loop_iter ht _ _ ihb ihl =>
    obtain ⟨u, hu, hru, hmu⟩ := ihb hrel
    obtain ⟨y, hy, hry, hmy⟩ := ihl hru
    exact ⟨y, (ExecBounded.loop_iter ((cond_holds_single hrel _).mpr ht) hu hy).mono (by grind),
      hry, fun a ha => (hmy a ha).trans (hmu a ha)⟩
  | loopUntil_exit ht =>
    exact ⟨tgt, (ExecBoundedExact.loopUntil_exit ((cond_holds_single hrel _).mpr ht)).within.mono
      (by decide), hrel, fun _ _ => rfl⟩
  | loopUntil_iter ht _ _ ihb ihl =>
    obtain ⟨u, hu, hru, hmu⟩ := ihb hrel
    obtain ⟨y, ⟨m₁, hm₁, he₁⟩, hry, hmy⟩ := ihl hru
    obtain ⟨m₀, hm₀, he₀⟩ := hu
    exact ⟨y, ⟨m₀ + m₁ + 2, by grind, ExecBoundedExact.loopUntil_iter
      (mt (cond_holds_single hrel _).mp ht) he₀ he₁⟩, hry, fun a ha => (hmy a ha).trans (hmu a ha)⟩

/-- Frontier-bounded simulation of deterministic `compileCodeSingle` for `w₁ ≤ w₂` and `0 < w₂`. -/
theorem compileCodeSingle_execBounded {isExact : Bool} {r base S w₁ w₂ n : ℕ}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (singleRegs r)}
    (hrel : SingleRel r base S w₁ w₂ src tgt) (h : ExecBoundedExact w₁ S c src src' n) :
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileCodeSingle isExact c) tgt y
        (singleStepFactor * n) ∧
      SingleRel r base S w₁ w₂ src' y ∧ ∀ addr < base, y.mem addr = tgt.mem addr :=
  compileCodeSingleWithRand_execBounded _ hw₂ hle hfit hrel h


end Cslib.WordRAM.WordSize
