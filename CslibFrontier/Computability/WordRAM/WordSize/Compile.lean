/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Compile.Single
public import CslibFrontier.Computability.WordRAM.WordSize.Compile.Multi
import CslibFrontier.Computability.WordRAM.BoundedExecRename
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Tactic.Ring

/-!
# Core bidirectional Word-RAM word-size compiler

Runtime-dispatched bidirectional Word-RAM word-size compiler (`compileCodeWithRand`, `compileCode`)
together with re-exports of the limb conversion (`Compile.Limbs`), growing single-register
(`Compile.Single`), and multi-limb (`Compile.MultiBase`, `Compile.Multi`) submodules.

## Main definitions

* `Cslib.WordRAM.WordSize.bidirRegs`, `bidirSingleMap`, `unpackAllRegsCode`,
  `packAllRegsCode`, `compileCodeWithRand`, `compileCode`, `doubleWidthInit`.

## Main results

* `bidirSingleMap_injective`, `unpackAllRegsCode_isRegOnlyCode`, `unpackAllRegsCode_exec`,
  `packAllRegsCode_isRegOnlyCode`, `packAllRegsCode_exec`, `compileCodeWithRand_def`,
  `compileCodeWithRand_execBounded`, `compileCode_execBounded`, `runWidthRule_execWithin`,
  `isRegOnlyCode_mapSimulates`, `runWidthRule_execBounded`, `doubleWidthInit_isRegOnlyCode`,
  `doubleWidthInit_exec`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_cons value_congr value_eq_zero_of_forall
  one_lt_radix radix_sq_le radix_fits)
open Cslib.WordRAM.Multiword.Workspace (total carry base zero IsDigit digit_ne)
open Cslib.WordRAM.Multiword.Schoolbook (registers registers_bounds nodup_registers)
open Cslib.WordRAM.Multiword.Exact

/-! ## Section 5: Runtime-dispatched bidirectional compiler -/

/-- Physical register count of the runtime-dispatched bidirectional compiler: the multi-limb file
plus `r` dedicated single-word lanes for the `w₁ ≤ w₂` fast path. -/
abbrev bidirRegs (r C : ℕ) : ℕ := multiRegs r (3 * C) + r

/-- Injective embedding of the single-register layout into `bidirRegs r C`, sharing `base`, `w₁`,
and the first `10` scratch slots while placing logical registers in the upper `r` lanes. -/
@[expose] def bidirSingleMap (r C : ℕ) (k : Fin (singleRegs r)) : Fin (bidirRegs r C) :=
  if h1 : k.val < r then Fin.natAdd (multiRegs r (3 * C)) ⟨k.val, h1⟩
  else if k.val = r then Fin.castAdd r (multiBaseReg r (3 * C))
  else if k.val = r + 1 then Fin.castAdd r (multiWidthReg r (3 * C))
  else Fin.castAdd r (multiScratch r (3 * C) ⟨k.val - (r + 2), by grind⟩)

/-- `bidirSingleMap r C` is injective. -/
theorem bidirSingleMap_injective (r C : ℕ) : Function.Injective (bidirSingleMap r C) := by
  intro a b h
  have hv := congrArg Fin.val h
  unfold bidirSingleMap at hv
  split_ifs at hv <;> exact Fin.ext (by grind)

@[local grind =] private theorem extend_castAdd_apply {n m : ℕ} (z : Data n) (x : Data (n + m))
    (i : Fin n) : (z.extend (Fin.castAdd m) x).regs (Fin.castAdd m i) = z.regs i :=
  (Fin.castAdd_injective n m).extend_apply z.regs x.regs i

@[local grind =] private theorem extend_castAdd_natAdd {n m : ℕ} (z : Data n) (x : Data (n + m))
    (j : Fin m) : (z.extend (Fin.castAdd m) x).regs (Fin.natAdd n j) = x.regs (Fin.natAdd n j) :=
  Function.extend_apply' z.regs x.regs _ fun ⟨_, h⟩ => by grind

@[local grind =] private theorem extend_bidirScratch_of_mem {r d m : ℕ} (hm : m ≤ 7 * d + 14)
    (z : Data m) (x : Data (multiRegs r d + r)) {j : Fin (multiRegs r d + r)}
    (hlo : r * d + 4 ≤ j.val) (hhi : j.val < r * d + 4 + m) :
    (z.extend (Fin.castAdd r ∘ scratchEmbed r d m hm) x).regs j =
      z.regs ⟨j.val - (r * d + 4), by omega⟩ := by
  have hinj := (Fin.castAdd_injective (multiRegs r d) r).comp (scratchEmbed_injective r d m hm)
  have heq : j = (Fin.castAdd r ∘ scratchEmbed r d m hm) ⟨j.val - (r * d + 4), by omega⟩ :=
    Fin.ext (by grind)
  conv_lhs => rw [heq]
  exact hinj.extend_apply z.regs x.regs _

@[local grind =] private theorem extend_bidirScratch_of_outside {r d m : ℕ} (hm : m ≤ 7 * d + 14)
    (z : Data m) (x : Data (multiRegs r d + r)) {j : Fin (multiRegs r d + r)}
    (hj : j.val < r * d + 4 ∨ r * d + 4 + m ≤ j.val) :
    (z.extend (Fin.castAdd r ∘ scratchEmbed r d m hm) x).regs j = x.regs j :=
  Function.extend_apply' z.regs x.regs j fun ⟨_, h⟩ => by
    have := congrArg Fin.val h
    grind

private theorem copyEqW {r w : ℕ} {d s : Fin r} {x : Data r} {v : ℕ} (h : x.regs s = v) :
    ExecWithin (B := .exact) w (.op (.copy d s)) x (x.set d v) 1 := by
  subst h
  exact ExecWithin.copy

private def unpackOneReg (r d : ℕ) (i : Fin r) : Code .exact (multiRegs r d + r) :=
  .seq ((copyToScratch r d i 9 (by omega)).rename (Fin.castAdd r)) <|
  .seq ((assembleLimbsCode d).rename (Fin.castAdd r ∘ scratchEmbed r d (d + 9) (by omega))) <|
  .op (.copy (Fin.natAdd (multiRegs r d) i) (Fin.castAdd r (multiScratch r d ⟨5, by grind⟩)))

private def unpackPrefixRegs (r d : ℕ) : (k : ℕ) → k ≤ r → Code .exact (multiRegs r d + r)
  | 0, _ => .skip
  | k + 1, hk => .seq (unpackPrefixRegs r d k (by omega)) (unpackOneReg r d ⟨k, hk⟩)

/-- Assemble all `r` multi-limb logical registers (`multiLimbList r d i`) into the upper `r`
single-word lanes (`Fin.natAdd (multiRegs r d) i`). -/
def unpackAllRegsCode (r d : ℕ) : Code .exact (multiRegs r d + r) :=
  unpackPrefixRegs r d r le_rfl


/-- `unpackAllRegsCode` uses only register instructions. -/
theorem unpackAllRegsCode_isRegOnlyCode (r d : ℕ) : IsRegOnlyCode (unpackAllRegsCode r d) := by
  have go (k : ℕ) (hk : k ≤ r) : IsRegOnlyCode (unpackPrefixRegs r d k hk) := by
    induction k with
    | zero => trivial
    | succ k ih =>
      exact ⟨ih _, isRegOnlyCode_rename _ _ (copyBank_isRegOnlyCode _ _ _),
        isRegOnlyCode_rename _ _ (assembleLimbsCode_isRegOnlyCode d), trivial⟩
  exact go r le_rfl

/-- When `w₁ ≤ w₂` and `2 ≤ w₂`, `unpackAllRegsCode r (3 * C)` populates a valid `SingleRel` view
along `bidirSingleMap r C` in `r * (10 * (3 * C) + 17)` instructions without touching memory. -/
theorem unpackAllRegsCode_exec {r C base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hle : w₁ ≤ w₂)
    {src : Data r} {x : Data (bidirRegs r C)}
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src (x.comap (Fin.castAdd r))) :
    ∃ y, ExecWithin w₂ (unpackAllRegsCode r (3 * C)) x y (r * (10 * (3 * C) + 17)) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧
      SingleRel r base S w₁ w₂ src (y.comap (bidirSingleMap r C)) := by
  let d := 3 * C
  have go (k : ℕ) (hk : k ≤ r) :
      ∃ y, ExecWithin w₂ (unpackPrefixRegs r d k hk) x y (k * (10 * d + 17)) ∧
        y.mem = x.mem ∧
        MultiRel r d base S w₁ w₂ src (y.comap (Fin.castAdd r)) ∧
        ∀ j : Fin r, j.val < k → y.regs (Fin.natAdd (multiRegs r d) j) = src.regs j := by
    induction k with
    | zero =>
      exact ⟨x, (Cslib.Program.ExecWithin.skip (T := 0)).mono (by omega), rfl, hrel,
        fun _ hj => by omega⟩
    | succ k ih =>
      obtain ⟨u, hu, hum, hru, huj⟩ := ih (by omega)
      let i : Fin r := ⟨k, hk⟩
      obtain ⟨v₁, hv₁, hrv₁, hmv₁, hmap₁, _⟩ :=
        copyToScratch_rel_exec (L := 0) (by omega : 9 + d ≤ _) hru i
      let u₁ := v₁.extend (Fin.castAdd r) u
      have hu₁ := hv₁.toExecWithin.rename (Fin.castAdd_injective _ _)
      let hmA : d + 9 ≤ 7 * d + 14 := by omega
      have hma : (assembleIn d).map (v₁.comap (scratchEmbed r d _ hmA)).regs =
          (multiLimbList r d i).map (u.comap (Fin.castAdd r)).regs :=
        (comap_slice_map hmA (show 9 + d ≤ d + 9 by omega) v₁).trans hmap₁
      obtain ⟨z, hz, _, _, hzout, hzm, _⟩ := assembleLimbsCode_exec hw₂
        (v₁.comap (scratchEmbed r d _ hmA)) (bounded_of_map_eq hma (hru.limbs_bounded i))
      have hzb : z.Bounded w₂ := hz.bounded (hrv₁.tgt_bounded.comap _)
      have hcomp : u₁.comap (Fin.castAdd r ∘ scratchEmbed r d _ hmA) =
          v₁.comap (scratchEmbed r d _ hmA) := Data.ext (funext fun _ => by grind) rfl
      let fA := Fin.castAdd r ∘ scratchEmbed r d _ hmA
      have hfA : Function.Injective fA :=
        (Fin.castAdd_injective _ _).comp (scratchEmbed_injective _ _ _ _)
      let u₂ := z.extend fA u₁
      have hu₂ := (hcomp ▸ hz).rename hfA
      have hsrc_fit : Fits w₂ (src.regs i) := (hrel.src_regs_lt i).mono hle
      have hsrc_le : src.regs i ≤ 2 ^ w₂ - 1 := Nat.le_sub_one_of_lt hsrc_fit
      have hval_i : value (radix w₂) (v₁.comap (scratchEmbed r d _ hmA)) (assembleIn d) =
          src.regs i := (value_of_map_eq hma).trans (hru.reg_eq i)
      have hu₂_5 : u₂.regs (Fin.castAdd r (multiScratch r d ⟨5, by grind⟩)) = src.regs i := by
        grind [Nat.min_eq_left hsrc_le]
      let y := u₂.set (Fin.natAdd (multiRegs r d) i) (src.regs i)
      have hall : ExecWithin w₂ (unpackPrefixRegs r d (k + 1) hk) x y ((k + 1) * (10 * d + 17)) :=
        (hu.seq (hu₁.seq (hu₂.seq (copyEqW hu₂_5)))).mono (by
          rw [Nat.add_mul, Nat.one_mul]
          omega)
      have hycb : (y.comap (Fin.castAdd r)).Bounded w₂ :=
        ⟨fun l => by
          by_cases hmem : r * d + 4 ≤ l.val ∧ l.val < r * d + 4 + (d + 9)
          · have : (y.comap (Fin.castAdd r)).regs l = z.regs ⟨l.val - (r * d + 4), by omega⟩ := by
              grind
            exact this ▸ hzb.1 _
          · have : (y.comap (Fin.castAdd r)).regs l = v₁.regs l := by grind
            exact this ▸ hrv₁.tgt_bounded.1 l, hzb.2⟩
      refine ⟨y, hall, hzm.trans (hmv₁.trans hum),
        multiRel_frame_ge hrv₁ hycb (fun _ _ => by grind) hzm, fun j hj => by
          by_cases hjk : j = i
          · grind
          · have := huj j (by grind); grind⟩
  obtain ⟨y, hy, hym, hry, hyj⟩ := go r le_rfl
  have hyb : y.Bounded w₂ := ⟨fun q => by
    by_cases hq : q.val < multiRegs r d
    · exact hry.tgt_bounded.1 ⟨q.val, hq⟩
    · let j : Fin r := ⟨q.val - multiRegs r d, by omega⟩
      have hqj : q = Fin.natAdd (multiRegs r d) j := Fin.ext (by dsimp [j]; omega)
      exact hqj ▸ (hyj j j.isLt).symm ▸ (hrel.src_regs_lt j).mono hle,
    hry.tgt_bounded.2⟩
  exact ⟨y, hy, hyb, hym, ⟨⟨fun k => hyb.1 _, hyb.2⟩, hrel.src_regs_lt,
    by simpa [bidirSingleMap, singleBaseReg] using hry.base_eq,
    by simpa [bidirSingleMap, singleWidthReg] using hry.width_eq,
    fun i => by simpa [bidirSingleMap, singleReg, i.isLt] using hyj i i.isLt, hry.packed⟩⟩

private def packOneReg (r d : ℕ) (i : Fin r) : Code .exact (multiRegs r d + r) :=
  .seq (.op (.copy (Fin.castAdd r (multiScratch r d ⟨4, by grind⟩))
    (Fin.natAdd (multiRegs r d) i))) <|
  .seq ((splitWordCode d).rename (Fin.castAdd r ∘ scratchEmbed r d (d + 5) (by omega))) <|
  (copyFromScratch r d 5 (by omega) i).rename (Fin.castAdd r)

private def packPrefixRegs (r d : ℕ) : (k : ℕ) → k ≤ r → Code .exact (multiRegs r d + r)
  | 0, _ => .skip
  | k + 1, hk => .seq (packPrefixRegs r d k (by omega)) (packOneReg r d ⟨k, hk⟩)

/-- Split the upper `r` single-word lanes (`Fin.natAdd (multiRegs r d) i`) back into the `r`
multi-limb logical registers (`multiLimbList r d i`). -/
def packAllRegsCode (r d : ℕ) : Code .exact (multiRegs r d + r) :=
  packPrefixRegs r d r le_rfl

/-- `packAllRegsCode` uses only register instructions. -/
theorem packAllRegsCode_isRegOnlyCode (r d : ℕ) : IsRegOnlyCode (packAllRegsCode r d) := by
  have go (k : ℕ) (hk : k ≤ r) : IsRegOnlyCode (packPrefixRegs r d k hk) := by
    induction k with
    | zero => trivial
    | succ k ih =>
      exact ⟨ih _, trivial, isRegOnlyCode_rename _ _ (splitWordCode_isRegOnlyCode d),
        isRegOnlyCode_rename _ _ (copyBank_isRegOnlyCode _ _ _)⟩
  exact go r le_rfl

/-- When `2 ≤ w₂` and `w₁ ≤ C * w₂`, `packAllRegsCode r (3 * C)` writes a valid `MultiRel` view
along `Fin.castAdd r` from a `SingleRel` view along `bidirSingleMap r C` in
`r * (3 * (3 * C) + 8)` instructions without touching memory. -/
theorem packAllRegsCode_exec {r C base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    {src : Data r} {x : Data (bidirRegs r C)} (hxb : x.Bounded w₂)
    (hrel : SingleRel r base S w₁ w₂ src (x.comap (bidirSingleMap r C))) :
    ∃ y, ExecWithin w₂ (packAllRegsCode r (3 * C)) x y (r * (3 * (3 * C) + 8)) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧
      MultiRel r (3 * C) base S w₁ w₂ src (y.comap (Fin.castAdd r)) := by
  let d := 3 * C
  have hcap2 := two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC)
  have go (k : ℕ) (hk : k ≤ r) :
      ∃ y, ExecWithin w₂ (packPrefixRegs r d k hk) x y (k * (3 * d + 8)) ∧
        y.Bounded w₂ ∧ y.mem = x.mem ∧
        y.regs (Fin.castAdd r (multiBaseReg r d)) = base ∧
        y.regs (Fin.castAdd r (multiWidthReg r d)) = w₁ ∧
        (∀ j : Fin r, y.regs (Fin.natAdd (multiRegs r d) j) = src.regs j) ∧
        (∀ j : Fin r, j.val < k →
          Bounded (radix w₂) (y.comap (Fin.castAdd r)) (multiLimbList r d j) ∧
          value (radix w₂) (y.comap (Fin.castAdd r)) (multiLimbList r d j) = src.regs j) := by
    induction k with
    | zero =>
      exact ⟨x, (Cslib.Program.ExecWithin.skip (T := 0)).mono (by omega), hxb, rfl,
        by simpa [bidirSingleMap, singleBaseReg] using hrel.base_eq,
        by simpa [bidirSingleMap, singleWidthReg] using hrel.width_eq,
        fun j => by simpa [bidirSingleMap, singleReg, j.isLt] using hrel.reg_eq j,
        fun _ hj => by omega⟩
    | succ k ih =>
      obtain ⟨u, hu, hub, hum, hubase, huw, hulane, hulimb⟩ := ih (by omega)
      let i : Fin r := ⟨k, hk⟩
      let u₁ := u.set (Fin.castAdd r (multiScratch r d ⟨4, by grind⟩)) (src.regs i)
      let hmS : d + 5 ≤ 7 * d + 14 := by omega
      let fS := Fin.castAdd r ∘ scratchEmbed r d _ hmS
      have hfS : Function.Injective fS :=
        (Fin.castAdd_injective _ _).comp (scratchEmbed_injective _ _ _ _)
      obtain ⟨z, hz, hzb, hzval, hzm, _⟩ := splitWordCode_exec hw₂ d (u₁.comap fS)
        (by
          have : (u₁.comap fS).regs (splitWordIn d) = src.regs i := by grind
          exact this ▸ hulane i ▸ hub.1 (Fin.natAdd _ i))
      let u₂ := z.extend fS u₁
      obtain ⟨v, hv, hvm, hvout, hvfr⟩ := copyBank_exec (scratchSlice r d 5 d (by omega))
        (multiLimb r d i) (multiScratch r d ⟨0, by grind⟩) (multiLimb_injective r d i)
        (fun _ _ _ => by grind)
        w₂ (u₂.comap (Fin.castAdd r))
      let y := v.extend (Fin.castAdd r) u₂
      have hall : ExecWithin w₂ (packPrefixRegs r d (k + 1) hk) x y ((k + 1) * (3 * d + 8)) :=
        (hu.seq ((copyEqW (hulane i)).seq ((hz.rename hfS).seq
          (hv.rename (Fin.castAdd_injective _ _))))).mono (by
            rw [Nat.add_mul, Nat.one_mul]
            omega)
      have hpres (a : Fin (multiRegs r d)) (ha : a.val < r * d + 2)
          (hnd : ∀ l, multiLimb r d i l ≠ a) :
          y.regs (Fin.castAdd r a) = u.regs (Fin.castAdd r a) := by grind [hvfr a hnd]
      have hmap_i : (multiLimbList r d i).map (y.comap (Fin.castAdd r)).regs =
          (splitWordOut d).map z.regs := by
        refine List.ext_getElem (by simp [multiLimbList, splitWordOut, registers]) fun m hm₁ _ => ?_
        have hm : m < d := by simpa [multiLimbList] using hm₁
        simp only [splitWordOut, multiLimbList, registers, List.getElem_map, List.getElem_ofFn,
          Data.comap_regs]
        grind [hvout ⟨m, hm⟩]
      have hmod := Nat.mod_eq_of_lt (lt_of_lt_of_le (hrel.src_regs_lt i) hcap2)
      refine ⟨y, hall, hall.bounded hxb, hvm.trans (hzm.trans hum),
        (hpres _ (by simp) fun _ _ => by grind).trans hubase,
        (hpres _ (by simp) fun _ _ => by grind).trans huw,
        fun j => by grind [hulane j], fun j hj => ?_⟩
      by_cases hji : j = i
      · subst hji
        have hv_i := (value_of_map_eq hmap_i).trans hzval
        have hin_i : (u₁.comap fS).regs (splitWordIn d) = src.regs i := by grind
        exact ⟨bounded_of_map_eq hmap_i hzb, by rwa [hin_i, hmod] at hv_i⟩
      · have hjeq : ∀ a ∈ multiLimbList r d j,
            (y.comap (Fin.castAdd r)).regs a = (u.comap (Fin.castAdd r)).regs a := fun a ha => by
          obtain ⟨l, rfl⟩ := List.mem_ofFn.mp ha
          exact hpres _ (Nat.lt_trans (multiLimb_lt r d j l) (by omega))
            (fun m => multiLimb_ne_of_ne r d (Ne.symm hji) m l)
        obtain ⟨hbj, hvj⟩ := hulimb j (by grind)
        exact ⟨fun a ha => hjeq a ha ▸ hbj a ha, (value_congr hjeq).trans hvj⟩
  obtain ⟨y, hy, hyb, hym, hbase, hw, _, hlimbs⟩ := go r le_rfl
  exact ⟨y, hy, hyb, hym, ⟨⟨fun k => hyb.1 _, hyb.2⟩, hrel.src_regs_lt, hbase, hw,
    fun i => (hlimbs i i.isLt).1, fun i => (hlimbs i i.isLt).2, hym ▸ hrel.packed⟩⟩

/-- Runtime-dispatched bidirectional compiler accepting caller-supplied `Code.rand` handlers for
the growing (`randSingle`) and shrinking (`randMulti`) branches. -/
def compileCodeWithRand (isExact : Bool) (C : ℕ) {r : ℕ}
    (randSingle : Fin r → Fin r → Code .exact (singleRegs r))
    (randMulti : Fin r → Fin r → Code .exact (multiRegs r (3 * C)))
    (c : Code (wordBasis isExact) r) : Code .exact (bidirRegs r C) :=
  .seq (.op (.exactWidth (Fin.castAdd r (multiScratch r (3 * C) ⟨0, by grind⟩)))) <|
  .branch (.lt (Fin.castAdd r (multiScratch r (3 * C) ⟨0, by grind⟩))
      (Fin.castAdd r (multiWidthReg r (3 * C))))
    ((compileCodeMultiWithRand isExact C randMulti c).rename (Fin.castAdd r))
    (.seq (unpackAllRegsCode r (3 * C)) <|
      .seq ((compileCodeSingleWithRand isExact randSingle c).rename (bidirSingleMap r C)) <|
      packAllRegsCode r (3 * C))

/-- Unfolding equation exposing the runtime dispatch body of `compileCodeWithRand` for plain-import
module clients. -/
theorem compileCodeWithRand_def (isExact : Bool) (C : ℕ) {r : ℕ}
    (randSingle : Fin r → Fin r → Code .exact (singleRegs r))
    (randMulti : Fin r → Fin r → Code .exact (multiRegs r (3 * C)))
    (c : Code (wordBasis isExact) r) :
    compileCodeWithRand isExact C randSingle randMulti c =
      .seq (.op (.exactWidth (Fin.castAdd r (multiScratch r (3 * C) ⟨0, by grind⟩))))
        (.branch (.lt (Fin.castAdd r (multiScratch r (3 * C) ⟨0, by grind⟩))
          (Fin.castAdd r (multiWidthReg r (3 * C))))
        ((compileCodeMultiWithRand isExact C randMulti c).rename (Fin.castAdd r))
        (.seq (unpackAllRegsCode r (3 * C))
          (.seq ((compileCodeSingleWithRand isExact randSingle c).rename (bidirSingleMap r C))
            (packAllRegsCode r (3 * C))))) := by
  unfold compileCodeWithRand
  rfl

/-- Deterministic runtime-dispatched bidirectional compiler reading `w₂` via `Op.exactWidth` and
dispatching `w₁ ≤ w₂` to the single-register path and `w₂ < w₁` to the multi-limb path. -/
def compileCode (isExact : Bool) (C : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (bidirRegs r C) :=
  compileCodeWithRand isExact C
    (fun d s => .rand (singleReg r d) (singleReg r s))
    (fun _ _ => .rand ⟨0, by grind⟩ ⟨0, by grind⟩) c

/-- Frontier-bounded simulation of `compileCodeWithRand` across both `w₁ ≤ w₂` (single-register
dilation `singleStepFactor = 57` plus one-time register conversion `r * (39 * C + 25) + 3`) and
`w₂ < w₁ ≤ C * w₂` (multi-limb dilation `multiStepFactor C (maxConstBits c)` plus `2`). -/
theorem compileCodeWithRand_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (randSingle : Fin r → Fin r → Code .exact (singleRegs r))
    (randMulti : Fin r → Fin r → Code .exact (multiRegs r (3 * C)))
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂)
        (compileCodeWithRand isExact C randSingle randMulti c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr := by
  let L := base + packedWords S w₁ w₂
  let wSlot := Fin.castAdd r (multiScratch r (3 * C) ⟨0, by grind⟩)
  let t₁ := tgt.set wSlot w₂
  have h1 : ExecBounded (B := .exact) w₂ L (.op (.exactWidth wSlot)) tgt t₁ 1 :=
    ExecBounded.alu rfl (fits_self w₂)
  have ht₁b : t₁.Bounded w₂ := h1.bounded htb
  have hrel₁ : MultiRel r (3 * C) base S w₁ w₂ src (t₁.comap (Fin.castAdd r)) :=
    multiRel_frame_ge hrel ⟨fun k => ht₁b.1 _, ht₁b.2⟩ (fun _ _ => by grind) rfl
  have hw_eq : t₁.regs (Fin.castAdd r (multiWidthReg r (3 * C))) = w₁ := hrel₁.width_eq
  by_cases hle : w₁ ≤ w₂
  · obtain ⟨u, hu, hub, hum, hru⟩ := unpackAllRegsCode_exec hw₂ hle hrel₁
    obtain ⟨v, hv, hrv, hmv⟩ :=
      compileCodeSingleWithRand_execBounded randSingle (by omega) hle hfit hru h
    let u₁ := v.extend (bidirSingleMap r C) u
    have hu₁ := hv.rename (bidirSingleMap_injective r C)
    have hru₁ : SingleRel r base S w₁ w₂ src' (u₁.comap (bidirSingleMap r C)) := by
      simpa [u₁, Data.comap_extend (bidirSingleMap_injective r C)] using hrv
    obtain ⟨y, hy, hyb, hym, hry⟩ := packAllRegsCode_exec hw₂ hC (hu₁.bounded hub) hru₁
    have hcond : ¬Cond.Holds (.lt wSlot (Fin.castAdd r (multiWidthReg r (3 * C)))) t₁ := by
      grind [Cond.Holds]
    refine ⟨y, ?_, hyb, hry,
      fun addr ha => (congrFun hym addr).trans ((hmv addr ha).trans (congrFun hum addr))⟩
    rw [ite_eq_left hle]
    unfold compileCodeWithRand
    exact (h1.seq (ExecBounded.branch_neg hcond
      ((ExecBounded.of_execWithin_regOnly (unpackAllRegsCode_isRegOnlyCode _ _) hu).seq
        (hu₁.seq (ExecBounded.of_execWithin_regOnly (packAllRegsCode_isRegOnlyCode _ _) hy))))).mono
      (by
        dsimp only [singleStepFactor]
        ring_nf
        omega)
  · obtain ⟨v, hv, hrv, hmv⟩ := compileCodeMultiWithRand_execBounded randMulti hw₂ hC hfit hrel₁ h
    have hv' := hv.rename (Fin.castAdd_injective (multiRegs r (3 * C)) r)
    have hcond : Cond.Holds (.lt wSlot (Fin.castAdd r (multiWidthReg r (3 * C)))) t₁ := by
      grind [Cond.Holds]
    refine ⟨v.extend (Fin.castAdd r) t₁, ?_, hv'.bounded ht₁b,
      by simpa [Data.comap_extend (Fin.castAdd_injective _ _)] using hrv, hmv⟩
    rw [ite_eq_right hle]
    unfold compileCodeWithRand
    exact (h1.seq (ExecBounded.branch_pos hcond hv')).mono (by omega)

/-- Frontier-bounded simulation of deterministic `compileCode` across both growing (`w₁ ≤ w₂`) and
shrinking (`w₂ < w₁ ≤ C * w₂`) regimes under the tight frontier `base + packedWords S w₁ w₂`. -/
theorem compileCode_execBounded {isExact : Bool} {C r base S w₁ w₂ n : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src src' : Data r} {tgt : Data (bidirRegs r C)}
    (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * C) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecBoundedExact w₁ S c src src' n) :
    let T := if w₁ ≤ w₂ then singleStepFactor * n + r * (13 * (3 * C) + 25) + 3
      else multiStepFactor C (maxConstBits c) * n + 2
    ∃ y, ExecBounded w₂ (base + packedWords S w₁ w₂) (compileCode isExact C c) tgt y T ∧
      y.Bounded w₂ ∧ MultiRel r (3 * C) base S w₁ w₂ src' (y.comap (Fin.castAdd r)) ∧
      ∀ addr < base, y.mem addr = tgt.mem addr :=
  compileCodeWithRand_execBounded _ _ hw₂ hC hfit htb hrel h

/-- Basis simulation preserves register-only code (`IsRegOnlyCode`). -/
theorem isRegOnlyCode_mapSimulates {B B' : Basis} {r : ℕ} (φ : B.Simulates B')
    {c : Code B r} (h : IsRegOnlyCode c) : IsRegOnlyCode (c.mapSimulates φ) := by
  induction c with
  | op o => cases o <;> exact h
  | skip | rand _ _ => exact h
  | seq _ _ ih₁ ih₂ | branch _ _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | loop _ _ ih | loopUntil _ _ ih => exact ih h

/-- Any register-only `ExecWithin` execution leaves memory unchanged. -/
theorem execWithin_mem_eq_of_isRegOnlyCode {B : Basis} {r w T : ℕ} {c : Code B r}
    (hreg : IsRegOnlyCode c) {x y : Data r} (h : ExecWithin w c x y T) : y.mem = x.mem :=
  let ⟨_, _, hex⟩ := ExecBounded.of_execWithin_regOnly (L := 0) hreg h
  funext fun a => hex.mem_eq_of_ge (Nat.zero_le a)

/-- Execute a write-free 2-register width rule `initW : Code B 2` renamed onto distinct registers
`(d, s)`, setting `v.regs d = v₀` while preserving memory and every register outside `{d, s}`. -/
theorem runWidthRule_execWithin {B : Basis} {n w v₀ T_w : ℕ} {d s : Fin n} (hne : d ≠ s)
    {initW : Code B 2}
    (hinit : ∀ x : Data 2, x.Bounded w →
      ∃ y, ExecWithin w initW x y T_w ∧ y.mem = x.mem ∧ y.regs 0 = v₀)
    {u : Data n} (hu : u.Bounded w) :
    ∃ v, ExecWithin w (initW.rename (fun | 0 => d | 1 => s : Fin 2 → Fin n)) u v T_w ∧
      v.Bounded w ∧ v.mem = u.mem ∧ v.regs d = v₀ ∧
      ∀ q, q ≠ d → q ≠ s → v.regs q = u.regs q := by
  let emb : Fin 2 → Fin n | 0 => d | 1 => s
  have hinj : Function.Injective emb := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
    match a, b with
    | 0, 0 | 1, 1 => rfl
    | 0, 1 => exact absurd hab hne
    | 1, 0 => exact absurd hab.symm hne
  obtain ⟨z, hz, hzm, hz0⟩ := hinit (u.comap emb) (hu.comap _)
  have hren := hz.rename hinj
  refine ⟨z.extend emb u, hren, hren.bounded hu, hzm,
    (hinj.extend_apply z.regs u.regs 0).trans hz0, fun q hqd hqs =>
      Data.extend_regs_of_forall_ne z u q fun ⟨k, hk⟩ h => match k with
        | 0 => hqd h.symm
        | 1 => hqs h.symm⟩

/-- Execute a register-only 2-register width rule `initW : Code B 2` renamed onto distinct
registers `(d, s)` under an arbitrary address bound `L`, setting `v.regs d = v₀` while preserving
memory and every register outside `{d, s}`. -/
theorem runWidthRule_execBounded {B : Basis} {n w v₀ T_w L : ℕ} {d s : Fin n} (hne : d ≠ s)
    {initW : Code B 2} (hreg : IsRegOnlyCode initW)
    (hinit : ∀ x : Data 2, x.Bounded w → ∃ y, ExecWithin w initW x y T_w ∧ y.regs 0 = v₀)
    {u : Data n} (hu : u.Bounded w) :
    ∃ v, ExecBounded w L (initW.rename (fun | 0 => d | 1 => s : Fin 2 → Fin n)) u v T_w ∧
      v.Bounded w ∧ v.mem = u.mem ∧ v.regs d = v₀ ∧
      ∀ q, q ≠ d → q ≠ s → v.regs q = u.regs q := by
  obtain ⟨v, hv, hvb, hvm, hv0, hout⟩ := runWidthRule_execWithin hne
    (fun x hx => let ⟨y, hy, hy0⟩ := hinit x hx
      ⟨y, hy, execWithin_mem_eq_of_isRegOnlyCode hreg hy, hy0⟩) hu
  exact ⟨v, ExecBounded.of_execWithin_regOnly (isRegOnlyCode_rename _ _ hreg) hv, hvb, hvm, hv0,
    hout⟩

/-- Standard 2-instruction register-only width rule setting register `0` to `2 * w₂` on target width
`w₂` (`3 ≤ w₂`). -/
def doubleWidthInit : Code .exact 2 :=
  .seq (.op (.exactWidth 0)) (.op (.exactBin .add 0 0 0))

/-- `doubleWidthInit` executes only register instructions. -/
theorem doubleWidthInit_isRegOnlyCode : IsRegOnlyCode doubleWidthInit :=
  ⟨trivial, trivial⟩

/-- Execute `doubleWidthInit` in `2` steps on any width `3 ≤ w₂`, setting register `0` to `2 * w₂`
without modifying memory. -/
theorem doubleWidthInit_exec {w₂ : ℕ} (hw₂ : 3 ≤ w₂) (x : Data 2) :
    ∃ y, ExecWithin w₂ doubleWidthInit x y 2 ∧ y.mem = x.mem ∧ y.regs 0 = 2 * w₂ := by
  let x1 := x.set 0 w₂
  have h1 : ExecWithin (B := .exact) w₂ (.op (.exactWidth 0)) x x1 1 :=
    ExecWithin.alu rfl (fits_self w₂)
  have h2 : ExecWithin (B := .exact) w₂ (.op (.exactBin .add 0 0 0)) x1 (x1.set 0 (2 * w₂)) 1 :=
    ExecWithin.alu (by
      simp only [Basis.exact, StandardOp.evalExact, BinOp.evalExact, x1, Data.set_regs, Nat.two_mul]
      rfl) (Nat.two_mul_lt_two_pow hw₂)
  exact ⟨_, h1.seq h2, rfl, by simp⟩

end Cslib.WordRAM.WordSize
