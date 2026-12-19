/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.Computability.WordRAM.WordSize.Compile

/-!
# Bidirectional Word-RAM Lane Bridge, Fixed-Memory Invariant, and Packed-End Gadgets

Shared single-word lane layout, register-only lane packing/unpacking (`packSelectedRegs`,
`unpackSelectedRegs`), calling-convention adapters (`laneInput`, `laneEncode`, `laneArgMatch`,
`laneDecode`), fixed-memory representation (`fixedDecode`, `fixedRep`), persistent subroutine
register slots (`subBaseReg`, `subWidthReg`, `uniformInitParams`), and overflow-free packed-end /
frontier gadgets (`packedEndReg`, `packedEndWithWidthRule`, `setFrontierFromLimb`).
-/

universe u

public section

namespace Cslib.DataStructure.WordRAM.WordSize

open Cslib.WordRAM Cslib.WordRAM.WordSize
open scoped Cslib.WordRAM.WordSize
open Cslib.WordRAM.Multiword (radix value Bounded value_congr one_lt_radix)
open Cslib.WordRAM.Multiword.Schoolbook (registers)

/-! ## §1. Shared bidirectional lane layout and register-only I/O bridge -/

/-- Caller-facing single-word lane for logical register `i : Fin r` inside `multiRegs r d + r`. -/
abbrev lane (r d : ℕ) (i : Fin r) : Fin (multiRegs r d + r) :=
  Fin.natAdd (multiRegs r d) i

/-- Instruction budget for packing `k` single-word lanes into `d`-limb registers. -/
abbrev packSteps (d k : ℕ) : ℕ := k * (3 * d + 8)

/-- Instruction budget for unpacking `k` `d`-limb registers into single-word lanes. -/
abbrev unpackSteps (d k : ℕ) : ℕ := k * (10 * d + 17)

/-- Combined per-call instruction budget for lane packing and unpacking. -/
abbrev ioOverhead (d k_in k_out : ℕ) : ℕ := packSteps d k_in + unpackSteps d k_out

/-- Per-source-step instruction dilation of deterministic `compileCode`. -/
abbrev detStepFactor (C w₁ w₂ maxBits : ℕ) : ℕ :=
  if w₁ ≤ w₂ then singleStepFactor else multiStepFactor C maxBits

/-- Per-call runtime-dispatch and bidirectional conversion overhead of deterministic `compileCode`.
-/
abbrev detBodyOverhead (r C w₁ w₂ : ℕ) : ℕ :=
  if w₁ ≤ w₂ then r * (13 * (3 * C) + 25) + 3 else 2

/-- Logical registers with indices in `regs` overwritten from the caller-facing lanes of `phys`. -/
@[expose] def updateFromLanes (r d : ℕ) (regs : List (Fin r))
    (phys : Fin (multiRegs r d + r) → ℕ) (src : Data r) : Data r where
  regs j := if j ∈ regs then phys (lane r d j) else src.regs j
  mem := src.mem

/-- Updating lanes preserves every source register outside `regs`. -/
theorem updateFromLanes_of_not_mem {r d : ℕ} {regs : List (Fin r)}
    {phys : Fin (multiRegs r d + r) → ℕ} {src : Data r} {j : Fin r} (hj : j ∉ regs) :
    (updateFromLanes r d regs phys src).regs j = src.regs j := by
  simp [updateFromLanes, hj]

/-- Updating all registers flagged by `input` reproduces `src.prepare input`. -/
theorem updateFromLanes_eq_prepare {r d : ℕ} {regs : List (Fin r)} {input : Fin r → Bool}
    (hcov : ∀ i, input i = true → i ∈ regs) (honly : ∀ i ∈ regs, input i = true)
    (phys : Fin (multiRegs r d + r) → ℕ) (src : Data r) :
    updateFromLanes r d regs phys src = src.prepare input (fun i => phys (lane r d i)) :=
  Data.ext (funext fun j => by
    cases hj : input j
    · simp [updateFromLanes, hj, show j ∉ regs from fun hm => by simpa [hj] using honly j hm]
    · simp [updateFromLanes, hj, hcov j hj]) rfl

/-- Decode the multi-limb prefix of `z : Data (multiRegs r d + r)` into a logical `Data r`, filling
addresses `≥ S` with `0`. -/
@[expose] def fixedDecode (r d base S w₁ w₂ : ℕ) (z : Data (multiRegs r d + r)) : Data r where
  regs i := value (radix w₂) (z.comap (Fin.castAdd r)) (multiLimbList r d i)
  mem a := if a < S then readWord base w₁ w₂ z.mem a else 0

/-- `fixedDecode` recovers `src` under `MultiRel` whenever `src.mem` vanishes at addresses `≥ S`. -/
theorem fixedDecode_eq {r d base S w₁ w₂ : ℕ} {src : Data r} {z : Data (multiRegs r d + r)}
    (hrel : MultiRel r d base S w₁ w₂ src (z.comap (Fin.castAdd r)))
    (htail : ∀ a, S ≤ a → src.mem a = 0) :
    fixedDecode r d base S w₁ w₂ z = src :=
  Data.ext (funext hrel.reg_eq) (funext fun i => by
    dsimp only [fixedDecode]
    split_ifs with hi
    · exact hrel.packed.read_eq i hi
    · exact (htail i (Nat.not_lt.mp hi)).symm)

/-- Combine upper access bound `base + packedWords S w₁ w₂` and lower-prefix preservation `< base`
into `Modifies` on the tight packed block footprint. -/
theorem modifies_packed {base S w₁ w₂ : ℕ} {m₁ m₂ : ℕ → ℕ}
    (hlo : ∀ a < base, m₂ a = m₁ a) (hhi : ∀ a, base + packedWords S w₁ w₂ ≤ a → m₂ a = m₁ a) :
    Modifies (Block.mk base (packedWords S w₁ w₂)).footprint m₁ m₂ := fun a ha =>
  (lt_or_ge a base).elim (hlo a) fun h =>
    hhi a (Nat.not_lt.mp fun hlt => ha (Block.mem_footprint.mpr ⟨h, hlt⟩))

private def packOneLane (r d : ℕ) (i : Fin r) : Code .exact (multiRegs r d + r) :=
  .seq (.op (.copy (Fin.castAdd r (multiScratch r d ⟨4, by grind⟩)) (lane r d i)))
    ((Code.seq ((splitWordCode d).rename (scratchEmbed r d (d + 5) (by omega)))
      (copyFromScratch r d 5 (by omega) i)).rename (Fin.castAdd r))

/-- Pack the listed caller-facing single-word lanes `lane r d i` into their `d`-limb registers. -/
def packSelectedRegs (r d : ℕ) : List (Fin r) → Code .exact (multiRegs r d + r)
  | [] => .skip
  | i :: rest => .seq (packSelectedRegs r d rest) (packOneLane r d i)

/-- `packSelectedRegs` executes only register instructions (no memory accesses or `rand`). -/
theorem packSelectedRegs_isRegOnlyCode (r d : ℕ) (regs : List (Fin r)) :
    IsRegOnlyCode (packSelectedRegs r d regs) := by
  induction regs with
  | nil => trivial
  | cons i _ ih =>
    exact ⟨ih, trivial, isRegOnlyCode_rename _ _
      ⟨isRegOnlyCode_rename _ _ (splitWordCode_isRegOnlyCode d),
        copyFromScratch_isRegOnlyCode r d 5 (by omega) i⟩⟩

/-- Packing `regs` updates `MultiRel` via `updateFromLanes` in `packSteps d regs.length` steps,
preserving memory and every caller-facing lane. -/
theorem packSelectedRegs_exec {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (hcap : 2 ^ w₁ ≤ radix w₂ ^ d) (regs : List (Fin r)) {src : Data r}
    {x : Data (multiRegs r d + r)} (hxb : x.Bounded w₂)
    (hrel : MultiRel r d base S w₁ w₂ src (x.comap (Fin.castAdd r)))
    (hfit : ∀ i ∈ regs, Fits w₁ (x.regs (lane r d i))) :
    ∃ y, ExecWithin w₂ (packSelectedRegs r d regs) x y (packSteps d regs.length) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧ (∀ j, y.regs (lane r d j) = x.regs (lane r d j)) ∧
      MultiRel r d base S w₁ w₂ (updateFromLanes r d regs x.regs src)
        (y.comap (Fin.castAdd r)) := by
  induction regs with
  | nil => exact ⟨x, Cslib.Program.ExecWithin.skip, hxb, rfl, fun _ => rfl, hrel⟩
  | cons i rest ih =>
    obtain ⟨u, hu, hub, hum, hul, hru⟩ := ih fun j hj => hfit j (List.mem_cons_of_mem _ hj)
    let u₁ := u.set (Fin.castAdd r (multiScratch r d ⟨4, by grind⟩)) (x.regs (lane r d i))
    have hc := (copyEq (w := w₂) (L := 0) (d := Fin.castAdd r (multiScratch r d ⟨4, by grind⟩))
      (hul i)).toExecWithin
    have hru₁ : MultiRel r d base S w₁ w₂ (updateFromLanes r d rest x.regs src)
        (u₁.comap (Fin.castAdd r)) :=
      multiRel_frame_ge hru ((hc.bounded hub).comap _) (fun _ _ => by grind) rfl
    let hm : d + 5 ≤ 7 * d + 14 := by omega
    obtain ⟨z, hz, hzb, hzval, hzm, _⟩ := splitWordCode_exec hw₂ d
      ((u₁.comap (Fin.castAdd r)).comap (scratchEmbed r d _ hm))
      (hru₁.tgt_bounded.1 (scratchEmbed r d _ hm (splitWordIn d)))
    obtain ⟨h1, hrel_z⟩ :=
      execScratchRegOnly (L := 0) hm (splitWordCode_isRegOnlyCode d) hru₁ hz hzm
    have hmap : (List.ofFn (scratchSlice r d 5 d (by omega))).map
        (z.extend (scratchEmbed r d _ hm) (u₁.comap (Fin.castAdd r))).regs =
        (splitWordOut d).map z.regs := by
      simpa [splitWordOut, registers] using extend_slice_map hm (by omega) z _
    obtain ⟨v, hv, hrv, hvm⟩ := copyFromScratch_exec (w₁ := w₁) (L := 0) (by omega : 5 + d ≤ _)
      hrel_z i (hfit i List.mem_cons_self) (bounded_of_map_eq hmap hzb)
      ((value_of_map_eq hmap).trans (hzval.trans (by
        simpa [u₁, scratchEmbed, splitWordIn] using
          Nat.mod_eq_of_lt (lt_of_lt_of_le (hfit i List.mem_cons_self) hcap))))
    have hinj := Fin.castAdd_injective (multiRegs r d) r
    have hall : ExecWithin w₂ (packSelectedRegs r d (i :: rest)) x (v.extend (Fin.castAdd r) u₁)
        (packSteps d (i :: rest).length) :=
      (hu.seq (hc.seq ((h1.toExecWithin.seq hv.toExecWithin).rename hinj))).mono (by
        simp only [packSteps, List.length_cons, Nat.succ_mul]
        omega)
    exact ⟨_, hall, hall.bounded hxb, (hvm.trans hzm).trans hum,
      fun j => (Data.extend_regs_of_forall_ne _ _ _ fun _ => by grind).trans (by grind [hul j]),
      by
        have hsrc_eq : (updateFromLanes r d rest x.regs src).set i (x.regs (lane r d i)) =
            updateFromLanes r d (i :: rest) x.regs src :=
          Data.ext (funext fun j => by by_cases hji : j = i <;> simp [hji, updateFromLanes]) rfl
        simpa only [Data.comap_extend hinj, hsrc_eq] using hrv⟩

private def unpackOneToReg (r d : ℕ) (i : Fin r) (dst : Fin (multiRegs r d + r)) :
    Code .exact (multiRegs r d + r) :=
  .seq ((Code.seq (copyToScratch r d i 9 (by omega))
    ((assembleLimbsCode d).rename (scratchEmbed r d (d + 9) (by omega)))).rename (Fin.castAdd r))
    (.op (.copy dst (Fin.castAdd r (multiScratch r d ⟨5, by grind⟩))))

private theorem unpackOneToReg_isRegOnlyCode (r d : ℕ) (i : Fin r)
    (dst : Fin (multiRegs r d + r)) : IsRegOnlyCode (unpackOneToReg r d i dst) :=
  ⟨isRegOnlyCode_rename _ _ ⟨copyToScratch_isRegOnlyCode r d i 9 (by omega),
    isRegOnlyCode_rename _ _ (assembleLimbsCode_isRegOnlyCode d)⟩, trivial⟩

/-- Unpack the listed `d`-limb logical registers into their caller-facing single-word lanes
`lane r d i`, saturating values `≥ 2 ^ w₂` to `2 ^ w₂ - 1`. -/
def unpackSelectedRegs (r d : ℕ) : List (Fin r) → Code .exact (multiRegs r d + r)
  | [] => .skip
  | i :: rest => .seq (unpackSelectedRegs r d rest) (unpackOneToReg r d i (lane r d i))

/-- `unpackSelectedRegs` executes only register instructions (no memory accesses or `rand`). -/
theorem unpackSelectedRegs_isRegOnlyCode (r d : ℕ) (regs : List (Fin r)) :
    IsRegOnlyCode (unpackSelectedRegs r d regs) := by
  induction regs with
  | nil => trivial
  | cons i _ ih => exact ⟨ih, unpackOneToReg_isRegOnlyCode r d i (lane r d i)⟩

private theorem unpackOneToReg_exec {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (i : Fin r)
    (dst : Fin (multiRegs r d + r))
    (hdst_low : ∀ j : Fin (multiRegs r d), j.val < r * d + 2 → Fin.castAdd r j ≠ dst)
    {src : Data r} {u : Data (multiRegs r d + r)} (hub : u.Bounded w₂)
    (hru : MultiRel r d base S w₁ w₂ src (u.comap (Fin.castAdd r))) :
    ∃ y, ExecWithin w₂ (unpackOneToReg r d i dst) u y (10 * d + 17) ∧
      y.Bounded w₂ ∧ y.mem = u.mem ∧
      MultiRel r d base S w₁ w₂ src (y.comap (Fin.castAdd r)) ∧
      y.regs dst = min (src.regs i) (2 ^ w₂ - 1) ∧
      ∀ j, lane r d j ≠ dst → y.regs (lane r d j) = u.regs (lane r d j) := by
  obtain ⟨v, hv, hrv, hvm, hvmap, _⟩ :=
    copyToScratch_rel_exec (L := 0) (by omega : 9 + d ≤ _) hru i
  let hmA : d + 9 ≤ 7 * d + 14 := by omega
  have hma : (assembleIn d).map (v.comap (scratchEmbed r d _ hmA)).regs =
      (multiLimbList r d i).map (u.comap (Fin.castAdd r)).regs := by
    simpa [assembleIn, registers, hvmap] using comap_slice_map hmA (show 9 + d ≤ d + 9 by omega) v
  obtain ⟨z, hz, _, _, hzout, hzm, _⟩ :=
    assembleLimbsCode_exec hw₂ _ (bounded_of_map_eq hma (hru.limbs_bounded i))
  obtain ⟨h2, hrz⟩ := execScratchRegOnly (L := 0) hmA (assembleLimbsCode_isRegOnlyCode d) hrv hz hzm
  let u₁ := (z.extend (scratchEmbed r d _ hmA) v).extend (Fin.castAdd r) u
  have hinj := Fin.castAdd_injective (multiRegs r d) r
  have hu₁_5 : u₁.regs (Fin.castAdd r (multiScratch r d ⟨5, by grind⟩)) =
      min (src.regs i) (2 ^ w₂ - 1) :=
    (Data.extend_regs_of_eq hinj _ _ _ _ rfl).trans
      (by grind [(value_of_map_eq hma).trans (hru.reg_eq i)])
  have hall : ExecWithin w₂ (unpackOneToReg r d i dst) u
      (u₁.set dst (min (src.regs i) (2 ^ w₂ - 1))) (10 * d + 17) :=
    (((hv.toExecWithin.seq h2.toExecWithin).rename hinj).seq
      (copyEq (L := 0) hu₁_5).toExecWithin).mono (by omega)
  exact ⟨_, hall, hall.bounded hub, hzm.trans hvm,
    multiRel_frame_ge hrz ((hall.bounded hub).comap _) (fun j hj =>
      (Data.set_regs_of_ne (hdst_low j hj) _).trans (Data.extend_regs_of_eq hinj _ _ j _ rfl)) rfl,
    by simp, fun j hne => (Data.set_regs_of_ne hne _).trans
      (Data.extend_regs_of_forall_ne _ _ _ fun _ => by grind)⟩

/-- Unpacking `regs` preserves `MultiRel`, memory, and lanes outside `regs`, and sets `lane r d i`
to `min (src.regs i) (2 ^ w₂ - 1)` for every `i ∈ regs`. -/
theorem unpackSelectedRegs_exec {r d base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (regs : List (Fin r))
    {src : Data r} {x : Data (multiRegs r d + r)} (hxb : x.Bounded w₂)
    (hrel : MultiRel r d base S w₁ w₂ src (x.comap (Fin.castAdd r))) :
    ∃ y, ExecWithin w₂ (unpackSelectedRegs r d regs) x y (unpackSteps d regs.length) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧
      MultiRel r d base S w₁ w₂ src (y.comap (Fin.castAdd r)) ∧
      (∀ i ∈ regs, y.regs (lane r d i) = min (src.regs i) (2 ^ w₂ - 1)) ∧
      (∀ j ∉ regs, y.regs (lane r d j) = x.regs (lane r d j)) := by
  induction regs with
  | nil =>
    exact ⟨x, Cslib.Program.ExecWithin.skip, hxb, rfl, hrel, (fun _ h => nomatch h),
      fun _ _ => rfl⟩
  | cons i rest ih =>
    obtain ⟨u, hu, hub, hum, hru, huin, huout⟩ := ih
    obtain ⟨y, hy, hyb, hym, hry, hyi, hyl⟩ :=
      unpackOneToReg_exec hw₂ i (lane r d i) (fun _ _ => by grind) hub hru
    exact ⟨y, (hu.seq hy).mono (by
        simp only [unpackSteps, List.length_cons, Nat.succ_mul]
        omega),
      hyb, hym.trans hum, hry,
      fun j hj => (eq_or_ne j i).elim (· ▸ hyi) fun hji =>
        (hyl j (by grind)).trans (huin j ((List.mem_cons.mp hj).resolve_left hji)),
      fun j hj => (hyl j (by grind)).trans (huout j fun h => hj (List.mem_cons_of_mem _ h))⟩

/-! ### Shared lane calling-convention adapters -/

/-- Lift a source register input mask to the caller-facing upper lanes of `multiRegs r d + r`. -/
@[expose] def laneInput (r d : ℕ) (input : Fin r → Bool) (q : Fin (multiRegs r d + r)) : Bool :=
  if h : multiRegs r d ≤ q.val then input ⟨q.val - multiRegs r d, by omega⟩ else false

/-- Lift a source argument encoder to the caller-facing upper lanes (`0` elsewhere). -/
@[expose] def laneEncode {O : Type*} (r d : ℕ) (encode : O → Fin r → ℕ)
    (o : O) (q : Fin (multiRegs r d + r)) : ℕ :=
  if h : multiRegs r d ≤ q.val then encode o ⟨q.val - multiRegs r d, by omega⟩ else 0

/-- Lift an inline argument-matching predicate to the caller-facing upper lanes. -/
@[expose] def laneArgMatch {O : Type*} (r d w₁ : ℕ) (input : Fin r → Bool)
    (encode : O → Fin r → ℕ) (argMatch : O → (Fin r → ℕ) → Prop)
    (o : O) (regs : Fin (multiRegs r d + r) → ℕ) : Prop :=
  (∀ rv : Fin r → ℕ, (∀ i, input i = true → rv i = regs (lane r d i)) → argMatch o rv) ∧
  (∀ i, input i = true → Fits w₁ (regs (lane r d i)) ∨ regs (lane r d i) = encode o i)

/-- Decode operation observations from the unpacked single-word lanes listed in `outRegs`. -/
@[expose] def laneDecode {O : Type*} {Result : O → Type*} (r d : ℕ) (outRegs : List (Fin r))
    (decode : (o : O) → (Fin r → ℕ) → Option (Result o))
    (o : O) (regs : Fin (multiRegs r d + r) → ℕ) : Option (Result o) :=
  decode o fun i => if i ∈ outRegs then regs (lane r d i) else 0

@[simp]
theorem laneInput_castAdd (r d : ℕ) (input : Fin r → Bool) (j : Fin (multiRegs r d)) :
    laneInput r d input (Fin.castAdd r j) = false := by
  simp [laneInput, show ¬multiRegs r d ≤ j.val by omega]

@[simp]
theorem laneInput_lane (r d : ℕ) (input : Fin r → Bool) (i : Fin r) :
    laneInput r d input (lane r d i) = input i := by
  simp [laneInput, lane]

@[simp]
theorem laneEncode_lane {O : Type*} (r d : ℕ) (encode : O → Fin r → ℕ) (o : O) (i : Fin r) :
    laneEncode r d encode o (lane r d i) = encode o i := by
  simp [laneEncode, lane]

theorem laneEncode_fit {O : Type*} {r d w₂ : ℕ} {input : Fin r → Bool} {encode : O → Fin r → ℕ}
    {o : O} (hfit : ∀ i, input i = true → Fits w₂ (encode o i)) {q : Fin (multiRegs r d + r)}
    (hq : laneInput r d input q = true) : Fits w₂ (laneEncode r d encode o q) := by
  unfold laneInput at hq
  split_ifs at hq with h
  · simpa [laneEncode, h] using hfit ⟨q.val - multiRegs r d, by omega⟩ hq

section LaneArg

variable {O : Type*} {r d w₁ : ℕ} {input : Fin r → Bool} {encode : O → Fin r → ℕ}
  {argMatch : O → (Fin r → ℕ) → Prop}

private theorem laneArgMatch_of_eq
    (henc : ∀ (o : O) (regs : Fin r → ℕ),
      argMatch o (fun i => if input i then encode o i else regs i))
    {o : O} {rv : Fin (multiRegs r d + r) → ℕ}
    (hi_eq : ∀ i, input i = true → rv (lane r d i) = encode o i) :
    laneArgMatch r d w₁ input encode argMatch o rv :=
  ⟨fun r' hr' =>
    (show r' = fun i => if input i then encode o i else r' i from
      funext fun i => by cases hi : input i <;> simp [hi, hr', hi_eq]) ▸ henc o r',
   fun i hi => Or.inr (hi_eq i hi)⟩

theorem laneEncode_matches
    (henc : ∀ (o : O) (regs : Fin r → ℕ),
      argMatch o (fun i => if input i then encode o i else regs i))
    (o : O) (regs : Fin (multiRegs r d + r) → ℕ) :
    laneArgMatch r d w₁ input encode argMatch o
      (fun q => if laneInput r d input q = true then laneEncode r d encode o q else regs q) :=
  laneArgMatch_of_eq henc fun _ hi => by simp [hi]

theorem laneArgMatch_fits {o : O} {regs : Fin (multiRegs r d + r) → ℕ}
    (harg : laneArgMatch r d w₁ input encode argMatch o regs)
    (hfit : ∀ i, input i = true → Fits w₁ (encode o i)) {inRegs : List (Fin r)}
    (honly : ∀ i ∈ inRegs, input i = true) :
    ∀ i ∈ inRegs, Fits w₁ (regs (lane r d i)) := fun i hi =>
  (harg.2 i (honly i hi)).elim id fun heq => heq ▸ hfit i (honly i hi)

theorem laneArgMatch_update {o : O} {regs : Fin (multiRegs r d + r) → ℕ}
    (harg : laneArgMatch r d w₁ input encode argMatch o regs)
    {inRegs : List (Fin r)} (hcov : ∀ i, input i = true → i ∈ inRegs) (src : Data r) :
    argMatch o (updateFromLanes r d inRegs regs src).regs :=
  harg.1 _ fun i hi => by simp [updateFromLanes, hcov i hi]

end LaneArg

/-- Recover `laneArgMatch` once every lane listed in `inRegs` carries `laneEncode`. -/
theorem laneArgMatch_of_inRegs {O : Type*} {r_ds d w₁ : ℕ} {input : Fin r_ds → Bool}
    {encode : O → Fin r_ds → ℕ} {argMatch : O → (Fin r_ds → ℕ) → Prop}
    (henc : ∀ o (regs : Fin r_ds → ℕ), argMatch o (fun i => if input i then encode o i else regs i))
    {inRegs : List (Fin r_ds)} (hin_cov : ∀ i, input i = true → i ∈ inRegs)
    (o : O) (rv : Fin (multiRegs r_ds d + r_ds) → ℕ)
    (hrv : ∀ i ∈ inRegs, rv (lane r_ds d i) = laneEncode r_ds d encode o (lane r_ds d i)) :
    laneArgMatch r_ds d w₁ input encode argMatch o rv :=
  laneArgMatch_of_eq henc fun i hi => (hrv i (hin_cov i hi)).trans (laneEncode_lane ..)

theorem laneDecode_eq {O : Type*} {Result : O → Type*} {r d w₂ : ℕ} {outRegs : List (Fin r)}
    {decode : (o : O) → (Fin r → ℕ) → Option (Result o)}
    (hout_cov : ∀ o (r₁ r₂ : Fin r → ℕ), (∀ i ∈ outRegs, r₁ i = r₂ i) → decode o r₁ = decode o r₂)
    {o : O} {phys : Fin (multiRegs r d + r) → ℕ} {virt : Fin r → ℕ}
    (hmatch : ∀ i ∈ outRegs, phys (lane r d i) = min (virt i) (2 ^ w₂ - 1))
    (hfit : ∀ i ∈ outRegs, Fits w₂ (virt i)) :
    laneDecode r d outRegs decode o phys = decode o virt :=
  hout_cov o _ _ fun i hi => by
    simp [hi, hmatch i hi, Nat.min_eq_left (Nat.le_sub_one_of_lt (hfit i hi))]

/-- Preparing caller-facing lanes preserves `Bounded w₂` and `MultiRel`, and packing `inRegs`
afterwards matches `src.prepare input (encode o)`. -/
theorem prepare_lane_spec {O : Type*} {r d base S w₁ w₂ : ℕ} {input : Fin r → Bool}
    {encode : O → Fin r → ℕ} {inRegs : List (Fin r)} (hin_cov : ∀ i, input i = true → i ∈ inRegs)
    (hin_only : ∀ i ∈ inRegs, input i = true) {src : Data r} {z : Data (multiRegs r d + r)}
    (o : O) (hzb : z.Bounded w₂) (hrel : MultiRel r d base S w₁ w₂ src (z.comap (Fin.castAdd r)))
    (hfit : ∀ i, input i = true → Fits w₂ (encode o i)) :
    let z' := z.prepare (laneInput r d input) (laneEncode r d encode o)
    z'.Bounded w₂ ∧ MultiRel r d base S w₁ w₂ src (z'.comap (Fin.castAdd r)) ∧
      updateFromLanes r d inRegs z'.regs src = src.prepare input (encode o) := by
  have hpb : (z.prepare (laneInput r d input) (laneEncode r d encode o)).Bounded w₂ :=
    ⟨fun q => by
      dsimp only [Data.prepare]
      split_ifs with hq
      · exact laneEncode_fit hfit hq
      · exact hzb.1 q, hzb.2⟩
  exact ⟨hpb, multiRel_frame_ge hrel (hpb.comap _) (fun _ _ => by simp [Data.prepare]) rfl,
    (updateFromLanes_eq_prepare hin_cov hin_only _ _).trans <|
      Data.ext (funext fun j => by cases hj : input j <;> simp [Data.prepare, hj]) rfl⟩

/-- Updating only `inRegs ⊆ {i | input i = true}` with `w₁`-fitting lane values leaves non-input
registers untouched and preserves `Data.Bounded w₁`. -/
theorem updateFromLanes_frame_bounded {r d w₁ : ℕ} {input : Fin r → Bool} {inRegs : List (Fin r)}
    (hin_only : ∀ i ∈ inRegs, input i = true) {phys : Fin (multiRegs r d + r) → ℕ} {src : Data r}
    (hfit_in : ∀ i ∈ inRegs, Fits w₁ (phys (lane r d i))) (hsrc : src.Bounded w₁) :
    (∀ i, input i = false → (updateFromLanes r d inRegs phys src).regs i = src.regs i) ∧
      (updateFromLanes r d inRegs phys src).Bounded w₁ :=
  ⟨fun _ hi => updateFromLanes_of_not_mem fun hm => by simpa [hi] using hin_only _ hm,
    ⟨fun i => if hi : i ∈ inRegs then by simpa [updateFromLanes, hi] using hfit_in i hi
      else by simpa [updateFromLanes, hi] using hsrc.1 i, hsrc.2⟩⟩

/-! ### Shared fixed-memory representation and subroutine register layout -/

/-- Fixed-memory representation invariant induced on `Data (multiRegs r d + r)` by `MultiRel` and
`fixedDecode`. -/
@[expose] def fixedRep {State : Type u} (r d base S w₁ w₂ : ℕ) (rep : State → Data r → Prop)
    (s : State) (z : Data (multiRegs r d + r)) : Prop :=
  z.Bounded w₂ ∧
  MultiRel r d base S w₁ w₂ (fixedDecode r d base S w₁ w₂ z) (z.comap (Fin.castAdd r)) ∧
  rep s (fixedDecode r d base S w₁ w₂ z)

theorem fixedDecode_congr {r d base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂)
    {input : Fin r → Bool} {z z' : Data (multiRegs r d + r)}
    (hreg : ∀ q, laneInput r d input q = false → z'.regs q = z.regs q)
    (hmem : ∀ a ∈ (Block.mk base (packedWords S w₁ w₂)).footprint, z'.mem a = z.mem a) :
    fixedDecode r d base S w₁ w₂ z' = fixedDecode r d base S w₁ w₂ z :=
  Data.ext (funext fun _ => value_congr fun j _ => hreg _ (laneInput_castAdd r d input j))
    (funext fun a => by
      dsimp only [fixedDecode]
      split_ifs with hi
      · exact readWord_congr hw₂ (fun k hlo hhi => hmem k (Block.mem_footprint.mpr ⟨hlo, hhi⟩)) hi
      · rfl)

theorem fixedRep_supported {State : Type u} {r d base S w₁ w₂ : ℕ} (hw₂ : 0 < w₂)
    {input : Fin r → Bool} {rep : State → Data r → Prop} {s : State}
    {z z' : Data (multiRegs r d + r)}
    (hreg : ∀ q, laneInput r d input q = false → z'.regs q = z.regs q)
    (hmem : ∀ a ∈ (Block.mk base (packedWords S w₁ w₂)).footprint, z'.mem a = z.mem a)
    (hb' : z'.Bounded w₂) (hr : fixedRep r d base S w₁ w₂ rep s z) :
    fixedRep r d base S w₁ w₂ rep s z' :=
  let hd := fixedDecode_congr (S := S) (w₁ := w₁) (w₂ := w₂) hw₂ hreg hmem
  let hrq (j : Fin (multiRegs r d)) := hreg _ (laneInput_castAdd r d input j)
  ⟨hb', ⟨hb'.comap _, hd ▸ hr.2.1.src_regs_lt, (hrq _).trans hr.2.1.base_eq,
    (hrq _).trans hr.2.1.width_eq, fun i j hj => by
      simpa only [Data.comap_regs, hrq j] using hr.2.1.limbs_bounded i j hj,
    fun i => (value_congr fun j _ => hrq j).trans (hd ▸ hr.2.1.reg_eq i),
    hd ▸ hr.2.1.packed.congr hw₂ fun a hlo hhi =>
      (hmem a (Block.mem_footprint.mpr ⟨hlo, hhi⟩)).symm⟩,
    hd ▸ hr.2.2⟩

/-- Persistent base-address register for fixed-memory adjusted subroutines. -/
abbrev subBaseReg (r d : ℕ) : Fin (multiRegs r d + r) := Fin.castAdd r (multiBaseReg r d)

/-- Persistent logical-width register for fixed-memory adjusted subroutines. -/
abbrev subWidthReg (r d : ℕ) : Fin (multiRegs r d + r) := Fin.castAdd r (multiWidthReg r d)

/-- Initialization frontier register for fixed-memory adjusted subroutines. -/
abbrev subFrontierReg (r d : ℕ) : Fin (multiRegs r d + r) :=
  Fin.castAdd r (multiScratch r d ⟨0, by grind⟩)

/-- Loop cursor register used by `zeroFillCode` in fixed-memory adjusted subroutines. -/
abbrev subCurReg (r d : ℕ) : Fin (multiRegs r d + r) :=
  Fin.castAdd r (multiScratch r d ⟨1, by grind⟩)

/-- Zero scratch register used by `zeroFillCode` in fixed-memory adjusted subroutines. -/
abbrev subZeroReg (r d : ℕ) : Fin (multiRegs r d + r) :=
  Fin.castAdd r (multiScratch r d ⟨2, by grind⟩)

/-- One scratch register used by `zeroFillCode` in fixed-memory adjusted subroutines. -/
abbrev subOneReg (r d : ℕ) : Fin (multiRegs r d + r) :=
  Fin.castAdd r (multiScratch r d ⟨3, by grind⟩)

/-- Initialization parameter register map appending `subWidthReg` (carrying `w₁`) after the
`k_init` lifted caller-facing parameter lanes. -/
@[expose] def uniformInitParams {r k_init : ℕ} (d : ℕ) (initParams : Fin k_init → Fin r) :
    Fin (k_init + 1) → Fin (multiRegs r d + r) :=
  Fin.snoc (fun j => lane r d (initParams j)) (subWidthReg r d)

/-- Every slot in `uniformInitParams d initParams` is distinct from `subBaseReg r d`. -/
theorem uniformInitParams_ne_subBaseReg {r d k_init : ℕ} (initParams : Fin k_init → Fin r)
    (j : Fin (k_init + 1)) : uniformInitParams d initParams j ≠ subBaseReg r d := by
  refine Fin.lastCases ?_ (fun _ => ?_) j <;>
  · simp only [uniformInitParams, Fin.snoc_last, Fin.snoc_castSucc]
    grind

theorem subClear_nodup (r d : ℕ) :
    [subCurReg r d, subZeroReg r d, subOneReg r d, subBaseReg r d, subFrontierReg r d].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  grind

theorem subParams_not_clear {r d k_init : ℕ} (initParams : Fin k_init → Fin r)
    (j : Fin (k_init + 1)) :
    uniformInitParams d initParams j ∉ [subCurReg r d, subZeroReg r d, subOneReg r d] := by
  refine Fin.lastCases ?_ (fun _ => ?_) j <;>
  · simp only [uniformInitParams, Fin.snoc_last, Fin.snoc_castSucc, List.mem_cons,
      List.not_mem_nil, or_false, not_or]
    grind

theorem subIncCur_eval {r d w₂ : ℕ} {x : Data (multiRegs r d + r)}
    (h1 : x.regs (subOneReg r d) = 1) (hfit : Fits w₂ (x.regs (subCurReg r d) + 1)) :
    (Op.exactBin .add (subCurReg r d) (subCurReg r d) (subOneReg r d)).eval w₂ x =
      some (x.set (subCurReg r d) (x.regs (subCurReg r d) + 1)) := by
  simp only [Op.eval_exactBin, BinOp.evalExact, Option.bind_some, h1]
  exact Data.put_of_fits hfit

/-- `subWidthReg r d` is disjoint from `subBaseReg r d`, `subFrontierReg r d`, and every caller lane
`lane r d i`. -/
theorem subWidthReg_disjoint (r d : ℕ) :
    subWidthReg r d ≠ subBaseReg r d ∧ subWidthReg r d ≠ subFrontierReg r d ∧
      ∀ i : Fin r, subWidthReg r d ≠ lane r d i :=
  ⟨by grind, by grind, fun _ => by grind⟩

/-! ### Overflow-free packed-end and frontier computation gadgets -/

/-- Instruction bound for `setFrontierFromLimb`. -/
abbrev setFrontierLimbSteps (d : ℕ) : ℕ := 10 * d + 37

section PackedEnd

variable {n : ℕ}

private def packedEndBody (pBase pFrontier pCur p0 p1 : Fin n) : Code .exact n :=
  .seq (.op (.exactWidth p1)) <|
  .seq (.op (.exactBin .div pCur p0 p1)) <|
  .seq (.op (.exactBin .mul pCur pFrontier pCur)) <|
  .seq (.op (.exactBin .add pCur pBase pCur)) <|
  .seq (.op (.exactBin .mod p0 p0 p1)) <|
  .seq (.op (.exactBin .div p1 pFrontier p1)) <|
  .seq (.op (.exactBin .mul p1 p1 p0)) <|
  .seq (.op (.exactBin .add pCur pCur p1)) <|
  .seq (.op (.exactWidth p1)) <|
  .seq (.op (.exactBin .mod pFrontier pFrontier p1)) <|
  .seq (.op (.exactBin .mul pFrontier pFrontier p0)) <|
  .seq (.op (.exactBin .div p0 pFrontier p1)) <|
  .seq (.op (.exactBin .add pCur pCur p0)) <|
  .seq (.op (.exactBin .mod pFrontier pFrontier p1)) <|
  .seq (.op (.const p0 0)) <|
  .seq (.branch (.lt p0 pFrontier)
    (.seq (.op (.const p0 1)) (.op (.exactBin .add pCur pCur p0)))
    .skip) <|
  .op (.copy pFrontier pCur)

private def packedEndFiveReg (pBase pFrontier pCur p0 p1 : Fin n)
    (loadW : Code .exact n) : Code .exact n :=
  .seq loadW (packedEndBody pBase pFrontier pCur p0 p1)

private theorem packedEndFiveReg_isRegOnlyCode {pBase pFrontier pCur p0 p1 : Fin n}
    {loadW : Code .exact n} (h0 : IsRegOnlyCode loadW) :
    IsRegOnlyCode (packedEndFiveReg pBase pFrontier pCur p0 p1 loadW) :=
  ⟨h0, by simp [packedEndBody, IsRegOnlyCode, IsRegOnlyOp, Op.exactWidth, Op.exactBin]⟩

/-- Overflow-free packed-end gadget reading `w₁` from register `pWidth` (`20` instructions). -/
def packedEndReg (pBase pFrontier pCur p0 p1 pWidth : Fin n) : Code .exact n :=
  packedEndFiveReg pBase pFrontier pCur p0 p1 (.op (.copy p0 pWidth))

/-- `packedEndReg` performs only register instructions. -/
theorem packedEndReg_isRegOnlyCode (pBase pFrontier pCur p0 p1 pWidth : Fin n) :
    IsRegOnlyCode (packedEndReg pBase pFrontier pCur p0 p1 pWidth) :=
  packedEndFiveReg_isRegOnlyCode trivial

/-- Five-register overflow-free packed-end gadget computing `w₁` once from a register-only width
rule `initW : Code .exact 2` (`T_w + 19` steps, using only `[pCur, p0, p1, pBase, pFrontier]`). -/
def packedEndWithWidthRule (pBase pFrontier pCur p0 p1 : Fin n) (initW : Code .exact 2) :
    Code .exact n :=
  packedEndFiveReg pBase pFrontier pCur p0 p1
    (initW.rename (fun | 0 => p0 | 1 => p1 : Fin 2 → Fin n))

/-- `packedEndWithWidthRule` performs only register instructions whenever `initW` does. -/
theorem packedEndWithWidthRule_isRegOnlyCode (pBase pFrontier pCur p0 p1 : Fin n)
    {initW : Code .exact 2} (hreg : IsRegOnlyCode initW) :
    IsRegOnlyCode (packedEndWithWidthRule pBase pFrontier pCur p0 p1 initW) :=
  packedEndFiveReg_isRegOnlyCode (isRegOnlyCode_rename _ _ hreg)

variable {w₂ base N w₁ : ℕ}

private theorem packedEndBody_exec {pBase pFrontier pCur p0 p1 : Fin n}
    (hnd : [pCur, p0, p1, pBase, pFrontier].Nodup) (hw₂ : 0 < w₂)
    (hfit : Fits w₂ (base + packedWords N w₁ w₂)) {x : Data n} (hx : x.Bounded w₂)
    (hbase : x.regs pBase = base) (hfr : x.regs pFrontier = N) (h0 : x.regs p0 = w₁) :
    ∃ y, ExecWithin w₂ (packedEndBody pBase pFrontier pCur p0 p1) x y 19 ∧ y.mem = x.mem ∧
      y.regs pBase = base ∧ y.regs pFrontier = base + packedWords N w₁ w₂ ∧
      ∀ q, q ∉ [pCur, p0, p1, pFrontier] → y.regs q = x.regs q := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨hc0, hc1, hcb, hcf⟩, ⟨h01, h0b, h0f⟩, ⟨h1b, h1f⟩, hbf, -⟩ := hnd
  have htot : packedWords N w₁ w₂ =
      N * (w₁ / w₂) + (N / w₂) * (w₁ % w₂) + ((N % w₂) * (w₁ % w₂)) / w₂ +
        if (N * w₁) % w₂ = 0 then 0 else 1 := by
    rw [packedWords_eq_div_add_ite hw₂, mul_div_decomp hw₂]
    omega
  have hfit' : Fits w₂ (base + (N * (w₁ / w₂) + (N / w₂) * (w₁ % w₂) +
      ((N % w₂) * (w₁ % w₂)) / w₂ + if (N * w₁) % w₂ = 0 then 0 else 1)) := htot ▸ hfit
  have hrem_eq : ((N % w₂) * (w₁ % w₂)) % w₂ = (N * w₁) % w₂ := by rw [← Nat.mul_mod]
  have hrmod : Fits w₂ ((N % w₂) * (w₁ % w₂)) :=
    Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray.mod_mul_lt_two_pow hw₂
      (Nat.le_of_lt (Nat.mod_lt w₁ hw₂)) N
  have h0b := h0 ▸ hx.1 p0
  have hfrb := hfr ▸ hx.1 pFrontier
  refine WP.exists_execWithin ?_
  wram_exec [packedEndBody, hbase, hfr, h0, fits_self w₂, hrmod]
  all_goals
    wram_simp [hrem_eq]
    refine ⟨by wram_simp [hbase], ?_, fun q hq' => ?_⟩
    · rw [htot]
      split_ifs <;> omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq'
      wram_simp [hq'.1, hq'.2.1, hq'.2.2.1, hq'.2.2.2]

private theorem packedEndFiveReg_exec {T_w : ℕ} {pBase pFrontier pCur p0 p1 : Fin n}
    {loadW : Code .exact n} (hnd : [pCur, p0, p1, pBase, pFrontier].Nodup) (hw₂ : 0 < w₂)
    (hfit : Fits w₂ (base + packedWords N w₁ w₂)) {x : Data n} (hx : x.Bounded w₂)
    (hbase : x.regs pBase = base) (hfr : x.regs pFrontier = N)
    (hload : ∃ v, ExecWithin w₂ loadW x v T_w ∧ v.mem = x.mem ∧ v.regs p0 = w₁ ∧
      ∀ q, q ∉ [p0, p1] → v.regs q = x.regs q) :
    ∃ y, ExecWithin w₂ (packedEndFiveReg pBase pFrontier pCur p0 p1 loadW) x y (T_w + 19) ∧
      y.mem = x.mem ∧ y.regs pBase = base ∧ y.regs pFrontier = base + packedWords N w₁ w₂ ∧
      ∀ q, q ∉ [pCur, p0, p1, pFrontier] → y.regs q = x.regs q := by
  obtain ⟨v, hv, hvm, hv0, hv_out⟩ := hload
  obtain ⟨y, hy, hym, hyb, hyf, hy_out⟩ := packedEndBody_exec hnd hw₂ hfit (hv.bounded hx)
    ((hv_out pBase (by grind)).trans hbase) ((hv_out pFrontier (by grind)).trans hfr) hv0
  exact ⟨y, hv.seq hy, hym.trans hvm, hyb, hyf, fun q hq =>
    (hy_out q hq).trans (hv_out q (by grind))⟩

/-- Execute `packedEndReg` in `20` instructions without touching memory or any register outside
`[pCur, p0, p1, pFrontier]`. -/
theorem packedEndReg_exec {pBase pFrontier pCur p0 p1 pWidth : Fin n}
    (hnd : [pCur, p0, p1, pBase, pFrontier].Nodup) (hw₂ : 0 < w₂)
    (hfit : Fits w₂ (base + packedWords N w₁ w₂)) {x : Data n} (hx : x.Bounded w₂)
    (hbase : x.regs pBase = base) (hfr : x.regs pFrontier = N) (hw : x.regs pWidth = w₁) :
    ∃ y, ExecWithin w₂ (packedEndReg pBase pFrontier pCur p0 p1 pWidth) x y 20 ∧
      y.mem = x.mem ∧ y.regs pBase = base ∧ y.regs pFrontier = base + packedWords N w₁ w₂ ∧
      ∀ q, q ∉ [pCur, p0, p1, pFrontier] → y.regs q = x.regs q :=
  packedEndFiveReg_exec (T_w := 1) hnd hw₂ hfit hx hbase hfr
    ⟨x.set p0 w₁, (copyEq (L := 0) hw).toExecWithin, rfl, by simp, fun q hq => by grind⟩

/-- Execute `packedEndWithWidthRule` in `T_w + 19` instructions using only the five registers
`[pCur, p0, p1, pBase, pFrontier]`. -/
theorem packedEndWithWidthRule_exec {T_w : ℕ} {pBase pFrontier pCur p0 p1 : Fin n}
    {initW : Code .exact 2} (hnd : [pCur, p0, p1, pBase, pFrontier].Nodup)
    (hreg : IsRegOnlyCode initW) (hw₂ : 0 < w₂)
    (hinit : ∀ x : Data 2, x.Bounded w₂ → ∃ y, ExecWithin w₂ initW x y T_w ∧ y.regs 0 = w₁)
    (hfit : Fits w₂ (base + packedWords N w₁ w₂)) {x : Data n} (hx : x.Bounded w₂)
    (hbase : x.regs pBase = base) (hfr : x.regs pFrontier = N) :
    ∃ y, ExecWithin w₂ (packedEndWithWidthRule pBase pFrontier pCur p0 p1 initW) x y (T_w + 19) ∧
      y.mem = x.mem ∧ y.regs pBase = base ∧ y.regs pFrontier = base + packedWords N w₁ w₂ ∧
      ∀ q, q ∉ [pCur, p0, p1, pFrontier] → y.regs q = x.regs q :=
  let ⟨v, hv, _, hm, hv0, hout⟩ := runWidthRule_execBounded (L := 0) (by grind) hreg hinit hx
  packedEndFiveReg_exec hnd hw₂ hfit hx hbase hfr
    ⟨v, hv.toExecWithin, hm, hv0, fun q hq => hout q (by grind) (by grind)⟩

end PackedEnd

/-- Unpack logical register `frontierReg` into `subFrontierReg` and compute
`subFrontierReg ← subBaseReg + packedWords (src.regs frontierReg) w₁ w₂` uniformly at runtime
(`10 * d + 37` register-only instructions), preserving `MultiRel`, memory, and all caller lanes. -/
def setFrontierFromLimb (r d : ℕ) (frontierReg : Fin r) : Code .exact (multiRegs r d + r) :=
  .seq (unpackOneToReg r d frontierReg (subFrontierReg r d))
    (packedEndReg (subBaseReg r d) (subFrontierReg r d) (subCurReg r d) (subZeroReg r d)
      (subOneReg r d) (subWidthReg r d))

/-- `setFrontierFromLimb` executes only register instructions. -/
theorem setFrontierFromLimb_isRegOnlyCode (r d : ℕ) (frontierReg : Fin r) :
    IsRegOnlyCode (setFrontierFromLimb r d frontierReg) :=
  ⟨unpackOneToReg_isRegOnlyCode r d frontierReg (subFrontierReg r d), packedEndReg_isRegOnlyCode ..⟩

/-- Execute `setFrontierFromLimb`, setting `subFrontierReg = base + packedWords N w₁ w₂` where
`N = src.regs frontierReg` while preserving `MultiRel`, `Bounded w₂`, memory, and every caller
lane. -/
theorem setFrontierFromLimb_exec {r d base S N w₁ w₂ : ℕ} (frontierReg : Fin r) (hw₂ : 2 ≤ w₂)
    (hfit : Fits w₂ (base + packedWords N w₁ w₂))
    {src : Data r} {x : Data (multiRegs r d + r)} (hxb : x.Bounded w₂)
    (hrel : MultiRel r d base S w₁ w₂ src (x.comap (Fin.castAdd r)))
    (hsrc_fr : src.regs frontierReg = N) :
    ∃ y, ExecWithin w₂ (setFrontierFromLimb r d frontierReg) x y (setFrontierLimbSteps d) ∧
      y.Bounded w₂ ∧ y.mem = x.mem ∧ y.regs (subFrontierReg r d) = base + packedWords N w₁ w₂ ∧
      MultiRel r d base S w₁ w₂ src (y.comap (Fin.castAdd r)) ∧
      ∀ j, y.regs (lane r d j) = x.regs (lane r d j) := by
  have hN_fit : Fits w₂ N :=
    (le_or_gt w₁ w₂).elim (fun h => (hsrc_fr ▸ hrel.src_regs_lt frontierReg).mono h) fun h =>
      hfit.of_le ((le_packedWords_of_le (by omega) h.le).trans (Nat.le_add_left _ _))
  obtain ⟨u, hu, hub, hum, hru, hufr, hul⟩ :=
    unpackOneToReg_exec hw₂ frontierReg (subFrontierReg r d) (fun _ _ => by grind) hxb hrel
  obtain ⟨y, hy, hym, _, hyfr, hy_out⟩ := packedEndReg_exec (subClear_nodup r d) (by omega) hfit hub
    hru.base_eq (hufr.trans (by rw [hsrc_fr, Nat.min_eq_left (Nat.le_sub_one_of_lt hN_fit)]))
    hru.width_eq
  exact ⟨y, (hu.seq hy).mono (by simp [setFrontierLimbSteps]), hy.bounded hub, hym.trans hum, hyfr,
    multiRel_frame_ge hru ((hy.bounded hub).comap _) (fun _ _ => hy_out _ (by grind)) hym,
    fun j => (hy_out _ (by grind)).trans (hul j (by grind))⟩

end Cslib.DataStructure.WordRAM.WordSize

end
