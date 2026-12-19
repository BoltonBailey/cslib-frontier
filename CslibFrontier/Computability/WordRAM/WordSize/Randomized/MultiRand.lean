/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.BoundedDist
public import CslibFrontier.Computability.WordRAM.WordSize.Compile
public import CslibFrontier.Computability.WordRAM.WordSize.Oversample.Dist
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.WramOmega

/-!
# Bidirectional randomized layout parameters and multi-limb `multiRandCode`

Layout constants, decoders, opaque compiler front doors (`multiRandCode`, `compileCodeRand`), and
dyadic worst-case and fixed-memory distributional specifications of the scratch-embedded multi-limb
oversampling gadget `multiRandCode`, depending only on `Oversample.Dist`.

## Main definitions

* `Cslib.WordRAM.WordSize.oversampleCap`, `randBidirRegs`, `multiRandFirstTrySteps`,
  `multiRandExpectedSteps`, `randMultiFirstTryFactor`, `randMultiStepFactor`,
  `randBidirOverhead`, `decodeMultiData`, `bidirHaltedFiber`,
  `multiRandCode`, `compileCodeRand`, `compileCodeRandExpected`, `compileCodeRandPow2`.

## Main results

* `multiRandCode_execRandBounded_two_pow`, `multiRandCode_execCodeDistBounded`,
  `multiRandCode_execCodeDist`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_congr one_lt_radix)
open Cslib.WordRAM.Multiword.Exact (divModRegs)
open scoped ENNReal

/-! ## Section 1: Layout parameters, decoders, and compilers -/

/-- Capacity multiplier `2 * C + a + 1` passed to `compileCodeWithRand` (and address-space
`compileMultiWithRand`) so `oversampleCode (3 * C) a` and its full-width input/output copy windows
fit in the multi-limb scratch bank. -/
@[wram_arith] abbrev oversampleCap (C a : ℕ) : ℕ := 2 * C + a + 1

/-- Physical register count of `compileCodeRand isExact C a`. -/
abbrev randBidirRegs (r C a : ℕ) : ℕ := bidirRegs r (oversampleCap C a)

/-- Worst-case instruction count of `multiRandCode C a` when the first oversampling trial accepts
(adding `copyToScratch`, high-limb tail clearing, and `copyFromScratch`). -/
@[wram_arith] abbrev multiRandFirstTrySteps (C a : ℕ) : ℕ :=
  oversampleFirstTrySteps (3 * C) a + 15 * C + 9 * a + 11

/-- Width-uniform expected instruction upper bound of `multiRandCode C a` (every `a : ℕ`). -/
@[wram_arith] abbrev multiRandExpectedSteps (C a : ℕ) : ℕ :=
  oversampleExpectedSteps (3 * C) a + 15 * C + 9 * a + 11

/-- Per-source-step first-try instruction dilation factor on the multi-limb path. -/
abbrev randMultiFirstTryFactor (C a maxBits : ℕ) : ℕ :=
  max (multiStepFactor (oversampleCap C a) maxBits) (multiRandFirstTrySteps C a)

/-- Per-source-step expected instruction dilation factor on the multi-limb path (every `a`). -/
abbrev randMultiStepFactor (C a maxBits : ℕ) : ℕ :=
  max (multiStepFactor (oversampleCap C a) maxBits) (multiRandExpectedSteps C a)

/-- One-time dispatch and register-file conversion overhead on the growing (`w₁ ≤ w₂`) path. -/
abbrev randBidirOverhead (r C a : ℕ) : ℕ :=
  r * (13 * (3 * oversampleCap C a) + 25) + 3

/-- Decode a multi-limb target `Data (multiRegs r d)` back into a logical `Data r`, retaining
`tailMem` outside the packed active prefix `[0, S)`. -/
@[expose] def decodeMultiData (r d base S w₁ w₂ : ℕ) (tailMem : ℕ → ℕ)
    (tgt : Data (multiRegs r d)) : Data r :=
  ⟨fun i => value (radix w₂) tgt (multiLimbList r d i),
    fun a => if a < S then readWord base w₁ w₂ tgt.mem a else tailMem a⟩

/-- Disjoint set of halted fixed-memory target configurations decoding to logical state `y` under
`MultiRel`, agreeing with `srcMem` at addresses `≥ S` and preserving `tgtMem` strictly below
`base`. -/
@[expose] def bidirHaltedFiber (r C a base S w₁ w₂ : ℕ) (srcMem tgtMem : ℕ → ℕ) (y : Data r) :
    Set (RandCfg (randBidirRegs r C a)) :=
  {cfg | ∃ v d, cfg = .halted v d ∧
    MultiRel r (3 * oversampleCap C a) base S w₁ w₂ y (d.comap (Fin.castAdd r)) ∧
    (∀ addr, S ≤ addr → y.mem addr = srcMem addr) ∧
    ∀ addr < base, d.mem addr = tgtMem addr}

/-- Scratch offset of the `oversampleCode` input window. -/
abbrev osInOff (C a : ℕ) : ℕ :=
  divModRegs (oversampleDigits (3 * C) a + 1) (3 * C + 1) + 3

/-- Scratch offset of the `oversampleCode` output window. -/
abbrev osOutOff (C a : ℕ) : ℕ :=
  divModRegs (oversampleDigits (3 * C) a + 1) (3 * C + 1) + 6 + 5 * (3 * C) + 9 * a

/-- Number of high-order scratch limbs zeroed after `oversampleCode`. -/
@[wram_arith] abbrev osTailLen (C a : ℕ) : ℕ := 3 * C + 3 * a + 3

attribute [local wram_arith] divModRegs

/-- The oversampling input slice fits inside the multi-limb scratch bank. -/
theorem osInOff_le (C a : ℕ) :
    osInOff C a + 3 * oversampleCap C a ≤ 7 * (3 * oversampleCap C a) + 14 := by grind

/-- The `oversampleCode` register bank fits inside the multi-limb scratch bank. -/
theorem osRegs_le (C a : ℕ) :
    oversampleRegs (3 * C) a ≤ 7 * (3 * oversampleCap C a) + 14 := by grind

/-- The cleared high-order output tail fits inside the multi-limb scratch bank. -/
theorem osTail_le (C a : ℕ) :
    osOutOff C a + 3 * C + osTailLen C a ≤ 7 * (3 * oversampleCap C a) + 14 := by grind

/-- The oversampling output slice fits inside the multi-limb scratch bank. -/
theorem osOut_le (C a : ℕ) :
    osOutOff C a + 3 * oversampleCap C a ≤ 7 * (3 * oversampleCap C a) + 14 := by grind

/-- Zero a contiguous slice of multi-limb scratch registers. -/
abbrev clearScratchSlice {r d : ℕ} (start len : ℕ) (h : start + len ≤ 7 * d + 14) :
    Code .exact (multiRegs r d) :=
  Cslib.WordRAM.Multiword.Exact.clearCode (List.ofFn (scratchSlice r d start len h))

/-- Growing-path single-word `rand` forwarding gadget. -/
@[expose] def singleRandCode (r : ℕ) (d s : Fin r) : Code .exact (singleRegs r) :=
  .rand (singleReg r d) (singleReg r s)

/-- Scratch-embedded multi-limb uniform sampler over `Code .exact`: copies the `3 * C` active
limbs of logical register `s` into `oversampleCode (3 * C) a`, writes the sampled limbs back into
`d`, and zeroes the upper padding limbs of `d`. -/
def multiRandCode {r : ℕ} (C a : ℕ) (d s : Fin r) :
    Code .exact (multiRegs r (3 * oversampleCap C a)) :=
  let D := 3 * oversampleCap C a
  .seq (copyToScratch r D s (osInOff C a) (osInOff_le C a)) <|
  .seq ((oversampleCode (3 * C) a).rename
    (scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a))) <|
  .seq (clearScratchSlice (osOutOff C a + 3 * C) (osTailLen C a) (osTail_le C a)) <|
  copyFromScratch r D (osOutOff C a) (osOut_le C a) d

/-- Runtime-dispatched bidirectional randomized compiler for fixed-memory structured programs
`Code (wordBasis isExact) r` with width ratio bound `C` and oversampling exponent `a`. -/
def compileCodeRand (isExact : Bool) (C a : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (randBidirRegs r C a) :=
  compileCodeWithRand isExact (oversampleCap C a) (singleRandCode r) (multiRandCode C a) c

/-- Zero-extra-argument expected-time bidirectional randomized compiler for `Code` (`a = 1`). -/
abbrev compileCodeRandExpected (isExact : Bool) (C : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (randBidirRegs r C 1) :=
  compileCodeRand isExact C 1 c

/-- Zero-extra-argument zero-retry bidirectional compiler for `Code` (`a = 0`). -/
abbrev compileCodeRandPow2 (isExact : Bool) (C : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    Code .exact (randBidirRegs r C 0) :=
  compileCodeRand isExact C 0 c

/-- Defining equation of `multiRandCode` keeping its definition opaque to callers. -/
theorem multiRandCode_def {r : ℕ} (C a : ℕ) (d s : Fin r) :
    multiRandCode C a d s =
      let D := 3 * oversampleCap C a
      (copyToScratch r D s (osInOff C a) (osInOff_le C a)).seq <|
        ((oversampleCode (3 * C) a).rename
          (scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a))).seq <|
          (clearScratchSlice (osOutOff C a + 3 * C) (osTailLen C a) (osTail_le C a)).seq
            (copyFromScratch r D (osOutOff C a) (osOut_le C a) d) := by
  rfl

/-- Defining equation of `compileCodeRand` keeping its definition opaque to callers. -/
theorem compileCodeRand_def (isExact : Bool) (C a : ℕ) {r : ℕ} (c : Code (wordBasis isExact) r) :
    compileCodeRand isExact C a c =
      compileCodeWithRand isExact (oversampleCap C a) (singleRandCode r)
        (multiRandCode C a) c := by
  rfl

/-! ## Shared invariant, decoder, and PMF helpers -/

/-- `w₁ ≤ C * w₂` implies `w₁ ≤ oversampleCap C a * w₂`. -/
theorem cap_mul_le {C a w₁ w₂ : ℕ} (hC : w₁ ≤ C * w₂) :
    w₁ ≤ oversampleCap C a * w₂ :=
  hC.trans (Nat.mul_le_mul_right w₂ (by grind))

/-- Three `C` radix limbs span at least `2 ^ w₁` values. -/
theorem width_le_radix_three_mul {C w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) :
    2 ^ w₁ ≤ radix w₂ ^ (3 * C) :=
  two_pow_le_radix_pow (width_le_three_mul_half hw₂ hC)


/-- Decoding a target state related to `src` by `MultiRel` recovers `src` given tail agreement. -/
theorem decodeMulti_eq {r d base S w₁ w₂ : ℕ} {tailMem : ℕ → ℕ} {src : Data r}
    {tgt : Data (multiRegs r d)} (hrel : MultiRel r d base S w₁ w₂ src tgt)
    (htail : ∀ a, S ≤ a → src.mem a = tailMem a) :
    decodeMultiData r d base S w₁ w₂ tailMem tgt = src := by
  ext i
  · exact hrel.reg_eq i
  · dsimp only [decodeMultiData]
    split_ifs with hi
    · exact hrel.packed.read_eq i hi
    · exact (htail i (Nat.not_lt.mp hi)).symm

private theorem clearScratchSlice_exec {r d w₂ L start len : ℕ} (h : start + len ≤ 7 * d + 14)
    (x : Data (multiRegs r d)) :
    ∃ y, ExecBounded w₂ L (clearScratchSlice start len h) x y len ∧ y.mem = x.mem ∧
      (∀ j : Fin (multiRegs r d),
        r * d + 4 + start ≤ j.val → j.val < r * d + 4 + start + len → y.regs j = 0) ∧
      ∀ j : Fin (multiRegs r d),
        j.val < r * d + 4 + start ∨ r * d + 4 + start + len ≤ j.val → y.regs j = x.regs j := by
  let ds := List.ofFn (scratchSlice r d start len h)
  obtain ⟨y, hy, hy0, hym, hyf⟩ := Cslib.WordRAM.Multiword.Exact.exec_clearCode (w := w₂) ds x
  refine ⟨y, ?_, hym,
    fun j h1 h2 => hy0 j (List.mem_ofFn.mpr ⟨⟨j.val - (r * d + 4 + start), by omega⟩,
      Fin.ext (by grind)⟩),
    fun j hj => hyf j fun hmem => by
      obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hmem
      grind⟩
  simpa [ds] using ExecBounded.of_execWithin_regOnly (L := L)
    (Cslib.WordRAM.Multiword.Exact.isRegOnly_clearCode ds) hy

/-- Extending a scratch sub-bank preserves `MultiRel`. -/
theorem multiRel_extend_scratch' {r d m base S w₁ w₂ : ℕ} (hm : m ≤ 7 * d + 14)
    {src : Data r} {x : Data (multiRegs r d)} {u : Data m}
    (hrel : MultiRel r d base S w₁ w₂ src x) (hub : u.Bounded w₂) (hmem : u.mem = x.mem) :
    MultiRel r d base S w₁ w₂ src (u.extend (scratchEmbed r d m hm) x) :=
  multiRel_frame_ge hrel
    (Data.Bounded.extend (scratchEmbed_injective r d m hm) hub hrel.tgt_bounded)
    (fun _ _ => by grind) hmem

private theorem cond_steps_le_multiStepFactor (C a maxBits : ℕ) :
    6 * (3 * oversampleCap C a) + 7 ≤ multiStepFactor (oversampleCap C a) maxBits := by
  wram_omega

/-- Condition-check overhead fits within `randMultiStepFactor`. -/
theorem randMultiStepFactor_ge_cond (C a maxBits : ℕ) :
    6 * (3 * oversampleCap C a) + 7 ≤ randMultiStepFactor C a maxBits :=
  (cond_steps_le_multiStepFactor C a maxBits).trans (le_max_left _ _)

/-- ENNReal geometric-loop step budget: body-plus-condition overhead fits within
`randMultiStepFactor C a maxBits` times the source geometric-loop bound, leaving room to absorb
the initial condition check `6 * (3 * oversampleCap C a) + 5`. -/
theorem randMulti_loopGeometric_cost_le (C a maxBits : ℕ) (B_body p_exit : ℝ≥0∞) :
    let sC : ℕ := 6 * (3 * oversampleCap C a) + 5
    let F : ℕ := randMultiStepFactor C a maxBits
    ((F : ℝ≥0∞) * B_body + sC + 2) / p_exit + 2 ≤
      (F : ℝ≥0∞) * ((B_body + 2) / p_exit + 2) - sC := by
  intro sC F
  refine ENNReal.le_sub_of_add_le_right (ENNReal.natCast_ne_top sC) ?_
  have hF2 : (sC : ℝ≥0∞) + 2 ≤ (F : ℝ≥0∞) * 2 := by
    have := randMultiStepFactor_ge_cond C a maxBits
    exact_mod_cast (show sC + 2 ≤ F * 2 by omega)
  rw [mul_add (F : ℝ≥0∞), ← mul_div_assoc (F : ℝ≥0∞), mul_add (F : ℝ≥0∞)]
  calc ((F : ℝ≥0∞) * B_body + sC + 2) / p_exit + 2 + sC
      = ((F : ℝ≥0∞) * B_body + (sC + 2)) / p_exit + (sC + 2) := by ac_rfl
    _ ≤ ((F : ℝ≥0∞) * B_body + F * 2) / p_exit + F * 2 :=
        add_le_add (ENNReal.div_le_div_right (add_le_add le_rfl hF2) _) hF2

/-- The first-try step factor dominates condition evaluation plus dispatch. -/
theorem randMultiFirstTryFactor_ge_cond (C a maxBits : ℕ) :
    6 * (3 * oversampleCap C a) + 7 ≤ randMultiFirstTryFactor C a maxBits :=
  (cond_steps_le_multiStepFactor C a maxBits).trans (le_max_left _ _)

/-! ## Section 2: Multi-limb register-embedded oversampling (`multiRandCode`) -/

theorem multiRand_prepare {r C a base S w₁ w₂ L : ℕ} (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂)
    (s : Fin r) {src : Data r} {x : Data (multiRegs r (3 * oversampleCap C a))}
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src x) :
    let D := 3 * oversampleCap C a
    let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
    ∃ y, ExecBounded w₂ L (copyToScratch r D s (osInOff C a) (osInOff_le C a)) x y (D + 1) ∧
      y.mem = x.mem ∧ MultiRel r D base S w₁ w₂ src y ∧
      Bounded (radix w₂) (y.comap emb) (oversampleIn (3 * C) a) ∧
      value (radix w₂) (y.comap emb) (oversampleIn (3 * C) a) = src.regs s := by
  let D := 3 * oversampleCap C a
  let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  obtain ⟨y, hy, hym, hmap, hframe⟩ := copyToScratch_exec (L := L) (osInOff_le C a) s x
  have hrel_y : MultiRel r D base S w₁ w₂ src y :=
    multiRel_frame_ge hrel (ExecBounded.bounded hy hrel.tgt_bounded)
      (fun j hj => hframe j (Or.inl (by grind))) hym
  have htake_eq : (oversampleIn (3 * C) a).map (y.comap emb).regs =
      ((multiLimbList r D s).map x.regs).take (3 * C) := by
    rw [← hmap]
    refine List.ext_getElem (by simp [D]; grind) fun i _ _ => ?_
    simp only [List.getElem_map, List.getElem_take, List.getElem_ofFn, Data.comap_regs]
    congr 1
    exact Fin.ext (by grind)
  have hbd_all : ∀ v ∈ (multiLimbList r D s).map x.regs, v < radix w₂ :=
    List.forall_mem_map.mpr (hrel.limbs_bounded s)
  have hbd_in : Bounded (radix w₂) (y.comap emb) (oversampleIn (3 * C) a) := by
    intro j hj
    have hm : (y.comap emb).regs j ∈ ((multiLimbList r D s).map x.regs).take (3 * C) :=
      htake_eq ▸ List.mem_map_of_mem hj
    exact hbd_all _ (List.mem_of_mem_take hm)
  have hsplit := List.take_append_drop (3 * C) ((multiLimbList r D s).map x.regs)
  have hval_all : Nat.ofDigits (radix w₂) ((multiLimbList r D s).map x.regs) = src.regs s :=
    hrel.reg_eq s
  rw [← hsplit, Nat.ofDigits_append,
    List.length_take_of_le (by
      dsimp [D, oversampleCap]
      simp
      omega)] at hval_all
  have hlt : src.regs s < radix w₂ ^ (3 * C) :=
    lt_of_lt_of_le (hrel.src_regs_lt s) (width_le_radix_three_mul hw₂ hC)
  have hdrop0 : Nat.ofDigits (radix w₂) (((multiLimbList r D s).map x.regs).drop (3 * C)) = 0 :=
    eq_zero_of_add_mul_lt (by rwa [Nat.mul_comm _ (radix w₂ ^ (3 * C)), hval_all])
  refine ⟨y, hy, hym, hrel_y, hbd_in, ?_⟩
  change Nat.ofDigits (radix w₂) ((oversampleIn (3 * C) a).map (y.comap emb).regs) = src.regs s
  rw [htake_eq]
  rw [hdrop0, mul_zero, add_zero] at hval_all
  exact hval_all

/-- Clear the output tail and copy the oversampled value into destination `d`. -/
theorem multiRand_finish {r C a base S w₁ w₂ L : ℕ} (d s : Fin r)
    {src : Data r} {y : Data (multiRegs r (3 * oversampleCap C a))}
    {u : Data (oversampleRegs (3 * C) a)}
    (hrel_y : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src y)
    (hin_val : value (radix w₂) (y.comap (scratchEmbed r (3 * oversampleCap C a)
      (oversampleRegs (3 * C) a) (osRegs_le C a))) (oversampleIn (3 * C) a) = src.regs s)
    (hpost : OversamplePost (3 * C) a w₂ (y.comap (scratchEmbed r (3 * oversampleCap C a)
      (oversampleRegs (3 * C) a) (osRegs_le C a))) u) :
    let D := 3 * oversampleCap C a
    let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
    let v := value (radix w₂) u (oversampleOut (3 * C) a)
    ∃ z, ExecBounded w₂ L
        (.seq (clearScratchSlice (osOutOff C a + 3 * C) (osTailLen C a) (osTail_le C a))
          (copyFromScratch r D (osOutOff C a) (osOut_le C a) d))
        (u.extend emb y) z (osTailLen C a + (D + 1)) ∧
      MultiRel r D base S w₁ w₂ (src.set d v) z ∧ z.mem = y.mem ∧ v ≤ src.regs s := by
  let D := 3 * oversampleCap C a
  let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  let v := value (radix w₂) u (oversampleOut (3 * C) a)
  obtain ⟨hub, hum, -, hob, hvle⟩ := hpost
  rw [hin_val] at hvle
  have hrel_u : MultiRel r D base S w₁ w₂ src (u.extend emb y) :=
    multiRel_extend_scratch' (osRegs_le C a) hrel_y hub hum
  obtain ⟨y₂, hy₂, hym₂, hy20, hy2f⟩ := clearScratchSlice_exec (r := r) (d := D) (w₂ := w₂)
    (L := L) (osTail_le C a) (u.extend emb y)
  have hrel_2 : MultiRel r D base S w₁ w₂ src y₂ :=
    multiRel_frame_ge hrel_u (ExecBounded.bounded hy₂ hrel_u.tgt_bounded)
      (fun j hj => hy2f j (Or.inl (by grind))) hym₂
  have hslice_take : ((List.ofFn (scratchSlice r D (osOutOff C a) D (osOut_le C a))).map
      y₂.regs).take (3 * C) = (oversampleOut (3 * C) a).map u.regs := by
    refine List.ext_getElem (by simp [D]; grind) fun i _ hi₂ => ?_
    have hi : i < 3 * C := by simpa using hi₂
    simp only [List.getElem_take, List.getElem_map, List.getElem_ofFn, oversampleOut]
    have hstep := hy2f (scratchSlice r D (osOutOff C a) D (osOut_le C a) ⟨i, by grind⟩)
      (Or.inl (by grind))
    grind
  have hslice_drop : ∀ w ∈ ((List.ofFn (scratchSlice r D (osOutOff C a) D (osOut_le C a))).map
      y₂.regs).drop (3 * C), w = 0 := by
    intro val hval
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hval
    simp only [List.getElem_drop, List.getElem_map, List.getElem_ofFn]
    simp only [List.length_drop, List.length_map, List.length_ofFn] at hi
    exact hy20 _ (by grind) (by grind)
  have hsp := List.take_append_drop (3 * C)
    ((List.ofFn (scratchSlice r D (osOutOff C a) D (osOut_le C a))).map y₂.regs)
  have hbd_out : Bounded (radix w₂) y₂
      (List.ofFn (scratchSlice r D (osOutOff C a) D (osOut_le C a))) := by
    intro j hj
    have hm : y₂.regs j ∈ _ ++ _ := hsp.symm ▸ List.mem_map_of_mem hj
    rcases List.mem_append.mp hm with h1 | h2
    · rw [hslice_take] at h1
      obtain ⟨k, hk, hku⟩ := List.mem_map.mp h1
      exact hku ▸ hob k hk
    · rw [hslice_drop _ h2]
      exact Nat.two_pow_pos _
  have hval_out : value (radix w₂) y₂
      (List.ofFn (scratchSlice r D (osOutOff C a) D (osOut_le C a))) = v := by
    rw [value, ← hsp, Nat.ofDigits_append, hslice_take,
      List.eq_replicate_iff.mpr ⟨rfl, hslice_drop⟩, Nat.ofDigits_replicate_zero, mul_zero, add_zero]
    rfl
  obtain ⟨z, hz, hrel_z, hzm⟩ := copyFromScratch_exec (L := L) (osOut_le C a) hrel_2 d
    ((hrel_y.src_regs_lt s).of_le hvle) hbd_out hval_out
  exact ⟨z, hy₂.seq hz, hrel_z, hzm.trans (hym₂.trans hum), hvle⟩

private theorem multiRand_decode_out {r C a base S w₁ w₂ L : ℕ} (d s : Fin r)
    {src : Data r} {y : Data (multiRegs r (3 * oversampleCap C a))}
    {u : Data (oversampleRegs (3 * C) a)}
    (hrel_y : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src y)
    (hin_val : value (radix w₂) (y.comap (scratchEmbed r (3 * oversampleCap C a)
      (oversampleRegs (3 * C) a) (osRegs_le C a))) (oversampleIn (3 * C) a) = src.regs s)
    (hpost : OversamplePost (3 * C) a w₂ (y.comap (scratchEmbed r (3 * oversampleCap C a)
      (oversampleRegs (3 * C) a) (osRegs_le C a))) u) :
    let D := 3 * oversampleCap C a
    let z := (multiRand_finish (L := L) d s hrel_y hin_val hpost).choose
    decodeMultiData r D base S w₁ w₂ src.mem z =
      src.set d (oversampleOutFin (3 * C) a w₂ (src.regs s) u).val := by
  have hsp := (multiRand_finish (L := L) d s hrel_y hin_val hpost).choose_spec
  have hmod : value (radix w₂) u (oversampleOut (3 * C) a) % (src.regs s + 1) =
      value (radix w₂) u (oversampleOut (3 * C) a) :=
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hin_val ▸ hpost.2.2.2.2))
  dsimp only
  have hd := decodeMulti_eq hsp.2.1 (tailMem := src.mem) (fun _ _ => rfl)
  rw [hd]
  exact congrArg (src.set d) hmod.symm

private theorem multiRand_pick_law {r C a base S w₁ w₂ L : ℕ} {α β : Type*}
    (d s : Fin r) {src : Data r} {y : Data (multiRegs r (3 * oversampleCap C a))}
    (hrel_y : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src y)
    (hin_val : value (radix w₂) (y.comap (scratchEmbed r (3 * oversampleCap C a)
      (oversampleRegs (3 * C) a) (osRegs_le C a))) (oversampleIn (3 * C) a) = src.regs s)
    (μ_os : PMF α) (toOs : α → Data (oversampleRegs (3 * C) a))
    (g : α → PMF β) (dec : β → Data r)
    (hsup : ∀ u ∈ μ_os.support,
      OversamplePost (3 * C) a w₂ (y.comap (scratchEmbed r (3 * oversampleCap C a)
        (oversampleRegs (3 * C) a) (osRegs_le C a))) (toOs u))
    (hstep : ∀ u (hu : u ∈ μ_os.support),
      (g u).map dec = PMF.pure (decodeMultiData r (3 * oversampleCap C a) base S w₁ w₂ src.mem
        (multiRand_finish (L := L) d s hrel_y hin_val (hsup u hu)).choose))
    (hlaw : μ_os.map (fun u => oversampleOutFin (3 * C) a w₂
      (value (radix w₂) (y.comap (scratchEmbed r (3 * oversampleCap C a)
        (oversampleRegs (3 * C) a) (osRegs_le C a))) (oversampleIn (3 * C) a)) (toOs u)) =
      (ProbComp.unifFin (value (radix w₂) (y.comap (scratchEmbed r (3 * oversampleCap C a)
        (oversampleRegs (3 * C) a) (osRegs_le C a))) (oversampleIn (3 * C) a))).eval) :
    (μ_os.bind g).map dec = (ProbComp.unifFin (src.regs s)).eval.map fun k => src.set d k.val := by
  have hlaw' : μ_os.map (fun u => oversampleOutFin (3 * C) a w₂ (src.regs s) (toOs u)) =
      (ProbComp.unifFin (src.regs s)).eval := by
    rw [← hin_val]
    exact hlaw
  rw [← hlaw', PMF.map_comp, PMF.map_bind, PMF.map]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun u hu => ?_
  exact (hstep u hu).trans (congrArg PMF.pure
    (multiRand_decode_out (L := L) d s hrel_y hin_val (hsup u hu)))

/-- Zero-retry worst-case specification of `multiRandCode C a d s` at any memory bound `L` when
`src.regs s + 1 = 2 ^ t` (valid for every `a : ℕ`, including `a = 0`). -/
theorem multiRandCode_execRandBounded_two_pow {r C a base S w₁ w₂ t L : ℕ} (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : Data r}
    {x : Data (multiRegs r (3 * oversampleCap C a))}
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src x)
    (hpow : src.regs s + 1 = 2 ^ t) :
    let D := 3 * oversampleCap C a
    let b := src.regs s
    ∃ m, ExecRandBounded w₂ L (multiRandCode C a d s) x m ∧
      m.IsQueryBounded (oversampleDigits (3 * C) a) ∧
      (∀ z ∈ m.support, z.2 ≤ multiRandFirstTrySteps C a ∧ z.1.mem = x.mem ∧
        ∃ k : Fin (b + 1), MultiRel r D base S w₁ w₂ (src.set d k.val) z.1) ∧
      (Prod.fst <$> m).eval.map (decodeMultiData r D base S w₁ w₂ src.mem) =
        (ProbComp.unifFin b).eval.map fun k => src.set d k.val := by
  classical
  let D := 3 * oversampleCap C a
  let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  have hinj := scratchEmbed_injective r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  let b := src.regs s
  obtain ⟨y, ⟨ny, hny, hey⟩, hym, hrel_y, hbd_in, hin_val⟩ :=
    multiRand_prepare (L := L) hw₂ hC s hrel
  obtain ⟨m_os, hmos, hqos, hsup_os, hlaw_os⟩ := oversampleCode_execRandBounded_two_pow (d := 3 * C)
    (a := a) (L := L) hw₂ (Data.Bounded.comap hrel_y.tgt_bounded emb) hbd_in
    ((congrArg (· + 1) hin_val).trans hpow)
  let pick (w : Data (multiRegs r D)) : ProbComp (Data (multiRegs r D) × ℕ) :=
    if h : OversamplePost (3 * C) a w₂ (y.comap emb) (w.comap emb) then
      let hc := multiRand_finish (L := L) d s hrel_y hin_val h
      pure (hc.choose, hc.choose_spec.1.choose)
    else pure (w, 0)
  have hpick {u} (hu : OversamplePost (3 * C) a w₂ (y.comap emb) u) :
      pick (u.extend emb y) =
        pure ((multiRand_finish (L := L) d s hrel_y hin_val hu).choose,
          (multiRand_finish (L := L) d s hrel_y hin_val hu).choose_spec.1.choose) := by
    dsimp only [pick]
    simp only [show (u.extend emb y).comap emb = u from Data.comap_extend hinj u y, hu, ↓reduceDIte]
  have hmid := ExecRandBounded.seq (hmos.rename hinj) (m₂ := pick) fun w hw => by
    supp_cases hw with ⟨u, hu, rfl⟩
    rw [hpick (hsup_os u hu).2]
    exact ExecRandBounded.of_execBoundedExact
      (multiRand_finish (L := L) d s hrel_y hin_val (hsup_os u hu).2).choose_spec.1.choose_spec.2
  let m_mid : ProbComp (Data (multiRegs r D) × ℕ) := do
    let z₁ ← (fun z : Data (oversampleRegs (3 * C) a) × ℕ => (z.1.extend emb y, z.2)) <$> m_os
    let z₂ ← pick z₁.1
    pure (z₂.1, z₁.2 + z₂.2)
  have hfull : ExecRandBounded w₂ L (multiRandCode C a d s) x
      (do
        let z₁ ← (pure (y, ny) : ProbComp _)
        let z₂ ← m_mid
        pure (z₂.1, z₁.2 + z₂.2)) :=
    ExecRandBounded.seq (ExecRandBounded.of_execBoundedExact hey) (m₂ := fun _ => m_mid)
      fun w hw => by
        supp_cases hw
        exact hmid
  refine ⟨_, hfull, ?_, fun z hz => ?_, ?_⟩
  · have hqmid : m_mid.IsQueryBounded (oversampleDigits (3 * C) a) := by
      have h1 : OracleComp.IsQueryBounded
          ((fun z : Data (oversampleRegs (3 * C) a) × ℕ => (z.1.extend emb y, z.2)) <$> m_os)
          (oversampleDigits (3 * C) a) := (OracleComp.isCostBounded_map_iff _ _ _).mpr hqos
      have h2 : ∀ z₁ : Data (multiRegs r D) × ℕ,
          OracleComp.IsQueryBounded (pick z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2)) 0 := by
        intro z₁
        have hpq : OracleComp.IsQueryBounded (pick z₁.1) 0 := by
          dsimp only [pick]
          split_ifs <;> exact .pure _ 0
        exact hpq.bind fun z₂ => .pure (z₂.1, z₁.2 + z₂.2) 0
      simpa only [Nat.add_zero] using h1.bind h2
    have h0 : OracleComp.IsQueryBounded (pure (y, ny) : ProbComp (Data (multiRegs r D) × ℕ)) 0 :=
      .pure _ 0
    have h3 : ∀ z₁ : Data (multiRegs r D) × ℕ,
        OracleComp.IsQueryBounded (m_mid >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2))
          (oversampleDigits (3 * C) a) := fun z₁ => by
      simpa only [Nat.add_zero] using hqmid.bind fun z₂ => .pure (z₂.1, z₁.2 + z₂.2) 0
    simpa only [Nat.zero_add] using h0.bind h3
  · supp_cases hz [m_mid] with ⟨z₂, ⟨z₁, ⟨u, hu, rfl⟩, z₃, hz₃, rfl⟩, rfl⟩
    rw [hpick (hsup_os u hu).2] at hz₃
    supp_cases hz₃
    have hsp := (multiRand_finish (L := L) d s hrel_y hin_val (hsup_os u hu).2).choose_spec
    have hnt := hsp.1.choose_spec.1
    have hut := (hsup_os u hu).1
    refine ⟨?_, hsp.2.2.1.trans hym, ⟨_, Nat.lt_succ_of_le hsp.2.2.2⟩, hsp.2.1⟩
    wram_omega
  · have hlaw_eval : m_os.eval.map (fun u => oversampleOutFin (3 * C) a w₂
          (value (radix w₂) (y.comap emb) (oversampleIn (3 * C) a)) u.1) =
        (ProbComp.unifFin (value (radix w₂) (y.comap emb) (oversampleIn (3 * C) a))).eval := by
      simpa only [ProbComp.eval_map, PMF.map_comp, Function.comp_def] using hlaw_os
    have hbind : (Prod.fst <$> (do
          let z₁ ← (pure (y, ny) : ProbComp _)
          let z₂ ← m_mid
          pure (z₂.1, z₁.2 + z₂.2))).eval =
        m_os.eval.bind fun u => (pick (u.1.extend emb y)).eval.map Prod.fst := by
      simp only [m_mid, ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map,
        PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rw [hbind]
    exact multiRand_pick_law (L := L) d s hrel_y hin_val m_os.eval Prod.fst
      (fun u => (pick (u.1.extend emb y)).eval.map Prod.fst)
      (decodeMultiData r D base S w₁ w₂ src.mem)
      (fun u hu => (hsup_os u (ProbComp.support_eval m_os ▸ hu)).2)
      (fun u hu => by
        rw [hpick (hsup_os u (ProbComp.support_eval m_os ▸ hu)).2, ProbComp.eval_pure,
          PMF.pure_map, PMF.pure_map])
      hlaw_eval

/-- Exact zero-bias fixed-memory access-bounded distributional specification of
`multiRandCode C a d s` at any address bound `L` for `2 ≤ w₂` and every `a : ℕ`. -/
theorem multiRandCode_execCodeDistBounded {r C a base S w₁ w₂ L : ℕ} (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : Data r}
    {x : Data (multiRegs r (3 * oversampleCap C a))}
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src x) :
    let D := 3 * oversampleCap C a
    let b := src.regs s
    ∃ μ, ExecCodeDistBounded w₂ L (multiRandCode C a d s) x μ (multiRandExpectedSteps C a) ∧
      (∀ z ∈ μ.support, z.mem = x.mem ∧
        ∃ k : Fin (b + 1), MultiRel r D base S w₁ w₂ (src.set d k.val) z) ∧
      μ.map (decodeMultiData r D base S w₁ w₂ src.mem) =
        (ProbComp.unifFin b).eval.map fun k => src.set d k.val := by
  classical
  let D := 3 * oversampleCap C a
  let emb := scratchEmbed r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  have hinj := scratchEmbed_injective r D (oversampleRegs (3 * C) a) (osRegs_le C a)
  let b := src.regs s
  obtain ⟨y, hey, hym, hrel_y, hbd_in, hin_val⟩ := multiRand_prepare (L := L) hw₂ hC s hrel
  obtain ⟨μ_os, hmos, hsup_os, hlaw_os⟩ := oversampleCode_execCodeDistBounded (d := 3 * C) (a := a)
    (L := L) hw₂ (Data.Bounded.comap hrel_y.tgt_bounded emb) hbd_in
  let pick (w : Data (multiRegs r D)) : Data (multiRegs r D) :=
    if h : OversamplePost (3 * C) a w₂ (y.comap emb) (w.comap emb) then
      (multiRand_finish (L := L) d s hrel_y hin_val h).choose
    else w
  have hpick {u} (hu : OversamplePost (3 * C) a w₂ (y.comap emb) u) :
      pick (u.extend emb y) = (multiRand_finish (L := L) d s hrel_y hin_val hu).choose := by
    dsimp only [pick]
    simp only [show (u.extend emb y).comap emb = u from Data.comap_extend hinj u y, hu, ↓reduceDIte]
  have hmid := (hmos.rename hinj).seq_const (μ₂ := fun w => PMF.pure (pick w))
    (T₂ := fun _ => ((osTailLen C a + (D + 1) : ℕ) : ℝ≥0∞))
    (B₂ := ((osTailLen C a + (D + 1) : ℕ) : ℝ≥0∞))
    (fun w hw => by
      supp_cases hw with ⟨u, hu, rfl⟩
      rw [hpick (hsup_os u hu)]
      exact ExecCodeDistBounded.of_execBounded
        (multiRand_finish (L := L) d s hrel_y hin_val (hsup_os u hu)).choose_spec.1)
    (fun _ _ => le_rfl)
  have hfull := ((ExecCodeDistBounded.of_execBounded hey).seq_pure hmid).mono
    (T' := (multiRandExpectedSteps C a : ℝ≥0∞)) (by
      have hle : D + 1 + (oversampleExpectedSteps (3 * C) a + (osTailLen C a + (D + 1))) =
          multiRandExpectedSteps C a := by
        wram_omega
      exact_mod_cast hle.le)
  refine ⟨_, hfull, fun z hz => ?_, ?_⟩
  · supp_cases hz with ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    rw [hpick (hsup_os u hu)]
    have hsp := (multiRand_finish (L := L) d s hrel_y hin_val (hsup_os u hu)).choose_spec
    exact ⟨hsp.2.2.1.trans hym, ⟨_, Nat.lt_succ_of_le hsp.2.2.2⟩, hsp.2.1⟩
  · simp only [PMF.bind_map]
    exact multiRand_pick_law (L := L) d s hrel_y hin_val μ_os id
      (fun u => PMF.pure (pick (u.extend emb y)))
      (decodeMultiData r D base S w₁ w₂ src.mem) hsup_os
      (fun u hu => by rw [hpick (hsup_os u hu), PMF.pure_map]) hlaw_os

/-- Exact zero-bias fixed-memory distributional specification of `multiRandCode C a d s` for
`2 ≤ w₂` and every `a : ℕ`. -/
theorem multiRandCode_execCodeDist {r C a base S w₁ w₂ : ℕ} (hw₂ : 2 ≤ w₂)
    (hC : w₁ ≤ C * w₂) (d s : Fin r) {src : Data r}
    {x : Data (multiRegs r (3 * oversampleCap C a))}
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src x) :
    let D := 3 * oversampleCap C a
    let b := src.regs s
    ∃ μ, ExecCodeDist w₂ (multiRandCode C a d s) x μ (multiRandExpectedSteps C a) ∧
      (∀ z ∈ μ.support, z.mem = x.mem ∧
        ∃ k : Fin (b + 1), MultiRel r D base S w₁ w₂ (src.set d k.val) z) ∧
      μ.map (decodeMultiData r D base S w₁ w₂ src.mem) =
        (ProbComp.unifFin b).eval.map fun k => src.set d k.val :=
  let ⟨μ, hμ, hs, hm⟩ := multiRandCode_execCodeDistBounded (L := 0) hw₂ hC d s hrel
  ⟨μ, hμ.toExecCodeDist, hs, hm⟩

end Cslib.WordRAM.WordSize
