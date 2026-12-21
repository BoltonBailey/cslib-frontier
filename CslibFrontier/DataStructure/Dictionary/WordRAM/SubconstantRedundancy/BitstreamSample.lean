/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Random
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
public import CslibFrontier.Probability.KWiseIndependent.ReducedLimbs
public import Mathlib.Algebra.BigOperators.Fin
import CslibFrontier.Computability.WordRAM.Realization.RandomLoop
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.RealizeRand

/-!
# Bit-Level Bitstream View and Uniform Bitstream Sampler on the Word RAM

Intermediate Word-RAM realization step toward `#5349` ([LiLiangYuZhou2024], Sections 5.1, 5.4,
and 5.5, `arXiv:2310.20536v1`). Builds two composable layers directly over `Bitstream` and
`ReducedLimbs`:

1. **Universal bit-level view of `readBitsAt`**: identifies every `k`-bit bitstream read
   (`k ≤ w`) with `packLimbs 1 k` over single-bit reads (`readBitsAt_eq_packLimbs_one`), turns
   multi-limb bitstream reads into Mathlib's `finFunctionFinEquiv` over `extractBits`
   (`finFunctionFinEquiv_extractBits`, `packLimbs_extractBits_eq`,
   `appendEquiv_symm_extractBits`), and proves bit-range and word-range framing
   (`extractBits_congr_mem`, `extractBits_writeBitsAt_of_disjoint`).
2. **Uniform bitstream sampler**: compiles `sampleBitsLoopGenProg` to parameter-free
   (`¬ReadsWidth`) randomized Word-RAM code certified via `RealizesRand .exact`
   (`realizesRand_sampleBitsLoopGen` via `RealizesRand.iterate`), proving that drawing `B`
   independent uniform bits into `[bitOff, bitOff + B)` induces
   `PMF.uniformOfFintype (Fin B → Fin 2)` on `extractBits` (`sampleBitsLoop_law`) while preserving
   every word outside the bitstream and every bit outside `[bitOff, bitOff + B)`
   (`sampleBitsLoop_support`, `sampleBitsLoop_extractBits_of_disjoint`).

The bit-level extraction bridge and `ProbOracleComp` uniform bit sampler are original formalization
infrastructure over `Bitstream`, `ReducedLimbs`, and `RealizesRand.iterate`.

## Main definitions

* `extractBits`: bit-vector view `Fin B → Fin 2` of a bitstream slice.
* `SampleBitEnv`, `encSampleBitEnv`, `sampleBitsLoop`, `sampleBitsLoopGenProg`,
  `SampleBitsLoopPre`: register environment, safety domain, and opaque
  `ProbOracleComp Memory.Op.Result` uniform bit-sampling loop.

## Main results

* `readBitsAt_eq_packLimbs_one`, `finFunctionFinEquiv_extractBits`, `packLimbs_extractBits_eq`,
  `appendEquiv_symm_extractBits`, `extractBits_congr_mem`, `extractBits_writeBitsAt_of_disjoint`:
  bit-level `readBitsAt` decomposition and framing laws.
* `sampleBitsLoop_zero`, `sampleBitsLoopGenProg_apply`, `realizesRand_sampleBitsLoopGen`:
  opaque interface equations and uniform parameter-free `RealizesRand .exact` certificate.
* `sampleBitsLoop_support`, `sampleBitsLoop_extractBits_of_disjoint`, `sampleBitsLoop_law`:
  pathwise validity/frame invariants and exact product-uniformity law.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.Probability

/-! ## Section 1: Universal bit-level view of `readBitsAt` -/

/-- Extract `B` consecutive single bits starting at `bitOff` of `streamBase` as `Fin B → Fin 2`. -/
@[expose] def extractBits (streamBase bitOff B w : ℕ) (mem : ℕ → ℕ) : Fin B → Fin 2 :=
  fun i => ⟨readBitsAt streamBase (bitOff + i.val) 1 w mem, readBitsAt_lt _ _ 1 _ _⟩

private theorem testBit_packLimbs_one {k : ℕ} (f : ℕ → ℕ) (r : ℕ) :
    (packLimbs 1 k f).testBit r = (decide (r < k) && (f r).testBit 0) := by
  rw [show (packLimbs 1 k f).testBit r = (getLimb 1 (packLimbs 1 k f) r).testBit 0 by
    simpa using (testBit_getLimb 1 (packLimbs 1 k f) r 0).symm]
  by_cases hr : r < k <;> simp [getLimb_packLimbs, getLimb_packLimbs_of_ge, hr, Nat.le_of_not_lt]

private theorem finFunctionFinEquiv_val_eq_packLimbs_one {k : ℕ} (f : Fin k → Fin 2) :
    (finFunctionFinEquiv f).val =
      packLimbs 1 k (fun i => if h : i < k then (f ⟨i, h⟩).val else 0) := by
  refine (packLimbs_getLimb Nat.zero_lt_one k (by simpa only [Nat.mul_one] using
    (finFunctionFinEquiv f).isLt)).symm.trans (packLimbs_congr fun i hi => ?_)
  rw [getLimb, Nat.mul_one, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, pow_one,
    dite_eq_left hi]
  exact congrArg Fin.val (congrFun (finFunctionFinEquiv.symm_apply_apply f) ⟨i, hi⟩)

/-- Every `k`-bit bitstream read (`k ≤ w`) equals `packLimbs 1 k` over single-bit reads
`readBitsAt base (bitPos + r) 1 w mem`. -/
theorem readBitsAt_eq_packLimbs_one {base bitPos k w : ℕ} (hkw : k ≤ w) (mem : ℕ → ℕ) :
    readBitsAt base bitPos k w mem =
      packLimbs 1 k (fun r => readBitsAt base (bitPos + r) 1 w mem) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [readBitsAt, readBitSlice, packLimbs]
  have hw : 0 < w := lt_of_lt_of_le hk hkw
  refine Nat.eq_of_testBit_eq fun r => ?_
  rw [testBit_packLimbs_one]
  by_cases hr : r < k
  · have hk0 : min 1 (w - (bitPos + r) % w) = 1 := by grind [Nat.mod_lt (bitPos + r) hw]
    simpa [hr, readBitsAt, readBitSlice, hk0, Nat.mul_comm _ w, Nat.div_add_mod] using
      testBit_readBitSlice (base := base) (wOff := bitPos / w) (Nat.mod_lt bitPos hw) hkw mem hr
  · simp only [hr, decide_false, Bool.false_and, Nat.testBit_lt_two_pow
      ((readBitsAt_lt _ _ k _ _).trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp hr)))]

/-- Evaluating `finFunctionFinEquiv` on `extractBits streamBase bitOff k w mem` recovers
`readBitsAt streamBase bitOff k w mem` whenever `k ≤ w`. -/
theorem finFunctionFinEquiv_extractBits {streamBase bitOff k w : ℕ} (hkw : k ≤ w)
    (mem : ℕ → ℕ) :
    (finFunctionFinEquiv (extractBits streamBase bitOff k w mem)).val =
      readBitsAt streamBase bitOff k w mem := by
  rw [finFunctionFinEquiv_val_eq_packLimbs_one, readBitsAt_eq_packLimbs_one hkw]
  exact packLimbs_congr fun _ hi => dite_eq_left hi

/-- Packing `L` consecutive `c`-bit reads (`c ≤ w`) via `packLimbs c L` equals
`finFunctionFinEquiv` of the flat `(L * c)`-bit slice
`extractBits streamBase bitOff (L * c) w mem`. -/
theorem packLimbs_extractBits_eq {streamBase bitOff c L w : ℕ} (hc : c ≤ w) (mem : ℕ → ℕ) :
    packLimbs c L (fun m => readBitsAt streamBase (bitOff + m * c) c w mem) =
      (finFunctionFinEquiv (extractBits streamBase bitOff (L * c) w mem)).val := by
  rcases Nat.eq_zero_or_pos c with rfl | hc_pos
  · have h1 := packLimbs_lt 0 L (fun m => readBitsAt streamBase (bitOff + m * 0) 0 w mem)
    have h2 := (finFunctionFinEquiv (extractBits streamBase bitOff (L * 0) w mem)).isLt
    simp_all
  rw [← packLimbs_getLimb hc_pos L (finFunctionFinEquiv _).isLt]
  refine packLimbs_congr fun m hm => Nat.eq_of_testBit_eq fun j => ?_
  rw [readBitsAt_eq_packLimbs_one hc, testBit_getLimb, finFunctionFinEquiv_val_eq_packLimbs_one,
    testBit_packLimbs_one, testBit_packLimbs_one]
  by_cases hj : j < c
  · simp [hj, show m * c + j < L * c by grind [Nat.mul_le_mul_right c hm],
      extractBits, Nat.add_assoc]
  · simp [hj]

/-- Splitting `extractBits streamBase bitOff (A + B) w mem` via `(Fin.appendEquiv A B).symm`
yields the adjacent bit slices `[bitOff, bitOff + A)` and `[bitOff + A, bitOff + A + B)`. -/
theorem appendEquiv_symm_extractBits (streamBase bitOff A B w : ℕ) (mem : ℕ → ℕ) :
    (Fin.appendEquiv A B).symm (extractBits streamBase bitOff (A + B) w mem) =
      (extractBits streamBase bitOff A w mem, extractBits streamBase (bitOff + A) B w mem) := by
  refine Prod.ext (funext fun _ => rfl) (funext fun j => Fin.ext ?_)
  simp only [Fin.appendEquiv, Equiv.coe_fn_symm_mk, extractBits, Fin.val_natAdd, Nat.add_assoc]

/-- `extractBits` over `[bitOff, bitOff + B)` depends only on words in
`[streamBase, streamBase + packedWords totalBits 1 w)` when `bitOff + B ≤ totalBits`. -/
theorem extractBits_congr_mem {streamBase bitOff B w totalBits : ℕ} {mem mem' : ℕ → ℕ}
    (hw : 0 < w) (hbd : bitOff + B ≤ totalBits)
    (heq : ∀ a, streamBase ≤ a → a < streamBase + packedWords totalBits 1 w → mem' a = mem a) :
    extractBits streamBase bitOff B w mem' = extractBits streamBase bitOff B w mem :=
  funext fun _ => Fin.ext (readBitsAt_congr hw (by omega) heq)

/-- Writing `[pos, pos + k)` leaves `extractBits` unchanged on any disjoint bit range
`[bitOff, bitOff + B)`. -/
theorem extractBits_writeBitsAt_of_disjoint {streamBase bitOff B pos k w : ℕ}
    (hw : 0 < w) (hdisj : pos + k ≤ bitOff ∨ bitOff + B ≤ pos) (mem : ℕ → ℕ) (val : ℕ) :
    extractBits streamBase bitOff B w (writeBitsAt streamBase pos k w mem val) =
      extractBits streamBase bitOff B w mem :=
  funext fun _ => Fin.ext (readBitsAt_writeBitsAt_of_disjoint hw (by omega) mem val)

/-! ## Section 2: Uniform bitstream sampler (`sampleBitsLoopGenProg`) -/

/-- Runtime environment for uniform single-bit bitstream sampling. -/
structure SampleBitEnv where
  /-- Base word address of the bitstream. -/
  streamBase : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Upper bound passed to `ProbComp.unifFin` (`1` yields uniform bits in `Fin 2`). -/
  oneConst : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `SampleBitEnv`. -/
@[expose] def encSampleBitEnv : SampleBitEnv ↪ (Fin 3 → ℕ) where
  toFun e
    | ⟨0, _⟩ => e.streamBase
    | ⟨1, _⟩ => e.w
    | ⟨2, _⟩ => e.oneConst
  inj' a b h := by
    cases a
    cases b
    have := congrFun h
    simp only [SampleBitEnv.mk.injEq]
    exact ⟨this 0, this 1, this 2⟩

instance : WordEncoding SampleBitEnv := ⟨3, encSampleBitEnv⟩

private def writeSampledBitDetProg : (SampleBitEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, curBit), coinBit) => do
    writeBitsAtGenProg (⟨env.streamBase, curBit, 1, env.w⟩, coinBit)
    pure (curBit + 1)

private def SampleBitStepPre (w : ℕ) : SampleBitEnv × ℕ → Memory.State → Prop
  | (env, curBit), s =>
    ∃ totalBits,
      env.w = w ∧ curBit < totalBits ∧ Fits w (curBit + 1) ∧
      env.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem realizes_writeSampledBitDet :
    Realizes .exact writeSampledBitDetProg
      (WordEncoding.encode (α := (SampleBitEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (d, _) s => SampleBitStepPre w d s) (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen] cases ⟨⟨env, curBit⟩, coinBit⟩
  all_goals obtain ⟨totalBits, hw_eq, hcb_lt, hfit_next, hfr_st⟩ := h
  · exact Nat.one_lt_two_pow (pos_of_packedWords_le hmem hfr_st).ne'
  · exact ⟨totalBits, hw_eq, pos_of_packedWords_le hmem hfr_st,
      pos_of_packedWords_le hmem hfr_st, hcb_lt, hfr_st⟩
  · exact hfit_next

private def sampleBitStepGenProg : SampleBitEnv × ℕ → ProbOracleComp Memory.Op.Result ℕ
  | (env, curBit) => do
    let coinBit ← Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin env.oneConst)
    OracleComp.liftRight (writeSampledBitDetProg ((env, curBit), coinBit))

private theorem realizesRand_sampleBitStepGen :
    RealizesRand .exact sampleBitStepGenProg
      (WordEncoding.encode (α := SampleBitEnv × ℕ))
      (WordEncoding.encode (α := ℕ))
      SampleBitStepPre (fun _ _ => 6) (fun _ _ => 1) := by
  realize [realizes_writeSampledBitDet]
  · exact fun _ _ => h
  · exact Finset.sup_le fun _ _ => by
      simp [writeSampledBitDetProg, memoryCost_map, memoryCost_writeBitsAtGenProg]

/-- Runtime-bounded loop sampling `fuel` independent bits into `[curBit, curBit + fuel)`. -/
def sampleBitsLoop (env : SampleBitEnv) :
    ℕ → ℕ → ProbOracleComp Memory.Op.Result ℕ
  | 0, curBit => pure curBit
  | n + 1, curBit => sampleBitStepGenProg (env, curBit) >>= sampleBitsLoop env n

/-- Zero-iteration unfolding equation for `sampleBitsLoop`. -/
@[simp] theorem sampleBitsLoop_zero (env : SampleBitEnv) (curBit : ℕ) :
    sampleBitsLoop env 0 curBit = pure curBit := by
  unfold sampleBitsLoop
  rfl

/-- Flat wrapper `((env, bitOff₀), fuel) ↦ sampleBitsLoop env fuel bitOff₀`. -/
def sampleBitsLoopGenProg :
    ((SampleBitEnv × ℕ) × ℕ) → ProbOracleComp Memory.Op.Result ℕ
  | ((env, bitOff₀), fuel) => sampleBitsLoop env fuel bitOff₀

/-- Unfolding equation for `sampleBitsLoopGenProg`. -/
@[simp] theorem sampleBitsLoopGenProg_apply (env : SampleBitEnv) (bitOff₀ fuel : ℕ) :
    sampleBitsLoopGenProg ((env, bitOff₀), fuel) = sampleBitsLoop env fuel bitOff₀ := by
  unfold sampleBitsLoopGenProg
  rfl

/-- Safety domain for `sampleBitsLoopGenProg`. -/
@[expose] def SampleBitsLoopPre (w : ℕ) : (SampleBitEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, bitOff₀), fuel), s =>
    ∃ totalBits,
      env.w = w ∧ bitOff₀ + fuel ≤ totalBits ∧ Fits w (bitOff₀ + fuel) ∧
      env.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem sampleBitStep_run (w : ℕ) (env : SampleBitEnv) (bitOff₀ : ℕ) (s₀ : Memory.State) :
    ((Memory.spec w).toRandomized.withCoins.run (sampleBitStepGenProg (env, bitOff₀)) s₀) =
      (PMF.uniformOfFintype (Fin (env.oneConst + 1))).map fun c =>
        (bitOff₀ + 1,
         ({ mem := writeBitsAt env.streamBase bitOff₀ 1 env.w s₀.mem c.val,
            frontier := s₀.frontier } : Memory.State)) := by
  dsimp only [sampleBitStepGenProg]
  rw [RandomizedSpec.run_bind, RandomizedSpec.run_map, RandomizedSpec.withCoins_run_sample,
    ProbComp.eval_unifFin, PMF.map_comp, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun c => ?_)
  dsimp only [Function.comp_apply, writeSampledBitDetProg]
  rw [RandomizedSpec.withCoins_run_liftRight, StateTransitionSpec.run_toRandomized,
    Cslib.DataStructure.eval, clientResult_width, clientState_width,
    StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
    clientState_writeBitsAtGenProg]
  rfl

private theorem sampleBitsLoop_succ_run (w : ℕ) (env : SampleBitEnv) (m bitOff₀ : ℕ)
    (s₀ : Memory.State) :
    ((Memory.spec w).toRandomized.withCoins.run (sampleBitsLoop env (m + 1) bitOff₀) s₀) =
      (PMF.uniformOfFintype (Fin (env.oneConst + 1))).bind fun c =>
        (Memory.spec w).toRandomized.withCoins.run (sampleBitsLoop env m (bitOff₀ + 1))
          { mem := writeBitsAt env.streamBase bitOff₀ 1 env.w s₀.mem c.val,
            frontier := s₀.frontier } := by
  dsimp only [sampleBitsLoop]
  rw [RandomizedSpec.run_bind, sampleBitStep_run, PMF.bind_map]
  rfl

private theorem sampleBitsLoop_outside_bits {w : ℕ} {env : SampleBitEnv} (hw_pos : 0 < env.w)
    (fuel bitOff₀ : ℕ) (s₀ : Memory.State) {b : ℕ} {s' : Memory.State} {pos : ℕ}
    (hsup : (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
      (sampleBitsLoop env fuel bitOff₀) s₀).support)
    (hpos : pos < bitOff₀ ∨ bitOff₀ + fuel ≤ pos) :
    readBitsAt env.streamBase pos 1 env.w s'.mem =
      readBitsAt env.streamBase pos 1 env.w s₀.mem := by
  induction fuel generalizing bitOff₀ s₀ with
  | zero =>
    rw [sampleBitsLoop_zero, RandomizedSpec.run_pure, PMF.mem_support_pure_iff] at hsup
    rw [(Prod.mk.inj hsup).2]
  | succ m ih =>
    obtain ⟨c, -, hsup₂⟩ := (PMF.mem_support_bind_iff _ _ _).mp
      (sampleBitsLoop_succ_run w env m bitOff₀ s₀ ▸ hsup)
    exact (ih (bitOff₀ + 1) _ hsup₂ (by omega)).trans
      (readBitsAt_writeBitsAt_of_disjoint hw_pos (by omega) s₀.mem c.val)

/-- Pathwise `DemonicValid` and support invariants (final offset, frontier, well-formedness,
outside-bitstream memory frame, and outside-bit frame) for `sampleBitsLoop`. -/
theorem sampleBitsLoop_support {w totalBits : ℕ} {env : SampleBitEnv}
    (hw_eq : env.w = w) (fuel bitOff₀ : ℕ) (s₀ : Memory.State)
    (hwf₀ : Memory.WellFormed w s₀) (hbd : bitOff₀ + fuel ≤ totalBits)
    (hfr₀ : env.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀
      (sampleBitsLoop env fuel bitOff₀) ∧
    ∀ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleBitsLoop env fuel bitOff₀) s₀).support →
      b = bitOff₀ + fuel ∧
      s'.frontier = s₀.frontier ∧
      Memory.WellFormed w s' ∧
      (∀ a, ¬(env.streamBase ≤ a ∧ a < env.streamBase + packedWords totalBits 1 w) →
        s'.mem a = s₀.mem a) ∧
      (∀ pos, (pos < bitOff₀ ∨ bitOff₀ + fuel ≤ pos) →
        readBitsAt env.streamBase pos 1 w s'.mem =
          readBitsAt env.streamBase pos 1 w s₀.mem) := by
  subst w
  have hw_pos : 0 < env.w := pos_of_packedWords_le hwf₀ hfr₀
  induction fuel generalizing bitOff₀ s₀ with
  | zero =>
    refine ⟨sampleBitsLoop_zero env bitOff₀ ▸ StateTransitionSpec.DemonicValid.pure _ _,
      fun b s' hsup => ?_⟩
    rw [sampleBitsLoop_zero, RandomizedSpec.run_pure, PMF.mem_support_pure_iff] at hsup
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsup
    exact ⟨by omega, rfl, hwf₀, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ m ih =>
    have ih' (c : Fin (env.oneConst + 1)) :=
      ih (bitOff₀ + 1) _ (by omega)
        (hwf₀.writeBitsAt (base := env.streamBase) (bitPos := bitOff₀) hw_pos c.val) hfr₀
    refine ⟨StateTransitionSpec.DemonicValid.bind ?_ fun b₁ s₁ _ hrun₁ => ?_, fun b s' hsup => ?_⟩
    · simp only [sampleBitStepGenProg, ← bind_pure_comp, bind_assoc]
      refine (Memory.spec env.w).toRandomized.demonicValid_sample_bind fun c => ?_
      simp only [pure_bind, writeSampledBitDetProg]
      rw [RandomizedSpec.demonicValid_liftRight_iff,
        StateTransitionSpec.toRandomized_demonicValid_iff,
        (Memory.spec env.w).demonicValid_iff_validHistory_runClient, validHistory_bind']
      exact ⟨(writeBitsAtGenProg_framedTriple (a := ⟨env.streamBase, bitOff₀, 1, env.w⟩)
        (val := c.val) rfl hw_pos (by grind) hwf₀ hfr₀).validHistory, trivial⟩
    · obtain ⟨c, -, heq⟩ := (PMF.mem_support_map_iff _ _ _).mp (sampleBitStep_run env.w env
        bitOff₀ s₀ ▸ (Memory.spec env.w).toRandomized.withCoins.mem_support_run_of_clientRun hrun₁)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq.symm
      exact (ih' c).1
    · obtain ⟨c, -, hsup₂⟩ := (PMF.mem_support_bind_iff _ _ _).mp
        (sampleBitsLoop_succ_run env.w env m bitOff₀ s₀ ▸ hsup)
      obtain ⟨hb, hfr, hwf', hout, -⟩ := (ih' c).2 b s' hsup₂
      exact ⟨by omega, hfr, hwf',
        fun a ha => (hout a ha).trans (writeBitsAt_outside hw_pos (by omega) s₀.mem c.val ha),
        fun _ hpos => sampleBitsLoop_outside_bits hw_pos (m + 1) bitOff₀ s₀ hsup hpos⟩

/-- Every supported outcome of `sampleBitsLoop env fuel bitOff₀` preserves `extractBits` on any
disjoint bit range `[otherOff, otherOff + B)`. -/
theorem sampleBitsLoop_extractBits_of_disjoint {w : ℕ} {env : SampleBitEnv}
    (hw_pos : 0 < env.w) {fuel bitOff₀ otherOff B : ℕ}
    (hdisj : bitOff₀ + fuel ≤ otherOff ∨ otherOff + B ≤ bitOff₀) (s₀ : Memory.State)
    {b : ℕ} {s' : Memory.State}
    (hsup : (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
      (sampleBitsLoop env fuel bitOff₀) s₀).support) :
    extractBits env.streamBase otherOff B env.w s'.mem =
      extractBits env.streamBase otherOff B env.w s₀.mem :=
  funext fun i => Fin.ext
    (sampleBitsLoop_outside_bits hw_pos fuel bitOff₀ s₀ hsup (pos := otherOff + i.val) (by omega))

/-- Uniform parameter-free `RealizesRand .exact` certificate for `sampleBitsLoopGenProg`. -/
theorem realizesRand_sampleBitsLoopGen :
    RealizesRand .exact sampleBitsLoopGenProg
      (WordEncoding.encode (α := (SampleBitEnv × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      SampleBitsLoopPre
      (fun ((_, _), fuel) _ => fuel * 7)
      (fun ((_, _), fuel) _ => fuel) := by
  refine (RealizesRand.iterate (WordEncoding.encode (α := SampleBitEnv))
    (WordEncoding.encode (α := ℕ)) (loop := sampleBitsLoop) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => 6) (fun _ _ => 1) realizesRand_sampleBitStepGen).consequence
    fun w ⟨⟨env, bitOff₀⟩, fuel⟩ s₀ _ hwf₀ ⟨totalBits, hw_eq, hbd, hfit_end, hfr_st⟩ =>
    ⟨fun j hj b s' hsup => ?_, le_rfl, by simp⟩
  obtain ⟨hb_eq, hfr_eq, -⟩ :=
    (sampleBitsLoop_support hw_eq j bitOff₀ s₀ hwf₀ (by omega) hfr_st).2 b s' hsup
  exact ⟨⟨totalBits, hw_eq, by omega, hfit_end.of_le (by omega), hfr_eq.symm ▸ hfr_st⟩,
    le_rfl, le_rfl⟩

/-- Exact product-uniformity law of `sampleBitsLoop`: sampling `fuel` bits into
`[bitOff₀, bitOff₀ + fuel)` induces `PMF.uniformOfFintype (Fin fuel → Fin 2)`. -/
theorem sampleBitsLoop_law {w : ℕ} {env : SampleBitEnv}
    (hw_pos : 0 < env.w) (hoc_eq : env.oneConst = 1) (fuel bitOff₀ : ℕ) (s₀ : Memory.State) :
    (((Memory.spec w).toRandomized.withCoins.run (sampleBitsLoop env fuel bitOff₀) s₀).map
      fun (_, s') => extractBits env.streamBase bitOff₀ fuel env.w s'.mem) =
      PMF.uniformOfFintype (Fin fuel → Fin 2) := by
  induction fuel generalizing bitOff₀ s₀ with
  | zero =>
    ext f
    simpa [sampleBitsLoop_zero, PMF.map] using Subsingleton.elim _ _
  | succ m ih =>
    rw [sampleBitsLoop_succ_run, hoc_eq, PMF.map_bind]
    refine Eq.trans ?_
      ((Cslib.Probability.PMF.uniformOfFintype_bind_map (f := fun c f => Fin.cases c f)).trans
        (PMF.uniformOfFintype_map_equiv (Fin.consEquiv fun _ : Fin (m + 1) => Fin 2)))
    refine congrArg _ (funext fun c => ?_)
    rw [← ih (bitOff₀ + 1), PMF.map_comp]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun ⟨b, s'⟩ hsup =>
      funext (Fin.cases (Fin.ext ?_) fun k => Fin.ext ?_)
    · simpa [extractBits, sampleBitsLoop_outside_bits hw_pos m (bitOff₀ + 1) _ hsup
        (Or.inl (Nat.lt_succ_self _))] using readBitsAt_writeBitsAt_self _ _ 1 _ _ c.isLt
    · simp only [Function.comp_apply, Fin.cases_succ, extractBits, Fin.val_succ,
        show bitOff₀ + (k.val + 1) = bitOff₀ + 1 + k.val by omega]

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.BitstreamSample

end
