/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSwarProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame

/-!
# Certified `Memory.Prog` Hash, Feistel Quotient, and Salted Fingerprint Subroutines

This module builds parameter-free `Memory.Prog` subroutines over `Basis.exact` (certified with zero
local work via `realize`) for all hash and one-round Feistel operations used by the WHP succinct
dynamic dictionary (`SuccinctWhpModel` and `SuccinctWhpFallback`):

1. Frontier-independent `Realizes .exact` wrappers around `BitPackedDoubleTabulation`'s 4-limb
   `oddMulModWord` universe reduction and bit-packed double tabulation loop (`outerLoopGenProg`).
2. `HashRt` and `mkHashRtGenProg`: compact 38-word runtime parameter bundle extracted from the
   101-word `(WhpParams, base)` input.
3. `bktHashRtProg`, `feistelSplitRtProg`, `feistelReconstructRtProg`, `fpReducedKeyOptRtProg`,
   `fpOfSaltOptRtProg`, `rKeyOfQuotRtProg`, and `fpOfQuotRtProg`: exact `Memory.Prog` refinements of
   `bktHash`, `(feistelBucket, keyQuotient)`, `feistelReconstruct`, `fpReducedKey`, `fpOfSalt`,
   `FastState.rKeyAt`, and `FastState.fpAt` under `SeedWhpMemRep`, each running in `O_c(1)`
   worst-case memory operations without mutating memory.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.HashRt`, `mkHashRt`, `mkHashRtGenProg`,
  `hashEvalCostWhp`: compact hash runtime parameter tuple and `c`-only cost bound.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.feistelSplitRtProg`,
  `fpReducedKeyOptRtProg`, `fpOfSaltOptRtProg`, `rKeyOfQuotRtProg`,
  `fpOfQuotRtProg`: certified `Memory.Prog` hash and Feistel subroutines.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_feistelSplitRt`,
  `realizes_fpReducedKeyOptRt`, `realizes_fpOfSaltOptRt`, `realizes_rKeyOfQuotRt`,
  `realizes_fpOfQuotRt`: parameter-free `Realizes .exact` certificates.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.feistelSplitRtProg_spec`,
  `fpReducedKeyOptRtProg_spec`, `fpOfSaltOptRtProg_spec`, `rKeyOfQuotRtProg_spec`,
  `fpOfQuotRtProg_spec`:
  exact functional refinement, state preservation, `O_c(1)` `memoryCost`, and `ValidProg`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.HashFamily.WordRAM
open Cslib.DataStructure.HashFamily.WordRAM.BitPackedDoubleTabulation
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

/-! ## Section 1: Frontier-Independent hash evaluation and key reduction -/

/-- `c`-only worst-case `memoryCost` bound for a full bit-packed double-tabulation evaluation. -/
@[expose] def hashEvalCostWhp (c : ℕ) : ℕ :=
  1 + 2 * dTabWhp c * (cTabWhp c + 2)

private theorem evalGenProg_spec {U w w₀ R c_tab d b_char M_out s_max hBase F : ℕ}
    {θ : BitPackedDoubleTabulation.Seed w₀ c_tab d b_char M_out} {s : Memory.State}
    (hw : 0 < w) (hw₀ : 0 < w₀) (hs_max : s_max ≤ 2 ^ b_char)
    (hseg : hBase + BitPackedDoubleTabulation.space w c_tab d b_char M_out ≤ F)
    (hrep : BitPackedDoubleTabulation.SeedRep hBase w w₀ c_tab d b_char M_out θ s.mem)
    (salt : Fin s_max) (u : Fin U) :
    CostBoundedStep w F s
      (BitPackedDoubleTabulation.evalGenProg
        (mkHashParams w w₀ R c_tab d b_char M_out, ((hBase, salt.val), u.val)))
      s (evalSalted U w₀ R c_tab d b_char M_out s_max θ (salt, u)).val
      (1 + 2 * d * (c_tab + 2)) :=
  let ⟨hres, hst⟩ := BitPackedDoubleTabulation.evalProg_spec (R := R) hw₀ hs_max hrep salt u
  ⟨hst, hres, (BitPackedDoubleTabulation.memoryCost_evalGenProg ..).le, fun hm =>
    BitPackedDoubleTabulation.validHistory_evalGenProg rfl hw
      (salt.isLt.trans_le hs_max) (hseg.trans hm.2)⟩

attribute [local irreducible] ValidProg BitPackedDoubleTabulation.evalGenProg

/-! ## Section 2: Compact 38-Word Hash Runtime Parameter Bundle (`HashRt`) -/

/-- Compact 38-word runtime parameter bundle `(hp₁, hp₂, base, U, bWhp, maskBkt, sMax, offHashFp)`.
-/
abbrev HashRt : Type :=
  (HashParams × HashParams) × ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)))

private def hrHpBkt (hrt : HashRt) : HashParams := hrt.1.1
private def hrHpFp (hrt : HashRt) : HashParams := hrt.1.2
/-- Base word address extracted from `HashRt`. -/
@[expose] def hrBase (hrt : HashRt) : ℕ := hrt.2.1.1
private def hrULim (hrt : HashRt) : ℕ := hrt.2.1.2
private def hrBBits (hrt : HashRt) : ℕ := hrt.2.2.1.1
private def hrMaskBkt (hrt : HashRt) : ℕ := hrt.2.2.1.2
private def hrSMax (hrt : HashRt) : ℕ := hrt.2.2.2.1
private def hrOffFp (hrt : HashRt) : ℕ := hrt.2.2.2.2

/-- Pure constructor for `HashRt` in the large regime. -/
@[expose] def mkHashRt (c U w n_max base : ℕ) : HashRt :=
  ((mkHashParams w (w0Whp U) (rRedWhp c n_max)
      (cTabWhp c) (dTabWhp c) (bCharWhp n_max) (bWhp n_max),
    mkHashParams w (w0Whp U) (rRedWhp c n_max)
      (cTabWhp c) (dTabWhp c) (bCharWhp n_max) (fpBitsWhp n_max)),
   ((base, U), ((bWhp n_max, numBucketsWhp n_max - 1), (sMaxWhp c n_max, offHashFp c w n_max))))

/-- Runtime envelope for `hrt : HashRt` coupled with `SeedWhpMemRep`. -/
@[expose] def HashRtEnv (w : ℕ) (hrt : HashRt) (s : Memory.State) : Prop :=
  ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max),
    WhpLargeEnv c U V w₀ n_max w (hrBase hrt) ∧
    hrt = mkHashRt c U w₀ n_max (hrBase hrt) ∧
    SeedWhpMemRep (hrBase hrt) c U w₀ n_max θ s.mem

/-- Extract `HashRt` from `(wp, base) : WhpParams × ℕ` in 0 memory operations. -/
@[irreducible] def mkHashRtGenProg : WhpParams × ℕ → Memory.Prog HashRt
  | ((cp, hps), base) => do
    let uLim ← pure (wpU cp)
    let bBits ← pure (wpBWhp cp)
    let maskBkt ← pure (wpMaskBkt cp)
    let sMax ← pure (wpSMax cp)
    let offFp ← pure (wpOffHashFp cp)
    pure (hps, ((base, uLim), ((bBits, maskBkt), (sMax, offFp))))

theorem realizes_mkHashRtGen :
    Realizes .exact mkHashRtGenProg
      (WordEncoding.encode (α := WhpParams × ℕ)) (WordEncoding.encode (α := HashRt))
      (fun _ _ _ => True) (fun _ _ => 0) := by
  unfold mkHashRtGenProg
  realize

theorem mkHashRtGenProg_spec {c U V w n_max base : ℕ} (hth : whpThreshold c ≤ n_max)
    (s : Memory.State) :
    let prog := mkHashRtGenProg (mkWhpParams c U V w n_max, base)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = mkHashRt c U w n_max base ∧
    memoryCost prog s = 0 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  simp only [mkHashRtGenProg, mkWhpParams, pure_bind, Nat.not_lt.mpr hth, ↓reduceIte,
    wp_large_U hth, wp_large_bWhp hth, wp_large_maskBkt hth, wp_large_sMax hth,
    wp_large_offHashFp hth]
  exact ⟨rfl, rfl, rfl, validProg_pure _⟩

private theorem hashRt_segments_le {c U V w n_max base : ℕ} :
    base + offHashBkt +
      BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp n_max) (bWhp n_max) ≤
      base + largeSpaceWhp c U V w n_max ∧
    base + offHashFp c w n_max +
      BitPackedDoubleTabulation.space w (cTabWhp c) (dTabWhp c) (bCharWhp n_max)
        (fpBitsWhp n_max) ≤
      base + largeSpaceWhp c U V w n_max ∧
    base + offHashFp c w n_max < base + largeSpaceWhp c U V w n_max := by
  have := BitPackedDoubleTabulation.space_pos w (cTabWhp c) (dTabWhp c)
    (bCharWhp n_max) (fpBitsWhp n_max)
  have := largeOffsetChain c U V w n_max
  exact ⟨by omega, by omega, by omega⟩

private theorem HashRtEnv.eval_obs {w : ℕ} {hrt : HashRt} {s : Memory.State}
    (h : HashRtEnv w hrt s) :
    Fits w (hrBase hrt + 32) ∧
    Fits w (hrBase hrt + hrOffFp hrt) ∧
    (∀ q < hrULim hrt,
      BitPackedDoubleTabulation.EvalGenPre w (hrHpBkt hrt, ((hrBase hrt + 32, 0), q)) s) ∧
    (∀ kv < hrULim hrt,
      Stage1RedPre w (hrHpFp hrt, (hrBase hrt + hrOffFp hrt, kv)) s) ∧
    (∀ salt < hrSMax hrt, ∀ kv < hrULim hrt,
      BitPackedDoubleTabulation.EvalGenPre w
        (hrHpFp hrt, ((hrBase hrt + hrOffFp hrt, salt), kv)) s) := by
  obtain ⟨c, U, V, _, n_max, θ, henv, heq, hseed⟩ := h
  obtain rfl := henv.2.2.1
  generalize hrBase hrt = base at henv heq hseed
  subst heq
  have := largeOffsetChain c U V w n_max
  obtain ⟨he1, he2⟩ := hashEnvs_of_large henv.2.1 henv.2.2.2.1 henv.2.2.2.2.1 henv.2.2.2.2.2.1
    henv.2.2.2.2.2.2.2
  have hmask {x : ℕ} (hx : x < U) : x ≤ ((2 ^ (w0Whp U - 1) - 1) <<< 1) + 1 := by
    have := (pow_succ' 2 (w0Whp U - 1)).symm.trans
      (congrArg (2 ^ ·) (Nat.sub_add_cancel (w0Whp_pos U)))
    have := hx.trans_le (le_two_pow_w0Whp U)
    simp only [Nat.shiftLeft_eq, pow_one]
    omega
  dsimp only [mkHashRt, hrHpBkt, hrHpFp, hrBase, hrULim, hrSMax, hrOffFp]
  exact ⟨henv.fits_largeSpace.of_le (by omega),
    henv.fits_largeSpace.of_le hashRt_segments_le.2.2.le,
    fun q hq => ⟨he1, hseed.1.1 ▸ Nat.le_sub_one_of_lt θ.bkt.alpha.isLt, by simp [hpPowB_mk],
      by simpa [hpMaskM_mk] using hmask hq⟩,
    fun kv hkv => stage1RedPre_mk (w0Whp_pos U) (w0Whp_le_w henv.2.1 henv.2.2.2.2.2.1.le)
      (hseed.2.1 ▸ θ.fp.alpha.isLt) (hkv.trans_le (le_two_pow_w0Whp U)),
    fun salt hs kv hkv => ⟨he2, hseed.2.1 ▸ Nat.le_sub_one_of_lt θ.fp.alpha.isLt,
      by simpa [hpPowB_mk] using hs.trans_le (sMaxWhp_le_pow_bChar henv.2.2.2.1),
      by simpa [hpMaskM_mk] using hmask hkv⟩⟩

/-! ## Section 3: Certified `bktHash`, Feistel Split/Reconstruct, `fpReducedKey`, `fpOfSalt` -/

/-- Compute `bktHash c U n_max θ.bkt q` (`d = (hrt, q)`, works for any `q : ℕ`). -/
@[irreducible] private def bktHashRtProg (d : HashRt × ℕ) : Memory.Prog ℕ := do
  let hrt := d.1
  let q ← pure d.2
  let uLim ← pure (hrULim hrt)
  if q < uLim then
    let off32 ← pure 32
    let hBaseBkt ← pure (hrBase hrt + off32)
    let zero_v ← pure 0
    BitPackedDoubleTabulation.evalGenProg (hrHpBkt hrt, ((hBaseBkt, zero_v), q))
  else
    pure 0

private theorem realizes_bktHashRt :
    Realizes .exact bktHashRtProg
      (WordEncoding.encode (α := HashRt × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => HashRtEnv w d.1 s)
      (fun _ _ => 0) := by
  realize [BitPackedDoubleTabulation.realizesBounded_evalGen.toRealizes]
    rewriting [bktHashRtProg, pure_bind] cases ⟨hrt, q⟩
  · exact h.eval_obs.1
  · exact h.eval_obs.2.2.1 q hc

private theorem bktHashRtProg_spec {c U V w n_max base q : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (bktHashRtProg (mkHashRt c U w n_max base, q)) s (bktHash c U n_max θ.bkt q)
      (hashEvalCostWhp c) := by
  simp only [bktHashRtProg, bktHash, pure_bind, mkHashRt, hrULim, hrBase, hrHpBkt]
  split_ifs with hq
  · exact evalGenProg_spec henv.2.1 (w0Whp_pos U) Nat.one_le_two_pow
      hashRt_segments_le.1 hseed.1 ⟨0, Nat.zero_lt_one⟩ ⟨q, hq⟩
  · exact (CostBoundedStep.pure s 0).mono (Nat.zero_le _)

/-- Split any `u_val : ℕ` into `(feistelBucket, keyQuotient)`. -/
@[irreducible] def feistelSplitRtProg (d : HashRt × ℕ) : Memory.Prog (ℕ × ℕ) := do
  let hrt := d.1
  let u_val ← pure d.2
  let q ← pure (u_val >>> hrBBits hrt)
  let low ← pure (u_val &&& hrMaskBkt hrt)
  let h ← bktHashRtProg (hrt, q)
  let h_low ← pure (h &&& hrMaskBkt hrt)
  let b ← pure (h_low ^^^ low)
  pure (b, q)

theorem realizes_feistelSplitRt :
    Realizes .exact feistelSplitRtProg
      (WordEncoding.encode (α := HashRt × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s => HashRtEnv w d.1 s)
      (fun _ _ => 0) := by
  realize [realizes_bktHashRt] rewriting [feistelSplitRtProg, pure_bind] cases ⟨hrt, u_val⟩
  obtain ⟨c, U, V, _, n_max, θ, henv, heq, -⟩ := h
  obtain rfl := henv.2.2.1
  have hM_lt := henv.numBuckets_le_n_max.trans_lt (henv.2.2.2.2.1.trans_lt henv.2.2.2.2.2.1)
  rw [heq]
  fits [show hrMaskBkt (mkHashRt c U w n_max (hrBase hrt)) = numBucketsWhp n_max - 1 from rfl]

theorem feistelSplitRtProg_spec {c U V w n_max base u_val : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    let prog := feistelSplitRtProg (mkHashRt c U w n_max base, u_val)
    let q := keyQuotient (bWhp n_max) u_val
    let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u_val
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = (b, q) ∧
    memoryCost prog s ≤ hashEvalCostWhp c ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  simp only [feistelSplitRtProg, pure_bind]
  refine CostBoundedStep.toSpec (C := hashEvalCostWhp c + 0) (hC := le_rfl)
    ((bktHashRtProg_spec henv hseed).bind (.pure s _)) ?_
  simp only [mkHashRt, hrBBits, hrMaskBkt, feistelBucket, keyLow, keyQuotient, numBucketsWhp,
    Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

/-- Reconstruct key `feistelReconstruct (bWhp n_max) (bktHash ...) b q` (`d = ((hrt, b), q)` with
`q < 2 ^ quotBitsWhp U n_max`). -/
@[irreducible] private def feistelReconstructRtProg : (HashRt × ℕ) × ℕ → Memory.Prog ℕ
  | ((hrt, b_in), q_in) => do
    let b ← pure b_in
    let q ← pure q_in
    let h ← bktHashRtProg (hrt, q)
    let h_low ← pure (h &&& hrMaskBkt hrt)
    let b_low ← pure (b &&& hrMaskBkt hrt)
    let low ← pure (h_low ^^^ b_low)
    let hi ← pure (q <<< hrBBits hrt)
    pure (hi + low)

/-- Precondition for subroutines taking a stored quotient `q < 2 ^ quotBitsWhp U n_max`. -/
@[expose] def QuotHashRtEnv (w : ℕ) (hrt : HashRt) (q : ℕ) (s : Memory.State) : Prop :=
  ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max),
    WhpLargeEnv c U V w₀ n_max w (hrBase hrt) ∧
    hrt = mkHashRt c U w₀ n_max (hrBase hrt) ∧
    SeedWhpMemRep (hrBase hrt) c U w₀ n_max θ s.mem ∧
    q < 2 ^ quotBitsWhp U n_max

private theorem realizes_feistelReconstructRt :
    Realizes .exact feistelReconstructRtProg
      (WordEncoding.encode (α := (HashRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((hrt, _), q) s => QuotHashRtEnv w hrt q s)
      (fun _ _ => 0) := by
  unfold feistelReconstructRtProg
  realize [realizes_bktHashRt] cases ⟨⟨hrt, b⟩, q⟩
  all_goals
    obtain ⟨c, U, V, _, n_max, θ, henv, heq, hseed, hq_lt⟩ := h
    obtain rfl := henv.2.2.1
  · exact ⟨c, U, V, w, n_max, θ, henv, heq, hseed⟩
  all_goals
    have hM_lt := henv.numBuckets_le_n_max.trans_lt (henv.2.2.2.2.1.trans_lt henv.2.2.2.2.2.1)
    rw [heq]
    dsimp only [mkHashRt, hrMaskBkt, hrBBits, numBucketsWhp] at hM_lt ⊢
    fits [keyBits_le_w henv.2.2.2.2.2.1, quotBitsWhp_add_bWhp henv.2.2.2.2.1]

private theorem feistelReconstructRtProg_spec {c U V w n_max base b q : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (feistelReconstructRtProg ((mkHashRt c U w n_max base, b), q)) s
      (feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b q)
      (hashEvalCostWhp c) := by
  simp only [feistelReconstructRtProg, pure_bind]
  refine CostBoundedStep.weaken (C := hashEvalCostWhp c + 0) (hC := le_rfl)
    ((bktHashRtProg_spec henv hseed).bind (.pure s _)) ?_
  simp only [mkHashRt, hrMaskBkt, hrBBits, feistelReconstruct, numBucketsWhp, Nat.shiftLeft_eq,
    Nat.and_two_pow_sub_one_eq_mod]

/-- Compute `if h : kv < U then fpReducedKey c U n_max θ.fp ⟨kv, h⟩ else 0` (`d = (hrt, kv)`). -/
@[irreducible] def fpReducedKeyOptRtProg (d : HashRt × ℕ) : Memory.Prog ℕ := do
  let hrt := d.1
  let kv ← pure d.2
  let uLim ← pure (hrULim hrt)
  if kv < uLim then
    let hBaseFp ← pure (hrBase hrt + hrOffFp hrt)
    stage1RedGenProg (hrHpFp hrt, (hBaseFp, kv))
  else
    pure 0

theorem realizes_fpReducedKeyOptRt :
    Realizes .exact fpReducedKeyOptRtProg
      (WordEncoding.encode (α := HashRt × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => HashRtEnv w d.1 s)
      (fun _ _ => 0) := by
  realize [realizesBounded_stage1RedGen.toRealizes]
    rewriting [fpReducedKeyOptRtProg, pure_bind] cases ⟨hrt, kv⟩
  · exact h.eval_obs.2.1
  · exact h.eval_obs.2.2.2.1 kv hc

theorem fpReducedKeyOptRtProg_spec {c U V w n_max base kv : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (_henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    let prog := fpReducedKeyOptRtProg (mkHashRt c U w n_max base, kv)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if h : kv < U then fpReducedKey c U n_max θ.fp ⟨kv, h⟩ else 0) ∧
    memoryCost prog s ≤ 1 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  simp only [fpReducedKeyOptRtProg, pure_bind, mkHashRt, hrULim, hrBase, hrOffFp, hrHpFp]
  split_ifs with hkv
  · exact ⟨clientState_stage1RedGenProg ..,
      clientResult_stage1RedGenProg (w0Whp_pos U) hseed.2.1 ⟨kv, hkv⟩,
      (memoryCost_stage1RedGenProg ..).le, by
        simp only [stage1RedGenProg, pure_bind]
        exact validProg_bind (validProg_read hashRt_segments_le.2.2) (validProg_pure _)⟩
  · exact ⟨rfl, rfl, Nat.zero_le 1, validProg_pure 0⟩

/-- Compute `if hs : salt < sMaxWhp then if hu : kv < U then fpHash θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
else 0` (`d = ((hrt, salt), kv)`). -/
@[irreducible] def fpOfSaltOptRtProg : (HashRt × ℕ) × ℕ → Memory.Prog ℕ
  | ((hrt, salt_in), kv_in) => do
    let salt ← pure salt_in
    let kv ← pure kv_in
    let sMax ← pure (hrSMax hrt)
    if salt < sMax then
      let uLim ← pure (hrULim hrt)
      if kv < uLim then
        let hBaseFp ← pure (hrBase hrt + hrOffFp hrt)
        BitPackedDoubleTabulation.evalGenProg (hrHpFp hrt, ((hBaseFp, salt), kv))
      else
        pure 0
    else
      pure 0

theorem realizes_fpOfSaltOptRt :
    Realizes .exact fpOfSaltOptRtProg
      (WordEncoding.encode (α := (HashRt × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w ((hrt, _), _) s => HashRtEnv w hrt s)
      (fun _ _ => 0) := by
  unfold fpOfSaltOptRtProg
  realize [BitPackedDoubleTabulation.realizesBounded_evalGen.toRealizes] cases ⟨⟨hrt, salt⟩, kv⟩
  · exact h.eval_obs.2.1
  · exact h.eval_obs.2.2.2.2 salt ‹_› kv hc

theorem fpOfSaltOptRtProg_spec {c U V w n_max base salt kv : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    let prog := fpOfSaltOptRtProg ((mkHashRt c U w n_max base, salt), kv)
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if hs : salt < sMaxWhp c n_max then
        if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
       else 0) ∧
    memoryCost prog s ≤ hashEvalCostWhp c ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  simp only [fpOfSaltOptRtProg, pure_bind, mkHashRt, hrSMax, hrULim, hrBase, hrOffFp, hrHpFp]
  split_ifs with hs hu
  · exact (evalGenProg_spec henv.2.1 (w0Whp_pos U)
      (sMaxWhp_le_pow_bChar henv.2.2.2.1) hashRt_segments_le.2.1 hseed.2 ⟨salt, hs⟩ ⟨kv, hu⟩).toSpec
      rfl le_rfl
  all_goals exact ⟨rfl, rfl, Nat.zero_le _, validProg_pure 0⟩

private theorem QuotHashRtEnv.after_reconstruct {w b q : ℕ} {hrt : HashRt} {s : Memory.State}
    (h : QuotHashRtEnv w hrt q s) :
    HashRtEnv w hrt ((Memory.spec 0).clientState s (feistelReconstructRtProg ((hrt, b), q))) := by
  obtain ⟨c, U, V, _, n_max, θ, henv, heq, hseed, _⟩ := h
  obtain rfl := henv.2.2.1
  rw [heq, (feistelReconstructRtProg_spec henv hseed).clientState_eq]
  exact ⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩

/-- Composite `rKey` from `(b, q)` (`d = ((hrt, b), q)` with `q < 2 ^ quotBitsWhp U n_max`),
matching `FastState.rKeyAt` when `q = fs.quotArr (fs.physSlot n_max b loc)`. -/
@[irreducible] def rKeyOfQuotRtProg : (HashRt × ℕ) × ℕ → Memory.Prog ℕ
  | ((hrt, b), q) => do
    let kv ← feistelReconstructRtProg ((hrt, b), q)
    fpReducedKeyOptRtProg (hrt, kv)

theorem realizes_rKeyOfQuotRt :
    Realizes .exact rKeyOfQuotRtProg
      (WordEncoding.encode (α := (HashRt × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w ((hrt, _), q) s => QuotHashRtEnv w hrt q s) (fun _ _ => 0) := by
  unfold rKeyOfQuotRtProg
  realize [realizes_feistelReconstructRt, realizes_fpReducedKeyOptRt] cases ⟨⟨hrt, b⟩, q⟩
  exact h.after_reconstruct

theorem rKeyOfQuotRtProg_spec {c U V w n_max base b q : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    let prog := rKeyOfQuotRtProg ((mkHashRt c U w n_max base, b), q)
    let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b q
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if h : kv < U then fpReducedKey c U n_max θ.fp ⟨kv, h⟩ else 0) ∧
    memoryCost prog s ≤ hashEvalCostWhp c + 1 ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  unfold rKeyOfQuotRtProg
  let ⟨h1, h2, h3, h4⟩ := fpReducedKeyOptRtProg_spec henv hseed (s := s)
    (kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b q)
  exact ((feistelReconstructRtProg_spec henv hseed).bind ⟨h1, h2, h3, h4⟩).toSpec rfl

/-- Composite salted fingerprint from `(((hrt, salt), b), q)` (`q < 2 ^ quotBitsWhp U n_max`),
matching `FastState.fpAt` when `q = fs.quotArr (fs.physSlot n_max b loc)`. -/
@[irreducible] def fpOfQuotRtProg : ((HashRt × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((hrt, salt), b), q) => do
    let kv ← feistelReconstructRtProg ((hrt, b), q)
    fpOfSaltOptRtProg ((hrt, salt), kv)

theorem realizes_fpOfQuotRt :
    Realizes .exact fpOfQuotRtProg
      (WordEncoding.encode (α := ((HashRt × ℕ) × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (((hrt, _), _), q) s => QuotHashRtEnv w hrt q s) (fun _ _ => 0) := by
  unfold fpOfQuotRtProg
  realize [realizes_feistelReconstructRt, realizes_fpOfSaltOptRt] cases ⟨⟨⟨hrt, salt⟩, b⟩, q⟩
  exact h.after_reconstruct

theorem fpOfQuotRtProg_spec {c U V w n_max base salt b q : ℕ} {θ : SeedWhp c U n_max}
    {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    let prog := fpOfQuotRtProg (((mkHashRt c U w n_max base, salt), b), q)
    let kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b q
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog =
      (if hs : salt < sMaxWhp c n_max then
        if hu : kv < U then fpHash c U n_max θ.fp ⟨salt, hs⟩ ⟨kv, hu⟩ else 0
       else 0) ∧
    memoryCost prog s ≤ 2 * hashEvalCostWhp c ∧
    ValidProg w (base + largeSpaceWhp c U V w n_max) s prog := by
  unfold fpOfQuotRtProg
  let ⟨h1, h2, h3, h4⟩ := fpOfSaltOptRtProg_spec henv hseed (s := s) (salt := salt)
    (kv := feistelReconstruct (bWhp n_max) (bktHash c U n_max θ.bkt) b q)
  exact ((feistelReconstructRtProg_spec henv hseed).bind ⟨h1, h2, h3, h4⟩).toSpec rfl

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
