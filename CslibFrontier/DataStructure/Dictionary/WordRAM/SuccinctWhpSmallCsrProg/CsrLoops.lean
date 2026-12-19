/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.ForRangeFold
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg.Common
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Internal CSR Fallback Runtime Bundle and Loop `Memory.Prog` Subroutines

This internal support module provides the 10-word `CsrRt` runtime bundle, segment layout bounds,
packed `(quot, val)` array helpers, and the three certified `forRangeFoldProg` loops shared by
`CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg.CsrStep`:

1. `csrScanBodyProg` / `csrScanLoop_spec`: scans a bucket interval `[lo, lo + m)` for a matching
   quotient (`csrScanRange`).
2. `csrShiftBodyProg` / `csrShiftLoop_spec`: shifts packed `(quot, val)` slots up (`csrShiftUp`)
   or down (`csrShiftDown`).
3. `csrAdjustBodyProg` / `csrAdjustLoop_spec`: increments or decrements bucket start pointers above
   bucket `b` (`csrAdjustStarts`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.CsrInternal.CsrRt`, `mkCsrRt`,
  `mkCsrRtGenProg`: compact 10-word runtime parameter bundle for CSR operations.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.CsrInternal.csrScanBodyProg`,
  `csrShiftBodyProg`, `csrAdjustBodyProg`: certified loop-body programs for CSR fallback steps.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.CsrInternal.csrScanLoop_spec`,
  `csrShiftLoop_spec`, `csrAdjustLoop_spec`: exact memory refinement, validity, and framing
  specifications for the three CSR fallback loops.

## Implementation notes

`CsrRt` and the three loop environments (`CsrScanEnv`, `CsrShiftEnv`, `CsrAdjustEnv`) use
`word_enc_structure` so `realize` handles all field projections directly without positional tuple
chains. All loop postconditions are packaged as `Prop`-valued structures with named fields.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.CsrInternal

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

attribute [local irreducible] ValidProg
attribute [local valid_prog] validProg_pure validProg_bind validProg_ite
attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-! ## Section 1: Compact 10-Word CSR Runtime Bundle (`CsrRt`) -/

/-- Compact 10-word runtime parameter bundle for CSR fallback operations. -/
structure CsrRt where
  /-- Base word address of the dictionary region. -/
  base : ℕ
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Dictionary capacity `n_max`. -/
  nMax : ℕ
  /-- Bucket count `numBucketsWhp n_max`. -/
  numBuckets : ℕ
  /-- Global pointer bit width `globalPtrBits n_max`. -/
  gBits : ℕ
  /-- Quotient bit width `quotBitsWhp U n_max`. -/
  quotBits : ℕ
  /-- Value bit width `valBits V`. -/
  valBits : ℕ
  /-- Offset `offFbStart` of the packed bucket-start array. -/
  offFb : ℕ
  /-- Offset `offQuotWhp` of the packed quotient array. -/
  offQuot : ℕ
  /-- Offset `offValWhp` of the packed value array. -/
  offVal : ℕ

/-- Faithful 10-word encoding of `CsrRt`. -/
word_enc_structure encCsrRt : CsrRt where
  base : wordWords, w : wordWords, nMax : wordWords, numBuckets : wordWords,
  gBits : wordWords, quotBits : wordWords, valBits : wordWords, offFb : wordWords,
  offQuot : wordWords, offVal : wordWords

instance : WordEncoding CsrRt := ⟨10, encCsrRt⟩

/-- Pure constructor for `CsrRt`. -/
@[expose] def mkCsrRt (c U V w n_max base : ℕ) : CsrRt where
  base := base
  w := w
  nMax := n_max
  numBuckets := numBucketsWhp n_max
  gBits := globalPtrBits n_max
  quotBits := quotBitsWhp U n_max
  valBits := valBits V
  offFb := offFbStart c U V w n_max
  offQuot := offQuotWhp c w n_max
  offVal := offValWhp c U w n_max

/-- Parameter-free large-regime `CsrRt` envelope. -/
@[expose] def CsrRtEnvGen (w : ℕ) (crt : CsrRt) : Prop :=
  ∃ c U V w₀ n_max base,
    WhpLargeEnv c U V w₀ n_max w base ∧
    crt = mkCsrRt c U V w₀ n_max base

/-- Extract `CsrRt` from `(cp, base)` in 0 memory operations. -/
@[irreducible] def mkCsrRtGenProg : WhpCoreParams × ℕ → Memory.Prog CsrRt
  | (cp, base_in) => do
    let base ← pure base_in
    pure ⟨base, wpW cp, wpNMax cp, wpM cp, wpGlobalPtrBits cp, wpQuotBits cp,
      wpValBits cp, wpOffFbStart cp, wpOffQuot cp, wpOffVal cp⟩

/-- `Realizes .exact` certificate for `mkCsrRtGenProg`. -/
theorem realizes_mkCsrRtGen :
    Realizes .exact mkCsrRtGenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := CsrRt))
      (fun _ _ _ => True)
      (fun _ _ => 0) := by
  unfold mkCsrRtGenProg
  realize

/-- Exact zero-cost specification of `mkCsrRtGenProg` in the large regime. -/
theorem mkCsrRtGenProg_spec {c U V w n_max base : ℕ} (hth : whpThreshold c ≤ n_max)
    (s : Memory.State) :
    CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (mkCsrRtGenProg (mkWhpCoreParams c U V w n_max, base)) s
      (mkCsrRt c U V w n_max base) 0 := by
  unfold mkCsrRtGenProg mkCsrRt
  dsimp only
  rw [pure_bind, wp_large_w hth, wp_large_nMax hth, wp_large_M hth, wp_large_globalPtrBits hth,
    wp_large_quotBits hth, wp_large_valBits hth, wp_large_offFbStart hth, wp_large_offQuot hth,
    wp_large_offVal hth]
  exact .pure s _

/-! ## Section 2: Segment Layout Bounds and `(quot, val)` Packed Helpers -/

section CsrSafety

/-- Layout bounds and pairwise disjointness of the CSR segments (`offQuotWhp`, `offValWhp`,
and `offFbStart`) inside `largeSpaceWhp`. -/
structure CsrSegBounds (c U V w n_max : ℕ) : Prop where
  /-- Packed quotient array fits inside `largeSpaceWhp`. -/
  quot_le : offQuotWhp c w n_max + packedWords n_max (quotBitsWhp U n_max) w ≤
    largeSpaceWhp c U V w n_max
  /-- Packed value array fits inside `largeSpaceWhp`. -/
  val_le : offValWhp c U w n_max + packedWords n_max (valBits V) w ≤
    largeSpaceWhp c U V w n_max
  /-- Packed bucket-start array fits inside `largeSpaceWhp`. -/
  fbStart_le : offFbStart c U V w n_max +
      packedWords (numBucketsWhp n_max + 1) (globalPtrBits n_max) w ≤
    largeSpaceWhp c U V w n_max
  /-- Hash-table segments lie strictly before `offQuotWhp`. -/
  hash_le_quot : offHashBkt + bktHashWords c w n_max + fpHashWords c w n_max ≤
    offQuotWhp c w n_max
  /-- Header region `[0, 32)` lies before `offQuotWhp`. -/
  hdr_le_quot : 32 ≤ offQuotWhp c w n_max
  /-- Packed quotient array precedes `offValWhp`. -/
  quot_le_val : offQuotWhp c w n_max + packedWords n_max (quotBitsWhp U n_max) w ≤
    offValWhp c U w n_max
  /-- Packed value array precedes `offFbStart`. -/
  val_le_fbStart : offValWhp c U w n_max + packedWords n_max (valBits V) w ≤
    offFbStart c U V w n_max

/-- Segment bounds and disjointness for CSR arrays inside `largeSpaceWhp`. -/
theorem csrSegBounds (c U V w n_max : ℕ) : CsrSegBounds c U V w n_max := by
  obtain ⟨hq, hv, _, _, _, hfb, _⟩ := WhpLargeEnv.seg_end_le c U V w n_max
  have hch := largeOffsetChain c U V w n_max
  exact ⟨hq, hv, hfb, by omega, by omega, by omega, by omega⟩

variable {c U V w n_max base : ℕ}

/-- Base-shifted upper bound for the packed quotient array. -/
theorem CsrSegBounds.base_quot_le (h : CsrSegBounds c U V w n_max) (base : ℕ) :
    base + offQuotWhp c w n_max + packedWords n_max (quotBitsWhp U n_max) w ≤
      base + largeSpaceWhp c U V w n_max := by
  have := h.quot_le
  omega

/-- Base-shifted upper bound for the packed value array. -/
theorem CsrSegBounds.base_val_le (h : CsrSegBounds c U V w n_max) (base : ℕ) :
    base + offValWhp c U w n_max + packedWords n_max (valBits V) w ≤
      base + largeSpaceWhp c U V w n_max := by
  have := h.val_le
  omega

/-- Base-shifted upper bound for the packed bucket-start array. -/
theorem CsrSegBounds.base_fbStart_le (h : CsrSegBounds c U V w n_max) (base : ℕ) :
    base + offFbStart c U V w n_max +
      packedWords (numBucketsWhp n_max + 1) (globalPtrBits n_max) w ≤
      base + largeSpaceWhp c U V w n_max := by
  have := h.fbStart_le
  omega

/-- In the large regime, the bucket count is strictly smaller than `n_max`. -/
theorem numBuckets_lt_n_max (henv : WhpLargeEnv c U V w n_max w base) :
    numBucketsWhp n_max < n_max := by
  obtain ⟨_, _, _, hth, _, _, _, _⟩ := henv
  have h16 := sixteen_mul_numBuckets_le_n_max hth
  have hM := (large_bounds_lt_n_max hth).1
  omega

/-- Memory representation of the CSR quotient and value arrays on slots `0 .. n_max - 1`. -/
structure CsrQVRep (base c U V w n_max : ℕ) (q v mem : ℕ → ℕ) : Prop where
  /-- Packed quotient array matches `q` on `0 .. n_max - 1`. -/
  quot_eq : ∀ i < n_max,
    readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w mem i = q i
  /-- Packed value array matches `v` on `0 .. n_max - 1`. -/
  val_eq : ∀ i < n_max,
    readPacked (base + offValWhp c U w n_max) (valBits V) w mem i = v i

/-- Extract `CsrQVRep` from a full `CsrMemRep`. -/
theorem CsrQVRep.of_csrMemRep {csr : CsrState} {mem : ℕ → ℕ}
    (hrep : CsrMemRep base c U V w n_max csr mem) :
    CsrQVRep base c U V w n_max csr.qArr csr.vArr mem := by
  obtain ⟨_, _, hqv⟩ := hrep
  exact ⟨fun i hi => (hqv i hi).1, fun i hi => (hqv i hi).2⟩

/-- Convert `CsrQVRep` to the pairwise conjunction form used by `CsrMemRep`. -/
theorem CsrQVRep.to_pairs {q v mem : ℕ → ℕ} (hqv : CsrQVRep base c U V w n_max q v mem) :
    ∀ i < n_max,
      readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w mem i = q i ∧
      readPacked (base + offValWhp c U w n_max) (valBits V) w mem i = v i :=
  fun i hi => ⟨hqv.quot_eq i hi, hqv.val_eq i hi⟩

/-- Memory after writing `x` and `y` at slot `pos` of the CSR quotient and value arrays. -/
@[expose] def csrQVWrite (base c U V w n_max : ℕ) (mem : ℕ → ℕ) (pos x y : ℕ) : ℕ → ℕ :=
  writePacked (base + offValWhp c U w n_max) (valBits V) w
    (writePacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w mem pos x) pos y

/-- `csrQVWrite` updates both the quotient and value arrays at `pos`. -/
theorem csrQVWrite_rep {pos x y : ℕ} {q v mem : ℕ → ℕ} (hw : 0 < w)
    (hqv : CsrQVRep base c U V w n_max q v mem)
    (hpos : pos < n_max) (hx : x < 2 ^ quotBitsWhp U n_max) (hy : y < 2 ^ valBits V) :
    CsrQVRep base c U V w n_max (Function.update q pos x) (Function.update v pos y)
      (csrQVWrite base c U V w n_max mem pos x y) := by
  have hseg := csrSegBounds c U V w n_max
  have hqv_le := hseg.quot_le_val
  unfold csrQVWrite
  refine ⟨fun i hi => ?_, fun i hi => readPacked_writePacked_update hw hy ?_⟩
  · rw [readPacked_writePacked_disjoint hw hi hpos (by omega)]
    exact readPacked_writePacked_update hw hx (hqv.quot_eq i hi)
  · rw [readPacked_writePacked_disjoint hw hi hpos (by omega)]
    exact hqv.val_eq i hi

/-- `csrQVWrite` leaves memory outside `[base + offQuotWhp, base + offPermAct)` unchanged. -/
theorem csrQVWrite_outside {pos x y a : ℕ} {mem : ℕ → ℕ} (hw : 0 < w) (hpos : pos < n_max)
    (ha : a < base + offQuotWhp c w n_max ∨ base + offPermAct c U V w n_max ≤ a) :
    csrQVWrite base c U V w n_max mem pos x y a = mem a := by
  have hseg := csrSegBounds c U V w n_max
  have hqv_le := hseg.quot_le_val
  have hpa : offPermAct c U V w n_max =
      offValWhp c U w n_max + packedWords n_max (valBits V) w := rfl
  unfold csrQVWrite
  rw [writePacked_outside hw _ hpos _ (by omega), writePacked_outside hw _ hpos _ (by omega)]

/-- The CSR quotient and value arrays depend only on memory below `offFbStart`. -/
theorem csr_qv_congr {q v mem mem' : ℕ → ℕ} (hw : 0 < w)
    (hqv : CsrQVRep base c U V w n_max q v mem)
    (hmem : ∀ a, a < base + offFbStart c U V w n_max → mem' a = mem a) :
    CsrQVRep base c U V w n_max q v mem' := by
  have hseg := csrSegBounds c U V w n_max
  have hqv_le := hseg.quot_le_val
  have hvf_le := hseg.val_le_fbStart
  exact ⟨fun i hi =>
      (readPacked_congr hw (hidx := hi) fun a ⟨_, ha⟩ => hmem a (by omega)).trans
        (hqv.quot_eq i hi),
    fun i hi =>
      (readPacked_congr hw (hidx := hi) fun a ⟨_, ha⟩ => hmem a (by omega)).trans
        (hqv.val_eq i hi)⟩

end CsrSafety

/-! ## Section 3: Loop 1 — `csrScanRange` -/

/-- Loop-invariant environment for `csrScanBodyProg`. -/
structure CsrScanEnv where
  /-- CSR runtime layout parameters. -/
  rt : CsrRt
  /-- Starting slot index of the bucket interval. -/
  lo : ℕ
  /-- Target key quotient to match. -/
  qVal : ℕ

/-- Faithful 12-word encoding of `CsrScanEnv`. -/
word_enc_structure encCsrScanEnv : CsrScanEnv where
  rt : encCsrRt, lo : wordWords, qVal : wordWords

instance : WordEncoding CsrScanEnv := ⟨12, encCsrScanEnv⟩

/-- Single step of `csrScanRange`. -/
@[irreducible] def csrScanBodyProg : (CsrScanEnv × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, k_in), f1_in) => do
    let crt := env.rt
    let lo ← pure env.lo
    let q_val ← pure env.qVal
    let k ← pure k_in
    let f1 ← pure f1_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let pos ← pure (lo + k)
    let qk ← readPackedGenProg (((crt.base, crt.offQuot), (crt.quotBits, crt.w)), pos)
    if f1 = zero_v then
      if qk = q_val then
        pure (pos + one_v)
      else
        pure zero_v
    else
      pure f1

/-- Precondition invariant for a single step of `csrScanBodyProg`. -/
structure CsrScanBodyInv (w : ℕ) (env : CsrScanEnv) (k f1 : ℕ) : Prop where
  /-- Runtime parameters match a valid large-regime environment. -/
  envValid : CsrRtEnvGen w env.rt
  /-- Probed slot `lo + k` lies within `[0, n_max)`. -/
  pos_lt : env.lo + k < env.rt.nMax
  /-- Accumulated 1-based match witness is at most `n_max`. -/
  found_le : f1 ≤ env.rt.nMax

/-- Precondition for `csrScanBodyProg`. -/
@[expose] def CsrScanBodyPre (w : ℕ) : (CsrScanEnv × ℕ) × ℕ → Memory.State → Prop
  | ((env, k), f1), _ => CsrScanBodyInv w env k f1

/-- Each step of `csrScanBodyProg` issues at least one memory operation. -/
theorem memoryCost_csrScanBodyProg_pos (d : (CsrScanEnv × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (csrScanBodyProg d) s := by
  rcases d with ⟨⟨⟨crt, lo, q_val⟩, k⟩, f1⟩
  prog_cost [csrScanBodyProg, memoryCost_readPackedGen, ite_self]

/-- `Realizes .exact` certificate for `csrScanBodyProg`. -/
theorem realizes_csrScanBody :
    Realizes .exact csrScanBodyProg WordEncoding.encode WordEncoding.encode
      CsrScanBodyPre (fun _ _ => 0) := by
  unfold csrScanBodyProg
  realize [realizes_readPackedGen]
  all_goals (
    rcases d with ⟨⟨⟨crt, lo, q_val⟩, k⟩, f1⟩
    clear hwords hmem
    obtain ⟨⟨c, U, V, w₀, n_max, base, henv, rfl⟩, hpos_lt, hf1_le⟩ := h
    have ⟨_, hw, hw_eq, _, hnU, hU, _, _⟩ := henv
    subst hw_eq
    have hn_lt : n_max < 2 ^ w := hnU.trans_lt hU
    dsimp only [mkCsrRt] at *
    first
    | exact Nat.one_lt_two_pow hw.ne'
    | exact (by omega : lo + k < n_max).trans hn_lt
    | exact (by omega : lo + k + 1 ≤ n_max).trans_lt hn_lt
    | exact henv.quot_safe hpos_lt
  )

/-- Nonzero output of `csrScanRange` decodes to a slot index in `[lo, lo + len)`. -/
theorem csrScanRange_lt_of_ne_zero {qArr : ℕ → ℕ} {lo q_val : ℕ} :
    ∀ len, csrScanRange qArr lo q_val len ≠ 0 →
      lo ≤ csrScanRange qArr lo q_val len - 1 ∧
      csrScanRange qArr lo q_val len - 1 < lo + len := by
  intro len
  induction len with
  | zero =>
    intro h
    exact absurd rfl h
  | succ len ih =>
    intro hne
    dsimp only [csrScanRange] at hne ⊢
    set prev := csrScanRange qArr lo q_val len
    by_cases hp : prev != 0
    · have hp_ne : prev ≠ 0 := by simpa using hp
      simp only [hp, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih hp_ne
      exact ⟨h1, by omega⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      by_cases hq : qArr (lo + len) == q_val
      · simp only [hq, ↓reduceIte]
        exact ⟨by omega, by omega⟩
      · simp [hq] at hne

/-- `csrScanRange` depends only on the quotient array values on `[lo, lo + len)`. -/
theorem csrScanRange_congr {q1 q2 : ℕ → ℕ} {lo q_val : ℕ} :
    ∀ len, (∀ k < len, q1 (lo + k) = q2 (lo + k)) →
      csrScanRange q1 lo q_val len = csrScanRange q2 lo q_val len := by
  intro len
  induction len with
  | zero =>
    intro _
    rfl
  | succ len ih =>
    intro h
    dsimp only [csrScanRange]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h len (Nat.lt_succ_self len)]

/-- Postcondition for the `csrScanBodyProg` range-fold loop. -/
structure CsrScanLoopSpec (c U V w n_max base lo q_val m : ℕ) (s : Memory.State) : Prop where
  /-- Loop-safety precondition holds for every iteration. -/
  safe : forRangeFoldSafe csrScanBodyProg CsrScanBodyPre w
    ⟨mkCsrRt c U V w n_max base, lo, q_val⟩ m 0 s
  /-- Memory state is unchanged (read-only scan). -/
  state_eq : (Memory.spec 0).clientState s
    (forRangeFoldProg csrScanBodyProg ⟨mkCsrRt c U V w n_max base, lo, q_val⟩ m 0) = s
  /-- Returned 1-based match witness is at most `n_max`. -/
  result_le : (Memory.spec 0).clientResult s
    (forRangeFoldProg csrScanBodyProg ⟨mkCsrRt c U V w n_max base, lo, q_val⟩ m 0) ≤ n_max
  /-- All reads stay valid below `base + largeSpaceWhp c U V w n_max`. -/
  validProg : ValidProg w (base + largeSpaceWhp c U V w n_max) s
    (forRangeFoldProg csrScanBodyProg ⟨mkCsrRt c U V w n_max base, lo, q_val⟩ m 0)
  /-- Result matches `csrScanRange` on the packed quotient array in `s.mem`. -/
  result_eq : (Memory.spec 0).clientResult s
    (forRangeFoldProg csrScanBodyProg ⟨mkCsrRt c U V w n_max base, lo, q_val⟩ m 0) =
      csrScanRange (fun i => readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w
        s.mem i) lo q_val m

/-- Exact read-only specification of the CSR bucket-range scan loop. -/
theorem csrScanLoop_spec {c U V w n_max base lo q_val : ℕ}
    (henv : WhpLargeEnv c U V w n_max w base) (s : Memory.State) (m : ℕ)
    (hm : lo + m ≤ n_max) :
    CsrScanLoopSpec c U V w n_max base lo q_val m s := by
  have ⟨_, hw, _, _, _, _, _, _⟩ := henv
  have hseg := csrSegBounds c U V w n_max
  set crt := mkCsrRt c U V w n_max base
  set qMem : ℕ → ℕ :=
    fun i => readPacked (base + offQuotWhp c w n_max) (quotBitsWhp U n_max) w s.mem i
  have hle_n : ∀ k ≤ m, csrScanRange qMem lo q_val k ≤ n_max := fun k hk => by
    by_cases h0 : csrScanRange qMem lo q_val k = 0
    · omega
    · have := (csrScanRange_lt_of_ne_zero _ h0).2
      omega
  have hread_st : ∀ x t,
      (Memory.spec 0).clientState t (readPackedGenProg x) = t := fun _ _ => rfl
  obtain ⟨hsafe, hvp, hst, hres⟩ := validProg_forRangeFold_readOnly (body := csrScanBodyProg)
    (safe := CsrScanBodyPre) (w := w) (F := base + largeSpaceWhp c U V w n_max)
    (env := ⟨crt, lo, q_val⟩) (n := m) (s := s) (csrScanRange qMem lo q_val) fun k hk => by
    have hpos : lo + k < n_max := by omega
    refine ⟨⟨⟨c, U, V, w, n_max, base, henv, rfl⟩, hpos, hle_n k hk.le⟩, ?_, ?_, ?_⟩
    · unfold csrScanBodyProg
      simp only [pure_bind]
      valid_prog [validProg_readPacked hw hpos (hseg.base_quot_le base)]
    · unfold csrScanBodyProg
      simp only [pure_bind, StateTransitionSpec.clientState_bind, hread_st]
      split_ifs <;> rfl
    · unfold csrScanBodyProg
      simp only [pure_bind, clientResult_bind, hread_st]
      have hrp : (Memory.spec 0).clientResult s
          (readPackedGenProg (((crt.base, crt.offQuot), (crt.quotBits, crt.w)), lo + k)) =
          qMem (lo + k) := clientResult_readPackedProg _ _ _ _ _ _
      rw [hrp]
      by_cases hf0 : csrScanRange qMem lo q_val k = 0
      · by_cases hq : qMem (lo + k) = q_val <;> simp [csrScanRange, hf0, hq]
      · simp [csrScanRange, hf0]
  exact ⟨hsafe, hst, hres ▸ hle_n m le_rfl, hvp, hres⟩

/-! ## Section 4: Loop 2 — `csrShiftDown` / `csrShiftUp` -/

/-- Loop-invariant environment for `csrShiftBodyProg` (`upTag = 0` for `csrShiftDown`,
`upTag = 1` for `csrShiftUp`). -/
structure CsrShiftEnv where
  /-- CSR runtime layout parameters. -/
  rt : CsrRt
  /-- Anchor slot (`i₀` for shift-down, `N` for shift-up). -/
  anchor : ℕ
  /-- Direction tag (`0` = shift down, `1` = shift up). -/
  upTag : ℕ

/-- Faithful 12-word encoding of `CsrShiftEnv`. -/
word_enc_structure encCsrShiftEnv : CsrShiftEnv where
  rt : encCsrRt, anchor : wordWords, upTag : wordWords

instance : WordEncoding CsrShiftEnv := ⟨12, encCsrShiftEnv⟩

/-- Single step of `csrShiftDown` (`upTag = 0`, `anchor = i₀`) or `csrShiftUp`
(`upTag = 1`, `anchor = N`). -/
@[irreducible] def csrShiftBodyProg : (CsrShiftEnv × ℕ) × Unit → Memory.Prog Unit
  | ((env, k_in), ()) => do
    let crt := env.rt
    let anchor ← pure env.anchor
    let upTag ← pure env.upTag
    let k ← pure k_in
    let one_v ← pure 1
    let dst_src ←
      if upTag = one_v then
        let dst ← pure (anchor - k)
        let src ← pure (dst - one_v)
        pure (dst, src)
      else
        let dst ← pure (anchor + k)
        let src ← pure (dst + one_v)
        pure (dst, src)
    let dst ← pure dst_src.1
    let src ← pure dst_src.2
    let qv ← readPackedGenProg (((crt.base, crt.offQuot), (crt.quotBits, crt.w)), src)
    let vv ← readPackedGenProg (((crt.base, crt.offVal), (crt.valBits, crt.w)), src)
    writePackedGenProg ((((crt.base, crt.offQuot), (crt.quotBits, crt.w)), dst), qv)
    writePackedGenProg ((((crt.base, crt.offVal), (crt.valBits, crt.w)), dst), vv)

/-- Precondition invariant for a single step of `csrShiftBodyProg`. -/
structure CsrShiftBodyInv (w : ℕ) (env : CsrShiftEnv) (k : ℕ) : Prop where
  /-- Runtime parameters match a valid large-regime environment. -/
  envValid : CsrRtEnvGen w env.rt
  /-- In-bounds slot indices for shift-up (`upTag = 1`) or shift-down (`upTag ≠ 1`). -/
  dirBound : if env.upTag = 1 then k < env.anchor ∧ env.anchor < env.rt.nMax
    else env.anchor + k + 1 < env.rt.nMax

/-- Precondition for `csrShiftBodyProg`. -/
@[expose] def CsrShiftBodyPre (w : ℕ) : (CsrShiftEnv × ℕ) × Unit → Memory.State → Prop
  | ((env, k), ()), _ => CsrShiftBodyInv w env k

/-- Each step of `csrShiftBodyProg` issues at least one memory operation. -/
theorem memoryCost_csrShiftBodyProg_pos (d : (CsrShiftEnv × ℕ) × Unit) (s : Memory.State) :
    1 ≤ memoryCost (csrShiftBodyProg d) s := by
  rcases d with ⟨⟨⟨crt, anchor, upTag⟩, k⟩, ⟨⟩⟩
  prog_cost [csrShiftBodyProg, memoryCost_readPackedGen]

/-- `Realizes .exact` certificate for `csrShiftBodyProg`. -/
theorem realizes_csrShiftBody :
    Realizes .exact csrShiftBodyProg WordEncoding.encode WordEncoding.encode
      CsrShiftBodyPre (fun _ _ => 0) := by
  unfold csrShiftBodyProg
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨⟨crt, anchor, upTag⟩, k⟩, ⟨⟩⟩
    clear hwords hmem
    obtain ⟨⟨c, U, V, w₀, n_max, base, henv, rfl⟩, hdir⟩ := h
    have ⟨_, hw, hw_eq, _, hnU, hU, _, _⟩ := henv
    subst hw_eq
    have hn_lt : n_max < 2 ^ w := hnU.trans_lt hU
    dsimp only [mkCsrRt] at *
    first
    | exact Nat.one_lt_two_pow hw.ne'
    | (split_ifs at hdir
       first
       | omega
       | exact (by omega : anchor + k < n_max).trans hn_lt
       | exact hdir.trans hn_lt
       | exact henv.quot_safe (by omega)
       | exact henv.val_safe (by omega))
  )

/-- Postcondition for the `csrShiftBodyProg` range-fold loop. -/
structure CsrShiftLoopSpec (c U V w n_max base anchor : ℕ) (up : Bool) (m : ℕ)
    (q₀ v₀ : ℕ → ℕ) (s : Memory.State) : Prop where
  /-- Allocation frontier is unchanged. -/
  frontier_eq : ((Memory.spec 0).clientState s
    (forRangeFoldProg csrShiftBodyProg
      ⟨mkCsrRt c U V w n_max base, anchor, if up then 1 else 0⟩ m ())).frontier = s.frontier
  /-- All accesses stay valid below `base + largeSpaceWhp c U V w n_max`. -/
  validProg : ValidProg w (base + largeSpaceWhp c U V w n_max) s
    (forRangeFoldProg csrShiftBodyProg
      ⟨mkCsrRt c U V w n_max base, anchor, if up then 1 else 0⟩ m ())
  /-- Final memory represents the shifted `(q₀, v₀)` arrays. -/
  qvRep : CsrQVRep base c U V w n_max
    ((if up then csrShiftUp anchor else csrShiftDown anchor) m (q₀, v₀)).1
    ((if up then csrShiftUp anchor else csrShiftDown anchor) m (q₀, v₀)).2
    ((Memory.spec 0).clientState s
      (forRangeFoldProg csrShiftBodyProg
        ⟨mkCsrRt c U V w n_max base, anchor, if up then 1 else 0⟩ m ())).mem
  /-- Memory outside `[base + offQuotWhp, base + offPermAct)` is unchanged. -/
  frame : ∀ a, (a < base + offQuotWhp c w n_max ∨ base + offPermAct c U V w n_max ≤ a) →
    ((Memory.spec 0).clientState s
      (forRangeFoldProg csrShiftBodyProg
        ⟨mkCsrRt c U V w n_max base, anchor, if up then 1 else 0⟩ m ())).mem a = s.mem a

/-- Exact specification of the CSR `(quot, val)` shift loop (`csrShiftUp` / `csrShiftDown`). -/
theorem csrShiftLoop_spec {c U V w n_max base anchor : ℕ} {up : Bool}
    (henv : WhpLargeEnv c U V w n_max w base) (m : ℕ) (q₀ v₀ : ℕ → ℕ) (s : Memory.State)
    (hup_le : 0 < m → up = true → m ≤ anchor)
    (hup_lt : 0 < m → up = true → anchor < n_max)
    (hdown_lt : 0 < m → up = false → anchor + m < n_max)
    (hqv : CsrQVRep base c U V w n_max q₀ v₀ s.mem) :
    CsrShiftLoopSpec c U V w n_max base anchor up m q₀ v₀ s := by
  obtain ⟨_, hw, _, _, _, hU, hV, _⟩ := henv
  have hseg := csrSegBounds c U V w n_max
  have hqk_w : quotBitsWhp U n_max ≤ w := (Nat.sub_le _ _).trans (keyBits_le_w hU)
  have hvb := valBits_le_w hV
  set crt := mkCsrRt c U V w n_max base
  set upTag := if up then 1 else 0
  set shift := if up then csrShiftUp anchor else csrShiftDown anchor
  let inv (j : ℕ) (_ : Unit) (t : Memory.State) : Prop :=
    t.frontier = s.frontier ∧
    CsrQVRep base c U V w n_max (shift j (q₀, v₀)).1 (shift j (q₀, v₀)).2 t.mem ∧
    (∀ x, (x < base + offQuotWhp c w n_max ∨ base + offPermAct c U V w n_max ≤ x) →
      t.mem x = s.mem x)
  have h0 : inv 0 () s := ⟨rfl, by cases up <;> exact hqv, fun _ _ => rfl⟩
  -- Each iteration copies one `(quot, val)` entry from `src` to `dst`.
  obtain ⟨-, hvp, hfr, hqv', hout⟩ := validProg_forRangeFold_of_inv (w := w)
    (safe := fun _ _ _ => True) (F := base + largeSpaceWhp c U V w n_max)
    (body := csrShiftBodyProg) (env := ⟨crt, anchor, upTag⟩) (n := m) (init := ()) (s := s)
    inv h0 fun j hj a t hi => by
      rcases a with ⟨⟩
      rcases hi with ⟨hfr, hqv_t, hout⟩
      set dst := if up then anchor - j else anchor + j
      set src := if up then dst - 1 else dst + 1
      have hdst : dst < n_max := by
        cases up <;> simp only [dst, Bool.false_eq_true, ↓reduceIte]
        · have := hdown_lt (by omega) rfl
          omega
        · have := hup_lt (by omega) rfl
          omega
      have hsrc : src < n_max := by
        cases up <;> simp only [src, dst, Bool.false_eq_true, ↓reduceIte]
        · have := hdown_lt (by omega) rfl
          omega
        · have := hup_le (by omega) rfl
          have := hup_lt (by omega) rfl
          omega
      have hrun : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) t
          (csrShiftBodyProg ((⟨crt, anchor, upTag⟩, j), ()))
          { mem := csrQVWrite base c U V w n_max t.mem dst
              ((shift j (q₀, v₀)).1 src) ((shift j (q₀, v₀)).2 src)
            frontier := t.frontier } () 12 := by
        unfold csrShiftBodyProg
        cases up <;> simp only [upTag, pure_bind] <;>
          first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]
        all_goals
          exact .mono ((CostBoundedStep.readPackedGen hw hsrc (hseg.base_quot_le base)
              (hqv_t.quot_eq _ hsrc)).bind
            ((CostBoundedStep.readPackedGen hw hsrc (hseg.base_val_le base)
              (hqv_t.val_eq _ hsrc)).bind
            ((CostBoundedStep.writePackedGen hw hqk_w hdst (hseg.base_quot_le base)).bind
            (CostBoundedStep.writePackedGen hw hvb hdst (hseg.base_val_le base)))))
      have hqv_step := csrQVWrite_rep hw hqv_t hdst
        (hqv_t.quot_eq _ hsrc ▸ readPacked_lt _ _ _ _ _)
        (hqv_t.val_eq _ hsrc ▸ readPacked_lt _ _ _ _ _)
      refine ⟨trivial, hrun.validProg, ?_⟩
      rw [hrun.clientState_eq]
      exact ⟨hfr, by cases up <;> exact hqv_step,
        fun x hx => (csrQVWrite_outside hw hdst hx).trans (hout x hx)⟩
  exact ⟨hfr, hvp, hqv', hout⟩

/-! ## Section 5: Loop 3 — `csrAdjustStarts` -/

/-- Loop-invariant environment for `csrAdjustBodyProg` (`decTag = 0` for increment,
`decTag = 1` for decrement). -/
structure CsrAdjustEnv where
  /-- CSR runtime layout parameters. -/
  rt : CsrRt
  /-- Bucket index `b` whose following start pointers `b + 1 .. M` are adjusted. -/
  bkt : ℕ
  /-- Direction tag (`0` = increment, `1` = decrement). -/
  decTag : ℕ

/-- Faithful 12-word encoding of `CsrAdjustEnv`. -/
word_enc_structure encCsrAdjustEnv : CsrAdjustEnv where
  rt : encCsrRt, bkt : wordWords, decTag : wordWords

instance : WordEncoding CsrAdjustEnv := ⟨12, encCsrAdjustEnv⟩

/-- Single step of `csrAdjustStarts`. -/
@[irreducible] def csrAdjustBodyProg : (CsrAdjustEnv × ℕ) × Unit → Memory.Prog Unit
  | ((env, k_in), ()) => do
    let crt := env.rt
    let b ← pure env.bkt
    let decTag ← pure env.decTag
    let k ← pure k_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let idx ← pure (b + one_v + k)
    let cur ← readPackedGenProg (((crt.base, crt.offFb), (crt.gBits, crt.w)), idx)
    let nxt ←
      if decTag = one_v then
        if zero_v < cur then
          pure (cur - one_v)
        else
          pure zero_v
      else
        if cur < crt.nMax then
          pure (cur + one_v)
        else
          pure cur
    writePackedGenProg ((((crt.base, crt.offFb), (crt.gBits, crt.w)), idx), nxt)

/-- Precondition invariant for a single step of `csrAdjustBodyProg`. -/
structure CsrAdjustBodyInv (w : ℕ) (env : CsrAdjustEnv) (k : ℕ) : Prop where
  /-- Runtime parameters match a valid large-regime environment. -/
  envValid : CsrRtEnvGen w env.rt
  /-- Adjusted bucket-start index `b + 1 + k` is at most `numBuckets`. -/
  idx_le : env.bkt + 1 + k ≤ env.rt.numBuckets

/-- Precondition for `csrAdjustBodyProg`. -/
@[expose] def CsrAdjustBodyPre (w : ℕ) : (CsrAdjustEnv × ℕ) × Unit → Memory.State → Prop
  | ((env, k), ()), _ => CsrAdjustBodyInv w env k

/-- Each step of `csrAdjustBodyProg` issues at least one memory operation. -/
theorem memoryCost_csrAdjustBodyProg_pos (d : (CsrAdjustEnv × ℕ) × Unit) (s : Memory.State) :
    1 ≤ memoryCost (csrAdjustBodyProg d) s := by
  rcases d with ⟨⟨⟨crt, b, decTag⟩, k⟩, ⟨⟩⟩
  prog_cost [csrAdjustBodyProg, memoryCost_readPackedGen]

/-- `Realizes .exact` certificate for `csrAdjustBodyProg`. -/
theorem realizes_csrAdjustBody :
    Realizes .exact csrAdjustBodyProg WordEncoding.encode WordEncoding.encode
      CsrAdjustBodyPre (fun _ _ => 0) := by
  unfold csrAdjustBodyProg
  realize [realizes_readPackedGen, realizes_writePackedGen]
  all_goals (
    rcases d with ⟨⟨⟨crt, b, decTag⟩, k⟩, ⟨⟩⟩
    clear hwords hmem
    obtain ⟨⟨c, U, V, w₀, n_max, base, henv, rfl⟩, hidx_le⟩ := h
    have ⟨_, hw, hw_eq, _, hnU, hU, _, _⟩ := henv
    subst hw_eq
    have hn_lt : n_max < 2 ^ w := hnU.trans_lt hU
    have hM_lt_n : numBucketsWhp n_max < n_max := numBuckets_lt_n_max henv
    dsimp only [mkCsrRt] at *
    first
    | exact Nat.one_lt_two_pow hw.ne'
    | omega
    | exact (by omega : b + 1 + k ≤ n_max).trans_lt hn_lt
    | exact henv.fbStart_safe (by omega)
    | exact (by omega : (Memory.spec 0).clientResult s
        (readPackedGenProg (((base, offFbStart c U V w n_max), (globalPtrBits n_max, w)),
          b + 1 + k)) + 1 ≤ n_max).trans_lt hn_lt
  )

private theorem csrAdjustStarts_unchanged_ge (b : ℕ) (dec : Bool) :
    ∀ k (f : ℕ → ℕ) x, b + 1 + k ≤ x → csrAdjustStarts b dec k f x = f x := by
  intro k
  induction k with
  | zero =>
    intro _ _ _
    rfl
  | succ k ih =>
    intro f x hx
    dsimp only [csrAdjustStarts]
    rw [Function.update_of_ne (by omega)]
    exact ih f x (by omega)

/-- Postcondition for the `csrAdjustBodyProg` range-fold loop. -/
structure CsrAdjustLoopSpec (c U V w n_max base b : ℕ) (dec : Bool) (m : ℕ)
    (f₀ : ℕ → ℕ) (s : Memory.State) : Prop where
  /-- Allocation frontier is unchanged. -/
  frontier_eq : ((Memory.spec 0).clientState s
    (forRangeFoldProg csrAdjustBodyProg
      ⟨mkCsrRt c U V w n_max base, b, if dec then 1 else 0⟩ m ())).frontier = s.frontier
  /-- All accesses stay valid below `base + largeSpaceWhp c U V w n_max`. -/
  validProg : ValidProg w (base + largeSpaceWhp c U V w n_max) s
    (forRangeFoldProg csrAdjustBodyProg
      ⟨mkCsrRt c U V w n_max base, b, if dec then 1 else 0⟩ m ())
  /-- Bucket-start array matches `csrAdjustStarts b dec m f₀`. -/
  fbStart_eq : ∀ x ≤ numBucketsWhp n_max,
    readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w
      ((Memory.spec 0).clientState s
        (forRangeFoldProg csrAdjustBodyProg
          ⟨mkCsrRt c U V w n_max base, b, if dec then 1 else 0⟩ m ())).mem x =
      csrAdjustStarts b dec m f₀ x
  /-- Memory outside the bucket-start segment is unchanged. -/
  frame : ∀ a, (a < base + offFbStart c U V w n_max ∨
      base + offFbStart c U V w n_max +
        packedWords (numBucketsWhp n_max + 1) (globalPtrBits n_max) w ≤ a) →
    ((Memory.spec 0).clientState s
      (forRangeFoldProg csrAdjustBodyProg
        ⟨mkCsrRt c U V w n_max base, b, if dec then 1 else 0⟩ m ())).mem a = s.mem a

/-- Exact specification of the CSR bucket-start adjustment loop (`csrAdjustStarts`). -/
theorem csrAdjustLoop_spec {c U V w n_max base b : ℕ} {dec : Bool}
    (henv : WhpLargeEnv c U V w n_max w base) (m : ℕ) (f₀ : ℕ → ℕ) (s : Memory.State)
    (hbm : b + 1 + m ≤ numBucketsWhp n_max + 1)
    (hbnd_dec : dec = true → ∀ x ≤ numBucketsWhp n_max, f₀ x ≤ n_max)
    (hbnd_inc : dec = false → ∀ x ≤ numBucketsWhp n_max, f₀ x < n_max)
    (hfb : ∀ x ≤ numBucketsWhp n_max,
      readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem x = f₀ x) :
    CsrAdjustLoopSpec c U V w n_max base b dec m f₀ s := by
  obtain ⟨_, hw, _, _, hnU, hU, _, _⟩ := henv
  have hseg := csrSegBounds c U V w n_max
  have hg_le := globalPtrBits_le_w hnU hU
  set crt := mkCsrRt c U V w n_max base
  set decTag := if dec then 1 else 0
  let inv (j : ℕ) (_ : Unit) (t : Memory.State) : Prop :=
    t.frontier = s.frontier ∧
    (∀ x ≤ numBucketsWhp n_max,
      readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w t.mem x =
        csrAdjustStarts b dec j f₀ x) ∧
    (∀ x, (x < base + offFbStart c U V w n_max ∨
        base + offFbStart c U V w n_max +
          packedWords (numBucketsWhp n_max + 1) (globalPtrBits n_max) w ≤ x) →
      t.mem x = s.mem x)
  have h0 : inv 0 () s := ⟨rfl, hfb, fun _ _ => rfl⟩
  -- Each iteration reads `fbStart[b + 1 + j]`, increments or decrements it, and writes it back.
  obtain ⟨-, hvp, hfr, hfb', hout⟩ := validProg_forRangeFold_of_inv (w := w)
    (safe := fun _ _ _ => True) (F := base + largeSpaceWhp c U V w n_max)
    (body := csrAdjustBodyProg) (env := ⟨crt, b, decTag⟩) (n := m) (init := ()) (s := s)
    inv h0 fun j hj a t hi => by
      rcases a with ⟨⟩
      rcases hi with ⟨hfr, hfb_t, hout⟩
      set idx := b + 1 + j
      have hidx_le_M : idx ≤ numBucketsWhp n_max := by omega
      have hidx_lt : idx < numBucketsWhp n_max + 1 := by omega
      set fk := csrAdjustStarts b dec j f₀
      have hfk_idx : fk idx = f₀ idx := csrAdjustStarts_unchanged_ge b dec j f₀ idx le_rfl
      set nxtVal := if dec then fk idx - 1 else fk idx + 1
      have hnxt_le : nxtVal ≤ n_max := by
        dsimp only [nxtVal]
        rw [hfk_idx]
        cases dec <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · exact hbnd_inc rfl idx hidx_le_M
        · exact (Nat.sub_le _ 1).trans (hbnd_dec rfl idx hidx_le_M)
      have hrun : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) t
          (csrAdjustBodyProg ((⟨crt, b, decTag⟩, j), ()))
          { mem := writePacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w t.mem
              idx nxtVal
            frontier := t.frontier } () (2 + 4) := by
        unfold csrAdjustBodyProg
        simp only [pure_bind]
        have hwr (val : ℕ) := CostBoundedStep.writePackedGen
          (F := base + largeSpaceWhp c U V w n_max) (s := t) (v := val)
          hw hg_le hidx_lt (hseg.base_fbStart_le base)
        refine (CostBoundedStep.readPackedGen hw hidx_lt (hseg.base_fbStart_le base)
          (hfb_t idx hidx_le_M)).bind ?_
        cases dec
        · exact .if_neg (by decide) (.if_pos (hfk_idx ▸ hbnd_inc rfl idx hidx_le_M) (hwr _))
        · by_cases hpos_fk : 0 < fk idx
          · exact .if_pos rfl (.if_pos hpos_fk (hwr _))
          · have h0 : nxtVal = 0 := by
              simp only [nxtVal, ↓reduceIte]
              omega
            exact .if_pos rfl (.if_neg hpos_fk (h0 ▸ hwr 0))
      refine ⟨trivial, hrun.validProg, ?_⟩
      rw [hrun.clientState_eq]
      exact ⟨hfr,
        fun x hx => readPacked_writePacked_update hw
          (lt_two_pow_globalPtrBits_of_le_n_max hnxt_le) (hfb_t x hx),
        fun x hx => (writePacked_outside hw _ hidx_lt _ (by omega)).trans (hout x hx)⟩
  exact ⟨hfr, hvp, hfb', hout⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.CsrInternal

end
