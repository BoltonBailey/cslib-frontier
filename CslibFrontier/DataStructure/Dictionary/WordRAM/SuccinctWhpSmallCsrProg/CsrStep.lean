/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg.Common
import CslibFrontier.Computability.WordRAM.Realization.WordEncoding.Map
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg.CsrLoops
import CslibFrontier.Tactic.Realize

/-!
# Certified CSR Fallback Operation `Memory.Prog` Dispatcher (`whpThreshold c ≤ n_max`)

This module builds the parameter-free CSR fallback operation dispatcher `csrStepOpGenProg`
certified over `Basis.exact` (via `realize`, `WordEncoding.Map`, and the loops in
`SuccinctWhpSmallCsrProg.CsrLoops`), executing `csrStepOp c U n_max θ.bkt csr op` (`csrQuery`,
`csrInsert`, and `csrDelete`) fault-free for every seed `θ : SeedWhp c U n_max` while preserving
`CsrMemRep` and `SeedWhpMemRep` and leaving memory outside
`[base, base + largeSpaceWhp c U V w n_max)` untouched.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.CsrPrefixPre`, `CsrStepOpPre`:
  parameter-free preconditions for the CSR prefix and full operation dispatcher.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.csrStepOpGenProg`: certified CSR fallback
  `Memory.Prog` operation dispatcher.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.CsrStepOpSpec`: bundled postcondition for a
  CSR fallback operation program (`SeedWhpMemRep`, `CsrMemRep`, frontier preservation, encoded
  result, `ValidProg`, and memory frame).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_csrStepOpGen`: parameter-free
  `Realizes .exact` certificate with zero local work.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.csrStepOpGenProg_spec`: exact `CsrMemRep`
  and `SeedWhpMemRep` refinement for every seed `θ` and valid `Dynamic.Op U`.

## Implementation notes

`csrStepOpGenProg` is factored into a read-only prefix (`csrPrefixGenProg`, returning the
`word_enc_structure`-encoded `CsrPrefixOut` record) followed by the 19-word branch dispatcher
(`csrStepBodyProg`), keeping the 101-word `WhpParams` bundle out of the live environment across
operation branches. Composition across `WhpParams` uses `WordEncoding.Map` directly.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.CsrInternal

attribute [local irreducible] ValidProg
attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-- A valid run is a cost-bounded step at its own cost, for specs that state no cost bound. -/
private theorem CostBoundedStep.of_validProg {α : Type} {w F : ℕ} {s : Memory.State}
    {p : Memory.Prog α} (h : ValidProg w F s p) :
    CostBoundedStep w F s p ((Memory.spec 0).clientState s p) ((Memory.spec 0).clientResult s p)
      (memoryCost p s) :=
  ⟨rfl, rfl, le_rfl, h⟩

/-! ## Section 1: CSR Prefix Stage (`csrSplitAndBoundsProg`, `csrReadAndScanProg`) -/

/-- Return record of `csrPrefixGenProg`: runtime bundle, validity flag, bucket/quotient split,
bucket bounds `(lo, hi, total)`, and 1-based scan match witness `found`. -/
private structure CsrPrefixOut where
  rt : CsrRt
  ok : ℕ
  bkt : ℕ
  quot : ℕ
  lo : ℕ
  hi : ℕ
  total : ℕ
  found : ℕ

private word_enc_structure encCsrPrefixOut : CsrPrefixOut where
  rt : encCsrRt, ok : wordWords, bkt : wordWords, quot : wordWords,
  lo : wordWords, hi : wordWords, total : wordWords, found : wordWords

private instance : WordEncoding CsrPrefixOut := ⟨17, encCsrPrefixOut⟩

/-- Precondition for `csrPrefixGenProg` (`d = ((wp, base), u_val)`). -/
@[expose] def CsrPrefixPre (w : ℕ) : (WhpParams × ℕ) × ℕ → Memory.State → Prop
  | ((wp, base), _), s =>
    ∃ (c U V w₀ n_max : ℕ) (θ : SeedWhp c U n_max),
      WhpLargeEnv c U V w₀ n_max w base ∧
      wp = mkWhpParams c U V w₀ n_max ∧
      SeedWhpMemRep base c U w₀ n_max θ s.mem

/-- Bounds guaranteed on `out : CsrPrefixOut` whenever `out.ok = 1`. -/
private structure CsrPrefixBounds (out : CsrPrefixOut) (n_max : ℕ) : Prop where
  bkt_lt : out.bkt < numBucketsWhp n_max
  lo_le_hi : out.lo ≤ out.hi
  hi_le_total : out.hi ≤ out.total
  total_le : out.total ≤ n_max
  found_le : out.found ≤ n_max

/-- Stage 1 of `csrPrefixGenProg`: extracts `(crt, (b, q_val))` in 3 subroutine calls. -/
@[irreducible] private def csrSplitAndBoundsProg :
    (WhpParams × ℕ) × ℕ → Memory.Prog (CsrRt × (ℕ × ℕ))
  | ((wp, base), u_val) => do
    let hrt ← mkHashRtGenProg (wp, base)
    let crt ← mkCsrRtGenProg (wp.1, base)
    let bq ← feistelSplitRtProg (hrt, u_val)
    pure (crt, bq)

private theorem realizes_csrSplitAndBounds :
    Realizes .exact csrSplitAndBoundsProg
      (WordEncoding.encode (α := (WhpParams × ℕ) × ℕ))
      (WordEncoding.encode (α := CsrRt × (ℕ × ℕ)))
      CsrPrefixPre
      (fun _ _ => 0) := by
  let D := (WhpParams × ℕ) × ℕ
  let w1 : WordEncoding.Map (Prod.fst : D → WhpParams × ℕ) := .fst
  let wD1 : WordEncoding.Map (Prod.fst : D × HashRt → D) := .fst
  let w2 := ((WordEncoding.Map.fst.comp (WordEncoding.Map.fst.comp w1)).pair
    (WordEncoding.Map.snd.comp w1)).comp wD1
  let wD2 : WordEncoding.Map (Prod.fst : (D × HashRt) × CsrRt → D × HashRt) := .fst
  let w3 := (WordEncoding.Map.snd.comp wD2).pair
    (WordEncoding.Map.snd.comp (WordEncoding.Map.fst.comp wD2))
  let w4 : WordEncoding.Map
      (fun (((_, crt), bq) : ((D × HashRt) × CsrRt) × (ℕ × ℕ)) => (crt, bq)) :=
    (WordEncoding.Map.snd.comp .fst).pair .snd
  have hcomp := (w1.realizes realizes_mkHashRtGen).bind₀
    ((w2.realizes realizes_mkCsrRtGen).bind₀ ((w3.realizes realizes_feistelSplitRt).bind₀ w4.pure))
  refine (hcomp.congr fun ⟨⟨_, _⟩, _⟩ => (csrSplitAndBoundsProg.eq_1 ..).symm).consequence
    (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨wp, base⟩, u_val⟩
  obtain ⟨c, U, V, w₀, n_max, θ, henv, rfl, hseed⟩ := h
  have ⟨_, _, hw_eq, hth, _, _, _, _⟩ := henv
  subst hw_eq
  obtain ⟨hmh_st, hmh_res, _, _⟩ :=
    mkHashRtGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max) (base := base) hth s
  have hwp1 : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max := by
    simp [mkWhpParams, Nat.not_lt.mpr hth]
  have hmc :=
    mkCsrRtGenProg_spec (c := c) (U := U) (V := V) (w := w) (n_max := n_max) (base := base) hth s
  refine ⟨trivial, trivial, ?_, trivial⟩
  dsimp only
  rw [hmh_st, hmh_res, hwp1, hmc.clientState_eq]
  exact ⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩

/-- Stage 2 of `csrPrefixGenProg` (`d = (crt, (b, q_val))`): reads `(lo, hi, N)` and scans
`lo .. hi - 1`. -/
@[irreducible] private def csrReadAndScanProg : CsrRt × (ℕ × ℕ) → Memory.Prog CsrPrefixOut
  | (crt, (b_in, q_in)) => do
    let b ← pure b_in
    let q_val ← pure q_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let M ← pure crt.numBuckets
    let nMax ← pure crt.nMax
    if b < M then
      let b1 ← pure (b + one_v)
      let lo ← readPackedGenProg (((crt.base, crt.offFb), (crt.gBits, crt.w)), b)
      let hi ← readPackedGenProg (((crt.base, crt.offFb), (crt.gBits, crt.w)), b1)
      let N ← readPackedGenProg (((crt.base, crt.offFb), (crt.gBits, crt.w)), M)
      if hi < lo then
        pure ⟨crt, zero_v, b, q_val, zero_v, zero_v, zero_v, zero_v⟩
      else if N < hi then
        pure ⟨crt, zero_v, b, q_val, zero_v, zero_v, zero_v, zero_v⟩
      else if nMax < N then
        pure ⟨crt, zero_v, b, q_val, zero_v, zero_v, zero_v, zero_v⟩
      else
        let len ← pure (hi - lo)
        let f1 ← forRangeFoldProg csrScanBodyProg ⟨crt, lo, q_val⟩ len zero_v
        pure ⟨crt, one_v, b, q_val, lo, hi, N, f1⟩
    else
      pure ⟨crt, zero_v, b, q_val, zero_v, zero_v, zero_v, zero_v⟩

private theorem realizes_csrReadAndScan :
    Realizes .exact csrReadAndScanProg
      (WordEncoding.encode (α := CsrRt × (ℕ × ℕ)))
      (WordEncoding.encode (α := CsrPrefixOut))
      (fun w d _ => CsrRtEnvGen w d.1)
      (fun _ _ => 0) := by
  have hScan := realizes_forRangeFoldProg realizes_csrScanBody memoryCost_csrScanBodyProg_pos
  have hread_st : ∀ x t,
      ((Memory.spec 0).runClient t (readPackedGenProg x)).2.1 = t := fun _ _ => rfl
  unfold csrReadAndScanProg
  realize [realizes_readPackedGen, hScan]
  all_goals
    rcases d with ⟨crt, b, q_val⟩
    clear hwords hmem
    dsimp only [CsrRtEnvGen] at h
    obtain ⟨c, U, V, w₀, n_max, base, henv, rfl⟩ := h
    have ⟨_, hw, hw_eq, _, hnU, hU, _, _⟩ := henv
    subst hw_eq
  all_goals try exact Nat.one_lt_two_pow hw.ne'
  all_goals
    have hn_lt : n_max < 2 ^ w := hnU.trans_lt hU
    have hM_lt_n : numBucketsWhp n_max < n_max := numBuckets_lt_n_max henv
    simp only [mkCsrRt, hread_st, clientResult_readPackedGen] at *
    first
    | exact (by omega : b + 1 ≤ numBucketsWhp n_max).trans_lt (hM_lt_n.trans hn_lt)
    | exact to_true_exists (henv.fbStart_safe (by omega))
    | omega
    | exact (csrScanLoop_spec henv _ _ (by omega)).safe

/-- Shared CSR prefix: splits `u_val` into `(b, q_val)`, reads `(lo, hi, N)`, and scans
`lo .. hi - 1`. -/
@[irreducible] private def csrPrefixGenProg (d : (WhpParams × ℕ) × ℕ) :
    Memory.Prog CsrPrefixOut := do
  let cbq ← csrSplitAndBoundsProg d
  csrReadAndScanProg cbq

section CsrPrefixSpecs

variable {c U V w n_max base u_val : ℕ} {θ : SeedWhp c U n_max} {s : Memory.State}

/-- Read-only exactness and validity of `csrSplitAndBoundsProg`. -/
private structure CsrSplitSpec (c U V w n_max base u_val : ℕ) (θ : SeedWhp c U n_max)
    (s : Memory.State) : Prop where
  state_eq : (Memory.spec 0).clientState s
    (csrSplitAndBoundsProg ((mkWhpParams c U V w n_max, base), u_val)) = s
  result_eq : (Memory.spec 0).clientResult s
    (csrSplitAndBoundsProg ((mkWhpParams c U V w n_max, base), u_val)) =
      (mkCsrRt c U V w n_max base,
        (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u_val,
          keyQuotient (bWhp n_max) u_val))
  validProg : ValidProg w (base + largeSpaceWhp c U V w n_max) s
    (csrSplitAndBoundsProg ((mkWhpParams c U V w n_max, base), u_val))

private theorem csrSplitAndBoundsProg_spec (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    CsrSplitSpec c U V w n_max base u_val θ s := by
  have ⟨_, _, _, hth, _, _, _, _⟩ := henv
  obtain ⟨hmh_st, hmh_res, _, hmh_vp⟩ := mkHashRtGenProg_spec (c := c) (U := U) (V := V)
    (w := w) (n_max := n_max) (base := base) hth s
  have hwp1 : (mkWhpParams c U V w n_max).1 = mkWhpCoreParams c U V w n_max :=
    mkWhpParams_fst c U V w n_max
  have hmc := mkCsrRtGenProg_spec (c := c) (U := U) (V := V)
    (w := w) (n_max := n_max) (base := base) hth s
  obtain ⟨hfs_st, hfs_res, _, hfs_vp⟩ := feistelSplitRtProg_spec (V := V) (u_val := u_val) henv
    hseed (s := s)
  have hrun : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (csrSplitAndBoundsProg ((mkWhpParams c U V w n_max, base), u_val)) s
      (mkCsrRt c U V w n_max base,
        (feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u_val,
          keyQuotient (bWhp n_max) u_val))
      (memoryCost (mkHashRtGenProg (mkWhpParams c U V w n_max, base)) s +
        (0 + (memoryCost (feistelSplitRtProg (mkHashRt c U w n_max base, u_val)) s + 0))) := by
    unfold csrSplitAndBoundsProg
    dsimp only
    rw [hwp1]
    exact (CostBoundedStep.mk hmh_st hmh_res le_rfl hmh_vp).bind
      (hmc.bind ((CostBoundedStep.mk hfs_st hfs_res le_rfl hfs_vp).bind (.pure _ _)))
  exact ⟨hrun.clientState_eq, hrun.clientResult_eq, hrun.validProg⟩

private theorem realizes_csrPrefixGen :
    Realizes .exact csrPrefixGenProg
      (WordEncoding.encode (α := (WhpParams × ℕ) × ℕ))
      (WordEncoding.encode (α := CsrPrefixOut))
      CsrPrefixPre
      (fun _ _ => 0) := by
  have hcomp := realizes_csrSplitAndBounds.bind₀
    ((WordEncoding.Map.snd (α := (WhpParams × ℕ) × ℕ) (β := CsrRt × (ℕ × ℕ))).realizes
      realizes_csrReadAndScan)
  refine (hcomp.congr fun d => (csrPrefixGenProg.eq_1 d).symm).consequence
    (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨wp, base⟩, u_val⟩
  obtain ⟨c, U, V, w₀, n_max, θ, henv, rfl, hseed⟩ := h
  have ⟨_, _, hw_eq, _, _, _, _, _⟩ := henv
  subst hw_eq
  refine ⟨⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩, ?_⟩
  dsimp only
  rw [(csrSplitAndBoundsProg_spec (V := V) (u_val := u_val) henv hseed (s := s)).result_eq]
  exact ⟨c, U, V, w, n_max, base, henv, rfl⟩

/-- Read-only shape invariant of `csrPrefixGenProg` without assuming `CsrMemRep`. -/
private structure CsrPrefixInv (c U V w n_max base u_val : ℕ) (s : Memory.State) : Prop where
  state_eq : (Memory.spec 0).clientState s
    (csrPrefixGenProg ((mkWhpParams c U V w n_max, base), u_val)) = s
  rt_eq : ((Memory.spec 0).clientResult s
    (csrPrefixGenProg ((mkWhpParams c U V w n_max, base), u_val))).rt =
      mkCsrRt c U V w n_max base
  bounds_of_ok : ((Memory.spec 0).clientResult s
    (csrPrefixGenProg ((mkWhpParams c U V w n_max, base), u_val))).ok = 1 →
      CsrPrefixBounds ((Memory.spec 0).clientResult s
        (csrPrefixGenProg ((mkWhpParams c U V w n_max, base), u_val))) n_max

private theorem csrPrefixGenProg_invariant (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem) :
    CsrPrefixInv c U V w n_max base u_val s := by
  have ⟨_, hw, _, _, _, _, _, _⟩ := henv
  have hseg := csrSegBounds c U V w n_max
  obtain ⟨hsb_st, hsb_res, hsb_vp⟩ :=
    csrSplitAndBoundsProg_spec (V := V) (u_val := u_val) henv hseed (s := s)
  set M := numBucketsWhp n_max
  set b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u_val
  have hb_lt : b < M := feistelBucket_lt _ _ u_val
  have hread (i : ℕ) (hi : i ≤ M) := CostBoundedStep.readPackedGen (s := s) hw
    (Nat.lt_succ_of_le hi) (hseg.base_fbStart_le base) rfl
  set lo := readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem b
  set hi := readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem (b + 1)
  set N := readPacked (base + offFbStart c U V w n_max) (globalPtrBits n_max) w s.mem M
  have hsb := CostBoundedStep.mk hsb_st hsb_res le_rfl hsb_vp
  -- Every branch is read-only with `rt = mkCsrRt ...` and valid bounds whenever `ok = 1`.
  suffices ∃ r C, CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (csrPrefixGenProg ((mkWhpParams c U V w n_max, base), u_val)) s r C ∧
      r.rt = mkCsrRt c U V w n_max base ∧ (r.ok = 1 → CsrPrefixBounds r n_max) by
    obtain ⟨r, C, h, h1, h2⟩ := this
    exact ⟨h.clientState_eq, h.clientResult_eq ▸ h1,
      fun hok => h.clientResult_eq ▸ h2 (h.clientResult_eq ▸ hok)⟩
  unfold csrPrefixGenProg csrReadAndScanProg
  simp only [pure_bind]
  by_cases h1 : hi < lo
  · exact ⟨_, _, hsb.bind (.if_pos hb_lt ((hread b hb_lt.le).bind ((hread (b + 1) hb_lt).bind
      ((hread M le_rfl).bind (.if_pos h1 (.pure _ _)))))), rfl, nofun⟩
  by_cases h2 : N < hi
  · exact ⟨_, _, hsb.bind (.if_pos hb_lt ((hread b hb_lt.le).bind ((hread (b + 1) hb_lt).bind
      ((hread M le_rfl).bind (.if_neg h1 (.if_pos h2 (.pure _ _))))))), rfl, nofun⟩
  by_cases h3 : n_max < N
  · exact ⟨_, _, hsb.bind (.if_pos hb_lt ((hread b hb_lt.le).bind ((hread (b + 1) hb_lt).bind
      ((hread M le_rfl).bind (.if_neg h1 (.if_neg h2 (.if_pos h3 (.pure _ _)))))))), rfl, nofun⟩
  have hsc := csrScanLoop_spec (lo := lo) (q_val := keyQuotient (bWhp n_max) u_val) henv s
    (hi - lo) (by omega)
  exact ⟨_, _, hsb.bind (.if_pos hb_lt ((hread b hb_lt.le).bind ((hread (b + 1) hb_lt).bind
    ((hread M le_rfl).bind (.if_neg h1 (.if_neg h2 (.if_neg h3
      ((CostBoundedStep.mk hsc.state_eq rfl le_rfl hsc.validProg).bind (.pure _ _))))))))), rfl,
    fun _ => ⟨hb_lt, Nat.not_lt.mp h1, Nat.not_lt.mp h2, Nat.not_lt.mp h3, hsc.result_le⟩⟩

/-- Expected `CsrPrefixOut` record when `csr` is represented in memory. -/
private def expectedCsrPrefixOut (c U V w n_max base u_val : ℕ) (θ : SeedWhp c U n_max)
    (csr : CsrState) : CsrPrefixOut :=
  let b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u_val
  let q_val := keyQuotient (bWhp n_max) u_val
  let lo := csr.fbStart b
  let hi := csr.fbStart (b + 1)
  { rt := mkCsrRt c U V w n_max base
    ok := 1
    bkt := b
    quot := q_val
    lo := lo
    hi := hi
    total := csr.fbStart (numBucketsWhp n_max)
    found := csrScanRange csr.qArr lo q_val (hi - lo) }

/-- Exact read-only specification of `csrPrefixGenProg` under `CsrMemRep` and `ValidCsrState`. -/
private structure CsrPrefixSpec (c U V w n_max base u_val : ℕ) (θ : SeedWhp c U n_max)
    (csr : CsrState) (s : Memory.State) : Prop where
  state_eq : (Memory.spec 0).clientState s
    (csrPrefixGenProg ((mkWhpParams c U V w n_max, base), u_val)) = s
  result_eq : (Memory.spec 0).clientResult s
    (csrPrefixGenProg ((mkWhpParams c U V w n_max, base), u_val)) =
      expectedCsrPrefixOut c U V w n_max base u_val θ csr
  validProg : ValidProg w (base + largeSpaceWhp c U V w n_max) s
    (csrPrefixGenProg ((mkWhpParams c U V w n_max, base), u_val))

private theorem csrPrefixGenProg_spec {csr : CsrState} {dict : Dictionary.State U}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : CsrMemRep base c U V w n_max csr s.mem)
    (hv : ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict) :
    CsrPrefixSpec c U V w n_max base u_val θ csr s := by
  have ⟨_, hw, _, _, _, _, _, _⟩ := henv
  have ⟨_, hfb_rep, hqv_rep⟩ := hrep
  have ⟨_, hadj, hN_le, _⟩ := hv
  have hseg := csrSegBounds c U V w n_max
  obtain ⟨hsb_st, hsb_res, hsb_vp⟩ :=
    csrSplitAndBoundsProg_spec (V := V) (u_val := u_val) henv hseed (s := s)
  set M := numBucketsWhp n_max
  set b := feistelBucket (bWhp n_max) (bktHash c U n_max θ.bkt) u_val
  have hb_lt : b < M := feistelBucket_lt _ _ u_val
  have hlo_hi : csr.fbStart b ≤ csr.fbStart (b + 1) := hadj b hb_lt
  have hhi_N : csr.fbStart (b + 1) ≤ csr.fbStart M :=
    fbStart_mono_of_adj hadj (b + 1) M (by omega) le_rfl
  set len := csr.fbStart (b + 1) - csr.fbStart b
  have hscan := csrScanLoop_spec (lo := csr.fbStart b) (q_val := keyQuotient (bWhp n_max) u_val)
    henv s len (by omega)
  have hscan_res := hscan.result_eq
  rw [csrScanRange_congr len fun k hk => (hqv_rep (csr.fbStart b + k) (by omega)).1] at hscan_res
  have hread (i : ℕ) (hi : i ≤ M) := CostBoundedStep.readPackedGen (s := s) hw
    (Nat.lt_succ_of_le hi) (hseg.base_fbStart_le base) (hfb_rep i hi)
  have hrun : ∃ C, CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s
      (csrPrefixGenProg ((mkWhpParams c U V w n_max, base), u_val)) s
      (expectedCsrPrefixOut c U V w n_max base u_val θ csr) C := by
    unfold csrPrefixGenProg csrReadAndScanProg
    simp only [pure_bind]
    exact ⟨_, (CostBoundedStep.mk hsb_st hsb_res le_rfl hsb_vp).bind
      (.if_pos hb_lt ((hread b hb_lt.le).bind ((hread (b + 1) hb_lt).bind ((hread M le_rfl).bind
        (.if_neg (Nat.not_lt.mpr hlo_hi) (.if_neg (Nat.not_lt.mpr hhi_N)
          (.if_neg (Nat.not_lt.mpr hN_le)
            ((CostBoundedStep.mk hscan.state_eq hscan_res le_rfl hscan.validProg).bind
              (.pure _ _)))))))))⟩
  obtain ⟨_, hrun⟩ := hrun
  exact ⟨hrun.clientState_eq, hrun.clientResult_eq, hrun.validProg⟩

end CsrPrefixSpecs

/-! ## Section 2: CSR Operation Body and Top-Level Dispatcher -/

/-- Precondition invariant on `pre : CsrPrefixOut` for `csrStepBodyProg`. -/
private structure CsrStepBodyInv (w : ℕ) (pre : CsrPrefixOut) : Prop where
  envValid : CsrRtEnvGen w pre.rt
  bounds_of_ok : pre.ok = 1 →
    pre.bkt < pre.rt.numBuckets ∧
    pre.lo ≤ pre.hi ∧
    pre.hi ≤ pre.total ∧
    pre.total ≤ pre.rt.nMax ∧
    pre.found ≤ pre.rt.nMax

/-- Precondition for `csrStepBodyProg` (`d = ((pre, opTag), v_val)`). -/
private def CsrStepBodyPre (w : ℕ) : (CsrPrefixOut × ℕ) × ℕ → Memory.State → Prop
  | ((pre, _), _), _ => CsrStepBodyInv w pre

/-- 19-word body of `csrStepOpGenProg` (`d = ((pre, opTag), v_val)`), avoiding `WhpParams` in
the live environment across branches. -/
@[irreducible] private def csrStepBodyProg : (CsrPrefixOut × ℕ) × ℕ → Memory.Prog (ℕ × ℕ)
  | ((pre, opTag_in), v_in) => do
    let crt := pre.rt
    let ok ← pure pre.ok
    let b ← pure pre.bkt
    let q_val ← pure pre.quot
    let hi ← pure pre.hi
    let N ← pure pre.total
    let f1 ← pure pre.found
    let opTag ← pure opTag_in
    let v_val ← pure v_in
    let zero_v ← pure 0
    let one_v ← pure 1
    if ok = one_v then
      let M ← pure crt.numBuckets
      let nMax ← pure crt.nMax
      if opTag = zero_v then
        if f1 = zero_v then
          pure (zero_v, zero_v)
        else
          let idx ← pure (f1 - one_v)
          let val ← readPackedGenProg (((crt.base, crt.offVal), (crt.valBits, crt.w)), idx)
          pure (one_v, val)
      else if opTag = one_v then
        if f1 = zero_v then
          if N < nMax then
            let shCnt ← pure (N - hi)
            forRangeFoldProg csrShiftBodyProg ⟨crt, N, one_v⟩ shCnt ()
            writePackedGenProg ((((crt.base, crt.offQuot), (crt.quotBits, crt.w)), hi), q_val)
            writePackedGenProg ((((crt.base, crt.offVal), (crt.valBits, crt.w)), hi), v_val)
            let adjCnt ← pure (M - b)
            forRangeFoldProg csrAdjustBodyProg ⟨crt, b, zero_v⟩ adjCnt ()
            pure (zero_v, zero_v)
          else
            pure (zero_v, zero_v)
        else
          let idx ← pure (f1 - one_v)
          writePackedGenProg ((((crt.base, crt.offVal), (crt.valBits, crt.w)), idx), v_val)
          pure (zero_v, zero_v)
      else
        if f1 = zero_v then
          pure (zero_v, zero_v)
        else
          let i₀ ← pure (f1 - one_v)
          if i₀ < N then
            let shCnt ← pure (N - one_v - i₀)
            forRangeFoldProg csrShiftBodyProg ⟨crt, i₀, zero_v⟩ shCnt ()
            let adjCnt ← pure (M - b)
            forRangeFoldProg csrAdjustBodyProg ⟨crt, b, one_v⟩ adjCnt ()
            pure (zero_v, zero_v)
          else
            pure (zero_v, zero_v)
    else
      pure (zero_v, zero_v)

private theorem realizes_csrStepBody :
    Realizes .exact csrStepBodyProg
      (WordEncoding.encode (α := (CsrPrefixOut × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      CsrStepBodyPre
      (fun _ _ => 0) := by
  have hShift := realizes_forRangeFoldProg realizes_csrShiftBody memoryCost_csrShiftBodyProg_pos
  have hAdjust := realizes_forRangeFoldProg realizes_csrAdjustBody memoryCost_csrAdjustBodyProg_pos
  unfold csrStepBodyProg
  realize [realizes_readPackedGen, realizes_writePackedGen, hShift, hAdjust]
  all_goals
    rcases d with ⟨⟨⟨crt, ok, b, q_val, lo, hi, N, f1⟩, opTag⟩, v_val⟩
    clear hwords hmem
    obtain ⟨⟨c, U, V, w₀, n_max, base, henv, rfl⟩, hpre_ok⟩ := h
    have ⟨_, hw, hw_eq, _, hnU, hU, _, _⟩ := henv
    subst hw_eq
  all_goals try exact Nat.one_lt_two_pow hw.ne'
  all_goals
    have hn_lt : n_max < 2 ^ w := hnU.trans_lt hU
    have hM_lt_n : numBucketsWhp n_max < n_max := numBuckets_lt_n_max henv
    dsimp only [mkCsrRt] at *
    obtain ⟨hb_lt, hlo_hi, hhi_N, hN_le, hf1_le⟩ := hpre_ok (by assumption)
    first
    | omega
    | exact henv.val_safe (by omega)
    | exact henv.quot_safe (by omega)
    | exact forRangeFoldSafe_of_inv (fun _ _ _ => True) trivial fun k hk _ _ _ =>
        ⟨⟨⟨c, U, V, w, n_max, base, henv, rfl⟩, by
          dsimp only [mkCsrRt]
          try simp only [Nat.zero_ne_one, ↓reduceIte]
          omega⟩, trivial⟩

/-- Precondition for `csrStepOpGenProg` (`d = (((wp, base), opTag), (u_val, v_val))`). -/
@[expose] def CsrStepOpPre (w : ℕ) :
    ((WhpParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.State → Prop
  | ((wp_base, _), (u_val, _)), s => CsrPrefixPre w (wp_base, u_val) s

/-- CSR fallback operation dispatcher (`d = (((wp, base), opTag), (u_val, v_val))`). -/
@[irreducible] def csrStepOpGenProg :
    ((WhpParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((wp_base, opTag), (u_val, v_val)) => do
    let pre ← csrPrefixGenProg (wp_base, u_val)
    csrStepBodyProg ((pre, opTag), v_val)

theorem realizes_csrStepOpGen :
    Realizes .exact csrStepOpGenProg
      (WordEncoding.encode (α := ((WhpParams × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      CsrStepOpPre
      (fun _ _ => 0) := by
  let D := ((WhpParams × ℕ) × ℕ) × (ℕ × ℕ)
  let w1 : WordEncoding.Map (fun (((wp_base, _), (u_val, _)) : D) => (wp_base, u_val)) :=
    (WordEncoding.Map.fst.comp .fst).pair (WordEncoding.Map.fst.comp .snd)
  let wD : WordEncoding.Map (Prod.fst : D × CsrPrefixOut → D) := .fst
  let w2 :=
    (WordEncoding.Map.snd.pair (WordEncoding.Map.snd.comp (WordEncoding.Map.fst.comp wD))).pair
      (WordEncoding.Map.snd.comp (WordEncoding.Map.snd.comp wD))
  have hcomp := (w1.realizes realizes_csrPrefixGen).bind₀ (w2.realizes realizes_csrStepBody)
  refine (hcomp.congr fun ⟨⟨_, _⟩, _, _⟩ => (csrStepOpGenProg.eq_1 ..).symm).consequence
    (fun w d s _ _ h => ?_) (fun _ _ => le_rfl)
  rcases d with ⟨⟨⟨wp, base⟩, opTag⟩, u_val, v_val⟩
  obtain ⟨c, U, V, w₀, n_max, θ, henv, rfl, hseed⟩ := h
  have ⟨_, _, hw_eq, _, _, _, _, _⟩ := henv
  subst hw_eq
  refine ⟨⟨c, U, V, w, n_max, θ, henv, rfl, hseed⟩, ?_⟩
  have hinv := csrPrefixGenProg_invariant (V := V) (u_val := u_val) henv hseed (s := s)
  refine ⟨⟨c, U, V, w, n_max, base, henv, hinv.rt_eq⟩, fun hok => ?_⟩
  have hb := hinv.bounds_of_ok hok
  rw [hinv.rt_eq]
  exact ⟨hb.bkt_lt, hb.lo_le_hi, hb.hi_le_total, hb.total_le, hb.found_le⟩

/-! ## Section 3: CSR Operation Specification and Refinement Proof -/

/-- Postcondition of executing a CSR fallback operation `Memory.Prog` from memory state `s`:
both `SeedWhpMemRep` and `CsrMemRep` (for `csrStepOp c U n_max θ.bkt csr op`) are preserved, the
allocation frontier is preserved, the return word encodes the pure `Option ℕ` result, all accesses
stay valid below `base + largeSpaceWhp c U V w n_max`, and caller memory outside
`[base, base + largeSpaceWhp c U V w n_max)` is untouched. -/
structure CsrStepOpSpec {c U n_max : ℕ} (V w base : ℕ) (θ : SeedWhp c U n_max)
    (csr : CsrState) (op : Dynamic.Op U) (s : Memory.State)
    (prog : Memory.Prog (ℕ × ℕ)) : Prop where
  /-- Hash-family seed representation is preserved. -/
  seedRep : SeedWhpMemRep base c U w n_max θ ((Memory.spec 0).clientState s prog).mem
  /-- Final memory represents the updated CSR state. -/
  csrRep : CsrMemRep base c U V w n_max (csrStepOp c U n_max θ.bkt csr op).1
    ((Memory.spec 0).clientState s prog).mem
  /-- Allocation frontier is preserved. -/
  frontier_eq : ((Memory.spec 0).clientState s prog).frontier = s.frontier
  /-- Return value matches `encodeOptRes` of the pure operation result. -/
  result_eq : (Memory.spec 0).clientResult s prog =
    encodeOptRes (csrStepOp c U n_max θ.bkt csr op).2
  /-- Every memory access is valid within `[0, base + largeSpaceWhp c U V w n_max)`. -/
  validProg : ValidProg w (base + largeSpaceWhp c U V w n_max) s prog
  /-- Memory outside `[base, base + largeSpaceWhp c U V w n_max)` is unchanged. -/
  frame : ∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) →
    ((Memory.spec 0).clientState s prog).mem a = s.mem a

/-- Build `CsrStepOpSpec` from a `CostBoundedStep` run ending in a state representing the seed
and `csr'` and agreeing with `s` outside the large region. -/
private theorem CsrStepOpSpec.of_run {c U V w n_max base : ℕ} {θ : SeedWhp c U n_max}
    {csr : CsrState} {op : Dynamic.Op U} {s s' : Memory.State} {prog : Memory.Prog (ℕ × ℕ)}
    {r : ℕ × ℕ} {C : ℕ}
    (h : CostBoundedStep w (base + largeSpaceWhp c U V w n_max) s prog s' r C)
    (hseed : SeedWhpMemRep base c U w n_max θ s'.mem)
    (hrep : CsrMemRep base c U V w n_max (csrStepOp c U n_max θ.bkt csr op).1 s'.mem)
    (hfr : s'.frontier = s.frontier)
    (hout : ∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) → s'.mem a = s.mem a)
    (hres : r = encodeOptRes (csrStepOp c U n_max θ.bkt csr op).2) :
    CsrStepOpSpec V w base θ csr op s prog :=
  ⟨h.clientState_eq ▸ hseed, h.clientState_eq ▸ hrep, h.clientState_eq ▸ hfr,
    h.clientResult_eq.trans hres, h.validProg, fun a ha => h.clientState_eq ▸ hout a ha⟩

/-- Writing a value `x < 2 ^ valBits V` at slot `idx` updates `vArr` in `CsrMemRep` while leaving
the header, bucket-start array, and quotient array unchanged. -/
private theorem CsrMemRep.writeVal {c U V w n_max base idx x : ℕ} {csr : CsrState} {mem : ℕ → ℕ}
    (hw : 0 < w) (hrep : CsrMemRep base c U V w n_max csr mem) (hidx : idx < n_max)
    (hx : x < 2 ^ valBits V) :
    CsrMemRep base c U V w n_max { csr with vArr := Function.update csr.vArr idx x }
      (writePacked (base + offValWhp c U w n_max) (valBits V) w mem idx x) := by
  obtain ⟨_, _, _, _, hhdr, hqv, hvf⟩ := csrSegBounds c U V w n_max
  obtain ⟨hmode, hfb, hqv_rep⟩ := hrep
  refine ⟨(writePacked_outside hw _ hidx _ (by
      dsimp only [hdrMode]
      omega)).trans hmode,
    fun b hb => (readPacked_writePacked_disjoint hw (Nat.lt_succ_of_le hb) hidx (by omega)).trans
      (hfb b hb),
    fun i hi => ⟨(readPacked_writePacked_disjoint hw hi hidx (by omega)).trans (hqv_rep i hi).1,
      readPacked_writePacked_update hw hx (hqv_rep i hi).2⟩⟩

/-- Postcondition of `csrAdjustBodyProg` after updating the `(quot, val)` arrays. -/
private structure CsrAdjustAfterQvSpec (c U V w n_max base b : ℕ) (θ : SeedWhp c U n_max)
    (csr : CsrState) (dec : Bool) (q' v' : ℕ → ℕ) (s s_mid : Memory.State) : Prop where
  validProg : ValidProg w (base + largeSpaceWhp c U V w n_max) s_mid
    (forRangeFoldProg csrAdjustBodyProg
      ⟨mkCsrRt c U V w n_max base, b, if dec then 1 else 0⟩ (numBucketsWhp n_max - b) ())
  seedRep : SeedWhpMemRep base c U w n_max θ
    ((Memory.spec 0).clientState s_mid (forRangeFoldProg csrAdjustBodyProg
      ⟨mkCsrRt c U V w n_max base, b, if dec then 1 else 0⟩ (numBucketsWhp n_max - b) ())).mem
  csrRep : CsrMemRep base c U V w n_max
    ⟨csrAdjustStarts b dec (numBucketsWhp n_max - b) csr.fbStart, q', v'⟩
    ((Memory.spec 0).clientState s_mid (forRangeFoldProg csrAdjustBodyProg
      ⟨mkCsrRt c U V w n_max base, b, if dec then 1 else 0⟩ (numBucketsWhp n_max - b) ())).mem
  frontier_eq : ((Memory.spec 0).clientState s_mid (forRangeFoldProg csrAdjustBodyProg
      ⟨mkCsrRt c U V w n_max base, b, if dec then 1 else 0⟩ (numBucketsWhp n_max - b) ())).frontier
    = s.frontier
  frame : ∀ a, (a < base ∨ base + largeSpaceWhp c U V w n_max ≤ a) →
    ((Memory.spec 0).clientState s_mid (forRangeFoldProg csrAdjustBodyProg
      ⟨mkCsrRt c U V w n_max base, b, if dec then 1 else 0⟩ (numBucketsWhp n_max - b) ())).mem a =
      s.mem a

/-- Run the `csrAdjustBodyProg` loop from a state `s_mid` differing from `s` only inside
`[offQuot, offPermAct)` and representing `(q', v')`, yielding the adjusted `CsrMemRep` and frame. -/
private theorem csrAdjust_after_qv {c U V w n_max base b : ℕ} {θ : SeedWhp c U n_max}
    {csr : CsrState} {s s_mid : Memory.State} {q' v' : ℕ → ℕ}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : CsrMemRep base c U V w n_max csr s.mem)
    (hmono : ∀ i j, i ≤ j → j ≤ numBucketsWhp n_max → csr.fbStart i ≤ csr.fbStart j)
    (hb_le : b ≤ numBucketsWhp n_max) (dec : Bool)
    (hN_dec : dec = true → csr.fbStart (numBucketsWhp n_max) ≤ n_max)
    (hN_inc : dec = false → csr.fbStart (numBucketsWhp n_max) < n_max)
    (hfr_mid : s_mid.frontier = s.frontier)
    (hqv_mid : CsrQVRep base c U V w n_max q' v' s_mid.mem)
    (hout_mid : ∀ a, (a < base + offQuotWhp c w n_max ∨ base + offPermAct c U V w n_max ≤ a) →
      s_mid.mem a = s.mem a) :
    CsrAdjustAfterQvSpec c U V w n_max base b θ csr dec q' v' s s_mid := by
  have ⟨_, hw, _, _, _, _, _, _⟩ := henv
  have ⟨hmode, hfb_rep, _⟩ := hrep
  obtain ⟨_, _, hfb_le, hhash_le, hhdr_le, hqv_le, hvf_le⟩ := csrSegBounds c U V w n_max
  have hpa : offPermAct c U V w n_max =
      offValWhp c U w n_max + packedWords n_max (valBits V) w := rfl
  have hadj := csrAdjustLoop_spec (b := b) (dec := dec) henv (numBucketsWhp n_max - b)
    csr.fbStart s_mid (by omega)
    (fun hd x hx => (hmono x _ hx le_rfl).trans (hN_dec hd))
    (fun hd x hx => (hmono x _ hx le_rfl).trans_lt (hN_inc hd))
    (fun x hx => (readPacked_congr hw (hidx := Nat.lt_succ_of_le hx) fun a ⟨ha1, _⟩ =>
      hout_mid a (.inr (by omega))).trans (hfb_rep x hx))
  have hagree : ∀ a, (a < base + offQuotWhp c w n_max ∨
      base + offFbStart c U V w n_max +
        packedWords (numBucketsWhp n_max + 1) (globalPtrBits n_max) w ≤ a) →
      ((Memory.spec 0).clientState s_mid (forRangeFoldProg csrAdjustBodyProg
        ⟨mkCsrRt c U V w n_max base, b, if dec then 1 else 0⟩
          (numBucketsWhp n_max - b) ())).mem a = s.mem a :=
    fun a ha => (hadj.frame a (by omega)).trans (hout_mid a (by omega))
  have hhdr_lt : base + hdrMode < base + offQuotWhp c w n_max := by
    dsimp only [hdrMode]
    omega
  exact ⟨hadj.validProg,
    SeedWhpMemRep.congr_hash hw (fun a _ ha2 => (hagree a (.inl ha2)).symm) hseed,
    ⟨(hagree _ (.inl hhdr_lt)).trans hmode, hadj.fbStart_eq,
      (csr_qv_congr hw hqv_mid fun a ha => hadj.frame a (.inl ha)).to_pairs⟩,
    hadj.frontier_eq.trans hfr_mid, fun a ha => hagree a (by omega)⟩

theorem csrStepOpGenProg_spec {c U V w n_max base : ℕ} {θ : SeedWhp c U n_max}
    {csr : CsrState} {dict : Dictionary.State U} {s : Memory.State}
    (henv : WhpLargeEnv c U V w n_max w base)
    (hseed : SeedWhpMemRep base c U w n_max θ s.mem)
    (hrep : CsrMemRep base c U V w n_max csr s.mem)
    (hv : ValidCsrState U V n_max (bktHash c U n_max θ.bkt) csr dict)
    (op : Dynamic.Op U) (hvalid : Dynamic.valid V n_max dict op) :
    CsrStepOpSpec V w base θ csr op s
      (csrStepOpGenProg (((mkWhpParams c U V w n_max, base), (encodeOpWhp op).1),
        (encodeOpWhp op).2)) := by
  have ⟨_, hw, _, _, hnU, hU, hV, _⟩ := henv
  have ⟨_, hadj, hN_le, _⟩ := hv
  have hvb := valBits_le_w hV
  have hseg := csrSegBounds c U V w n_max
  have ⟨_, hval_le, _, hhash_le, _, hqv_le, _⟩ := hseg
  set M := numBucketsWhp n_max
  set h1 := bktHash c U n_max θ.bkt
  set crt := mkCsrRt c U V w n_max base
  have hmono := fbStart_mono_of_adj hadj
  -- Shared prefix: split `u.val` into `(b, q_val)`, load `(lo, hi, N)`, and scan `[lo, hi)`.
  rcases op with u | ⟨u, v⟩ | u <;> dsimp only [encodeOpWhp] <;>
    unfold csrStepOpGenProg csrStepBodyProg <;>
    simp only [pure_bind, Nat.reduceEqDiff, ↓reduceIte] <;>
    obtain ⟨hpre_st, hpre_res, hpre_vp⟩ := csrPrefixGenProg_spec (u_val := u.val) henv hseed hrep hv
  all_goals
    have hpre := CostBoundedStep.mk (C := memoryCost _ s) hpre_st hpre_res le_rfl hpre_vp
    set b := feistelBucket (bWhp n_max) h1 u.val
    set q_val := keyQuotient (bWhp n_max) u.val
    have hb_lt : b < M := feistelBucket_lt (bWhp n_max) h1 u.val
    have hlo_hi : csr.fbStart b ≤ csr.fbStart (b + 1) := hadj b hb_lt
    set hi := csr.fbStart (b + 1)
    set N := csr.fbStart M
    have hhi_N : hi ≤ N := hmono (b + 1) M (by omega) le_rfl
    set f1 := csrScanRange csr.qArr (csr.fbStart b) q_val (hi - csr.fbStart b)
  -- Query branch: read `vArr[f1 - 1]` if found, otherwise return `(0, 0)`.
  · by_cases hf0 : f1 = 0
    · refine CsrStepOpSpec.of_run (hpre.bind (.if_pos rfl (.if_pos hf0 (.pure s _)))) hseed hrep
        rfl (fun _ _ => rfl) ?_
      simp [csrStepOp, csrQuery, h1, b, q_val, hi, f1, hf0, encodeOptRes]
    · obtain ⟨_, hlt_hi⟩ := csrScanRange_lt_of_ne_zero _ hf0
      have hidx : f1 - 1 < n_max := by omega
      have hval_eq := (CsrQVRep.of_csrMemRep hrep).val_eq _ hidx
      refine CsrStepOpSpec.of_run (hpre.bind (.if_pos rfl (.if_neg hf0
        ((CostBoundedStep.readPackedGen hw hidx (hseg.base_val_le base) hval_eq).bind
          (.pure s _))))) hseed hrep rfl (fun _ _ => rfl) ?_
      simp [csrStepOp, csrQuery, h1, b, q_val, hi, f1, hf0, encodeOptRes]
  -- Insert branch: either shift up + write `(q_val, v)` + increment starts, or overwrite `vArr`.
  · have hv_lt : v < V := hvalid.2
    by_cases hf0 : f1 = 0
    · have hN_lt : N < n_max := by
        rcases hvalid.1 with hlt_card | hsome
        · rwa [hv.bucket_and_dom_card.2] at hlt_card
        · have hnone : dict u = none := (csrQuery_spec hv u).symm.trans (ite_eq_left hf0)
          rw [hnone] at hsome
          cases hsome
      have hhi_lt : hi < n_max := hhi_N.trans_lt hN_lt
      have hsu := csrShiftLoop_spec (anchor := N) (up := true) henv (N - hi) csr.qArr csr.vArr s
        (fun _ _ => by omega) (fun _ _ => hN_lt) (fun _ h => by cases h)
        (CsrQVRep.of_csrMemRep hrep)
      have hsu_qv := hsu.qvRep
      simp only [↓reduceIte] at hsu_qv
      set s_su := (Memory.spec 0).clientState s
        (forRangeFoldProg csrShiftBodyProg ⟨crt, N, 1⟩ (N - hi) ())
      have hqv_wv := csrQVWrite_rep (x := q_val) (y := v) hw hsu_qv hhi_lt
        (keyQuotient_lt_two_pow_quotBitsWhp hnU u) (val_lt_two_pow_valBits hv_lt)
      set s_wv : Memory.State := ⟨csrQVWrite base c U V w n_max s_su.mem hi q_val v, s_su.frontier⟩
      have hadj_spec := csrAdjust_after_qv henv hseed hrep hmono hb_lt.le false
        (fun h => by cases h) (fun _ => hN_lt) (s_mid := s_wv) hsu.frontier_eq hqv_wv
        fun a ha => (csrQVWrite_outside hw hhi_lt ha).trans (hsu.frame a ha)
      exact CsrStepOpSpec.of_run (hpre.bind (.if_pos rfl (.if_pos hf0 (.if_pos hN_lt
        ((CostBoundedStep.of_validProg hsu.validProg).bind
        ((CostBoundedStep.writePackedGen hw ((Nat.sub_le _ _).trans (keyBits_le_w hU)) hhi_lt
          (hseg.base_quot_le base)).bind
        ((CostBoundedStep.writePackedGen hw hvb hhi_lt (hseg.base_val_le base)).bind
        ((CostBoundedStep.of_validProg hadj_spec.validProg).bind (.pure _ _)))))))))
        hadj_spec.seedRep
        (by simpa [csrStepOp, csrInsert, h1, b, q_val, hi, N, f1, hf0, M] using hadj_spec.csrRep)
        hadj_spec.frontier_eq hadj_spec.frame rfl
    · obtain ⟨_, hlt_hi⟩ := csrScanRange_lt_of_ne_zero _ hf0
      have hidx : f1 - 1 < n_max := by omega
      have hout : ∀ a, (a < base + offValWhp c U w n_max ∨
          base + offValWhp c U w n_max + packedWords n_max (valBits V) w ≤ a) →
          writePacked (base + offValWhp c U w n_max) (valBits V) w s.mem (f1 - 1) v a = s.mem a :=
        fun a ha => writePacked_outside hw _ hidx _ (by omega)
      exact CsrStepOpSpec.of_run (hpre.bind (.if_pos rfl (.if_neg hf0
        ((CostBoundedStep.writePackedGen hw hvb hidx (hseg.base_val_le base)).bind (.pure _ _)))))
        (SeedWhpMemRep.congr_hash hw (fun a _ ha2 => (hout a (.inl (by omega))).symm) hseed)
        (by simpa [csrStepOp, csrInsert, h1, b, q_val, hi, f1, hf0] using
          hrep.writeVal hw hidx (val_lt_two_pow_valBits hv_lt))
        rfl (fun a ha => hout a (by omega)) rfl
  -- Delete branch: shift down `(quot, val)` from `f1 - 1` and decrement subsequent starts.
  · by_cases hf0 : f1 = 0
    · exact CsrStepOpSpec.of_run (hpre.bind (.if_pos rfl (.if_pos hf0 (.pure s _)))) hseed
        (by simpa [csrStepOp, csrDelete, h1, b, q_val, hi, f1, hf0] using hrep) rfl
        (fun _ _ => rfl) rfl
    · obtain ⟨_, hlt_hi⟩ := csrScanRange_lt_of_ne_zero _ hf0
      set i₀ := f1 - 1
      have hi₀_lt_N : i₀ < N := by omega
      have hsd := csrShiftLoop_spec (anchor := i₀) (up := false) henv (N - 1 - i₀) csr.qArr
        csr.vArr s (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ => by omega)
        (CsrQVRep.of_csrMemRep hrep)
      have hsd_qv := hsd.qvRep
      simp only [Bool.false_eq_true, ↓reduceIte] at hsd_qv
      have hadj_spec := csrAdjust_after_qv henv hseed hrep hmono hb_lt.le true
        (fun _ => hN_le) (fun h => by cases h) hsd.frontier_eq hsd_qv hsd.frame
      exact CsrStepOpSpec.of_run (hpre.bind (.if_pos rfl (.if_neg hf0 (.if_pos hi₀_lt_N
        ((CostBoundedStep.of_validProg hsd.validProg).bind
        ((CostBoundedStep.of_validProg hadj_spec.validProg).bind (.pure _ _)))))))
        hadj_spec.seedRep
        (by simpa [csrStepOp, csrDelete, h1, b, q_val, hi, f1, hf0, i₀, N, M] using
          hadj_spec.csrRep)
        hadj_spec.frontier_eq hadj_spec.frame rfl

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
