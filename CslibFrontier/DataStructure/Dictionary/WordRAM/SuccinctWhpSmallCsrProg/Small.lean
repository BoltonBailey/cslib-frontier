/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpSmallCsrProg.Common
import CslibFrontier.DataStructure.Dictionary.WordRAM.SuccinctWhpFastBaseProg.Frame
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg

/-!
# Certified Small-Regime `Memory.Prog` Subroutines (`n_max < whpThreshold c`)

This module builds the parameter-free small-regime operation dispatcher `smallStepOpGenProg`
certified over `Basis.exact` (via `realize` and `forRangeFoldProg`), executing `smallQuery`,
`smallInsert`, and `smallDelete` in `≤ 4 * whpThreshold c + 16` (`O_c(1)`) worst-case memory
operations while preserving `SmallMemRep` and leaving memory outside
`[base, base + smallSpaceWhp U V w n_max)` untouched.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.smallStepOpGenProg`: certified small-regime
  `Memory.Prog` operation dispatcher.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.SmallStepOpSpec`: bundled postcondition for
  a small-regime operation program (`SmallMemRep`, frontier preservation, encoded result,
  `smallOpCostWhp` bound, `ValidProg`, and memory frame).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.realizes_smallStepOpGen`: parameter-free
  `Realizes .exact` certificate with zero local work.
* `Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp.smallStepOpGenProg_spec`: exact
  `SmallMemRep` refinement and `O_c(1)` cost specification for every valid `Dynamic.Op U`.

## Implementation notes

The 8-word runtime parameter bundle (`SmallRt`), scan loop environment (`SmallScanEnv`), and scan
accumulator (`SmallScanState`) are private `word_enc_structure`-encoded records so `realize`
handles them directly without nested product projections or `WhpCoreParams` live across branches.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.StateTransitionSpec (clientState_bind clientResult_bind)
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct

attribute [local irreducible] ValidProg
attribute [local valid_prog] validProg_pure validProg_bind validProg_ite
attribute [local simp] clientResult_pure_whp clientState_pure_whp

/-! ## Section 1: Small-Regime Runtime Bundle and Segment Bounds -/

/-- Compact 8-word runtime parameter bundle for small-regime operations. -/
private structure SmallRt where
  base : ℕ
  w : ℕ
  nMax : ℕ
  keyBits : ℕ
  valBits : ℕ
  offPres : ℕ
  offKeys : ℕ
  offVals : ℕ

private word_enc_structure encSmallRt : SmallRt where
  base : wordWords, w : wordWords, nMax : wordWords, keyBits : wordWords,
  valBits : wordWords, offPres : wordWords, offKeys : wordWords, offVals : wordWords

private instance : WordEncoding SmallRt := ⟨8, encSmallRt⟩

/-- Pure constructor for `SmallRt`. -/
private def mkSmallRt (U V w n_max base : ℕ) : SmallRt where
  base := base
  w := w
  nMax := n_max
  keyBits := keyBits U
  valBits := valBits V
  offPres := offSmallPres
  offKeys := offSmallKeys U w n_max
  offVals := offSmallVals U w n_max

/-- Parameter-free small-regime `SmallRt` envelope. -/
private def SmallRtEnvGen (w : ℕ) (srt : SmallRt) : Prop :=
  ∃ c U V w₀ n_max base,
    WhpSmallEnv c U V w₀ n_max w base ∧
    srt = mkSmallRt U V w₀ n_max base

/-- Extract `SmallRt` from `(cp, base)` in 0 memory operations. -/
@[irreducible] private def extractSmallRtGenProg : WhpCoreParams × ℕ → Memory.Prog SmallRt
  | (cp, base_in) => do
    let base ← pure base_in
    pure ⟨base, wpW cp, wpNMax cp, wpKeyBits cp, wpValBits cp,
      wpOffSmallPres cp, wpOffSmallKeys cp, wpOffSmallVals cp⟩

private theorem realizes_extractSmallRtGen :
    Realizes .exact extractSmallRtGenProg
      (WordEncoding.encode (α := WhpCoreParams × ℕ))
      (WordEncoding.encode (α := SmallRt))
      (fun _ _ _ => True)
      (fun _ _ => 0) := by
  unfold extractSmallRtGenProg
  realize

private theorem extractSmallRtGenProg_spec {c U V w n_max base : ℕ} (hsm : n_max < whpThreshold c)
    (s : Memory.State) :
    CostBoundedStep w (base + smallSpaceWhp U V w n_max) s
      (extractSmallRtGenProg (mkWhpCoreParams c U V w n_max, base)) s
      (mkSmallRt U V w n_max base) 0 := by
  unfold extractSmallRtGenProg mkSmallRt
  dsimp only
  rw [pure_bind, wp_small_w hsm, wp_small_nMax hsm, wp_small_keyBits hsm, wp_small_valBits hsm,
    wp_small_offPres hsm, wp_small_offKeys hsm, wp_small_offVals hsm]
  exact .pure s _

section SmallSafety

/-- Layout bounds and disjointness of the three packed small-regime segments (`present`, `keys`,
and `vals`). -/
private structure SmallSegBounds (U V w n_max : ℕ) : Prop where
  pres_le : offSmallPres + packedWords n_max 1 w ≤ smallSpaceWhp U V w n_max
  keys_le : offSmallKeys U w n_max + packedWords n_max (keyBits U) w ≤ smallSpaceWhp U V w n_max
  vals_le : offSmallVals U w n_max + packedWords n_max (valBits V) w ≤ smallSpaceWhp U V w n_max
  hdrMode_lt_pres : hdrMode < offSmallPres
  pres_le_keys : offSmallPres + packedWords n_max 1 w ≤ offSmallKeys U w n_max
  keys_le_vals : offSmallKeys U w n_max + packedWords n_max (keyBits U) w ≤ offSmallVals U w n_max

private theorem smallSegBounds (U V w n_max : ℕ) : SmallSegBounds U V w n_max := by
  have hend := smallOffsets_eq U V w n_max
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [hdrMode, offSmallVals, offSmallKeys, offSmallPres] at hend ⊢ <;>
    omega

private theorem SmallSegBounds.base_pres_le {U V w n_max : ℕ} (h : SmallSegBounds U V w n_max)
    (base : ℕ) :
    base + offSmallPres + packedWords n_max 1 w ≤ base + smallSpaceWhp U V w n_max := by
  linarith [h.pres_le]

private theorem SmallSegBounds.base_keys_le {U V w n_max : ℕ} (h : SmallSegBounds U V w n_max)
    (base : ℕ) :
    base + offSmallKeys U w n_max + packedWords n_max (keyBits U) w ≤
      base + smallSpaceWhp U V w n_max := by
  linarith [h.keys_le]

private theorem SmallSegBounds.base_vals_le {U V w n_max : ℕ} (h : SmallSegBounds U V w n_max)
    (base : ℕ) :
    base + offSmallVals U w n_max + packedWords n_max (valBits V) w ≤
      base + smallSpaceWhp U V w n_max := by
  linarith [h.vals_le]

private theorem small_packed_safe {c U V w n_max base off k idx : ℕ}
    (henv : WhpSmallEnv c U V w n_max w base) (hk : k ≤ w) (hidx : idx < n_max)
    (hend : off + packedWords n_max k w ≤ smallSpaceWhp U V w n_max) :
    ∃ N, w = w ∧ 0 < w ∧ k ≤ w ∧ idx < N ∧ Fits w (base + off + packedWords N k w) := by
  rcases henv with ⟨_, hw, _, hsm, _, _, _, hfit⟩
  rw [whpSpace, ite_eq_left hsm] at hfit
  exact ⟨n_max, rfl, hw, hk, hidx, by fits⟩

end SmallSafety

/-! ## Section 2: Small-Regime Linear Scan Loop -/

/-- Loop-invariant environment for `smallScanBodyProg`. -/
private structure SmallScanEnv where
  rt : SmallRt
  uVal : ℕ

private word_enc_structure encSmallScanEnv : SmallScanEnv where
  rt : encSmallRt, uVal : wordWords

private instance : WordEncoding SmallScanEnv := ⟨9, encSmallScanEnv⟩

/-- Accumulator for `smallScanBodyProg`: 1-based first matching slot and 1-based first free slot. -/
private structure SmallScanState where
  found : ℕ
  free : ℕ

private word_enc_structure encSmallScanState : SmallScanState where
  found : wordWords, free : wordWords

private instance : WordEncoding SmallScanState := ⟨2, encSmallScanState⟩

/-- Pure single-step transition matching `smallScanBodyProg`. -/
private def smallScanStateStep (p ki u_val i : ℕ) (st : SmallScanState) : SmallScanState :=
  if p != 0 then
    if ki == u_val && st.found == 0 then ⟨i + 1, st.free⟩ else st
  else
    if st.free == 0 then ⟨st.found, i + 1⟩ else st

/-- Single iteration of `smallScan` over slot `i`. -/
@[irreducible] private def smallScanBodyProg :
    (SmallScanEnv × ℕ) × SmallScanState → Memory.Prog SmallScanState
  | ((env, i), st) => do
    let srt := env.rt
    let one_v ← pure 1
    let zero_v ← pure 0
    let p ← readPackedGenProg (((srt.base, srt.offPres), (one_v, srt.w)), i)
    let ki ← readPackedGenProg (((srt.base, srt.offKeys), (srt.keyBits, srt.w)), i)
    let i1 ← pure (i + one_v)
    if p = zero_v then
      if st.free = zero_v then
        pure ⟨st.found, i1⟩
      else
        pure st
    else
      if ki = env.uVal then
        if st.found = zero_v then
          pure ⟨i1, st.free⟩
        else
          pure st
      else
        pure st

/-- Precondition invariant for a single step of `smallScanBodyProg`. -/
private structure SmallScanBodyInv (w : ℕ) (env : SmallScanEnv) (i : ℕ)
    (st : SmallScanState) : Prop where
  envValid : SmallRtEnvGen w env.rt
  idx_lt : i < env.rt.nMax
  found_le : st.found ≤ env.rt.nMax
  free_le : st.free ≤ env.rt.nMax

/-- Precondition for `smallScanBodyProg`. -/
private def SmallScanBodyPre (w : ℕ) : (SmallScanEnv × ℕ) × SmallScanState → Memory.State → Prop
  | ((env, i), st), _ => SmallScanBodyInv w env i st

private theorem memoryCost_smallScanBodyProg (d : (SmallScanEnv × ℕ) × SmallScanState)
    (s : Memory.State) :
    memoryCost (smallScanBodyProg d) s = 4 := by
  rcases d with ⟨⟨⟨srt, u_val⟩, i⟩, ⟨f1, free1⟩⟩
  prog_cost [smallScanBodyProg, memoryCost_readPackedGen, ite_self]

private theorem realizes_smallScanBody :
    Realizes .exact smallScanBodyProg WordEncoding.encode WordEncoding.encode
      SmallScanBodyPre (fun _ _ => 0) := by
  unfold smallScanBodyProg
  realize [realizes_readPackedGen]
  all_goals (
    rcases d with ⟨⟨⟨srt, u_val⟩, i⟩, ⟨f1, free1⟩⟩
    clear hwords hmem
    obtain ⟨⟨c, U, V, w₀, n_max, base, henv, rfl⟩, hi_lt, hf1_le, hfr1_le⟩ := h
    have ⟨_, hw, hw_eq, _, hnU, hU, _, _⟩ := henv
    subst hw_eq
    have hn_lt : n_max < 2 ^ w := hnU.trans_lt hU
    have hseg := smallSegBounds U V w n_max
    dsimp only [mkSmallRt] at *
    first
    | exact Nat.one_lt_two_pow hw.ne'
    | exact (by omega : i + 1 ≤ n_max).trans_lt hn_lt
    | exact small_packed_safe henv hw hi_lt hseg.pres_le
    | exact small_packed_safe henv (keyBits_le_w hU) hi_lt hseg.keys_le
  )

section SmallScanSpec

variable {c U V w n_max base u_val : ℕ}

private theorem smallScanBodyProg_step (i : ℕ) (st : SmallScanState) (s : Memory.State) :
    (Memory.spec 0).clientState s
        (smallScanBodyProg ((⟨mkSmallRt U V w n_max base, u_val⟩, i), st)) = s ∧
    (Memory.spec 0).clientResult s
        (smallScanBodyProg ((⟨mkSmallRt U V w n_max base, u_val⟩, i), st)) =
      smallScanStateStep
        (readPacked (base + offSmallPres) 1 w s.mem i)
        (readPacked (base + offSmallKeys U w n_max) (keyBits U) w s.mem i)
        u_val i st := by
  unfold smallScanBodyProg smallScanStateStep
  simp only [mkSmallRt, pure_bind, clientState_bind, clientResult_bind,
    clientState_readPackedGen, clientResult_readPackedGen]
  constructor
  · split_ifs <;> rfl
  · split_ifs <;> simp_all

/-- Bundled safety, result-bound, cost, and validity properties of the small-regime scan loop. -/
private structure SmallScanLoopSpec (U V w n_max base u_val : ℕ) (s : Memory.State) : Prop where
  safe : forRangeFoldSafe smallScanBodyProg SmallScanBodyPre w
    ⟨mkSmallRt U V w n_max base, u_val⟩ n_max ⟨0, 0⟩ s
  state_eq : (Memory.spec 0).clientState s
    (forRangeFoldProg smallScanBodyProg ⟨mkSmallRt U V w n_max base, u_val⟩ n_max ⟨0, 0⟩) = s
  found_le : ((Memory.spec 0).clientResult s
    (forRangeFoldProg smallScanBodyProg ⟨mkSmallRt U V w n_max base, u_val⟩ n_max ⟨0, 0⟩)).found ≤
      n_max
  free_le : ((Memory.spec 0).clientResult s
    (forRangeFoldProg smallScanBodyProg ⟨mkSmallRt U V w n_max base, u_val⟩ n_max ⟨0, 0⟩)).free ≤
      n_max
  memoryCost_eq : memoryCost
    (forRangeFoldProg smallScanBodyProg ⟨mkSmallRt U V w n_max base, u_val⟩ n_max ⟨0, 0⟩) s =
      4 * n_max
  validProg : ValidProg w (base + smallSpaceWhp U V w n_max) s
    (forRangeFoldProg smallScanBodyProg ⟨mkSmallRt U V w n_max base, u_val⟩ n_max ⟨0, 0⟩)

private theorem smallScanLoop_invariant (henv : WhpSmallEnv c U V w n_max w base)
    (s : Memory.State) : SmallScanLoopSpec U V w n_max base u_val s := by
  have ⟨_, hw, _, _, _, _, _, _⟩ := henv
  have hseg := smallSegBounds U V w n_max
  set env : SmallScanEnv := ⟨mkSmallRt U V w n_max base, u_val⟩
  let inv : ℕ → SmallScanState → Memory.State → Prop :=
    fun _ a t => t = s ∧ a.found ≤ n_max ∧ a.free ≤ n_max
  have h0 : inv 0 ⟨0, 0⟩ s := ⟨rfl, Nat.zero_le _, Nat.zero_le _⟩
  -- Step preservation: each slot read leaves memory untouched and keeps witnesses `≤ n_max`.
  have hstep : ∀ k < n_max, ∀ a t, inv k a t →
      SmallScanBodyPre w ((env, k), a) t ∧
        inv (k + 1) ((Memory.spec 0).clientResult t (smallScanBodyProg ((env, k), a)))
          ((Memory.spec 0).clientState t (smallScanBodyProg ((env, k), a))) := by
    rintro k hk ⟨f, fr⟩ t ⟨rfl, hf, hfr⟩
    obtain ⟨hst1, hres1⟩ := smallScanBodyProg_step (U := U) (V := V) (w := w)
      (n_max := n_max) (base := base) (u_val := u_val) k ⟨f, fr⟩ t
    refine ⟨⟨⟨c, U, V, w, n_max, base, henv, rfl⟩, hk, hf, hfr⟩, hst1, ?_⟩
    rw [hres1]
    dsimp only [smallScanStateStep]
    split_ifs <;> dsimp only <;> exact ⟨by omega, by omega⟩
  obtain ⟨hst, hr1, hr2⟩ := forRangeFoldProg_inv (body := smallScanBodyProg) (env := env)
    (n := n_max) (init := ⟨0, 0⟩) (s := s) inv h0 fun k hk a t hi => (hstep k hk a t hi).2
  refine ⟨forRangeFoldSafe_of_inv inv h0 hstep, hst, hr1, hr2,
    memoryCost_forRangeFoldProg_eq (fun _ _ t => memoryCost_smallScanBodyProg _ t) n_max ⟨0, 0⟩ s,
    ?_⟩
  -- History validity follows from read-only validity on each packed array read.
  unfold ValidProg
  intro hvm
  refine validHistory_forRangeFoldProg (fun _ _ t => t = s) rfl fun k hk a t ht => ?_
  subst ht
  refine ⟨?_, (smallScanBodyProg_step (U := U) (V := V) (w := w) (n_max := n_max)
    (base := base) (u_val := u_val) k a t).1⟩
  have hstep_vp : ValidProg w (base + smallSpaceWhp U V w n_max) t
      (smallScanBodyProg ((env, k), a)) := by
    unfold smallScanBodyProg
    simp only [pure_bind]
    valid_prog [validProg_readPacked hw hk (hseg.base_pres_le base),
      validProg_readPacked hw hk (hseg.base_keys_le base)]
  unfold ValidProg at hstep_vp
  exact hstep_vp hvm

private theorem smallScanLoop_result_eq {sm : SmallDictState} {s : Memory.State}
    (hrep : SmallMemRep base U V w n_max sm s.mem) :
    (Memory.spec 0).clientResult s
      (forRangeFoldProg smallScanBodyProg ⟨mkSmallRt U V w n_max base, u_val⟩ n_max ⟨0, 0⟩) =
      ⟨(smallScan sm u_val n_max).1, (smallScan sm u_val n_max).2⟩ := by
  obtain ⟨_, hslots⟩ := hrep
  exact (forRangeFoldProg_inv (body := smallScanBodyProg)
    (env := ⟨mkSmallRt U V w n_max base, u_val⟩) (n := n_max) (init := ⟨0, 0⟩) (s := s)
    (fun k a t => t = s ∧ a = ⟨(smallScan sm u_val k).1, (smallScan sm u_val k).2⟩) ⟨rfl, rfl⟩
    fun k hk a t ⟨ht, ha⟩ => by
      subst ht ha
      obtain ⟨hst1, hres1⟩ := smallScanBodyProg_step (U := U) (V := V) (w := w)
        (n_max := n_max) (base := base) (u_val := u_val) k
        ⟨(smallScan sm u_val k).1, (smallScan sm u_val k).2⟩ t
      obtain ⟨hpk, hkk, _⟩ := hslots k hk
      rw [hpk, hkk] at hres1
      refine ⟨hst1, hres1.trans ?_⟩
      dsimp only [smallScanStateStep, smallScan, smallScanStep]
      split_ifs <;> rfl).2

end SmallScanSpec

/-! ## Section 3: Small-Regime Operation Dispatcher and Specification -/

/-- Small-regime operation dispatcher (`d = (((cp, base), opTag), (u_val, v_val))`). -/
@[irreducible] def smallStepOpGenProg :
    ((WhpCoreParams × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((cp_base, opTag_in), (u_in, v_in)) => do
    let srt ← extractSmallRtGenProg cp_base
    let opTag ← pure opTag_in
    let u_val ← pure u_in
    let v_val ← pure v_in
    let zero_v ← pure 0
    let one_v ← pure 1
    let scanRes ← forRangeFoldProg smallScanBodyProg ⟨srt, u_val⟩ srt.nMax ⟨zero_v, zero_v⟩
    let f1 ← pure scanRes.found
    let free1 ← pure scanRes.free
    if opTag = zero_v then
      if f1 = zero_v then
        pure (zero_v, zero_v)
      else
        let idx ← pure (f1 - one_v)
        let val ← readPackedGenProg (((srt.base, srt.offVals), (srt.valBits, srt.w)), idx)
        pure (one_v, val)
    else if opTag = one_v then
      if f1 = zero_v then
        if free1 = zero_v then
          pure (zero_v, zero_v)
        else
          let idx ← pure (free1 - one_v)
          writePackedGenProg ((((srt.base, srt.offPres), (one_v, srt.w)), idx), one_v)
          writePackedGenProg ((((srt.base, srt.offKeys), (srt.keyBits, srt.w)), idx), u_val)
          writePackedGenProg ((((srt.base, srt.offVals), (srt.valBits, srt.w)), idx), v_val)
          pure (zero_v, zero_v)
      else
        let idx ← pure (f1 - one_v)
        writePackedGenProg ((((srt.base, srt.offVals), (srt.valBits, srt.w)), idx), v_val)
        pure (zero_v, zero_v)
    else
      if f1 = zero_v then
        pure (zero_v, zero_v)
      else
        let idx ← pure (f1 - one_v)
        writePackedGenProg ((((srt.base, srt.offPres), (one_v, srt.w)), idx), zero_v)
        pure (zero_v, zero_v)

theorem realizes_smallStepOpGen :
    Realizes .exact smallStepOpGenProg
      (WordEncoding.encode (α := ((WhpCoreParams × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (((cp, base), _), _) _ => WhpSmallEnvGen w cp base)
      (fun _ _ => 0) := by
  have hscan := realizes_forRangeFoldProg realizes_smallScanBody fun d s => by
    rw [memoryCost_smallScanBodyProg]
    decide
  unfold smallStepOpGenProg
  realize [realizes_extractSmallRtGen, hscan, realizes_readPackedGen,
      realizes_writePackedGen]
  all_goals
    rcases d with ⟨⟨⟨cp, base⟩, opTag⟩, u_val, v_val⟩
    clear hwords hmem
    dsimp only at h
    obtain ⟨c, U, V, w₀, n_max, henv, rfl⟩ := h
    have ⟨_, hw, hw_eq, hsm, _, hU, hV, _⟩ := henv
    subst hw_eq
  all_goals try exact Nat.one_lt_two_pow hw.ne'
  all_goals
    have hex := extractSmallRtGenProg_spec (c := c) (U := U) (V := V) (w := w)
      (n_max := n_max) (base := base) hsm s
    rw [hex.clientState_eq, hex.clientResult_eq] at *
    have hinv := smallScanLoop_invariant (u_val := u_val) henv s
    have hf1_le := hinv.found_le
    have hfr1_le := hinv.free_le
    have hseg := smallSegBounds U V w n_max
    dsimp only [mkSmallRt] at *
    first
    | exact hinv.safe
    | omega
    | exact small_packed_safe henv (valBits_le_w hV) (by omega) hseg.vals_le
    | exact small_packed_safe henv hw (by omega) hseg.pres_le
    | exact small_packed_safe henv (keyBits_le_w hU) (by omega) hseg.keys_le

section SmallMemUpdates

variable {base U V w n_max idx x : ℕ} {sm : SmallDictState} {mem : ℕ → ℕ}

/-- Writing presence bit `x < 2` at slot `idx` updates `present` in the small representation. -/
private theorem SmallMemRep.writePres (hw : 0 < w)
    (hrep : SmallMemRep base U V w n_max sm mem) (hidx : idx < n_max) (hx : x < 2 ^ 1) :
    SmallMemRep base U V w n_max { sm with present := Function.update sm.present idx x }
      (writePacked (base + offSmallPres) 1 w mem idx x) := by
  obtain ⟨_, _, _, hhdr, hpk, hkv⟩ := smallSegBounds U V w n_max
  exact ⟨(writePacked_outside hw _ hidx _ (by omega)).trans hrep.1, fun i hi =>
    ⟨readPacked_writePacked_update hw hx (hrep.2 i hi).1,
      (readPacked_writePacked_disjoint hw hi hidx (by omega)).trans (hrep.2 i hi).2.1,
      (readPacked_writePacked_disjoint hw hi hidx (by omega)).trans (hrep.2 i hi).2.2⟩⟩

/-- Writing key `x < 2 ^ keyBits U` at slot `idx` updates `keys` in the small representation. -/
private theorem SmallMemRep.writeKeys (hw : 0 < w)
    (hrep : SmallMemRep base U V w n_max sm mem) (hidx : idx < n_max) (hx : x < 2 ^ keyBits U) :
    SmallMemRep base U V w n_max { sm with keys := Function.update sm.keys idx x }
      (writePacked (base + offSmallKeys U w n_max) (keyBits U) w mem idx x) := by
  obtain ⟨_, _, _, hhdr, hpk, hkv⟩ := smallSegBounds U V w n_max
  exact ⟨(writePacked_outside hw _ hidx _ (by omega)).trans hrep.1, fun i hi =>
    ⟨(readPacked_writePacked_disjoint hw hi hidx (by omega)).trans (hrep.2 i hi).1,
      readPacked_writePacked_update hw hx (hrep.2 i hi).2.1,
      (readPacked_writePacked_disjoint hw hi hidx (by omega)).trans (hrep.2 i hi).2.2⟩⟩

/-- Writing value `x < 2 ^ valBits V` at slot `idx` updates `vals` in the small representation. -/
private theorem SmallMemRep.writeVals (hw : 0 < w)
    (hrep : SmallMemRep base U V w n_max sm mem) (hidx : idx < n_max) (hx : x < 2 ^ valBits V) :
    SmallMemRep base U V w n_max { sm with vals := Function.update sm.vals idx x }
      (writePacked (base + offSmallVals U w n_max) (valBits V) w mem idx x) := by
  obtain ⟨_, _, _, hhdr, hpk, hkv⟩ := smallSegBounds U V w n_max
  exact ⟨(writePacked_outside hw _ hidx _ (by omega)).trans hrep.1, fun i hi =>
    ⟨(readPacked_writePacked_disjoint hw hi hidx (by omega)).trans (hrep.2 i hi).1,
      (readPacked_writePacked_disjoint hw hi hidx (by omega)).trans (hrep.2 i hi).2.1,
      readPacked_writePacked_update hw hx (hrep.2 i hi).2.2⟩⟩

end SmallMemUpdates

/-- Postcondition of executing a small-regime operation `Memory.Prog` from memory state `s`:
the updated memory represents `smallStepPure n_max sm op`, the allocation frontier is preserved,
the return word encodes the pure `Option ℕ` result, at most `smallOpCostWhp c` memory operations
are issued, all accesses stay valid below `base + smallSpaceWhp U V w n_max`, and caller memory
outside `[base, base + smallSpaceWhp U V w n_max)` is untouched. -/
structure SmallStepOpSpec {U : ℕ} (c V w n_max base : ℕ) (sm : SmallDictState)
    (op : Dynamic.Op U) (s : Memory.State) (prog : Memory.Prog (ℕ × ℕ)) : Prop where
  /-- Final memory represents the updated small-regime dictionary state. -/
  memRep : SmallMemRep base U V w n_max (smallStepPure n_max sm op).1
    ((Memory.spec 0).clientState s prog).mem
  /-- Allocation frontier is preserved. -/
  frontier_eq : ((Memory.spec 0).clientState s prog).frontier = s.frontier
  /-- Return value matches `encodeOptRes` of the pure operation result. -/
  result_eq : (Memory.spec 0).clientResult s prog = encodeOptRes (smallStepPure n_max sm op).2
  /-- Worst-case memory operation count is bounded by `smallOpCostWhp c`. -/
  memoryCost_le : memoryCost prog s ≤ smallOpCostWhp c
  /-- Every memory access is valid within `[0, base + smallSpaceWhp U V w n_max)`. -/
  validProg : ValidProg w (base + smallSpaceWhp U V w n_max) s prog
  /-- Memory outside `[base, base + smallSpaceWhp U V w n_max)` is unchanged. -/
  frame : ∀ a, (a < base ∨ base + smallSpaceWhp U V w n_max ≤ a) →
    ((Memory.spec 0).clientState s prog).mem a = s.mem a

theorem smallStepOpGenProg_spec {c U V w n_max base : ℕ} {sm : SmallDictState}
    {dict : Dictionary.State U} {s : Memory.State}
    (henv : WhpSmallEnv c U V w n_max w base)
    (hrep : SmallMemRep base U V w n_max sm s.mem)
    (op : Dynamic.Op U) (hvalid : Dynamic.valid V n_max dict op) :
    SmallStepOpSpec c V w n_max base sm op s
      (smallStepOpGenProg (((mkWhpCoreParams c U V w n_max, base), (encodeOpWhp op).1),
        (encodeOpWhp op).2)) := by
  have ⟨_, hw, _, hsm, _, hU, hV, _⟩ := henv
  have hw1 : 1 ≤ w := hw
  have hseg := smallSegBounds U V w n_max
  have ⟨hpres_le, hkeys_le, hvals_le, _, _, _⟩ := hseg
  have hex := extractSmallRtGenProg_spec (c := c) (U := U) (V := V) (w := w)
    (n_max := n_max) (base := base) hsm s
  -- Shared scan step over all `n_max` slots.
  have hscan (u : ℕ) : (smallScan sm u n_max).1 ≤ n_max ∧ (smallScan sm u n_max).2 ≤ n_max ∧
      CostBoundedStep w (base + smallSpaceWhp U V w n_max) s
        (forRangeFoldProg smallScanBodyProg ⟨mkSmallRt U V w n_max base, u⟩ n_max ⟨0, 0⟩) s
        ⟨(smallScan sm u n_max).1, (smallScan sm u n_max).2⟩ (4 * n_max) := by
    have hinv := smallScanLoop_invariant (u_val := u) henv s
    have hres := smallScanLoop_result_eq (u_val := u) hrep
    exact ⟨(congrArg (·.found ≤ n_max) hres).mp hinv.found_le,
      (congrArg (·.free ≤ n_max) hres).mp hinv.free_le,
      hinv.state_eq, hres, hinv.memoryCost_eq.le, hinv.validProg⟩
  have hcost : ∀ k ≤ 12, 0 + (4 * n_max + k) ≤ smallOpCostWhp c := fun _ _ => by
    unfold smallOpCostWhp
    omega
  -- Reduce to constructing a `CostBoundedStep` witness for each operation branch.
  suffices ∃ s' r,
      CostBoundedStep w (base + smallSpaceWhp U V w n_max) s
        (smallStepOpGenProg (((mkWhpCoreParams c U V w n_max, base), (encodeOpWhp op).1),
          (encodeOpWhp op).2)) s' r (smallOpCostWhp c) ∧
      SmallMemRep base U V w n_max (smallStepPure n_max sm op).1 s'.mem ∧
      s'.frontier = s.frontier ∧
      r = encodeOptRes (smallStepPure n_max sm op).2 ∧
      (∀ a, (a < base ∨ base + smallSpaceWhp U V w n_max ≤ a) → s'.mem a = s.mem a) by
    obtain ⟨s', r, h, hrep', hfr, hres, hout⟩ := this
    exact ⟨h.clientState_eq ▸ hrep', h.clientState_eq ▸ hfr, h.clientResult_eq.trans hres,
      h.memoryCost_le, h.validProg, fun a ha => h.clientState_eq ▸ hout a ha⟩
  rcases op with u | ⟨u, v⟩ | u <;> dsimp only [encodeOpWhp, smallStepPure] <;>
    unfold smallStepOpGenProg <;> simp only [pure_bind, Nat.reduceEqDiff, ↓reduceIte]
  -- Query branch: read the matched slot's value if present.
  · obtain ⟨hf1, -, hsc⟩ := hscan u.val
    by_cases hf0 : (smallScan sm u.val n_max).1 = 0
    · exact ⟨_, _, .mono (hex.bind (hsc.bind (.if_pos hf0 (.pure s _)))) (hcost 0 (by omega)),
        hrep, rfl, by simp [smallQuery, hf0, encodeOptRes], fun _ _ => rfl⟩
    · have hidx : (smallScan sm u.val n_max).1 - 1 < n_max := by omega
      have ⟨_, hslots⟩ := hrep
      obtain ⟨_, _, hval_eq⟩ := hslots _ hidx
      exact ⟨_, _, .mono (hex.bind (hsc.bind (.if_neg hf0
        ((CostBoundedStep.readPackedGen hw hidx (hseg.base_vals_le base) hval_eq).bind
          (.pure s _))))) (hcost 2 (by omega)),
        hrep, rfl, by simp [smallQuery, hf0, encodeOptRes], fun _ _ => rfl⟩
  -- Insert branch: write a fresh slot or overwrite an existing slot's value.
  · have hv_lt : v < V := hvalid.2
    obtain ⟨hf1, hfr1, hsc⟩ := hscan u.val
    by_cases hf0 : (smallScan sm u.val n_max).1 = 0
    · by_cases hfr0 : (smallScan sm u.val n_max).2 = 0
      · exact ⟨_, _, .mono (hex.bind (hsc.bind (.if_pos hf0 (.if_pos hfr0 (.pure s _)))))
          (hcost 0 (by omega)), by simpa [smallInsert, hf0, hfr0] using hrep, rfl, rfl,
          fun _ _ => rfl⟩
      · have hidx : (smallScan sm u.val n_max).2 - 1 < n_max := by omega
        have hu_lt : u.val < 2 ^ keyBits U := u.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two U)
        exact ⟨_, _, .mono (hex.bind (hsc.bind (.if_pos hf0 (.if_neg hfr0
          ((CostBoundedStep.writePackedGen hw hw1 hidx (hseg.base_pres_le base)).bind
          ((CostBoundedStep.writePackedGen hw (keyBits_le_w hU) hidx (hseg.base_keys_le base)).bind
          ((CostBoundedStep.writePackedGen hw (valBits_le_w hV) hidx (hseg.base_vals_le base)).bind
            (.pure _ _)))))))) (hcost 12 le_rfl),
          by simpa [smallInsert, hf0, hfr0] using
            ((hrep.writePres hw hidx (by decide : 1 < 2 ^ 1)).writeKeys hw hidx hu_lt).writeVals
              hw hidx (val_lt_two_pow_valBits hv_lt),
          rfl, rfl, fun a ha => by
            dsimp only
            rw [writePacked_outside hw _ hidx _ (by omega),
              writePacked_outside hw _ hidx _ (by omega),
              writePacked_outside hw _ hidx _ (by omega)]⟩
    · have hidx : (smallScan sm u.val n_max).1 - 1 < n_max := by omega
      exact ⟨_, _, .mono (hex.bind (hsc.bind (.if_neg hf0
        ((CostBoundedStep.writePackedGen hw (valBits_le_w hV) hidx (hseg.base_vals_le base)).bind
          (.pure _ _))))) (hcost 4 (by omega)),
        by simpa [smallInsert, hf0] using hrep.writeVals hw hidx (val_lt_two_pow_valBits hv_lt),
        rfl, rfl, fun a ha => writePacked_outside hw _ hidx _ (by omega)⟩
  -- Delete branch: clear the presence bit if the key was found.
  · obtain ⟨hf1, -, hsc⟩ := hscan u.val
    by_cases hf0 : (smallScan sm u.val n_max).1 = 0
    · exact ⟨_, _, .mono (hex.bind (hsc.bind (.if_pos hf0 (.pure s _)))) (hcost 0 (by omega)),
        by simpa [smallDelete, hf0] using hrep, rfl, rfl, fun _ _ => rfl⟩
    · have hidx : (smallScan sm u.val n_max).1 - 1 < n_max := by omega
      exact ⟨_, _, .mono (hex.bind (hsc.bind (.if_neg hf0
        ((CostBoundedStep.writePackedGen hw hw1 hidx (hseg.base_pres_le base)).bind (.pure _ _)))))
        (hcost 4 (by omega)),
        by simpa [smallDelete, hf0] using hrep.writePres hw hidx (by decide : 0 < 2 ^ 1),
        rfl, rfl, fun a ha => writePacked_outside hw _ hidx _ (by omega)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp

end
