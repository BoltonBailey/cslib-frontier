/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort.Core
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.StreamFoldFinal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-!
# Bit-streaming framed-list prefilter (`prefilterFrames`)

Defines `FrameCheckState` and the bit-streaming prefilter `prefilterFrames`, which verifies in a
single streaming pass over a raw bitstring `raw` that `raw` consists of at most `maxCount`
complete `delimit u` blocks, each of payload length at most `maxBits`.

## Main definitions

* `Cslib.WordRAM.FrameCheckState`, `Cslib.WordRAM.encFrameCheckState`: streaming prefilter state
  and its framed tuple encoding.
* `Cslib.WordRAM.frameCheckStep`, `Cslib.WordRAM.frameCheckInit`, `Cslib.WordRAM.prefilterFrames`:
  single-bit transition, initial state, and bit-streaming frame prefilter.

## Main results

* `Cslib.WordRAM.prefilterFrames_encList`: completeness on valid `encList encBits L`.
* `Cslib.WordRAM.prefilterFrames_sound`: soundness on arbitrary bitstrings.
* `Cslib.WordRAM.frameCheckStep_polyTime`: polynomial-time step transition.
* `Cslib.WordRAM.computableInO_prefilterFrames`: quasilinear `MultiTapeTM.ComputableInOWithOutput`
  bound on
  `(maxBits, maxCount, raw)`.
-/

namespace Cslib.WordRAM

open Turing
open Turing.MultiTapeTM (encBits encBool encNat encProd encList delimit undelimit dropDelimited
  frames listMax length_encProd length_encList_le length_encNat_eq_size encBool_length_le_two
  le_listMax listMax_le encList_nil encList_cons encBits_apply delimit_cons frames_of_ne_nil
  pow_scale_le_of_pos)

/-- State of the bit-streaming prefilter checking that `raw` is a concatenation of at most
`maxCount` framed blocks of bit length at most `maxBits`. -/
public structure FrameCheckState where
  /-- Whether all processed bits so far obey the framing and bound constraints. -/
  ok : Bool
  /-- Whether the scanner is currently expecting the payload bit following a `true` marker. -/
  inMarker : Bool
  /-- Payload bit length accumulated in the current frame. -/
  curLen : ℕ
  /-- Number of completed frames seen so far. -/
  count : ℕ
  /-- Maximum permitted payload bit length per frame. -/
  maxBits : ℕ
  /-- Maximum permitted number of completed frames. -/
  maxCount : ℕ
  deriving DecidableEq

/-- Framed tuple encoding of `FrameCheckState`. -/
public enc_structure encFrameCheckState : FrameCheckState where
  ok : encBool, inMarker : encBool, curLen : encNat, count : encNat, maxBits : encNat,
  maxCount : encNat

/-- Single-bit transition of the framed-list length/count prefilter. -/
@[expose] public def frameCheckStep (st : FrameCheckState) (b : Bool) : FrameCheckState :=
  if !st.ok then st
  else if !st.inMarker then
    if b then { st with inMarker := true }
    else if st.count < st.maxCount then { st with curLen := 0, count := st.count + 1 }
    else { st with ok := false, curLen := 0 }
  else
    if st.curLen < st.maxBits then { st with inMarker := false, curLen := st.curLen + 1 }
    else { st with ok := false, inMarker := false, curLen := 0 }

/-- Initial state of the framed-list length/count prefilter. -/
@[expose] public def frameCheckInit (maxBits maxCount : ℕ) : FrameCheckState :=
  ⟨true, false, 0, 0, maxBits, maxCount⟩

/-- Bit-streaming prefilter checking that `raw` is a concatenation of at most `maxCount` complete
`delimit u` blocks, each with `u.length ≤ maxBits`. -/
@[expose] public def prefilterFrames (maxBits maxCount : ℕ) (raw : List Bool) : Bool :=
  let final := raw.foldl frameCheckStep (frameCheckInit maxBits maxCount)
  final.ok && !final.inMarker && decide (final.curLen = 0)

/-- Invariant preservation for `frameCheckStep`. -/
public theorem frameCheckStep_preserves (st : FrameCheckState) (b : Bool)
    (h1 : st.curLen ≤ st.maxBits) (h2 : st.count ≤ st.maxCount) :
    (frameCheckStep st b).curLen ≤ (frameCheckStep st b).maxBits ∧
      (frameCheckStep st b).count ≤ (frameCheckStep st b).maxCount ∧
      (frameCheckStep st b).maxBits = st.maxBits ∧
      (frameCheckStep st b).maxCount = st.maxCount := by
  unfold frameCheckStep
  split_ifs <;> simp_all

private theorem foldl_frameCheckStep_false (raw : List Bool) (st : FrameCheckState)
    (hok : st.ok = false) : (raw.foldl frameCheckStep st).ok = false := by
  induction raw generalizing st with
  | nil => exact hok
  | cons b t ih =>
    rw [List.foldl_cons, show frameCheckStep st b = st by simp [frameCheckStep, hok]]
    exact ih st hok

private theorem foldl_frameCheckStep_frame (u : List Bool) (cur count maxBits maxCount : ℕ)
    (hu : cur + u.length ≤ maxBits) (hc : count < maxCount) :
    (delimit u).foldl frameCheckStep ⟨true, false, cur, count, maxBits, maxCount⟩ =
      ⟨true, false, 0, count + 1, maxBits, maxCount⟩ := by
  induction u generalizing cur with
  | nil => simp [delimit, frameCheckStep, hc]
  | cons b t ih =>
    rw [delimit_cons, List.foldl_cons, List.foldl_cons]
    have hlt : cur < maxBits := by
      simp only [List.length_cons] at hu
      omega
    simp only [frameCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false, hlt]
    exact ih (cur + 1) (by
      simp only [List.length_cons] at hu
      omega)

/-- Completeness of `prefilterFrames` on valid `encList`. -/
public theorem prefilterFrames_encList {maxBits maxCount : ℕ} (L : List (List Bool))
    (hlen : L.length ≤ maxCount) (helem : ∀ u ∈ L, u.length ≤ maxBits) :
    prefilterFrames maxBits maxCount (encList encBits L) = true := by
  have haux : ∀ (xs : List (List Bool)) (c : ℕ),
      c + xs.length ≤ maxCount → (∀ u ∈ xs, u.length ≤ maxBits) →
      (encList encBits xs).foldl frameCheckStep ⟨true, false, 0, c, maxBits, maxCount⟩ =
        ⟨true, false, 0, c + xs.length, maxBits, maxCount⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro _ _ _
      simp [encList_nil]
    | cons u rest ih =>
      intro c hc hel
      rw [encList_cons, encBits_apply, List.foldl_append]
      rw [foldl_frameCheckStep_frame u 0 c maxBits maxCount
        (by simpa using hel u (List.mem_cons_self ..)) (by simp at hc; omega),
        ih (c + 1) (by simp at hc; omega) fun v hv => hel v (List.mem_cons_of_mem _ hv)]
      congr 1
      simp only [List.length_cons]
      omega
  unfold prefilterFrames frameCheckInit
  rw [haux L 0 (by omega) helem]
  simp

private theorem prefilterFrames_sound_aux : ∀ (n : ℕ) (raw : List Bool), raw.length ≤ n →
    ∀ (cur count maxBits maxCount : ℕ), cur ≤ maxBits → count ≤ maxCount →
    (raw.foldl frameCheckStep ⟨true, false, cur, count, maxBits, maxCount⟩).ok = true →
    (raw.foldl frameCheckStep ⟨true, false, cur, count, maxBits, maxCount⟩).inMarker = false →
    (raw.foldl frameCheckStep ⟨true, false, cur, count, maxBits, maxCount⟩).curLen = 0 →
    (frames raw).length + count ≤ maxCount ∧ (∀ u ∈ frames raw, u.length ≤ maxBits) ∧
      (raw ≠ [] → cur + (undelimit raw).length ≤ maxBits)
  | 0, [], _, _, count, _, _, _, hcnt, _, _, _ =>
    ⟨by simp [hcnt], fun _ hu => by simp at hu, fun h => absurd rfl h⟩
  | 0, _ :: _, hraw, _, _, _, _, _, _, _, _, _ => by simp at hraw
  | _ + 1, [], _, _, count, _, _, _, hcnt, _, _, _ =>
    ⟨by simp [hcnt], fun _ hu => by simp at hu, fun h => absurd rfl h⟩
  | n + 1, false :: rest, hraw, cur, count, maxBits, maxCount, hcur, hcnt, hok, hmark, hlen => by
    rw [List.foldl_cons] at hok hmark hlen
    simp only [frameCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false] at hok hmark hlen
    by_cases hc : count < maxCount
    · simp only [hc, ↓reduceIte] at hok hmark hlen
      obtain ⟨h1, h2, _⟩ := prefilterFrames_sound_aux n rest (by simp at hraw; omega)
        0 (count + 1) maxBits maxCount (Nat.zero_le _) (by omega) hok hmark hlen
      rw [frames_of_ne_nil (List.cons_ne_nil false rest)]
      simp only [undelimit, dropDelimited, List.length_cons, List.mem_cons]
      exact ⟨by omega, fun u hu => hu.elim (fun h => h ▸ Nat.zero_le _) (h2 u),
        fun _ => by simp [hcur]⟩
    · simp only [hc, ↓reduceIte] at hok
      rw [foldl_frameCheckStep_false rest _ rfl] at hok
      cases hok
  | _ + 1, [true], _, _, _, _, _, _, _, _, hmark, _ => by simp [frameCheckStep] at hmark
  | n + 1, true :: b1 :: rest', hraw, cur, count, maxBits, maxCount, hcur, hcnt, hok, hmark,
      hlen => by
    rw [List.foldl_cons, List.foldl_cons] at hok hmark hlen
    simp only [frameCheckStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false] at hok hmark hlen
    by_cases hlt : cur < maxBits
    · simp only [hlt, ↓reduceIte] at hok hmark hlen
      have hne : rest' ≠ [] := by
        rintro rfl
        simp at hlen
      obtain ⟨h1, h2, h3⟩ := prefilterFrames_sound_aux n rest' (by simp at hraw; omega)
        (cur + 1) count maxBits maxCount (by omega) hcnt hok hmark hlen
      have hunf := h3 hne
      have hfr := frames_of_ne_nil hne
      rw [frames_of_ne_nil (List.cons_ne_nil true (b1 :: rest'))]
      simp only [undelimit, dropDelimited]
      refine ⟨by rw [hfr] at h1; simpa only [List.length_cons] using h1, fun u hu => ?_,
        fun _ => by simp only [List.length_cons]; omega⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · simp only [List.length_cons]
        omega
      · exact h2 u (hfr ▸ List.mem_cons_of_mem _ hu')
    · simp only [hlt, ↓reduceIte] at hok
      rw [foldl_frameCheckStep_false rest' _ rfl] at hok
      cases hok

/-- Soundness of `prefilterFrames` on arbitrary bitstrings. -/
public theorem prefilterFrames_sound {maxBits maxCount : ℕ} {raw : List Bool}
    (h : prefilterFrames maxBits maxCount raw = true) :
    (frames raw).length ≤ maxCount ∧ ∀ u ∈ frames raw, u.length ≤ maxBits := by
  unfold prefilterFrames frameCheckInit at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  obtain ⟨h1, h2, _⟩ := prefilterFrames_sound_aux raw.length raw le_rfl 0 0 maxBits maxCount
    (Nat.zero_le _) (Nat.zero_le _) h.1.1 h.1.2 h.2
  exact ⟨by omega, h2⟩

/-- Encoded length upper bound on `FrameCheckState`. -/
public theorem length_encFrameCheckState_le (st : FrameCheckState) :
    (encFrameCheckState st).length ≤ 4 * ((encNat st.curLen).length + (encNat st.count).length +
      (encNat st.maxBits).length + (encNat st.maxCount).length + 6) := by
  rw [encFrameCheckState_apply, encFrameCheckStateFields, length_encProd, length_encProd,
    length_encProd, length_encProd, length_encProd]
  have := encBool_length_le_two st.ok
  have := encBool_length_le_two st.inMarker
  dsimp only
  omega

/-- `frameCheckStep` is computable in polynomial time. -/
public theorem frameCheckStep_polyTime :
    MultiTapeTM.ComputableInPolyTime (fun p : FrameCheckState × Bool => frameCheckStep p.1 p.2)
      (encProd encFrameCheckState encBool) encFrameCheckState := by
  open MultiTapeTM.ComputableInPolyTime in
  have hst := fst encFrameCheckState encBool
  have hb := snd encFrameCheckState encBool
  have hok := encFrameCheckState_ok_polyTime hst
  have hmk := encFrameCheckState_inMarker_polyTime hst
  have hcl := encFrameCheckState_curLen_polyTime hst
  have hct := encFrameCheckState_count_polyTime hst
  have hmb := encFrameCheckState_maxBits_polyTime hst
  have hmc := encFrameCheckState_maxCount_polyTime hst
  have hbr1 := hb.ite' (encFrameCheckState_mk_polyTime hok (const true) hcl hct hmb hmc)
    ((binary_lt' hct hmc).ite'
      (encFrameCheckState_mk_polyTime hok hmk (const 0) (binary_add' hct (const 1)) hmb hmc)
      (encFrameCheckState_mk_polyTime (const false) hmk (const 0) hct hmb hmc))
  have hbr2 := (binary_lt' hcl hmb).ite'
    (encFrameCheckState_mk_polyTime hok (const false) (binary_add' hcl (const 1)) hct hmb hmc)
    (encFrameCheckState_mk_polyTime (const false) (const false) (const 0) hct hmb hmc)
  exact ((bool_not.comp hok).ite' hst ((bool_not.comp hmk).ite' hbr1 hbr2)).of_enc_eq
    fun ⟨st, b⟩ => congrArg encFrameCheckState (by
      rcases st with ⟨ok, mk, cur, cnt, mb, mc⟩
      cases ok <;> cases mk <;> cases b <;> simp [frameCheckStep])

private theorem frameCheckStep_foldl_encLen_le (mb mc : ℕ) (l : List Bool) :
    (encFrameCheckState (l.foldl frameCheckStep (frameCheckInit mb mc))).length ≤
      16 * (mb.size + mc.size + 1) + 16 := by
  have hpres : ∀ (xs : List Bool) (s : FrameCheckState),
      s.curLen ≤ s.maxBits → s.count ≤ s.maxCount →
      (xs.foldl frameCheckStep s).curLen ≤ s.maxBits ∧
      (xs.foldl frameCheckStep s).count ≤ s.maxCount ∧
      (xs.foldl frameCheckStep s).maxBits = s.maxBits ∧
      (xs.foldl frameCheckStep s).maxCount = s.maxCount := by
    intro xs
    induction xs with
    | nil =>
      intro s h1 h2
      exact ⟨h1, h2, rfl, rfl⟩
    | cons b t ih =>
      intro s h1 h2
      rw [List.foldl_cons]
      obtain ⟨a1, a2, a3, a4⟩ := frameCheckStep_preserves s b h1 h2
      obtain ⟨b1, b2, b3, b4⟩ := ih _ a1 a2
      exact ⟨a3 ▸ b1, a4 ▸ b2, b3.trans a3, b4.trans a4⟩
  obtain ⟨hc1, hc2, hm1, hm2⟩ := hpres l (frameCheckInit mb mc) (Nat.zero_le _) (Nat.zero_le _)
  have hl := length_encFrameCheckState_le (l.foldl frameCheckStep (frameCheckInit mb mc))
  rw [hm1, hm2] at hl
  have h1 : (encNat (l.foldl frameCheckStep (frameCheckInit mb mc)).curLen).length ≤ mb.size := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_size hc1
  have h2 : (encNat (l.foldl frameCheckStep (frameCheckInit mb mc)).count).length ≤ mc.size := by
    rw [length_encNat_eq_size]
    exact Nat.size_le_size hc2
  have h3 := length_encNat_eq_size mb
  have h4 := length_encNat_eq_size mc
  dsimp only [frameCheckInit] at hl h1 h2 ⊢
  omega

/-- Quasilinear `MultiTapeTM.ComputableInOWithOutput` bound for `prefilterFrames` on
`(maxBits, maxCount, raw)`. -/
public theorem computableInO_prefilterFrames :
    ∃ d : ℕ, MultiTapeTM.ComputableInOWithOutput
      (fun q : (ℕ × ℕ) × List Bool => prefilterFrames q.1.1 q.1.2 q.2)
      (encProd (encProd encNat encNat) encBits) encBool
      (fun q => (encProd (encProd encNat encNat) encBits q).length +
        (q.2.length + 1) * (q.1.1.size + q.1.2.size + 1) ^ d)
      (fun q => (encProd (encProd encNat encNat) encBits q).length +
        (q.2.length + 1) * (q.1.1.size + q.1.2.size + 1) ^ d) := by
  let natStep (p : FrameCheckState × ℕ) : FrameCheckState :=
    frameCheckStep p.1 (decide (p.2 = 1))
  have hnatStep : MultiTapeTM.ComputableInPolyTime natStep
      (encProd encFrameCheckState encNat) encFrameCheckState := by
    open MultiTapeTM.ComputableInPolyTime in
    exact frameCheckStep_polyTime.comp ((fst _ _).prod (decide_eq' (snd _ _) (const 1)))
  obtain ⟨df, hf⟩ := MultiTapeTM.ComputableInOWithOutput.listFoldl natStep hnatStep
  have hfold_eq : ∀ (s₀ : FrameCheckState) (raw : List Bool),
      (raw.map Bool.toNat).foldl (fun s a => natStep (s, a)) s₀ = raw.foldl frameCheckStep s₀ := by
    intro s₀ raw
    induction raw generalizing s₀ with
    | nil => rfl
    | cons b t ih => cases b <;> simp [natStep, ih]
  have hfin : MultiTapeTM.ComputableInPolyTime (fun fin : FrameCheckState =>
      fin.ok && !fin.inMarker && decide (fin.curLen = 0)) encFrameCheckState encBool := by
    open MultiTapeTM.ComputableInPolyTime in
    exact bool_and' (bool_and' (encFrameCheckState_ok_polyTime id')
      (bool_not.comp (encFrameCheckState_inMarker_polyTime id')))
      (decide_eq' (encFrameCheckState_curLen_polyTime id') (const 0))
  obtain ⟨dfin, _, hfin_deg⟩ := hfin.exists_degree
  let encIn := encProd (encProd encNat encNat) encBits
  have h1 := MultiTapeTM.ComputableInOWithOutput.fst (encProd encNat encNat) encBits
  have hinit :
    MultiTapeTM.ComputableInOWithOutput (fun q : (ℕ × ℕ) × List Bool => frameCheckInit q.1.1 q.1.2)
      encIn encFrameCheckState (fun q => (encIn q).length) (fun q => (encIn q).length) :=
    (encFrameCheckState_mk_inO (MultiTapeTM.ComputableInOWithOutput.const true)
      (MultiTapeTM.ComputableInOWithOutput.const false)
        (MultiTapeTM.ComputableInOWithOutput.const 0)
      (MultiTapeTM.ComputableInOWithOutput.const 0)
      ((MultiTapeTM.ComputableInOWithOutput.fst encNat encNat).comp_linear h1)
      ((MultiTapeTM.ComputableInOWithOutput.snd encNat encNat).comp_linear h1)).weaken_same
      32 fun _ => by dsimp only [encIn]; omega
  have hnats := MultiTapeTM.ComputableInOWithOutput.bitsToNats.comp_linear
    (MultiTapeTM.ComputableInOWithOutput.snd (encProd encNat encNat) encBits)
  let D := max df dfin + 2
  refine ⟨D, ((hfin_deg.inO.comp (hf.comp (hinit.prod hnats))).of_enc_eq fun q =>
    congrArg encBool (by
      dsimp only [Function.comp_apply, prefilterFrames]
      simp only [hfold_eq])).weaken_same (64 * 64 ^ D + 64) fun q => ?_⟩
  dsimp only [Function.comp_apply]
  set W := q.1.1.size + q.1.2.size + 1
  set L := q.2.map Bool.toNat
  have hW1 : 1 ≤ W := Nat.succ_pos _
  have hmax_st : listMax (fun j => (encFrameCheckState
      ((L.take j).foldl (fun s a => natStep (s, a)) (frameCheckInit q.1.1 q.1.2))).length)
      (List.range (L.length + 1)) ≤ 16 * W + 16 :=
    listMax_le fun j _ => by
      dsimp only [L]
      rw [← List.map_take, hfold_eq]
      exact frameCheckStep_foldl_encLen_le q.1.1 q.1.2 _
  have hmax_el : listMax (fun a => (encNat a).length) L ≤ 1 :=
    listMax_le fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      cases b <;> decide
  have hfin_st : (encFrameCheckState (L.foldl (fun s a => natStep (s, a))
      (frameCheckInit q.1.1 q.1.2))).length ≤ 16 * W + 16 := by
    dsimp only [L]
    rw [hfold_eq]
    exact frameCheckStep_foldl_encLen_le q.1.1 q.1.2 q.2
  have hpow_df := pow_scale_le_of_pos (c := 64) (D := D) (d := df) (by decide) hW1
    (by dsimp only [D]; omega) (by omega : listMax (fun j => (encFrameCheckState
      ((L.take j).foldl (fun s a => natStep (s, a)) (frameCheckInit q.1.1 q.1.2))).length)
      (List.range (L.length + 1)) + listMax (fun a => (encNat a).length) L + 1 ≤ 64 * W)
  have hpow_fin := pow_scale_le_of_pos (c := 64) (D := D) (d := dfin) (by decide) hW1
    (by dsimp only [D]; omega) (by omega : (encFrameCheckState
      (L.foldl (fun s a => natStep (s, a)) (frameCheckInit q.1.1 q.1.2))).length + 1 ≤ 64 * W)
  have hpair_len : (encProd encFrameCheckState (encList encNat)
      (frameCheckInit q.1.1 q.1.2, L)).length ≤ 32 * W + 33 + 3 * q.2.length := by
    rw [length_encProd]
    dsimp only
    have h1 := frameCheckStep_foldl_encLen_le q.1.1 q.1.2 []
    have h2 := length_encList_le encNat L (b := 1) fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
      cases b <;> decide
    have hL : L.length = q.2.length := List.length_map _
    dsimp only [List.foldl_nil] at h1
    omega
  have hq2_le : q.2.length ≤ (encIn q).length := by
    dsimp only [encIn]
    rw [length_encProd, encBits_apply]
    omega
  have hW_N : W ≤ (q.2.length + 1) * W ^ D :=
    (Nat.le_self_pow (by dsimp only [D]; omega) W).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hterm1 : (L.length + 1) * (listMax (fun j => (encFrameCheckState
      ((L.take j).foldl (fun s a => natStep (s, a)) (frameCheckInit q.1.1 q.1.2))).length)
      (List.range (L.length + 1)) + listMax (fun a => (encNat a).length) L + 1) ^ df ≤
      64 ^ D * ((q.2.length + 1) * W ^ D) :=
    (Nat.mul_le_mul (by rw [List.length_map] : L.length + 1 ≤ q.2.length + 1) hpow_df).trans_eq
      (by ring)
  have hterm2 := hpow_fin.trans
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega : 0 < q.2.length + 1)))
  have h64pos : 1 ≤ 64 ^ D := Nat.one_le_pow _ _ (by decide)
  dsimp only [encIn] at hq2_le ⊢
  nlinarith

end Cslib.WordRAM
