/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

-- ValPerm.OpenPath transitively exports CslibFrontier.Init, ValPerm.SlotDecode, and ValPerm.Common
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.OpenPath
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg.Cost

/-!
# Disjoint-Cycle Pass and Top-Level Two-Pass Value Permutation (`ValPerm.TwoPass`)

Part 2 of the zero-extra-`V`-bit in-place value-routing layer toward `#5349` ([LiLiangYuZhou2024],
[arXiv:2310.20536v1, Section 5](https://arxiv.org/html/2310.20536v1#S5)). Completes
`ValPerm.OpenPath` with the internal Pass 2 disjoint-cycle rotation (`3 * len` flat iterations,
`cost ≤ 366 * len`, using a single buffered `saved` register) and assembles the top-level
procedure `twoPassValPermProg` (`cost ≤ 618 * len`):

1. **`done`-bitmap initialization**: clears `done[0 .. len - 1]` via
   `SeedSampleBase.zeroBucketLoopProg` (`cost ≤ 4 * len`).
2. **Pass 1 open-path resolution**: resolves all acyclic chains backward via
   `ValPerm.openPathLoopProg` (`cost ≤ 248 * len`).
3. **Pass 2 disjoint-cycle rotation**: scans `k = 0 .. len - 1` for undone cycle entries, copies
   self-loops directly via `copySlotDoneProg`, and rotates multi-node cycles forward along `next`
   using `readOldSlotProg` and `writeNewAndDoneProg` (`cost ≤ 366 * len`).

Note on parallel implementation: `Cslib.DataStructure.Dictionary.WordRAM.ValPerm.Cycle` proves
Pass 2 and top-level composition over separate word-aligned `BitPackedArray`s. This module shares
the storage-independent `CycleState` loop record (via `WordRAM.ValPerm.Common`) and
`Cslib.ForMathlib.Finset.card_filter_insert_of_off`, while operating on arbitrary sub-word bit
slices packed inside a single shared bitstream `e.streamBase`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.twoPassValPermProg`:
  top-level zero-extra-`V`-bit in-place value permutation program (`cost ≤ 618 * e.len`).
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.TwoPassValPermPre`:
  realizability safety precondition for `twoPassValPermProg`, discharged by
  `twoPassValPerm_spec`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.TwoPassValPermPost`:
  postcondition bundle certifying frontier preservation, well-formedness, relocation of every
  item's initial value to `newOff i`, and bitstream framing.

## Main results

* `realizes_twoPassValPerm`: uniform parameter-free `Realizes .exact` (`work = 0`) certificate
  for `twoPassValPermProg`.
* `twoPassValPerm_spec`: end-to-end `Memory.FramedTriple` (`cost ≤ 618 * e.len`) correctness and
  framing specification for `twoPassValPermProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.ValPerm
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase

/-! ## Section 1: Internal Pass 2 Cycle-Following Loop -/

private def cycleStepProg : ValPermEnv × CycleState → Memory.Prog CycleState
  | (e, st) =>
    if st.mode = 0 then
      if st.k < e.len then do
        let d ← readBitsAtGenProg ⟨e.streamBase, e.doneBitOff + st.k, 1, e.w⟩
        if d = 1 then pure ⟨0, st.k + 1, st.start, st.pending, st.cur, st.saved⟩
        else do
          let nxtEnc ← readBitsAtGenProg
            ⟨e.streamBase, e.nextBitOff + st.k * e.ptrBits, e.ptrBits, e.w⟩
          if nxtEnc = 0 then pure ⟨0, st.k + 1, st.start, st.pending, st.cur, st.saved⟩
          else do
            let nxt := nxtEnc - 1
            if nxt = st.k then do
              copySlotDoneProg (e, st.k)
              pure ⟨0, st.k + 1, st.start, st.pending, st.cur, st.saved⟩
            else do
              let sv ← readOldSlotProg (e, st.k)
              pure ⟨1, st.k, st.k, st.k, nxt, sv⟩
      else do
        let _ ← readBitsAtGenProg ⟨e.streamBase, 0, 1, e.w⟩
        pure st
    else if st.cur = st.start then do
      writeNewAndDoneProg ((e, st.pending), st.saved)
      pure ⟨0, st.start + 1, st.start, st.pending, st.cur, st.saved⟩
    else do
      let tmp ← readOldSlotProg (e, st.cur)
      writeNewAndDoneProg ((e, st.pending), st.saved)
      let nxtEnc ← readBitsAtGenProg
        ⟨e.streamBase, e.nextBitOff + st.cur * e.ptrBits, e.ptrBits, e.w⟩
      if nxtEnc = 0 then pure ⟨0, st.start + 1, st.start, st.cur, st.cur, tmp⟩
      else pure ⟨1, st.start, st.start, st.cur, nxtEnc - 1, tmp⟩

private def CycleStepPre (w : ℕ) : ValPermEnv × CycleState → Memory.State → Prop
  | (e, st), s =>
    ∃ totalBits, ValPermLayout w totalBits e s ∧
      ValPermSlotsBounded w totalBits e s.mem ∧
      (st.mode = 0 → st.k ≤ e.len) ∧
      (st.mode ≠ 0 → st.start < e.len ∧ st.pending < e.len ∧ st.cur < e.len)

private theorem cycleStep_coord_fits {w : ℕ} {e : ValPermEnv} {st : CycleState}
    (hwords : ∀ i, Fits w (WordEncoding.encode (e, st) i)) :
    e.len < 2 ^ w ∧ e.ptrBits < 2 ^ w ∧ e.nextBitOff < 2 ^ w ∧ e.doneBitOff < 2 ^ w ∧
    st.mode < 2 ^ w ∧ st.k < 2 ^ w ∧ st.start < 2 ^ w ∧ st.pending < 2 ^ w ∧
    st.cur < 2 ^ w ∧ st.saved < 2 ^ w :=
  have he (i : Fin 35) : Fits w (WordEncoding.encode e i) :=
    appendWords_castAdd (WordEncoding.encode (α := ValPermEnv))
      (WordEncoding.encode (α := CycleState)) (e, st) i ▸ hwords (Fin.castAdd 6 i)
  have hs (j : Fin 6) : Fits w (WordEncoding.encode st j) :=
    appendWords_natAdd (WordEncoding.encode (α := ValPermEnv))
      (WordEncoding.encode (α := CycleState)) (e, st) j ▸ hwords (Fin.natAdd 35 j)
  ⟨he 0, he 6, he 7, he 9, hs 0, hs 1, hs 2, hs 3, hs 4, hs 5⟩

private theorem readOld_state {w tb idx : ℕ} {e : ValPermEnv} {s : Memory.State}
    (hl : ValPermLayout w tb e s) (hslots : ValPermSlotsBounded w tb e s.mem)
    (hlt : idx < e.len) :
    (Memory.spec 0).clientState s (readOldSlotProg (e, idx)) = s := by
  obtain ⟨_, _, _, hst, -, -, _, ht⟩ :=
    (readOldSlot_framedTriple hl hlt (hslots ⟨idx, hlt⟩).1).exists_eq
  exact hst.trans ht

private theorem writeNewAndDone_fr {w tb idx val : ℕ} {e : ValPermEnv} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hl : ValPermLayout w tb e s)
    (hslots : ValPermSlotsBounded w tb e s.mem) (hlt : idx < e.len) :
    ((Memory.spec 0).clientState s (writeNewAndDoneProg ((e, idx), val))).frontier =
      s.frontier := by
  obtain ⟨_, _, _, hst, -, -, _, rfl⟩ :=
    (writeNewAndDone_framedTriple (val := val) hwf hl hlt (hslots ⟨idx, hlt⟩).2).exists_eq
  rw [hst]

private theorem cycle_nextRead_pre {w tb idx : ℕ} {e : ValPermEnv} {s s' : Memory.State}
    (hl : ValPermLayout w tb e s) (hfr : s.frontier ≤ s'.frontier) (hlt : idx < e.len) :
    BitAccessPre w ⟨e.dec.pool.streamBase, e.nextBitOff + idx * e.ptrBits, e.ptrBits, w⟩ s' ∧
    e.nextBitOff + idx * e.ptrBits + e.ptrBits ≤ tb :=
  ⟨⟨tb, rfl, lt_of_lt_of_le hl.decLayout.descFieldBits_pos hl.decLayout.descFieldBits_le,
    hl.ptrBits_le, by stride_omega [hl.next_le, hl.ptrBits_pos],
    hl.decLayout.streamEnd_le_frontier.trans hfr⟩,
    by stride_omega [hl.next_le]⟩

private theorem realizes_cycleStep : Realizes .exact cycleStepProg
    (WordEncoding.encode (α := ValPermEnv × CycleState))
    (WordEncoding.encode (α := CycleState)) CycleStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_readOldSlot, realizes_writeNewAndDone,
    realizes_copySlotDone]
  all_goals
    rcases d with ⟨e, st⟩
    dsimp only at *
    obtain ⟨tb, hl, hslots, hm0, hm1⟩ := h
    have hdl := hl.decLayout
    have hew : e.w = w := hdl.pool_valid.hw
    have hw : 0 < w := lt_of_lt_of_le hdl.descFieldBits_pos hdl.descFieldBits_le
    have h1_lt : 1 < 2 ^ w := Nat.one_lt_two_pow hw.ne'
    have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
    have htb_pos : 0 < tb := lt_of_le_of_lt (Nat.zero_le _) hdl.pool_valid.hval_pos
    have hpow_pb : 2 ^ e.ptrBits ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hl.ptrBits_le
    obtain ⟨hlen_w, hpb_w, hnx_w, hdn_w, hsm_w, hsk_w, hss_w, hsp_w, hsc_w, hsv_w⟩ :=
      cycleStep_coord_fits hwords
    simp only [ValPermEnv.w, ValPermEnv.streamBase,
      clientState_readBitsAtGenProg, clientResult_readBitsAtGenProg, hew] at *
    by_cases hmode : st.mode = 0
    · first
      | contradiction
      | (by_cases hlt : st.k < e.len
         · first
           | contradiction
           | (have hbd := (cycle_nextRead_pre hl le_rfl hlt).2
              have hnx0_lt : readBitsAt e.dec.pool.streamBase (e.nextBitOff + st.k * e.ptrBits)
                  e.ptrBits w s.mem < 2 ^ w := (readBitsAt_lt _ _ _ _ _).trans_le hpow_pb
              first
              | exact copySlotDonePre_of_slots hl le_rfl hslots hlt
              | exact readOldSlotPre_of_slots hl le_rfl hslots hlt
              | exact (cycle_nextRead_pre hl le_rfl hlt).1
              | exact ⟨tb, rfl, hw, Nat.succ_le_of_lt hw,
                  lt_of_lt_of_le (Nat.add_lt_add_left hlt _) hl.done_le, hdl.streamEnd_le_frontier⟩
              | (refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero ?_)
                 omega)
              | fits [hbd, hnx0_lt, hlt, hl.done_le, hdl.fit_totalBits, hl.fit_three_len, hpow_pb,
                  h1_lt, hw_lt, hlen_w, hpb_w, hnx_w, hdn_w, hsm_w, hsk_w, hss_w, hsp_w, hsc_w,
                  hsv_w])
         · first
           | contradiction
           | exact ⟨tb, rfl, hw, Nat.succ_le_of_lt hw, htb_pos, hdl.streamEnd_le_frontier⟩
           | fits [hdl.fit_totalBits, hl.done_le, hl.fit_three_len, h1_lt, hw_lt, hlen_w, hpb_w,
               hnx_w, hdn_w, hsm_w, hsk_w, hss_w, hsp_w, hsc_w, hsv_w])
    · first
      | contradiction
      | (obtain ⟨hs, hp, hc⟩ := hm1 hmode
         try rw [readOld_state hl hslots hc] at *
         have hbd := (cycle_nextRead_pre hl le_rfl hc).2
         have hnx_lt := (readBitsAt_lt e.dec.pool.streamBase (e.nextBitOff + st.cur * e.ptrBits)
           e.ptrBits w ((Memory.spec 0).clientState s
             (writeNewAndDoneProg ((e, st.pending), st.saved))).mem).trans_le hpow_pb
         first
         | exact writeNewSlotPre_of_slots hl le_rfl hslots hp
         | exact readOldSlotPre_of_slots hl le_rfl hslots hc
         | exact (cycle_nextRead_pre hl (writeNewAndDone_fr hmem hl hslots hp).ge hc).1
         | (refine Nat.succ_le_of_lt (Nat.pos_of_ne_zero ?_)
            omega)
         | fits [hbd, hdl.fit_totalBits, hl.fit_three_len, hnx_lt, hs, hp, hc, h1_lt, hw_lt,
             hlen_w, hpb_w, hnx_w, hdn_w, hsm_w, hsk_w, hss_w, hsp_w, hsc_w, hsv_w])

private def cycleLoopProg : (ValPermEnv × CycleState) × ℕ → Memory.Prog CycleState :=
  fun ((e, st), fuel) => iterate cycleStepProg e fuel st

private theorem realizes_cycleLoop : Realizes .exact cycleLoopProg
    (WordEncoding.encode (α := (ValPermEnv × CycleState) × ℕ))
    (WordEncoding.encode (α := CycleState))
    (fun w ((e, st), fuel) s => iterationSafe cycleStepProg CycleStepPre w e fuel st s)
    (fun _ _ => 0) :=
  Realizes.iterate₀ (WordEncoding.encode (α := ValPermEnv))
    (WordEncoding.encode (α := CycleState)) realizes_cycleStep fun ⟨e, st⟩ s => by
      have hwp := memoryCost_writeNewSlotProg_pos e st.pending st.saved s
      have hrp := memoryCost_readOldSlotProg_pos e st.cur s
      dsimp only [cycleStepProg]
      split_ifs <;> prog_cost [writeNewAndDoneProg, memoryCost_readBitsAtGenProg]

/-! ## Section 2: Internal Pass 2 Loop Invariant and Correctness -/

private structure CycleMode1 (e : ValPermEnv) (nextFn : Fin e.len → Option (Fin e.len))
    (origVal : Fin e.len → ℕ) (st : CycleState) (mem : ℕ → ℕ) : Prop where
  start_lt : st.start < e.len
  pending_lt : st.pending < e.len
  cur_lt : st.cur < e.len
  k_eq : st.k = st.start
  pending_undone : readDone e mem st.pending = 0
  next_pending : nextFn ⟨st.pending, pending_lt⟩ = some ⟨st.cur, cur_lt⟩
  saved_eq : st.saved = origVal ⟨st.pending, pending_lt⟩
  self_ne : st.pending = st.start → st.cur ≠ st.start
  start_done : st.pending ≠ st.start → readDone e mem st.start = 1
  edges : ∀ i j : Fin e.len, nextFn i = some j →
    ((j = ⟨st.pending, pending_lt⟩ ∨ readDone e mem j.val = 1) ↔
      (j = ⟨st.start, start_lt⟩ ∨ readDone e mem i.val = 1))

private structure CycleInv (w : ℕ) (e : ValPermEnv) (newOff : Fin e.len → ℕ)
    (nextFn : Fin e.len → Option (Fin e.len)) (origVal : Fin e.len → ℕ)
    (st : CycleState) (mem : ℕ → ℕ) : Prop where
  mode_valid : st.mode = 0 ∨ st.mode = 1
  k_le : st.k ≤ e.len
  mem_inv : ValPermMemInv w e newOff nextFn origVal mem
  tails_all_done : ∀ j : Fin e.len, nextFn j = none → readDone e mem j.val = 1
  done_lt_k : ∀ j : Fin e.len, j.val < st.k → readDone e mem j.val = 1
  mode0_edges : st.mode = 0 → ∀ i j : Fin e.len, nextFn i = some j →
    (readDone e mem i.val = 1 ↔ readDone e mem j.val = 1)
  mode1_state : st.mode = 1 → CycleMode1 e nextFn origVal st mem

private def cyclePot (e : ValPermEnv) (st : CycleState) (mem : ℕ → ℕ) : ℕ :=
  st.k + (if st.mode = 1 then 1 else 0) +
    2 * ((Finset.univ : Finset (Fin e.len)).filter fun j => readDone e mem j.val = 1).card

private theorem cyclePot_lt_of_active {w : ℕ} {e : ValPermEnv} {newOff : Fin e.len → ℕ}
    {nextFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {st : CycleState} {mem : ℕ → ℕ}
    (hinv : CycleInv w e newOff nextFn origVal st mem)
    (hact : ¬(st.mode = 0 ∧ st.k = e.len)) : cyclePot e st mem < 3 * e.len := by
  have hkl := hinv.k_le
  have hcf : (Finset.univ : Finset (Fin e.len)).card = e.len := Finset.card_fin e.len
  rcases hinv.mode_valid with hm0 | hm1
  · have h1 := lt_of_le_of_ne hkl fun h => hact ⟨hm0, h⟩
    have h2 := Finset.card_filter_le Finset.univ fun j : Fin e.len => readDone e mem j.val = 1
    rw [cyclePot, hm0, ite_eq_right Nat.zero_ne_one]
    omega
  · have hm := hinv.mode1_state hm1
    have h2 := Finset.card_lt_card ((Finset.filter_ssubset
      (s := (Finset.univ : Finset (Fin e.len))) (p := fun j => readDone e mem j.val = 1)).mpr
      ⟨⟨st.pending, hm.pending_lt⟩, Finset.mem_univ _,
        fun h => Nat.zero_ne_one (hm.pending_undone.symm.trans h)⟩)
    rw [cyclePot, hm1, ite_eq_left rfl]
    omega

private theorem readDone_mark_eq_one {e : ValPermEnv} {m₀ m₁ : ℕ → ℕ} {x j : Fin e.len}
    (hdm : ∀ i : Fin e.len, readDone e m₁ i.val = if i = x then 1 else readDone e m₀ i.val) :
    readDone e m₁ j.val = 1 ↔ j = x ∨ readDone e m₀ j.val = 1 := by
  rw [hdm j]
  by_cases hj : j = x
  · rw [ite_eq_left hj]
    exact ⟨fun _ => Or.inl hj, fun _ => rfl⟩
  · rw [ite_eq_right hj]
    exact ⟨Or.inr, fun h => h.resolve_left hj⟩

private theorem readDone_mark_of_old {e : ValPermEnv} {m₀ m₁ : ℕ → ℕ} {x j : Fin e.len}
    (hdm : ∀ i : Fin e.len, readDone e m₁ i.val = if i = x then 1 else readDone e m₀ i.val)
    (h : readDone e m₀ j.val = 1) : readDone e m₁ j.val = 1 :=
  (readDone_mark_eq_one hdm).mpr (Or.inr h)

private theorem next_eq_iff {len : ℕ} {nF pF : Fin len → Option (Fin len)}
    (hg : WordRAM.ValPermGraph len nF pF) {p c i j : Fin len}
    (hpc : nF p = some c) (hij : nF i = some j) : i = p ↔ j = c :=
  ⟨fun h => Option.some.inj ((h ▸ hij).symm.trans hpc), fun h => hg.next_inj (h ▸ hij) hpc⟩

private theorem cyclePot_markDone {e : ValPermEnv} {st st' : CycleState} {m₀ m₁ : ℕ → ℕ}
    {x : Fin e.len} (hk : st.k ≤ st'.k)
    (hdm : ∀ j : Fin e.len, readDone e m₁ j.val = if j = x then 1 else readDone e m₀ j.val)
    (hx0 : readDone e m₀ x.val = 0) :
    min (3 * e.len) (cyclePot e st m₀ + 1) ≤ cyclePot e st' m₁ := by
  have hcard : (Finset.univ.filter fun j : Fin e.len => readDone e m₁ j.val = 1).card =
      (Finset.univ.filter fun j : Fin e.len => readDone e m₀ j.val = 1).card + 1 :=
    Cslib.ForMathlib.Finset.card_filter_insert_of_off _ (Finset.mem_univ x)
      (hx0 ▸ Nat.zero_ne_one) ((hdm x).trans (ite_eq_left rfl))
      fun i _ hi => by rw [hdm i, ite_eq_right hi]
  refine (min_le_right _ _).trans ?_
  dsimp only [cyclePot]
  split_ifs <;> omega

private theorem cyclePot_inc_same {e : ValPermEnv} {st st' : CycleState} {mem : ℕ → ℕ}
    (h : st.k + (if st.mode = 1 then 1 else 0) + 1 ≤
      st'.k + (if st'.mode = 1 then 1 else 0)) :
    min (3 * e.len) (cyclePot e st mem + 1) ≤ cyclePot e st' mem := by
  refine (min_le_right _ _).trans ?_
  dsimp only [cyclePot]
  omega

private theorem readBit_ft {w totalBits : ℕ} {e : ValPermEnv} {bitOff width : ℕ} {s : Memory.State}
    (hl : ValPermLayout w totalBits e s) (hpos : bitOff < totalBits) :
    Memory.FramedTriple w s (readBitsAtGenProg ⟨e.streamBase, bitOff, width, e.w⟩) 2 ∅
      fun r t => r = readBitsAt e.streamBase bitOff width e.w s.mem ∧ t = s := by
  have hdl := hl.decLayout
  have hew := hdl.pool_valid.hw
  have hr := readBitsAtGenProg_framedTriple (s := s) (a := ⟨e.streamBase, bitOff, width, e.w⟩)
    hew (lt_of_lt_of_le hdl.descFieldBits_pos hdl.descFieldBits_le) hpos hdl.streamEnd_le_frontier
  dsimp only at hr
  simpa only [hew, ValPermEnv.w] using hr

private theorem readNext_ft {w totalBits : ℕ} {e : ValPermEnv} {s : Memory.State}
    (hl : ValPermLayout w totalBits e s) {idx : ℕ} (hlt : idx < e.len) :
    Memory.FramedTriple w s
      (readBitsAtGenProg ⟨e.streamBase, e.nextBitOff + idx * e.ptrBits, e.ptrBits, e.w⟩) 2 ∅
      fun r t =>
        r = readBitsAt e.streamBase (e.nextBitOff + idx * e.ptrBits) e.ptrBits e.w s.mem ∧
        t = s :=
  readBit_ft hl (by stride_omega [hl.next_le, hl.ptrBits_pos])

private theorem nextFn_eq_some_of_undone {w totalBits : ℕ} {e : ValPermEnv}
    {oldCode newCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {mem : ℕ → ℕ}
    (htails : ∀ j : Fin e.len, nextFn j = none → readDone e mem j.val = 1)
    (hmeta : ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn mem)
    (x : Fin e.len) (hx0 : readDone e mem x.val = 0) :
    ∃ nxt : Fin e.len, nextFn x = some nxt ∧
      readBitsAt e.streamBase (e.nextBitOff + x.val * e.ptrBits) e.ptrBits e.w mem = nxt.val + 1 ∧
      readBitsAt e.streamBase (e.nextBitOff + x.val * e.ptrBits) e.ptrBits e.w mem ≠ 0 := by
  cases hnf : nextFn x with
  | none => exact absurd ((htails x hnf).symm.trans hx0) Nat.one_ne_zero
  | some nxt =>
    have hnx := hmeta.next_eq x
    rw [hnf, readNext, finSuccEquiv_symm_some, Fin.val_succ] at hnx
    exact ⟨nxt, rfl, hnx, hnx.symm ▸ Nat.succ_ne_zero nxt.val⟩

private theorem old_ok_of_mode0 {w : ℕ} {e : ValPermEnv} {newOff : Fin e.len → ℕ}
    {nextFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ} {mem : ℕ → ℕ}
    (hmem : ValPermMemInv w e newOff nextFn origVal mem)
    (hedges : ∀ i j : Fin e.len, nextFn i = some j →
      (readDone e mem i.val = 1 ↔ readDone e mem j.val = 1))
    {j : Fin e.len} (hj0 : readDone e mem j.val = 0) :
    readOldSlotVal e mem j.val = origVal j :=
  hmem.old_ok j fun i hi => (hmem.done_bit i).resolve_right fun hi1 =>
    absurd (((hedges i j hi).mp hi1).symm.trans hj0) Nat.one_ne_zero

private theorem origVal_lt_of_mode0 {w : ℕ} {e : ValPermEnv} {newOff : Fin e.len → ℕ}
    {nextFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ} {mem : ℕ → ℕ}
    (hfresh : e.freshValLow < 2 ^ e.valLowBits)
    (hmem : ValPermMemInv w e newOff nextFn origVal mem)
    (hedges : ∀ i j : Fin e.len, nextFn i = some j →
      (readDone e mem i.val = 1 ↔ readDone e mem j.val = 1))
    (j : Fin e.len) : origVal j < 2 ^ e.valLowBits :=
  (hmem.done_bit j).elim
    (fun hj0 => old_ok_of_mode0 hmem hedges hj0 ▸ readOldSlotVal_lt hfresh mem j.val)
    (fun hj1 => hmem.new_ok j hj1 ▸ readBitsAt_lt _ _ _ _ _)

private abbrev CycleStepPost (w : ℕ) (e : ValPermEnv) (newOff : Fin e.len → ℕ)
    (nextFn : Fin e.len → Option (Fin e.len)) (origVal : Fin e.len → ℕ)
    (st : CycleState) (s : Memory.State) (st' : CycleState) (s' : Memory.State) : Prop :=
  s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
  CycleInv w e newOff nextFn origVal st' s'.mem ∧
  min (3 * e.len) (cyclePot e st s.mem + 1) ≤ cyclePot e st' s'.mem ∧
  (∀ off width, valPermFramePred e newOff off width →
    readBitsAt e.streamBase off width w s'.mem =
      readBitsAt e.streamBase off width w s.mem)

private theorem cycleStepPost_to_mode0 {w : ℕ} {e : ValPermEnv} {newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {st : CycleState} {s s₁ : Memory.State} {start pending cur saved : ℕ} {x c : Fin e.len}
    (hinv : CycleInv w e newOff nextFn origVal st s.mem) (hk : st.k < e.len)
    (hwp : ValPermWritePost w e newOff nextFn origVal x s s₁)
    (hx0 : readDone e s.mem x.val = 0) (hk1 : readDone e s₁.mem st.k = 1)
    (hg : WordRAM.ValPermGraph e.len nextFn prevFn) (hxc : nextFn x = some c)
    (hedges : ∀ i j : Fin e.len, nextFn i = some j →
      ((j = x ∨ readDone e s.mem j.val = 1) ↔ (j = c ∨ readDone e s.mem i.val = 1))) :
    CycleStepPost w e newOff nextFn origVal st s ⟨0, st.k + 1, start, pending, cur, saved⟩ s₁ :=
  ⟨hwp.frontier_eq, hwp.wf,
    ⟨Or.inl rfl, hk, hwp.mem_inv,
      fun j hnj => readDone_mark_of_old hwp.done_eq (hinv.tails_all_done j hnj),
      fun j hj => if hjk : j.val = st.k then hjk ▸ hk1
        else readDone_mark_of_old hwp.done_eq
          (hinv.done_lt_k j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjk)),
      fun _ i j hij => by
        rw [readDone_mark_eq_one hwp.done_eq, readDone_mark_eq_one hwp.done_eq,
          next_eq_iff hg hxc hij]
        exact (hedges i j hij).symm,
      fun h => absurd h Nat.zero_ne_one⟩,
    cyclePot_markDone (Nat.le_succ st.k) hwp.done_eq hx0, hwp.frame⟩

private theorem cycleStepPost_to_mode1 {w : ℕ} {e : ValPermEnv} {newOff : Fin e.len → ℕ}
    {nextFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {st : CycleState} {s s₁ : Memory.State} {start pending cur saved : ℕ}
    (hfr : s₁.frontier = s.frontier) (hwf : Memory.WellFormed w s₁) (hk : start ≤ e.len)
    (hmem : ValPermMemInv w e newOff nextFn origVal s₁.mem)
    (htails : ∀ j : Fin e.len, nextFn j = none → readDone e s₁.mem j.val = 1)
    (hdone : ∀ j : Fin e.len, j.val < start → readDone e s₁.mem j.val = 1)
    (hm1 : CycleMode1 e nextFn origVal ⟨1, start, start, pending, cur, saved⟩ s₁.mem)
    (hpot : min (3 * e.len) (cyclePot e st s.mem + 1) ≤
      cyclePot e ⟨1, start, start, pending, cur, saved⟩ s₁.mem)
    (hfm : ∀ off width, valPermFramePred e newOff off width →
      readBitsAt e.streamBase off width w s₁.mem = readBitsAt e.streamBase off width w s.mem) :
    CycleStepPost w e newOff nextFn origVal st s ⟨1, start, start, pending, cur, saved⟩ s₁ :=
  ⟨hfr, hwf, ⟨Or.inr rfl, hk, hmem, htails, hdone, fun h => absurd h Nat.one_ne_zero, fun _ => hm1⟩,
    hpot, hfm⟩

private theorem cycleStep_mode0_ft {w totalBits k start pending cur saved : ℕ} {e : ValPermEnv}
    {oldCode newCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s) (hl : ValPermLayout w totalBits e s)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn)
    (hmeta : ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn s.mem)
    (hinv : CycleInv w e newOff nextFn origVal ⟨0, k, start, pending, cur, saved⟩ s.mem) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    Memory.FramedTriple w s (cycleStepProg (e, ⟨0, k, start, pending, cur, saved⟩)) 122 S
      (CycleStepPost w e newOff nextFn origVal ⟨0, k, start, pending, cur, saved⟩ s) := by
  dsimp only [cycleStepProg]
  rw [ite_eq_left (rfl : (0 : ℕ) = 0)]
  by_cases hk : k < e.len
  · rw [ite_eq_left hk]
    have hr_dn := readBit_ft (width := 1) hl (lt_of_lt_of_le (Nat.add_lt_add_left hk _) hl.done_le)
    rcases hinv.mem_inv.done_bit ⟨k, hk⟩ with hd0 | hd1
    · have hd_ne : readBitsAt e.streamBase (e.doneBitOff + k) 1 e.w s.mem ≠ 1 :=
        fun h => Nat.zero_ne_one (hd0.symm.trans h)
      have hr_nx := readNext_ft hl hk
      obtain ⟨nxt, hnf, hnx_eq, hnx_ne⟩ :=
        nextFn_eq_some_of_undone hinv.tails_all_done hmeta ⟨k, hk⟩ hd0
      have hold_k := old_ok_of_mode0 hinv.mem_inv (hinv.mode0_edges rfl) hd0
      obtain ⟨_, _, -, -, hcp_eq, -, hwp⟩ :=
        (copySlotDone_spec ⟨k, hk⟩ hwf hl hg hmeta hold_k hinv.mem_inv).exists_eq
      have hro := readOldSlot_framedTriple hl hk (slotsBounded_of_meta hmeta ⟨k, hk⟩).1
      have hed := fun i j h => or_congr_right (a := j = ⟨k, hk⟩) (hinv.mode0_edges rfl i j h).symm
      framed_triple [ite_eq_right hd_ne, ite_eq_right hnx_ne, hnx_eq, Nat.add_sub_cancel]
      · exact cycleStepPost_to_mode0 hinv hk hwp hd0
          ((hwp.done_eq ⟨k, hk⟩).trans (ite_eq_left rfl)) hg.graph
          ((Fin.ext (by assumption) : nxt = ⟨k, hk⟩) ▸ hnf) hed
      · exact cycleStepPost_to_mode1 rfl hwf hinv.k_le hinv.mem_inv hinv.tails_all_done
          hinv.done_lt_k ⟨hk, hk, nxt.isLt, rfl, hd0, hnf, hold_k, fun _ => by assumption,
            fun h => absurd rfl h, hed⟩ (cyclePot_inc_same le_rfl) fun _ _ _ => rfl
    · have hd1' : readBitsAt e.streamBase (e.doneBitOff + k) 1 e.w s.mem = 1 := hd1
      framed_triple [ite_eq_left hd1']
      exact ⟨rfl, hwf, ⟨Or.inl rfl, hk, hinv.mem_inv, hinv.tails_all_done,
        fun j hj => if h : j.val = k then h ▸ hd1
          else hinv.done_lt_k j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) h),
        hinv.mode0_edges, (absurd · Nat.zero_ne_one)⟩, cyclePot_inc_same le_rfl, fun _ _ _ => rfl⟩
  · rw [ite_eq_right hk]
    have hr_dum := readBit_ft (bitOff := 0) (width := 1) hl
      (lt_of_le_of_lt (Nat.zero_le _) hl.decLayout.pool_valid.hval_pos)
    framed_triple
    refine ⟨rfl, hwf, hinv, (min_le_left _ _).trans ?_, fun _ _ _ => rfl⟩
    dsimp only [cyclePot]
    rw [Finset.filter_eq_self.mpr fun j _ =>
      hinv.done_lt_k j (lt_of_lt_of_le j.isLt (Nat.not_lt.mp hk)), Finset.card_fin]
    omega

private theorem cycleStep_mode1_ft {w totalBits start pending cur saved : ℕ} {e : ValPermEnv}
    {oldCode newCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {s : Memory.State} (hwf : Memory.WellFormed w s) (hl : ValPermLayout w totalBits e s)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn)
    (hmeta : ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn s.mem)
    (horig_lt : ∀ i : Fin e.len, origVal i < 2 ^ e.valLowBits)
    (hinv : CycleInv w e newOff nextFn origVal ⟨1, start, start, pending, cur, saved⟩ s.mem) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    Memory.FramedTriple w s (cycleStepProg (e, ⟨1, start, start, pending, cur, saved⟩)) 122 S
      (CycleStepPost w e newOff nextFn origVal ⟨1, start, start, pending, cur, saved⟩ s) := by
  have hm := hinv.mode1_state rfl
  let pf : Fin e.len := ⟨pending, hm.pending_lt⟩
  let cf : Fin e.len := ⟨cur, hm.cur_lt⟩
  obtain ⟨_, s₁, -, -, hwn_eq, -, hwp⟩ := (writeNewAndDone_spec pf hwf hl hg hmeta hm.saved_eq
    (hm.saved_eq ▸ horig_lt pf) hinv.mem_inv).exists_eq
  dsimp only [cycleStepProg]
  rw [ite_eq_right Nat.one_ne_zero]
  by_cases hcs : cur = start
  · rw [ite_eq_left hcs]
    framed_triple
    exact cycleStepPost_to_mode0 hinv hm.start_lt hwp hm.pending_undone
      (readDone_mark_of_old hwp.done_eq (j := ⟨start, hm.start_lt⟩)
        (hm.start_done (hm.self_ne · hcs)))
      hg.graph ((Fin.ext hcs : cf = ⟨start, hm.start_lt⟩) ▸ hm.next_pending) hm.edges
  · rw [ite_eq_right hcs]
    have hnot_c : ¬(cf = pf ∨ readDone e s.mem cur = 1) := fun hd => ((hm.edges pf cf
      hm.next_pending).mp hd).elim (hcs ∘ congrArg Fin.val) (hm.pending_undone ▸ Nat.zero_ne_one)
    have hdc0' : readDone e s₁.mem cur = 0 := ((hwp.done_eq cf).trans (ite_eq_right
      (hnot_c ∘ Or.inl))).trans ((hinv.mem_inv.done_bit cf).resolve_right (hnot_c ∘ Or.inr))
    have hro := readOldSlot_framedTriple hl hm.cur_lt (slotsBounded_of_meta hmeta cf).1
    have htails₁ := fun j h => readDone_mark_of_old hwp.done_eq (hinv.tails_all_done j h)
    have hr_nx := readNext_ft (valPermLayout_frontier_congr hl hwp.frontier_eq.ge) hm.cur_lt
    obtain ⟨nxt, hnf, hnx_eq, hnx_ne⟩ := nextFn_eq_some_of_undone htails₁
      (valPermMetaLoaded_congr hl hmeta hwp.frame hg) cf hdc0'
    dsimp only [cf] at hnx_eq hnx_ne
    framed_triple [ite_eq_right hnx_ne, hnx_eq, Nat.add_sub_cancel]
    exact cycleStepPost_to_mode1 hwp.frontier_eq hwp.wf hinv.k_le hwp.mem_inv htails₁
      (fun j hj => readDone_mark_of_old hwp.done_eq (hinv.done_lt_k j hj))
      ⟨hm.start_lt, hm.cur_lt, nxt.isLt, rfl, hdc0', hnf, hinv.mem_inv.old_ok cf
          fun i hi => hg.graph.next_inj hi hm.next_pending ▸ hm.pending_undone,
        (absurd · hcs), fun _ => (readDone_mark_eq_one hwp.done_eq (j := ⟨start, hm.start_lt⟩)).mpr
          (if h : pending = start then Or.inl (Fin.ext h.symm) else Or.inr (hm.start_done h)),
        fun i j hij => by
          rw [readDone_mark_eq_one hwp.done_eq, readDone_mark_eq_one hwp.done_eq,
            next_eq_iff hg.graph hm.next_pending hij, hm.edges i j hij, or_left_comm]⟩
      (cyclePot_markDone le_rfl hwp.done_eq hm.pending_undone) hwp.frame

private structure CycleLoopPost (w : ℕ) (e : ValPermEnv) (newOff : Fin e.len → ℕ)
    (origVal : Fin e.len → ℕ) (s₂ s₃ : Memory.State) : Prop where
  frontier_eq : s₃.frontier = s₂.frontier
  wf : Memory.WellFormed w s₃
  new_ok : ∀ i : Fin e.len,
    readBitsAt e.streamBase (newOff i) e.valLowBits w s₃.mem = origVal i
  frame : ∀ off width, valPermFramePred e newOff off width →
    readBitsAt e.streamBase off width w s₃.mem =
      readBitsAt e.streamBase off width w s₂.mem

private abbrev CycleLoopInv (w : ℕ) (e : ValPermEnv) (newOff : Fin e.len → ℕ)
    (nextFn : Fin e.len → Option (Fin e.len)) (origVal : Fin e.len → ℕ)
    (s₂ : Memory.State) (iter : ℕ) (st : CycleState) (t : Memory.State) : Prop :=
  t.frontier = s₂.frontier ∧ Memory.WellFormed w t ∧
  CycleInv w e newOff nextFn origVal st t.mem ∧ iter ≤ cyclePot e st t.mem ∧
  (∀ off width, valPermFramePred e newOff off width →
    readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s₂.mem)

private theorem cycleLoop_spec {w totalBits : ℕ} {e : ValPermEnv}
    {oldCode newCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)} {origVal : Fin e.len → ℕ}
    {s₂ : Memory.State} (hwf₂ : Memory.WellFormed w s₂) (hl : ValPermLayout w totalBits e s₂)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn)
    (hmeta₂ : ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn s₂.mem)
    (hmem₂ : ValPermMemInv w e newOff nextFn origVal s₂.mem)
    (htails₂ : ∀ j : Fin e.len, nextFn j = none → readDone e s₂.mem j.val = 1)
    (hedges₂ : ∀ i j : Fin e.len, nextFn i = some j →
      (readDone e s₂.mem i.val = 1 ↔ readDone e s₂.mem j.val = 1)) :
    let prog := cycleLoopProg ((e, ⟨0, 0, 0, 0, 0, 0⟩), 3 * e.len)
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    iterationSafe cycleStepProg CycleStepPre w e (3 * e.len) ⟨0, 0, 0, 0, 0, 0⟩ s₂ ∧
    Memory.FramedTriple w s₂ prog (366 * e.len) S fun _ s₃ =>
      CycleLoopPost w e newOff origVal s₂ s₃ :=
  And.imp_right (fun h => h.mono (by omega) fun _ _ h' => h')
    (Memory.FramedTriple.iterate (c := 122) (CycleLoopInv w e newOff nextFn origVal s₂)
      ⟨rfl, hwf₂, ⟨Or.inl rfl, Nat.zero_le _, hmem₂, htails₂, fun _ h => (Nat.not_lt_zero _ h).elim,
        fun _ => hedges₂, (absurd · Nat.zero_ne_one)⟩, Nat.zero_le _, fun _ _ _ => rfl⟩
      (fun _ hlt ⟨m, k, st₀, p, c, sv⟩ t ⟨ht_fr, ht_wf, ht_inv, ht_pot, ht_frame⟩ _ => by
        let hl_t := valPermLayout_frontier_congr hl ht_fr.ge
        let hm_t := valPermMetaLoaded_congr hl hmeta₂ ht_frame hg
        refine ⟨⟨totalBits, hl_t, slotsBounded_of_meta hm_t, fun _ => ht_inv.k_le, fun hne =>
            have hm := ht_inv.mode1_state (ht_inv.mode_valid.resolve_left hne)
            ⟨hm.start_lt, hm.pending_lt, hm.cur_lt⟩⟩,
          Memory.FramedTriple.mono (Q := CycleStepPost w e newOff nextFn origVal
            ⟨m, k, st₀, p, c, sv⟩ t) ?_ le_rfl fun _ _ ⟨hfr', hwf', hinv', hinc, hfm'⟩ =>
            ⟨hfr'.trans ht_fr, hwf', hinv',
              (le_min (Nat.succ_le_of_lt hlt) (Nat.succ_le_succ ht_pot)).trans hinc,
              fun off wd hf => (hfm' off wd hf).trans (ht_frame off wd hf)⟩⟩
        rcases (ht_inv.mode_valid : m = 0 ∨ m = 1) with rfl | rfl
        · exact cycleStep_mode0_ft ht_wf hl_t hg hm_t ht_inv
        · have hk_eq : k = st₀ := (ht_inv.mode1_state rfl).k_eq
          subst hk_eq
          exact cycleStep_mode1_ft ht_wf hl_t hg hm_t
            (origVal_lt_of_mode0 hl.freshValLow_lt hmem₂ hedges₂) ht_inv)
      fun _ t ⟨hfr, hwf, hinv, hpot, hfm⟩ _ =>
        have hall := fun i : Fin e.len => hinv.done_lt_k i ((Classical.byContradiction fun hact =>
          Nat.not_lt_of_ge hpot (cyclePot_lt_of_active hinv hact)).2.symm ▸ i.isLt)
        ⟨hfr, hwf, fun i => hinv.mem_inv.new_ok i (hall i), hfm⟩)

/-! ## Section 3: Top-Level Two-Pass Value Permutation (`twoPassValPermProg`) -/

private abbrev cDone (e : ValPermEnv) : BucketCntEnv :=
  ⟨e.w, e.streamBase, e.doneBitOff, 1, e.len⟩

/-- Complete zero-extra-`V`-bit in-place value permutation across open paths and disjoint cycles:
zeros `done[0 .. len - 1]` (`len` steps via `SeedSampleBase.zeroBucketLoopProg`), resolves open
paths backward (`2 * len` steps via `openPathLoopProg`), and rotates remaining disjoint cycles in
`3 * len` flat steps using a single buffered `saved` register. -/
@[irreducible] def twoPassValPermProg (e : ValPermEnv) : Memory.Prog Unit := do
  let _ ← zeroBucketLoopProg ((cDone e, 0), e.len)
  let _ ← openPathLoopProg ((e, ⟨0, 0, 0⟩), 2 * e.len)
  let _ ← cycleLoopProg ((e, ⟨0, 0, 0, 0, 0, 0⟩), 3 * e.len)
  pure ()

/-- Realizability precondition for `twoPassValPermProg`; callers discharge it via
`twoPassValPerm_spec`. -/
def TwoPassValPermPre (w : ℕ) (e : ValPermEnv) (s : Memory.State) : Prop :=
  2 ≤ w ∧ Fits w (3 * e.len) ∧
  ZeroBucketLoopPre w ((cDone e, 0), e.len) s ∧
  (let s₁ := (Memory.spec 0).clientState s (zeroBucketLoopProg ((cDone e, 0), e.len))
   let s₂ := (Memory.spec 0).clientState s₁ (openPathLoopProg ((e, ⟨0, 0, 0⟩), 2 * e.len))
   iterationSafe openPathStepProg OpenPathStepPre w e (2 * e.len) ⟨0, 0, 0⟩ s₁ ∧
   iterationSafe cycleStepProg CycleStepPre w e (3 * e.len) ⟨0, 0, 0, 0, 0, 0⟩ s₂)

/-- Uniform parameter-free `Realizes .exact` certificate for `twoPassValPermProg`. -/
theorem realizes_twoPassValPerm : Realizes .exact twoPassValPermProg
    (WordEncoding.encode (α := ValPermEnv)) (WordEncoding.encode (α := Unit))
    TwoPassValPermPre (fun _ _ => 0) := by
  unfold twoPassValPermProg
  realize [realizes_zeroBucketLoop, realizes_openPathLoop, realizes_cycleLoop]
  all_goals
    dsimp only [TwoPassValPermPre, Fits] at h ⊢
    obtain ⟨hw2, hfit3, hz_pre, ho_safe, hc_safe⟩ := h
    have h4 : 4 ≤ 2 ^ w := (by decide : 4 = 2 ^ 2).symm ▸ Nat.pow_le_pow_right Nat.two_pos hw2
    first
      | exact hz_pre
      | exact ho_safe
      | exact hc_safe
      | omega

/-- Postcondition bundle for `twoPassValPerm_spec`. -/
structure TwoPassValPermPost (w : ℕ) (e : ValPermEnv) (newOff : Fin e.len → ℕ)
    (s₀ s' : Memory.State) : Prop where
  /-- Preserves `s₀.frontier`. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Preserves `Memory.WellFormed`. -/
  wf : Memory.WellFormed w s'
  /-- Relocates every item `i`'s initial value `readOldSlotVal e s₀.mem i` to `newOff i`. -/
  relocated : ∀ i : Fin e.len,
    readBitsAt e.streamBase (newOff i) e.valLowBits w s'.mem =
      readOldSlotVal e s₀.mem i.val
  /-- Preserves every bitstream slice disjoint from `done` and all `newOff i` slices. -/
  frame : ∀ off width, valPermFramePred e newOff off width →
    readBitsAt e.streamBase off width w s'.mem =
      readBitsAt e.streamBase off width w s₀.mem

/-- End-to-end `Memory.FramedTriple` specification (`cost ≤ 618 * e.len`) for
`twoPassValPermProg e`: relocates every item's initial `valLowBits`-bit value
`readOldSlotVal e s₀.mem i` into `[newOff i, newOff i + e.valLowBits)` inside `e.streamBase` while
confining all memory writes to `[e.streamBase, e.streamBase + packedWords totalBits 1 w)` and
preserving every bitstream slice disjoint from `done` and all `newOff i` slices. -/
theorem twoPassValPerm_spec {w totalBits : ℕ} {e : ValPermEnv}
    {oldCode newCode oldOff newOff : Fin e.len → ℕ}
    {nextFn prevFn : Fin e.len → Option (Fin e.len)}
    {s₀ : Memory.State} (hwf₀ : Memory.WellFormed w s₀) (hl : ValPermLayout w totalBits e s₀)
    (hg : ValPermGraph e oldCode oldOff newOff nextFn prevFn)
    (hmeta₀ : ValPermMetaLoaded w totalBits e oldCode newCode oldOff newOff nextFn prevFn s₀.mem) :
    let prog := twoPassValPermProg e
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    TwoPassValPermPre w e s₀ ∧
    Memory.FramedTriple w s₀ prog (618 * e.len) S fun _ s' =>
      TwoPassValPermPost w e newOff s₀ s' := by
  have hdl := hl.decLayout
  have hew : e.w = w := hdl.pool_valid.hw
  have hw2 : 2 ≤ w :=
    (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp (rootPool_two_lt_pow hdl.pool_valid)
  have hc_val : BucketCntValid w totalBits (cDone e) s₀ :=
    ⟨hew, le_rfl, lt_of_lt_of_le hdl.descFieldBits_pos hdl.descFieldBits_le, hdl.fit_totalBits,
      by simpa only [cDone, Nat.mul_one] using hl.done_le, hdl.streamEnd_le_frontier⟩
  obtain ⟨hz_pre, hz_ft⟩ := zeroBucketLoop_spec hc_val hwf₀
  obtain ⟨_, s₁, -, hs₁, hz_eq, -, hfr₁, hwf₁, hz_zero, hframe₁⟩ := hz_ft.exists_eq
  have hfm₁ : ∀ off width, valPermFramePred e newOff off width →
      readBitsAt e.streamBase off width w s₁.mem = readBitsAt e.streamBase off width w s₀.mem :=
    fun off width hf => hframe₁ off width (by simpa only [cDone, Nat.mul_one] using hf.1)
  have hdone₁ : ∀ j : Fin e.len, readDone e s₁.mem j.val = 0 := fun j => by
    dsimp only [readDone]
    rw [hew]
    simpa only [cDone, Nat.mul_one] using hz_zero j.val j.isLt
  have hl₁ := valPermLayout_frontier_congr hl hfr₁.ge
  have hmeta₁ := valPermMetaLoaded_congr hl hmeta₀ hfm₁ hg
  have hold₁ : ∀ j : Fin e.len, readOldSlotVal e s₁.mem j.val = readOldSlotVal e s₀.mem j.val :=
    fun j => by
      dsimp only [readOldSlotVal]
      rw [hmeta₁.oldCode_eq j, hmeta₀.oldCode_eq j, hew]
      by_cases hz : slotCodeLevel e.dec.shiftBits (oldCode j) = 0
      · rw [ite_eq_left hz, ite_eq_left hz]
      · rw [ite_eq_right hz, ite_eq_right hz, (hmeta₁.oldSlot_eq j hz).2,
          (hmeta₀.oldSlot_eq j hz).2]
        exact hframe₁ _ _ (by simpa only [cDone, Nat.mul_one] using hg.old_done_disj j hz)
  obtain ⟨ho_safe, ho_ft⟩ := openPathLoop_spec hwf₁ hl₁ hg hmeta₁ hdone₁ hold₁
  obtain ⟨_, s₂, -, hs₂, ho_eq, -, ho_post⟩ := ho_ft.exists_eq
  have hl₂ := valPermLayout_frontier_congr hl₁ ho_post.frontier_eq.ge
  have hmeta₂ := valPermMetaLoaded_congr hl₁ hmeta₁ ho_post.frame hg
  obtain ⟨hc_safe, hc_ft⟩ := cycleLoop_spec ho_post.wf hl₂ hg hmeta₂ ho_post.mem_inv
    ho_post.tails_done ho_post.edges_iff
  obtain ⟨_, s₃, -, -, hc_eq, -, hc_post⟩ := hc_ft.exists_eq
  have hpre : TwoPassValPermPre w e s₀ := by
    refine ⟨hw2, hl.fit_three_len, hz_pre, ?_⟩
    rw [hs₁]
    exact ⟨ho_safe, by rwa [hs₂]⟩
  refine ⟨hpre, ?_⟩
  dsimp only [cDone] at hz_eq
  unfold twoPassValPermProg
  framed_walk
  exact ⟨hc_post.frontier_eq.trans (ho_post.frontier_eq.trans hfr₁), hc_post.wf, hc_post.new_ok,
    fun off width hf => (hc_post.frame off width hf).trans
      ((ho_post.frame off width hf).trans (hfm₁ off width hf))⟩

/-! ## Section 4: Unconditional Non-Vacuity & Execution Witness -/

private example :
    let pool : RootPoolEnv := ⟨16, 0, 0, 42, 1, 1, 2, 1, 2, 2⟩
    let dec : SlotDecodeCfg := ⟨2, 2, 0, 1, 2, 1, 46, 2, 190, 2, 238, 238, 2, 3, pool⟩
    let e : ValPermEnv := ⟨2, 2, 6, 6, 206, 218, 2, 230, 234, 270, 3, dec⟩
    let s₀ : Memory.State := ⟨fun a =>
      if a = 13 then 38489 else if a = 14 then 6564
      else if a = 16 then 49163 else if a = 17 then 13 else 0, 21⟩
    let s' := (Memory.spec 0).clientState s₀ (twoPassValPermProg e)
    ValPermLayout 16 300 e s₀ ∧
    TwoPassValPermPre 16 e s₀ ∧
    readBitsAt 0 259 2 16 s'.mem = 3 ∧
    readBitsAt 0 256 2 16 s'.mem = 1 ∧
    readBitsAt 0 272 4 16 s'.mem = 13 := by
  intro pool dec e s₀ s'
  have hwf : Memory.WellFormed 16 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀]
    split_ifs <;> decide⟩
  have hl : ValPermLayout 16 300 e s₀ := by
    refine ⟨⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  let oldCode : Fin 2 → ℕ := ![packSlotCode 2 2 1 0, packSlotCode 2 2 1 1]
  let newCode : Fin 2 → ℕ := ![packSlotCode 2 2 1 1, packSlotCode 2 2 1 0]
  let oldOff : Fin 2 → ℕ := ![256, 259]
  let newOff : Fin 2 → ℕ := ![259, 256]
  let swapFn : Fin 2 → Option (Fin 2) := ![some 1, some 0]
  have hleaf_ok : ∀ s : Fin 2, ValidActiveSlotCode 16 300 dec s₀.mem (packSlotCode 2 2 1 s) :=
    fun s => by fin_cases s <;> exact ⟨by decide, fun h1 => absurd h1 (by decide),
      fun _ hlt => absurd hlt (by decide), fun _ _ => ⟨by decide, by decide⟩,
      fun _ hgt => absurd hgt (by decide)⟩
  let hcut : ∀ off width, 238 ≤ off → ValPermMetaDisj e off width := fun off width h =>
    valPermMetaDisj_of_ge_cut h (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have hg : ValPermGraph e oldCode oldOff newOff swapFn swapFn :=
    ⟨hcut _ _ (by decide), fun i _ => by fin_cases i <;> decide,
      fun i => by fin_cases i <;> decide,
      Fin.forall_fin_two.mpr ⟨hcut _ _ (by decide), hcut _ _ (by decide)⟩,
      fun i j hne => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hne | decide,
      ⟨fun i j => by fin_cases i <;> fin_cases j <;> decide⟩,
      fun i j _ h2 => by
        fin_cases i <;> fin_cases j <;> first | exact absurd rfl h2 | decide⟩
  have hmeta : ValPermMetaLoaded 16 300 e oldCode newCode oldOff newOff swapFn swapFn s₀.mem :=
    ⟨Fin.forall_fin_two.mpr ⟨by decide, by decide⟩, Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
      Fin.forall_fin_two.mpr ⟨by decide, by decide⟩, Fin.forall_fin_two.mpr ⟨by decide, by decide⟩,
      Fin.forall_fin_two.mpr ⟨fun _ => ⟨hleaf_ok 0, by decide⟩, fun _ => ⟨hleaf_ok 1, by decide⟩⟩,
      Fin.forall_fin_two.mpr ⟨⟨hleaf_ok 1, by decide⟩, ⟨hleaf_ok 0, by decide⟩⟩⟩
  obtain ⟨hpre, hft⟩ := twoPassValPerm_spec hwf hl hg hmeta
  obtain ⟨_, t, -, ht, -, -, hpost⟩ := hft.exists_eq
  have h0 : readBitsAt 0 259 2 16 t.mem = 3 := (hpost.relocated 0).trans (by decide)
  have h1 : readBitsAt 0 256 2 16 t.mem = 1 := (hpost.relocated 1).trans (by decide)
  have hfm : readBitsAt 0 272 4 16 t.mem = 13 :=
    (hpost.frame 272 4 ⟨Or.inr (by decide), fun i => by fin_cases i <;> decide⟩).trans (by decide)
  rw [show s' = t from ht]
  exact ⟨hl, hpre, h0, h1, hfm⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

end
