/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.CausalBroadcast.TotalOrder.Model

/-!
# Zero-Fault Deterministic Sequencer Total-Order Broadcast (`f = 0`)

This module constructs `zeroFaultTotalOrderAlg leader`, a deterministic fixed-sequencer algorithm
on `TotalOrderBroadcastAlg` decoupled from `Cslib.FLP`, and proves that it satisfies
`SolvesTotalOrderBroadcast 0` (`zeroFaultTotalOrderAlg_solves`).

1. Upon receiving initial input `Sum.inl v` at `p`, `p` sends `SeqMsg.propose ⟨p, v⟩` to `leader`.
2. Upon receiving `SeqMsg.propose item` at `leader`, `leader` assigns `slot := st.nextSlot`,
   increments `nextSlot`, and sends `SeqMsg.ordered slot item` to every `q : P`.
3. Upon receiving `SeqMsg.ordered slot item` at `q`, `q` buffers `⟨slot, item⟩` and drains all
   consecutive available slots starting at `st.nextDeliver`.

## Main definitions

* `Cslib.Distributed.CausalBroadcast.SlotEntry`,
  `Cslib.Distributed.CausalBroadcast.DrainResult`,
  `Cslib.Distributed.CausalBroadcast.SeqMsg`,
  `Cslib.Distributed.CausalBroadcast.SeqState`: sequencer message and local state types.
* `Cslib.Distributed.CausalBroadcast.lookupSlot`,
  `Cslib.Distributed.CausalBroadcast.drainConsecutive`: consecutive-slot reorder buffer operations.
* `Cslib.Distributed.CausalBroadcast.zeroFaultTotalOrderAlg`: deterministic fixed-sequencer
  one-shot algorithm solving `0`-fault `SolvesTotalOrderBroadcast`.

## Main results

* `Cslib.Distributed.CausalBroadcast.zeroFaultTotalOrderAlg_solves`: `zeroFaultTotalOrderAlg`
  satisfies `SolvesTotalOrderBroadcast 0` on any finite process set `P`.
-/

public section

namespace Cslib.Distributed.CausalBroadcast

open Cslib Cslib.ωSequence Multiset Set

section ZeroFaultSequencer

/-- Entry in a process's sequencer reorder buffer pairing sequence `slot` with `item`. -/
@[ext]
structure SlotEntry (P V : Type*) where
  /-- Assigned sequence number. -/
  slot : ℕ
  /-- Broadcast message assigned to `slot`. -/
  item : BcastMsg P V
  deriving @[expose] DecidableEq

/-- Result of draining consecutive available slots from a sequencer reorder buffer. -/
@[ext]
structure DrainResult (P V : Type*) where
  /-- Updated next-undelivered slot index. -/
  nextDeliver : ℕ
  /-- Broadcast messages newly drained in slot order. -/
  delivered : List (BcastMsg P V)
  deriving @[expose] DecidableEq

/-- Protocol message type of `zeroFaultTotalOrderAlg`: processes send `propose item` to the fixed
`leader`, and `leader` broadcasts `ordered slot item` to all processes. -/
inductive SeqMsg (P V : Type*) where
  /-- Process proposes its initial `BcastMsg` to `leader`. -/
  | propose (item : BcastMsg P V)
  /-- Sequencer `leader` assigns `slot` to `item` and broadcasts it to all processes. -/
  | ordered (slot : ℕ) (item : BcastMsg P V)
  deriving @[expose] DecidableEq

/-- Local state of each process in `zeroFaultTotalOrderAlg`. -/
@[ext]
structure SeqState (P V : Type*) where
  /-- Next sequence number to be assigned by `leader` (unused at non-leaders). -/
  nextSlot : ℕ
  /-- Next consecutive slot index this process is waiting to deliver. -/
  nextDeliver : ℕ
  /-- Buffer of received `SlotEntry` records from `leader`. -/
  buf : List (SlotEntry P V)
  deriving @[expose] DecidableEq

/-- Look up the first item assigned to `slot` in `buf`. -/
@[expose]
def lookupSlot {P V : Type*} : ℕ → List (SlotEntry P V) → Option (BcastMsg P V)
  | _, [] => none
  | slot, entry :: rest =>
    if entry.slot = slot then some entry.item else lookupSlot slot rest

/-- Drain consecutive slots `k, k + 1, …` available in `buf` for up to `fuel` steps. -/
@[expose]
def drainConsecutive {P V : Type*} : ℕ → ℕ → List (SlotEntry P V) → DrainResult P V
  | k, 0, _ => ⟨k, []⟩
  | k, fuel + 1, buf =>
    match lookupSlot k buf with
    | none => ⟨k, []⟩
    | some item =>
      let res := drainConsecutive (k + 1) fuel buf
      ⟨res.nextDeliver, item :: res.delivered⟩

/-- One-shot deterministic `0`-fault fixed-sequencer algorithm (`leader : P`) on
`TotalOrderBroadcastAlg` (toward #7297):
1. Upon receiving initial input `Sum.inl v` at `p`, `p` sends `SeqMsg.propose ⟨p, v⟩` to `leader`.
2. Upon receiving `SeqMsg.propose item` at `leader`, `leader` assigns `slot := st.nextSlot`,
   increments `nextSlot`, and sends `SeqMsg.ordered slot item` to every `q : P`.
3. Upon receiving `SeqMsg.ordered slot item` at `q`, `q` buffers `⟨slot, item⟩` and delivers all
   consecutive available slots starting at `st.nextDeliver`. -/
@[expose]
def zeroFaultTotalOrderAlg {P V : Type*} [Fintype P] [DecidableEq P] (leader : P) :
    TotalOrderBroadcastAlg P (SeqMsg P V) (SeqState P V) V where
  init _ := ⟨0, 0, []⟩
  next e st := match e.evt with
    | Sum.inl _ => st
    | Sum.inr (.propose _) =>
      if e.dest = leader then ⟨st.nextSlot + 1, st.nextDeliver, st.buf⟩ else st
    | Sum.inr (.ordered slot item) =>
      let buf' : List (SlotEntry P V) := ⟨slot, item⟩ :: st.buf
      let res := drainConsecutive st.nextDeliver (buf'.length + 1) buf'
      ⟨st.nextSlot, res.nextDeliver, buf'⟩
  send e st := match e.evt with
    | Sum.inl v => {⟨leader, .propose ⟨e.dest, v⟩⟩}
    | Sum.inr (.propose item) =>
      if e.dest = leader then
        Finset.univ.val.map (fun q => ⟨q, .ordered st.nextSlot item⟩)
      else 0
    | Sum.inr (.ordered _ _) => 0
  deliver e st := match e.evt with
    | Sum.inl _ => []
    | Sum.inr (.propose _) => []
    | Sum.inr (.ordered slot item) =>
      let buf' : List (SlotEntry P V) := ⟨slot, item⟩ :: st.buf
      (drainConsecutive st.nextDeliver (buf'.length + 1) buf').delivered

/-! ### Reorder-buffer drain lemmas -/

private theorem mem_of_lookupSlot_eq_some {P V : Type*} {slot : ℕ} {item : BcastMsg P V}
    {buf : List (SlotEntry P V)} (hl : lookupSlot slot buf = some item) :
    ⟨slot, item⟩ ∈ buf := by
  induction buf with
  | nil => simp [lookupSlot] at hl
  | cons hd tl ih =>
    rcases hd with ⟨s, it⟩
    simp only [lookupSlot] at hl
    split_ifs at hl with h
    · simp_all
    · exact .tail _ (ih hl)

private theorem drainConsecutive_spec {P V : Type*} {log : List (BcastMsg P V)}
    {buf : List (SlotEntry P V)}
    (hbuf : ∀ entry ∈ buf, log[entry.slot]? = some entry.item) :
    ∀ k fuel, k ≤ log.length →
      let res := drainConsecutive k fuel buf
      res.nextDeliver ≤ log.length ∧
      log.take k ++ res.delivered = log.take res.nextDeliver := by
  intro k fuel hkle
  induction fuel generalizing k with
  | zero => exact ⟨hkle, by simp [drainConsecutive]⟩
  | succ fuel ih =>
    simp only [drainConsecutive]
    cases hl : lookupSlot k buf with
    | none => exact ⟨hkle, by simp⟩
    | some item =>
      have hlog_k := hbuf _ (mem_of_lookupSlot_eq_some hl)
      obtain ⟨hle', htake'⟩ := ih (k + 1) (List.getElem?_eq_some_iff.mp hlog_k).1
      rw [List.take_add_one, hlog_k] at htake'
      exact ⟨hle', by simpa using htake'⟩

private theorem drainConsecutive_stops_none {P V : Type*}
    (buf : List (SlotEntry P V)) (k : ℕ) :
    lookupSlot (drainConsecutive k (buf.length + 1) buf).nextDeliver buf = none := by
  have hstep : ∀ fuel k, lookupSlot (drainConsecutive k fuel buf).nextDeliver buf = none ∨
      ∀ i < fuel, (lookupSlot (k + i) buf).isSome := by
    intro fuel
    induction fuel with
    | zero => exact fun _ => .inr (by omega)
    | succ fuel ih =>
      intro k
      simp only [drainConsecutive]
      cases hl : lookupSlot k buf with
      | none => exact .inl hl
      | some _ =>
        refine (ih (k + 1)).imp_right fun h i hi => ?_
        cases i with
        | zero => simp [hl]
        | succ i => simpa [Nat.add_assoc, Nat.add_comm 1] using h i (by omega)
  rcases hstep (buf.length + 1) k with hnone | hall
  · exact hnone
  · exfalso
    have hsub : (Finset.range (buf.length + 1)).image (k + ·) ⊆
        (buf.map SlotEntry.slot).toFinset := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨item, hl⟩ := Option.isSome_iff_exists.mp (hall i (Finset.mem_range.mp hi))
      exact List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨⟨k + i, item⟩, mem_of_lookupSlot_eq_some hl, rfl⟩)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range] at h1
    have h2 : (buf.map SlotEntry.slot).toFinset.card ≤ buf.length := by
      simpa using List.toFinset_card_le (buf.map SlotEntry.slot)
    omega

private theorem lookupSlot_isSome_of_mem {P V : Type*} {slot : ℕ} {item : BcastMsg P V}
    {buf : List (SlotEntry P V)} (hmem : ⟨slot, item⟩ ∈ buf) :
    (lookupSlot slot buf).isSome := by
  induction buf with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [lookupSlot]
    split_ifs with h
    · simp
    · exact ih ((List.mem_cons.mp hmem).resolve_left fun heq => h (heq ▸ rfl))

/-! ### Sequencer invariant and shadow log -/

/-- Global inductive invariant for `zeroFaultTotalOrderAlg leader` on input assignment `inp`,
relating a reachable global state `s` to the sequencer's shadow sequence log `log`. -/
private structure SeqInv {P V : Type*} [DecidableEq P] [DecidableEq V]
    (leader : P) (inp : P → V)
    (s : BcastState P (SeqMsg P V) (SeqState P V) V)
    (log : List (BcastMsg P V)) : Prop where
  /-- The sequencer's assigned log contains no duplicate broadcast messages. -/
  log_nodup : log.Nodup
  /-- Every assigned message in `log` carries the initial input of its sender. -/
  log_wf : ∀ item ∈ log, item = ⟨item.sender, inp item.sender⟩
  /-- The sequencer's `nextSlot` counter equals `log.length`. -/
  nextSlot_eq : (s.proc leader).state.nextSlot = log.length
  /-- Each process `p`'s single message resides in exactly one of: its initial input trigger, a
  pending `propose` to `leader`, or the assigned shadow `log`. -/
  msg_conservation : ∀ p : P,
    Multiset.count ⟨p, Sum.inl (inp p)⟩ s.msgs +
      Multiset.count ⟨leader, Sum.inr (.propose ⟨p, inp p⟩)⟩ s.msgs +
      (if ⟨p, inp p⟩ ∈ log then 1 else 0) = 1
  /-- Every in-flight event is an initial trigger, a `propose` addressed to `leader`, or a valid
  `ordered` assignment matching `log`. -/
  msgs_wf : ∀ e ∈ s.msgs,
    (∃ p, e = ⟨p, Sum.inl (inp p)⟩) ∨
    (∃ p, e = ⟨leader, Sum.inr (.propose ⟨p, inp p⟩)⟩) ∨
    (∃ q slot item, e = ⟨q, Sum.inr (.ordered slot item)⟩ ∧ log[slot]? = some item)
  /-- Every reorder-buffer entry at every process agrees with `log`. -/
  buf_wf : ∀ q, ∀ entry ∈ (s.proc q).state.buf, log[entry.slot]? = some entry.item
  /-- Each process's `nextDeliver` slot index does not exceed `log.length`. -/
  nextDeliver_le : ∀ q, (s.proc q).state.nextDeliver ≤ log.length
  /-- Each process's delivery log equals the drained prefix `log.take nextDeliver`. -/
  delivered_eq : ∀ q, (s.proc q).delivered = log.take (s.proc q).state.nextDeliver
  /-- Each process has already drained all consecutive slots starting at `nextDeliver`. -/
  buf_drained : ∀ q, lookupSlot (s.proc q).state.nextDeliver (s.proc q).state.buf = none

/-- Advance the sequencer shadow log across one action: append `item` when `leader` processes a
`propose item` event, and leave `log` unchanged on all other events and stuttering steps. -/
private def seqStepLog {P V : Type*} [DecidableEq P] (leader : P)
    (log : List (BcastMsg P V)) : BcastAction P (SeqMsg P V) V → List (BcastMsg P V)
  | some ⟨dest, Sum.inr (.propose item)⟩ =>
    if dest = leader then log ++ [item] else log
  | _ => log

/-- Shadow sequence log accumulated after the first `k` actions of an infinite schedule `xs`. -/
private def seqRunLog {P V : Type*} [DecidableEq P] (leader : P)
    (xs : ωSequence (BcastAction P (SeqMsg P V) V)) : ℕ → List (BcastMsg P V) :=
  Nat.rec [] (fun k acc => seqStepLog leader acc (xs k))

/-- Dichotomy for `seqStepLog`: each action either leaves `log` unchanged or is a `propose`
delivered to `leader` that appends `propItem`. -/
private theorem seqStepLog_cases {P V : Type*} [DecidableEq P] (leader : P)
    (log : List (BcastMsg P V)) (act : BcastAction P (SeqMsg P V) V) :
    seqStepLog leader log act = log ∨
      ∃ propItem, act = some ⟨leader, Sum.inr (.propose propItem)⟩ ∧
        seqStepLog leader log act = log ++ [propItem] := by
  rcases act with _ | ⟨dest, _ | (propItem | _)⟩
  · exact .inl rfl
  · exact .inl rfl
  · by_cases hdl : dest = leader
    · exact .inr ⟨propItem, hdl ▸ rfl, by simp [seqStepLog, hdl]⟩
    · exact .inl (by simp [seqStepLog, hdl])
  · exact .inl rfl

/-- The shadow sequence log grows only by appending along a schedule `xs`. -/
private theorem seqRunLog_prefix {P V : Type*} [DecidableEq P] (leader : P)
    (xs : ωSequence (BcastAction P (SeqMsg P V) V)) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) :
    seqRunLog leader xs k₁ <+: seqRunLog leader xs k₂ := by
  induction k₂, hle using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    refine ih.trans ?_
    change seqRunLog leader xs m <+: seqStepLog leader (seqRunLog leader xs m) (xs m)
    rcases seqStepLog_cases leader (seqRunLog leader xs m) (xs m) with heq | ⟨_, _, heq⟩
    · rw [heq]
    · rw [heq]
      exact List.prefix_append _ _

/-- Base case: `SeqInv` holds in the initial configuration `start inp` with an empty shadow log. -/
private theorem seqInv_start {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (leader : P) (inp : P → V) :
    SeqInv leader inp ((zeroFaultTotalOrderAlg (V := V) leader).start inp) [] where
  log_nodup := List.nodup_nil
  log_wf := by simp
  nextSlot_eq := rfl
  msg_conservation p := by
    have h1 : Multiset.count ⟨p, Sum.inl (inp p)⟩
        ((zeroFaultTotalOrderAlg (V := V) leader).start inp).msgs = 1 := by
      simp only [TotalOrderBroadcastAlg.start]
      rw [Multiset.count_map_eq_count'
        (fun q : P => (⟨q, Sum.inl (inp q)⟩ : BcastEvent P (SeqMsg P V) V))
        Finset.univ.val (fun _ _ h => (BcastEvent.mk.inj h).1) p]
      exact Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ p)
    have h2 : Multiset.count ⟨leader, Sum.inr (.propose ⟨p, inp p⟩)⟩
        ((zeroFaultTotalOrderAlg (V := V) leader).start inp).msgs = 0 :=
      Multiset.count_eq_zero.mpr (by simp [TotalOrderBroadcastAlg.start])
    simp [h1, h2]
  msgs_wf e he := by
    obtain ⟨p, _, rfl⟩ := Multiset.mem_map.mp he
    exact .inl ⟨p, rfl⟩
  buf_wf _ _ h := by simp [TotalOrderBroadcastAlg.start, zeroFaultTotalOrderAlg] at h
  nextDeliver_le _ := by simp [TotalOrderBroadcastAlg.start, zeroFaultTotalOrderAlg]
  delivered_eq _ := by simp [TotalOrderBroadcastAlg.start, zeroFaultTotalOrderAlg]
  buf_drained _ := rfl

/-! ### Per-action preservation of `SeqInv` -/

/-- Preservation of `SeqInv` when process `p₀` receives its initial input trigger `Sum.inl (inp p₀)`
and sends `propose ⟨p₀, inp p₀⟩` to `leader`. -/
private theorem seqInv_step_initInput {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader p₀ : P} {inp : P → V} {s : BcastState P (SeqMsg P V) (SeqState P V) V}
    {log : List (BcastMsg P V)} (hinv : SeqInv leader inp s log)
    (he_mem : ⟨p₀, Sum.inl (inp p₀)⟩ ∈ s.msgs) :
    SeqInv leader inp
      ((zeroFaultTotalOrderAlg (V := V) leader).recvEvent ⟨p₀, Sum.inl (inp p₀)⟩ s) log := by
  have hproc : ((zeroFaultTotalOrderAlg (V := V) leader).recvEvent
      ⟨p₀, Sum.inl (inp p₀)⟩ s).proc = s.proc := by
    funext q
    by_cases hq : q = p₀ <;>
      simp [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hq]
  exact
    { log_nodup := hinv.log_nodup
      log_wf := hinv.log_wf
      nextSlot_eq := hproc ▸ hinv.nextSlot_eq
      msg_conservation := fun p => by
        have hc := hinv.msg_conservation p
        have hpos := Multiset.count_pos.mpr he_mem
        simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent,
          Multiset.map_singleton, Multiset.count_add, Multiset.count_singleton]
        by_cases hpp₀ : p = p₀
        · subst hpp₀
          rw [Multiset.count_erase_self, Multiset.count_erase_of_ne (by simp)]
          simp
          omega
        · rw [Multiset.count_erase_of_ne (by simp [hpp₀]), Multiset.count_erase_of_ne (by simp)]
          simp [hpp₀]
          omega
      msgs_wf := fun e' he' => by
        simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent,
          Multiset.map_singleton, Multiset.mem_add, Multiset.mem_singleton] at he'
        exact he'.elim (fun h => hinv.msgs_wf e' (Multiset.mem_of_mem_erase h))
          (· ▸ .inr (.inl ⟨p₀, rfl⟩))
      buf_wf := hproc ▸ hinv.buf_wf
      nextDeliver_le := hproc ▸ hinv.nextDeliver_le
      delivered_eq := hproc ▸ hinv.delivered_eq
      buf_drained := hproc ▸ hinv.buf_drained }

/-- Preservation of `SeqInv` when `leader` receives `propose ⟨p₀, inp p₀⟩`, assigns it the next
sequence slot, broadcasts `.ordered` to every process, and appends it to the shadow log. -/
private theorem seqInv_step_propose {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader p₀ : P} {inp : P → V} {s : BcastState P (SeqMsg P V) (SeqState P V) V}
    {log : List (BcastMsg P V)} (hinv : SeqInv leader inp s log)
    (he_mem : ⟨leader, Sum.inr (.propose ⟨p₀, inp p₀⟩)⟩ ∈ s.msgs) :
    SeqInv leader inp
      ((zeroFaultTotalOrderAlg (V := V) leader).recvEvent
        ⟨leader, Sum.inr (.propose ⟨p₀, inp p₀⟩)⟩ s)
      (log ++ [⟨p₀, inp p₀⟩]) := by
  let s' := (zeroFaultTotalOrderAlg (V := V) leader).recvEvent
    ⟨leader, Sum.inr (.propose ⟨p₀, inp p₀⟩)⟩ s
  have hnot_in_log : ⟨p₀, inp p₀⟩ ∉ log := fun hin => by
    have hc := hinv.msg_conservation p₀
    have hpos := Multiset.count_pos.mpr he_mem
    simp only [hin, ↓reduceIte] at hc
    omega
  have hlog_ext {sl : ℕ} {it : BcastMsg P V} (h : log[sl]? = some it) :
      (log ++ [⟨p₀, inp p₀⟩])[sl]? = some it := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1, h]
  have hnd (q : P) : (s'.proc q).state.nextDeliver = (s.proc q).state.nextDeliver := by
    by_cases hq : q = leader <;>
      simp [s', zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hq]
  have hbuf (q : P) : (s'.proc q).state.buf = (s.proc q).state.buf := by
    by_cases hq : q = leader <;>
      simp [s', zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hq]
  have hdel (q : P) : (s'.proc q).delivered = (s.proc q).delivered := by
    by_cases hq : q = leader <;>
      simp [s', zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hq]
  refine
    { log_nodup := List.nodup_append.mpr ⟨hinv.log_nodup, List.nodup_singleton _,
        fun a ha b hb hab => hnot_in_log (List.mem_singleton.mp hb ▸ hab ▸ ha)⟩
      log_wf := fun it hit => (List.mem_append.mp hit).elim (hinv.log_wf it)
        (fun h => by simp [List.mem_singleton.mp h])
      nextSlot_eq := by
        simp [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hinv.nextSlot_eq]
      msg_conservation := fun p => by
        have hc := hinv.msg_conservation p
        have hpos := Multiset.count_pos.mpr he_mem
        simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, ↓reduceIte,
          Multiset.map_map, Function.comp_def, Multiset.count_add]
        rw [Multiset.count_eq_zero_of_notMem (s := Multiset.map _ _) (by simp),
          Multiset.count_eq_zero_of_notMem (s := Multiset.map _ _) (by simp)]
        by_cases hpp₀ : p = p₀
        · subst hpp₀
          rw [Multiset.count_erase_self, Multiset.count_erase_of_ne (by simp)]
          simp only [hnot_in_log, ↓reduceIte] at hc
          simp only [List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
          omega
        · rw [Multiset.count_erase_of_ne (by simp), Multiset.count_erase_of_ne (by simp [hpp₀])]
          simpa [hpp₀] using hc
      msgs_wf := fun e' he' => by
        simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, ↓reduceIte,
          Multiset.map_map, Function.comp_def, Multiset.mem_add, Multiset.mem_map] at he'
        rcases he' with he' | ⟨q, _, rfl⟩
        · exact (hinv.msgs_wf e' (Multiset.mem_of_mem_erase he')).imp_right
            (·.imp_right fun ⟨q, sl, it, he, hs⟩ => ⟨q, sl, it, he, hlog_ext hs⟩)
        · exact .inr (.inr ⟨q, (s.proc leader).state.nextSlot, ⟨p₀, inp p₀⟩, rfl,
            by simp [hinv.nextSlot_eq]⟩)
      buf_wf := fun q entry hmem => hlog_ext (hinv.buf_wf q entry (hbuf q ▸ hmem))
      nextDeliver_le := fun q => (hnd q).symm ▸ (hinv.nextDeliver_le q).trans (by simp)
      delivered_eq := fun q => (hdel q).trans <| (hinv.delivered_eq q).trans <| by
        rw [hnd q, List.take_append_of_le_length (hinv.nextDeliver_le q)]
      buf_drained := fun q => hnd q ▸ hbuf q ▸ hinv.buf_drained q }

/-- Preservation of `SeqInv` when process `q₀` receives `ordered slot item`, buffers it, and drains
consecutive available slots from `q₀.buf`. -/
private theorem seqInv_step_ordered {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader q₀ : P} {inp : P → V} {s : BcastState P (SeqMsg P V) (SeqState P V) V}
    {log : List (BcastMsg P V)} {slot : ℕ} {item : BcastMsg P V}
    (hinv : SeqInv leader inp s log) (hlog : log[slot]? = some item) :
    SeqInv leader inp
      ((zeroFaultTotalOrderAlg (V := V) leader).recvEvent
        ⟨q₀, Sum.inr (.ordered slot item)⟩ s) log := by
  let buf' : List (SlotEntry P V) := ⟨slot, item⟩ :: (s.proc q₀).state.buf
  have hbuf'_wf : ∀ entry ∈ buf', log[entry.slot]? = some entry.item := fun entry hmem =>
    (List.mem_cons.mp hmem).elim (· ▸ hlog) (hinv.buf_wf q₀ entry)
  obtain ⟨hres_le, hres_take⟩ :=
    drainConsecutive_spec hbuf'_wf (s.proc q₀).state.nextDeliver (buf'.length + 1)
      (hinv.nextDeliver_le q₀)
  refine
    { log_nodup := hinv.log_nodup
      log_wf := hinv.log_wf
      nextSlot_eq := by
        by_cases h : leader = q₀ <;>
          simpa [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, h]
            using hinv.nextSlot_eq
      msg_conservation := fun p => by
        simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent,
          Multiset.map_zero, add_zero]
        rw [Multiset.count_erase_of_ne (by simp), Multiset.count_erase_of_ne (by simp)]
        exact hinv.msg_conservation p
      msgs_wf := fun e' he' => by
        simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent,
          Multiset.map_zero, add_zero] at he'
        exact hinv.msgs_wf e' (Multiset.mem_of_mem_erase he')
      buf_wf := fun q entry hmem => by
        rcases eq_or_ne q q₀ with rfl | hqq₀
        · simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, ↓reduceIte] at hmem
          exact hbuf'_wf entry hmem
        · simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hqq₀,
            ↓reduceIte] at hmem
          exact hinv.buf_wf q entry hmem
      nextDeliver_le := fun q => by
        rcases eq_or_ne q q₀ with rfl | hqq₀
        · simpa only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, ↓reduceIte]
            using hres_le
        · simpa only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hqq₀, ↓reduceIte]
            using hinv.nextDeliver_le q
      delivered_eq := fun q => by
        rcases eq_or_ne q q₀ with rfl | hqq₀
        · simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, ↓reduceIte]
          exact hinv.delivered_eq q ▸ hres_take
        · simpa only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hqq₀, ↓reduceIte]
            using hinv.delivered_eq q
      buf_drained := fun q => by
        rcases eq_or_ne q q₀ with rfl | hqq₀
        · simpa only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, ↓reduceIte]
            using drainConsecutive_stops_none buf' (s.proc q).state.nextDeliver
        · simpa only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, hqq₀, ↓reduceIte]
            using hinv.buf_drained q }

/-- Single-step preservation of `SeqInv` along any transition of `zeroFaultTotalOrderAlg leader`. -/
private theorem seqInv_step {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader : P} {inp : P → V} {s s' : BcastState P (SeqMsg P V) (SeqState P V) V}
    {act : BcastAction P (SeqMsg P V) V} {log : List (BcastMsg P V)}
    (hinv : SeqInv leader inp s log)
    (htr : (zeroFaultTotalOrderAlg (V := V) leader).lts.Tr s act s') :
    SeqInv leader inp s' (seqStepLog leader log act) := by
  cases act with
  | none =>
    simp only [TotalOrderBroadcastAlg.lts] at htr
    exact htr ▸ hinv
  | some e =>
    rcases htr with ⟨he_mem, rfl⟩
    rcases hinv.msgs_wf e he_mem with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl, hlog_s⟩
    · exact seqInv_step_initInput hinv he_mem
    · simpa [seqStepLog] using seqInv_step_propose hinv he_mem
    · exact seqInv_step_ordered hinv hlog_s

/-- `SeqInv` holds at every step `k` of an infinite execution starting at `start inp`. -/
private theorem seqInv_runLog {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader : P} {inp : P → V}
    {ss : ωSequence (BcastState P (SeqMsg P V) (SeqState P V) V)}
    {xs : ωSequence (BcastAction P (SeqMsg P V) V)}
    (hs0 : ss 0 = (zeroFaultTotalOrderAlg (V := V) leader).start inp)
    (he : (zeroFaultTotalOrderAlg (V := V) leader).lts.OmegaExecution ss xs) (k : ℕ) :
    SeqInv leader inp (ss k) (seqRunLog leader xs k) := by
  induction k with
  | zero => simpa [seqRunLog, ← hs0] using seqInv_start leader inp
  | succ k ih => exact seqInv_step ih (he k)

/-! ### Fairness, buffer monotonicity, and eventual slot delivery -/

/-- In any `0`-admissible run, the faulty set is empty, so every process is `BcastProcFair`. -/
private theorem bcastProcFair_of_admissibleZero {P M S V : Type*}
    [Fintype P] [DecidableEq P] [DecidableEq M] [DecidableEq V]
    {π : TotalOrderBroadcastAlg P M S V} {inp : P → V}
    {ss : ωSequence (BcastState P M S V)} {xs : ωSequence (BcastAction P M V)}
    (hadm : π.AdmissibleRun inp 0 ss xs) (r : P) :
    TotalOrderBroadcastAlg.BcastProcFair r ss xs := by
  rcases hadm with ⟨_, _, hfair_run, hnum⟩
  have hzero : {q | TotalOrderBroadcastAlg.BcastProcFaulty q ss xs} = ∅ :=
    (Set.ncard_eq_zero (s := {q | TotalOrderBroadcastAlg.BcastProcFaulty q ss xs})).mp
      (Nat.eq_zero_of_le_zero hnum)
  exact (hfair_run r).resolve_left fun hf => (Set.eq_empty_iff_forall_notMem.mp hzero r) hf

/-- Each process's reorder buffer `buf` is monotone (append-only) along any execution of
`zeroFaultTotalOrderAlg leader`. -/
private theorem seqBuf_mono {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader : P} {ss : ωSequence (BcastState P (SeqMsg P V) (SeqState P V) V)}
    {xs : ωSequence (BcastAction P (SeqMsg P V) V)}
    (he : (zeroFaultTotalOrderAlg (V := V) leader).lts.OmegaExecution ss xs)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (q : P) (entry : SlotEntry P V)
    (hmem : entry ∈ ((ss k₁).proc q).state.buf) :
    entry ∈ ((ss k₂).proc q).state.buf := by
  induction k₂, hle using Nat.le_induction with
  | base => exact hmem
  | succ m _ ih =>
    have htr := he m
    cases hact : xs m with
    | none =>
      simp only [hact, TotalOrderBroadcastAlg.lts] at htr
      exact htr ▸ ih
    | some e =>
      rcases hact ▸ htr with ⟨_, hstep⟩
      rw [hstep]
      rcases eq_or_ne q e.dest with rfl | hqd
      · rcases e with ⟨dest, _ | (_ | ⟨_, _⟩)⟩ <;>
          simp only [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent, ↓reduceIte] <;>
          (try split_ifs) <;> first | exact ih | exact .tail _ ih
      · simpa [TotalOrderBroadcastAlg.recvEvent, hqd] using ih

/-- Every slot `i` appearing in `seqRunLog leader xs N` had its `ordered` message enqueued to
process `q` at some earlier step `t < N`. -/
private theorem seqRunLog_ordered_sent {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader : P} {inp : P → V}
    {ss : ωSequence (BcastState P (SeqMsg P V) (SeqState P V) V)}
    {xs : ωSequence (BcastAction P (SeqMsg P V) V)}
    (hs0 : ss 0 = (zeroFaultTotalOrderAlg (V := V) leader).start inp)
    (he : (zeroFaultTotalOrderAlg (V := V) leader).lts.OmegaExecution ss xs)
    (q : P) (N i : ℕ) (hi : i < (seqRunLog leader xs N).length) :
    ∃ t < N, ⟨q, Sum.inr (.ordered i (seqRunLog leader xs N)[i])⟩ ∈ (ss (t + 1)).msgs := by
  induction N generalizing i with
  | zero => simp [seqRunLog] at hi
  | succ n ihn =>
    by_cases hin : i < (seqRunLog leader xs n).length
    · obtain ⟨t, ht_lt, hmsg⟩ := ihn i hin
      have hget := (seqRunLog_prefix leader xs (Nat.le_succ n)).getElem hin
      exact ⟨t, by omega, hget ▸ hmsg⟩
    · rcases seqStepLog_cases leader (seqRunLog leader xs n) (xs n) with
        heq | ⟨propItem, hact, hlog_succ⟩
      · change i < (seqStepLog leader (seqRunLog leader xs n) (xs n)).length at hi
        rw [heq] at hi
        omega
      · have hlen : seqRunLog leader xs (n + 1) = seqRunLog leader xs n ++ [propItem] := hlog_succ
        obtain rfl : i = (seqRunLog leader xs n).length := by
          simp only [hlen, List.length_append, List.length_singleton] at hi
          omega
        rcases hact ▸ he n with ⟨_, hstep_n⟩
        refine ⟨n, Nat.lt_succ_self n, ?_⟩
        rw [hstep_n]
        simp [hlen, zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent,
          (seqInv_runLog hs0 he n).nextSlot_eq]

/-- Core liveness helper: in any `0`-admissible run, every message assigned a slot
`m < (seqRunLog leader xs K).length` is eventually delivered at every process `q`. -/
private theorem zeroFaultTotalOrderAlg_eventually_delivers_slot
    {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {leader : P} {inp : P → V}
    {ss : ωSequence (BcastState P (SeqMsg P V) (SeqState P V) V)}
    {xs : ωSequence (BcastAction P (SeqMsg P V) V)}
    (hadm : (zeroFaultTotalOrderAlg (V := V) leader).AdmissibleRun inp 0 ss xs)
    (K m : ℕ) (hm : m < (seqRunLog leader xs K).length) (q : P) :
    ∃ k', (seqRunLog leader xs K)[m] ∈ ((ss k').proc q).delivered := by
  have hfair_q := bcastProcFair_of_admissibleZero hadm q
  rcases hadm with ⟨hs0, he, _, _⟩
  have hex_recv : ∀ i : Fin (m + 1),
      ∃ j, xs j = some ⟨q, Sum.inr (.ordered i.val
        ((seqRunLog leader xs K)[i.val]'(by omega)))⟩ := fun i => by
    obtain ⟨t, _, hmsg⟩ := seqRunLog_ordered_sent hs0 he q K i.val (by omega)
    obtain ⟨j, _, hxj⟩ := hfair_q _ rfl (t + 1) hmsg
    exact ⟨j, hxj⟩
  choose jFn hjFn using hex_recv
  obtain ⟨iMax, _, hiMax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1))) jFn Finset.univ_nonempty
  let K' := max K (jFn iMax + 1)
  have hinv := seqInv_runLog hs0 he K'
  have hm_lt_nd : m < ((ss K').proc q).state.nextDeliver := by
    by_contra hge
    let idx : Fin (m + 1) := ⟨((ss K').proc q).state.nextDeliver, by omega⟩
    rcases hjFn idx ▸ he (jFn idx) with ⟨_, hstep⟩
    have hin : ⟨idx.val, (seqRunLog leader xs K)[idx.val]'(by omega)⟩ ∈
        ((ss (jFn idx + 1)).proc q).state.buf := by
      rw [hstep]
      simp [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent]
    have hle : jFn idx + 1 ≤ K' := le_trans (Nat.succ_le_succ (hiMax idx (Finset.mem_univ _)))
      (Nat.le_max_right _ _)
    have hisSome := lookupSlot_isSome_of_mem (seqBuf_mono he hle q _ hin)
    rw [hinv.buf_drained q] at hisSome
    cases hisSome
  have hpref : seqRunLog leader xs K <+: seqRunLog leader xs K' :=
    seqRunLog_prefix leader xs (Nat.le_max_left K (jFn iMax + 1))
  refine ⟨K', ?_⟩
  rw [hinv.delivered_eq q, hpref.getElem hm]
  have hlen : m < ((seqRunLog leader xs K').take ((ss K').proc q).state.nextDeliver).length := by
    have := hpref.length_le
    simp only [List.length_take]
    omega
  simpa [List.getElem_take] using List.getElem_mem hlen

/-! ### Broadcast specification properties for `zeroFaultTotalOrderAlg` -/

/-- One-shot `Validity` (`0` faults) for `zeroFaultTotalOrderAlg leader`. -/
private theorem zeroFaultTotalOrderAlg_validity
    {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] (leader : P) :
    (zeroFaultTotalOrderAlg (V := V) leader).Validity 0 := by
  intro inp ss xs hadm p _
  have hfair_p := bcastProcFair_of_admissibleZero hadm p
  have hfair_l := bcastProcFair_of_admissibleZero hadm leader
  have hin0 : (⟨p, Sum.inl (inp p)⟩ : BcastEvent P (SeqMsg P V) V) ∈ (ss 0).msgs := by
    rw [hadm.1]
    exact Multiset.mem_map.mpr ⟨p, Finset.mem_univ p, rfl⟩
  obtain ⟨j₁, _, hxj₁⟩ := hfair_p _ rfl 0 hin0
  have hprop_in :
      (⟨leader, Sum.inr (.propose ⟨p, inp p⟩)⟩ : BcastEvent P (SeqMsg P V) V) ∈
        (ss (j₁ + 1)).msgs := by
    rcases hxj₁ ▸ hadm.2.1 j₁ with ⟨_, hstep₁⟩
    rw [hstep₁]
    simp [zeroFaultTotalOrderAlg, TotalOrderBroadcastAlg.recvEvent]
  obtain ⟨j₂, _, hxj₂⟩ := hfair_l _ rfl (j₁ + 1) hprop_in
  have hlog : seqRunLog leader xs (j₂ + 1) = seqRunLog leader xs j₂ ++ [⟨p, inp p⟩] := by
    change seqStepLog leader (seqRunLog leader xs j₂) (xs j₂) = _
    simp [hxj₂, seqStepLog]
  obtain ⟨k', hk'⟩ := zeroFaultTotalOrderAlg_eventually_delivers_slot hadm
    (j₂ + 1) (seqRunLog leader xs j₂).length (by simp [hlog]) p
  exact ⟨k', by simpa [hlog] using hk'⟩

/-- One-shot `Integrity` (`0` faults) for `zeroFaultTotalOrderAlg leader`. -/
private theorem zeroFaultTotalOrderAlg_integrity
    {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] (leader : P) :
    (zeroFaultTotalOrderAlg (V := V) leader).Integrity 0 := by
  rintro inp ss xs ⟨hs0, he, _, _⟩ p _ k
  have hinv_k := seqInv_runLog hs0 he k
  rw [hinv_k.delivered_eq p]
  exact ⟨hinv_k.log_nodup.take, fun m hm => hinv_k.log_wf m (List.mem_of_mem_take hm)⟩

/-- One-shot `Agreement` (`0` faults) for `zeroFaultTotalOrderAlg leader`. -/
private theorem zeroFaultTotalOrderAlg_agreement
    {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] (leader : P) :
    (zeroFaultTotalOrderAlg (V := V) leader).Agreement 0 := by
  intro inp ss xs hadm p q _ _ m k hm
  rw [(seqInv_runLog hadm.1 hadm.2.1 k).delivered_eq p] at hm
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take hm)
  exact zeroFaultTotalOrderAlg_eventually_delivers_slot hadm k idx hidx q

/-- Non-uniform `TotalOrder` (`0` faults) for `zeroFaultTotalOrderAlg leader`. -/
private theorem zeroFaultTotalOrderAlg_totalOrder
    {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] (leader : P) :
    (zeroFaultTotalOrderAlg (V := V) leader).TotalOrder 0 := by
  rintro inp ss xs ⟨hs0, he, _, _⟩ p q _ _ m₁ m₂ k₁ k₂ hm₁p hm₂p hm₁q hm₂q
  have hpref_p : ((ss k₁).proc p).delivered <+: seqRunLog leader xs (max k₁ k₂) := by
    rw [(seqInv_runLog hs0 he k₁).delivered_eq p]
    exact (List.take_prefix _ _).trans (seqRunLog_prefix leader xs (Nat.le_max_left k₁ k₂))
  have hpref_q : ((ss k₂).proc q).delivered <+: seqRunLog leader xs (max k₁ k₂) := by
    rw [(seqInv_runLog hs0 he k₂).delivered_eq q]
    exact (List.take_prefix _ _).trans (seqRunLog_prefix leader xs (Nat.le_max_right k₁ k₂))
  rw [hpref_p.idxOf_eq_of_mem hm₁p, hpref_p.idxOf_eq_of_mem hm₂p,
    hpref_q.idxOf_eq_of_mem hm₁q, hpref_q.idxOf_eq_of_mem hm₂q]

/-- One-shot `0`-fault solvability step (toward #7297): `zeroFaultTotalOrderAlg leader` satisfies
`SolvesTotalOrderBroadcast 0` on any finite process set `P`. -/
theorem zeroFaultTotalOrderAlg_solves {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (leader : P) :
    (zeroFaultTotalOrderAlg (V := V) leader).SolvesTotalOrderBroadcast 0 :=
  ⟨⟨zeroFaultTotalOrderAlg_validity leader,
    zeroFaultTotalOrderAlg_integrity leader,
    zeroFaultTotalOrderAlg_agreement leader⟩,
   zeroFaultTotalOrderAlg_totalOrder leader⟩

end ZeroFaultSequencer

end Cslib.Distributed.CausalBroadcast
