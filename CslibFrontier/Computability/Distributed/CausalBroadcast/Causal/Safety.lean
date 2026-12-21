/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.CausalBroadcast.Causal.Defs
import Mathlib.Data.Nat.Find

/-!
# Single-Group Vector-Clock Asynchronous Causal Broadcast Safety Proofs

This module establishes the inductive safety invariant (`BSSInv`, kept `private`) and safety
theorems for the Birman–Schiper–Stephenson `CBCAST` protocol (`bssLTS F`): uniform integrity
(`bss_integrity`), duplicate freedom (`bss_no_duplicates`), exact vector-clock characterization of
causal precedence (`bss_causalPrec_iff_ts_lt`), and uniform causal delivery order
(`bss_causal_delivery`), together with state invariants consumed by liveness in
`CausalBroadcast.Causal`.

## Main results

* `Cslib.Distributed.CausalBroadcast.bss_integrity`: every packet delivered at any process (faulty
  or correct) was previously broadcast by `pkt.sender`.
* `Cslib.Distributed.CausalBroadcast.bss_no_duplicates`: duplicate-free delivery (`delivered.Nodup`)
  at every process.
* `Cslib.Distributed.CausalBroadcast.bss_causalPrec_iff_ts_lt`: exact vector-clock characterization
  `CausalPrec xl b₁ b₂ ↔ b₁.ts < b₂.ts` for broadcast packets in `bssLTS F`.
* `Cslib.Distributed.CausalBroadcast.bss_causal_delivery`: uniform causal delivery order at every
  process `q` (crashed or correct).

## References

* [K. Birman, A. Schiper, P. Stephenson, *Lightweight causal and atomic group
  multicast*][BirmanSchiperStephenson1991]
* [V. Hadzilacos, S. Toueg, *A modular approach to fault-tolerant broadcasts and related
  problems*][HadzilacosToueg1994]
-/

public section

namespace Cslib.Distributed.CausalBroadcast

open Cslib

section Invariants

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

private theorem bssStateAt_succ (xl : List (BSSAction P V)) {i : ℕ} (hi : i < xl.length) :
    bssStateAt xl (i + 1) = bssStep (bssStateAt xl i) xl[i] := by
  simp only [bssStateAt, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    bssRun, List.foldl_append, List.foldl_cons, List.foldl_nil]

omit [Fintype P] [DecidableEq V] in
private theorem emittedPacket_ts {s : BSSState P V} {act : BSSAction P V} {b : Packet P V}
    (h : emittedPacket s act = some b) :
    b.ts = bssNextTimestamp (s.proc b.sender).vt b.sender := by
  cases act <;> simp only [emittedPacket, Option.some.injEq, reduceCtorEq] at h
  all_goals
    subst h
    rfl

@[local simp]
private theorem broadcastIn_append (xl : List (BSSAction P V)) (act : BSSAction P V) :
    BroadcastIn (xl ++ [act]) =
      BroadcastIn xl ∪ {b | emittedPacket (bssRun (bssInit P V) xl) act = some b} := by
  ext b
  refine ⟨fun ⟨i, hi, hem⟩ => ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < xl.length
    · exact .inl ⟨i, hlt, by rwa [emittedPacket_append_of_lt xl act hlt] at hem⟩
    · obtain rfl : i = xl.length := by omega
      exact .inr (by simpa [bssStateAt_append_of_le, bssStateAt_length] using hem)
  · rintro (⟨i, hi, hem⟩ | hem)
    · exact ⟨i, by simp; omega, by rwa [emittedPacket_append_of_lt xl act hi]⟩
    · exact ⟨xl.length, by simp, by simpa [bssStateAt_append_of_le, bssStateAt_length] using hem⟩

/-! ### Inductive protocol invariant -/

/-- Inductive global invariant of the Birman–Schiper–Stephenson `CBCAST` protocol along any valid
trace `xl` reaching `s = bssRun (bssInit P V) xl`. -/
private structure BSSInv (xl : List (BSSAction P V)) (s : BSSState P V) : Prop where
  /-- Every in-flight packet was broadcast in `xl`. -/
  inFlight_wf : ∀ m ∈ s.inFlight, m.pkt ∈ BroadcastIn xl
  /-- Every buffered packet at `q` was broadcast in `xl`. -/
  pending_wf : ∀ q pkt, pkt ∈ (s.proc q).pending → pkt ∈ BroadcastIn xl
  /-- Every delivered packet at `q` was broadcast in `xl`. -/
  delivered_mem : ∀ q pkt, pkt ∈ (s.proc q).delivered → pkt ∈ BroadcastIn xl
  /-- Every delivered packet at `q` has timestamp bounded by `(s.proc q).vt`. -/
  ts_le_vt : ∀ q pkt, pkt ∈ (s.proc q).delivered → pkt.ts ≤ (s.proc q).vt
  /-- Each process's `delivered` log is duplicate-free. -/
  delivered_nodup : ∀ q, (s.proc q).delivered.Nodup
  /-- If `(s.proc q).vt r ≥ k ≥ 1`, then `q` has already delivered a packet from `r` with
  sender-coordinate `k`. -/
  exists_delivered_of_le_vt :
    ∀ q r k, 1 ≤ k → k ≤ (s.proc q).vt r →
      ∃ pkt ∈ (s.proc q).delivered, pkt.sender = r ∧ pkt.ts r = k

private theorem bssValidTrace_append_iff (F : Set P) (s₀ : BSSState P V)
    (xl : List (BSSAction P V)) (act : BSSAction P V) :
    bssValidTrace F s₀ (xl ++ [act]) ↔
      bssValidTrace F s₀ xl ∧ BSSEnabled F (bssRun s₀ xl) act := by
  induction xl generalizing s₀ with
  | nil => simp [bssValidTrace, bssRun]
  | cons a xl ih =>
    simp only [List.cons_append, bssValidTrace, bssRun, List.foldl_cons]
    exact (and_congr_right fun _ => ih (bssStep s₀ a)).trans and_assoc.symm

/-! ### Step-preservation lemmas for `BSSInv` -/

/-- Shared invariant-preservation kernel when process `p` increments `vt pkt.sender` by `1` and
appends `pkt` to `(s.proc p).delivered` (covering both local broadcast and remote delivery). -/
private theorem bssInv_of_append_delivered {xl : List (BSSAction P V)}
    {s s' : BSSState P V} (hinv : BSSInv xl s) {act : BSSAction P V}
    {p : P} {pkt : Packet P V} {pend' : Multiset (Packet P V)} {halted' : Bool}
    (hs'_proc : s'.proc = Function.update s.proc p
      ⟨Function.update (s.proc p).vt pkt.sender ((s.proc p).vt pkt.sender + 1),
        pend', (s.proc p).delivered ++ [pkt], halted'⟩)
    (hpkt_mem : pkt ∈ BroadcastIn (xl ++ [act]))
    (hinFlight : ∀ m ∈ s'.inFlight, m.pkt ∈ BroadcastIn (xl ++ [act]))
    (hpend : ∀ b ∈ pend', b ∈ BroadcastIn (xl ++ [act]))
    (hpkt_ts_sender : pkt.ts pkt.sender = (s.proc p).vt pkt.sender + 1)
    (hpkt_ts_le : pkt.ts ≤
      Function.update (s.proc p).vt pkt.sender ((s.proc p).vt pkt.sender + 1)) :
    BSSInv (xl ++ [act]) s' where
  inFlight_wf := hinFlight
  pending_wf q b hb := by
    rw [hs'_proc, Function.update_apply] at hb
    split_ifs at hb with hqp
    · exact hpend b hb
    · simp [hinv.pending_wf q b hb]
  delivered_mem q b hb := by
    rw [hs'_proc, Function.update_apply] at hb
    split_ifs at hb with hqp
    · rcases List.mem_append.mp hb with hb | hb
      · simp [hinv.delivered_mem p b hb]
      · exact List.mem_singleton.mp hb ▸ hpkt_mem
    · simp [hinv.delivered_mem q b hb]
  ts_le_vt q b hb := by
    rw [hs'_proc] at hb ⊢
    rcases eq_or_ne q p with rfl | hqp
    · simp only [Function.update_self, List.mem_append, List.mem_singleton] at hb ⊢
      exact hb.elim
        (fun h => le_trans (hinv.ts_le_vt q b h) (le_update_self_iff.mpr (Nat.le_succ _)))
        (· ▸ hpkt_ts_le)
    · rw [Function.update_of_ne hqp] at hb ⊢
      exact hinv.ts_le_vt q b hb
  delivered_nodup q := by
    rw [hs'_proc]
    rcases eq_or_ne q p with rfl | hqp
    · simp only [Function.update_self, List.nodup_append, List.nodup_singleton, true_and]
      refine ⟨hinv.delivered_nodup q, fun b hb b' hb' hbeq => ?_⟩
      rw [hbeq, List.mem_singleton.mp hb'] at hb
      exact absurd (hpkt_ts_sender ▸ hinv.ts_le_vt q pkt hb pkt.sender) (Nat.not_succ_le_self _)
    · rw [Function.update_of_ne hqp]
      exact hinv.delivered_nodup q
  exists_delivered_of_le_vt q r k hk1 hkle := by
    rw [hs'_proc] at hkle ⊢
    rcases eq_or_ne q p with rfl | hqp
    · simp only [Function.update_self, List.mem_append, List.mem_singleton] at hkle ⊢
      by_cases h : r = pkt.sender ∧ k = (s.proc q).vt pkt.sender + 1
      · exact ⟨pkt, .inr rfl, h.1.symm, h.1 ▸ hpkt_ts_sender.trans h.2.symm⟩
      · have hle : k ≤ (s.proc q).vt r := by
          rcases eq_or_ne r pkt.sender with rfl | hrs
          · simp only [Function.update_self, true_and] at hkle h
            omega
          · rwa [Function.update_of_ne hrs] at hkle
        exact (hinv.exists_delivered_of_le_vt q r k hk1 hle).imp fun _ ⟨hb, hs, hk⟩ =>
          ⟨.inl hb, hs, hk⟩
    · rw [Function.update_of_ne hqp] at hkle ⊢
      exact hinv.exists_delivered_of_le_vt q r k hk1 hkle

private theorem bssInv_of_vt_delivered_eq {xl : List (BSSAction P V)}
    {s : BSSState P V} (hinv : BSSInv xl s) {act : BSSAction P V}
    (hvt : ∀ q, ((bssStep s act).proc q).vt = (s.proc q).vt)
    (hdeliv : ∀ q, ((bssStep s act).proc q).delivered = (s.proc q).delivered)
    (hinFlight : ∀ m ∈ (bssStep s act).inFlight, m.pkt ∈ BroadcastIn xl)
    (hpending : ∀ q b, b ∈ ((bssStep s act).proc q).pending → b ∈ BroadcastIn xl) :
    BSSInv (xl ++ [act]) (bssStep s act) where
  inFlight_wf m hm := by simp [hinFlight m hm]
  pending_wf q b hb := by simp [hpending q b hb]
  delivered_mem q b hb := by simp [hinv.delivered_mem q b ((hdeliv q) ▸ hb)]
  ts_le_vt q b hb := (hvt q).symm ▸ hinv.ts_le_vt q b ((hdeliv q) ▸ hb)
  delivered_nodup q := (hdeliv q).symm ▸ hinv.delivered_nodup q
  exists_delivered_of_le_vt q r k hk1 hkle :=
    (hdeliv q).symm ▸ hinv.exists_delivered_of_le_vt q r k hk1 ((hvt q) ▸ hkle)

private theorem bssInv_of_validTrace {F : Set P} {xl : List (BSSAction P V)}
    (hv : bssValidTrace F (bssInit P V) xl) :
    BSSInv xl (bssRun (bssInit P V) xl) := by
  induction xl using List.reverseRecOn with
  | nil =>
    exact ⟨by simp [bssRun, bssInit], by simp [bssRun, bssInit], by simp [bssRun, bssInit],
      by simp [bssRun, bssInit], by simp [bssRun, bssInit],
      fun q r k hk1 hkle => by simp [bssRun, bssInit] at hkle; omega⟩
  | append_singleton xl act ih =>
    obtain ⟨hv_xl, hen⟩ := (bssValidTrace_append_iff F (bssInit P V) xl act).mp hv
    have hinv := ih hv_xl
    set s := bssRun (bssInit P V) xl
    rw [bssRun_append]
    change BSSInv (xl ++ [act]) (bssStep s act)
    cases act with
    | broadcast p payload | crashBroadcast p dests payload =>
      refine bssInv_of_append_delivered hinv (pkt := bssBroadcastPacket s p payload) rfl
        (by simp [emittedPacket, s])
        (fun m hm => by
          rcases Multiset.mem_add.mp hm with hm | hm
          · simp [hinv.inFlight_wf m hm]
          · obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hm
            simp [emittedPacket, s])
        (fun b hb => by simp [hinv.pending_wf p b hb])
        (by simp [bssBroadcastPacket, bssNextTimestamp]) le_rfl
    | recv m =>
      refine bssInv_of_vt_delivered_eq hinv
        (fun q => by simp [bssStep, bssExecRecv, Function.apply_update (fun _ => BSSProcState.vt)])
        (fun q => by simp [bssStep, bssExecRecv,
          Function.apply_update (fun _ => BSSProcState.delivered)])
        (fun m' hm' => hinv.inFlight_wf m' (Multiset.mem_of_mem_erase hm'))
        (fun q b hb => ?_)
      rcases eq_or_ne q m.dest with rfl | hq_dest
      · simp only [bssStep, bssExecRecv, Function.update_self, Multiset.mem_cons] at hb
        exact hb.elim (· ▸ hinv.inFlight_wf m hen.1) (hinv.pending_wf _ b)
      · exact hinv.pending_wf q b (by simpa [bssStep, bssExecRecv, hq_dest] using hb)
    | deliver p pkt =>
      rcases hen with ⟨_, hpkt_pend, hdeliv⟩
      exact bssInv_of_append_delivered hinv rfl
        (by simp [hinv.pending_wf p pkt hpkt_pend])
        (fun m hm => by simp [hinv.inFlight_wf m hm])
        (fun b hb => by simp [hinv.pending_wf p b (Multiset.mem_of_mem_erase hb)])
        hdeliv.1
        (fun r => by by_cases hrs : r = pkt.sender <;> simp [hrs, hdeliv.1, hdeliv.2])
    | crash p =>
      exact bssInv_of_vt_delivered_eq hinv
        (fun q => by simp [bssStep, bssExecCrash, Function.apply_update (fun _ => BSSProcState.vt)])
        (fun q => by simp [bssStep, bssExecCrash,
          Function.apply_update (fun _ => BSSProcState.delivered)])
        hinv.inFlight_wf
        (fun q b hb => hinv.pending_wf q b (by
          simpa [bssStep, bssExecCrash, Function.apply_update (fun _ => BSSProcState.pending)]
            using hb))
    | stutter =>
      exact bssInv_of_vt_delivered_eq hinv (fun _ => rfl) (fun _ => rfl)
        hinv.inFlight_wf hinv.pending_wf

private theorem bssInv_of_mTr {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s) : BSSInv xl s :=
  let ⟨hv, hs⟩ := (bssLTS_mTr_iff F (bssInit P V) xl s).mp hmtr
  hs ▸ bssInv_of_validTrace hv

/-! ### Integrity, duplicate freedom, and reachable-state vector-clock properties -/

/-- Single-group single-hop `CBCAST` uniform-integrity step (toward #7297, after
[BirmanSchiperStephenson1991], §5.1, p. 281 and [HadzilacosToueg1994], §3.1, p. 10 & §3.8, p. 14):
in any execution of `bssLTS F` (for arbitrary `F : Set P`), every packet delivered at any process
`q` (faulty or correct) was broadcast earlier in the trace by `pkt.sender`. -/
theorem bss_integrity {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s) (q : P) {pkt : Packet P V}
    (hdeliv : pkt ∈ (s.proc q).delivered) :
    pkt ∈ BroadcastIn xl :=
  (bssInv_of_mTr hmtr).delivered_mem q pkt hdeliv

/-- Single-group single-hop `CBCAST` duplicate-freedom step (toward #7297, after
[BirmanSchiperStephenson1991], §5.1, p. 281 and [HadzilacosToueg1994], §3.1, p. 10 & §3.8, p. 14):
in any reachable state of `bssLTS F` (for arbitrary `F : Set P`), every process `q`'s delivery log
`(s.proc q).delivered` contains no duplicate packets. -/
theorem bss_no_duplicates {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s) (q : P) :
    (s.proc q).delivered.Nodup :=
  (bssInv_of_mTr hmtr).delivered_nodup q

/-- Every packet buffered in `(s.proc q).pending` along a reachable trace was broadcast in `xl`. -/
theorem bss_pending_mem_broadcastIn {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s) (q : P) {pkt : Packet P V}
    (hpend : pkt ∈ (s.proc q).pending) :
    pkt ∈ BroadcastIn xl :=
  (bssInv_of_mTr hmtr).pending_wf q pkt hpend

/-- Every packet delivered at `q` has vector timestamp bounded by `(s.proc q).vt`. -/
theorem bss_delivered_ts_le_vt {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s) (q : P) {pkt : Packet P V}
    (hdeliv : pkt ∈ (s.proc q).delivered) :
    pkt.ts ≤ (s.proc q).vt :=
  (bssInv_of_mTr hmtr).ts_le_vt q pkt hdeliv

/-- If `1 ≤ k ≤ (s.proc q).vt r`, then `q` has delivered a packet from `r` with sender-coordinate
`k`. -/
theorem bss_exists_delivered_of_le_vt {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s) (q r : P) {k : ℕ}
    (hk1 : 1 ≤ k) (hkle : k ≤ (s.proc q).vt r) :
    ∃ pkt ∈ (s.proc q).delivered, pkt.sender = r ∧ pkt.ts r = k :=
  (bssInv_of_mTr hmtr).exists_delivered_of_le_vt q r k hk1 hkle

/-! ### Vector-clock characterization and causal delivery order -/

private theorem validTrace_take {F : Set P} {s₀ : BSSState P V} {xl : List (BSSAction P V)}
    (hv : bssValidTrace F s₀ xl) (i : ℕ) :
    bssValidTrace F s₀ (xl.take i) := by
  induction xl generalizing s₀ i with
  | nil => simp [bssValidTrace]
  | cons act xl ih =>
    cases i
    exacts [trivial, ⟨hv.1, ih hv.2 _⟩]

/-- Two packets emitted by the same sender at steps `i` and `j` of a trace satisfy
`i < j ↔ b₁.ts < b₂.ts` and `i < j ↔ b₁.ts b₁.sender < b₂.ts b₂.sender`. -/
private theorem same_sender_emit_lt_iff {xl : List (BSSAction P V)}
    {i j : ℕ} (hi : i < xl.length) (hj : j < xl.length)
    {b₁ b₂ : Packet P V}
    (hbi : emittedPacket (bssStateAt xl i) xl[i] = some b₁)
    (hbj : emittedPacket (bssStateAt xl j) xl[j] = some b₂)
    (hsend : b₁.sender = b₂.sender) :
    (i < j ↔ b₁.ts < b₂.ts) ∧ (i < j ↔ b₁.ts b₁.sender < b₂.ts b₂.sender) := by
  have hdir : ∀ {i j : ℕ} (hi : i < xl.length) (_ : j < xl.length) {b₁ b₂ : Packet P V},
      i < j → emittedPacket (bssStateAt xl i) xl[i] = some b₁ →
      emittedPacket (bssStateAt xl j) xl[j] = some b₂ → b₁.sender = b₂.sender →
      b₁.ts < b₂.ts ∧ b₁.ts b₁.sender < b₂.ts b₂.sender := by
    intro i j hi hj b₁ b₂ hij hbi hbj hsend
    have hstep : ((bssStateAt xl (i + 1)).proc b₁.sender).vt = b₁.ts := by
      rw [bssStateAt_succ xl hi]
      cases hact : xl[i] <;> simp only [hact, emittedPacket, Option.some.injEq, reduceCtorEq] at hbi
      all_goals
        subst hbi
        simp [bssStep, bssExecBroadcast, bssExecCrashBroadcast, bssBroadcastPacket]
    have hmono : b₁.ts ≤ ((bssStateAt xl j).proc b₂.sender).vt := by
      rw [← hsend, ← hstep]
      have hsplit : xl.take j = xl.take (i + 1) ++ (xl.take j).drop (i + 1) := by
        conv_lhs => rw [← List.take_append_drop (i + 1) (xl.take j)]
        rw [List.take_take, Nat.min_eq_left hij]
      simp only [bssStateAt]
      rw [hsplit, bssRun_append]
      exact bssRun_vt_le (bssStateAt xl (i + 1)) ((xl.take j).drop (i + 1)) b₁.sender
    exact ⟨lt_of_le_of_lt hmono
        ((emittedPacket_ts hbj) ▸ lt_update_self_iff.mpr (Nat.lt_succ_self _)),
      by
        rw [emittedPacket_ts hbj, bssNextTimestamp, Function.update_self, hsend]
        exact Nat.lt_succ_of_le (hmono b₂.sender)⟩
  refine ⟨⟨fun hij => (hdir hi hj hij hbi hbj hsend).1, fun hlt => ?_⟩,
    ⟨fun hij => (hdir hi hj hij hbi hbj hsend).2, fun hlt => ?_⟩⟩ <;>
  · rcases lt_trichotomy i j with hij | rfl | hji
    · exact hij
    · cases hbi.symm.trans hbj
      exact (lt_irrefl _ hlt).elim
    · exact absurd hlt (lt_asymm (by first
        | exact (hdir hj hi hji hbj hbi hsend.symm).1
        | exact (hdir hj hi hji hbj hbi hsend.symm).2))

/-- If `q`'s clock after the prefix `xl.take j` covers the sender coordinate of a broadcast packet,
then `q` had delivered that packet by then. -/
private theorem mem_delivered_take_of_ts_le {F : Set P} {xl : List (BSSAction P V)}
    (hv : bssValidTrace F (bssInit P V) xl) {pkt : Packet P V} (hpkt : pkt ∈ BroadcastIn xl)
    (j : ℕ) {q : P} (hle : pkt.ts pkt.sender ≤ ((bssStateAt xl j).proc q).vt pkt.sender) :
    pkt ∈ ((bssStateAt xl j).proc q).delivered := by
  have hinv_j := bssInv_of_validTrace (validTrace_take hv j)
  obtain ⟨i', hi', hpi⟩ := hpkt
  have hpos : 1 ≤ pkt.ts pkt.sender := by
    rw [emittedPacket_ts hpi, bssNextTimestamp, Function.update_self]
    omega
  obtain ⟨b, hb, hs, ht⟩ := hinv_j.exists_delivered_of_le_vt q _ _ hpos hle
  obtain ⟨i, hi, hbi⟩ := broadcastIn_take_subset xl j (hinv_j.delivered_mem q b hb)
  have heq : i = i' := by
    rcases lt_trichotomy i i' with h | rfl | h
    · exact (((same_sender_emit_lt_iff hi hi' hbi hpi hs).2.mp h).ne (hs.symm ▸ ht)).elim
    · rfl
    · exact (((same_sender_emit_lt_iff hi' hi hpi hbi hs.symm).2.mp h).ne' (hs.symm ▸ ht)).elim
  subst heq
  cases hbi.symm.trans hpi
  exact hb

/-- If `q`'s current vector clock covers the sender coordinate of a broadcast packet `pkt`, then `q`
has already delivered `pkt`. -/
theorem bss_mem_delivered_of_ts_le {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s) {pkt : Packet P V} (hpkt : pkt ∈ BroadcastIn xl)
    {q : P} (hle : pkt.ts pkt.sender ≤ (s.proc q).vt pkt.sender) :
    pkt ∈ (s.proc q).delivered := by
  obtain ⟨hv, rfl⟩ := (bssLTS_mTr_iff F (bssInit P V) xl s).mp hmtr
  exact bssStateAt_length xl ▸
    mem_delivered_take_of_ts_le hv hpkt xl.length (bssStateAt_length xl ▸ hle)

/-- Vector-clock causal-precedence characterization for single-group single-hop `CBCAST` (toward
#7297, after [BirmanSchiperStephenson1991], §4.3, p. 280): along any execution of `bssLTS F`, for
any two broadcast packets `b₁, b₂ ∈ BroadcastIn xl`, `b₁` causally precedes `b₂` iff
`b₁.ts < b₂.ts`. -/
theorem bss_causalPrec_iff_ts_lt {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s)
    {b₁ b₂ : Packet P V} (hb₁ : b₁ ∈ BroadcastIn xl) (hb₂ : b₂ ∈ BroadcastIn xl) :
    CausalPrec xl b₁ b₂ ↔ b₁.ts < b₂.ts := by
  obtain ⟨hv, rfl⟩ := (bssLTS_mTr_iff F (bssInit P V) xl s).mp hmtr
  refine ⟨fun hprec => ?_, fun hlt => ?_⟩
  · simpa only [Relation.transGen_eq_self] using
      Relation.TransGen.lift (r := CausalStep xl) (p := (· < ·)) Packet.ts (fun _ _ hstep => by
        rcases hstep with ⟨i, j, hi, hj, hij, hbi, hbj, hsend⟩ | ⟨_, j, hj, hbj, hdel⟩
        · exact (same_sender_emit_lt_iff hi hj hbi hbj hsend).1.mp hij
        · exact lt_of_le_of_lt ((bssInv_of_validTrace (validTrace_take hv j)).ts_le_vt _ _ hdel)
            (emittedPacket_ts hbj ▸ lt_update_self_iff.mpr (Nat.lt_succ_self _)))
        b₁ b₂ hprec
  obtain ⟨j, hj, hbj⟩ := hb₂
  by_cases hsend : b₁.sender = b₂.sender
  · obtain ⟨i, hi, hbi⟩ := hb₁
    exact .single (.inl ⟨i, j, hi, hj,
      (same_sender_emit_lt_iff hi hj hbi hbj hsend).1.mpr hlt, hbi, hbj, hsend⟩)
  refine .single (.inr ⟨hb₁, j, hj, hbj, mem_delivered_take_of_ts_le hv hb₁ j ?_⟩)
  have h := hlt.le b₁.sender
  rwa [emittedPacket_ts hbj, bssNextTimestamp, Function.update_of_ne hsend] at h

/-- Single-group single-hop `CBCAST` uniform causal-delivery step (toward #7297, after
[BirmanSchiperStephenson1991], §5.1, Safety, p. 282 and [HadzilacosToueg1994], §3.3 & §3.8, pp. 11,
15): in any execution of `bssLTS F` (for arbitrary `F : Set P`), if `b₁` causally precedes `b₂`
(`CausalPrec xl b₁ b₂`), then at every process `q : P` (faulty or correct) that has delivered `b₂`,
`b₁` has already been delivered at `q` strictly prior to `b₂`. -/
theorem bss_causal_delivery {F : Set P} {xl : List (BSSAction P V)} {s : BSSState P V}
    (hmtr : (bssLTS F).MTr (bssInit P V) xl s)
    {b₁ b₂ : Packet P V} (hb₁ : b₁ ∈ BroadcastIn xl) (hb₂ : b₂ ∈ BroadcastIn xl)
    (hprec : CausalPrec xl b₁ b₂) (q : P) (hdel₂ : b₂ ∈ (s.proc q).delivered) :
    b₁ ∈ (s.proc q).delivered ∧
      (s.proc q).delivered.idxOf b₁ < (s.proc q).delivered.idxOf b₂ := by
  have hts_lt : b₁.ts < b₂.ts := (bss_causalPrec_iff_ts_lt hmtr hb₁ hb₂).mp hprec
  obtain ⟨hv, rfl⟩ := (bssLTS_mTr_iff F (bssInit P V) xl s).mp hmtr
  have hex : ∃ m, m ≤ xl.length ∧ b₂ ∈ ((bssStateAt xl m).proc q).delivered :=
    ⟨xl.length, le_rfl, by rwa [bssStateAt_length]⟩
  obtain ⟨hm_le, hm_del₂⟩ := Nat.find_spec hex
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := Nat.exists_eq_add_one_of_ne_zero fun h => by
    rw [h] at hm_del₂
    simp [bssStateAt, bssRun, bssInit] at hm_del₂
  have hk_lt_len : k < xl.length := by omega
  have hnot_del₂_k : b₂ ∉ ((bssStateAt xl k).proc q).delivered := fun h =>
    Nat.find_min hex (by omega : k < Nat.find hex) ⟨by omega, h⟩
  have hen_k : BSSEnabled F (bssStateAt xl k) xl[k] := by
    have htake : xl.take (k + 1) = xl.take k ++ [xl[k]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk_lt_len, Option.toList_some]
    exact ((bssValidTrace_append_iff F _ _ _).mp (htake ▸ validTrace_take hv (k + 1))).2
  rw [hk, bssStateAt_succ xl hk_lt_len] at hm_del₂
  have hdeliv₂ : Deliverable ((bssStateAt xl k).proc q).vt b₂ := by
    cases hp : xl[k] with
    | broadcast p payload | crashBroadcast p _ payload =>
      rw [hp] at hm_del₂
      rcases eq_or_ne p q with rfl | hpq
      · obtain rfl : b₂ = bssBroadcastPacket (bssStateAt xl k) p payload := by
          simpa [bssStep, bssExecBroadcast, bssExecCrashBroadcast, hnot_del₂_k] using hm_del₂
        exact ⟨by simp [bssBroadcastPacket, bssNextTimestamp],
          fun r hr => by
            simp only [bssBroadcastPacket, bssNextTimestamp] at hr ⊢
            simp [hr]⟩
      · simp [bssStep, bssExecBroadcast, bssExecCrashBroadcast, Function.update_of_ne hpq.symm,
          hnot_del₂_k] at hm_del₂
    | deliver p pkt =>
      rw [hp] at hm_del₂ hen_k
      rcases eq_or_ne p q with rfl | hpq
      · obtain rfl : b₂ = pkt := by simpa [bssStep, bssExecDeliver, hnot_del₂_k] using hm_del₂
        exact hen_k.2.2
      · simp [bssStep, bssExecDeliver, Function.update_of_ne hpq.symm, hnot_del₂_k] at hm_del₂
    | recv _ | crash _ | stutter =>
      rw [hp] at hm_del₂
      exact (hnot_del₂_k (by
        simpa only [bssStep, bssExecRecv, bssExecCrash, Function.update_eq_self,
          Function.apply_update (fun _ => BSSProcState.delivered)] using hm_del₂)).elim
  have hb₁_k : b₁ ∈ ((bssStateAt xl k).proc q).delivered := by
    refine mem_delivered_take_of_ts_le hv hb₁ k ?_
    rcases eq_or_ne b₁.sender b₂.sender with hsend | hsend
    · obtain ⟨i, hi, hbi⟩ := hb₁
      obtain ⟨j, hj, hbj⟩ := hb₂
      have hiff := same_sender_emit_lt_iff hi hj hbi hbj hsend
      have hlt := hiff.2.mp (hiff.1.mpr hts_lt)
      have h1 := hdeliv₂.1
      rw [hsend] at hlt ⊢
      omega
    · exact (hts_lt.le b₁.sender).trans (hdeliv₂.2 b₁.sender hsend)
  obtain ⟨tail, hl_eq⟩ : ((bssStateAt xl k).proc q).delivered <+:
      ((bssRun (bssInit P V) xl).proc q).delivered := by
    simpa only [bssStateAt, ← bssRun_append, List.take_append_drop] using
      bssRun_delivered_prefix (bssStateAt xl k) (xl.drop k) q
  rw [← hl_eq, List.idxOf_append_of_mem hb₁_k, List.idxOf_append_of_notMem hnot_del₂_k]
  exact ⟨List.mem_append_left _ hb₁_k,
    Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem hb₁_k) (Nat.le_add_right _ _)⟩

end Invariants

end Cslib.Distributed.CausalBroadcast
