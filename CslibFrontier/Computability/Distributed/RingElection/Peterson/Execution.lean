/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.RingElection.Peterson.Confluence
public import CslibFrontier.Computability.Distributed.RingElection.Peterson.Phase
import CslibFrontier.Foundations.Data.Fin.OfNat
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.Semantics.LTS.Terminal
import Mathlib.Data.Fintype.Card

/-!
# Canonical Wave Execution and Main Correctness / Message Bounds

Canonical wave execution (`mtr_wave`, decomposed into passive relay forwarding `mtr_wave_relay`
and active delivery `mtr_wave_deliver`), elimination-phase and multi-phase simulation
(`mtr_elimination_phase`, `mtr_allActive_phases`), and confluence transfer to arbitrary
asynchronous FIFO schedules (`twoHopAllActive_elects_leader`, `twoHopAllActive_execMsgs_eq`,
`twoHopAllActive_messages_le`) for all-initially-active basic two-hop unidirectional ring election
(steps towards [Peterson][Peterson1982]).

## Main results

* `Cslib.Distributed.RingElection.twoHopAllActive_elects_leader`: bounded-termination and
  unique-leader step from `twoHopAllActiveInit uid` across all asynchronous FIFO schedules.
* `Cslib.Distributed.RingElection.twoHopAllActive_execMsgs_eq`,
  `Cslib.Distributed.RingElection.twoHopAllActive_messages_le`: complete-run
  `2 * n * twoHopAllActivePhases uid + n` message-count step and `≤ 2 * n * Nat.log 2 n + n`
  bound step from `twoHopAllActiveInit uid`.

## References

* [G. L. Peterson, *An $O(n \log n)$ Unidirectional Algorithm for the Circular Extrema
  Problem*][Peterson1982]
-/

public section

namespace Cslib.Distributed.RingElection

open Cslib
open Cslib.ForMathlib.Fin (ofNat_add_ofNat ofNat_add_one)

/-! ### Canonical wave execution across passive relays and active nodes -/

/-- Points `p + Fin.ofNat n k` on half-open clockwise arcs `0 ≤ k < arcLen A p` (`p ∈ A`) are
pairwise distinct across `A`. -/
private theorem arc_point_inj {n : ℕ} [NeZero n] {A : Finset (Fin n)}
    {p₁ p₂ : Fin n} (hp₁ : p₁ ∈ A) (hp₂ : p₂ ∈ A)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < arcLen A p₁) (hk₂ : k₂ < arcLen A p₂)
    (heq : p₁ + Fin.ofNat n k₁ = p₂ + Fin.ofNat n k₂) :
    p₁ = p₂ ∧ k₁ = k₂ := by
  have key : ∀ {p₁ p₂ : Fin n} {k₁ k₂ : ℕ}, p₁ ∈ A → p₂ ∈ A → k₂ < arcLen A p₂ → k₁ < k₂ →
      p₁ + Fin.ofNat n k₁ ≠ p₂ + Fin.ofNat n k₂ := by
    intro p₁ p₂ k₁ k₂ hp₁ hp₂ hk₂ hlt heq
    rw [← Nat.sub_add_cancel hlt.le, ← ofNat_add_ofNat, ← add_assoc] at heq
    exact (arcLen_bounds_and_mem hp₂).2.2.2 (k₂ - k₁) (by omega) (by omega)
      (add_right_cancel heq ▸ hp₁)
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (key hp₁ hp₂ hk₂ hlt heq).elim
  · exact ⟨add_right_cancel heq, rfl⟩
  · exact (key hp₂ hp₁ hk₁ hgt heq.symm).elim

/-- Delivering the lone message `m` on `t - 1 → t` to a relay `t` with an empty outgoing channel
moves `m` one edge forward and leaves every node unchanged. -/
private theorem twoHopStep_relay {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {t : Fin n} {cfg : TwoHopConfig n U} {m : TwoHopMsg U}
    (hc : cfg.chan (t - 1) = [m]) (hn : cfg.node t = .relay) (he : cfg.chan t = []) :
    (twoHopStep t cfg).node = cfg.node ∧ ∀ e, (twoHopStep t cfg).chan e =
      if e = t then [m] else if e = t - 1 then [] else cfg.chan e := by
  refine ⟨by rw [twoHopStep_node_of_cons hc, hn]; exact Function.update_eq_self_iff.mpr hn.symm,
    fun e => ?_⟩
  have ht : t - 1 ≠ t := fun h => by rw [h, he] at hc; cases hc
  rw [twoHopStep_chan_apply hc, hn]
  by_cases h1 : e = t
  · subst h1; simp [ht.symm, he, twoHopRecv]
  · simp only [h1, ↓reduceIte, List.append_nil]

/-- Stage 1 of a canonical wave: relay every message `[payload p]` (`p ∈ A`) from offset `prog p`
to the end of its passive-relay arc `arcLen A p - 1`, emitting `rem` messages without modifying
any node state. -/
private theorem mtr_wave_relay {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {A : Finset (Fin n)} (payload : Fin n → TwoHopMsg U) {cfg₀ : TwoHopConfig n U}
    (hnode₀ : ∀ i, i ∉ A → cfg₀.node i = .relay) :
    ∀ (rem : ℕ) (prog : Fin n → ℕ) (cfg : TwoHopConfig n U),
      (∑ p ∈ A, (arcLen A p - 1 - prog p) = rem) →
      (∀ p ∈ A, prog p ≤ arcLen A p - 1) →
      cfg.node = cfg₀.node →
      (∀ p ∈ A, cfg.chan (p + Fin.ofNat n (prog p)) = [payload p]) →
      (∀ e : Fin n, (∀ p ∈ A, e ≠ p + Fin.ofNat n (prog p)) → cfg.chan e = []) →
      ∃ (s₁ : List (Fin n)) (cfg₁ : TwoHopConfig n U),
        (twoHopLTS n U).MTr cfg s₁ cfg₁ ∧
        twoHopEmittedMsgs cfg s₁ = rem ∧
        cfg₁.node = cfg₀.node ∧
        (∀ e : Fin n, cfg₁.chan e =
          if e + 1 ∈ A then [payload (prevActive A (e + 1))] else [])
  | 0, prog, cfg, hrem, hprog_le, hnode, hchan_at, hchan_else => by
    have hlast (p) (hp : p ∈ A) : p + Fin.ofNat n (prog p) + 1 = p + Fin.ofNat n (arcLen A p) := by
      have hp_eq := le_antisymm (hprog_le p hp)
        (Nat.sub_eq_zero_iff_le.mp (Finset.sum_eq_zero_iff.mp hrem p hp))
      rw [add_assoc, hp_eq, ofNat_add_one, Nat.sub_add_cancel (arcLen_bounds_and_mem hp).1]
    refine ⟨[], cfg, LTS.MTr.refl, rfl, hnode, fun e => ?_⟩
    split_ifs with heA
    · have hpA := prevActive_mem ⟨e + 1, heA⟩ (e + 1)
      rw [← hchan_at _ hpA]
      exact congrArg _ (add_right_cancel ((hlast _ hpA).trans (nextActive_prevActive heA))).symm
    · exact hchan_else e fun p hp hcontra => heA (hcontra ▸ hlast p hp ▸ nextActive_mem ⟨p, hp⟩ p)
  | r + 1, prog, cfg, hrem, hprog_le, hnode, hchan_at, hchan_else => by
    have hlt {x} (hx : x ∈ A) : prog x < arcLen A x :=
      Nat.lt_of_le_of_lt (hprog_le x hx) (Nat.sub_lt (arcLen_bounds_and_mem hx).1 Nat.zero_lt_one)
    obtain ⟨p, hpA, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hrem.trans_ne r.succ_ne_zero)
    replace hp : prog p + 1 < arcLen A p := by omega
    let t := p + Fin.ofNat n (prog p + 1)
    have ht_pred : t - 1 = p + Fin.ofNat n (prog p) := by
      simp only [t, ← ofNat_add_one, ← add_assoc, add_sub_cancel_right]
    have hchan_pred : cfg.chan (t - 1) = [payload p] := by rw [ht_pred, hchan_at p hpA]
    have hnode_t : cfg.node t = .relay :=
      (congrFun hnode t).trans (hnode₀ t ((arcLen_bounds_and_mem hpA).2.2.2 _ (by omega) hp))
    obtain ⟨hnode', hchan'⟩ := twoHopStep_relay hchan_pred hnode_t <| hchan_else t fun x hx h =>
      let ⟨rfl, hk⟩ := arc_point_inj hpA hx hp (hlt hx) h
      Nat.succ_ne_self _ hk
    let prog' := Function.update prog p (prog p + 1)
    have hrem' : ∑ x ∈ A, (arcLen A x - 1 - prog' x) = r := by
      simp only [prog', Finset.sum_apply_update_of_mem hpA (fun x i => arcLen A x - 1 - i)]
      rw [← Finset.add_sum_erase _ _ hpA] at hrem
      omega
    have hprog'_le (x) (hx : x ∈ A) : prog' x ≤ arcLen A x - 1 := by
      rcases eq_or_ne x p with rfl | hxp
      · simpa only [prog', Function.update_self] using Nat.le_sub_one_of_lt hp
      · simpa only [prog', Function.update_of_ne hxp] using hprog_le x hx
    have hat (x) (hx : x ∈ A) :
        (twoHopStep t cfg).chan (x + Fin.ofNat n (prog' x)) = [payload x] := by
      rw [hchan']
      rcases eq_or_ne x p with rfl | hxp
      · simp only [prog', Function.update_self, t, ↓reduceIte]
      · have h1 : x + Fin.ofNat n (prog x) ≠ t :=
          fun h => hxp (arc_point_inj hx hpA (hlt hx) hp h).1
        have h2 : x + Fin.ofNat n (prog x) ≠ t - 1 :=
          fun h => hxp (arc_point_inj hx hpA (hlt hx) (hlt hpA) (h.trans ht_pred)).1
        simp only [prog', Function.update_of_ne hxp, h1, h2, ↓reduceIte, hchan_at x hx]
    have helse (e : Fin n) (he : ∀ x ∈ A, e ≠ x + Fin.ofNat n (prog' x)) :
        (twoHopStep t cfg).chan e = [] := by
      rw [hchan', ite_eq_right (by simpa only [prog', Function.update_self, t] using he p hpA)]
      split_ifs with h2
      · rfl
      exact hchan_else e fun x hx hx_eq =>
        if hxp : x = p then h2 (hx_eq.trans (hxp ▸ ht_pred.symm))
        else he x hx (by simpa only [prog', Function.update_of_ne hxp] using hx_eq)
    obtain ⟨s, cfg₁, hmtr, hmsgs, hnode₁, hchan₁⟩ :=
      mtr_wave_relay payload hnode₀ r prog' _ hrem' hprog'_le (hnode'.trans hnode) hat helse
    refine ⟨t :: s, cfg₁, LTS.MTr.stepL ⟨by simp [hchan_pred], rfl⟩ hmtr, ?_, hnode₁, hchan₁⟩
    simpa only [twoHopEmittedMsgs, twoHopStepMsgs, hchan_pred, hnode_t, twoHopRecv,
      List.length_singleton, hmsgs] using Nat.add_comm 1 r

/-- Stage 2 of a canonical wave: deliver the waiting predecessor payload to each remaining active
node `q ∈ A \ Done`, emitting `∑ q ∈ A \ Done, (outAt q).sent.length` messages. -/
private theorem mtr_wave_deliver {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {A : Finset (Fin n)} (payload : Fin n → TwoHopMsg U) {cfg₀ : TwoHopConfig n U}
    (hnode₀ : ∀ i, i ∉ A → cfg₀.node i = .relay) :
    let outAt (q : Fin n) := twoHopRecv (cfg₀.node q) (payload (prevActive A q))
    ∀ (rem : ℕ) (Done : Finset (Fin n)) (cfg : TwoHopConfig n U),
      Done ⊆ A →
      (A \ Done).card = rem →
      (∀ i, cfg.node i = if i ∈ Done then (outAt i).nextNode else cfg₀.node i) →
      (∀ e, cfg.chan e =
        (if e + 1 ∈ A \ Done then [payload (prevActive A (e + 1))] else []) ++
          (if e ∈ Done then (outAt e).sent else [])) →
      ∃ (s₂ : List (Fin n)) (cfg₂ : TwoHopConfig n U),
        (twoHopLTS n U).MTr cfg s₂ cfg₂ ∧
        twoHopEmittedMsgs cfg s₂ = ∑ q ∈ A \ Done, (outAt q).sent.length ∧
        (∀ i, cfg₂.node i = if i ∈ A then (outAt i).nextNode else .relay) ∧
        (∀ e, cfg₂.chan e = if e ∈ A then (outAt e).sent else []) := by
  intro outAt rem
  induction rem with
  | zero =>
    intro Done cfg hsub hcard0 hnode_d hchan_d
    obtain rfl : Done = A := hsub.antisymm
      (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard0))
    refine ⟨[], cfg, LTS.MTr.refl, by simp [twoHopEmittedMsgs], fun i => ?_,
      fun e => by simp [hchan_d e]⟩
    by_cases hi : i ∈ Done <;> simp [hnode_d i, hi, hnode₀ i]
  | succ r ih =>
    intro Done cfg hsub hcard_r hnode_d hchan_d
    obtain ⟨q, hq_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (A \ Done).card)
    obtain ⟨hqA, hq_notDone⟩ := Finset.mem_sdiff.mp hq_sdiff
    have hq_pred_chan : cfg.chan (q - 1) =
        payload (prevActive A q) :: (if q - 1 ∈ Done then (outAt (q - 1)).sent else []) := by
      rw [hchan_d (q - 1), sub_add_cancel]
      simp only [hq_sdiff, ↓reduceIte, List.singleton_append]
    have hq_node : cfg.node q = cfg₀.node q := by simp only [hnode_d q, hq_notDone, ↓reduceIte]
    obtain ⟨s, cfg₂, hmtr, hmsgs, hnode₂, hchan₂⟩ :=
      ih (insert q Done) (twoHopStep q cfg) (Finset.insert_subset hqA hsub)
        (by rw [Finset.sdiff_insert, Finset.card_erase_of_mem hq_sdiff]; omega)
        (fun i => by
          rw [twoHopStep_node_of_cons hq_pred_chan, Function.update_apply, hnode_d i]
          by_cases hi : i = q <;> simp [hi, hq_node, outAt])
        (fun e => by
          have hs : (if e ∈ Done then (outAt e).sent else []) ++
              (if e = q then (outAt q).sent else []) =
              if e ∈ insert q Done then (outAt e).sent else [] := by
            by_cases h : e = q <;> simp [h, hq_notDone]
          rw [twoHopStep_chan_apply hq_pred_chan e, hq_node, hchan_d e, ← hs]
          by_cases h1 : e = q - 1
          · subst h1; simp [outAt]
          · have : e + 1 ≠ q := fun h => h1 (eq_sub_of_add_eq h)
            simp [h1, this, outAt])
    refine ⟨q :: s, cfg₂, LTS.MTr.stepL ⟨by simp [hq_pred_chan], rfl⟩ hmtr, ?_, hnode₂, hchan₂⟩
    rw [twoHopEmittedMsgs, hmsgs, Finset.sdiff_insert, ← Finset.add_sum_erase _ _ hq_sdiff]
    simp only [twoHopStepMsgs, hq_pred_chan, hq_node, outAt]

/-- **Single-wave execution lemma (`mtr_wave`).**
Starting from any configuration `cfg₀` where passive nodes `i ∉ A` are `.relay` and channels hold
`[payload i]` on `i ∈ A` and `[]` on `i ∉ A`, relaying every message across `Aᶜ` and delivering to
every `q ∈ A` is a valid `LTS.MTr` trace emitting `(n - A.card) + ∑ q ∈ A, out_q.sent.length`
messages and leaving each `q ∈ A` in `out_q.nextNode` with channel `out_q.sent`. -/
private theorem mtr_wave {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {A : Finset (Fin n)} (hA : A.Nonempty) (payload : Fin n → TwoHopMsg U)
    {cfg₀ : TwoHopConfig n U}
    (hnode₀ : ∀ i, i ∉ A → cfg₀.node i = .relay)
    (hchan₀ : ∀ i, cfg₀.chan i = if i ∈ A then [payload i] else []) :
    ∃ (sched : List (Fin n)) (cfg₂ : TwoHopConfig n U),
      (twoHopLTS n U).MTr cfg₀ sched cfg₂ ∧
      twoHopEmittedMsgs cfg₀ sched =
        (n - A.card) +
          ∑ q ∈ A, (twoHopRecv (cfg₀.node q) (payload (prevActive A q))).sent.length ∧
      (∀ i, cfg₂.node i =
        if i ∈ A then (twoHopRecv (cfg₀.node i) (payload (prevActive A i))).nextNode
        else .relay) ∧
      (∀ i, cfg₂.chan i =
        if i ∈ A then (twoHopRecv (cfg₀.node i) (payload (prevActive A i))).sent
        else []) := by
  have hrem0 : ∑ p ∈ A, (arcLen A p - 1 - 0) = n - A.card := by
    have hsum1 : ∑ p ∈ A, (arcLen A p - 1 + 1) = ∑ p ∈ A, arcLen A p :=
      Finset.sum_congr rfl fun p hp => by have := (arcLen_bounds_and_mem hp).1; omega
    rw [Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, sum_arcLen_eq hA] at hsum1
    simp only [Nat.sub_zero]
    omega
  obtain ⟨s₁, cfg₁, hmtr₁, hmsgs₁, hnode₁, hchan₁⟩ :=
    mtr_wave_relay payload hnode₀ (n - A.card) (fun _ => 0) cfg₀ hrem0 (fun _ _ => Nat.zero_le _)
      rfl (fun p hp => by simp [hchan₀, hp])
      (fun e he => by simpa [hchan₀] using fun h => he e h (add_zero e).symm)
  obtain ⟨s₂, cfg₂, hmtr₂, hmsgs₂, hnode₂, hchan₂⟩ :=
    mtr_wave_deliver payload hnode₀ A.card ∅ cfg₁ (Finset.empty_subset A) (by simp)
      (fun i => by simp only [Finset.notMem_empty, ↓reduceIte, hnode₁])
      (fun e => by simp only [Finset.sdiff_empty, Finset.notMem_empty, ↓reduceIte,
        List.append_nil, hchan₁])
  simp only [Finset.sdiff_empty] at hmsgs₂
  refine ⟨s₁ ++ s₂, cfg₂, hmtr₁.comp (twoHopLTS n U) hmtr₂, ?_, hnode₂, hchan₂⟩
  rw [twoHopEmittedMsgs_append, twoHopExec_of_mtr hmtr₁, hmsgs₁, hmsgs₂]

/-! ### Canonical full-protocol run and main theorems -/

private def IsPhaseStartCfg {n : ℕ} {U : Type*} (st : TwoHopPhaseState n U)
    (cfg : TwoHopConfig n U) : Prop :=
  (∀ i, cfg.node i = if i ∈ st.active then .active1 (st.tidMap i) else .relay) ∧
  (∀ i, cfg.chan i = if i ∈ st.active then [.hop1 (st.tidMap i)] else [])

/-- One elimination phase (`2 ≤ st.active.card`) takes `IsPhaseStartCfg st` to
`IsPhaseStartCfg st'` while emitting `2 * n - st.active.card + st'.active.card` messages. -/
private theorem mtr_elimination_phase {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {st : TwoHopPhaseState n U} {cfg₀ : TwoHopConfig n U}
    (hstart : IsPhaseStartCfg st cfg₀) (h2 : 2 ≤ st.active.card)
    (hinj : Set.InjOn st.tidMap st.active) :
    let st' : TwoHopPhaseState n U :=
      ⟨twoHopSurvivors st.active st.tidMap, fun r => st.tidMap (prevActive st.active r)⟩
    ∃ (sched : List (Fin n)) (cfg₂ : TwoHopConfig n U),
      (twoHopLTS n U).MTr cfg₀ sched cfg₂ ∧
      twoHopEmittedMsgs cfg₀ sched = 2 * n - st.active.card + st'.active.card ∧
      IsPhaseStartCfg st' cfg₂ := by
  intro st'
  have hA_ne : st.active.Nonempty := Finset.card_pos.mp (by omega)
  have hA_le_n : st.active.card ≤ n := st.active.card_le_univ.trans_eq (Fintype.card_fin n)
  obtain ⟨w₁, cfg₁, hmtr₁, hmsgs₁, hnode₁, hchan₁⟩ :=
    mtr_wave hA_ne (fun i => TwoHopMsg.hop1 (st.tidMap i))
      (fun i hi => by rw [hstart.1 i]; simp only [hi, ↓reduceIte]) hstart.2
  have hpass1_out : ∀ q ∈ st.active,
      twoHopRecv (cfg₀.node q) (.hop1 (st.tidMap (prevActive st.active q))) =
        ⟨.active2 (st.tidMap q) (st.tidMap (prevActive st.active q)),
          [.hop2 (st.tidMap (prevActive st.active q))]⟩ := by
    intro q hq
    have htid_ne : st.tidMap (prevActive st.active q) ≠ st.tidMap q := fun h =>
      prevActive_ne_self_of_two_le_card h2 q (hinj (prevActive_mem hA_ne q) hq h)
    rw [hstart.1 q]
    simp only [hq, ↓reduceIte, twoHopRecv, htid_ne]
  have hmsgs₁_eq : twoHopEmittedMsgs cfg₀ w₁ = n := by
    rw [hmsgs₁, Finset.sum_congr rfl fun q hq =>
      congrArg (fun o : TwoHopLocalOut U => o.sent.length) (hpass1_out q hq)]
    simp only [List.length_singleton, ← Finset.card_eq_sum_ones]
    omega
  obtain ⟨w₂, cfg₂, hmtr₂, hmsgs₂, hnode₂, hchan₂⟩ :=
    mtr_wave hA_ne (fun q => TwoHopMsg.hop2 (st.tidMap (prevActive st.active q)))
      (fun i hi => by rw [hnode₁ i]; simp only [hi, ↓reduceIte])
      (fun i => by by_cases hi : i ∈ st.active <;> simp [hchan₁ i, hi, hpass1_out])
  have hpass2_out : ∀ r ∈ st.active,
      twoHopRecv (cfg₁.node r)
        (.hop2 (st.tidMap (prevActive st.active (prevActive st.active r)))) =
      if r ∈ st'.active then ⟨.active1 (st'.tidMap r), [.hop1 (st'.tidMap r)]⟩
      else ⟨.relay, []⟩ := by
    intro r hr
    rw [hnode₁ r, ite_eq_left hr, hpass1_out r hr]
    simp only [twoHopRecv, st', twoHopSurvivors, Finset.mem_filter, hr, true_and]
  have hmsgs₂_eq : twoHopEmittedMsgs cfg₁ w₂ = (n - st.active.card) + st'.active.card := by
    rw [hmsgs₂, Finset.sum_congr rfl fun r hr =>
      (congrArg (fun o : TwoHopLocalOut U => o.sent.length) (hpass2_out r hr)).trans
        (apply_ite (fun o : TwoHopLocalOut U => o.sent.length) _ _ _)]
    simp only [List.length_singleton, List.length_nil]
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones, Finset.filter_mem_eq_inter]
    congr 2
    exact Finset.inter_eq_right.mpr (Finset.filter_subset _ _)
  refine ⟨w₁ ++ w₂, cfg₂, hmtr₁.comp (twoHopLTS n U) hmtr₂, ?_, fun i => ?_, fun i => ?_⟩
  · rw [twoHopEmittedMsgs_append, twoHopExec_of_mtr hmtr₁, hmsgs₁_eq, hmsgs₂_eq]
    omega
  all_goals
    by_cases hiA : i ∈ st.active
    · simp only [hnode₂, hchan₂, hiA, ↓reduceIte, hpass2_out i hiA]
      split_ifs <;> rfl
    · have hiS : i ∉ st'.active := fun h => hiA (Finset.filter_subset _ _ h)
      simp only [hnode₂, hchan₂, hiA, hiS, ↓reduceIte]

/-- Multi-phase canonical simulation: for every `k ≤ twoHopAllActivePhases uid`, executing `k`
elimination phases from `twoHopAllActiveInit uid` reaches `IsPhaseStartCfg (twoHopAllActivePhase
uid k)` with `n + emitted = 2 * n * k + active_k.card`. -/
private theorem mtr_allActive_phases {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) :
    ∀ k ≤ twoHopAllActivePhases uid,
      ∃ (sched_k : List (Fin n)) (cfg_k : TwoHopConfig n U),
        (twoHopLTS n U).MTr (twoHopAllActiveInit uid) sched_k cfg_k ∧
        IsPhaseStartCfg (twoHopAllActivePhase uid k) cfg_k ∧
        n + twoHopEmittedMsgs (twoHopAllActiveInit uid) sched_k =
          2 * n * k + (twoHopAllActivePhase uid k).active.card := by
  intro k hkK
  induction k with
  | zero =>
    refine ⟨[], twoHopAllActiveInit uid, LTS.MTr.refl,
      ⟨fun i => by simp [twoHopAllActivePhase, twoHopAllActiveInit],
       fun i => by simp [twoHopAllActivePhase, twoHopAllActiveInit]⟩,
      by simp [twoHopEmittedMsgs, twoHopAllActivePhase]⟩
  | succ k ih =>
    obtain ⟨sk, cfg_k, hmtr_k, hstart_k, hmsgs_k⟩ := ih (by omega)
    have hk2 : 2 ≤ (twoHopAllActivePhase uid k).active.card :=
      two_le_active_card_of_lt_twoHopAllActivePhases uid (Nat.lt_of_succ_le hkK)
    obtain ⟨w, cfg_next, hmtr_w, hmsgs_w, hstart_next⟩ :=
      mtr_elimination_phase hstart_k hk2 (twoHopAllActivePhase_inv huid k).2.1
    have hphase_succ : twoHopAllActivePhase uid (k + 1) =
        ⟨twoHopSurvivors (twoHopAllActivePhase uid k).active (twoHopAllActivePhase uid k).tidMap,
          fun r => (twoHopAllActivePhase uid k).tidMap
            (prevActive (twoHopAllActivePhase uid k).active r)⟩ := by
      simp only [twoHopAllActivePhase, hk2, ↓reduceIte]
    have hcard_le_n : (twoHopAllActivePhase uid k).active.card ≤ n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    refine ⟨sk ++ w, cfg_next, hmtr_k.comp (twoHopLTS n U) hmtr_w, hphase_succ ▸ hstart_next, ?_⟩
    rw [twoHopEmittedMsgs_append, twoHopExec_of_mtr hmtr_k, hphase_succ, Nat.mul_succ]
    dsimp only at hmsgs_w ⊢
    omega

/-- Bundled canonical terminating wave execution witness for `twoHopAllActiveInit uid`. -/
private structure CanonicalTerminal {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) where
  sched : List (Fin n)
  cfg : TwoHopConfig n U
  leader : Fin n
  maxUid : U
  mtr : (twoHopLTS n U).MTr (twoHopAllActiveInit uid) sched cfg
  terminal : (twoHopLTS n U).IsTerminal cfg
  msgs : twoHopAllActiveExecMsgs uid sched = 2 * n * twoHopAllActivePhases uid + n
  le_max : ∀ j, uid j ≤ maxUid
  exists_max : ∃ j₀, uid j₀ = maxUid
  node_leader : cfg.node leader = .leader maxUid
  node_relay : ∀ j, j ≠ leader → cfg.node j = .relay

/-- Existence of the canonical terminating wave execution reaching a unique `.leader maxUid` in
`2 * n * twoHopAllActivePhases uid + n` total messages. -/
private theorem exists_canonical_terminal {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) :
    Nonempty (CanonicalTerminal uid) := by
  let K := twoHopAllActivePhases uid
  obtain ⟨_, hcard_K, _⟩ := twoHopAllActive_phases_le_log huid
  obtain ⟨sK, cfgK, hmtrK, hstartK, hmsgsK⟩ := mtr_allActive_phases huid K le_rfl
  obtain ⟨iStar, hiStar_eq⟩ := Finset.card_eq_one.mp hcard_K
  let stK := twoHopAllActivePhase uid K
  have hiStar_mem : iStar ∈ stK.active := hiStar_eq ▸ Finset.mem_singleton_self iStar
  obtain ⟨_, _, ⟨qMax, hqMax_mem, hqMax_exists, hqMax_le⟩⟩ := twoHopAllActivePhase_inv huid K
  obtain rfl : qMax = iStar := Finset.mem_singleton.mp (hiStar_eq ▸ hqMax_mem)
  let maxUid := stK.tidMap qMax
  obtain ⟨w_end, cfg_term, hmtr_end, hmsgs_end, hnode_end, hchan_end⟩ :=
    mtr_wave ⟨qMax, hiStar_mem⟩ (fun i => TwoHopMsg.hop1 (stK.tidMap i))
      (fun i (hi : i ∉ (twoHopAllActivePhase uid K).active) => by simp [hstartK.1 i, hi])
      hstartK.2
  have hprev_self : prevActive stK.active qMax = qMax :=
    Finset.mem_singleton.mp (hiStar_eq ▸ prevActive_mem ⟨qMax, hiStar_mem⟩ qMax)
  have hout_iStar :
      twoHopRecv (cfgK.node qMax) (.hop1 (stK.tidMap (prevActive stK.active qMax))) =
        ⟨.leader maxUid, []⟩ := by
    rw [hprev_self, hstartK.1 qMax]
    simp only [stK, maxUid, hiStar_mem, ↓reduceIte, twoHopRecv]
  have hterm : (twoHopLTS n U).IsTerminal cfg_term := fun target _ ⟨hne, _⟩ => by
    refine hne (Eq.trans (hchan_end (target - 1)) ?_)
    split_ifs with he
    · have heq : target - 1 = qMax := Finset.mem_singleton.mp (hiStar_eq ▸ he)
      rw [heq, hout_iStar]
    · rfl
  have hmsgs_end_eq : twoHopEmittedMsgs cfgK w_end = n - 1 := by
    have hact : stK.active = {qMax} := hiStar_eq
    rw [hmsgs_end, hact, Finset.card_singleton, Finset.sum_singleton, ← hiStar_eq, hout_iStar]
    rfl
  have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  refine ⟨⟨sK ++ w_end, cfg_term, qMax, maxUid, hmtrK.comp (twoHopLTS n U) hmtr_end, hterm,
    ?_, hqMax_le, hqMax_exists,
    by simp only [hnode_end qMax, hiStar_mem, ↓reduceIte, hout_iStar],
    fun j hj => by
      have hj_not : j ∉ stK.active := fun h => hj (Finset.mem_singleton.mp (hiStar_eq ▸ h))
      simp only [hnode_end j, hj_not, ↓reduceIte]⟩⟩
  rw [twoHopAllActiveExecMsgs, twoHopEmittedMsgs_append, twoHopExec_of_mtr hmtrK, hmsgs_end_eq]
  change n + (twoHopEmittedMsgs (twoHopAllActiveInit uid) sK + (n - 1)) = 2 * n * K + n
  rw [← add_assoc, hmsgsK, hcard_K]
  omega

/-- A bounded-termination and unique-leader election step for all-initially-active basic two-hop
unidirectional FIFO ring election (a step towards [Peterson][Peterson1982], not the
spontaneous-wakeup or Fibonacci-threshold endpoint): for any injective `uid : Fin n → U` on `Fin n`:
1. Every configuration reachable from `twoHopAllActiveInit uid` extends to a quiescent
   (`LTS.IsTerminal`) configuration;
2. Every quiescent configuration reachable from `twoHopAllActiveInit uid` coincides with the unique
   terminal configuration where a single node `i*` holds `.leader maxUid` (`maxUid = max_j (uid j)`)
   and all `j ≠ i*` are passive `.relay`s (`∃! i*, cfg.isLeader i* = true`). -/
theorem twoHopAllActive_elects_leader {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) :
    (∀ sched cfg, (twoHopLTS n U).MTr (twoHopAllActiveInit uid) sched cfg →
      ∃ rem cfg_term, (twoHopLTS n U).MTr cfg rem cfg_term ∧
        (twoHopLTS n U).IsTerminal cfg_term) ∧
    ∀ sched cfg, (twoHopLTS n U).MTr (twoHopAllActiveInit uid) sched cfg →
      (twoHopLTS n U).IsTerminal cfg →
      ∃! iStar : Fin n,
        cfg.isLeader iStar = true ∧
        (∃ maxUid, cfg.node iStar = .leader maxUid ∧
          (∀ j, uid j ≤ maxUid) ∧ ∃ j₀, uid j₀ = maxUid) ∧
        ∀ j, j ≠ iStar → cfg.node j = .relay := by
  obtain ⟨t⟩ := exists_canonical_terminal huid
  refine ⟨fun sched cfg hmtr => ?_, fun sched cfg hmtr hcfg_term => ?_⟩
  · exact (confluence_of_canonical_terminal t.mtr t.terminal hmtr).imp fun _ h =>
      ⟨_, h.1, t.terminal⟩
  · obtain ⟨rem, hrem, _, _⟩ := confluence_of_canonical_terminal t.mtr t.terminal hmtr
    obtain ⟨_, rfl⟩ := hrem.eq_nil_of_isTerminal hcfg_term
    refine ⟨t.leader, ⟨by simp [TwoHopConfig.isLeader, t.node_leader, TwoHopNode.isLeader],
      ⟨t.maxUid, t.node_leader, t.le_max, t.exists_max⟩, t.node_relay⟩, fun k hk => ?_⟩
    by_contra hne
    simp [TwoHopConfig.isLeader, t.node_relay k hne, TwoHopNode.isLeader] at hk

/-- A complete-run message-accounting step for all-initially-active basic two-hop unidirectional
FIFO ring election (a step towards [Peterson][Peterson1982], not the cited endpoint): every complete
execution `(twoHopLTS n U).MTr (twoHopAllActiveInit uid) sched cfg` (`IsTerminal cfg`) transmits
`2 * n * twoHopAllActivePhases uid + n` messages regardless of the asynchronous FIFO delivery
order. -/
theorem twoHopAllActive_execMsgs_eq {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid)
    {sched : List (Fin n)} {cfg : TwoHopConfig n U}
    (hmtr : (twoHopLTS n U).MTr (twoHopAllActiveInit uid) sched cfg)
    (hterm : (twoHopLTS n U).IsTerminal cfg) :
    twoHopAllActiveExecMsgs uid sched = 2 * n * twoHopAllActivePhases uid + n := by
  obtain ⟨t⟩ := exists_canonical_terminal huid
  obtain ⟨rem, hrem, _, hw⟩ := confluence_of_canonical_terminal t.mtr t.terminal hmtr
  obtain ⟨rfl, _⟩ := hrem.eq_nil_of_isTerminal hterm
  simp only [twoHopEmittedMsgs, add_zero] at hw
  rw [twoHopAllActiveExecMsgs, hw, ← twoHopAllActiveExecMsgs, t.msgs]

/-- An asynchronous message-bound step for all-initially-active basic two-hop unidirectional FIFO
ring election (a step towards [Peterson][Peterson1982], not the spontaneous-wakeup or
`1.44 n log₂ n` Fibonacci-threshold endpoint): in every execution
`(twoHopLTS n U).MTr (twoHopAllActiveInit uid) sched cfg` (partial or complete), total messages
transmitted across all edges satisfy `twoHopAllActiveExecMsgs uid sched ≤ 2 * n * Nat.log 2 n + n`.
-/
theorem twoHopAllActive_messages_le {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid)
    {sched : List (Fin n)} {cfg : TwoHopConfig n U}
    (hmtr : (twoHopLTS n U).MTr (twoHopAllActiveInit uid) sched cfg) :
    twoHopAllActiveExecMsgs uid sched ≤ 2 * n * Nat.log 2 n + n := by
  obtain ⟨t⟩ := exists_canonical_terminal huid
  obtain ⟨rem, _, _, hw⟩ := confluence_of_canonical_terminal t.mtr t.terminal hmtr
  have hle_sync : twoHopAllActiveExecMsgs uid sched ≤ twoHopAllActiveExecMsgs uid t.sched := by
    simp only [twoHopAllActiveExecMsgs]
    omega
  have hK_le : twoHopAllActivePhases uid ≤ Nat.log 2 n := (twoHopAllActive_phases_le_log huid).1
  calc twoHopAllActiveExecMsgs uid sched
      ≤ twoHopAllActiveExecMsgs uid t.sched := hle_sync
    _ = 2 * n * twoHopAllActivePhases uid + n := t.msgs
    _ ≤ 2 * n * Nat.log 2 n + n :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (2 * n) hK_le) n

end Cslib.Distributed.RingElection
