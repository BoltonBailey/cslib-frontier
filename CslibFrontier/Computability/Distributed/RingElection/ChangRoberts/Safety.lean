/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Distributed.RingElection.ChangRoberts.Defs
import CslibFrontier.Foundations.Data.Fin.OfNat
import CslibFrontier.Foundations.Data.Finset.Update
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Safety, Termination, and Message Conservation for Unidirectional FIFO Ring Election

Per-origin hop progress invariants (`CRStateInv`), message conservation, safety
(`crAllInit_isLeader_le`), quiescent leader characterization (`crAllInit_isLeader_iff_max`),
complete-run message accounting (`crAllInit_execMsgs_eq_totalMsgs`), and bounded termination
(`crAllInit_terminates`) for simultaneous all-initiator unidirectional asynchronous FIFO ring
election (steps towards [Chang and Roberts][ChangRoberts1979]).

## Main results

* `Cslib.Distributed.RingElection.crAllInit_isLeader_le`: safety step from `crAllInit uid`.
* `Cslib.Distributed.RingElection.crAllInit_isLeader_iff_max`: quiescent leader characterization
  step from `crAllInit uid`.
* `Cslib.Distributed.RingElection.crAllInit_execMsgs_eq_totalMsgs`: complete-run message
  accounting step against `crAllInitTotalMsgs uid`.
* `Cslib.Distributed.RingElection.crAllInit_terminates`: bounded-termination and unique-leader step
  from `crAllInit uid`.

## References

* [E. Chang, R. Roberts, *An Improved Algorithm for Decentralized Extrema-Finding in Circular
  Configurations of Processes*][ChangRoberts1979]
-/

public section

namespace Cslib.Distributed.RingElection

open Cslib
open Cslib.ForMathlib.Fin (ofNat_add_one ofNat_eq_zero_iff_of_pos_le)

/-! ### Single-step channel and leader semantics -/

private theorem crStep_chan_of_cons {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) {target : Fin n} {cfg : CRConfig n U} {m : U} {rest : List U}
    (hq : cfg.chan (target - 1) = m :: rest) :
    (crStep uid target cfg).chan =
      let chan₁ := Function.update cfg.chan (target - 1) rest
      if uid target < m then Function.update chan₁ target (chan₁ target ++ [m]) else chan₁ := by
  simp only [crStep, hq]
  split_ifs <;> rfl

private theorem crStep_isLeader_of_cons {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) {target : Fin n} {cfg : CRConfig n U} {m : U} {rest : List U}
    (hq : cfg.chan (target - 1) = m :: rest) :
    (crStep uid target cfg).isLeader =
      if m = uid target then Function.update cfg.isLeader target true else cfg.isLeader := by
  simp only [crStep, hq]
  rcases lt_trichotomy (uid target) m with hlt | heq | hgt
  · simp [hlt, hlt.ne']
  · simp [heq]
  · simp [not_lt.mpr hgt.le, hgt, hgt.ne]

private theorem crStep_count_of_cons {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) {target : Fin n} {cfg : CRConfig n U} {m : U} {rest : List U}
    (hq : cfg.chan (target - 1) = m :: rest) (e : Fin n) (a : U) :
    ((crStep uid target cfg).chan e).count a + (if e = target - 1 ∧ a = m then 1 else 0) =
      (cfg.chan e).count a + (if uid target < m ∧ e = target ∧ a = m then 1 else 0) := by
  let chan₁ := Function.update cfg.chan (target - 1) rest
  have hpop : (chan₁ e).count a + (if e = target - 1 ∧ a = m then 1 else 0) =
      (cfg.chan e).count a := by
    rcases eq_or_ne e (target - 1) with rfl | he
    · simp only [chan₁, Function.update_self, hq, List.count_cons, beq_iff_eq, true_and,
        eq_comm (a := m)]
    · simp only [chan₁, Function.update_of_ne he, he, false_and, ↓reduceIte, add_zero]
  have hpush : ((crStep uid target cfg).chan e).count a = (chan₁ e).count a +
      if uid target < m ∧ e = target ∧ a = m then 1 else 0 := by
    rw [crStep_chan_of_cons uid hq]
    by_cases hlt : uid target < m
    · rcases eq_or_ne e target with rfl | he
      · simp only [chan₁, hlt, ↓reduceIte, Function.update_self, List.count_append, List.count_cons,
          List.count_nil, zero_add, beq_iff_eq, true_and, eq_comm (a := m)]
      · simp only [chan₁, hlt, ↓reduceIte, Function.update_of_ne he, he, false_and, true_and,
          add_zero]
    · simp only [chan₁, hlt, false_and, ↓reduceIte, add_zero]
  omega

/-! ### Message conservation and reachable-state invariant -/

/-- Message conservation along every valid execution `(crLTS uid).MTr (crAllInit uid) sched cfg`:
total messages transmitted equal messages delivered (`sched.length`) plus messages still in flight
(`cfg.inFlight`). -/
private theorem crExecMsgs_eq_length_add_inFlight {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) {sched : List (Fin n)} {cfg : CRConfig n U}
    (hmtr : (crLTS uid).MTr (crAllInit uid) sched cfg) :
    crAllInitMsgs uid sched = sched.length + cfg.inFlight := by
  suffices ∀ (c₀ : CRConfig n U) (tr : List (Fin n)) (c₁ : CRConfig n U),
      (crLTS uid).MTr c₀ tr c₁ →
      c₀.inFlight + crForwardedMsgs uid c₀ tr = tr.length + c₁.inFlight by
    have hinit : (crAllInit uid).inFlight = n := by
      simp only [CRConfig.inFlight, crAllInit, List.length_singleton, ← Finset.card_eq_sum_ones,
        Finset.card_univ, Fintype.card_fin]
    simpa only [crAllInitMsgs, hinit] using this (crAllInit uid) sched cfg hmtr
  intro c₀ tr c₁ h
  induction h with
  | refl => simp only [crForwardedMsgs, List.length_nil, zero_add, add_zero]
  | @stepL s1 target s2 rest s3 htr _ ih =>
    obtain ⟨hne, rfl⟩ := htr
    cases hq : s1.chan (target - 1) with
    | nil => exact absurd hq hne
    | cons m tl =>
      let chan₁ := Function.update s1.chan (target - 1) tl
      have hlen1 := Finset.sum_apply_update_add_of_mem (Finset.mem_univ (target - 1))
        (fun _ => List.length) s1.chan tl
      rw [hq, List.length_cons] at hlen1
      have hinf : (crStep uid target s1).inFlight + 1 = s1.inFlight + crStepMsgs uid target s1 := by
        rw [CRConfig.inFlight, crStep_chan_of_cons uid hq]
        simp only [CRConfig.inFlight, crStepMsgs, hq]
        split_ifs with hlt
        · have hu2 := Finset.sum_apply_update_add_of_mem (Finset.mem_univ target)
            (fun _ => List.length) chan₁ (chan₁ target ++ [m])
          rw [List.length_append, List.length_singleton] at hu2
          linarith
        · linarith
      simp only [crForwardedMsgs, List.length_cons] at ih ⊢
      linarith

/-- Global state invariant relating any configuration `cfg` reachable from `crAllInit uid` to a
per-origin hop progress vector `prog : Fin n → ℕ`. -/
private structure CRStateInv {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    (uid : Fin n → U) (schedLen : ℕ) (cfg : CRConfig n U) (prog : Fin n → ℕ) : Prop where
  prog_le : ∀ s, prog s ≤ crHops uid s
  mem_uid : ∀ e m, m ∈ cfg.chan e → ∃ s, m = uid s
  count_uid : ∀ e s, (cfg.chan e).count (uid s) =
    if prog s < crHops uid s ∧ e = s + Fin.ofNat n (prog s) then 1 else 0
  isLeader_eq : ∀ i, cfg.isLeader i = decide ((∀ j, uid j ≤ uid i) ∧ prog i = crHops uid i)
  len_eq : schedLen = ∑ s : Fin n, prog s

private theorem crStateInv_init {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) :
    CRStateInv uid 0 (crAllInit uid) (fun _ => 0) := by
  refine ⟨fun _ => Nat.zero_le _, fun e m hm => ⟨e, List.mem_singleton.mp hm⟩, ?_, ?_,
    Finset.sum_const_zero.symm⟩
  · intro e s
    have h1 : 0 < crHops uid s := (crHops_spec uid s).1
    simp only [crAllInit, Fin.ofNat_zero, add_zero, h1, true_and]
    rcases eq_or_ne e s with rfl | hes
    · simp only [List.count_singleton_self, ↓reduceIte]
    · simp only [hes, ↓reduceIte, List.count_cons_of_ne (huid.ne hes), List.count_nil]
  · intro i
    have hne : 0 ≠ crHops uid i := ne_of_lt (crHops_spec uid i).1
    simp only [crAllInit, hne, and_false, decide_false]

private theorem crStateInv_step {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) {len : ℕ} {cfg cfg' : CRConfig n U}
    {target : Fin n} {prog : Fin n → ℕ}
    (hinv : CRStateInv uid len cfg prog) (htr : (crLTS uid).Tr cfg target cfg') :
    ∃ prog', CRStateInv uid (len + 1) cfg' prog' := by
  obtain ⟨hne, rfl⟩ := htr
  cases hq : cfg.chan (target - 1) with
  | nil => exact absurd hq hne
  | cons m rest =>
    obtain ⟨s, rfl⟩ := hinv.mem_uid (target - 1) m (hq ▸ List.mem_cons_self)
    have hcnt_s := hinv.count_uid (target - 1) s
    rw [hq, List.count_cons_self] at hcnt_s
    obtain ⟨hs_lt, htarget_pred⟩ : prog s < crHops uid s ∧ target - 1 = s + Fin.ofNat n (prog s) :=
      by_contra fun hnot => by simp only [hnot, ↓reduceIte] at hcnt_s; omega
    have htarget_eq : target = s + Fin.ofNat n (prog s + 1) := by
      rw [← sub_add_cancel target 1, htarget_pred, add_assoc, ofNat_add_one]
    let prog' := Function.update prog s (prog s + 1)
    obtain ⟨_, hcr_le, hcr_stop, hcr_pass⟩ := crHops_spec uid s
    have hlt_iff : uid target < uid s ↔ prog s + 1 < crHops uid s := by
      rcases lt_or_eq_of_le (show prog s + 1 ≤ crHops uid s by omega) with hmore | hdone
      · exact iff_of_true (htarget_eq ▸ hcr_pass (prog s + 1) (Nat.succ_pos _) hmore) hmore
      · exact iff_of_false (not_lt_of_ge (htarget_eq ▸ hdone ▸ hcr_stop)) (by omega)
    have hts_iff : target = s ↔ (∀ j, uid j ≤ uid s) ∧ prog s + 1 = crHops uid s := by
      rw [htarget_eq, add_eq_left, ofNat_eq_zero_iff_of_pos_le (by omega) (by omega),
        ← crHops_eq_n_iff_max huid s]
      omega
    refine ⟨prog', fun x => ?_, fun e x hx => ?_, fun e s' => ?_, fun i => ?_, ?_⟩
    · rcases eq_or_ne x s with rfl | hx
      · simp only [prog', Function.update_self]; omega
      · simpa only [prog', Function.update_of_ne hx] using hinv.prog_le x
    · have hcnt := crStep_count_of_cons uid hq e x
      have hpos : 0 < ((crStep uid target cfg).chan e).count x := List.count_pos_iff.mpr hx
      by_cases hxs : x = uid s
      · exact ⟨s, hxs⟩
      · simp only [hxs, and_false, ↓reduceIte, add_zero] at hcnt
        exact hinv.mem_uid e x (List.count_pos_iff.mp (by omega))
    · have hcnt := crStep_count_of_cons uid hq e (uid s')
      simp only [hinv.count_uid e s', huid.eq_iff, hlt_iff] at hcnt
      rcases eq_or_ne s' s with rfl | hs'
      · rw [htarget_pred] at hcnt
        simp only [hs_lt, true_and, and_true, prog', Function.update_self, htarget_eq] at hcnt ⊢
        omega
      · simp only [hs', and_false, ↓reduceIte, add_zero, prog', Function.update_of_ne hs'] at hcnt ⊢
        exact hcnt
    · simp only [crStep_isLeader_of_cons uid hq, huid.eq_iff]
      rcases eq_or_ne i s with rfl | hi
      · simp only [prog', Function.update_self, ← hts_iff]
        rcases eq_or_ne i target with rfl | hit
        · simp
        · simp [hit, hit.symm, hinv.isLeader_eq i, ne_of_lt hs_lt]
      · rcases eq_or_ne s target with rfl | hst
        · simp [Function.update_of_ne hi, hinv.isLeader_eq i, prog']
        · simp [hst, hinv.isLeader_eq i, prog', Function.update_of_ne hi]
    · have hu := Finset.sum_apply_update_add_of_mem (Finset.mem_univ s) (fun _ x => x) prog
        (prog s + 1)
      have := hinv.len_eq
      change (∑ j : Fin n, prog' j) + prog s = (∑ j : Fin n, prog j) + (prog s + 1) at hu
      omega

private theorem crStateInv_of_mtr {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) {sched : List (Fin n)} {cfg : CRConfig n U}
    (hmtr : (crLTS uid).MTr (crAllInit uid) sched cfg) :
    ∃ prog, CRStateInv uid sched.length cfg prog := by
  suffices ∀ c₀ tr c₁, (crLTS uid).MTr c₀ tr c₁ →
      ∀ l₀ prog₀, CRStateInv uid l₀ c₀ prog₀ →
      ∃ prog₁, CRStateInv uid (l₀ + tr.length) c₁ prog₁ by
    obtain ⟨prog, h⟩ := this (crAllInit uid) sched cfg hmtr 0 (fun _ => 0) (crStateInv_init huid)
    exact ⟨prog, by simpa only [zero_add] using h⟩
  intro c₀ tr c₁ h
  induction h with
  | refl =>
    intro l₀ prog₀ hinv
    exact ⟨prog₀, by simpa only [List.length_nil, add_zero] using hinv⟩
  | @stepL s1 target s2 rest s3 htr _ ih =>
    intro l₀ prog₀ hinv
    obtain ⟨prog', h1⟩ := crStateInv_step huid hinv htr
    obtain ⟨prog₁, h2⟩ := ih (l₀ + 1) prog' h1
    exact ⟨prog₁, by simpa only [List.length_cons, add_assoc, add_comm 1 rest.length] using h2⟩

/-! ### Correctness and termination theorems -/

/-- A safety step for simultaneous all-initiator unidirectional FIFO ring election (a step towards
[Chang and Roberts][ChangRoberts1979], not the arbitrary-initiator endpoint): in any configuration
reachable from `crAllInit uid`, if `cfg.isLeader i = true` then `uid i` maximizes `uid`. -/
theorem crAllInit_isLeader_le {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) {sched : List (Fin n)} {cfg : CRConfig n U}
    (hmtr : (crLTS uid).MTr (crAllInit uid) sched cfg) {i : Fin n} (hi : cfg.isLeader i = true) :
    ∀ j : Fin n, uid j ≤ uid i := by
  obtain ⟨prog, hinv⟩ := crStateInv_of_mtr huid hmtr
  rw [hinv.isLeader_eq i, decide_eq_true_eq] at hi
  exact hi.1

private theorem chan_eq_nil_of_isTerminal {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} {cfg : CRConfig n U} (hterm : (crLTS uid).IsTerminal cfg) (e : Fin n) :
    cfg.chan e = [] := by
  by_contra hne
  exact hterm (e + 1) _ ⟨by rwa [add_sub_cancel_right], rfl⟩

private theorem CRStateInv.prog_eq_of_isTerminal {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} {len : ℕ} {cfg : CRConfig n U} {prog : Fin n → ℕ}
    (hinv : CRStateInv uid len cfg prog) (hterm : (crLTS uid).IsTerminal cfg) (s : Fin n) :
    prog s = crHops uid s := by
  have hcnt := hinv.count_uid (s + Fin.ofNat n (prog s)) s
  rw [chan_eq_nil_of_isTerminal hterm, List.count_nil] at hcnt
  have := hinv.prog_le s
  split_ifs at hcnt
  omega

/-- A quiescent-characterization step for simultaneous all-initiator unidirectional FIFO ring
election (a step towards [Chang and Roberts][ChangRoberts1979], not the arbitrary-initiator
endpoint): at any quiescent (`LTS.IsTerminal`) state reachable from `crAllInit uid`,
`cfg.isLeader i = true` iff `uid i` is the global maximum identifier. -/
theorem crAllInit_isLeader_iff_max {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) {sched : List (Fin n)} {cfg : CRConfig n U}
    (hmtr : (crLTS uid).MTr (crAllInit uid) sched cfg) (hterm : (crLTS uid).IsTerminal cfg)
    (i : Fin n) :
    cfg.isLeader i = true ↔ ∀ j : Fin n, uid j ≤ uid i := by
  obtain ⟨prog, hinv⟩ := crStateInv_of_mtr huid hmtr
  rw [hinv.isLeader_eq i, hinv.prog_eq_of_isTerminal hterm i, decide_eq_true_eq]
  exact ⟨fun h => h.1, fun h => ⟨h, rfl⟩⟩

/-- A complete-run message-count step for simultaneous all-initiator unidirectional FIFO ring
election (a step towards [Chang and Roberts][ChangRoberts1979], not the cited endpoint): every
quiescent configuration reachable from `crAllInit uid` was reached in `crAllInitTotalMsgs uid`
deliveries and transmitted `crAllInitTotalMsgs uid` messages in total. -/
theorem crAllInit_execMsgs_eq_totalMsgs {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) {sched : List (Fin n)} {cfg : CRConfig n U}
    (hmtr : (crLTS uid).MTr (crAllInit uid) sched cfg) (hterm : (crLTS uid).IsTerminal cfg) :
    crAllInitMsgs uid sched = crAllInitTotalMsgs uid ∧
      sched.length = crAllInitTotalMsgs uid := by
  obtain ⟨prog, hinv⟩ := crStateInv_of_mtr huid hmtr
  have hlen : sched.length = crAllInitTotalMsgs uid := by
    rw [hinv.len_eq, crAllInitTotalMsgs]
    exact Finset.sum_congr rfl fun s _ => hinv.prog_eq_of_isTerminal hterm s
  have hzero : cfg.inFlight = 0 := by
    simp only [CRConfig.inFlight, chan_eq_nil_of_isTerminal hterm, List.length_nil,
      Finset.sum_const_zero]
  have hmsgs := crExecMsgs_eq_length_add_inFlight uid hmtr
  rw [hzero, add_zero, hlen] at hmsgs
  exact ⟨hmsgs, hlen⟩

/-- A bounded-termination and unique-leader step for simultaneous all-initiator unidirectional FIFO
ring election (a step towards [Chang and Roberts][ChangRoberts1979], not the arbitrary-initiator
endpoint): every configuration reachable from `crAllInit uid` extends to quiescence, and every
reachable quiescent state elects the unique `uid`-maximizing node `i*`. -/
theorem crAllInit_terminates {n : ℕ} [NeZero n] {U : Type*} [LinearOrder U]
    {uid : Fin n → U} (huid : Function.Injective uid) :
    (∀ sched cfg, (crLTS uid).MTr (crAllInit uid) sched cfg →
      ∃ tail cfg', (crLTS uid).MTr cfg tail cfg' ∧ (crLTS uid).IsTerminal cfg') ∧
    (∃! iStar : Fin n, ∀ j : Fin n, uid j ≤ uid iStar) ∧
    ∀ sched cfg, (crLTS uid).MTr (crAllInit uid) sched cfg → (crLTS uid).IsTerminal cfg →
      ∃! iStar : Fin n, cfg.isLeader iStar = true := by
  have huniq_max : ∃! iStar : Fin n, ∀ j : Fin n, uid j ≤ uid iStar := by
    obtain ⟨iStar, -, hmax⟩ := Finset.univ.exists_max_image uid Finset.univ_nonempty
    exact ⟨iStar, fun j => hmax j (Finset.mem_univ j),
      fun k hk => huid (le_antisymm (hmax k (Finset.mem_univ k)) (hk iStar))⟩
  refine ⟨?_, huniq_max, ?_⟩
  · intro sched cfg hmtr
    let remaining (sched : List (Fin n)) := crAllInitTotalMsgs uid - sched.length
    induction sched using (_root_.measure remaining).wf.induction generalizing cfg with
    | h sched ih =>
      by_cases hterm : (crLTS uid).IsTerminal cfg
      · exact ⟨[], cfg, LTS.MTr.refl, hterm⟩
      simp only [LTS.IsTerminal, not_forall, Classical.not_not] at hterm
      obtain ⟨target, c', htr⟩ := hterm
      have hmtr' := hmtr.stepR (crLTS uid) htr
      have hlen' : (sched ++ [target]).length ≤ crAllInitTotalMsgs uid := by
        obtain ⟨prog, hinv⟩ := crStateInv_of_mtr huid hmtr'
        rw [hinv.len_eq, crAllInitTotalMsgs]
        exact Finset.sum_le_sum fun s _ => hinv.prog_le s
      have hlt : remaining (sched ++ [target]) < remaining sched := by
        simp only [remaining, List.length_append, List.length_singleton] at hlen' ⊢
        omega
      obtain ⟨tail, c_end, htail, hterm_end⟩ := ih (sched ++ [target]) hlt c' hmtr'
      exact ⟨target :: tail, c_end, LTS.MTr.stepL htr htail, hterm_end⟩
  · intro sched cfg hmtr hterm
    obtain ⟨iStar, hiStar, huniq⟩ := huniq_max
    refine ⟨iStar, (crAllInit_isLeader_iff_max huid hmtr hterm iStar).mpr hiStar, fun j hj => ?_⟩
    exact huniq j ((crAllInit_isLeader_iff_max huid hmtr hterm j).mp hj)

end Cslib.Distributed.RingElection
