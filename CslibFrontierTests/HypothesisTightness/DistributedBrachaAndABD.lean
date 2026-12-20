/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Distributed.ABD.Protocol
public import CslibFrontier.Computability.Distributed.AsyncByzantine.Bracha.Protocol
public import CslibFrontier.Computability.Distributed.Byzantine.DolevStrong.Model
import CslibFrontier.Computability.Distributed.Byzantine.DolevStrong.Invariants

/-!
# Hypothesis-Tightness Counterexamples: Bracha, ABD, and Dolev–Strong

Kernel-checked necessity counterexamples showing that dropping each structural hypothesis of the
flagship distributed-systems theorems across Bracha's asynchronous Byzantine reliable broadcast,
ABD asynchronous atomic-register impossibility, and Dolev–Strong authenticated synchronous
broadcast (while keeping all remaining hypotheses intact) falsifies the conclusion.

## Mapping from flagship theorems to counterexamples

* `Cslib.Distributed.AsyncByzantine.solvesReliableBroadcast_bracha` &
  `exists_solvesReliableBroadcast_iff`:
  * Drop `hnt : 3 * t < Fintype.card P`: `bracha_validity_drop_quorum_bound` (`Fin 3`, `t = 1`,
    `F = {2}` silent faulty process; explicit fair admissible run where no honest process ever
    reaches `echoThreshold 3 1 = 3` or delivers `true`, refuting `SolvesReliableBroadcast 1`).
  * Drop `hF : F.card ≤ t` (in `consistency`): `bracha_consistency_drop_fault_bound` (`Fin 4`,
    `t = 1`, `3 * 1 < 4`, `F = {0, 1}`, 6-step reachable split-brain execution where honest `2`
    delivers `false` and honest `3` delivers `true`).
  * Drop `hF : F.card ≤ t` (in `noSpurious`): `bracha_noSpurious_drop_fault_bound` (`Fin 4`,
    `t = 1`, `3 * 1 < 4`, `F = {1, 2}`, honest `dealer = 0` with `input = none`, 3-step reachable
    execution where honest `3` amplifies two faulty `ready` messages and delivers `true`).
  * Drop `[Nonempty V]` in `exists_solvesReliableBroadcast_iff`:
    `exists_solvesReliableBroadcast_iff_drop_nonempty` (`Fin 3`, `V = PEmpty`, `t = 1`:
    `directProtocol` vacuously solves reliable broadcast while `¬ (3 ≤ 2 ∨ 3 * 1 < 3)`).
* `Cslib.Distributed.ABD.Protocol.not_implementsAtomicRegister_of_partition`:
  * Drop `hAB : Disjoint A B`: `abd_partition_drop_disjoint` (`Fin 1`, `t = 1`, `A = B = {0}`).
  * Drop `hcover : ∀ p, p ∈ A ∨ p ∈ B`: `abd_partition_drop_cover` (`Fin 3`, `t = 1`, `A = {0}`,
    `B = {1}`, witnessed by `abdProtocol`).
  * Drop `hA : A.card ≤ t`: `abd_partition_drop_card_A` (`Fin 3`, `t = 1`, `A = {0, 1}`,
    `B = {2}`, witnessed by `abdProtocol`).
  * Drop `hB : B.card ≤ t`: `abd_partition_drop_card_B` (`Fin 3`, `t = 1`, `A = {0}`,
    `B = {1, 2}`, witnessed by `abdProtocol`).
  * Drop `ha₀ : a₀ ∈ A`: `abd_partition_drop_nonempty_A` (`Fin 1`, `t = 1`, `A = ∅`, `B = {0}`).
  * Drop `hb₀ : b₀ ∈ B`: `abd_partition_drop_nonempty_B` (`Fin 1`, `t = 1`, `A = {0}`, `B = ∅`).
  * Drop `hne : v₁ ≠ v₀`: `abd_partition_drop_nontrivial_val` (`Fin 2`, `V = Unit`, `t = 1`,
    `A = {0}`, `B = {1}`, witnessed by `localRegisterProtocol`).
* `Cslib.Distributed.Byzantine.dolevStrong_solvesAuthenticatedBroadcast`:
  * Drop `hR : t + 1 ≤ R` (in `agreement`): `dolevStrong_agreement_drop_round_bound` (`Fin 3`,
    `t = 1`, `R = 1`, `F = {0}`).
  * Drop `hR : t + 1 ≤ R` (in `validity`): `dolevStrong_validity_drop_round_bound` (`Fin 2`,
    `t = 0`, `R = 0`, `F = ∅`).
  * Drop `hF : F.card ≤ t` (in `agreement`): `dolevStrong_agreement_drop_fault_bound` (`Fin 4`,
    `t = 1`, `R = 2`, `F = {0, 1}`).
  * Drop `hunf : Unforgeable F input adv`: `dolevStrong_drop_unforgeable` (`Fin 3`, `t = 1`,
    `R = 2`, `F = {1}`, breaking both `agreement` and `validity`).
  * Drop `hd : dealer ∉ F` (in `validity`): `dolevStrong_validity_drop_dealer_honest` (`Fin 2`,
    `t = 1`, `R = 2`, `F = {0}`).
  * Drop `i ∉ F` (in `agreement`): `dolevStrong_agreement_drop_honest` (`Fin 2`, `t = 1`, `R = 2`,
    `F = {0}`).
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

/-! ### 1. Bracha Asynchronous Byzantine Reliable Broadcast -/

section Bracha

open Cslib Cslib.Distributed Cslib.Distributed.AsyncByzantine

private abbrev Bracha3 := brachaProtocol (Fin 3) Bool 0 1
private abbrev Bracha4 := brachaProtocol (Fin 4) Bool 0 1

private def brachaNoReadyInv (s : State (Fin 3) (BrachaState (Fin 3) Bool) (BrachaMsg Bool) Bool) :
    Prop :=
  (∀ e ∈ s.msgs, e.src ≠ 2 ∧ ∀ v, e.body ≠ .ready v) ∧
  (∀ p : Fin 3, (s.proc p).state.echoFrom 2 = none ∧
    (s.proc p).state.sentReady = none ∧
    (∀ q, (s.proc p).state.readyFrom q = none) ∧
    (s.proc p).out = none)

private lemma brachaNoReadyInv_start :
    brachaNoReadyInv (Bracha3.start ({2} : Finset (Fin 3)) (some true)) := by
  have hst : ∀ p : Fin 3, ((Bracha3.start ({2} : Finset (Fin 3)) (some true)).proc p).state =
      brachaInit (Fin 3) Bool := fun p => by
    simp only [Protocol.start, Protocol.initState, Bracha3, brachaProtocol, ite_self]
  refine ⟨fun e he => ⟨?_, fun v hv => ?_⟩, fun p => ?_⟩
  · simpa only [Finset.mem_singleton] using
      Bracha3.start_msgs_src_notMem ({2} : Finset (Fin 3)) (some true) he
  · dsimp only [Protocol.start] at he
    obtain ⟨p, -, hp⟩ := Multiset.mem_bind.mp he
    split_ifs at hp with hpF
    · simp only [Multiset.notMem_zero] at hp
    · simp only [Protocol.initSend, Bracha3, brachaProtocol] at hp
      split_ifs at hp with hpd
      · obtain ⟨_, hbody⟩ := mem_map_tagSender_broadcastAll.mp hp
        cases hbody.symm.trans hv
      · simp only [Multiset.map_zero, Multiset.notMem_zero] at hp
  · rw [hst p]
    exact ⟨rfl, rfl, fun _ => rfl, rfl⟩

private lemma brachaNoReadyInv_honest_step
    {s s' : State (Fin 3) (BrachaState (Fin 3) Bool) (BrachaMsg Bool) Bool}
    {a : Action (Fin 3) (BrachaMsg Bool)}
    (hinv : brachaNoReadyInv s) (htr : (Bracha3.lts {2}).Tr s a s') (hhon : a.IsHonest) :
    brachaNoReadyInv s' := by
  cases a with
  | stutter => exact htr ▸ hinv
  | byzRecv _ _ _ => exact False.elim hhon
  | deliver e =>
    obtain ⟨hmem, hdest, rfl⟩ := htr
    have hdest_ne : e.dest ≠ 2 := by simpa only [Finset.mem_singleton] using hdest
    obtain ⟨hsrc_ne, hnot_ready⟩ := hinv.1 e hmem
    obtain ⟨hecho2, hsr, hrf, hout⟩ := hinv.2 e.dest
    set res := brachaStep (0 : Fin 3) 1 (s.proc e.dest).state e.src e.body
    have hstep : res.nextState.echoFrom 2 = none ∧ res.nextState.sentReady = none ∧
        (∀ q, res.nextState.readyFrom q = none) ∧ res.delivered = none ∧
        ∀ qm ∈ res.outgoing, ∀ v, qm.2 ≠ .ready v := by
      cases hbody : e.body with
      | ready v => exact False.elim (hnot_ready v hbody)
      | initial v =>
        simp only [res, hbody, brachaStep]
        split_ifs
        · refine ⟨hecho2, hsr, hrf, rfl, fun qm hqm w h => ?_⟩
          dsimp only at hqm
          obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hqm
          cases h
        · exact ⟨hecho2, hsr, hrf, rfl, fun _ hqm => False.elim (Multiset.notMem_zero _ hqm)⟩
      | echo v =>
        simp only [res, hbody, brachaStep]
        split_ifs with h1 h2
        · exfalso
          let st' : BrachaState (Fin 3) Bool :=
            { (s.proc e.dest).state with
              echoFrom := Function.update (s.proc e.dest).state.echoFrom e.src (some v) }
          have hsub : echoSenders st' v ⊆ Finset.univ.erase (2 : Fin 3) := by
            intro j hj
            simp only [echoSenders, Finset.mem_filter, Finset.mem_univ, true_and, st'] at hj
            refine Finset.mem_erase.mpr ⟨fun hj2 => ?_, Finset.mem_univ j⟩
            rw [hj2, Function.update_of_ne hsrc_ne.symm, hecho2] at hj
            cases hj
          have hcard := (Finset.card_le_card hsub).trans_eq (by decide :
            (Finset.univ.erase (2 : Fin 3)).card = 2)
          have hthr : echoThreshold (Fintype.card (Fin 3)) 1 = 3 := by decide
          have h2' : echoThreshold (Fintype.card (Fin 3)) 1 ≤ (echoSenders st' v).card := h2.1
          omega
        · exact ⟨by simp only [Function.update_of_ne hsrc_ne.symm, hecho2], hsr, hrf, rfl,
            fun _ hqm => False.elim (Multiset.notMem_zero _ hqm)⟩
        · exact ⟨hecho2, hsr, hrf, rfl, fun _ hqm => False.elim (Multiset.notMem_zero _ hqm)⟩
    obtain ⟨hstep_e2, hstep_sr, hstep_rf, hstep_del, hstep_out⟩ := hstep
    refine ⟨fun m hm => ?_, fun p => ?_⟩
    · rcases Multiset.mem_add.mp hm with hm | hm
      · exact hinv.1 m (Multiset.mem_of_mem_erase hm)
      · obtain ⟨qm, hqm, rfl⟩ := Multiset.mem_map.mp hm
        exact ⟨hdest_ne, hstep_out qm hqm⟩
    · simp only [Protocol.recvHonest, Protocol.recvCore]
      split_ifs with hp
      · subst hp
        simp only [Protocol.updateProc, Bracha3, brachaProtocol, hout, Option.isNone_none,
          ↓reduceIte]
        exact ⟨hstep_e2, hstep_sr, hstep_rf, hstep_del⟩
      · exact hinv.2 p

/-- Necessity of `hnt : 3 * t < Fintype.card P` in `solvesReliableBroadcast_bracha`: on `Fin 3`
with `dealer = 0`, `t = 1` (`¬ (3 * 1 < 3)`), and silent faulty `F = {2}` (`F.card ≤ 1`,
`dealer ∉ F`), there is a fair admissible run on `input = some true` in which honest `0` never
delivers `true`, refuting `SolvesReliableBroadcast 1`. -/
theorem bracha_validity_drop_quorum_bound :
    ¬ (3 * 1 < Fintype.card (Fin 3)) ∧
    ∃ (F : Finset (Fin 3)) (ss : ωSequence (State (Fin 3) (BrachaState (Fin 3) Bool)
        (BrachaMsg Bool) Bool)) (xs : ωSequence (Action (Fin 3) (BrachaMsg Bool))),
      F.card ≤ 1 ∧ (0 : Fin 3) ∉ F ∧
      (brachaProtocol (Fin 3) Bool 0 1).AdmissibleRun F (some true) ss xs ∧
      (∀ k, ¬ (ss k).ProcDecided 0 true) ∧
      ¬ (brachaProtocol (Fin 3) Bool 0 1).SolvesReliableBroadcast 1 := by
  obtain ⟨ss, xs, h0, hexec, hfair, hhon⟩ :=
    Bracha3.exists_fair_omegaExecution ({2} : Finset (Fin 3)) (Bracha3.start {2} (some true))
  have hadm : Bracha3.AdmissibleRun ({2} : Finset (Fin 3)) (some true) ss xs := ⟨h0, hexec, hfair⟩
  have hinv : ∀ k, brachaNoReadyInv (ss k) := fun k => by
    induction k with
    | zero => exact h0.symm ▸ brachaNoReadyInv_start
    | succ k ih => exact brachaNoReadyInv_honest_step ih (hexec k) (hhon k)
  have hno : ∀ k, ¬ (ss k).ProcDecided 0 true := fun k hk => by
    obtain ⟨_, _, _, hout⟩ := (hinv k).2 0
    rw [State.ProcDecided, hout] at hk
    cases hk
  refine ⟨by decide, {2}, ss, xs, by decide, by decide, hadm, hno, fun hsol => ?_⟩
  obtain ⟨k, hk⟩ := hsol.validity {2} (by decide) (by decide) true ss xs hadm 0 (by decide)
  exact hno k hk

private lemma bracha4_proc_start (F : Finset (Fin 4)) (p : Fin 4) :
    (Bracha4.start F none).proc p = ⟨brachaInit (Fin 4) Bool, none⟩ := by
  simp only [Protocol.start, Protocol.initState, Bracha4, brachaProtocol, ite_self]

/-- Three-step Byzantine `ready` amplification on `Bracha4`: two distinct faulty senders
`f₁, f₂ ∈ F` sending `.ready v` to an untouched honest `dest ∉ F` trigger ready amplification,
and delivering `dest`'s self-`ready` causes `dest` to decide `v` without changing any other
process's local state. -/
private lemma bracha4_drive_decide {F : Finset (Fin 4)}
    {s : State (Fin 4) (BrachaState (Fin 4) Bool) (BrachaMsg Bool) Bool}
    (hr : Bracha4.Reachable F none s) {f₁ f₂ dest : Fin 4}
    (hf1 : f₁ ∈ F) (hf2 : f₂ ∈ F) (hdest : dest ∉ F) (hne : f₁ ≠ f₂) (v : Bool)
    (hinit : s.proc dest = ⟨brachaInit (Fin 4) Bool, none⟩) :
    ∃ s', Bracha4.Reachable F none s' ∧ s'.ProcDecided dest v ∧
      ∀ q, q ≠ dest → s'.proc q = s.proc q := by
  have hd1 : dest ≠ f₁ := fun h => hdest (h ▸ hf1)
  have hd2 : dest ≠ f₂ := fun h => hdest (h ▸ hf2)
  let rf₁ : Fin 4 → Option Bool := Function.update (fun _ => none) f₁ (some v)
  let rf₂ : Fin 4 → Option Bool := Function.update rf₁ f₂ (some v)
  let st₁ : BrachaState (Fin 4) Bool := { brachaInit (Fin 4) Bool with readyFrom := rf₁ }
  let st₂ : BrachaState (Fin 4) Bool :=
    { brachaInit (Fin 4) Bool with sentReady := some v, readyFrom := rf₂ }
  let st₃ : BrachaState (Fin 4) Bool := { st₂ with readyFrom := Function.update rf₂ dest (some v) }
  obtain ⟨hc1, hc2, hc3⟩ : (readySenders st₁ v).card = 1 ∧ (readySenders st₂ v).card = 2 ∧
      (readySenders st₃ v).card = 3 := by
    have h1 : readySenders st₁ v = {f₁} := Finset.ext fun j => by
      simp [readySenders, st₁, rf₁, Function.update_apply]
    have h2 : readySenders st₂ v = {f₂, f₁} := Finset.ext fun j => by
      simp only [readySenders, st₂, rf₂, rf₁, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Function.update_apply]
      split_ifs <;> simp_all
    have h3 : readySenders st₃ v = {dest, f₂, f₁} := Finset.ext fun j => by
      simp only [readySenders, st₃, rf₂, rf₁, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Function.update_apply]
      split_ifs <;> simp_all
    rw [h1, h2, h3, Finset.card_singleton, Finset.card_pair hne.symm,
      Finset.card_insert_of_notMem (by simp [hd1, hd2]), Finset.card_pair hne.symm]
    exact ⟨rfl, rfl, rfl⟩
  let s₁ := Bracha4.recvByz f₁ dest (.ready v) s
  let s₂ := Bracha4.recvByz f₂ dest (.ready v) s₁
  let s₃ := Bracha4.recvHonest ⟨dest, dest, .ready v⟩ s₂
  have hp₁ : s₁.proc dest = ⟨st₁, none⟩ := by
    simp only [s₁, Protocol.recvByz, Protocol.recvCore, ↓reduceIte, hinit, Protocol.updateProc,
      Bracha4, brachaProtocol, brachaStep, brachaInit, Option.isNone_none]
    change (⟨if 2 ≤ (readySenders st₁ v).card ∧ True then _ else st₁,
      if 3 ≤ (readySenders st₁ v).card then some v else none⟩ : ProcState _ Bool) = ⟨st₁, none⟩
    simp only [hc1, Nat.reduceLeDiff, false_and, ↓reduceIte]
  have hstep₂ : brachaStep (0 : Fin 4) 1 st₁ f₂ (.ready v) =
      ⟨st₂, broadcastAll (Fin 4) (.ready v), none⟩ := by
    rw [brachaStep, show st₁.readyFrom f₂ = none from
      Function.update_of_ne hne.symm (some v) (fun _ => none)]
    simp only [Option.isNone_none, ↓reduceIte]
    change (⟨if 2 ≤ (readySenders st₂ v).card ∧ true = true then st₂ else _,
      if 2 ≤ (readySenders st₂ v).card ∧ true = true then broadcastAll (Fin 4) (.ready v) else 0,
      if 3 ≤ (readySenders st₂ v).card then some v else none⟩ : BrachaStepResult (Fin 4) Bool) = _
    simp only [hc2, Nat.reduceLeDiff, and_self, ↓reduceIte]
  have hm₂ : ⟨dest, dest, .ready v⟩ ∈ s₂.msgs := by
    simp only [s₂, Protocol.recvByz, Protocol.recvCore, hp₁, Bracha4, brachaProtocol, hstep₂,
      Multiset.mem_add]
    exact Or.inr (mem_broadcastAll_tag dest dest (BrachaMsg.ready v))
  have hstep₃_del : (brachaStep (0 : Fin 4) 1 st₂ dest (.ready v)).delivered = some v := by
    rw [brachaStep, show st₂.readyFrom dest = none by
      simp only [st₂, rf₂, rf₁, Function.update_of_ne hd2, Function.update_of_ne hd1]]
    change (if 3 ≤ (readySenders st₃ v).card then some v else none) = some v
    simp only [hc3, Nat.reduceLeDiff, ↓reduceIte]
  refine ⟨s₃,
    ((hr.trans ⟨[.byzRecv f₁ dest (.ready v)], LTS.MTr.single _ ⟨hf1, hdest, rfl⟩⟩).trans
      ⟨[.byzRecv f₂ dest (.ready v)], LTS.MTr.single _ ⟨hf2, hdest, rfl⟩⟩).trans
      ⟨[.deliver ⟨dest, dest, .ready v⟩], LTS.MTr.single _ ⟨hm₂, hdest, rfl⟩⟩, ?_,
    fun q hq => by
      simp only [s₃, s₂, s₁, Protocol.recvHonest, Protocol.recvByz, Protocol.recvCore,
        ite_eq_right hq]⟩
  simp only [State.ProcDecided, s₃, s₂, Protocol.recvHonest, Protocol.recvByz, Protocol.recvCore,
    ↓reduceIte, hp₁, Protocol.updateProc, Bracha4, brachaProtocol, hstep₂, Option.isNone_none,
    hstep₃_del]

/-- Necessity of `hF : F.card ≤ t` in `solvesReliableBroadcast_bracha`'s `consistency`: on `Fin 4`
with `dealer = 0`, `t = 1` (`3 * 1 < 4` holds), and `F = {0, 1}` (`¬ F.card ≤ 1`), a 6-step
reachable execution drives honest `2` to deliver `false` and honest `3` to deliver `true`. -/
theorem bracha_consistency_drop_fault_bound :
    3 * 1 < Fintype.card (Fin 4) ∧
    ∃ (F : Finset (Fin 4)) (s : State (Fin 4) (BrachaState (Fin 4) Bool) (BrachaMsg Bool) Bool),
      ¬ (F.card ≤ 1) ∧ (brachaProtocol (Fin 4) Bool 0 1).Reachable F none s ∧
      (2 : Fin 4) ∉ F ∧ (3 : Fin 4) ∉ F ∧
      s.ProcDecided 2 false ∧ s.ProcDecided 3 true := by
  let F : Finset (Fin 4) := {0, 1}
  obtain ⟨s₁, hr₁, h2₁, hoth₁⟩ := bracha4_drive_decide (Bracha4.reachable_start F none)
    (f₁ := 0) (f₂ := 1) (dest := 2) (by decide) (by decide) (by decide) (by decide) false
    (bracha4_proc_start F 2)
  have h3₁ : s₁.proc 3 = ⟨brachaInit (Fin 4) Bool, none⟩ :=
    (hoth₁ 3 (by decide)).trans (bracha4_proc_start F 3)
  obtain ⟨s₂, hr₂, h3₂, hoth₂⟩ := bracha4_drive_decide hr₁
    (f₁ := 0) (f₂ := 1) (dest := 3) (by decide) (by decide) (by decide) (by decide) true h3₁
  refine ⟨by decide, F, s₂, by decide, hr₂, by decide, by decide, ?_, h3₂⟩
  simpa only [State.ProcDecided, hoth₂ 2 (by decide)] using h2₁

/-- Necessity of `hF : F.card ≤ t` in `solvesReliableBroadcast_bracha`'s `noSpurious`: on `Fin 4`
with `dealer = 0`, `t = 1` (`3 * 1 < 4` holds), honest `dealer = 0 ∉ F` with `input = none`, and
`F = {1, 2}` (`¬ F.card ≤ 1`), two faulty `ready true` messages trigger ready amplification at
honest `3`, which then delivers `true`. -/
theorem bracha_noSpurious_drop_fault_bound :
    3 * 1 < Fintype.card (Fin 4) ∧
    ∃ (F : Finset (Fin 4)) (s : State (Fin 4) (BrachaState (Fin 4) Bool) (BrachaMsg Bool) Bool),
      ¬ (F.card ≤ 1) ∧ (0 : Fin 4) ∉ F ∧ (brachaProtocol (Fin 4) Bool 0 1).Reachable F none s ∧
      (3 : Fin 4) ∉ F ∧ s.ProcDecided 3 true ∧ (none : Option Bool) ≠ some true := by
  obtain ⟨s, hr, hdec, _⟩ :=
    bracha4_drive_decide (Bracha4.reachable_start ({1, 2} : Finset (Fin 4)) none)
      (f₁ := 1) (f₂ := 2) (dest := 3) (by decide) (by decide) (by decide) (by decide) true
      (bracha4_proc_start {1, 2} 3)
  exact ⟨by decide, {1, 2}, s, by decide, by decide, hr, by decide, hdec, by decide⟩

/-- Necessity of `[Nonempty V]` in `exists_solvesReliableBroadcast_iff`: over the empty value type
`PEmpty` on `Fin 3` with `t = 1`, `directProtocol` vacuously solves reliable broadcast even though
`¬ (Fintype.card (Fin 3) ≤ 2 ∨ 3 * 1 < Fintype.card (Fin 3))`. -/
theorem exists_solvesReliableBroadcast_iff_drop_nonempty :
    ¬ Nonempty PEmpty.{1} ∧
    (∃ (S M : Type) (_ : DecidableEq M) (π : Protocol (Fin 3) S M PEmpty.{1} 0),
      π.SolvesReliableBroadcast 1) ∧
    ¬ (Fintype.card (Fin 3) ≤ 2 ∨ 3 * 1 < Fintype.card (Fin 3)) := by
  refine ⟨fun ⟨v⟩ => v.elim,
    ⟨PUnit.{1}, PEmpty.{1}, inferInstance, directProtocol (Fin 3) PEmpty.{1} 0, ?_⟩, by decide⟩
  exact
    { consistency := fun _ _ _ _ _ _ _ _ _ v₁ _ _ _ => v₁.elim
      noSpurious := fun _ _ _ _ _ _ _ _ v _ => v.elim
      validity := fun _ _ _ v => v.elim
      totality := fun _ _ _ _ _ _ _ _ _ v => v.elim }

end Bracha

/-! ### 2. ABD Asynchronous Atomic Register Partition Impossibility -/

section ABD

open Cslib Cslib.Distributed.ABD

/-- Necessity of `hAB : Disjoint A B` in `Protocol.not_implementsAtomicRegister_of_partition`: on
`Fin 1` with `t = 1` and `A = B = {0}`, all other hypotheses hold while
`localRegisterProtocol (Fin 1) Bool false` implements an atomic register. -/
theorem abd_partition_drop_disjoint :
    ∃ (A B : Finset (Fin 1)) (a₀ b₀ : Fin 1) (v₀ v₁ : Bool),
      (∀ p : Fin 1, p ∈ A ∨ p ∈ B) ∧ A.card ≤ 1 ∧ B.card ≤ 1 ∧
      a₀ ∈ A ∧ b₀ ∈ B ∧ v₁ ≠ v₀ ∧
      ¬ Disjoint A B ∧
      (localRegisterProtocol (Fin 1) Bool v₀).ImplementsAtomicRegister v₀ 1 :=
  ⟨{0}, {0}, 0, 0, false, true, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, implementsAtomicRegister_local_of_card_le_one (by decide) false 1⟩

/-- Necessity of `hcover : ∀ p, p ∈ A ∨ p ∈ B` in
`Protocol.not_implementsAtomicRegister_of_partition`: on `Fin 3` with `t = 1`, `A = {0}`,
`B = {1}` leaves `2` uncovered, and `abdProtocol (Fin 3) Bool false 1` implements an atomic
register. -/
theorem abd_partition_drop_cover :
    ∃ (A B : Finset (Fin 3)) (a₀ b₀ : Fin 3) (v₀ v₁ : Bool),
      Disjoint A B ∧ A.card ≤ 1 ∧ B.card ≤ 1 ∧
      a₀ ∈ A ∧ b₀ ∈ B ∧ v₁ ≠ v₀ ∧
      ¬ (∀ p : Fin 3, p ∈ A ∨ p ∈ B) ∧
      (abdProtocol (Fin 3) Bool v₀ 1).ImplementsAtomicRegister v₀ 1 :=
  ⟨{0}, {1}, 0, 1, false, true, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, implementsAtomicRegister_abd (by decide) false⟩

/-- Necessity of `hA : A.card ≤ t` in `Protocol.not_implementsAtomicRegister_of_partition`: on
`Fin 3` with `t = 1`, `A = {0, 1}`, `B = {2}`, all other hypotheses hold while
`abdProtocol (Fin 3) Bool false 1` implements an atomic register. -/
theorem abd_partition_drop_card_A :
    ∃ (A B : Finset (Fin 3)) (a₀ b₀ : Fin 3) (v₀ v₁ : Bool),
      Disjoint A B ∧ (∀ p : Fin 3, p ∈ A ∨ p ∈ B) ∧ B.card ≤ 1 ∧
      a₀ ∈ A ∧ b₀ ∈ B ∧ v₁ ≠ v₀ ∧
      ¬ (A.card ≤ 1) ∧
      (abdProtocol (Fin 3) Bool v₀ 1).ImplementsAtomicRegister v₀ 1 :=
  ⟨{0, 1}, {2}, 0, 2, false, true, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, implementsAtomicRegister_abd (by decide) false⟩

/-- Necessity of `hB : B.card ≤ t` in `Protocol.not_implementsAtomicRegister_of_partition`: on
`Fin 3` with `t = 1`, `A = {0}`, `B = {1, 2}`, all other hypotheses hold while
`abdProtocol (Fin 3) Bool false 1` implements an atomic register. -/
theorem abd_partition_drop_card_B :
    ∃ (A B : Finset (Fin 3)) (a₀ b₀ : Fin 3) (v₀ v₁ : Bool),
      Disjoint A B ∧ (∀ p : Fin 3, p ∈ A ∨ p ∈ B) ∧ A.card ≤ 1 ∧
      a₀ ∈ A ∧ b₀ ∈ B ∧ v₁ ≠ v₀ ∧
      ¬ (B.card ≤ 1) ∧
      (abdProtocol (Fin 3) Bool v₀ 1).ImplementsAtomicRegister v₀ 1 :=
  ⟨{0}, {1, 2}, 0, 1, false, true, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, implementsAtomicRegister_abd (by decide) false⟩

/-- Necessity of `ha₀ : a₀ ∈ A` in `Protocol.not_implementsAtomicRegister_of_partition`: on
`Fin 1` with `t = 1`, `A = ∅`, `B = {0}`, all other hypotheses hold while
`localRegisterProtocol (Fin 1) Bool false` implements an atomic register. -/
theorem abd_partition_drop_nonempty_A :
    ∃ (A B : Finset (Fin 1)) (b₀ : Fin 1) (v₀ v₁ : Bool),
      Disjoint A B ∧ (∀ p : Fin 1, p ∈ A ∨ p ∈ B) ∧ A.card ≤ 1 ∧ B.card ≤ 1 ∧
      b₀ ∈ B ∧ v₁ ≠ v₀ ∧
      ¬ A.Nonempty ∧
      (localRegisterProtocol (Fin 1) Bool v₀).ImplementsAtomicRegister v₀ 1 :=
  ⟨∅, {0}, 0, false, true, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, implementsAtomicRegister_local_of_card_le_one (by decide) false 1⟩

/-- Necessity of `hb₀ : b₀ ∈ B` in `Protocol.not_implementsAtomicRegister_of_partition`: on
`Fin 1` with `t = 1`, `A = {0}`, `B = ∅`, all other hypotheses hold while
`localRegisterProtocol (Fin 1) Bool false` implements an atomic register. -/
theorem abd_partition_drop_nonempty_B :
    ∃ (A B : Finset (Fin 1)) (a₀ : Fin 1) (v₀ v₁ : Bool),
      Disjoint A B ∧ (∀ p : Fin 1, p ∈ A ∨ p ∈ B) ∧ A.card ≤ 1 ∧ B.card ≤ 1 ∧
      a₀ ∈ A ∧ v₁ ≠ v₀ ∧
      ¬ B.Nonempty ∧
      (localRegisterProtocol (Fin 1) Bool v₀).ImplementsAtomicRegister v₀ 1 :=
  ⟨{0}, ∅, 0, false, true, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, implementsAtomicRegister_local_of_card_le_one (by decide) false 1⟩

/-- Necessity of `hne : v₁ ≠ v₀` in `Protocol.not_implementsAtomicRegister_of_partition`: over the
trivial value type `Unit` on `Fin 2` with `t = 1`, `A = {0}`, `B = {1}`, all partition hypotheses
hold yet `localRegisterProtocol (Fin 2) Unit ()` implements a `1`-resilient atomic register. -/
theorem abd_partition_drop_nontrivial_val :
    ∃ (A B : Finset (Fin 2)) (a₀ b₀ : Fin 2) (v₀ v₁ : Unit),
      Disjoint A B ∧ (∀ p : Fin 2, p ∈ A ∨ p ∈ B) ∧ A.card ≤ 1 ∧ B.card ≤ 1 ∧
      a₀ ∈ A ∧ b₀ ∈ B ∧ ¬ (v₁ ≠ v₀) ∧
      (localRegisterProtocol (Fin 2) Unit v₀).ImplementsAtomicRegister v₀ 1 := by
  refine ⟨{0}, {1}, 0, 1, (), (), by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_⟩
  let π := localRegisterProtocol (Fin 2) Unit ()
  let inv : State (Fin 2) Unit PUnit Unit → Prop := fun s =>
    (∀ (i : ℕ) (hi : i < s.history.length), s.history[i].status.isCompleted = true ∧
      s.history[i].status.respStep? = some s.history[i].invStep ∧ s.history[i].invStep < s.step) ∧
    (∀ (i j : ℕ) (hij : i < j) (hj : j < s.history.length),
      (s.history[i]'(hij.trans hj)).invStep < s.history[j].invStep) ∧
    seqValid () s.history (List.range s.history.length)
  have htr : π.lts.TrInv inv := by
    intro s a s' h ⟨hcomp, hmono, hseq⟩
    cases a with
    | stutter => exact h ▸ ⟨hcomp, hmono, hseq⟩
    | deliver e =>
      obtain ⟨_, rfl⟩ := h
      rw [π.doDeliver_of_resp_eq_none rfl]
      refine ⟨fun i hi => ?_, hmono, hseq⟩
      obtain ⟨hc, hr, hs⟩ := hcomp i hi
      exact ⟨hc, hr, Nat.lt_succ_of_lt hs⟩
    | invoke caller kind =>
      obtain ⟨_, rfl⟩ := h
      let rec' : OpRecord (Fin 2) Unit := ⟨caller, kind, s.step, match kind with
        | .read => .doneRead s.step () | .write _ => .doneWrite s.step⟩
      have hhist : (π.doInvoke caller kind s).history = s.history ++ [rec'] := by
        cases kind <;> rfl
      dsimp only [inv]
      rw [hhist]
      refine ⟨fun i hi => ?_, fun i j hij hj => ?_, ?_⟩
      · obtain hlt | rfl := Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hi))
        · obtain ⟨hc, hr, hs⟩ := hcomp i hlt
          rw [List.getElem_append_left hlt]
          exact ⟨hc, hr, Nat.lt_succ_of_lt hs⟩
        · simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
          cases kind <;> exact ⟨rfl, rfl, Nat.lt_succ_self _⟩
      · obtain hjl | rfl := Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hj))
        · rw [List.getElem_append_left (hij.trans hjl), List.getElem_append_left hjl]
          exact hmono i j hij hjl
        · obtain ⟨_, _, hs⟩ := hcomp i hij
          rw [List.getElem_append_left hij, List.getElem_append_right le_rfl]
          simpa only [Nat.sub_self, List.getElem_singleton] using hs
      · simp only [List.length_append, List.length_singleton, List.range_succ]
        refine seqValid_append () (s.history ++ [rec']) (List.range s.history.length)
          [s.history.length] (seqValid_append_hist () s.history [rec'] hseq) ⟨by simp, ?_⟩
        cases kind <;> simp [rec', seqValid]
  have hreach : ∀ s, π.Reachable s → inv s := fun s ⟨_, h⟩ =>
    LTS.mtrInv_of_trInv htr _ _ _ h
      ⟨fun _ hi => absurd hi (by simp [Protocol.start]),
        fun _ _ _ hj => absurd hj (by simp [Protocol.start]), trivial⟩
  exact
    { linearizable := fun s hr => by
        obtain ⟨hcomp, hmono, hseq⟩ := hreach s hr
        have hidx {k : ℕ} (hk : k < s.history.length) :
            (List.range s.history.length).idxOf k = k := by
          simpa using
            List.Nodup.idxOf_getElem List.nodup_range k (hk.trans_eq List.length_range.symm)
        refine ⟨List.range s.history.length, List.nodup_range,
          fun i hi _ => List.mem_range.mpr hi, fun i _ j _ ⟨hi_lt, hj_lt, r, hr_step, hlt⟩ => ?_,
          hseq⟩
        obtain ⟨_, hr_eq, _⟩ := hcomp i hi_lt
        rw [hidx hi_lt, hidx hj_lt]
        cases hr_eq.symm.trans hr_step
        exact idx_lt_of_invStep_lt hmono hi_lt hj_lt hlt
      terminates := fun _ _ ss xs ha k i hi _ =>
        ⟨k, hi, le_rfl, ((hreach _ (π.admissibleRun_reachable ha k)).1 i hi).1⟩ }

end ABD

/-! ### 3. Dolev–Strong Authenticated Synchronous Broadcast -/

section DolevStrong

open Cslib.Distributed.Byzantine

/-- Necessity of `hR : t + 1 ≤ R` in `dolevStrong_solvesAuthenticatedBroadcast`'s `agreement`:
on `Fin 3` with `dealer = 0`, `v₀ = false`, `t = 1`, `R = 1` (`¬ (1 + 1 ≤ 1)`), and `F = {0}`
(`F.card ≤ 1`), a faulty dealer sending `[⟨true, [0]⟩]` only to `1` in round `1` splits honest
`1` and `2` after `R = 1` round. -/
theorem dolevStrong_agreement_drop_round_bound :
    ¬ (1 + 1 ≤ 1) ∧
    ∃ (F : Finset (Fin 3)) (adv : ℕ → Fin 3 → Fin 3 → List (SignedChain (Fin 3) Bool))
      (input : Bool) (i j : Fin 3),
      F.card ≤ 1 ∧ (dolevStrong (Fin 3) Bool 0 false 1).Unforgeable F input adv ∧
      i ∉ F ∧ j ∉ F ∧
      (dolevStrong (Fin 3) Bool 0 false 1).decision F adv input 1 i ≠
        (dolevStrong (Fin 3) Bool 0 false 1).decision F adv input 1 j := by
  let F : Finset (Fin 3) := {0}
  let adv : ℕ → Fin 3 → Fin 3 → List (SignedChain (Fin 3) Bool) :=
    fun r src dst => if r = 0 ∧ src = 0 ∧ dst = 1 then [⟨true, [0]⟩] else []
  refine ⟨by decide, F, adv, false, 1, 2, by decide, ?_, by decide, by decide, ?_⟩
  · intro r j _ dst c hc k hk hkF
    simp only [adv] at hc
    split_ifs at hc with h
    · rw [List.mem_singleton] at hc
      subst hc
      rw [List.mem_singleton] at hk
      subst hk
      exact False.elim (hkF (by decide))
    · cases hc
  · decide

/-- Necessity of `hR : t + 1 ≤ R` in `dolevStrong_solvesAuthenticatedBroadcast`'s `validity`:
on `Fin 2` with `dealer = 0`, `v₀ = false`, `t = 0`, `R = 0` (`¬ (0 + 1 ≤ 0)`), and `F = ∅`,
non-dealer `1` has not yet heard from `0` at round `0` and decides `false ≠ true`. -/
theorem dolevStrong_validity_drop_round_bound :
    ¬ (0 + 1 ≤ 0) ∧
    ∃ (F : Finset (Fin 2)) (adv : ℕ → Fin 2 → Fin 2 → List (SignedChain (Fin 2) Bool))
      (input : Bool) (i : Fin 2),
      F.card ≤ 0 ∧ (0 : Fin 2) ∉ F ∧
      (dolevStrong (Fin 2) Bool 0 false 0).Unforgeable F input adv ∧
      i ∉ F ∧
      (dolevStrong (Fin 2) Bool 0 false 0).decision F adv input 0 i ≠ input := by
  let adv : ℕ → Fin 2 → Fin 2 → List (SignedChain (Fin 2) Bool) := fun _ _ _ => []
  refine ⟨by decide, ∅, adv, true, 1, by decide, by decide,
    fun _ _ h => False.elim (Finset.notMem_empty _ h), by decide, by decide⟩

/-- Necessity of `hF : F.card ≤ t` in `dolevStrong_solvesAuthenticatedBroadcast`'s `agreement`:
on `Fin 4` with `dealer = 0`, `v₀ = false`, `t = 1`, `R = 2` (`t + 1 ≤ R`), and `F = {0, 1}`
(`¬ F.card ≤ 1`), faulty `1` injects the unforgeable 2-signer chain `⟨true, [1, 0]⟩` only to `2`
in the final round `r = 1`, splitting honest `2` and `3`. -/
theorem dolevStrong_agreement_drop_fault_bound :
    1 + 1 ≤ 2 ∧
    ∃ (F : Finset (Fin 4)) (adv : ℕ → Fin 4 → Fin 4 → List (SignedChain (Fin 4) Bool))
      (input : Bool) (i j : Fin 4),
      ¬ (F.card ≤ 1) ∧ (dolevStrong (Fin 4) Bool 0 false 1).Unforgeable F input adv ∧
      i ∉ F ∧ j ∉ F ∧
      (dolevStrong (Fin 4) Bool 0 false 1).decision F adv input 2 i ≠
        (dolevStrong (Fin 4) Bool 0 false 1).decision F adv input 2 j := by
  let F : Finset (Fin 4) := {0, 1}
  let adv : ℕ → Fin 4 → Fin 4 → List (SignedChain (Fin 4) Bool) :=
    fun r src dst => if r = 1 ∧ src = 1 ∧ dst = 2 then [⟨true, [1, 0]⟩] else []
  refine ⟨by decide, F, adv, false, 2, 3, by decide, ?_, by decide, by decide, ?_⟩
  · intro r j _ dst c hc k hk hkF
    simp only [adv] at hc
    split_ifs at hc with h
    · rw [List.mem_singleton] at hc
      subst hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl <;> exact False.elim (hkF (by decide))
    · cases hc
  · decide

/-- Necessity of `hunf : Unforgeable F input adv` in `dolevStrong_solvesAuthenticatedBroadcast`
(breaking both `agreement` and `validity`): on `Fin 3` with `dealer = 0`, `v₀ = true`, `t = 1`,
`R = 2`, `F = {1}` (`F.card ≤ 1`, `dealer ∉ F`), and `input = false`, faulty `1` forges `0`'s
signature on `true` to `2` in round `2`, making `2` decide `true ≠ false` while `0` decides
`false`. -/
theorem dolevStrong_drop_unforgeable :
    1 + 1 ≤ 2 ∧
    ∃ (F : Finset (Fin 3)) (adv : ℕ → Fin 3 → Fin 3 → List (SignedChain (Fin 3) Bool))
      (input : Bool) (i j : Fin 3),
      F.card ≤ 1 ∧ (0 : Fin 3) ∉ F ∧
      ¬ (dolevStrong (Fin 3) Bool 0 true 1).Unforgeable F input adv ∧
      i ∉ F ∧ j ∉ F ∧
      (dolevStrong (Fin 3) Bool 0 true 1).decision F adv input 2 i ≠
        (dolevStrong (Fin 3) Bool 0 true 1).decision F adv input 2 j ∧
      (dolevStrong (Fin 3) Bool 0 true 1).decision F adv input 2 j ≠ input := by
  let F : Finset (Fin 3) := {1}
  let adv : ℕ → Fin 3 → Fin 3 → List (SignedChain (Fin 3) Bool) :=
    fun r src dst => if r = 1 ∧ src = 1 ∧ dst = 2 then [⟨true, [1, 0]⟩] else []
  refine ⟨by decide, F, adv, false, 0, 2, by decide, by decide, ?_, by decide, by decide, ?_, ?_⟩
  · intro hunf
    obtain ⟨r', hr', dst, c', hc', hval, _⟩ :=
      hunf 1 1 (by decide) 2 ⟨true, [1, 0]⟩ (by simp [adv]) 0 (by decide) (by decide)
    obtain ⟨_, hc'_rel, _⟩ := (dolevStrong_mem_toRelay_of_send (0 : Fin 3) true 1).mp hc'
    obtain ⟨_, _, _, _, hmem, _⟩ :=
      dolevStrong_toRelay_props (0 : Fin 3) true 1 F adv false hc'_rel
    rw [dolevStrong_state_dealer_extracted (0 : Fin 3) true 1 F adv false r',
      List.mem_singleton] at hmem
    exact Bool.noConfusion (hval.symm.trans hmem)
  · decide
  · decide

/-- Necessity of `hd : dealer ∉ F` in `dolevStrong_solvesAuthenticatedBroadcast`'s `validity`:
on `Fin 2` with `dealer = 0`, `v₀ = false`, `t = 1`, `R = 2`, `F = {0}` (`F.card ≤ 1`,
`dealer ∈ F`), and silent `adv`, honest `1` decides `false ≠ true = input`. -/
theorem dolevStrong_validity_drop_dealer_honest :
    1 + 1 ≤ 2 ∧
    ∃ (F : Finset (Fin 2)) (adv : ℕ → Fin 2 → Fin 2 → List (SignedChain (Fin 2) Bool))
      (input : Bool) (i : Fin 2),
      F.card ≤ 1 ∧ (0 : Fin 2) ∈ F ∧
      (dolevStrong (Fin 2) Bool 0 false 1).Unforgeable F input adv ∧
      i ∉ F ∧
      (dolevStrong (Fin 2) Bool 0 false 1).decision F adv input 2 i ≠ input := by
  let adv : ℕ → Fin 2 → Fin 2 → List (SignedChain (Fin 2) Bool) := fun _ _ _ => []
  refine ⟨by decide, {0}, adv, true, 1, by decide, by decide,
    (fun _ _ _ _ _ hc => by cases hc), by decide, by decide⟩

/-- Necessity of `i ∉ F` in `dolevStrong_solvesAuthenticatedBroadcast`'s `agreement`: on `Fin 2`
with `dealer = 0`, `v₀ = false`, `t = 1`, `R = 2`, `F = {0}` (`F.card ≤ 1`), `input = true`, and
silent `adv`, faulty `0 ∈ F` decides `true` while honest `1 ∉ F` decides `false`. -/
theorem dolevStrong_agreement_drop_honest :
    1 + 1 ≤ 2 ∧
    ∃ (F : Finset (Fin 2)) (adv : ℕ → Fin 2 → Fin 2 → List (SignedChain (Fin 2) Bool))
      (input : Bool) (i j : Fin 2),
      F.card ≤ 1 ∧ (dolevStrong (Fin 2) Bool 0 false 1).Unforgeable F input adv ∧
      i ∈ F ∧ j ∉ F ∧
      (dolevStrong (Fin 2) Bool 0 false 1).decision F adv input 2 i ≠
        (dolevStrong (Fin 2) Bool 0 false 1).decision F adv input 2 j := by
  let adv : ℕ → Fin 2 → Fin 2 → List (SignedChain (Fin 2) Bool) := fun _ _ _ => []
  refine ⟨by decide, {0}, adv, true, 0, 1, by decide,
    (fun _ _ _ _ _ hc => by cases hc), by decide, by decide, by decide⟩

end DolevStrong

end CslibFrontierTests.HypothesisTightness
