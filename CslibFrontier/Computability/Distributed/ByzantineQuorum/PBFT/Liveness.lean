/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT.Model
import CslibFrontier.Tactic.FinsetCard

/-!
# PBFT Synchronized 3-Phase Liveness and `|P| = 3 * f` Split-Brain Sharpness

Synchronized honest-primary 3-phase liveness step (after
[Castro and Liskov, §§4.2, 4.5.2][CastroLiskov1999]) and concrete `Fin 3` (`f = 1`, `|P| = 3 * f`)
split-brain view-change counterexample for the ideal-authentication, checkpoint-free PBFT model of
`CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT.Model` (as part of `#7506`).

## Main definitions

* `Cslib.Distributed.ByzantineQuorum.PBFTAction.IsHonestNormalCase`: predicate characterizing
  honest normal-case 3-phase actions for view `v` and slot `s` among non-faulty replicas `i ∉ F`
  (excluding `byzSend` and view-change actions).

## Main results

* `Cslib.Distributed.ByzantineQuorum.pbft_honest_primary_three_phase_liveness_idealAuth`:
  existential honest-only normal-case reachability step (`∀ a ∈ acts, a.IsHonestNormalCase F v s`)
  committing `(v, s, val)` at every honest replica `i ∉ F` when `primary v ∉ F` and all honest
  replicas are active in view `v` at fresh slot `s` (not partial-synchrony/GST or view-change
  liveness).
* `Cslib.Distributed.ByzantineQuorum.exists_pbft_splitBrain_fin3`: `|P| = 3 * f` (`Fin 3, f = 1`)
  split-brain view-change counterexample in which honest replicas `0` and `1` commit conflicting
  values at slot `0`.

## References

* [M. Castro, B. Liskov, *Practical Byzantine Fault Tolerance*][CastroLiskov1999]
* [M. Castro, B. Liskov, *Practical Byzantine Fault Tolerance and Proactive
  Recovery*][CastroLiskov2002]
-/

public section

namespace Cslib.Distributed.ByzantineQuorum

open Finset

/-! ### Synchronized honest-primary 3-phase liveness -/

/-- Computable 3-phase normal-case action schedule for view `v` and slot `s` given a duplicate-free
replica enumeration `enumP`:
1. `primary v` proposes `(v, s, val)` (`PrePrepare`),
2. every honest backup `j ∈ (univ \ F).erase (primary v)` accepts and broadcasts `Prepare`,
3. every honest replica `i ∈ univ \ F` assembles `PreparedCert` and broadcasts `Commit`, and then
   locally commits `(v, s, val)`. -/
private def honestPrimaryThreePhaseActions {P V : Type*} [Fintype P] [DecidableEq P]
    (primary : ℕ → P) (F : Finset P) (enumP : List P) (v s : ℕ)
    (val : Option V) : List (PBFTAction P V) :=
  let honest := Finset.univ \ F
  let backups := honest.erase (primary v)
  let cert : PreparedCert P V := ⟨v, s, val, backups⟩
  let honestList := enumP.filter fun i => decide (i ∉ F)
  let backupList := enumP.filter fun j => decide (j ∉ F ∧ j ≠ primary v)
  [PBFTAction.propose v s val] ++
    backupList.map (fun j => PBFTAction.acceptPrePrepare j v s val) ++
    honestList.map (fun i => PBFTAction.completePrepare i cert) ++
    honestList.map (fun i => PBFTAction.completeCommit i cert honest)

/-- Running the steps `act j` across all `j` satisfying `Pred j` in a duplicate-free full
enumeration `enumP`: if each ready replica (`R`) grows the network, modifies only its own local
state, and becomes done (`Q`), and `R`/`Q` survive network growth, then afterwards every `j` with
`Pred j` satisfies `Q` and every `k` with `¬ Pred k` is unchanged. -/
private lemma foldl_perReplica_filter {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {primary : ℕ → P} {f : ℕ} {F : Finset P} {enumP : List P}
    (hnodup : enumP.Nodup) (hfull : ∀ i : P, i ∈ enumP)
    (Pred : P → Prop) [DecidablePred Pred]
    (act : P → PBFTAction P V)
    (R Q : P → Finset (PBFTMsg P V) → ReplicaState P V → Prop)
    (hmono : ∀ j net net' r, net ⊆ net' → (R j net r → R j net' r) ∧ (Q j net r → Q j net' r))
    (hstep : ∀ j, Pred j → ∀ st : PBFTState P V, R j st.network (st.replicas j) →
      let st' := pbftStep primary f F st (act j)
      st.network ⊆ st'.network ∧ (∀ k ≠ j, st'.replicas k = st.replicas k) ∧
        Q j st'.network (st'.replicas j))
    (st : PBFTState P V) (hR : ∀ j, Pred j → R j st.network (st.replicas j)) :
    let st' := ((enumP.filter fun j => decide (Pred j)).map act).foldl (pbftStep primary f F) st
    st.network ⊆ st'.network ∧ (∀ j, Pred j → Q j st'.network (st'.replicas j)) ∧
      ∀ k, ¬ Pred k → st'.replicas k = st.replicas k := by
  have hfold : ∀ (l : List P), l.Nodup → (∀ j ∈ l, Pred j) → ∀ st : PBFTState P V,
      (∀ j ∈ l, R j st.network (st.replicas j)) →
      let st' := (l.map act).foldl (pbftStep primary f F) st
      st.network ⊆ st'.network ∧ (∀ j ∈ l, Q j st'.network (st'.replicas j)) ∧
        ∀ k ∉ l, st'.replicas k = st.replicas k := by
    intro l
    induction l with
    | nil =>
      intro _ _ _ _
      exact ⟨Subset.rfl, fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
    | cons b l ih =>
      intro hl hP st hRl
      simp only [List.map_cons, List.foldl_cons]
      obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
      obtain ⟨hsub, hrep, hQ⟩ :=
        hstep b (hP b List.mem_cons_self) st (hRl b List.mem_cons_self)
      obtain ⟨hsub', hQ', hrep'⟩ :=
        ih hl (fun j hj => hP j (.tail _ hj)) _ fun j hj => by
          rw [hrep j fun h => hb (h ▸ hj)]
          exact (hmono j _ _ _ hsub).1 (hRl j (.tail _ hj))
      refine ⟨hsub.trans hsub', fun j hj => ?_, fun k hk => ?_⟩
      · rcases List.mem_cons.1 hj with rfl | hj
        · rw [hrep' j hb]
          exact (hmono j _ _ _ hsub').2 hQ
        · exact hQ' j hj
      · rw [hrep' k (List.not_mem_of_not_mem_cons hk), hrep k (List.ne_of_not_mem_cons hk)]
  have hmem (j : P) : j ∈ enumP.filter (fun j => decide (Pred j)) ↔ Pred j := by
    simp only [List.mem_filter, hfull j, true_and, decide_eq_true_eq]
  obtain ⟨hnet, hQ, hrep⟩ := hfold _ (hnodup.filter _) (fun j hj => (hmem j).mp hj) st
    (fun j hj => hR j ((hmem j).mp hj))
  exact ⟨hnet, fun j hj => hQ j ((hmem j).mpr hj), fun k hk => hrep k (mt (hmem k).mp hk)⟩

/-- Computable 3-phase liveness along `honestPrimaryThreePhaseActions` for any duplicate-free full
enumeration `enumP` of `P`. -/
private lemma pbft_honestPrimaryThreePhaseActions_commits {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {primary : ℕ → P} {f : ℕ} {F : Finset P}
    (hF : F.card ≤ f) {enumP : List P} (hnodup : enumP.Nodup) (hfull : ∀ i : P, i ∈ enumP)
    {st : PBFTState P V} (hst : PBFTReachable primary f F st)
    {v s : ℕ} (val : Option V) (hp_honest : primary v ∉ F)
    (hactive : ∀ i, i ∉ F → (st.replicas i).view = v ∧ (st.replicas i).inViewChange = false)
    (hfresh : ∀ i, i ∉ F → ∀ e ∈ (st.replicas i).accepted, e.view = v → e.slot = s → False) :
    let st' := (honestPrimaryThreePhaseActions primary F enumP v s val).foldl
      (pbftStep primary f F) st
    PBFTReachable primary f F st' ∧ ∀ i, i ∉ F → CommittedLocal st' i v s val := by
  let honest := Finset.univ \ F
  let cert : PreparedCert P V := ⟨v, s, val, honest.erase (primary v)⟩
  let sched := honestPrimaryThreePhaseActions primary F enumP v s val
  refine ⟨hst.foldl_steps sched, ?_⟩
  change ∀ i, i ∉ F → CommittedLocal (sched.foldl (pbftStep primary f F) st) i v s val
  simp only [sched, honestPrimaryThreePhaseActions, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  -- Phase 1a: honest primary proposes `(v, s, val)`.
  let st₁ := pbftStep primary f F st (PBFTAction.propose v s val)
  obtain ⟨hp_v, hp_in⟩ := hactive (primary v) hp_honest
  have hst₁_eq : st₁ =
      { network := insert (PBFTMsg.prePrepare v s val) st.network
        replicas := Function.update st.replicas (primary v)
          { st.replicas (primary v) with
            accepted := insert ⟨v, s, val⟩ (st.replicas (primary v)).accepted } } := by
    have hfree : ((st.replicas (primary v)).accepted.filter fun e => e.view = v ∧ e.slot = s) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun e he ⟨hv', hs'⟩ => hfresh _ hp_honest e he hv' hs'
    simp only [st₁, pbftStep, hp_honest, not_false_eq_true, hp_v, hp_in, hfree, and_self,
      ↓reduceIte]
  -- Phase 1b: all honest backups accept `PrePrepare` and emit `Prepare`.
  obtain ⟨hnet₁₂, hbs_post, hp_unchanged⟩ :=
    foldl_perReplica_filter (primary := primary) (f := f) (F := F) hnodup hfull
      (fun j => j ∉ F ∧ j ≠ primary v) (fun j => PBFTAction.acceptPrePrepare j v s val)
      (fun _ net r => PBFTMsg.prePrepare v s val ∈ net ∧ r.view = v ∧ r.inViewChange = false ∧
        ∀ e ∈ r.accepted, e.view = v → e.slot = s → False)
      (fun j net r => PBFTMsg.prepare v s val j ∈ net ∧ ⟨v, s, val⟩ ∈ r.accepted ∧ r.view = v ∧
        r.inViewChange = false)
      (fun _ _ _ _ hsub => ⟨fun h => ⟨hsub h.1, h.2⟩, fun h => ⟨hsub h.1, h.2⟩⟩)
      (fun j hj st ⟨hpre, hv, hin, hfr⟩ => by
        dsimp only [pbftStep]
        split_ifs with hg
        · exact ⟨Finset.subset_insert _ _, fun k hk => Function.update_of_ne hk _ _,
            Finset.mem_insert_self _ _, by
              simpa only [Function.update_self] using ⟨Finset.mem_insert_self _ _, hv, hin⟩⟩
        · exact absurd ⟨hj.1, hj.2, hv, hin, hpre,
            Finset.filter_eq_empty_iff.mpr fun e he ⟨hv', hs'⟩ => hfr e he hv' hs'⟩ hg)
      st₁ fun j hj => by
        simp only [hst₁_eq, Function.update_of_ne hj.2]
        exact ⟨Finset.mem_insert_self _ _, (hactive j hj.1).1, (hactive j hj.1).2, hfresh j hj.1⟩
  -- Phase 2: `cert` is valid on `st₂.network`; all honest replicas assemble `cert` and emit
  -- `Commit`.
  have hhonest_card : pbftQuorumSize P f ≤ honest.card := by finset_card [pbftQuorumSize]
  have hcert_valid : cert.ValidIn primary f (((enumP.filter fun j =>
      decide (j ∉ F ∧ j ≠ primary v)).map fun j =>
      PBFTAction.acceptPrePrepare j v s val).foldl (pbftStep primary f F) st₁).network :=
    ⟨hnet₁₂ (hst₁_eq ▸ Finset.mem_insert_self _ _), Finset.notMem_erase _ _, fun q hq =>
      (hbs_post q ⟨(Finset.mem_sdiff.mp (Finset.mem_erase.mp hq).2).2,
        (Finset.mem_erase.mp hq).1⟩).1,
      by simpa only [PreparedCert.voters, cert, honest,
        Finset.insert_erase (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp_honest⟩)]
        using hhonest_card⟩
  obtain ⟨-, hprep_post, -⟩ :=
    foldl_perReplica_filter (primary := primary) (f := f) (F := F) hnodup hfull
      (fun i => i ∉ F) (fun i => PBFTAction.completePrepare i cert)
      (fun _ net r => cert.ValidIn primary f net ∧ r.view = cert.view ∧ r.inViewChange = false ∧
        ⟨cert.view, cert.slot, cert.val⟩ ∈ r.accepted)
      (fun i net r => PBFTMsg.commit cert.view cert.slot cert.val i ∈ net ∧
        cert ∈ r.preparedCerts ∧ r.view = cert.view ∧ r.inViewChange = false)
      (fun _ _ _ _ hsub => ⟨fun h => ⟨h.1.mono hsub, h.2⟩, fun h => ⟨hsub h.1, h.2⟩⟩)
      (fun i hi st ⟨hc, hv, hin, hacc⟩ => by
        dsimp only [pbftStep]
        split_ifs with hg
        · exact ⟨Finset.subset_insert _ _, fun k hk => Function.update_of_ne hk _ _,
            Finset.mem_insert_self _ _, by
              simpa only [Function.update_self] using ⟨Finset.mem_insert_self _ _, hv, hin⟩⟩
        · exact absurd ⟨hi, hv, hin, hacc, hc⟩ hg)
      _ fun i hi => by
        refine ⟨hcert_valid, ?_⟩
        by_cases hip : i = primary v
        · subst hip
          rw [hp_unchanged _ fun h => h.2 rfl, hst₁_eq]
          simp only [Function.update_self]
          exact ⟨hp_v, hp_in, Finset.mem_insert_self _ _⟩
        · obtain ⟨_, hacc, hv_i, hin_i⟩ := hbs_post i ⟨hi, hip⟩
          exact ⟨hv_i, hin_i, hacc⟩
  -- Phase 3: all honest replicas observe `honest` commits (`≥ pbftQuorumSize P f`) and commit
  -- locally.
  obtain ⟨-, hcom_post, -⟩ :=
    foldl_perReplica_filter (primary := primary) (f := f) (F := F) hnodup hfull
      (fun i => i ∉ F) (fun i => PBFTAction.completeCommit i cert honest)
      (fun _ net r => (∀ q ∈ honest, PBFTMsg.commit cert.view cert.slot cert.val q ∈ net) ∧
        r.view = cert.view ∧ r.inViewChange = false ∧ cert ∈ r.preparedCerts)
      (fun _ _ r => ⟨cert.view, cert.slot, cert.val⟩ ∈ r.committed)
      (fun _ _ _ _ hsub => ⟨fun h => ⟨fun q hq => hsub (h.1 q hq), h.2⟩, id⟩)
      (fun i hi st ⟨hcm, hv, hin, hc⟩ => by
        dsimp only [pbftStep]
        split_ifs with hg
        · exact ⟨subset_rfl, fun k hk => Function.update_of_ne hk _ _, by
            simpa only [Function.update_self] using Finset.mem_insert_self _ _⟩
        · exact absurd ⟨hi, hv, hin, hc, hhonest_card, hcm⟩ hg)
      _ fun i hi =>
        have ⟨_, hc, hv, hin⟩ := hprep_post i hi
        ⟨fun q hq => (hprep_post q (Finset.mem_sdiff.mp hq).2).1, hv, hin, hc⟩
  exact hcom_post

/-- Predicate characterizing honest normal-case 3-phase actions for view `v` and slot `s` among
non-faulty replicas `i ∉ F`: accepts only `.propose v s _`, `.acceptPrePrepare i v s _` (`i ∉ F`),
`.completePrepare i c` (`i ∉ F`, `c.view = v`, `c.slot = s`), and `.completeCommit i c _` (`i ∉ F`,
`c.view = v`, `c.slot = s`), excluding `byzSend` and view-change actions. -/
@[expose] def PBFTAction.IsHonestNormalCase {P V : Type*}
    (F : Finset P) (v s : ℕ) : PBFTAction P V → Prop
  | .propose v' s' _ => v' = v ∧ s' = s
  | .acceptPrePrepare i v' s' _ => i ∉ F ∧ v' = v ∧ s' = s
  | .completePrepare i c => i ∉ F ∧ c.view = v ∧ c.slot = s
  | .completeCommit i c _ => i ∉ F ∧ c.view = v ∧ c.slot = s
  | .startViewChange _ _ | .formNewView _ _ | .enterNewView _ _ _ _ | .byzSend _ => False

instance instDecidablePBFTActionIsHonestNormalCase {P V : Type*} [DecidableEq P]
    (F : Finset P) (v s : ℕ) : (a : PBFTAction P V) → Decidable (a.IsHonestNormalCase F v s)
  | .propose v' s' _ => inferInstanceAs (Decidable (v' = v ∧ s' = s))
  | .acceptPrePrepare i v' s' _ => inferInstanceAs (Decidable (i ∉ F ∧ v' = v ∧ s' = s))
  | .completePrepare i c | .completeCommit i c _ =>
    inferInstanceAs (Decidable (i ∉ F ∧ c.view = v ∧ c.slot = s))
  | .startViewChange _ _ | .formNewView _ _ | .enterNewView _ _ _ _ | .byzSend _ => isFalse id

/-- Existential honest-only normal-case 3-phase reachability step toward `#7506` (after [Castro and
Liskov, §§4.2, 4.5.2, pp. 4–5, 7][CastroLiskov1999]; ideal-authentication checkpoint-free model):
from any reachable configuration `st` (`F.card ≤ f`) in which `primary v ∉ F` and every honest
replica `i ∉ F` is active in view `v` (`view = v`, `inViewChange = false`) with fresh slot `s`,
there exists a finite schedule `acts` consisting exclusively of honest normal-case actions for
`(v, s)` (`∀ a ∈ acts, a.IsHonestNormalCase F v s`, with no `byzSend` or view-change steps) reaching
a configuration `st'` in which **every** honest replica `i ∉ F` has locally committed `(v, s, val)`.
This certifies existential honest-only normal-case reachability from an already-synchronized view,
not partial-synchrony/GST timer synchronization or view-change liveness. -/
theorem pbft_honest_primary_three_phase_liveness_idealAuth {P V : Type*} [Fintype P]
    [DecidableEq P] [DecidableEq V] {primary : ℕ → P} {f : ℕ} {F : Finset P}
    (hF : F.card ≤ f) {st : PBFTState P V} (hst : PBFTReachable primary f F st)
    {v s : ℕ} (val : Option V) (hp_honest : primary v ∉ F)
    (hactive : ∀ i, i ∉ F → (st.replicas i).view = v ∧ (st.replicas i).inViewChange = false)
    (hfresh : ∀ i, i ∉ F → ∀ e ∈ (st.replicas i).accepted, e.view = v → e.slot = s → False) :
    ∃ acts : List (PBFTAction P V),
      (∀ a ∈ acts, a.IsHonestNormalCase F v s) ∧
      let st' := acts.foldl (pbftStep primary f F) st
      PBFTReachable primary f F st' ∧ ∀ i, i ∉ F → CommittedLocal st' i v s val := by
  let enumP := (Finset.univ : Finset P).toList
  refine ⟨honestPrimaryThreePhaseActions primary F enumP v s val, ?_,
    pbft_honestPrimaryThreePhaseActions_commits hF (Finset.nodup_toList _)
      (fun i => Finset.mem_toList.mpr (Finset.mem_univ i)) hst val hp_honest hactive hfresh⟩
  intro a ha
  simp only [honestPrimaryThreePhaseActions, List.mem_append, List.mem_singleton, List.mem_map,
    List.mem_filter, decide_eq_true_eq] at ha
  rcases ha with ((rfl | ⟨j, ⟨_, hjF, _⟩, rfl⟩) | ⟨i, ⟨_, hiF⟩, rfl⟩) | ⟨i, ⟨_, hiF⟩, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨hjF, rfl, rfl⟩
  · exact ⟨hiF, rfl, rfl⟩
  · exact ⟨hiF, rfl, rfl⟩

/-! ### `|P| ≤ 3 * f` split-brain view-change counterexample (`Fin 3, f = 1`) -/

/-- Round-robin primary schedule `v mod 3` on `Fin 3`. -/
private def fin3Primary (v : ℕ) : Fin 3 :=
  ⟨v % 3, Nat.mod_lt v (by decide)⟩

/-- Concrete 13-step PBFT execution on `Fin 3` with `f = 1` and faulty replica `F = {2}`
(`|P| = 3 ≤ 3 * f`): honest replica `0` (`primary 0`) commits `some false` at slot `0` in view `0`
using `{0, 2}`, faulty `2` omits its prepared certificate in `VIEW-CHANGE` to view `1`, and honest
replica `1` (`primary 1`) commits `some true` at slot `0` in view `1` using `{1, 2}`. -/
private def splitBrainTraceFin3 : List (PBFTAction (Fin 3) Bool) :=
  let cert₀ : PreparedCert (Fin 3) Bool := ⟨0, 0, some false, {2}⟩
  let vset₁ : Finset (ViewChangeMsg (Fin 3) Bool) := {⟨1, 1, ∅⟩, ⟨1, 2, ∅⟩}
  let cert₁ : PreparedCert (Fin 3) Bool := ⟨1, 0, some true, {2}⟩
  [ PBFTAction.propose 0 0 (some false)
  , PBFTAction.byzSend (PBFTMsg.prepare 0 0 (some false) 2)
  , PBFTAction.completePrepare 0 cert₀
  , PBFTAction.byzSend (PBFTMsg.commit 0 0 (some false) 2)
  , PBFTAction.completeCommit 0 cert₀ {0, 2}
  , PBFTAction.startViewChange 1 1
  , PBFTAction.byzSend (PBFTMsg.viewChange ⟨1, 2, ∅⟩)
  , PBFTAction.formNewView 1 vset₁
  , PBFTAction.propose 1 0 (some true)
  , PBFTAction.byzSend (PBFTMsg.prepare 1 0 (some true) 2)
  , PBFTAction.completePrepare 1 cert₁
  , PBFTAction.byzSend (PBFTMsg.commit 1 0 (some true) 2)
  , PBFTAction.completeCommit 1 cert₁ {1, 2} ]

/-- Sharpness of `3 * f < Fintype.card P` for PBFT view-change safety (`#7506`): on `Fin 3` with
`f = 1` (`Fintype.card (Fin 3) = 3 * f`) and static Byzantine set `F = {2}` (`F.card = 1 ≤ f`),
there exist a primary schedule `primary` and a reachable PBFT state in which honest replicas `0 ∉ F`
and `1 ∉ F` locally commit conflicting client requests `some false ≠ some true` at sequence slot
`0`. -/
theorem exists_pbft_splitBrain_fin3 :
    let F : Finset (Fin 3) := {2}
    F.card ≤ 1 ∧ (0 : Fin 3) ∉ F ∧ (1 : Fin 3) ∉ F ∧
      ∃ (primary : ℕ → Fin 3) (st : PBFTState (Fin 3) Bool),
        PBFTReachable primary 1 F st ∧
        CommittedLocal st 0 0 0 (some false) ∧
        CommittedLocal st 1 1 0 (some true) := by
  refine ⟨by decide, by decide, by decide, fin3Primary,
    splitBrainTraceFin3.foldl (pbftStep fin3Primary 1 {2}) (initPBFTState (Fin 3) Bool),
    PBFTReachable.init.foldl_steps splitBrainTraceFin3, ?_, ?_⟩
  · decide
  · decide

end Cslib.Distributed.ByzantineQuorum
