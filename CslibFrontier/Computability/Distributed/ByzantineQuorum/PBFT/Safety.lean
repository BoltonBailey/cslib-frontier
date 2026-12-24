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
# PBFT Safety: Within-View Uniqueness, Cross-View Commit Preservation, and SMR Agreement

Inductive safety invariant (kept private) and multi-slot state-machine replication safety steps for
the ideal-authentication, checkpoint-free PBFT model of
`CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT.Model` (after
[Castro and Liskov, §§3, 4.2, 4.5.1][CastroLiskov1999], as part of `#7506`).

## Main results

* `Cslib.Distributed.ByzantineQuorum.preparedCert_unique_idealAuth`: within-view non-equivocation
  under `3 * f < Fintype.card P` and `F.card ≤ f`.
* `Cslib.Distributed.ByzantineQuorum.committedLocal_preserves_higher_prepared_idealAuth`:
  cross-view commit preservation across all views `v' ≥ v`.
* `Cslib.Distributed.ByzantineQuorum.pbft_commit_agreement_idealAuth`: multi-slot SMR commit
  agreement across honest replicas and arbitrary views.
* `Cslib.Distributed.ByzantineQuorum.pbft_commit_agreement_zero_byzantine`: unconditional
  commit agreement under `F = ∅` for every fault parameter `f : ℕ`.
* `Cslib.Distributed.ByzantineQuorum.pbft_smr_state_agreement_idealAuth`: identical deterministic
  service states after executing committed prefix `0, ..., k - 1`.

## References

* [M. Castro, B. Liskov, *Practical Byzantine Fault Tolerance*][CastroLiskov1999]
* [M. Castro, B. Liskov, *Practical Byzantine Fault Tolerance and Proactive
  Recovery*][CastroLiskov2002]
-/

public section

namespace Cslib.Distributed.ByzantineQuorum

open Finset
open Cslib.ForMathlib.Finset (uniqueElem?_eq_some_iff)

/-! ### Monotonicity helpers and inductive protocol invariants -/

section Invariants

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
  {primary : ℕ → P} {f : ℕ} {F : Finset P}

omit [DecidableEq V] in
private lemma ViewChangeMsg.ValidIn.mono {net₁ net₂ : Finset (PBFTMsg P V)}
    (hsub : net₁ ⊆ net₂) {vc : ViewChangeMsg P V} (hvc : vc.ValidIn primary f net₁) :
    vc.ValidIn primary f net₂ :=
  ⟨hvc.1, hsub hvc.2.1, fun c hc => ⟨(hvc.2.2 c hc).1, (hvc.2.2 c hc).2.mono hsub⟩⟩

private lemma NewViewValidIn.mono {net₁ net₂ : Finset (PBFTMsg P V)}
    (hsub : net₁ ⊆ net₂) {v' : ℕ} {vset : Finset (ViewChangeMsg P V)}
    {oset : Finset (SlotProposal V)}
    (hnv : NewViewValidIn primary f net₁ v' vset oset) :
    NewViewValidIn primary f net₂ v' vset oset :=
  ⟨hnv.1, hsub hnv.2.1, fun prop hp => hsub (hnv.2.2.1 prop hp),
    fun vc hvc => ⟨(hnv.2.2.2.1 vc hvc).1, (hnv.2.2.2.1 vc hvc).2.mono hsub⟩,
    hnv.2.2.2.2⟩

omit [Fintype P] in
private lemma computeOset_slot_unique {vset : Finset (ViewChangeMsg P V)}
    {oset : Finset (SlotProposal V)} (ho : computeOset vset = some oset)
    {p₁ p₂ : SlotProposal V} (hp₁ : p₁ ∈ oset) (hp₂ : p₂ ∈ oset) (hs : p₁.slot = p₂.slot) :
    p₁.val = p₂.val := by
  unfold computeOset at ho
  dsimp only at ho
  split_ifs at ho with hne hall
  · injection ho with ho'
    subst ho'
    rw [Finset.mem_biUnion] at hp₁ hp₂
    obtain ⟨s₁, _, hs₁⟩ := hp₁
    obtain ⟨s₂, _, hs₂⟩ := hp₂
    cases hcs₁ : computeSlotVal (vset.biUnion ViewChangeMsg.pset) s₁ <;>
      rw [hcs₁] at hs₁
    · exact absurd hs₁ (Finset.notMem_empty _)
    · rw [Finset.mem_singleton] at hs₁
      cases hcs₂ : computeSlotVal (vset.biUnion ViewChangeMsg.pset) s₂ <;>
        rw [hcs₂] at hs₂
      · exact absurd hs₂ (Finset.notMem_empty _)
      · rw [Finset.mem_singleton] at hs₂
        subst hs₁ hs₂
        dsimp only at hs
        subst hs
        rw [hcs₁] at hcs₂
        exact Option.some.inj hcs₂
  · injection ho with ho'
    subst ho'
    exact absurd hp₁ (Finset.notMem_empty _)

/-- Predicate recording that replica `i` sent a normal-case vote (`prePrepare` if primary, `prepare`
if backup) for `(v, s, val)` on `st.network`. -/
private def HonestVoted (primary : ℕ → P) (st : PBFTState P V) (i : P) (v s : ℕ)
    (val : Option V) : Prop :=
  (i = primary v ∧ PBFTMsg.prePrepare v s val ∈ st.network) ∨
    (i ≠ primary v ∧ PBFTMsg.prepare v s val i ∈ st.network)

/-- Bundled safety invariant maintained across all `PBFTReachable` configurations. -/
private structure PBFTInvariant (primary : ℕ → P) (f : ℕ) (F : Finset P)
    (st : PBFTState P V) : Prop where
  view_le_effective : ∀ i, i ∉ F → (st.replicas i).view ≤ (st.replicas i).effectiveView
  accepted_view_le : ∀ i, i ∉ F → ∀ e ∈ (st.replicas i).accepted, e.view ≤ (st.replicas i).view
  accepted_unique : ∀ i, i ∉ F → ∀ e₁ ∈ (st.replicas i).accepted,
    ∀ e₂ ∈ (st.replicas i).accepted, e₁.view = e₂.view → e₁.slot = e₂.slot → e₁.val = e₂.val
  voted_imp_accepted : ∀ i, i ∉ F → ∀ v s val,
    HonestVoted primary st i v s val → ⟨v, s, val⟩ ∈ (st.replicas i).accepted
  active_pos_newView : ∀ i, i ∉ F → 0 < (st.replicas i).view →
    ∃ vset oset, NewViewValidIn primary f st.network (st.replicas i).view vset oset ∧
      ∀ prop ∈ oset, ⟨(st.replicas i).view, prop.slot, prop.val⟩ ∈ (st.replicas i).accepted
  accepted_pos_newView : ∀ i, i ∉ F → ∀ e ∈ (st.replicas i).accepted, 0 < e.view →
    ∃ vset oset, NewViewValidIn primary f st.network e.view vset oset ∧
      ∀ prop ∈ oset, prop.slot = e.slot → e.val = prop.val
  prepared_valid : ∀ i, i ∉ F → ∀ c ∈ (st.replicas i).preparedCerts,
    c.ValidIn primary f st.network ∧ c.view ≤ (st.replicas i).effectiveView
  commit_has_cert : ∀ k, k ∉ F → ∀ v s val, PBFTMsg.commit v s val k ∈ st.network →
    v ≤ (st.replicas k).effectiveView ∧
      ∃ c ∈ (st.replicas k).preparedCerts, c.view = v ∧ c.slot = s ∧ c.val = val
  viewChange_le_effective : ∀ vc, vc.sender ∉ F → PBFTMsg.viewChange vc ∈ st.network →
    vc.view ≤ (st.replicas vc.sender).effectiveView
  viewChange_contains_commit : ∀ vc, vc.sender ∉ F → PBFTMsg.viewChange vc ∈ st.network →
    ∀ v s val, PBFTMsg.commit v s val vc.sender ∈ st.network → v < vc.view →
      ∃ c ∈ vc.pset, c.view = v ∧ c.slot = s ∧ c.val = val
  committed_witness : ∀ i, i ∉ F → ∀ e ∈ (st.replicas i).committed,
    ∃ (c : PreparedCert P V) (committers : Finset P),
      c.view = e.view ∧ c.slot = e.slot ∧ c.val = e.val ∧
      c.ValidIn primary f st.network ∧ IsPBFTQuorum f committers ∧
      ∀ q ∈ committers, PBFTMsg.commit e.view e.slot e.val q ∈ st.network

omit [Fintype P] [DecidableEq V] in
/-- An entry of replica `j` after replica `i` moves to `r'` was there before, or `j = i` and the
entry is new in `r'`. -/
private lemma mem_update_replica {α : Type*} (sel : ReplicaState P V → Finset α)
    {reps : P → ReplicaState P V} {i j : P} {r' : ReplicaState P V} {x : α}
    (h : x ∈ sel (Function.update reps i r' j)) :
    x ∈ sel (reps j) ∨ j = i ∧ x ∈ sel r' ∧ x ∉ sel (reps i) := by
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self] at h
    by_cases hx : x ∈ sel (reps j)
    exacts [Or.inl hx, Or.inr ⟨rfl, h, hx⟩]
  · rw [Function.update_of_ne hj] at h
    exact Or.inl h

omit [Fintype P] [DecidableEq V] in
/-- A quantity of replica `j` that does not decrease when replica `i` moves to `r'`. -/
private lemma le_update_replica {β : Type*} [Preorder β] (sel : ReplicaState P V → β)
    {reps : P → ReplicaState P V} {i : P} {r' : ReplicaState P V} (h : sel (reps i) ≤ sel r')
    (j : P) : sel (reps j) ≤ sel (Function.update reps i r' j) := by
  rcases eq_or_ne j i with rfl | hj
  · rwa [Function.update_self]
  · rw [Function.update_of_ne hj]

omit [Fintype P] [DecidableEq P] [DecidableEq V] in
/-- What honest replica `i`, moving from local state `r` to `r'` in a step that leaves the network
`net'`, guarantees about a message it sends in that step. -/
private def FreshMsgOK (r r' : ReplicaState P V) (i : P) (net' : Finset (PBFTMsg P V)) :
    PBFTMsg P V → Prop
  | .prePrepare v s val | .prepare v s val _ => ⟨v, s, val⟩ ∈ r'.accepted
  | .commit v s val _ => r.effectiveView ≤ v ∧ v ≤ r'.effectiveView ∧
      ∃ c ∈ r'.preparedCerts, c.view = v ∧ c.slot = s ∧ c.val = val
  | .viewChange vc => vc.view ≤ r'.effectiveView ∧
      ∀ v s val, PBFTMsg.commit v s val i ∈ net' → v < vc.view →
        ∃ c ∈ vc.pset, c.view = v ∧ c.slot = s ∧ c.val = val
  | .newView _ _ _ => True

/-- The invariant survives a step in which replica `i` moves to `r'`, other replicas stay put, and
the network grows to `net'`. When `i ∈ F` and `r' = st.replicas i` (`byzSend`), all honest-replica
and honest-signer premises hold vacuously. -/
private lemma PBFTInvariant.of_replica_update {st : PBFTState P V}
    (inv : PBFTInvariant primary f F st) {i : P} {r' : ReplicaState P V}
    {net' : Finset (PBFTMsg P V)} (hsub : st.network ⊆ net')
    (hview : (st.replicas i).view ≤ r'.view := by exact le_rfl)
    (heff : (st.replicas i).effectiveView ≤ r'.effectiveView := by exact le_rfl)
    (hacc : (st.replicas i).accepted ⊆ r'.accepted := by exact subset_rfl)
    (hcerts : (st.replicas i).preparedCerts ⊆ r'.preparedCerts := by exact subset_rfl)
    (h_view_le : i ∉ F → r'.view ≤ r'.effectiveView := by
      exact fun hi => inv.view_le_effective _ hi)
    (h_active : r'.view ≠ (st.replicas i).view →
      ∃ vset oset, NewViewValidIn primary f net' r'.view vset oset ∧
        ∀ prop ∈ oset, ⟨r'.view, prop.slot, prop.val⟩ ∈ r'.accepted := by exact absurd rfl)
    (h_acc_view : ∀ e ∈ r'.accepted, e ∉ (st.replicas i).accepted → e.view ≤ r'.view := by
      exact fun _ => absurd)
    (h_acc_unique : ∀ e₁ ∈ r'.accepted, e₁ ∉ (st.replicas i).accepted → ∀ e₂ ∈ r'.accepted,
      e₁.view = e₂.view → e₁.slot = e₂.slot → e₁.val = e₂.val := by exact fun _ => absurd)
    (h_acc_pos : ∀ e ∈ r'.accepted, e ∉ (st.replicas i).accepted → 0 < e.view →
      ∃ vset oset, NewViewValidIn primary f net' e.view vset oset ∧
        ∀ prop ∈ oset, prop.slot = e.slot → e.val = prop.val := by exact fun _ => absurd)
    (h_cert : ∀ c ∈ r'.preparedCerts, c ∉ (st.replicas i).preparedCerts →
      c.ValidIn primary f net' ∧ c.view ≤ r'.effectiveView := by exact fun _ => absurd)
    (h_committed : ∀ e ∈ r'.committed, e ∉ (st.replicas i).committed →
      ∃ (c : PreparedCert P V) (committers : Finset P),
        c.view = e.view ∧ c.slot = e.slot ∧ c.val = e.val ∧
        c.ValidIn primary f net' ∧ IsPBFTQuorum f committers ∧
        ∀ q ∈ committers, PBFTMsg.commit e.view e.slot e.val q ∈ net' := by exact fun _ => absurd)
    (h_msg : ∀ m ∈ net', m ∉ st.network → m.signer primary ∉ F →
      m.signer primary = i ∧ FreshMsgOK (st.replicas i) r' i net' m := by exact fun _ => absurd) :
    PBFTInvariant primary f F ⟨net', Function.update st.replicas i r'⟩ where
  view_le_effective j hjF := by
    rcases eq_or_ne j i with rfl | hj
    · simpa only [Function.update_self] using h_view_le hjF
    · simpa only [Function.update_of_ne hj] using inv.view_le_effective j hjF
  accepted_view_le j hjF e he := by
    rcases mem_update_replica ReplicaState.accepted he with he | ⟨rfl, he, hnew⟩
    · exact (inv.accepted_view_le j hjF e he).trans (le_update_replica ReplicaState.view hview j)
    · simpa only [Function.update_self] using h_acc_view e he hnew
  accepted_unique j hjF e₁ he₁ e₂ he₂ hv hs := by
    rcases mem_update_replica ReplicaState.accepted he₁ with ho₁ | ⟨rfl, hn₁, hnew₁⟩
    · rcases mem_update_replica ReplicaState.accepted he₂ with ho₂ | ⟨rfl, hn₂, hnew₂⟩
      · exact inv.accepted_unique j hjF e₁ ho₁ e₂ ho₂ hv hs
      · exact (h_acc_unique e₂ hn₂ hnew₂ e₁ (hacc ho₁) hv.symm hs.symm).symm
    · simp only [Function.update_self] at he₂
      exact h_acc_unique e₁ hn₁ hnew₁ e₂ he₂ hv hs
  voted_imp_accepted j hjF v s val hv := by
    have hvote : HonestVoted primary st j v s val ∨ j = i ∧ ⟨v, s, val⟩ ∈ r'.accepted := by
      rcases hv with ⟨hj, hm⟩ | ⟨hj, hm⟩
      · by_cases hold : PBFTMsg.prePrepare v s val ∈ st.network
        · exact Or.inl (Or.inl ⟨hj, hold⟩)
        · have hsig : primary v ∉ F := hj ▸ hjF
          exact Or.inr ⟨hj.trans (h_msg _ hm hold hsig).1, (h_msg _ hm hold hsig).2⟩
      · by_cases hold : PBFTMsg.prepare v s val j ∈ st.network
        · exact Or.inl (Or.inr ⟨hj, hold⟩)
        · exact Or.inr (h_msg _ hm hold hjF)
    rcases hvote with hvote | ⟨rfl, hnew⟩
    · exact le_update_replica ReplicaState.accepted hacc j
        (inv.voted_imp_accepted j hjF v s val hvote)
    · simpa only [Function.update_self] using hnew
  active_pos_newView j hjF hpos := by
    rcases eq_or_ne j i with rfl | hj
    · simp only [Function.update_self] at hpos ⊢
      by_cases hv : r'.view = (st.replicas j).view
      · rw [hv] at hpos ⊢
        obtain ⟨vset, oset, hnv, hprop⟩ := inv.active_pos_newView j hjF hpos
        exact ⟨vset, oset, hnv.mono hsub, fun prop hp => hacc (hprop prop hp)⟩
      · exact h_active hv
    · simp only [Function.update_of_ne hj] at hpos ⊢
      obtain ⟨vset, oset, hnv, hprop⟩ := inv.active_pos_newView j hjF hpos
      exact ⟨vset, oset, hnv.mono hsub, hprop⟩
  accepted_pos_newView j hjF e he hpos := by
    rcases mem_update_replica ReplicaState.accepted he with he | ⟨rfl, he, hnew⟩
    · obtain ⟨vset, oset, hnv, hprop⟩ := inv.accepted_pos_newView j hjF e he hpos
      exact ⟨vset, oset, hnv.mono hsub, hprop⟩
    · exact h_acc_pos e he hnew hpos
  prepared_valid j hjF c hc := by
    rcases mem_update_replica ReplicaState.preparedCerts hc with hc | ⟨rfl, hc, hnew⟩
    · obtain ⟨hval, hle⟩ := inv.prepared_valid j hjF c hc
      exact ⟨hval.mono hsub, hle.trans (le_update_replica ReplicaState.effectiveView heff j)⟩
    · simpa only [Function.update_self] using h_cert c hc hnew
  commit_has_cert k hkF v s val hm := by
    by_cases hold : PBFTMsg.commit v s val k ∈ st.network
    · obtain ⟨hle, c, hc, hcv⟩ := inv.commit_has_cert k hkF v s val hold
      exact ⟨hle.trans (le_update_replica ReplicaState.effectiveView heff k),
        c, le_update_replica ReplicaState.preparedCerts hcerts k hc, hcv⟩
    · obtain ⟨hsig, -, hok⟩ := h_msg _ hm hold hkF
      simpa only [show k = i from hsig, Function.update_self] using hok
  viewChange_le_effective vc hvcF hm := by
    by_cases hold : PBFTMsg.viewChange vc ∈ st.network
    · exact (inv.viewChange_le_effective vc hvcF hold).trans
        (le_update_replica ReplicaState.effectiveView heff vc.sender)
    · obtain ⟨hsig, hok, -⟩ := h_msg _ hm hold hvcF
      simpa only [show vc.sender = i from hsig, Function.update_self] using hok
  viewChange_contains_commit vc hvcF hm v s val hcm hlt := by
    by_cases hold : PBFTMsg.viewChange vc ∈ st.network
    · by_cases hcold : PBFTMsg.commit v s val vc.sender ∈ st.network
      · exact inv.viewChange_contains_commit vc hvcF hold v s val hcold hlt
      · obtain ⟨hsig, hle, -⟩ := h_msg _ hcm hcold hvcF
        have := inv.viewChange_le_effective vc hvcF hold
        rw [show vc.sender = i from hsig] at this
        omega
    · obtain ⟨hsig, -, hok⟩ := h_msg _ hm hold hvcF
      exact hok v s val (show PBFTMsg.commit v s val i ∈ net' from hsig ▸ hcm) hlt
  committed_witness j hjF e he := by
    rcases mem_update_replica ReplicaState.committed he with he | ⟨rfl, he, hnew⟩
    · obtain ⟨c, comms, hv, hs, hval, hc, hcard, hcm⟩ := inv.committed_witness j hjF e he
      exact ⟨c, comms, hv, hs, hval, hc.mono hsub, hcard, fun q hq => hsub (hcm q hq)⟩
    · exact h_committed e he hnew

/-- Replica `i` accepts the entry `⟨v, s, val⟩` at a slot still free in its current view `v` and
sends the message `m`, a vote for it (`propose`, `acceptPrePrepare`). -/
private lemma PBFTInvariant.of_accept {st : PBFTState P V} (inv : PBFTInvariant primary f F st)
    {i : P} (hiF : i ∉ F) {v s : ℕ} {val : Option V} (hv : (st.replicas i).view = v)
    (hfresh : ((st.replicas i).accepted.filter fun e => e.view = v ∧ e.slot = s) = ∅)
    {m : PBFTMsg P V} (hm : m.signer primary = i)
    (hmok : FreshMsgOK (st.replicas i)
      { st.replicas i with accepted := insert ⟨v, s, val⟩ (st.replicas i).accepted } i
      (insert m st.network) m) :
    PBFTInvariant primary f F ⟨insert m st.network, Function.update st.replicas i
      { st.replicas i with accepted := insert ⟨v, s, val⟩ (st.replicas i).accepted }⟩ := by
  have hfree : ∀ e ∈ (st.replicas i).accepted, e.view = v → e.slot = s → False :=
    fun e he hv' hs' => Finset.filter_eq_empty_iff.mp hfresh he ⟨hv', hs'⟩
  refine inv.of_replica_update (Finset.subset_insert _ _) (hacc := Finset.subset_insert _ _)
    (h_acc_view := fun e he hn => ?_) (h_acc_unique := fun e₁ he₁ hn e₂ he₂ hv' hs' => ?_)
    (h_acc_pos := fun e he hn hpos => ?_) (h_msg := fun m' hm' hn _ => ?_)
  · rw [Finset.eq_of_mem_insert_of_notMem he hn]
    exact hv.ge
  · obtain rfl := Finset.eq_of_mem_insert_of_notMem he₁ hn
    rcases Finset.mem_insert.mp he₂ with rfl | he₂
    · rfl
    · exact (hfree e₂ he₂ hv'.symm hs'.symm).elim
  · obtain rfl := Finset.eq_of_mem_insert_of_notMem he hn
    obtain ⟨vset, oset, hnv, hacc⟩ := inv.active_pos_newView _ hiF (hv ▸ hpos)
    rw [hv] at hnv hacc
    exact ⟨vset, oset, hnv.mono (Finset.subset_insert _ _),
      fun prop hp hs => (hfree _ (hacc prop hp) rfl hs).elim⟩
  · obtain rfl := Finset.eq_of_mem_insert_of_notMem hm' hn
    exact ⟨hm, hmok⟩

/-- Replica `i` enters view `v'` on the valid `NEW-VIEW(v', vset, oset)` and accepts the proposals
`oset` (`formNewView`, `enterNewView`). -/
private lemma PBFTInvariant.of_enter_view {st : PBFTState P V}
    (inv : PBFTInvariant primary f F st) {i : P} (hiF : i ∉ F) {v' : ℕ}
    {vset : Finset (ViewChangeMsg P V)} {oset : Finset (SlotProposal V)}
    {net' : Finset (PBFTMsg P V)} (hsub : st.network ⊆ net') (hview : (st.replicas i).view < v')
    (heff : (st.replicas i).effectiveView ≤ v') (hnv : NewViewValidIn primary f net' v' vset oset)
    (h_msg : ∀ m ∈ net', m ∉ st.network → m.signer primary = i ∧
      FreshMsgOK (st.replicas i)
        { st.replicas i with
          view := v', inViewChange := false, targetView := v'
          accepted := (st.replicas i).accepted ∪ oset.image fun prop => ⟨v', prop.slot, prop.val⟩ }
        i net' m) :
    PBFTInvariant primary f F ⟨net', Function.update st.replicas i
      { st.replicas i with
        view := v', inViewChange := false, targetView := v'
        accepted := (st.replicas i).accepted ∪
          oset.image fun prop => ⟨v', prop.slot, prop.val⟩ }⟩ := by
  have hoset := hnv.2.2.2.2.2
  refine inv.of_replica_update hsub (hview := hview.le) (heff := heff)
    (hacc := Finset.subset_union_left) (h_view_le := fun _ => le_rfl)
    (h_active := fun _ => ⟨vset, oset, hnv, fun _ hp => ?_⟩) (h_acc_view := fun e he hn => ?_)
    (h_acc_unique := fun e₁ he₁ hn e₂ he₂ hv hs => ?_) (h_acc_pos := fun e he hn _ => ?_)
    (h_msg := fun m hm hn _ => h_msg m hm hn)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
  · obtain ⟨prop, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp he).resolve_left hn)
    exact le_rfl
  · obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp he₁).resolve_left hn)
    rcases Finset.mem_union.mp he₂ with he₂ | he₂
    · have := inv.accepted_view_le _ hiF e₂ he₂
      dsimp only at hv
      omega
    · obtain ⟨p₂, hp₂, rfl⟩ := Finset.mem_image.mp he₂
      exact computeOset_slot_unique hoset hp₁ hp₂ hs
  · obtain ⟨prop₀, hp₀, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp he).resolve_left hn)
    exact ⟨vset, oset, hnv, fun prop hp hs => computeOset_slot_unique hoset hp₀ hp hs.symm⟩

private lemma pbftInvariant_init : PBFTInvariant primary f F (initPBFTState P V) where
  view_le_effective _ _ := le_rfl
  accepted_view_le _ _ _ he := absurd he (Finset.notMem_empty _)
  accepted_unique _ _ _ he := absurd he (Finset.notMem_empty _)
  voted_imp_accepted _ _ _ _ _ hv := by
    rcases hv with ⟨_, hm⟩ | ⟨_, hm⟩ <;> exact absurd hm (Finset.notMem_empty _)
  active_pos_newView _ _ hpos := absurd hpos (lt_irrefl 0)
  accepted_pos_newView _ _ _ he := absurd he (Finset.notMem_empty _)
  prepared_valid _ _ _ hc := absurd hc (Finset.notMem_empty _)
  commit_has_cert _ _ _ _ _ hm := absurd hm (Finset.notMem_empty _)
  viewChange_le_effective _ _ hm := absurd hm (Finset.notMem_empty _)
  viewChange_contains_commit _ _ hm := absurd hm (Finset.notMem_empty _)
  committed_witness _ _ _ he := absurd he (Finset.notMem_empty _)

private lemma pbftInvariant_step {st : PBFTState P V}
    (inv : PBFTInvariant primary f F st) (act : PBFTAction P V) :
    PBFTInvariant primary f F (pbftStep primary f F st act) := by
  cases act with
  | propose v s val =>
    dsimp only [pbftStep]
    split_ifs with hg
    · obtain ⟨hpF, hpv, -, hfresh⟩ := hg
      exact inv.of_accept hpF hpv hfresh rfl (Finset.mem_insert_self _ _)
    · exact inv
  | acceptPrePrepare i₀ v s val =>
    dsimp only [pbftStep]
    split_ifs with hg
    · obtain ⟨hi₀F, -, hi₀v, -, -, hfresh⟩ := hg
      exact inv.of_accept hi₀F hi₀v hfresh rfl (Finset.mem_insert_self _ _)
    · exact inv
  | completePrepare i₀ c₀ =>
    dsimp only [pbftStep]
    split_ifs with hg
    · obtain ⟨hi₀F, hi₀v, hi₀in, -, hc₀val⟩ := hg
      have heff_eq : (st.replicas i₀).effectiveView = c₀.view := by
        simp only [ReplicaState.effectiveView, hi₀in, Bool.false_eq_true, ↓reduceIte, hi₀v]
      refine inv.of_replica_update (Finset.subset_insert _ _) (hcerts := Finset.subset_insert _ _)
        (h_cert := fun c hc hn => ?_) (h_msg := fun m hm hn _ => ?_)
      · obtain rfl := Finset.eq_of_mem_insert_of_notMem hc hn
        exact ⟨hc₀val.mono (Finset.subset_insert _ _), heff_eq.ge⟩
      · obtain rfl := Finset.eq_of_mem_insert_of_notMem hm hn
        exact ⟨rfl, heff_eq.le, heff_eq.ge, c₀, Finset.mem_insert_self _ _, rfl, rfl, rfl⟩
    · exact inv
  | completeCommit i₀ c₀ committers =>
    dsimp only [pbftStep]
    split_ifs with hg
    · obtain ⟨hi₀F, -, -, hc₀mem, hcard, hcm_all⟩ := hg
      refine inv.of_replica_update subset_rfl (h_committed := fun e he hn => ?_)
      obtain rfl := Finset.eq_of_mem_insert_of_notMem he hn
      exact ⟨c₀, committers, rfl, rfl, rfl, (inv.prepared_valid i₀ hi₀F c₀ hc₀mem).1, hcard,
        hcm_all⟩
    · exact inv
  | startViewChange i₀ v' =>
    dsimp only [pbftStep]
    split_ifs with hg
    · obtain ⟨hi₀F, heff_lt⟩ := hg
      refine inv.of_replica_update (Finset.subset_insert _ _) (heff := heff_lt.le)
        (h_view_le := fun hi => (inv.view_le_effective _ hi).trans heff_lt.le)
        (h_msg := fun m hm hn _ => ?_)
      obtain rfl := Finset.eq_of_mem_insert_of_notMem hm hn
      refine ⟨rfl, le_rfl, fun v s val hcm _ => ?_⟩
      obtain ⟨-, c, hc, hcv⟩ :=
        inv.commit_has_cert i₀ hi₀F v s val (Finset.mem_of_mem_insert_of_ne hcm nofun)
      exact ⟨c, hc, hcv⟩
    · exact inv
  | formNewView v' vset =>
    dsimp only [pbftStep]
    cases hoset : computeOset vset with
    | none => exact inv
    | some oset =>
      dsimp only
      split_ifs with hg
      · obtain ⟨hpF, hv'pos, hview_lt, heff_le, hvc_all, hvc_card⟩ := hg
        let net' := insert (PBFTMsg.newView v' vset oset)
          (st.network ∪ oset.image fun prop => PBFTMsg.prePrepare v' prop.slot prop.val)
        have hsub : st.network ⊆ net' := Finset.subset_union_left.trans (Finset.subset_insert _ _)
        refine inv.of_enter_view hpF hsub hview_lt heff_le
          ⟨hv'pos, Finset.mem_insert_self _ _,
            fun prop hp => Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_image_of_mem _ hp)),
            fun vc hvc => ⟨(hvc_all vc hvc).1, (hvc_all vc hvc).2.mono hsub⟩, hvc_card, hoset⟩
          fun m hm hn => ?_
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact ⟨rfl, trivial⟩
        obtain ⟨prop, hp, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hm).resolve_left hn)
        exact ⟨rfl, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
      · exact inv
  | enterNewView i₀ v' vset oset =>
    dsimp only [pbftStep]
    split_ifs with hg
    · obtain ⟨hi₀F, -, hview_lt, heff_le, hnv⟩ := hg
      refine inv.of_enter_view hi₀F Finset.subset_union_left hview_lt heff_le
        (hnv.mono Finset.subset_union_left) fun m hm hn => ?_
      obtain ⟨prop, hp, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hm).resolve_left hn)
      exact ⟨rfl, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩
    · exact inv
  | byzSend m =>
    dsimp only [pbftStep]
    split_ifs with hmF
    · simpa only [Function.update_eq_self] using
        inv.of_replica_update (i := m.signer primary) (r' := st.replicas (m.signer primary))
          (Finset.subset_insert _ _) (h_view_le := fun hi => absurd hmF hi)
          (h_msg := fun m' hm' hnot hsig =>
            absurd (Finset.eq_of_mem_insert_of_notMem hm' hnot ▸ hmF) hsig)
    · exact inv

private lemma PBFTReachable.invariant {st : PBFTState P V}
    (hst : PBFTReachable primary f F st) : PBFTInvariant primary f F st := by
  induction hst with
  | init => exact pbftInvariant_init
  | step act _ ih => exact pbftInvariant_step ih act

omit [DecidableEq V] in
private lemma PreparedCert.ValidIn.voter_honestVoted {st : PBFTState P V} {c : PreparedCert P V}
    (hc : c.ValidIn primary f st.network) {q : P} (hq : q ∈ c.voters primary) :
    HonestVoted primary st q c.view c.slot c.val := by
  rw [PreparedCert.voters, Finset.mem_insert] at hq
  rcases hq with rfl | hq_prep
  · exact Or.inl ⟨rfl, hc.1⟩
  · have hne : q ≠ primary c.view := fun heq => hc.2.1 (heq ▸ hq_prep)
    exact Or.inr ⟨hne, hc.2.2.1 q hq_prep⟩

end Invariants

/-! ### Within-view non-equivocation, cross-view commit preservation, and SMR safety -/

private lemma preparedCert_unique_of_res {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {primary : ℕ → P} {f : ℕ} {F : Finset P} (hres : 2 * f + F.card < Fintype.card P)
    {st : PBFTState P V} (hst : PBFTReachable primary f F st)
    {c₁ c₂ : PreparedCert P V}
    (hc₁ : c₁.ValidIn primary f st.network) (hc₂ : c₂.ValidIn primary f st.network)
    (hv : c₁.view = c₂.view) (hs : c₁.slot = c₂.slot) :
    c₁.val = c₂.val := by
  obtain ⟨i, hi, hiF⟩ : ∃ i ∈ c₁.voters primary ∩ c₂.voters primary, i ∉ F := by
    have := hc₁.2.2.2
    have := hc₂.2.2.2
    finset_card [IsPBFTQuorum]
  rw [Finset.mem_inter] at hi
  have inv := hst.invariant
  have hacc₁ := inv.voted_imp_accepted i hiF c₁.view c₁.slot c₁.val (hc₁.voter_honestVoted hi.1)
  have hacc₂ := inv.voted_imp_accepted i hiF c₂.view c₂.slot c₂.val (hc₂.voter_honestVoted hi.2)
  exact inv.accepted_unique i hiF _ hacc₁ _ hacc₂ hv hs

private lemma committedLocal_preserves_higher_prepared_of_res {P V : Type*} [Fintype P]
    [DecidableEq P] [DecidableEq V] {primary : ℕ → P} {f : ℕ} {F : Finset P}
    (hres : 2 * f + F.card < Fintype.card P)
    {st : PBFTState P V} (hst : PBFTReachable primary f F st)
    {i₀ : P} (hi₀ : i₀ ∉ F) {v s : ℕ} {val : Option V}
    (hcom : CommittedLocal st i₀ v s val) :
    ∀ {v' : ℕ}, v ≤ v' → ∀ {c' : PreparedCert P V},
      c'.ValidIn primary f st.network → c'.view = v' → c'.slot = s → c'.val = val := by
  have inv := hst.invariant
  obtain ⟨c₀, committers, hc₀v, hc₀s, hc₀val, hc₀valid, hcomm_card, hcomm_msgs⟩ :=
    inv.committed_witness i₀ hi₀ ⟨v, s, val⟩ hcom
  dsimp only at hc₀v hc₀s hc₀val hcomm_msgs
  intro v'
  induction v' using Nat.strong_induction_on with
  | ind v' ih =>
    intro hvle c' hc'valid hc'v hc's
    rcases eq_or_lt_of_le hvle with rfl | hvlt
    · rw [← hc₀val]
      exact preparedCert_unique_of_res hres hst hc'valid hc₀valid
        (hc'v.trans hc₀v.symm) (hc's.trans hc₀s.symm)
    obtain ⟨m, hm, hmF⟩ : ∃ m ∈ c'.voters primary, m ∉ F := by
      have := hc'valid.2.2.2
      finset_card [IsPBFTQuorum]
    have hm_acc := inv.voted_imp_accepted m hmF c'.view c'.slot c'.val
      (hc'valid.voter_honestVoted hm)
    rw [hc'v, hc's] at hm_acc
    obtain ⟨vset, oset, hnv, hoset_match⟩ :=
      inv.accepted_pos_newView m hmF _ hm_acc ((Nat.zero_le v).trans_lt hvlt)
    dsimp only at hnv hoset_match
    obtain ⟨k, hk, hkF⟩ : ∃ k ∈ committers ∩ vset.image ViewChangeMsg.sender, k ∉ F := by
      have := hnv.2.2.2.2.1
      finset_card [IsPBFTQuorum]
    rw [Finset.mem_inter, Finset.mem_image] at hk
    obtain ⟨hk_comm, vc_k, hvc_k_mem, rfl⟩ := hk
    obtain ⟨hvc_k_view, hvc_k_val⟩ := hnv.2.2.2.1 vc_k hvc_k_mem
    obtain ⟨c_k, hc_k_pset, hc_k_v, hc_k_s, -⟩ := inv.viewChange_contains_commit vc_k hkF
      hvc_k_val.2.1 v s val (hcomm_msgs _ hk_comm) (hvc_k_view ▸ hvlt)
    let certs := vset.biUnion ViewChangeMsg.pset
    have hc_k_certs : c_k ∈ certs := Finset.mem_biUnion.mpr ⟨vc_k, hvc_k_mem, hc_k_pset⟩
    have hne : (vset.biUnion ViewChangeMsg.pset).Nonempty := ⟨c_k, hc_k_certs⟩
    have hoset_eq := hnv.2.2.2.2.2
    simp only [computeOset, hne, ↓reduceDIte] at hoset_eq
    split_ifs at hoset_eq with hall
    injection hoset_eq with hoset_def
    have hs_in : s ∈ Finset.range ((certs.image PreparedCert.slot).max' (hne.image _) + 1) :=
      Finset.mem_range.mpr <| Nat.lt_succ_of_le <|
        hc_k_s ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem _ hc_k_certs)
    obtain ⟨o_s, ho_s⟩ := Option.isSome_iff_exists.mp (hall s hs_in)
    have hmem_oset : ⟨s, o_s⟩ ∈ oset :=
      hoset_def ▸ Finset.mem_biUnion.mpr ⟨s, hs_in, by simp [ho_s]⟩
    have hc_k_sc : c_k ∈ certs.filter fun c => c.slot = s :=
      Finset.mem_filter.mpr ⟨hc_k_certs, hc_k_s⟩
    rw [computeSlotVal, ite_eq_right (Finset.ne_empty_iff_nonempty.mpr ⟨c_k, hc_k_sc⟩),
      uniqueElem?_eq_some_iff] at ho_s
    obtain ⟨c_max, hc_max_top, hc_max_val⟩ :=
      Finset.mem_image.mp (ho_s ▸ Finset.mem_singleton_self o_s)
    obtain ⟨⟨hc_max_certs, hc_max_s⟩, hc_max_ge⟩ := by
      simpa only [Finset.mem_filter] using hc_max_top
    obtain ⟨vc_m, hvc_m_mem, hc_max_pset⟩ := Finset.mem_biUnion.mp hc_max_certs
    obtain ⟨hvc_m_view, hvc_m_val⟩ := hnv.2.2.2.1 vc_m hvc_m_mem
    obtain ⟨hc_max_lt, hc_max_valid⟩ := hvc_m_val.2.2 c_max hc_max_pset
    exact (hoset_match ⟨s, o_s⟩ hmem_oset rfl).trans <| hc_max_val.symm.trans <|
      ih c_max.view (hvc_m_view ▸ hc_max_lt) (hc_k_v ▸ hc_max_ge c_k ⟨hc_k_certs, hc_k_s⟩)
        hc_max_valid rfl hc_max_s

private lemma pbft_commit_agreement_of_res {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {primary : ℕ → P} {f : ℕ} {F : Finset P}
    (hres : 2 * f + F.card < Fintype.card P)
    {st : PBFTState P V} (hst : PBFTReachable primary f F st)
    {i₁ i₂ : P} (hi₁ : i₁ ∉ F) (hi₂ : i₂ ∉ F)
    {v₁ v₂ s : ℕ} {val₁ val₂ : Option V}
    (hcom₁ : CommittedLocal st i₁ v₁ s val₁) (hcom₂ : CommittedLocal st i₂ v₂ s val₂) :
    val₁ = val₂ := by
  wlog hle : v₁ ≤ v₂ generalizing i₁ i₂ v₁ v₂ val₁ val₂
  · exact (this hi₂ hi₁ hcom₂ hcom₁ (le_of_not_ge hle)).symm
  obtain ⟨c₂, _, hc₂v, hc₂s, hc₂val, hc₂valid, _, _⟩ :=
    hst.invariant.committed_witness i₂ hi₂ ⟨v₂, s, val₂⟩ hcom₂
  dsimp only at hc₂v hc₂s hc₂val
  rw [← hc₂val]
  exact (committedLocal_preserves_higher_prepared_of_res hres hst hi₁ hcom₁ hle hc₂valid
    hc₂v hc₂s).symm

/-- Within-view non-equivocation step toward `#7506` (after [Castro and Liskov, §4.2,
p. 4][CastroLiskov1999]; ideal-authentication checkpoint-free model): under `3 * f < Fintype.card P`
and `F.card ≤ f`, any two valid `PreparedCert`s in a reachable state `st` for the same `view` and
`slot` have equal `val`. -/
theorem preparedCert_unique_idealAuth {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {primary : ℕ → P} {f : ℕ} {F : Finset P} (hn : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {st : PBFTState P V} (hst : PBFTReachable primary f F st)
    {c₁ c₂ : PreparedCert P V}
    (hc₁ : c₁.ValidIn primary f st.network) (hc₂ : c₂.ValidIn primary f st.network)
    (hv : c₁.view = c₂.view) (hs : c₁.slot = c₂.slot) :
    c₁.val = c₂.val :=
  preparedCert_unique_of_res (by omega) hst hc₁ hc₂ hv hs

/-- Cross-view commit-preservation step toward `#7506` (after [Castro and Liskov, §4.5.1,
pp. 6–7][CastroLiskov1999]; ideal-authentication checkpoint-free model): if `3 * f < Fintype.card
P`, `F.card ≤ f`, and some honest replica `i₀ ∉ F` locally commits `(v, s, val)` in reachable state
`st`, then every valid `PreparedCert` `c'` on `st.network` at slot `s` in any view `v' ≥ v` carries
`c'.val = val`. -/
theorem committedLocal_preserves_higher_prepared_idealAuth {P V : Type*} [Fintype P]
    [DecidableEq P] [DecidableEq V] {primary : ℕ → P} {f : ℕ} {F : Finset P}
    (hn : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {st : PBFTState P V} (hst : PBFTReachable primary f F st)
    {i₀ : P} (hi₀ : i₀ ∉ F) {v s : ℕ} {val : Option V}
    (hcom : CommittedLocal st i₀ v s val) :
    ∀ {v' : ℕ}, v ≤ v' → ∀ {c' : PreparedCert P V},
      c'.ValidIn primary f st.network → c'.view = v' → c'.slot = s → c'.val = val :=
  committedLocal_preserves_higher_prepared_of_res (by omega) hst hi₀ hcom

/-- Multi-slot total-order SMR commit safety step toward `#7506` (after [Castro and Liskov, §4.5.1,
pp. 6–7][CastroLiskov1999]; ideal-authentication checkpoint-free model): under `3 * f <
Fintype.card P` and `F.card ≤ f`, any two honest replicas `i₁, i₂ ∉ F` that locally commit `(v₁, s,
val₁)` and `(v₂, s, val₂)` at sequence slot `s` (even in distinct views) commit `val₁ = val₂`. -/
theorem pbft_commit_agreement_idealAuth {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {primary : ℕ → P} {f : ℕ} {F : Finset P} (hn : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {st : PBFTState P V} (hst : PBFTReachable primary f F st)
    {i₁ i₂ : P} (hi₁ : i₁ ∉ F) (hi₂ : i₂ ∉ F)
    {v₁ v₂ s : ℕ} {val₁ val₂ : Option V}
    (hcom₁ : CommittedLocal st i₁ v₁ s val₁) (hcom₂ : CommittedLocal st i₂ v₂ s val₂) :
    val₁ = val₂ :=
  pbft_commit_agreement_of_res (by omega) hst hi₁ hi₂ hcom₁ hcom₂

/-- Zero-Byzantine commit agreement (`F = ∅`): because `IsPBFTQuorum` enforces `2 * f < |P|` and
`|P| ≤ f + |Q|`, any two PBFT quorums intersect in at least one replica, so commit agreement holds
unconditionally for every fault parameter `f : ℕ` whenever `F = ∅` (rejecting `Nat.sub`
quorum-truncation split-brain). -/
theorem pbft_commit_agreement_zero_byzantine {P V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {primary : ℕ → P} {f : ℕ} {st : PBFTState P V}
    (hst : PBFTReachable primary f ∅ st) {i₁ i₂ : P} {v₁ v₂ s : ℕ} {val₁ val₂ : Option V}
    (hcom₁ : CommittedLocal st i₁ v₁ s val₁) (hcom₂ : CommittedLocal st i₂ v₂ s val₂) :
    val₁ = val₂ := by
  obtain ⟨_, _, _, _, _, hc₁valid, _, _⟩ :=
    hst.invariant.committed_witness i₁ (Finset.notMem_empty _) ⟨v₁, s, val₁⟩ hcom₁
  have hres : 2 * f + (∅ : Finset P).card < Fintype.card P := by
    simpa only [Finset.card_empty, add_zero] using hc₁valid.2.2.2.1
  exact pbft_commit_agreement_of_res hres hst (Finset.notMem_empty _) (Finset.notMem_empty _)
    hcom₁ hcom₂

/-- Deterministic state-machine replication state-agreement step toward `#7506` (after
[Castro and Liskov, §§3, 4.5.1, pp. 2–3, 6–7][CastroLiskov1999]; ideal-authentication
checkpoint-free model): if two honest replicas `i₁, i₂ ∉ F` have committed views
`views₁, views₂ : ℕ → ℕ` and slot commands `cmds₁, cmds₂` across all slots `< k` in reachable state
`st` (`3 * f < Fintype.card P`, `F.card ≤ f`), then executing slots `0, ..., k - 1` from `smInit`
yields identical service states at `i₁` and `i₂`. -/
theorem pbft_smr_state_agreement_idealAuth {P S V : Type*} [Fintype P] [DecidableEq P]
    [DecidableEq V] {primary : ℕ → P} {f : ℕ} {F : Finset P}
    (hn : 3 * f < Fintype.card P) (hF : F.card ≤ f)
    {st : PBFTState P V} (hst : PBFTReachable primary f F st)
    {i₁ i₂ : P} (hi₁ : i₁ ∉ F) (hi₂ : i₂ ∉ F)
    (smInit : S) (smStep : S → V → S)
    {views₁ views₂ : ℕ → ℕ} {cmds₁ cmds₂ : ℕ → Option V} {k : ℕ}
    (h₁ : ∀ s < k, CommittedLocal st i₁ (views₁ s) s (cmds₁ s))
    (h₂ : ∀ s < k, CommittedLocal st i₂ (views₂ s) s (cmds₂ s)) :
    executeSlotLog smInit smStep cmds₁ k = executeSlotLog smInit smStep cmds₂ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [executeSlotLog]
    have hprev := ih (fun s hs => h₁ s (Nat.lt_succ_of_lt hs))
      (fun s hs => h₂ s (Nat.lt_succ_of_lt hs))
    have hcmd := pbft_commit_agreement_idealAuth hn hF hst hi₁ hi₂
      (h₁ k (Nat.lt_succ_self k)) (h₂ k (Nat.lt_succ_self k))
    rw [hprev, hcmd]

end Cslib.Distributed.ByzantineQuorum
