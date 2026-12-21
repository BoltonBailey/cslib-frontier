/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SetAgreement.Schedule
import Mathlib.Data.Finset.Max

/-!
# Immediate snapshot schedules, the Borowsky–Gafni characterization, and `IIS` views

As a step toward `#7504` (leaving the asynchronous read/write and atomic-snapshot to `IIS`
simulation open in `#7504`), this module re-exports one-shot Immediate Snapshot (`IS`) schedules
from `SetAgreement.Schedule` and formalizes the Borowsky–Gafni immediate-snapshot characterization
together with `R`-round Iterated Immediate Snapshot (`IIS`) full-information executions over an
active process set `U : Finset V`, following [BorowskyGafni1997] (§§3.4–3.6, PS pp. 5–6; see also
[BorowskyGafni1993] and [HerlihyShavit1999], §5.2).

* **One-shot `IS` schedules (`SetAgreement.Schedule`):** ordered partitions `(B₁, …, Bₖ)` of a
  finite participating process set `U : Finset V` into nonempty pairwise-disjoint blocks
  (`ISSchedule U`), prefix-union snapshots (`ISSchedule.snapshot`), computable `Fintype`
  enumeration, and full-system extension (`ISSchedule.extendToUniv`).
* **Borowsky–Gafni immediate-snapshot characterization (`IsImmediateSnapshotOn`,
  `IsImmediateSnapshot`):** a set assignment `S : V → Finset V` arises as `π.snapshot` for a
  (unique) ordered partition `π : ISSchedule U` if and only if it satisfies self-inclusion
  (`p ∈ S p`), containment (`S p ⊆ S q ∨ S q ⊆ S p`), and immediacy (`p ∈ S q → S p ⊆ S q`) on `U`
  ([BorowskyGafni1997], §3.5, conditions 1–3, p. 5), packaged as explicit equivalences
  `ISSchedule.equivImmediateSnapshotOn` and `ISSchedule.equivImmediateSnapshot`.
* **`R`-round `IIS` full-information views (`IISView`, `iisRun`):** inductively, round-`0` views
  are `InitView V Input` (`⟨p, inp p⟩`) and round-`(r + 1)` views are `StepView V` pairing process
  identity `p` with the `Finset` image of round-`r` views across `(E (Fin.last r)).snapshot p`
  ([BorowskyGafni1997], §3.5, p. 5). We track the participating process carrier (`IISView.carrier`)
  and observed input set (`IISView.carrierInputs`), prove view locality (`iisRun_congr_carrier`:
  `p`'s view depends only on `inp` restricted to `(iisRun inp E p).carrier`), solo-execution
  singleton carriers (`carrier_iisRun_eq_singleton_of_solo`), and derive carrier-input validity
  from plain global input validity (`IISProtocol.isCarrierValid_of_isValid`, following
  the input-simplex extension step of [HerlihyShavit1999], Proof of Theorem 3.3, p. 881).

## Main definitions

* `Cslib.Distributed.SetAgreement.IsImmediateSnapshotOn`,
  `Cslib.Distributed.SetAgreement.IsImmediateSnapshot`: Borowsky–Gafni immediate-snapshot axioms
  (self-inclusion, containment, immediacy) on a participating set `U` and on `Finset.univ`.
* `Cslib.Distributed.SetAgreement.InitView`, `Cslib.Distributed.SetAgreement.StepView`,
  `Cslib.Distributed.SetAgreement.IISView`: round-`0`, step, and `R`-round `IIS` views.
* `Cslib.Distributed.SetAgreement.IISView.proc`, `Cslib.Distributed.SetAgreement.IISView.carrier`,
  `Cslib.Distributed.SetAgreement.IISView.carrierInputs`: owner process, participating process
  carrier, and observed input set of an `IIS` view.
* `Cslib.Distributed.SetAgreement.iisRun`: `R`-round full-information `IIS` view execution.
* `Cslib.Distributed.SetAgreement.IISProtocol`,
  `Cslib.Distributed.SetAgreement.IISProtocol.IsValid`,
  `Cslib.Distributed.SetAgreement.IISProtocol.IsCarrierValid`: `R`-round `IIS` decision protocols
  and global vs carrier-restricted input validity.

## Main results

* `Cslib.Distributed.SetAgreement.ISSchedule.isImmediateSnapshotOn`,
  `Cslib.Distributed.SetAgreement.ISSchedule.isImmediateSnapshot`: every `IS` schedule satisfies
  self-inclusion, containment, and immediacy.
* `Cslib.Distributed.SetAgreement.ISSchedule.equivImmediateSnapshotOn`,
  `Cslib.Distributed.SetAgreement.ISSchedule.equivImmediateSnapshot`,
  `Cslib.Distributed.SetAgreement.isImmediateSnapshot_iff_existsUnique_schedule`: exact bijection
  and unique-existence characterization between ordered partitions and set assignments satisfying
  the Borowsky–Gafni axioms.
* `Cslib.Distributed.SetAgreement.self_mem_carrier_iisRun`,
  `Cslib.Distributed.SetAgreement.carrier_iisRun_subset`,
  `Cslib.Distributed.SetAgreement.carrierInputs_iisRun`: carrier bounds and input-image identity
  for `R`-round `IIS` views.
* `Cslib.Distributed.SetAgreement.iisRun_congr_carrier`: `p`'s `R`-round `IIS` view depends only on
  inputs of processes in `(iisRun inp E p).carrier`.
* `Cslib.Distributed.SetAgreement.carrier_iisRun_eq_singleton_of_solo`: a process running first
  alone in every round observes carrier `{p}` and input set `{inp p}`.
* `Cslib.Distributed.SetAgreement.IISProtocol.isCarrierValid_of_isValid`: every globally input-valid
  `IIS` protocol automatically satisfies carrier-input validity.

## References

* [E. Borowsky, E. Gafni, *Generalized FLP Impossibility Result for t-Resilient Asynchronous
  Computations*][BorowskyGafni1993]
* [E. Borowsky, E. Gafni, *A Simple Algorithmically Reasoned Characterization of Wait-Free
  Computations*][BorowskyGafni1997]
* [M. Herlihy, N. Shavit, *The Topological Structure of Asynchronous
  Computability*][HerlihyShavit1999]
-/

public section

namespace Cslib.Distributed.SetAgreement

open Finset

/-! ### Borowsky–Gafni immediate-snapshot characterization -/

section Characterization

variable {V : Type*} [DecidableEq V]

/-- Borowsky–Gafni immediate-snapshot axioms for a set assignment `S : V → Finset V` over active
processes `U : Finset V` ([BorowskyGafni1997], §3.5, conditions 1–3, p. 5): inactive processes
observe `∅`, active snapshots lie in `U`, and active processes satisfy self-inclusion, containment,
and immediacy. -/
structure IsImmediateSnapshotOn (U : Finset V) (S : V → Finset V) : Prop where
  /-- Non-participating processes have empty snapshot. -/
  outside : ∀ p ∉ U, S p = ∅
  /-- Every active process's snapshot is a subset of `U`. -/
  subset : ∀ p ∈ U, S p ⊆ U
  /-- **Self-inclusion:** every active process observes itself (`p ∈ S p`). -/
  self_mem : ∀ p ∈ U, p ∈ S p
  /-- **Containment:** any two active processes' snapshots are comparable under `⊆`. -/
  containment : ∀ p ∈ U, ∀ q ∈ U, S p ⊆ S q ∨ S q ⊆ S p
  /-- **Immediacy:** if `q` observes `p`, then `q` observes everything `p` observed. -/
  immediacy : ∀ p ∈ U, ∀ q ∈ U, p ∈ S q → S p ⊆ S q

/-- Global Borowsky–Gafni immediate-snapshot axioms on all processes `V`
([BorowskyGafni1997], §3.5, conditions 1–3, p. 5). -/
structure IsImmediateSnapshot (S : V → Finset V) : Prop where
  /-- **Self-inclusion:** `∀ p, p ∈ S p`. -/
  self_mem : ∀ p : V, p ∈ S p
  /-- **Containment:** `∀ p q, S p ⊆ S q ∨ S q ⊆ S p`. -/
  containment : ∀ p q : V, S p ⊆ S q ∨ S q ⊆ S p
  /-- **Immediacy:** `∀ p q, p ∈ S q → S p ⊆ S q`. -/
  immediacy : ∀ p q : V, p ∈ S q → S p ⊆ S q

omit [DecidableEq V] in
theorem isImmediateSnapshotOn_univ_iff [Fintype V] {S : V → Finset V} :
    IsImmediateSnapshotOn (univ : Finset V) S ↔ IsImmediateSnapshot S :=
  ⟨fun h => ⟨fun _ => h.self_mem _ (mem_univ _),
      fun _ _ => h.containment _ (mem_univ _) _ (mem_univ _),
      fun _ _ => h.immediacy _ (mem_univ _) _ (mem_univ _)⟩,
    fun h => ⟨fun _ hp => absurd (mem_univ _) hp, fun _ _ => subset_univ _,
      fun _ _ => h.self_mem _, fun _ _ _ _ => h.containment _ _,
      fun _ _ _ _ => h.immediacy _ _⟩⟩

/-- Every one-shot `IS` schedule on `U` satisfies `IsImmediateSnapshotOn U`. -/
theorem ISSchedule.isImmediateSnapshotOn {U : Finset V} (π : ISSchedule U) :
    IsImmediateSnapshotOn U π.snapshot :=
  ⟨fun _ => π.snapshot_of_notMem, fun p _ => π.snapshot_subset p, fun _ => π.self_mem_snapshot,
    fun _ hp _ => π.snapshot_containment hp, fun _ _ _ => π.snapshot_immediacy⟩

/-- Every full-system one-shot `IS` schedule satisfies `IsImmediateSnapshot`. -/
theorem ISSchedule.isImmediateSnapshot [Fintype V] (π : ISSchedule (univ : Finset V)) :
    IsImmediateSnapshot π.snapshot :=
  isImmediateSnapshotOn_univ_iff.mp π.isImmediateSnapshotOn

/-- Minimal block of an immediate-snapshot map `S` on a nonempty active set `U`: the processes in
`U` whose snapshot is contained in every active process's snapshot. -/
private def minBlock (U : Finset V) (S : V → Finset V) : Finset V :=
  U.filter fun p => ∀ q ∈ U, S p ⊆ S q

private theorem minBlock_spec {U : Finset V} (hne : U.Nonempty) {S : V → Finset V}
    (hS : IsImmediateSnapshotOn U S) :
    (minBlock U S).Nonempty ∧ minBlock U S ⊆ U ∧
      (∀ p ∈ minBlock U S, S p = minBlock U S) ∧
      (∀ q ∈ U, minBlock U S ⊆ S q) := by
  obtain ⟨p₀, hp₀U, hcMin⟩ := U.exists_min_image (fun p => #(S p)) hne
  have hp₀_sub : ∀ q ∈ U, S p₀ ⊆ S q := fun q hqU =>
    (hS.containment p₀ hp₀U q hqU).elim id fun h =>
      (eq_of_subset_of_card_le h (hcMin q hqU)).symm.subset
  have hSp : ∀ p ∈ S p₀, S p = S p₀ := fun p hp =>
    (hS.immediacy p (hS.subset p₀ hp₀U hp) p₀ hp₀U hp).antisymm
      (hp₀_sub p (hS.subset p₀ hp₀U hp))
  have hB_eq : minBlock U S = S p₀ :=
    ext fun p => by
      simp only [minBlock, mem_filter]
      exact ⟨fun ⟨hpU, hpMin⟩ => (hpMin p₀ hp₀U).antisymm (hp₀_sub p hpU) ▸ hS.self_mem p hpU,
        fun hp => ⟨hS.subset p₀ hp₀U hp, fun q hqU => hSp p hp ▸ hp₀_sub q hqU⟩⟩
  exact hB_eq.symm ▸ ⟨⟨p₀, hS.self_mem p₀ hp₀U⟩, hS.subset p₀ hp₀U, hSp, hp₀_sub⟩

private theorem isImmediateSnapshotOn_sdiff_minBlock {U : Finset V}
    {S : V → Finset V} (hS : IsImmediateSnapshotOn U S) :
    IsImmediateSnapshotOn (U \ minBlock U S)
      (fun p => if p ∈ U \ minBlock U S then S p \ minBlock U S else ∅) :=
  ⟨fun _ hp => ite_eq_right hp,
    fun p hp => by simpa [hp] using sdiff_subset_sdiff (hS.subset p (sdiff_subset hp)) Subset.rfl,
    fun p hp => by simp [hp, hS.self_mem p (sdiff_subset hp), (mem_sdiff.mp hp).2],
    fun p hp q hq => by
      simpa [hp, hq] using (hS.containment p (sdiff_subset hp) q (sdiff_subset hq)).imp
        (sdiff_subset_sdiff · Subset.rfl) (sdiff_subset_sdiff · Subset.rfl),
    fun p hp q hq hpq => by
      simp only [hp, hq, ↓reduceIte] at hpq ⊢
      exact sdiff_subset_sdiff
        (hS.immediacy p (sdiff_subset hp) q (sdiff_subset hq) (sdiff_subset hpq)) Subset.rfl⟩

/-- Well-founded recursion reconstructing the ordered-partition blocks of `S` on `U`. -/
private def reconstructBlocks (U : Finset V) (S : V → Finset V) : List (Finset V) :=
  if _ : (minBlock U S).Nonempty then
    let B := minBlock U S
    B :: reconstructBlocks (U \ B) (fun p => if p ∈ U \ B then S p \ B else ∅)
  else
    []
termination_by #U
decreasing_by exact card_lt_card (sdiff_lt (filter_subset _ _) ‹(minBlock U S).Nonempty›.ne_empty)

private theorem reconstructBlocks_spec (U : Finset V) (S : V → Finset V)
    (hS : IsImmediateSnapshotOn U S) :
    (∀ B ∈ reconstructBlocks U S, B.Nonempty) ∧
      (reconstructBlocks U S).Pairwise Disjoint ∧
      unionBlocks (reconstructBlocks U S) = U ∧
      blocksSnapshot (reconstructBlocks U S) = S := by
  by_cases hne : U.Nonempty
  · obtain ⟨hBne, hBsub, hBeq, hBmin⟩ := minBlock_spec hne hS
    set B := minBlock U S
    set tail := reconstructBlocks (U \ B) (fun p => if p ∈ U \ B then S p \ B else ∅)
    obtain ⟨hne', hdisj', hu', hsnap'⟩ := reconstructBlocks_spec (U \ B)
      (fun p => if p ∈ U \ B then S p \ B else ∅) (isImmediateSnapshotOn_sdiff_minBlock hS)
    rw [reconstructBlocks, dite_eq_left hBne]
    have hu : unionBlocks (B :: tail) = U := by
      rw [unionBlocks_cons, hu', union_sdiff_of_subset hBsub]
    refine ⟨List.forall_mem_cons.mpr ⟨hBne, hne'⟩, List.pairwise_cons.mpr
      ⟨disjoint_unionBlocks_right.mp (hu'.symm ▸ disjoint_sdiff_self_right), hdisj'⟩,
      hu, funext fun p => ?_⟩
    by_cases hpB : p ∈ B
    · rw [blocksSnapshot_cons_of_mem hpB, hBeq p hpB]
    · by_cases hpU : p ∈ U
      · rw [blocksSnapshot_cons_of_notMem hpB (hu'.symm ▸ mem_sdiff.mpr ⟨hpU, hpB⟩), hsnap']
        simpa [hpU, hpB] using union_sdiff_of_subset (hBmin p hpU)
      · rw [blocksSnapshot_of_notMem (by rwa [hu]), hS.outside p hpU]
  · obtain rfl : U = ∅ := not_nonempty_iff_eq_empty.mp hne
    rw [reconstructBlocks, dite_eq_right (by simp [minBlock])]
    exact ⟨by simp, .nil, rfl, funext fun p => (hS.outside p (notMem_empty p)).symm⟩
termination_by #U
decreasing_by exact card_lt_card (sdiff_lt hBsub hBne.ne_empty)

/-- Reconstruct the one-shot `IS` schedule on `U` corresponding to a set assignment `S` satisfying
`IsImmediateSnapshotOn U S`. -/
def ISSchedule.ofImmediateSnapshotOn {U : Finset V} (S : V → Finset V)
    (hS : IsImmediateSnapshotOn U S) : ISSchedule U where
  blocks := reconstructBlocks U S
  blocks_nonempty := (reconstructBlocks_spec U S hS).1
  blocks_pairwise_disjoint := (reconstructBlocks_spec U S hS).2.1
  union_blocks := (reconstructBlocks_spec U S hS).2.2.1

@[simp]
theorem ISSchedule.snapshot_ofImmediateSnapshotOn {U : Finset V} (S : V → Finset V)
    (hS : IsImmediateSnapshotOn U S) :
    (ISSchedule.ofImmediateSnapshotOn S hS).snapshot = S :=
  (reconstructBlocks_spec U S hS).2.2.2

/-- Two one-shot `IS` schedules on `U` with identical snapshot maps are equal. -/
theorem ISSchedule.snapshot_injective {U : Finset V} :
    Function.Injective (ISSchedule.snapshot (U := U)) := fun π₁ π₂ h => by
  suffices ∀ (bs₁ bs₂ : List (Finset V)),
      (∀ B ∈ bs₁, B.Nonempty) → bs₁.Pairwise Disjoint →
      (∀ B ∈ bs₂, B.Nonempty) → bs₂.Pairwise Disjoint →
      blocksSnapshot bs₁ = blocksSnapshot bs₂ → bs₁ = bs₂ from
    ISSchedule.ext (this _ _ π₁.blocks_nonempty π₁.blocks_pairwise_disjoint
      π₂.blocks_nonempty π₂.blocks_pairwise_disjoint h)
  have hhead {A B : Finset V} {ta tb} (hneA : A.Nonempty)
      (heq : blocksSnapshot (A :: ta) = blocksSnapshot (B :: tb)) : B ⊆ A := by
    obtain ⟨p, hp⟩ := hneA
    have hp' := (blocksSnapshot_cons_of_mem hp).symm.trans (congrFun heq p)
    unfold blocksSnapshot at hp'
    split_ifs at hp' <;> simp_all
  have hsdiff {B : Finset V} {tl} (hd : Disjoint B (unionBlocks tl)) (p : V) :
      blocksSnapshot (B :: tl) p \ B = blocksSnapshot tl p := by
    conv_lhs => unfold blocksSnapshot
    split_ifs with hpB hpU
    · simp [blocksSnapshot_of_notMem (disjoint_left.mp hd hpB)]
    · exact union_sdiff_cancel_left (hd.mono_right (blocksSnapshot_subset_unionBlocks tl p))
    · simp [blocksSnapshot_of_notMem hpU]
  intro bs₁
  induction bs₁ with
  | nil =>
    rintro (_ | ⟨B, tl⟩) _ _ hne₂ _ heq
    · rfl
    · obtain ⟨q, hq⟩ := hne₂ B List.mem_cons_self
      exact absurd (by simpa [blocksSnapshot_cons_of_mem hq] using (congrFun heq q).symm)
        (ne_empty_of_mem hq)
  | cons B₁ tl₁ ih =>
    rintro (_ | ⟨B₂, tl₂⟩) hne₁ hd₁ hne₂ hd₂ heq
    · obtain ⟨q, hq⟩ := hne₁ B₁ List.mem_cons_self
      exact absurd (by simpa [blocksSnapshot_cons_of_mem hq] using congrFun heq q)
        (ne_empty_of_mem hq)
    · have hB : B₁ = B₂ := (hhead (hne₂ B₂ List.mem_cons_self) heq.symm).antisymm
        (hhead (hne₁ B₁ List.mem_cons_self) heq)
      subst hB
      refine congrArg (B₁ :: ·) (ih tl₂
        (fun _ h => hne₁ _ (List.mem_cons_of_mem _ h)) (List.pairwise_cons.mp hd₁).2
        (fun _ h => hne₂ _ (List.mem_cons_of_mem _ h)) (List.pairwise_cons.mp hd₂).2
        (funext fun p => ?_))
      rw [← hsdiff (disjoint_unionBlocks_right.mpr (List.pairwise_cons.mp hd₁).1) p,
        ← hsdiff (disjoint_unionBlocks_right.mpr (List.pairwise_cons.mp hd₂).1) p, heq]

@[simp]
theorem ISSchedule.ofImmediateSnapshotOn_snapshot {U : Finset V} (π : ISSchedule U) :
    ISSchedule.ofImmediateSnapshotOn π.snapshot π.isImmediateSnapshotOn = π :=
  ISSchedule.snapshot_injective (ISSchedule.snapshot_ofImmediateSnapshotOn _ _)

/-- One-shot immediate-snapshot characterization step for #7504 (after
[Borowsky and Gafni, §3.5, conditions 1–3, p. 5][BorowskyGafni1997]): ordered partitions of `U`
into nonempty disjoint blocks correspond bijectively to set assignments satisfying
`IsImmediateSnapshotOn U`. -/
@[expose]
def ISSchedule.equivImmediateSnapshotOn (U : Finset V) :
    ISSchedule U ≃ {S : V → Finset V // IsImmediateSnapshotOn U S} where
  toFun π := ⟨π.snapshot, π.isImmediateSnapshotOn⟩
  invFun S := ISSchedule.ofImmediateSnapshotOn S.val S.property
  left_inv := ISSchedule.ofImmediateSnapshotOn_snapshot
  right_inv S := Subtype.ext (ISSchedule.snapshot_ofImmediateSnapshotOn S.val S.property)

@[simp]
theorem ISSchedule.equivImmediateSnapshotOn_apply {U : Finset V} (π : ISSchedule U) :
    (ISSchedule.equivImmediateSnapshotOn U π).val = π.snapshot := rfl

@[simp]
theorem ISSchedule.equivImmediateSnapshotOn_symm_apply {U : Finset V}
    (S : {S : V → Finset V // IsImmediateSnapshotOn U S}) :
    (ISSchedule.equivImmediateSnapshotOn U).symm S =
      ISSchedule.ofImmediateSnapshotOn S.val S.property := rfl

/-- One-shot immediate-snapshot characterization step for #7504 (after
[Borowsky and Gafni, §3.5, conditions 1–3, p. 5][BorowskyGafni1997]): full-system ordered
partitions correspond bijectively to set assignments satisfying self-inclusion, containment, and
immediacy. -/
@[expose]
def ISSchedule.equivImmediateSnapshot [Fintype V] :
    ISSchedule (univ : Finset V) ≃ {S : V → Finset V // IsImmediateSnapshot S} :=
  (ISSchedule.equivImmediateSnapshotOn (univ : Finset V)).trans
    (Equiv.subtypeEquivRight fun _ => isImmediateSnapshotOn_univ_iff)

@[simp]
theorem ISSchedule.equivImmediateSnapshot_apply [Fintype V]
    (π : ISSchedule (univ : Finset V)) :
    (ISSchedule.equivImmediateSnapshot π).val = π.snapshot := rfl

@[simp]
theorem ISSchedule.snapshot_equivImmediateSnapshot_symm [Fintype V]
    (S : {S : V → Finset V // IsImmediateSnapshot S}) :
    (ISSchedule.equivImmediateSnapshot.symm S).snapshot = S.val :=
  ISSchedule.snapshot_ofImmediateSnapshotOn S.val (isImmediateSnapshotOn_univ_iff.mpr S.property)

/-- One-shot immediate-snapshot unique-schedule characterization step for #7504 (after
[Borowsky and Gafni, §3.5, conditions 1–3, p. 5][BorowskyGafni1997]): a map `S : V → Finset V`
satisfies self-inclusion, containment, and immediacy if and only if there exists a unique one-shot
`IS` schedule `π` on `V` with `π.snapshot = S`. -/
theorem isImmediateSnapshot_iff_existsUnique_schedule [Fintype V] (S : V → Finset V) :
    IsImmediateSnapshot S ↔ ∃! π : ISSchedule (univ : Finset V), π.snapshot = S :=
  ⟨fun hS => ⟨ISSchedule.equivImmediateSnapshot.symm ⟨S, hS⟩,
      ISSchedule.snapshot_equivImmediateSnapshot_symm ⟨S, hS⟩,
      fun _ hπ => ISSchedule.snapshot_injective
        (hπ.trans (ISSchedule.snapshot_equivImmediateSnapshot_symm ⟨S, hS⟩).symm)⟩,
    fun ⟨π, hπ, _⟩ => hπ ▸ π.isImmediateSnapshot⟩

end Characterization

/-! ### `R`-round Iterated Immediate Snapshot (`IIS`) full-information views -/

section IISViews

/-- Initial (`0`-round) `IIS` view of a process: its identity `proc` paired with its initial input
`input` ([BorowskyGafni1997], §3.5, p. 5). -/
@[ext]
structure InitView (V Input : Type*) where
  /-- Participating process identity. -/
  proc : V
  /-- Initial input value of `proc`. -/
  input : Input
  deriving @[expose] DecidableEq

/-- Single-step (`(r + 1)`-round) `IIS` view of a process: its identity `proc` paired with the
`Finset` of round-`r` views observed in round `r + 1` ([BorowskyGafni1997], §3.5, p. 5). -/
@[ext]
structure StepView (V View : Type*) where
  /-- Participating process identity. -/
  proc : V
  /-- Immediate snapshot of prior-round views observed by `proc`. -/
  seen : Finset View
  deriving @[expose] DecidableEq

/-- Full-information `IIS` local view after `R` rounds over processes `V` and inputs `Input`. -/
@[expose]
def IISView (V Input : Type*) : ℕ → Type _
  | 0 => InitView V Input
  | r + 1 => StepView V (IISView V Input r)

/-- Explicit decidable equality on `IISView V Input R`. -/
@[expose]
def decEqIISView {V Input : Type*} [DecidableEq V] [DecidableEq Input] :
    (R : ℕ) → DecidableEq (IISView V Input R)
  | 0 => inferInstanceAs (DecidableEq (InitView V Input))
  | R + 1 =>
    letI : DecidableEq (IISView V Input R) := decEqIISView R
    inferInstanceAs (DecidableEq (StepView V (IISView V Input R)))

instance instDecidableEqIISView {V Input : Type*} [DecidableEq V] [DecidableEq Input]
    {R : ℕ} : DecidableEq (IISView V Input R) :=
  decEqIISView R

/-- Owner process identity of an `R`-round `IIS` view. -/
@[expose]
def IISView.proc {V Input : Type*} : {R : ℕ} → IISView V Input R → V
  | 0 => InitView.proc
  | _ + 1 => StepView.proc

/-- Participating process carrier of an `R`-round `IIS` view: all processes whose initial inputs
causally contributed to the view. -/
@[expose]
def IISView.carrier {V Input : Type*} [DecidableEq V] :
    {R : ℕ} → IISView V Input R → Finset V
  | 0 => fun v => {InitView.proc v}
  | R + 1 =>
    let prev := IISView.carrier (R := R)
    fun v => insert (StepView.proc v) ((StepView.seen v).biUnion prev)

/-- Set of initial input values causally observed in an `R`-round `IIS` view. -/
@[expose]
def IISView.carrierInputs {V Input : Type*} [DecidableEq Input] :
    {R : ℕ} → IISView V Input R → Finset Input
  | 0 => fun v => {InitView.input v}
  | R + 1 =>
    let prev := IISView.carrierInputs (R := R)
    fun v => (StepView.seen v).biUnion prev

theorem IISView.proc_mem_carrier {V Input : Type*} [DecidableEq V] {R : ℕ}
    (v : IISView V Input R) : v.proc ∈ v.carrier := by
  cases R <;> simp [IISView.proc, IISView.carrier]

theorem IISView.carrier_nonempty {V Input : Type*} [DecidableEq V] {R : ℕ}
    (v : IISView V Input R) : v.carrier.Nonempty :=
  ⟨v.proc, v.proc_mem_carrier⟩

/-- Execute `R` rounds of the full-information Iterated Immediate Snapshot (`IIS`) protocol on
active process set `U : Finset V` from input assignment `inp : V → Input` along schedule sequence
`E : Fin R → ISSchedule U` ([BorowskyGafni1997], §3.5, p. 5). -/
@[expose]
def iisRun {V Input : Type*} [DecidableEq V] [DecidableEq Input] {U : Finset V}
    (inp : V → Input) : {R : ℕ} → (Fin R → ISSchedule U) → V → IISView V Input R
  | 0, _, p => ⟨p, inp p⟩
  | R + 1, E, p => ⟨p, ((E (Fin.last R)).snapshot p).image (iisRun inp (Fin.init E))⟩

@[simp]
theorem iisRun_zero {V Input : Type*} [DecidableEq V] [DecidableEq Input] {U : Finset V}
    (inp : V → Input) (E : Fin 0 → ISSchedule U) (p : V) :
    iisRun inp E p = (⟨p, inp p⟩ : InitView V Input) := rfl

theorem iisRun_succ {V Input : Type*} [DecidableEq V] [DecidableEq Input] {U : Finset V}
    (inp : V → Input) {R : ℕ} (E : Fin (R + 1) → ISSchedule U) (p : V) :
    iisRun inp E p =
      (⟨p, ((E (Fin.last R)).snapshot p).image (iisRun inp (Fin.init E))⟩ :
        StepView V (IISView V Input R)) := rfl

@[simp]
theorem iisRun_proc {V Input : Type*} [DecidableEq V] [DecidableEq Input] {U : Finset V}
    (inp : V → Input) {R : ℕ} (E : Fin R → ISSchedule U) (p : V) :
    (iisRun inp E p).proc = p := by
  cases R <;> rfl

theorem self_mem_carrier_iisRun {V Input : Type*} [DecidableEq V] [DecidableEq Input]
    {U : Finset V} (inp : V → Input) {R : ℕ} (E : Fin R → ISSchedule U) (p : V) :
    p ∈ (iisRun inp E p).carrier := by
  simpa using (iisRun inp E p).proc_mem_carrier

private theorem carrier_iisRun_succ {V Input : Type*} [DecidableEq V] [DecidableEq Input]
    {U : Finset V} (inp : V → Input) {R : ℕ} (E : Fin (R + 1) → ISSchedule U) (p : V) :
    (iisRun inp E p).carrier = insert p
      (((E (Fin.last R)).snapshot p).biUnion fun q => (iisRun inp (Fin.init E) q).carrier) :=
  congrArg (insert p) (image_biUnion ..)

theorem carrier_iisRun_subset {V Input : Type*} [DecidableEq V] [DecidableEq Input]
    {U : Finset V} (inp : V → Input) {R : ℕ} (E : Fin R → ISSchedule U) {p : V} (hp : p ∈ U) :
    (iisRun inp E p).carrier ⊆ U := by
  induction R generalizing p with
  | zero => exact singleton_subset_iff.mpr hp
  | succ R ih =>
    rw [carrier_iisRun_succ]
    exact insert_subset hp (biUnion_subset.mpr fun _ hq => ih _ ((E _).snapshot_subset p hq))

theorem carrierInputs_iisRun {V Input : Type*} [DecidableEq V] [DecidableEq Input]
    {U : Finset V} (inp : V → Input) {R : ℕ} (E : Fin R → ISSchedule U) {p : V} (hp : p ∈ U) :
    (iisRun inp E p).carrierInputs = (iisRun inp E p).carrier.image inp := by
  induction R generalizing p with
  | zero => simp [IISView.carrierInputs, IISView.carrier]
  | succ R ih =>
    rw [carrier_iisRun_succ, insert_eq_of_mem (mem_biUnion.mpr
      ⟨p, (E _).self_mem_snapshot hp, self_mem_carrier_iisRun _ _ _⟩), biUnion_image]
    exact (image_biUnion ..).trans (biUnion_congr rfl fun _ hq => ih _ ((E _).snapshot_subset p hq))

/-- View locality of `R`-round `IIS` runs: process `p`'s view depends only on the initial inputs of
processes in `(iisRun inp₁ E p).carrier`. -/
theorem iisRun_congr_carrier {V Input : Type*} [DecidableEq V] [DecidableEq Input]
    {U : Finset V} {inp₁ inp₂ : V → Input} {R : ℕ} (E : Fin R → ISSchedule U) (p : V)
    (heq : ∀ q ∈ (iisRun inp₁ E p).carrier, inp₁ q = inp₂ q) :
    iisRun inp₁ E p = iisRun inp₂ E p := by
  induction R generalizing p with
  | zero => exact congrArg (InitView.mk p) (heq p (mem_singleton_self p))
  | succ R ih =>
    rw [iisRun_succ, iisRun_succ]
    exact congrArg (StepView.mk p) (image_congr fun q hq => ih _ q fun r hr =>
      heq r (carrier_iisRun_succ inp₁ E p ▸ mem_insert_of_mem (mem_biUnion.mpr ⟨q, hq, hr⟩)))

/-- Solo-execution carrier property: if process `p` runs first alone (`{p} :: tail`) in every round
of `E`, then `(iisRun inp E p).carrier = {p}`. -/
theorem carrier_iisRun_eq_singleton_of_solo {V Input : Type*} [DecidableEq V] [DecidableEq Input]
    {U : Finset V} (inp : V → Input) {R : ℕ} (E : Fin R → ISSchedule U) {p : V}
    (hsolo : ∀ r : Fin R, ∃ tail, (E r).blocks = {p} :: tail) :
    (iisRun inp E p).carrier = {p} := by
  induction R with
  | zero => rfl
  | succ R ih =>
    obtain ⟨_, hlast⟩ := hsolo (Fin.last R)
    rw [carrier_iisRun_succ, ISSchedule.snapshot, hlast,
      blocksSnapshot_cons_of_mem (mem_singleton_self p), singleton_biUnion,
      ih (Fin.init E) fun r => hsolo r.castSucc, insert_eq_of_mem (mem_singleton_self p)]

theorem iisRun_extendToUniv_of_mem {V Input : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Input] {U : Finset V} (inp : V → Input) {R : ℕ}
    (E : Fin R → ISSchedule U) {p : V} (hp : p ∈ U) :
    iisRun inp (fun r => (E r).extendToUniv) p = iisRun inp E p := by
  induction R generalizing p with
  | zero => rfl
  | succ R ih =>
    rw [iisRun_succ, iisRun_succ, ISSchedule.snapshot_extendToUniv_of_mem _ hp]
    exact congrArg (StepView.mk p) (image_congr fun _ hq => ih _ ((E _).snapshot_subset p hq))

/-! ### `IIS` decision protocols and carrier-input validity -/

/-- An `R`-round deterministic decision protocol in the Iterated Immediate Snapshot (`IIS`) model:
each process `p : V` maps its `R`-round `IIS` view to an output decision in `Val`. -/
structure IISProtocol (V Val : Type*) (R : ℕ) where
  /-- Per-process decision rule applied after `R` rounds of `IIS`. -/
  decide : V → IISView V Val R → Val

/-- Global input validity of an `R`-round `IIS` protocol: in every full-system execution, every
decided value is the initial input of some process in `V`. -/
@[expose]
def IISProtocol.IsValid {V Val : Type*} [Fintype V] [DecidableEq V] [DecidableEq Val] {R : ℕ}
    (P : IISProtocol V Val R) : Prop :=
  ∀ (inp : V → Val) (E : Fin R → ISSchedule (univ : Finset V)) (p : V),
    P.decide p (iisRun inp E p) ∈ (univ : Finset V).image inp

/-- Carrier-input validity of an `R`-round `IIS` protocol: in every full-system execution, every
process `p` decides an input belonging to a process in `(iisRun inp E p).carrier` (equivalently, in
`(iisRun inp E p).carrierInputs`). -/
@[expose]
def IISProtocol.IsCarrierValid {V Val : Type*} [Fintype V] [DecidableEq V] [DecidableEq Val]
    {R : ℕ} (P : IISProtocol V Val R) : Prop :=
  ∀ (inp : V → Val) (E : Fin R → ISSchedule (univ : Finset V)) (p : V),
    P.decide p (iisRun inp E p) ∈ (iisRun inp E p).carrier.image inp

/-- Iterated immediate snapshot (`IIS`) carrier-validity step for #7504 (after the input-simplex
extension argument of [Herlihy and Shavit, Proof of Theorem 3.3, p. 881][HerlihyShavit1999]):
because `iisRun inp E p` depends only on `inp` restricted to `C = (iisRun inp E p).carrier`,
replacing all inputs outside `C` with `inp p` leaves `p`'s `R`-round view unchanged while
restricting all global inputs to `C.image inp`. -/
theorem IISProtocol.isCarrierValid_of_isValid {V Val : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq Val] {R : ℕ} {P : IISProtocol V Val R} (hval : P.IsValid) :
    P.IsCarrierValid := fun inp E p => by
  let inp' q := inp (if q ∈ (iisRun inp E p).carrier then q else p)
  have hview : iisRun inp E p = iisRun inp' E p :=
    iisRun_congr_carrier E p fun _ hq => congrArg inp (ite_eq_left hq).symm
  obtain ⟨q, -, hdec⟩ := mem_image.mp (hval inp' E p)
  rw [← hview] at hdec
  exact hdec ▸ mem_image_of_mem inp
    (by split_ifs with hq <;> first | exact hq | exact self_mem_carrier_iisRun inp E p)

end IISViews

end Cslib.Distributed.SetAgreement
