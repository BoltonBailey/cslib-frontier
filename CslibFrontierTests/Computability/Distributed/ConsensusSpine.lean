/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.Consensus.Basic

/-! Kernel-checked witnesses for the Layer-A consensus spine
(`CslibFrontier.Computability.Distributed.Consensus.Basic`, checked as a `module` client with
ordinary imports):
1. `Fin 4, f = 1` threshold Byzantine QC honest overlap, lock transfer, and equivocation
   accountability (`≥ 2` provably equivocating validators on a same-tag fork);
2. `Fin 3, f = 1` split-brain counterexample witnessing sharpness of `3 * f < |P|`;
3. Concrete counter/register `SMRSpec` execution, prefix-compatibility safety, and single-slot to
   multi-slot SMR lifting;
4. `MaxDelayBounded` / `ActualDelayBounded` / `OptimisticallyResponsive` non-vacuity and separation
   witnesses, together with the `PartialSynchrony.IsGST` round-model bridge. -/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.Consensus

open Cslib.Distributed Cslib.Distributed.Consensus
open scoped Cslib.Distributed.Consensus Cslib.Distributed.Consensus.SMRSpec

/-! ### 1. `Fin 4, f = 1`: honest overlap, equivocation accountability, and lock transfer -/

/-- Two `3`-voter Byzantine QCs on `Fin 4` for the same tag `0` and conflicting values
`false ≠ true`, sharing `{1, 2}` (`card = 2 ≥ f + 1`). -/
def fin4ForkQC1 : QuorumCert (Fin 4) ℕ Bool := ⟨0, false, {0, 1, 2}⟩

/-- Conflicting second QC on `Fin 4` sharing `{1, 2}` with `fin4ForkQC1`. -/
def fin4ForkQC2 : QuorumCert (Fin 4) ℕ Bool := ⟨0, true, {1, 2, 3}⟩

/-- Authenticated voting relation witnessing the `Fin 4` fork where validators `1` and `2`
equivocate on tag `0`. -/
def fin4ForkVoted (p : Fin 4) (t : ℕ) (b : Bool) : Prop :=
  t = 0 ∧ ((p ∈ ({0, 1, 2} : Finset (Fin 4)) ∧ b = false) ∨
    (p ∈ ({1, 2, 3} : Finset (Fin 4)) ∧ b = true))

/-- On `Fin 4` with `f = 1`, `fin4ForkQC1` and `fin4ForkQC2` are valid threshold Byzantine QCs
whose intersection has cardinality `2 ≥ 2 = f + 1`, and `quorumCert_fork_equivocators_card_ge`
certifies that both `1` and `2` provably equivocated on tag `0`. -/
theorem fin4_byzQuorum_overlap_and_accountability :
    fin4ForkQC1.IsByzQuorum 1 ∧
      fin4ForkQC2.IsByzQuorum 1 ∧
      (∃ p ∈ fin4ForkQC1.voters ∩ fin4ForkQC2.voters, p ∉ ({1} : Finset (Fin 4))) ∧
      2 ≤ (fin4ForkQC1.voters ∩ fin4ForkQC2.voters).card ∧
      EquivocatedAt fin4ForkVoted 1 0 ∧
      EquivocatedAt fin4ForkVoted 2 0 := by
  have h1 : fin4ForkQC1.IsByzQuorum 1 := by decide
  have h2 : fin4ForkQC2.IsByzQuorum 1 := by decide
  have hb1 : fin4ForkQC1.BackedBy ∅ fin4ForkVoted := fun p hp _ => ⟨rfl, Or.inl ⟨hp, rfl⟩⟩
  have hb2 : fin4ForkQC2.BackedBy ∅ fin4ForkVoted := fun p hp _ => ⟨rfl, Or.inr ⟨hp, rfl⟩⟩
  have hover := quorumCert_inter_honest (F := ({1} : Finset (Fin 4))) (by decide) h1 h2
  obtain ⟨hcard, hequiv⟩ :=
    quorumCert_fork_equivocators_card_ge h1 h2 hb1 hb2 rfl (by decide)
  exact ⟨h1, h2, hover, hcard, hequiv 1 (by decide), hequiv 2 (by decide)⟩

/-- On `Fin 4` with `f = 1` and Byzantine `F = {3}`, a lock held by honest voters `{0, 1}` of a
view-`2` QC transfers across any `3`-voter quorum `{1, 2, 3}` via `quorumExtends_of_byzQuorum_lock`.
-/
theorem fin4_lock_transfer_witness :
    let qc₀ : QuorumCert (Fin 4) ℕ Bool := ⟨2, true, {0, 1, 3}⟩
    let locked : Fin 4 → Option (QuorumCert (Fin 4) ℕ Bool) := fun p =>
      if p = 0 ∨ p = 1 then some qc₀ else none
    QuorumExtends locked ({1, 2, 3} : Finset (Fin 4)) 2 true := by
  intro qc₀ locked
  refine quorumExtends_of_byzQuorum_lock (F := ({3} : Finset (Fin 4))) (f := 1) (by decide)
    (by decide : qc₀.IsByzQuorum 1) (by decide) ?_ ?_
  · intro p hp
    have hp01 : p = 0 ∨ p = 1 := by
      revert p hp
      decide
    exact ⟨qc₀, by simp only [locked, hp01, ↓reduceIte], le_rfl⟩
  · intro q _ qc hq _
    simp only [locked] at hq
    split_ifs at hq with h01
    exact congrArg QuorumCert.val (Option.some.inj hq).symm

/-! ### 2. `Fin 3, f = 1`: split-brain counterexample (`|P| = 3 * f`) -/

/-- Direct concrete witness on `Fin 3` (`f = 1`, `|P| = 3 * f`): two `2`-voter QCs for `false`
and `true` intersect only at Byzantine `2`, and neither satisfies `IsByzQuorum 1`. -/
example :
    let qc₁ : QuorumCert (Fin 3) Unit Bool := ⟨(), false, {0, 2}⟩
    let qc₂ : QuorumCert (Fin 3) Unit Bool := ⟨(), true, {1, 2}⟩
    qc₁.ValidFor (ByzantineQuorum.thresholdQuorums (Fin 3) 2) ∧
      qc₂.ValidFor (ByzantineQuorum.thresholdQuorums (Fin 3) 2) ∧
      ¬ qc₁.IsByzQuorum 1 ∧
      qc₁.val ≠ qc₂.val ∧
      qc₁.voters ∩ qc₂.voters = {2} ∧
      (qc₁.voters ∩ qc₂.voters).card = 1 := by
  decide

/-! ### 3. Concrete SMR counter/register execution and prefix safety -/

/-- Commands for a concrete replicated counter/register state machine. -/
inductive CounterCmd where
  /-- Increment the counter by `n` and return the new value. -/
  | add (n : ℕ)
  /-- Overwrite the counter with `v` and return the previous value. -/
  | write (v : ℕ)
  deriving DecidableEq

/-- Deterministic counter/register `SMRSpec` starting at `0`. -/
def counterSMR : SMRSpec ℕ CounterCmd ℕ where
  init := 0
  step s
    | .add n => (s + n, s + n)
    | .write v => (v, s)

/-- Concrete `decide`-checked execution of `counterSMR` verifying both final state and outputs,
and verifying prefix-compatibility safety between a 2-command log and a 4-command extension. -/
example :
    let l₁ : List CounterCmd := [.add 3, .add 5]
    let l₂ : List CounterCmd := [.add 3, .add 5, .write 10, .add 2]
    counterSMR.execLog l₁ = 8 ∧
      counterSMR.execOutputs l₁ = [3, 8] ∧
      counterSMR.execLog l₂ = 12 ∧
      counterSMR.execOutputs l₂ = [3, 8, 8, 12] ∧
      counterSMR.execLog l₁ = counterSMR.execLog (l₂.take l₁.length) ∧
      counterSMR.execOutputs l₁ = counterSMR.execOutputs (l₂.take l₁.length) := by
  decide

/-- Concrete single-slot decision map on `Fin 3` lifting to multi-slot `SMRLogAgreement`,
non-trivial `SMRValidity` (against `{.add 3, .add 5, .write 1}`), and `counterSMR` state-machine
safety via `smrLogAgreement_of_singleSlotConsensus`, `smrValidity_of_singleSlotConsensus`, and
`smr_stateMachineSafety`. -/
theorem concrete_singleSlot_to_smr_witness :
    let decided : ℕ → Fin 3 → ℕ → Option CounterCmd := fun t _ s =>
      if s < t then
        match s with
        | 0 => some (.add 3)
        | 1 => some (.add 5)
        | _ => some (.write 1)
      else none
    let log : ℕ → Fin 3 → List CounterCmd := fun t p =>
      (contiguousPrefix (decided t p) t).getD []
    let proposed : Set CounterCmd := {.add 3, .add 5, .write 1}
    SMRLogAgreement (∅ : Finset (Fin 3)) log ∧
      SMRValidity (∅ : Finset (Fin 3)) proposed log ∧
      counterSMR.execLog (log 2 0) = counterSMR.execLog ((log 4 1).take (log 2 0).length) ∧
      counterSMR.execOutputs (log 2 0) =
        counterSMR.execOutputs ((log 4 1).take (log 2 0).length) := by
  intro decided log proposed
  have hlog_eq : ∀ t p, ∃ l, contiguousPrefix (decided t p) t = some l ∧ log t p = l := by
    intro t p
    have hsome : (contiguousPrefix (decided t p) t).isSome = true := by
      rw [isSome_contiguousPrefix_iff]
      intro i hi
      simp only [decided, hi, ↓reduceIte]
      split <;> rfl
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨l, hl, by simp only [log, hl, Option.getD_some]⟩
  have hmat : CommittedLogOfSlots decided log := by
    intro t p i hi
    obtain ⟨l, hl, hEq⟩ := hlog_eq t p
    revert hi
    rw [hEq]
    exact (contiguousPrefix_spec hl).2 i
  have hag : ∀ s t₁ t₂, ∀ p₁ ∉ (∅ : Finset (Fin 3)), ∀ p₂ ∉ (∅ : Finset (Fin 3)),
      ∀ c₁ c₂, decided t₁ p₁ s = some c₁ → decided t₂ p₂ s = some c₂ → c₁ = c₂ := by
    intro s t₁ t₂ _ _ _ _ c₁ c₂ h₁ h₂
    simp only [decided] at h₁ h₂
    split_ifs at h₁ with hs₁
    split_ifs at h₂ with hs₂
    exact Option.some.inj (h₁.symm.trans h₂)
  have hval_slots : ∀ s t, ∀ p ∉ (∅ : Finset (Fin 3)), ∀ c,
      decided t p s = some c → c ∈ proposed := by
    intro s t _ _ c hc
    simp only [decided] at hc
    split_ifs at hc with hs
    match s with
    | 0 =>
      cases hc
      exact Set.mem_insert _ _
    | 1 =>
      cases hc
      exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    | _ + 2 =>
      cases hc
      exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  have hlogAg := smrLogAgreement_of_singleSlotConsensus hmat hag
  have hsmrVal := smrValidity_of_singleSlotConsensus hmat hval_slots
  have hlen : (log 2 0).length ≤ (log 4 1).length := by
    obtain ⟨l₁, hl₁, hEq₁⟩ := hlog_eq 2 0
    obtain ⟨l₂, hl₂, hEq₂⟩ := hlog_eq 4 1
    rw [hEq₁, hEq₂, (contiguousPrefix_spec hl₁).1, (contiguousPrefix_spec hl₂).1]
    omega
  obtain ⟨hst, hout⟩ := smr_stateMachineSafety counterSMR hlogAg
    (Finset.notMem_empty 0) (Finset.notMem_empty 1) hlen
  exact ⟨hlogAg, hsmrVal, hst, hout⟩

/-! ### 4. `MaxDelayBounded`, `IsGST` bridge, and `OptimisticallyResponsive` witnesses -/

/-- Round-model schedule on `Fin 4` dropping rounds `< 5` and delivering all honest pairs from
`gst = 5` onward. -/
def fin4Schedule (r : ℕ) (j i : Fin 4) : Bool :=
  decide (5 ≤ r ∧ j ≠ 3 ∧ i ≠ 3)

/-- `fin4Schedule` satisfies `PartialSynchrony.IsGST` at `gst = 5` for `F = {3}`, hence its
post-`GST` timed trace satisfies `MaxDelayBounded {3} 5 1` via
`isGST_iff_maxDelayBounded_roundModelTrace`. -/
theorem fin4Schedule_maxDelayBounded :
    MaxDelayBounded ({3} : Finset (Fin 4)) 5 1 ((roundModelTrace fin4Schedule).since 5) := by
  rw [← isGST_iff_maxDelayBounded_roundModelTrace]
  intro r hr j hj i hi
  simp only [fin4Schedule, decide_eq_true_eq]
  exact ⟨hr, Finset.notMem_singleton.mp hj, Finset.notMem_singleton.mp hi⟩

/-- Synthetic 3-phase event-driven trace where each honest message sent at time `t` is delivered
at `max t gst + δ`, certifying non-vacuity of `ActualDelayBounded` and `OptimisticallyResponsive`.
-/
def syntheticDelayTrace (gst δ : ℕ) : TimedTrace (Fin 4) ℕ where
  occurs
    | ⟨t, .send env⟩ => env.body = t
    | ⟨t, .deliver env⟩ => t = max env.body gst + δ
    | ⟨_, .localStep _⟩ => False

private lemma syntheticDelayTrace_actualDelayBounded (F : Finset (Fin 4)) {gst δ Δ : ℕ}
    (hδΔ : δ ≤ Δ) : ActualDelayBounded F gst δ Δ (syntheticDelayTrace gst δ) := by
  refine ⟨hδΔ, fun t env _ _ hsent => ?_⟩
  have hbody : env.body = t := hsent
  refine ⟨max t gst + δ, (le_max_left t gst).trans (Nat.le_add_right _ δ), le_rfl, ?_⟩
  simp only [TimedTrace.DeliveredAt, syntheticDelayTrace, hbody]

open scoped Classical in
/-- Non-vacuity witness for `OptimisticallyResponsive`: a 3-phase event-driven protocol whose
commit latency equals `3 * δ + 1` on any `δ`-delay trace is optimistically responsive (`c = 3`,
`d = 1`), independent of `Δ` and accommodating positive local overhead even at `δ = 0`. -/
theorem eventDriven_optimisticallyResponsive_witness :
    let Optimistic : ℕ → ℕ → TimedTrace (Fin 4) ℕ → Prop :=
      fun _ gst tr => ∃ δ, tr = syntheticDelayTrace gst δ
    let latency : ℕ → ℕ → TimedTrace (Fin 4) ℕ → ℕ := fun _ gst tr =>
      if h : ∃ δ, tr = syntheticDelayTrace gst δ then 3 * Classical.choose h + 1 else 0
    OptimisticallyResponsive ({3} : Finset (Fin 4)) Optimistic latency := by
  intro Optimistic latency
  refine ⟨3, 1, fun Δ gst δ tr hact hopt => ?_⟩
  change ∃ δ', tr = syntheticDelayTrace gst δ' at hopt
  simp only [latency, hopt, ↓reduceDIte]
  have htr_eq : tr = syntheticDelayTrace gst (Classical.choose hopt) := Classical.choose_spec hopt
  have hsent : tr.SentAt gst ⟨0, 1, gst⟩ := by
    rw [htr_eq]
    rfl
  have h0 : (0 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
  have h1 : (1 : Fin 4) ∉ ({3} : Finset (Fin 4)) := by decide
  obtain ⟨t', _, hle, hdel⟩ := hact.2 gst ⟨0, 1, gst⟩ h0 h1 hsent
  rw [htr_eq] at hdel
  have hdel_eq : t' = max gst gst + Classical.choose hopt := hdel
  have hch_le : Classical.choose hopt ≤ δ := by
    rw [max_self] at hdel_eq hle
    omega
  omega

/-- Non-triviality witness for `OptimisticallyResponsive`: a `Δ`-paced timeout protocol whose
latency is `Δ` fails `OptimisticallyResponsive` via
`not_optimisticallyResponsive_of_delta_lowerBound`. -/
theorem deltaPaced_not_optimisticallyResponsive_witness :
    ¬ OptimisticallyResponsive ({3} : Finset (Fin 4))
      (fun _ gst tr => tr = syntheticDelayTrace gst 1)
      (fun Δ _ _ => Δ) :=
  not_optimisticallyResponsive_of_delta_lowerBound fun _ hΔ =>
    ⟨0, syntheticDelayTrace 0 1, syntheticDelayTrace_actualDelayBounded {3} hΔ, rfl, le_rfl⟩

/-- Non-vacuity witness for `AsyncSMRProtocol.SolvesSMR` on `Unit` (`|P| = 1`). -/
example : (singleReplicaSMR Unit Bool).SolvesSMR 1 :=
  solvesSMR_singleReplica 1

/-- Scoped `grind` automation smoke test exercising `IsByzQuorum` cardinality/overlap patterns and
`SMRSpec.execOutputs` length equations via `open scoped`. -/
example {P Tag Val : Type*} [Fintype P] [DecidableEq P] {f : ℕ}
    {qc₁ qc₂ : QuorumCert P Tag Val} (h₁ : qc₁.IsByzQuorum f) (h₂ : qc₂.IsByzQuorum f)
    (l₁ l₂ : List CounterCmd) :
    2 * f + 1 ≤ qc₁.voters.card ∧ f + 1 ≤ (qc₁.voters ∩ qc₂.voters).card ∧
      (counterSMR.execOutputs (l₁ ++ l₂)).length = l₁.length + l₂.length := by
  grind

end CslibFrontierTests.Distributed.Consensus
