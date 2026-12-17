/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.FailureDetectors.Hierarchy
import CslibFrontier.Tactic.FinsetCard

/-!
# Asynchronous-Round Failure-Detector Consensus Model

Defines the deterministic asynchronous-round failure-detector protocol interface
(`FDAsyncRoundProtocol`), admissible network schedules (`AdmissibleFDNetwork`), the `t`-resilient
consensus specification (`FDAsyncRoundProtocol.SolvesFDAsyncRoundConsensus`), and the trivial
subsingleton base-case protocol (`ownInputFDProtocol`) after
[Chandra and Toueg, §§2.5, 5, 6.2][ChandraToueg1996] (part of #7503).

The processes share a global subround clock. Every nonsuspected sender must deliver to each
correct recipient by that tick. In particular, without crashes or suspicions every recipient
gets every message. The model omits independent local round completions and late deliveries.
For the event-driven objective see #7503.

## Main definitions

* `Cslib.Distributed.FailureDetectors.FDAsyncRoundProtocol`: deterministic asynchronous-round
  consensus protocol querying a failure detector history `H`.
* `Cslib.Distributed.FailureDetectors.AdmissibleFDNetwork`: asynchronous network admissibility
  (`StrictMono tick`, `wait_or_suspect`, and `quorum_delivery`).
* `Cslib.Distributed.FailureDetectors.FDAsyncRoundProtocol.incoming`,
  `Cslib.Distributed.FailureDetectors.FDAsyncRoundProtocol.state`,
  `Cslib.Distributed.FailureDetectors.FDAsyncRoundProtocol.decision`: execution semantics.
* `Cslib.Distributed.FailureDetectors.FDAsyncRoundProtocol.SolvesFDAsyncRoundConsensus`:
  `t`-crash-tolerant consensus specification parameterized by a detector class predicate.
* `Cslib.Distributed.FailureDetectors.ownInputFDProtocol`: zero-communication protocol for
  `Fintype.card P ≤ 1`.

## Main results

* `Cslib.Distributed.FailureDetectors.AdmissibleFDNetwork.deliver_of_notMem`: unsuspected senders
  deliver to correct recipients.
* `Cslib.Distributed.FailureDetectors.exists_admissibleFDNetwork_of_strongCompleteness`,
  `Cslib.Distributed.FailureDetectors.not_admissibleFDNetwork_emptyDetector_of_crashed`:
  `StrongCompleteness` suffices for admissible schedules, whereas `H = ∅` admits none once any
  process crashes.
* `Cslib.Distributed.FailureDetectors.FDAsyncRoundProtocol.SolvesFDAsyncRoundConsensus.mono`:
  monotonicity in the failure detector class predicate.
* `Cslib.Distributed.FailureDetectors.solvesFDAsyncRoundConsensus_ownInput`: base-case consensus
  for subsingleton process types.

## References

* [T. D. Chandra and S. Toueg, *Unreliable Failure Detectors for Reliable Distributed
  Systems*][ChandraToueg1996]
-/

public section

namespace Cslib.Distributed.FailureDetectors

open Finset

/-- A deterministic consensus protocol in the asynchronous-round model with failure detector queries
(step model for #7503, after [Chandra and Toueg, §§2.5, 6.2][ChandraToueg1996]).

In subround `k` (occurring at global clock tick `tick k`), each non-crashed process `p ∉ F (tick k)`
sends `send k p s q` to each recipient `q`, queries its local failure detector `H p (tick k)`, and
updates its state via `update k p s (H p (tick k)) recv`. Crashed processes stutter in their last
pre-crash state and emit no messages. -/
structure FDAsyncRoundProtocol (P V State Msg : Type*) where
  /-- Initial local state of process `p` with proposed value `v`. -/
  init : P → V → State
  /-- Message sent by non-crashed process `p` in state `s` to `q` in subround `k`. -/
  send : ℕ → P → State → P → Msg
  /-- Next local state of `p` after subround `k` given suspected set `H p (tick k)` and delivered
  messages `P → Option Msg`. -/
  update : ℕ → P → State → Finset P → (P → Option Msg) → State
  /-- Optional decision read from local state (`none` while undecided). -/
  output : P → State → Option V

/-- Shared-clock network admissibility for subround clock `tick` and link schedule `deliver` under
failure pattern `F`, detector history `H`, and fault budget `t` (step network model for #7503):
* `tick_strictMono`: subround completion ticks advance strictly (`k ≤ tick k`).
* `wait_or_suspect`: for each correct recipient `p ∈ F.Correct` and process `q`, either `q` is
  non-crashed at `tick k` and delivers to `p`, or `p` suspects `q` at `tick k` (`q ∈ H p (tick k)`).
* `quorum_delivery`: every correct recipient receives messages from at least `|P| - t` non-crashed
  processes in every subround. -/
structure AdmissibleFDNetwork {P : Type*} [Fintype P] [DecidableEq P]
    (F : FailurePattern P) (H : DetectorHistory P) (t : ℕ)
    (tick : ℕ → ℕ) (deliver : ℕ → P → P → Bool) : Prop where
  /-- Subrounds occur at strictly increasing global clock ticks. -/
  tick_strictMono : StrictMono tick
  /-- A correct process skips waiting for `q`'s subround-`k` message only if `q ∈ H p (tick k)`. -/
  wait_or_suspect : ∀ k, ∀ p ∈ F.Correct, ∀ q : P,
    (q ∉ F (tick k) ∧ deliver k q p = true) ∨ q ∈ H p (tick k)
  /-- At least `|P| - t` non-crashed processes deliver to each correct process in each subround. -/
  quorum_delivery : ∀ k, ∀ p ∈ F.Correct,
    Fintype.card P - t ≤
      (Finset.univ.filter fun q => decide (q ∉ F (tick k) ∧ deliver k q p = true)).card

/-- Every subround `k` completes at global clock tick `tick k ≥ k`. -/
theorem AdmissibleFDNetwork.le_tick {P : Type*} [Fintype P] [DecidableEq P]
    {F : FailurePattern P} {H : DetectorHistory P} {t : ℕ}
    {tick : ℕ → ℕ} {deliver : ℕ → P → P → Bool}
    (hadm : AdmissibleFDNetwork F H t tick deliver) (k : ℕ) : k ≤ tick k :=
  (Nat.le_add_right k (tick 0)).trans (hadm.tick_strictMono.add_le_nat k 0)

/-- Immediate corollary of `wait_or_suspect`: if `q` is not suspected by `p ∈ F.Correct` at
`tick k`, then `q`'s subround-`k` message is delivered to `p`. -/
theorem AdmissibleFDNetwork.deliver_of_notMem {P : Type*} [Fintype P] [DecidableEq P]
    {F : FailurePattern P} {H : DetectorHistory P} {t : ℕ}
    {tick : ℕ → ℕ} {deliver : ℕ → P → P → Bool}
    (hadm : AdmissibleFDNetwork F H t tick deliver)
    {k : ℕ} {p q : P} (hp : p ∈ F.Correct) (hns : q ∉ H p (tick k)) :
    deliver k q p = true :=
  ((hadm.wait_or_suspect k p hp q).resolve_right hns).2

/-- Asynchronous-round step for #7503 (after [Chandra and Toueg, §6.2, p. 243][ChandraToueg1996]):
whenever `∀ s, (F s).card ≤ t` and `StrongCompleteness F H` holds, shifting `tick k := T_sc + k`
with full delivery between alive processes yields an `AdmissibleFDNetwork`. -/
theorem exists_admissibleFDNetwork_of_strongCompleteness {P : Type*} [Fintype P] [DecidableEq P]
    {F : FailurePattern P} {H : DetectorHistory P} {t : ℕ}
    (hF : ∀ s, (F s).card ≤ t) (hSC : StrongCompleteness F H) :
    ∃ tick deliver, AdmissibleFDNetwork F H t tick deliver := by
  obtain ⟨T_sc, hT_sc⟩ := hSC
  refine ⟨fun k => T_sc + k, fun _ _ _ => true, fun a b hab => by omega, fun k p hp q => ?_,
    fun k p _ => ?_⟩
  · by_cases hqk : q ∈ F (T_sc + k)
    · exact Or.inr (hT_sc q ⟨T_sc + k, hqk⟩ p hp (T_sc + k) (by omega))
    · exact Or.inl ⟨hqk, rfl⟩
  · have heq : (Finset.univ.filter fun q => decide (q ∉ F (T_sc + k) ∧ true = true)) =
        (F (T_sc + k))ᶜ := Finset.ext fun _ => by simp
    have := hF (T_sc + k); finset_card

/-- Asynchronous-round step for #7503: if any process crashes in `F` while `F.Correct.Nonempty`,
the blind detector `fun _ _ => ∅` admits no `AdmissibleFDNetwork` (every correct process eventually
blocks waiting for the crashed process). -/
theorem not_admissibleFDNetwork_emptyDetector_of_crashed {P : Type*} [Fintype P] [DecidableEq P]
    {F : FailurePattern P} {t : ℕ} (hcorr : F.Correct.Nonempty) (hcrash : F.Crashed.Nonempty)
    {tick : ℕ → ℕ} {deliver : ℕ → P → P → Bool} :
    ¬ AdmissibleFDNetwork F (fun _ _ => ∅) t tick deliver := by
  intro hadm
  obtain ⟨⟨p, hp⟩, q, t_c, hq_c⟩ := And.intro hcorr hcrash
  exact (hadm.wait_or_suspect t_c p hp q).elim
    (fun h => h.1 (F.mem_of_le (hadm.le_tick t_c) hq_c)) (notMem_empty q)

namespace FDAsyncRoundProtocol

variable {P V S M : Type*} [DecidableEq P] (π : FDAsyncRoundProtocol P V S M)

/-- Incoming message map delivered to `p` in subround `k` from alive senders. -/
@[expose] def incoming (F : FailurePattern P) (tick : ℕ → ℕ) (deliver : ℕ → P → P → Bool)
    (st : P → S) (k : ℕ) (p : P) (q : P) : Option M :=
  if q ∉ F (tick k) ∧ deliver k q p = true then some (π.send k q (st q) p) else none

/-- Local state of process `p` after `k` subrounds under `(F, H, tick, deliver)` and inputs `x`. -/
@[expose] def state (F : FailurePattern P) (H : DetectorHistory P)
    (tick : ℕ → ℕ) (deliver : ℕ → P → P → Bool) (x : P → V) : ℕ → P → S
  | 0, p => π.init p (x p)
  | k + 1, p =>
    let prev := state F H tick deliver x k
    if p ∈ F (tick k) then prev p
    else π.update k p (prev p) (H p (tick k)) (π.incoming F tick deliver prev k p)

/-- Optional decision of process `p` after `k` subrounds. -/
@[expose] def decision (F : FailurePattern P) (H : DetectorHistory P)
    (tick : ℕ → ℕ) (deliver : ℕ → P → P → Bool) (x : P → V) (k : ℕ) (p : P) : Option V :=
  π.output p (π.state F H tick deliver x k p)

/-- `π` solves `t`-crash-tolerant consensus in the asynchronous-round model using failure detectors
satisfying `DetPred` (step specification for #7503, after
[Chandra and Toueg, §5, p. 239][ChandraToueg1996]). -/
structure SolvesFDAsyncRoundConsensus [Fintype P] (t : ℕ)
    (DetPred : FailurePattern P → DetectorHistory P → Prop) : Prop where
  /-- A detector history must actually admit a schedule whenever a correct process remains. -/
  realizable : ∀ F : FailurePattern P, (∀ s, (F s).card ≤ t) → F.Correct.Nonempty →
    ∀ H, DetPred F H → ∃ tick deliver, AdmissibleFDNetwork F H t tick deliver
  /-- Decisions of correct processes are irrevocable across subrounds. -/
  irrevocable : ∀ F : FailurePattern P, (∀ s, (F s).card ≤ t) →
    ∀ H tick deliver x, AdmissibleFDNetwork F H t tick deliver → DetPred F H →
      ∀ k₁ k₂, k₁ ≤ k₂ → ∀ p ∈ F.Correct, ∀ v,
        π.decision F H tick deliver x k₁ p = some v →
        π.decision F H tick deliver x k₂ p = some v
  /-- No two correct processes ever decide distinct values. -/
  agreement : ∀ F : FailurePattern P, (∀ s, (F s).card ≤ t) →
    ∀ H tick deliver x, AdmissibleFDNetwork F H t tick deliver → DetPred F H →
      ∀ k₁ k₂, ∀ p₁ ∈ F.Correct, ∀ p₂ ∈ F.Correct, ∀ v₁ v₂,
        π.decision F H tick deliver x k₁ p₁ = some v₁ →
        π.decision F H tick deliver x k₂ p₂ = some v₂ → v₁ = v₂
  /-- On admissible runs, every decision comes from an input, including decisions of processes
  that later crash. -/
  validity : ∀ F : FailurePattern P, (∀ s, (F s).card ≤ t) →
    ∀ H tick deliver x, AdmissibleFDNetwork F H t tick deliver → DetPred F H →
      ∀ k p v, π.decision F H tick deliver x k p = some v → ∃ q, x q = v
  /-- Every correct process eventually decides under any admissible schedule and `DetPred`
  detector. -/
  termination : ∀ F : FailurePattern P, (∀ s, (F s).card ≤ t) →
    ∀ H tick deliver x, AdmissibleFDNetwork F H t tick deliver → DetPred F H →
      ∀ p ∈ F.Correct, ∃ k, (π.decision F H tick deliver x k p).isSome = true

/-- A detector implication on failure patterns within budget transports the consensus contract.
It must cover patterns without survivors as well, since uniform validity still applies. -/
theorem SolvesFDAsyncRoundConsensus.mono [Fintype P] {π : FDAsyncRoundProtocol P V S M} {t : ℕ}
    {DetPred₁ DetPred₂ : FailurePattern P → DetectorHistory P → Prop}
    (h : π.SolvesFDAsyncRoundConsensus t DetPred₂)
    (himp : ∀ F : FailurePattern P, (∀ s, (F s).card ≤ t) → ∀ H, DetPred₁ F H → DetPred₂ F H) :
    π.SolvesFDAsyncRoundConsensus t DetPred₁ where
  realizable F hF hcorr H hdet := h.realizable F hF hcorr H (himp F hF H hdet)
  irrevocable F hF H tick deliver x hadm hdet k₁ k₂ hk p hp v hdec :=
    h.irrevocable F hF H tick deliver x hadm (himp F hF H hdet) k₁ k₂ hk p hp v hdec
  agreement F hF H tick deliver x hadm hdet k₁ k₂ p₁ hp₁ p₂ hp₂ v₁ v₂ h₁ h₂ :=
    h.agreement F hF H tick deliver x hadm (himp F hF H hdet) k₁ k₂ p₁ hp₁ p₂ hp₂ v₁ v₂ h₁ h₂
  validity F hF H tick deliver x hadm hdet :=
    h.validity F hF H tick deliver x hadm (himp F hF H hdet)
  termination F hF H tick deliver x hadm hdet p hp :=
    h.termination F hF H tick deliver x hadm (himp F hF H hdet) p hp

end FDAsyncRoundProtocol

/-- Trivial zero-communication protocol deciding each process's own initial value when `|P| ≤ 1`. -/
@[expose] def ownInputFDProtocol (P V : Type*) : FDAsyncRoundProtocol P V V PUnit where
  init _ v := v
  send _ _ _ _ := PUnit.unit
  update _ _ s _ _ := s
  output _ s := some s

private theorem ownInputFDProtocol_state {P V : Type*} [DecidableEq P]
    (F : FailurePattern P) (H : DetectorHistory P) (tick : ℕ → ℕ)
    (deliver : ℕ → P → P → Bool) (x : P → V) :
    ∀ k p, (ownInputFDProtocol P V).state F H tick deliver x k p = x p
  | 0, _ => rfl
  | k + 1, p => by
    simp only [FDAsyncRoundProtocol.state, ownInputFDProtocol]
    split <;> exact ownInputFDProtocol_state F H tick deliver x k p

private theorem ownInputFDProtocol_decision {P V : Type*} [DecidableEq P]
    (F : FailurePattern P) (H : DetectorHistory P) (tick : ℕ → ℕ)
    (deliver : ℕ → P → P → Bool) (x : P → V) (k : ℕ) (p : P) :
    (ownInputFDProtocol P V).decision F H tick deliver x k p = some (x p) :=
  congrArg some (ownInputFDProtocol_state F H tick deliver x k p)

/-- Original base-case helper for #7503: when `P` is a subsingleton (`Fintype.card P ≤ 1`),
`ownInputFDProtocol` solves `SolvesFDAsyncRoundConsensus` for any fault budget `t` and detector
predicate `DetPred`. -/
theorem solvesFDAsyncRoundConsensus_ownInput {P V : Type*} [Fintype P] [DecidableEq P]
    [Subsingleton P] (t : ℕ) (DetPred : FailurePattern P → DetectorHistory P → Prop) :
    (ownInputFDProtocol P V).SolvesFDAsyncRoundConsensus t DetPred where
  realizable F hF _ H _ := by
    apply exists_admissibleFDNetwork_of_strongCompleteness hF
    refine ⟨0, fun p hp q hq _ _ => ?_⟩
    obtain ⟨s, hs⟩ := hp
    have heq := Subsingleton.elim p q
    subst q
    exact (hq s hs).elim
  irrevocable F _ H tick deliver x _ _ k₁ k₂ _ p _ v hdec := by
    simpa only [ownInputFDProtocol_decision] using hdec
  agreement F _ H tick deliver x _ _ k₁ k₂ p₁ _ p₂ _ v₁ v₂ h₁ h₂ := by
    rw [ownInputFDProtocol_decision, Option.some.injEq] at h₁ h₂
    rw [← h₁, ← h₂, Subsingleton.elim p₁ p₂]
  validity F _ H tick deliver x _ _ k p v hdec := by
    rw [ownInputFDProtocol_decision, Option.some.injEq] at hdec
    exact ⟨p, hdec⟩
  termination F _ H tick deliver x _ _ p _ :=
    ⟨0, by simp [ownInputFDProtocol_decision]⟩

end Cslib.Distributed.FailureDetectors
