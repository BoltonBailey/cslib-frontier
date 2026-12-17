/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.FailureDetectors.ChandraTouegProtocol
public import CslibFrontier.Computability.Distributed.FailureDetectors.EventuallyPerfectImpossibility

/-!
# Asynchronous-Round `◇S` Consensus and `|P| ≤ 2t` Resilience Lower Bound

Barrel module combining the asynchronous-round failure-detector model
(`FailureDetectors.AsyncRound`), the `t`-oblivious 4-stage rotating-coordinator `◇S` consensus
protocol (`FailureDetectors.ChandraTouegProtocol`), and the `2 ≤ |P| ≤ 2t` partitioning
impossibility under `◇P` (`FailureDetectors.EventuallyPerfectImpossibility`) to establish exact
asynchronous-round resilience characterizations after
[Chandra and Toueg, §§6.2–6.3, Figure 6, Theorem 6.2.3, Corollary 6.2.4, and Theorem 6.3.1,
pp. 242–248][ChandraToueg1996] (part of #7503).

## Model scope relative to primary sources

[Chandra and Toueg, §6.2, Figure 6, p. 243][ChandraToueg1996] and
[Chandra, Hadzilacos and Toueg, §§2.3–2.4, pp. 690–692][ChandraHadzilacosToueg1996] model
event-driven asynchronous automata `(F, H_D, I, S, T)` in which processes may occupy arbitrarily
skewed asynchronous round numbers concurrently while running background diffusion `R-broadcast`.
This development formalizes an explicit **asynchronous-round** model (`FDAsyncRoundProtocol`,
`AdmissibleFDNetwork`) in which subround `k` completes at global tick `tick k` (`StrictMono tick`)
under adversarial per-subround link delivery `deliver : ℕ → P → P → Bool` satisfying
`wait_or_suspect` and `quorum_delivery`. Event-driven step-schedule realizations of Figures 5–6 and
the valence-DAG necessity reduction `D ⪰ Ω ⪰ ◇W` of
[Chandra, Hadzilacos and Toueg, §6][ChandraHadzilacosToueg1996] remain open in #7503.

## Main results

* `Cslib.Distributed.FailureDetectors.exists_solvesFDAsyncRoundConsensus_eventuallyStrong_iff`,
  `Cslib.Distributed.FailureDetectors.exists_solvesFDAsyncRoundConsensus_eventuallyPerfect_iff`:
  exact asynchronous-round resilience characterizations
  `Fintype.card P ≤ 1 ∨ 2 * t < Fintype.card P` under `◇S` and `◇P`
  (after Theorems 6.2.3 and 6.3.1, pp. 246–248).

## References

* [T. D. Chandra and S. Toueg, *Unreliable Failure Detectors for Reliable Distributed
  Systems*][ChandraToueg1996]
* [T. D. Chandra, V. Hadzilacos and S. Toueg, *The Weakest Failure Detector for Solving
  Consensus*][ChandraHadzilacosToueg1996]
-/

public section

namespace Cslib.Distributed.FailureDetectors

/-! ### Exact asynchronous-round resilience characterizations -/

/-- Shared-clock asynchronous-round step for #7503 (after
[Chandra and Toueg, Theorems 6.2.3 and 6.3.1, pp. 246–248][ChandraToueg1996]): over
`[Nontrivial V]`, `t`-resilient consensus in `FDAsyncRoundProtocol` under `IsEventuallyStrong`
(`◇S`) is solvable if and only if `Fintype.card P ≤ 1 ∨ 2 * t < Fintype.card P`. -/
theorem exists_solvesFDAsyncRoundConsensus_eventuallyStrong_iff.{u, v} (P : Type u) (V : Type v)
    [Fintype P] [DecidableEq P] [Nontrivial V] (t : ℕ) :
    (∃ (S M : Type v) (π : FDAsyncRoundProtocol P V S M),
      π.SolvesFDAsyncRoundConsensus t IsEventuallyStrong) ↔
      Fintype.card P ≤ 1 ∨ 2 * t < Fintype.card P := by
  refine ⟨fun ⟨S, M, π, hsol⟩ => ?_, ?_⟩
  · by_contra! h
    exact not_solvesFDAsyncRoundConsensus_eventuallyPerfect_with_survivor π (by omega) h.2
      (hsol.mono fun _ _ _ hEP => hEP.2.toEventuallyStrong hEP.1)
  · rintro (h1 | h2t)
    · have : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp h1
      exact ⟨V, PUnit.{v + 1}, ownInputFDProtocol P V,
        solvesFDAsyncRoundConsensus_ownInput t IsEventuallyStrong⟩
    · let e := Fintype.equivFin P
      let procs : List P := List.ofFn e.symm
      have hprocs : ∀ p : P, p ∈ procs := fun p =>
        List.mem_ofFn.mpr ⟨e p, Equiv.symm_apply_apply e p⟩
      let fallback : P := e.symm ⟨0, by omega⟩
      exact ⟨CTState V, CTMsg V, ctRoundProtocol P V procs fallback,
        solvesFDAsyncRoundConsensus_ctRoundProtocol hprocs fallback h2t⟩

/-- Shared-clock asynchronous-round step for #7503 (after
[Chandra and Toueg, Theorems 6.2.3 and 6.3.1, pp. 246–248][ChandraToueg1996]): over
`[Nontrivial V]`, strengthening `◇S` to `◇P` (`IsEventuallyPerfect`) yields the identical
asynchronous-round resilience threshold `Fintype.card P ≤ 1 ∨ 2 * t < Fintype.card P`. -/
theorem exists_solvesFDAsyncRoundConsensus_eventuallyPerfect_iff.{u, v} (P : Type u) (V : Type v)
    [Fintype P] [DecidableEq P] [Nontrivial V] (t : ℕ) :
    (∃ (S M : Type v) (π : FDAsyncRoundProtocol P V S M),
      π.SolvesFDAsyncRoundConsensus t IsEventuallyPerfect) ↔
      Fintype.card P ≤ 1 ∨ 2 * t < Fintype.card P := by
  refine ⟨fun ⟨S, M, π, hsol⟩ => ?_, ?_⟩
  · by_contra! h
    exact not_solvesFDAsyncRoundConsensus_eventuallyPerfect π (by omega) h.2 hsol
  · rintro (h1 | h2t)
    · have : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp h1
      exact ⟨V, PUnit.{v + 1}, ownInputFDProtocol P V,
        solvesFDAsyncRoundConsensus_ownInput t IsEventuallyPerfect⟩
    · obtain ⟨S, M, π, hsol⟩ :=
        (exists_solvesFDAsyncRoundConsensus_eventuallyStrong_iff P V t).mpr (Or.inr h2t)
      refine ⟨S, M, π, hsol.mono ?_⟩
      intro F hF H hEP
      exact hEP.toEventuallyStrong (F.correct_nonempty_of_card_lt hF (by omega))

end Cslib.Distributed.FailureDetectors
