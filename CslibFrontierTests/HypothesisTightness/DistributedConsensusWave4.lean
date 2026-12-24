/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Distributed.ApproxAgreement.TrimmedMidpoint
public import CslibFrontier.Computability.Distributed.AtomicCommit.TwoPhaseCommit.Defs
public import CslibFrontier.Computability.Distributed.BenOr.Liveness
public import CslibFrontier.Computability.Distributed.Byzantine.FeldmanMicaliBA
import CslibFrontier.Computability.Distributed.AtomicCommit.TwoPhaseCommit.Correctness
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Hypothesis-Tightness Counterexamples: Distributed Consensus (Wave 4)

Kernel-checked necessity counterexamples showing that dropping individual structural hypotheses of
flagship distributed consensus theorems (while keeping all remaining hypotheses intact) makes the
conclusions strictly false:

1. **Trimmed-midpoint approximate agreement
   (`CslibFrontier.Computability.Distributed.ApproxAgreement.TrimmedMidpoint`):**
   * `mem_Icc_of_mem_trimmed`: drop `hcnt` (`approxAgreement_mem_Icc_of_mem_trimmed_drop_count`).
   * `midTrim_mem_Icc`: drop `hcnt` (`approxAgreement_midTrim_mem_Icc_drop_count`).
     (The degenerate `xs.length ≤ 2 * t` fallback `midTrim = 0` is already tested in
     `CslibFrontierTests/Computability/Distributed/ApproxAgreement.lean`.)
   * `abs_midTrim_sub_le`: drop `hxs` (`approxAgreement_abs_midTrim_sub_le_drop_left_count`).
     (Dropping `hinter` and the asynchronous `5 * t = n` boundary on `Fin 5` are already covered in
     `CslibFrontierTests/Computability/Distributed/ApproxAgreement.lean`.)
   * `multisetMidTrim_map_mem_Icc`: drop `hF`
     (`approxAgreement_multisetMidTrim_map_mem_Icc_drop_fault_bound`), drop `hval`
     (`approxAgreement_multisetMidTrim_map_mem_Icc_drop_val`).
   * `abs_multisetMidTrim_map_sub_le`: drop `hcard` in the synchronous `3 * t = n` regime
     (`approxAgreement_abs_multisetMidTrim_drop_quorum_bound`), drop `hF`
     (`approxAgreement_abs_multisetMidTrim_drop_fault_bound`), drop `hf₁`
     (`approxAgreement_abs_multisetMidTrim_drop_agreement_f1`).
2. **Fail-stop Two-Phase Commit
   (`CslibFrontier.Computability.Distributed.AtomicCommit.TwoPhaseCommit.Correctness`):**
   * `twoPC_agreement_failStop`: drop `TwoPCReachable` (`twoPC_agreement_drop_reachable`).
   * `twoPC_coord_committed_of_committed_failStop`: drop `TwoPCReachable`
     (`twoPC_coord_committed_drop_reachable`).
   * `twoPC_abort_of_vote_no_failStop`: drop `TwoPCReachable`
     (`twoPC_abort_of_vote_no_drop_reachable`).
   * `twoPC_failureFree_commit_failStop`: drop `hyes` (`twoPC_failureFree_commit_drop_all_yes`).
   * `twoPC_failureFree_abort_failStop`: drop `hno` (`twoPC_failureFree_abort_drop_exists_no`).
   * `twoPC_no_safe_survivor_termination_failStop`: drop `2 ≤ Fintype.card P`
     (`twoPC_no_safe_survivor_termination_drop_card`).
3. **Ben-Or consensus
   (`CslibFrontier.Computability.Distributed.BenOr.Basic` & `BenOr.Liveness`):**
   * `commonCoinLaw_const`: drop `[Nonempty P]` (`benOr_commonCoinLaw_const_drop_nonempty`).
     (Note: `probRun` in `BenOr.Liveness` is an unexposed `noncomputable def` without public
     `probRun_zero`/`probRun_succ` equation lemmas, so ordinary `module` clients cannot evaluate
     `probRun` on concrete schedules; we cover the exposed quorum-phase safety/validity theorems in
     `BenOr.Basic` below.)
   * `run_validity`: drop `hv₀` (`benOr_run_validity_drop_valid`), drop `hinp`
     (`benOr_run_validity_drop_unanimous_inp`).
   * `run_agreement`: drop `2 * t < |P|` (`benOr_run_agreement_drop_quorum_bound`), drop `hv`
     (`benOr_run_agreement_drop_valid`).
   * `run_exists_inp_eq_of_decided`: drop `2 * t < |P|`
     (`benOr_run_exists_inp_eq_of_decided_drop_quorum_bound`).
     (Deterministic non-decision on `run` at `n = 2, t = 1` is already witnessed in
     `CslibFrontierTests/Computability/Distributed/BenOr.lean`.)
4. **Feldman–Micali Byzantine Agreement
   (`CslibFrontier.Computability.Distributed.Byzantine.FeldmanMicaliBA`):**
   * `baRun_agreement`: drop `F.card ≤ t` (`fmBA_agreement_drop_fault_bound`).
     (Disagreement at `n = 3, t = 1` violating `3 * t < |P|` is already witnessed in
     `CslibFrontierTests/Computability/Distributed/Gradecast.lean`.)
   * `baRun_validity`: drop `3 * t < |P|` (`fmBA_validity_drop_quorum_bound`), drop `F.card ≤ t`
     (`fmBA_validity_drop_fault_bound`), drop `1 ≤ r` (`fmBA_validity_drop_r_pos`).
   * `baRun_not_allHonestDecided_le`: drop `3 * t < |P|`
     (`fmBA_not_allHonestDecided_drop_quorum_bound`), drop `F.card ≤ t`
     (`fmBA_not_allHonestDecided_drop_fault_bound`), drop `hcoin`
     (`fmBA_not_allHonestDecided_drop_hcoin`).
   * `tendsto_baRun_not_allHonestDecided`: drop `0 < p`
     (`fmBA_tendsto_not_allHonestDecided_drop_pos`).
   * `expectedIterations_le`: drop `F.card ≤ t` (`fmBA_expectedIterations_drop_fault_bound`),
     drop `hcoin` (`fmBA_expectedIterations_drop_hcoin`).
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

open Cslib.Distributed.ApproxAgreement
open Cslib.Distributed.AtomicCommit
open Cslib.Distributed.BenOr
open Cslib.Distributed.Byzantine.FeldmanMicaliBA
open Cslib.Distributed.Byzantine.ObliviousCommonCoin
open Cslib.Probability.PMF
open Filter
open scoped ENNReal

/-! ### 1. Approximate Agreement (`TrimmedMidpoint`) -/

/-- Necessity of `hcnt` in `mem_Icc_of_mem_trimmed`: with `t = 1` and two entries outside `[0, 1]`,
`2` survives in `trimmed 1 [0, 2, 2, 2]` and leaves `[0, 1]`. -/
theorem approxAgreement_mem_Icc_of_mem_trimmed_drop_count :
    ∃ (t : ℕ) (xs : List ℚ) (lo hi z : ℚ),
      z ∈ trimmed t xs ∧
      ¬ (xs.length - t ≤ xs.countP (fun x => decide (lo ≤ x ∧ x ≤ hi))) ∧
      z ∉ Set.Icc lo hi := by
  refine ⟨1, [0, 2, 2, 2], 0, 1, 2, by decide +kernel, by decide +kernel, ?_⟩
  intro h
  linarith [h.2]

/-- Necessity of `hcnt` in `midTrim_mem_Icc`: with `t = 1` and `2 * t < xs.length` satisfied,
two out-of-range entries force `midTrim 1 [0, 2, 2, 2] = 2 ∉ [0, 1]`. -/
theorem approxAgreement_midTrim_mem_Icc_drop_count :
    ∃ (t : ℕ) (xs : List ℚ) (lo hi : ℚ),
      2 * t < xs.length ∧
      ¬ (xs.length - t ≤ xs.countP (fun x => decide (lo ≤ x ∧ x ≤ hi))) ∧
      midTrim t xs ∉ Set.Icc lo hi := by
  refine ⟨1, [0, 2, 2, 2], 0, 1, by decide, by decide +kernel, ?_⟩
  intro h
  have hm : midTrim 1 ([0, 2, 2, 2] : List ℚ) = 2 := by decide +kernel
  rw [hm] at h
  linarith [h.2]

/-- Necessity of `hxs` in `abs_midTrim_sub_le`: even when `xs` and `ys` share `3 > 2 * 1` entries
and `ys` has all entries in `[0, 1]`, two out-of-range entries in `xs` break `(hi - lo) / 2`
contraction (`|5 - 0| > 1 / 2`). -/
theorem approxAgreement_abs_midTrim_sub_le_drop_left_count :
    ∃ (t : ℕ) (xs ys : List ℚ) (lo hi : ℚ),
      2 * t < (Multiset.ofList xs ∩ Multiset.ofList ys).card ∧
      ys.length - t ≤ ys.countP (fun x => decide (lo ≤ x ∧ x ≤ hi)) ∧
      ¬ (xs.length - t ≤ xs.countP (fun x => decide (lo ≤ x ∧ x ≤ hi))) ∧
      ¬ (|midTrim t xs - midTrim t ys| ≤ (hi - lo) / 2) := by
  refine ⟨1, [0, 0, 0, 10, 10], [0, 0, 0, 1], 0, 1, ?_, by decide +kernel, by decide +kernel, ?_⟩
  · have hsub : Multiset.ofList ([0, 0, 0] : List ℚ) ≤
        Multiset.ofList [0, 0, 0, 10, 10] ∩ Multiset.ofList [0, 0, 0, 1] :=
      Multiset.le_inter
        (Multiset.coe_le.mpr (List.Sublist.subperm (by decide)))
        (Multiset.coe_le.mpr (List.Sublist.subperm (by decide)))
    have hcard := Multiset.card_le_card hsub
    simpa only [Multiset.coe_card] using lt_of_lt_of_le (by decide : 2 * 1 < 3) hcard
  · have hx : midTrim 1 ([0, 0, 0, 10, 10] : List ℚ) = 5 := by decide +kernel
    have hy : midTrim 1 ([0, 0, 0, 1] : List ℚ) = 0 := by decide +kernel
    rw [hx, hy]
    norm_num

/-- Necessity of `hF : F.card ≤ t` in `multisetMidTrim_map_mem_Icc`: on `Fin 3` with `t = 1`,
`2 * t < |S|`, and honest sender `0` reporting `0 ∈ [0, 1]`, two faulty senders `{1, 2}` pull the
trimmed midpoint to `2 ∉ [0, 1]`. -/
theorem approxAgreement_multisetMidTrim_map_mem_Icc_drop_fault_bound :
    ∃ (F S : Finset (Fin 3)) (t : ℕ) (f : Fin 3 → ℚ) (lo hi : ℚ),
      2 * t < S.card ∧
      (∀ p ∈ S, p ∉ F → f p ∈ Set.Icc lo hi) ∧
      ¬ (F.card ≤ t) ∧
      multisetMidTrim t (S.val.map f) ∉ Set.Icc lo hi := by
  refine ⟨{1, 2}, Finset.univ, 1, ![0, 2, 2], 0, 1, by decide, ?_, by decide, ?_⟩
  · intro p _ hpF
    fin_cases p
    · exact ⟨le_rfl, zero_le_one⟩
    · exact absurd (by decide) hpF
    · exact absurd (by decide) hpF
  · intro h
    have hm : multisetMidTrim 1 ((Finset.univ : Finset (Fin 3)).val.map (![0, 2, 2] : Fin 3 → ℚ)) =
        2 := by decide +kernel
    rw [hm] at h
    linarith [h.2]

/-- Necessity of `hval` in `multisetMidTrim_map_mem_Icc`: with `F = ∅` and `2 * 1 < 3`,
unconstrained honest values `![0, 2, 2]` yield trimmed midpoint `2 ∉ [0, 1]`. -/
theorem approxAgreement_multisetMidTrim_map_mem_Icc_drop_val :
    ∃ (F S : Finset (Fin 3)) (t : ℕ) (f : Fin 3 → ℚ) (lo hi : ℚ),
      F.card ≤ t ∧
      2 * t < S.card ∧
      ¬ (∀ p ∈ S, p ∉ F → f p ∈ Set.Icc lo hi) ∧
      multisetMidTrim t (S.val.map f) ∉ Set.Icc lo hi := by
  refine ⟨∅, Finset.univ, 1, ![0, 2, 2], 0, 1, by decide, by decide, ?_, ?_⟩
  · intro h
    have h1 := h 1 (Finset.mem_univ 1) (Finset.notMem_empty 1)
    norm_num at h1
  · intro h
    have hm : multisetMidTrim 1 ((Finset.univ : Finset (Fin 3)).val.map (![0, 2, 2] : Fin 3 → ℚ)) =
        2 := by decide +kernel
    rw [hm] at h
    linarith [h.2]

/-- Necessity of `hcard : |P| + 3 * t < |S₁| + |S₂|` in `abs_multisetMidTrim_map_sub_le`
(synchronous `3 * t = n` boundary on `Fin 3, t = 1`): with `F = {2}` equivocating `0` vs `1`,
two recipients hear `{0, 0, 1}` and `{0, 1, 1}` and fail `1 / 2`-contraction (`|0 - 1| > 1 / 2`). -/
theorem approxAgreement_abs_multisetMidTrim_drop_quorum_bound :
    ∃ (F S₁ S₂ : Finset (Fin 3)) (t : ℕ) (val f₁ f₂ : Fin 3 → ℚ) (lo hi : ℚ),
      F.card ≤ t ∧
      (∀ p ∉ F, val p ∈ Set.Icc lo hi) ∧
      (∀ p ∈ S₁, p ∉ F → f₁ p = val p) ∧
      (∀ p ∈ S₂, p ∉ F → f₂ p = val p) ∧
      ¬ (Fintype.card (Fin 3) + 3 * t < S₁.card + S₂.card) ∧
      ¬ (|multisetMidTrim t (S₁.val.map f₁) - multisetMidTrim t (S₂.val.map f₂)| ≤
        (hi - lo) / 2) := by
  refine ⟨{2}, Finset.univ, Finset.univ, 1, ![0, 1, 0], ![0, 1, 0], ![0, 1, 1], 0, 1,
    by decide, ?_, ?_, ?_, by decide, ?_⟩
  · intro p hpF
    fin_cases p
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact absurd (by decide) hpF
  · intro p _ _
    rfl
  · intro p _ hpF
    fin_cases p
    · rfl
    · rfl
    · exact absurd (by decide) hpF
  · have h1 : multisetMidTrim 1 ((Finset.univ : Finset (Fin 3)).val.map (![0, 1, 0] : Fin 3 → ℚ)) =
        0 := by decide +kernel
    have h2 : multisetMidTrim 1 ((Finset.univ : Finset (Fin 3)).val.map (![0, 1, 1] : Fin 3 → ℚ)) =
        1 := by decide +kernel
    rw [h1, h2]
    norm_num

/-- Necessity of `hF : F.card ≤ t` in `abs_multisetMidTrim_map_sub_le`: on `Fin 4, t = 1`
(`4 + 3 * 1 < 4 + 4` holds), two equivocating faulty senders `F = {2, 3}` produce trimmed
midpoints `0` and `1`, violating `1 / 2`-contraction. -/
theorem approxAgreement_abs_multisetMidTrim_drop_fault_bound :
    ∃ (F S₁ S₂ : Finset (Fin 4)) (t : ℕ) (val f₁ f₂ : Fin 4 → ℚ) (lo hi : ℚ),
      Fintype.card (Fin 4) + 3 * t < S₁.card + S₂.card ∧
      (∀ p ∉ F, val p ∈ Set.Icc lo hi) ∧
      (∀ p ∈ S₁, p ∉ F → f₁ p = val p) ∧
      (∀ p ∈ S₂, p ∉ F → f₂ p = val p) ∧
      ¬ (F.card ≤ t) ∧
      ¬ (|multisetMidTrim t (S₁.val.map f₁) - multisetMidTrim t (S₂.val.map f₂)| ≤
        (hi - lo) / 2) := by
  refine ⟨{2, 3}, Finset.univ, Finset.univ, 1,
    ![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 1, 1, 1], 0, 1,
    by decide, ?_, ?_, ?_, by decide, ?_⟩
  · intro p hpF
    fin_cases p
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact absurd (by decide) hpF
    · exact absurd (by decide) hpF
  · intro p _ _
    rfl
  · intro p _ hpF
    fin_cases p
    · rfl
    · rfl
    · exact absurd (by decide) hpF
    · exact absurd (by decide) hpF
  · rw [show multisetMidTrim 1
          ((Finset.univ : Finset (Fin 4)).val.map (![0, 1, 0, 0] : Fin 4 → ℚ)) =
        0 by decide +kernel,
      show multisetMidTrim 1
          ((Finset.univ : Finset (Fin 4)).val.map (![0, 1, 1, 1] : Fin 4 → ℚ)) =
        1 by decide +kernel]
    norm_num

/-- Necessity of `hf₁` in `abs_multisetMidTrim_map_sub_le`: on `Fin 4, t = 1` with `F = {3}`,
corrupting honest deliveries in `f₁` while keeping `f₂ = val` breaks `1 / 2`-contraction. -/
theorem approxAgreement_abs_multisetMidTrim_drop_agreement_f1 :
    ∃ (F S₁ S₂ : Finset (Fin 4)) (t : ℕ) (val f₁ f₂ : Fin 4 → ℚ) (lo hi : ℚ),
      F.card ≤ t ∧
      Fintype.card (Fin 4) + 3 * t < S₁.card + S₂.card ∧
      (∀ p ∉ F, val p ∈ Set.Icc lo hi) ∧
      (∀ p ∈ S₂, p ∉ F → f₂ p = val p) ∧
      ¬ (∀ p ∈ S₁, p ∉ F → f₁ p = val p) ∧
      ¬ (|multisetMidTrim t (S₁.val.map f₁) - multisetMidTrim t (S₂.val.map f₂)| ≤
        (hi - lo) / 2) := by
  refine ⟨{3}, Finset.univ, Finset.univ, 1,
    ![0, 0, 1, 0], ![10, 10, 1, 10], ![0, 0, 1, 0], 0, 1,
    by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro p hpF
    fin_cases p
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact absurd (by decide) hpF
  · intro p _ _
    rfl
  · intro h
    have h0 := h 0 (Finset.mem_univ 0) (by decide)
    norm_num at h0
  · have h1 : multisetMidTrim 1
        ((Finset.univ : Finset (Fin 4)).val.map (![10, 10, 1, 10] : Fin 4 → ℚ)) = 10 := by
      decide +kernel
    have h2 : multisetMidTrim 1
        ((Finset.univ : Finset (Fin 4)).val.map (![0, 0, 1, 0] : Fin 4 → ℚ)) = 0 := by
      decide +kernel
    rw [h1, h2]
    norm_num

/-! ### 2. Fail-Stop Two-Phase Commit (`TwoPhaseCommit.Correctness`) -/

/-- Necessity of `TwoPCReachable` in `twoPC_agreement_failStop`: a synthetic unreachable state on
`Fin 2` can hold conflicting `.committed` and `.aborted` decisions. -/
theorem twoPC_agreement_drop_reachable :
    ∃ (coord : Fin 2) (votes : Fin 2 → Vote) (s : TwoPCState (Fin 2)),
      ¬ TwoPCReachable coord votes s ∧ ¬ UniformAgreement s.decision := by
  let s : TwoPCState (Fin 2) := ⟨![.committed, .aborted], ∅, false, Finset.univ, 0⟩
  have hnot : ¬ UniformAgreement s.decision := fun h => by
    have hEq := h 0 1 .commit .abort rfl rfl
    cases hEq
  exact ⟨0, fun _ => .yes, s, fun hr => hnot (twoPC_agreement_failStop hr), hnot⟩

/-- Necessity of `TwoPCReachable` in `twoPC_coord_committed_of_committed_failStop`: in a synthetic
unreachable state on `Fin 2`, cohort `1` can be `.committed` while coordinator `0` is `.init`. -/
theorem twoPC_coord_committed_drop_reachable :
    ∃ (coord p : Fin 2) (votes : Fin 2 → Vote) (s : TwoPCState (Fin 2)),
      s.decision p = some .commit ∧
      ¬ TwoPCReachable coord votes s ∧
      s.decision coord ≠ some .commit := by
  let s : TwoPCState (Fin 2) := ⟨![.init, .committed], ∅, false, Finset.univ, 0⟩
  have hne : s.decision 0 ≠ some .commit := by decide
  refine ⟨0, 1, fun _ => .yes, s, rfl, fun hr => hne ?_, hne⟩
  exact twoPC_coord_committed_of_committed_failStop hr (p := 1) rfl

/-- Necessity of `TwoPCReachable` in `twoPC_abort_of_vote_no_failStop`: in an unreachable state on
`Fin 2`, all sites can be `.committed` despite cohort `1` voting `.no`. -/
theorem twoPC_abort_of_vote_no_drop_reachable :
    ∃ (coord : Fin 2) (votes : Fin 2 → Vote) (s : TwoPCState (Fin 2)),
      ¬ TwoPCReachable coord votes s ∧ ¬ AbortValidity votes s.decision := by
  let votes : Fin 2 → Vote := ![.yes, .no]
  let s : TwoPCState (Fin 2) := ⟨fun _ => .committed, ∅, false, Finset.univ, 0⟩
  have hnot : ¬ AbortValidity votes s.decision := fun h => h ⟨1, rfl⟩ 0 rfl
  exact ⟨0, votes, s, fun hr => hnot (twoPC_abort_of_vote_no_failStop hr), hnot⟩

/-- Necessity of `hyes : ∀ p, votes p = .yes` in `twoPC_failureFree_commit_failStop`: when site `1`
votes `.no`, `AbortValidity` prevents any (fault-free or faulty) execution from reaching
`AllDecided s.decision .commit`. -/
theorem twoPC_failureFree_commit_drop_all_yes :
    ∃ (coord : Fin 2) (votes : Fin 2 → Vote),
      ¬ (∀ p, votes p = .yes) ∧
      ¬ (∃ tr s, (∀ a ∈ tr, a.isFaultFree = true) ∧
        (twoPCLts coord votes).MTr (twoPCStart (Fin 2)) tr s ∧
        AllDecided s.decision .commit ∧ s.alive = Finset.univ ∧ s.msgs = 0) := by
  let votes : Fin 2 → Vote := ![.yes, .no]
  refine ⟨0, votes, ?_, ?_⟩
  · intro hyes
    have h1 := hyes 1
    cases h1
  · rintro ⟨tr, s, _, hmtr, hall, _, _⟩
    exact twoPC_abort_of_vote_no_failStop ⟨tr, hmtr⟩ ⟨1, rfl⟩ 0 (hall 0)

private structure AllYesFaultFreeInv {P : Type*} [Fintype P] (s : TwoPCState P) : Prop where
  alive_univ : s.alive = Finset.univ
  sawNo_false : s.sawNo = false
  not_aborted : ∀ p, s.localState p ≠ .aborted
  no_voteNo : ∀ p, TwoPCMsg.voteReply p .no ∉ s.msgs
  no_abortVerdict : ∀ p, TwoPCMsg.verdict p .abort ∉ s.msgs

private theorem update_not_aborted {P : Type*} [DecidableEq P] {st : P → TwoPCLocalState}
    (h : ∀ p, st p ≠ .aborted) (q : P) {v : TwoPCLocalState} (hv : v ≠ .aborted) (p : P) :
    Function.update st q v p ≠ .aborted := by
  by_cases hpq : p = q
  · subst hpq
    simpa only [Function.update_self] using hv
  · rw [Function.update_of_ne hpq]
    exact h p

private theorem notMem_add_map_of_ne {α β : Type*} {ms : Multiset β} {xs : Multiset α}
    {f : α → β} {m : β} (hm : m ∉ ms) (hne : ∀ x, f x ≠ m) : m ∉ ms + xs.map f := by
  intro hmem
  rcases Multiset.mem_add.mp hmem with h | h
  · exact hm h
  · obtain ⟨x, _, hx⟩ := Multiset.mem_map.mp h
    exact hne x hx

private theorem allYesFaultFreeInv_step {P : Type*} [DecidableEq P] [Fintype P] {coord : P}
    {s s' : TwoPCState P} {a : TwoPCAction P}
    (hinv : AllYesFaultFreeInv s) (hff : a.isFaultFree = true)
    (hstep : twoPCStep? coord (fun _ => .yes) s a = some s') :
    AllYesFaultFreeInv s' := by
  have hmem_erase : ∀ {ms : Multiset (TwoPCMsg P)} {m x y : TwoPCMsg P},
      m ∉ ms → y ≠ m → m ∉ ms.erase x + {y} := fun hm hne h =>
    (Multiset.mem_add.mp h).elim (fun h1 => hm (Multiset.mem_of_mem_erase h1))
      (fun h2 => hne (Multiset.mem_singleton.mp h2).symm)
  cases a with
  | crash _ | dropMsg _ => cases hff
  | sendRequests | coordCommit =>
    simp only [twoPCStep?, Option.ite_none_right_eq_some, Option.some.injEq] at hstep
    rcases hstep with ⟨_, rfl⟩
    exact ⟨hinv.alive_univ, hinv.sawNo_false,
      update_not_aborted hinv.not_aborted coord (by decide),
      fun p => notMem_add_map_of_ne (hinv.no_voteNo p) (fun _ h => by cases h),
      fun p => notMem_add_map_of_ne (hinv.no_abortVerdict p) (fun _ h => by cases h)⟩
  | recvRequest q =>
    simp only [twoPCStep?, ↓reduceIte, Option.ite_none_right_eq_some, Option.some.injEq] at hstep
    rcases hstep with ⟨_, rfl⟩
    exact ⟨hinv.alive_univ, hinv.sawNo_false,
      update_not_aborted hinv.not_aborted q (by decide),
      fun p => hmem_erase (hinv.no_voteNo p) (fun h => by cases h),
      fun p => hmem_erase (hinv.no_abortVerdict p) (fun h => by cases h)⟩
  | recvVote q v =>
    simp only [twoPCStep?, Option.ite_none_right_eq_some, Option.some.injEq] at hstep
    rcases hstep with ⟨hg, rfl⟩
    cases v
    · exact ⟨hinv.alive_univ, hinv.sawNo_false, hinv.not_aborted,
        fun p hm => hinv.no_voteNo p (Multiset.mem_of_mem_erase hm),
        fun p hm => hinv.no_abortVerdict p (Multiset.mem_of_mem_erase hm)⟩
    · exact absurd hg.2.2 (hinv.no_voteNo q)
  | coordAbort =>
    simp only [twoPCStep?, Option.ite_none_right_eq_some] at hstep
    rcases hstep.1.2.2 with h | h | h
    · cases h
    · exact absurd h (hinv.sawNo_false ▸ by decide)
    · exact absurd hinv.alive_univ h
  | recvVerdict q d =>
    simp only [twoPCStep?, Option.ite_none_right_eq_some, Option.some.injEq] at hstep
    rcases hstep with ⟨hg, rfl⟩
    cases d
    · exact ⟨hinv.alive_univ, hinv.sawNo_false,
        update_not_aborted hinv.not_aborted q (by decide),
        fun p hm => hinv.no_voteNo p (Multiset.mem_of_mem_erase hm),
        fun p hm => hinv.no_abortVerdict p (Multiset.mem_of_mem_erase hm)⟩
    · exact absurd hg.2.2.1 (hinv.no_abortVerdict q)

private theorem allYesFaultFreeInv_mtr {P : Type*} [DecidableEq P] [Fintype P] {coord : P}
    {tr : List (TwoPCAction P)} {s₁ s₂ : TwoPCState P}
    (hinv : AllYesFaultFreeInv s₁) (hff : ∀ a ∈ tr, a.isFaultFree = true)
    (hmtr : (twoPCLts coord (fun _ => .yes)).MTr s₁ tr s₂) :
    AllYesFaultFreeInv s₂ := by
  induction hmtr with
  | refl => exact hinv
  | @stepL s₁ a s' tr s₂ hstep _ ih =>
    exact ih (allYesFaultFreeInv_step hinv (hff a List.mem_cons_self) hstep)
      (fun b hb => hff b (List.mem_cons_of_mem _ hb))

/-- Necessity of `hno : ∃ p, votes p = .no` in `twoPC_failureFree_abort_failStop`: when every site
votes `.yes`, no fault-free execution can trigger `coordAbort` or abort any site. -/
theorem twoPC_failureFree_abort_drop_exists_no :
    ∃ (coord : Fin 2) (votes : Fin 2 → Vote),
      ¬ (∃ p, votes p = .no) ∧
      ¬ (∃ tr s, (∀ a ∈ tr, a.isFaultFree = true) ∧
        (twoPCLts coord votes).MTr (twoPCStart (Fin 2)) tr s ∧
        AllDecided s.decision .abort ∧ s.alive = Finset.univ) := by
  refine ⟨0, fun _ => .yes, ?_, ?_⟩
  · rintro ⟨_, h⟩
    cases h
  · rintro ⟨tr, s, hff, hmtr, hall, _⟩
    have hstart : AllYesFaultFreeInv (twoPCStart (Fin 2)) :=
      ⟨rfl, rfl, (fun _ h => by cases h), fun _ h => Multiset.notMem_zero _ h,
        fun _ h => Multiset.notMem_zero _ h⟩
    have hs := allYesFaultFreeInv_mtr hstart hff hmtr
    exact hs.not_aborted 0 (TwoPCLocalState.decision_eq_some_abort_iff.mp (hall 0))

/-- Necessity of `2 ≤ Fintype.card P` in `twoPC_no_safe_survivor_termination_failStop`: on a
single-site system `Fin 1`, `UniformAgreement` holds trivially for every survivor termination rule
because all site indices are equal. -/
theorem twoPC_no_safe_survivor_termination_drop_card :
    ∃ (coord : Fin 1) (term : TwoPCSurvivorView (Fin 1) → Decision),
      ¬ (2 ≤ Fintype.card (Fin 1)) ∧
      ¬ (∃ (votes : Fin 1 → Vote) (s : TwoPCState (Fin 1)),
        TwoPCReachable coord votes s ∧ s.alive.Nonempty ∧
        ¬ UniformAgreement (fun p =>
          match s.decision p with
          | some d => some d
          | none => if p ∈ s.alive then some (term (s.survivorView coord votes)) else none)) := by
  refine ⟨0, fun _ => .commit, by decide, ?_⟩
  rintro ⟨votes, s, _, _, hnot⟩
  refine hnot fun p q d₁ d₂ hp hq => ?_
  have hpq : p = q := Subsingleton.elim p q
  subst hpq
  exact Option.some.inj (hp.symm.trans hq)

/-! ### 3. Ben-Or Consensus (`BenOr.Basic` & `BenOr.Liveness`) -/

/-- Necessity of `[Nonempty P]` in `commonCoinLaw_const`: on `P = Empty`, the constant coin vectors
coincide and `Empty → Bool` is a singleton, so
`commonCoinLaw Empty (fun _ => false) = 1 ≠ 1 / 2`. -/
theorem benOr_commonCoinLaw_const_drop_nonempty :
    IsEmpty Empty ∧ commonCoinLaw Empty (fun _ => false) ≠ (1 / 2 : ℝ≥0∞) := by
  refine ⟨inferInstance, ?_⟩
  have h1 : commonCoinLaw Empty (fun _ => false) = 1 := by
    have hsum := (commonCoinLaw Empty).tsum_coe
    rw [tsum_eq_single (fun _ => false) fun f hf =>
      absurd (funext fun e => Empty.elim e) hf] at hsum
    exact hsum
  rw [h1]
  have hlt : (1 / 2 : ℝ≥0∞) < 1 := by
    ennreal_to_real
    norm_num
  exact ne_of_gt hlt

private def benOrFin3AdvSched : PhaseSchedule (Fin 3) where
  q1
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {0, 2}
  q2
    | 0 => {0, 2}
    | 1 => {1, 2}
    | 2 => {1, 2}

/-- Necessity of `hv₀ : (sched 0).Valid t` in `run_validity`: on `Fin 3, t = 1` (`2 * 1 < 3`),
empty phase-0 quorums prevent unanimous `true` inputs from deciding after phase `0`. -/
theorem benOr_run_validity_drop_valid :
    ∃ (t : ℕ) (sched : ℕ → PhaseSchedule (Fin 3)) (coins : ℕ → Fin 3 → Bool)
      (inp : Fin 3 → Bool) (b : Bool) (p : Fin 3),
      2 * t < Fintype.card (Fin 3) ∧
      (∀ q, inp q = b) ∧
      ¬ (sched 0).Valid t ∧
      (run t sched coins inp 1 p).decided ≠ some b := by
  let emptySched : PhaseSchedule (Fin 3) := ⟨fun _ => ∅, fun _ => ∅⟩
  refine ⟨1, fun _ => emptySched, fun _ _ => false, fun _ => true, true, 0,
    by decide, fun _ => rfl, ?_, by decide⟩
  intro hv
  have h0 := hv.card_q1 0
  simp only [emptySched, Fintype.card_fin, Finset.card_empty] at h0
  omega

/-- Necessity of `hinp : ∀ p, inp p = b` in `run_validity`: on `Fin 3, t = 1` with a valid
adversarial schedule, a split initial input `![false, true, true]` fails to decide `true` in phase
`0`. -/
theorem benOr_run_validity_drop_unanimous_inp :
    ∃ (t : ℕ) (sched : ℕ → PhaseSchedule (Fin 3)) (coins : ℕ → Fin 3 → Bool)
      (inp : Fin 3 → Bool) (b : Bool) (p : Fin 3),
      2 * t < Fintype.card (Fin 3) ∧
      (sched 0).Valid t ∧
      ¬ (∀ q, inp q = b) ∧
      (run t sched coins inp 1 p).decided ≠ some b := by
  refine ⟨1, fun _ => benOrFin3AdvSched, fun _ _ => false, ![false, true, true], true, 0,
    by decide, ⟨by decide, by decide, by decide⟩, ?_, by decide⟩
  intro h
  have h0 := h 0
  cases h0

private def benOrFin2DisagreeSched : ℕ → PhaseSchedule (Fin 2)
  | 0 => ⟨fun _ => Finset.univ, fun p => if p = 0 then Finset.univ else {1}⟩
  | 1 => ⟨fun p => {p}, fun p => {p}⟩
  | _ => ⟨fun _ => Finset.univ, fun _ => Finset.univ⟩

/-- Necessity of `ht : 2 * t < Fintype.card P` in `run_agreement`: on `Fin 2, t = 1` under a valid
`n - t = 1` quorum schedule, process `0` decides `true` in phase `0`, a singleton phase-1 resets
both estimates to coin `false`, and process `1` decides `false` in phase `2`. -/
theorem benOr_run_agreement_drop_quorum_bound :
    ∃ (t : ℕ) (sched : ℕ → PhaseSchedule (Fin 2)) (r₁ r₂ : ℕ)
      (coins : ℕ → Fin 2 → Bool) (inp : Fin 2 → Bool) (p₁ p₂ : Fin 2) (b₁ b₂ : Bool),
      (∀ k < max r₁ r₂, (sched k).Valid t) ∧
      (run t sched coins inp r₁ p₁).decided = some b₁ ∧
      (run t sched coins inp r₂ p₂).decided = some b₂ ∧
      ¬ (2 * t < Fintype.card (Fin 2)) ∧
      b₁ ≠ b₂ := by
  refine ⟨1, benOrFin2DisagreeSched, 1, 3, fun _ _ => false, fun _ => true, 0, 1, true, false,
    ?_, by decide, by decide, by decide, by decide⟩
  intro k _
  match k with
  | 0 => exact ⟨by decide, by decide, by decide⟩
  | 1 => exact ⟨by decide, by decide, by decide⟩
  | _ + 2 =>
    change PhaseSchedule.Valid ⟨fun _ => Finset.univ, fun _ => Finset.univ⟩ 1
    exact ⟨by decide, by decide, by decide⟩

/-- Necessity of `hv` in `run_agreement`: on `Fin 3, t = 1` (`2 * 1 < 3`), dropping quorum validity
in phase `0` lets process `0` decide `true` while processes `1, 2` flip `false` and force `1` to
decide `false` in phase `1`. -/
theorem benOr_run_agreement_drop_valid :
    ∃ (t : ℕ) (sched : ℕ → PhaseSchedule (Fin 3)) (r₁ r₂ : ℕ)
      (coins : ℕ → Fin 3 → Bool) (inp : Fin 3 → Bool) (p₁ p₂ : Fin 3) (b₁ b₂ : Bool),
      2 * t < Fintype.card (Fin 3) ∧
      (run t sched coins inp r₁ p₁).decided = some b₁ ∧
      (run t sched coins inp r₂ p₂).decided = some b₂ ∧
      ¬ (∀ k < max r₁ r₂, (sched k).Valid t) ∧
      b₁ ≠ b₂ := by
  let sched : ℕ → PhaseSchedule (Fin 3)
    | 0 => ⟨fun _ => Finset.univ, fun p => if p = 0 then {0, 1} else ∅⟩
    | _ => ⟨fun _ => Finset.univ, fun _ => Finset.univ⟩
  refine ⟨1, sched, 1, 2, fun _ _ => false, fun _ => true, 0, 1, true, false,
    by decide, by decide, by decide, ?_, by decide⟩
  intro hv
  have h1 := (hv 0 (by decide)).card_q2 1
  simp only [sched, Fintype.card_fin, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
    Finset.card_empty] at h1
  omega

/-- Necessity of `ht : 2 * t < Fintype.card P` in `run_exists_inp_eq_of_decided`: on `Fin 2, t = 1`
with all inputs `true` and a valid schedule, process `1` decides `false` at phase `3` even though
no process started with input `false`. -/
theorem benOr_run_exists_inp_eq_of_decided_drop_quorum_bound :
    ∃ (t : ℕ) (sched : ℕ → PhaseSchedule (Fin 2)) (r : ℕ)
      (coins : ℕ → Fin 2 → Bool) (inp : Fin 2 → Bool) (p : Fin 2) (b : Bool),
      (∀ k < r, (sched k).Valid t) ∧
      (run t sched coins inp r p).decided = some b ∧
      ¬ (2 * t < Fintype.card (Fin 2)) ∧
      ¬ (∃ q : Fin 2, inp q = b) := by
  refine ⟨1, benOrFin2DisagreeSched, 3, fun _ _ => false, fun _ => true, 1, false,
    ?_, by decide, by decide, ?_⟩
  · intro k _
    match k with
    | 0 => exact ⟨by decide, by decide, by decide⟩
    | 1 => exact ⟨by decide, by decide, by decide⟩
    | _ + 2 =>
      change PhaseSchedule.Valid ⟨fun _ => Finset.univ, fun _ => Finset.univ⟩ 1
      exact ⟨by decide, by decide, by decide⟩
  · rintro ⟨_, h⟩
    cases h

/-! ### 4. Feldman–Micali Byzantine Agreement (`FeldmanMicaliBA`) -/

private def fmFixedStrat : BAStrategy (Fin 4) where
  byzPr _ _ _ _ := false
  byzP0 _ _ _ _ i := decide (i = 2)
  byzP1 _ _ _ _ i := decide (i = 1 ∨ i = 2)

private def fmFixedInp : Fin 4 → Bool := ![false, true, true, false]

private def fmFixedCoin : Fin 4 → Bool := ![false, true, true, false]

private theorem fmBA_fixed_iter (r : ℕ) :
    baRun ({3} : Finset (Fin 4)) 1 (fun _ _ => PMF.pure fmFixedCoin) fmFixedStrat fmFixedInp r =
      PMF.pure (initBAState fmFixedInp) := by
  induction r with
  | zero => exact baRun_zero _ _ _ _ _
  | succ r ih =>
    have hstep0 : iterStep ({3} : Finset (Fin 4)) 1 fmFixedStrat 0 fmFixedCoin
        (initBAState fmFixedInp) = initBAState fmFixedInp := by
      funext i
      fin_cases i <;> decide
    have hstep : iterStep ({3} : Finset (Fin 4)) 1 fmFixedStrat r fmFixedCoin
        (initBAState fmFixedInp) = initBAState fmFixedInp := hstep0
    rw [baRun_succ, ih, PMF.pure_bind, PMF.pure_map, hstep]

private theorem fmBA_fixed_prob_one (r : ℕ) :
    (baRun ({3} : Finset (Fin 4)) 1 (fun _ _ => PMF.pure fmFixedCoin) fmFixedStrat fmFixedInp
      r).toOuterMeasure {st | ¬ AllHonestDecided ({3} : Finset (Fin 4)) st} = 1 := by
  rw [fmBA_fixed_iter r, PMF.toOuterMeasure_pure_apply]
  have hnd : ¬ AllHonestDecided ({3} : Finset (Fin 4)) (initBAState fmFixedInp) := fun h => by
    have h0 := h 0 (by decide)
    simp only [initBAState, Option.isSome_none, Bool.false_eq_true] at h0
  exact ite_eq_left hnd

private def fmTwoFaultStallStrat : BAStrategy (Fin 4) where
  byzPr _ _ _ i := decide (i = 1)
  byzP0 _ _ _ s i := decide (i = 1 ∨ s = 2)
  byzP1 _ _ _ s i := decide (i = 1 ∧ s = 2)

private def fmTwoFaultInp : Fin 4 → Bool := ![false, true, false, false]

private theorem fmBA_twoFault_countOnes {byz : Fin 4 → Fin 4 → Bool} {st : Fin 4 → BAState}
    (h0 : st 0 = ⟨false, none⟩) (h1 : st 1 = ⟨true, none⟩) (i : Fin 4) :
    countOnes ({2, 3} : Finset (Fin 4)) byz st i =
      (Finset.univ.filter fun s : Fin 4 =>
        distInbox ({2, 3} : Finset (Fin 4)) byz (initBAState fmTwoFaultInp) i s = true).card := by
  simp only [countOnes]
  congr 1
  ext s
  fin_cases s <;> simp [distInbox, initBAState, fmTwoFaultInp, h0, h1, BAState.effectiveBit]

private theorem fmBA_twoFault_step (r : ℕ) (coin : Fin 4 → Bool) {st : Fin 4 → BAState}
    (h0 : st 0 = ⟨false, none⟩) (h1 : st 1 = ⟨true, none⟩) :
    iterStep ({2, 3} : Finset (Fin 4)) 1 fmTwoFaultStallStrat r coin st 0 = ⟨false, none⟩ ∧
      iterStep ({2, 3} : Finset (Fin 4)) 1 fmTwoFaultStallStrat r coin st 1 = ⟨true, none⟩ := by
  set st₁ := stepPr ({2, 3} : Finset (Fin 4)) 1 (fmTwoFaultStallStrat.byzPr r st) coin st
  have hpr0 : st₁ 0 = ⟨false, none⟩ := by
    have hc : countOnes ({2, 3} : Finset (Fin 4)) (fmTwoFaultStallStrat.byzPr r st) st 0 = 1 := by
      rw [fmBA_twoFault_countOnes h0 h1]
      exact (by decide : (Finset.univ.filter fun s : Fin 4 =>
        distInbox ({2, 3} : Finset (Fin 4)) (fun _ i => decide (i = 1))
          (initBAState fmTwoFaultInp) 0 s = true).card = 1)
    simp only [st₁, stepPr, h0, hc, show 1 < 1 + 1 by decide, ↓reduceIte]
  have hpr1 : st₁ 1 = ⟨true, none⟩ := by
    have hc : countOnes ({2, 3} : Finset (Fin 4)) (fmTwoFaultStallStrat.byzPr r st) st 1 = 3 := by
      rw [fmBA_twoFault_countOnes h0 h1]
      exact (by decide : (Finset.univ.filter fun s : Fin 4 =>
        distInbox ({2, 3} : Finset (Fin 4)) (fun _ i => decide (i = 1))
          (initBAState fmTwoFaultInp) 1 s = true).card = 3)
    simp only [st₁, stepPr, h1, hc, show ¬ (3 < 1 + 1) by decide,
      show ¬ (3 < Fintype.card (Fin 4) - 1) by decide, ↓reduceIte]
  set st₂ := stepP0 ({2, 3} : Finset (Fin 4)) 1 (fmTwoFaultStallStrat.byzP0 r st coin) st₁
  have hp0_0 : st₂ 0 = ⟨false, none⟩ := by
    simp only [st₂, stepP0, hpr0, fmBA_twoFault_countOnes hpr0 hpr1, fmTwoFaultStallStrat]
    decide
  have hp0_1 : st₂ 1 = ⟨true, none⟩ := by
    simp only [st₂, stepP0, hpr1, fmBA_twoFault_countOnes hpr0 hpr1, fmTwoFaultStallStrat]
    decide
  change stepP1 ({2, 3} : Finset (Fin 4)) 1 (fmTwoFaultStallStrat.byzP1 r st coin) st₂ 0 = _ ∧
    stepP1 ({2, 3} : Finset (Fin 4)) 1 (fmTwoFaultStallStrat.byzP1 r st coin) st₂ 1 = _
  refine ⟨?_, ?_⟩
  · simp only [stepP1, hp0_0, fmBA_twoFault_countOnes hp0_0 hp0_1, fmTwoFaultStallStrat]
    decide
  · simp only [stepP1, hp0_1, fmBA_twoFault_countOnes hp0_0 hp0_1, fmTwoFaultStallStrat]
    decide

private theorem fmBA_twoFault_honest_fixed (r : ℕ) :
    ∀ st ∈ (baRun ({2, 3} : Finset (Fin 4)) 1 (fun _ _ => commonCoinLaw (Fin 4))
        fmTwoFaultStallStrat fmTwoFaultInp r).support,
      st 0 = ⟨false, none⟩ ∧ st 1 = ⟨true, none⟩ := by
  induction r with
  | zero =>
    intro st hst
    rw [baRun_zero, PMF.mem_support_pure_iff] at hst
    subst hst
    exact ⟨rfl, rfl⟩
  | succ r ih =>
    intro st' hst'
    rw [baRun_succ, PMF.mem_support_bind_iff] at hst'
    rcases hst' with ⟨st, hst, hmap⟩
    rw [PMF.mem_support_map_iff] at hmap
    rcases hmap with ⟨coin, _, rfl⟩
    obtain ⟨h0, h1⟩ := ih st hst
    exact fmBA_twoFault_step r coin h0 h1

private theorem fmBA_twoFault_prob_one (r : ℕ) :
    (baRun ({2, 3} : Finset (Fin 4)) 1 (fun _ _ => commonCoinLaw (Fin 4))
        fmTwoFaultStallStrat fmTwoFaultInp r).toOuterMeasure
      {st | ¬ AllHonestDecided ({2, 3} : Finset (Fin 4)) st} = 1 := by
  have hzero : (baRun ({2, 3} : Finset (Fin 4)) 1 (fun _ _ => commonCoinLaw (Fin 4))
      fmTwoFaultStallStrat fmTwoFaultInp r).toOuterMeasure
      {st | AllHonestDecided ({2, 3} : Finset (Fin 4)) st} = 0 :=
    toOuterMeasure_eq_zero_of_forall_notMem_support _ fun st hst hdec => by
      have h0 := (fmBA_twoFault_honest_fixed r st hst).1
      have hd := hdec 0 (by decide)
      rw [h0] at hd
      simp only [Option.isSome_none, Bool.false_eq_true] at hd
  have hcomp := toOuterMeasure_compl (baRun ({2, 3} : Finset (Fin 4)) 1
    (fun _ _ => commonCoinLaw (Fin 4)) fmTwoFaultStallStrat fmTwoFaultInp r)
    {st | AllHonestDecided ({2, 3} : Finset (Fin 4)) st}
  rw [hzero, tsub_zero] at hcomp
  exact hcomp

private theorem commonCoin_isOblivious {n : ℕ} (F : Finset (Fin n)) :
    IsObliviousCommonCoin F (1 / 2 : ℝ≥0∞) (commonCoinLaw (Fin n)) := fun b => by
  refine (half_le_commonCoinLaw (Fin n) b).trans ?_
  rw [← (commonCoinLaw (Fin n)).toOuterMeasure_apply_singleton (fun _ => b)]
  exact (commonCoinLaw (Fin n)).toOuterMeasure.mono
    (Set.singleton_subset_iff.mpr fun _ _ => rfl)

/-- Necessity of `hF : F.card ≤ t` in `baRun_agreement`: on `Fin 4, t = 1` (`3 * 1 < 4` holds),
two Byzantine parties `F = {2, 3}` cause honest parties `0` and `1` to decide `false` and `true`
respectively in iteration `1`. -/
theorem fmBA_agreement_drop_fault_bound :
    ∃ (F : Finset (Fin 4)) (t : ℕ) (coinStrat : ℕ → (Fin 4 → BAState) → PMF (Fin 4 → Bool))
      (strat : BAStrategy (Fin 4)) (inp : Fin 4 → Bool) (r : ℕ) (st : Fin 4 → BAState)
      (i j : Fin 4) (d₁ d₂ : Bool),
      3 * t < Fintype.card (Fin 4) ∧
      st ∈ (baRun F t coinStrat strat inp r).support ∧
      i ∉ F ∧ j ∉ F ∧
      (st i).decided = some d₁ ∧ (st j).decided = some d₂ ∧
      ¬ (F.card ≤ t) ∧
      ¬ (d₁ = d₂ ∧ InAgreement F d₁ st) := by
  let F : Finset (Fin 4) := {2, 3}
  let strat : BAStrategy (Fin 4) :=
    ⟨fun _ _ _ k => decide (k = 1), fun _ _ _ _ k => decide (k = 1),
      fun _ _ _ _ k => decide (k = 1)⟩
  let inp : Fin 4 → Bool := ![false, true, false, false]
  let coinStrat : ℕ → (Fin 4 → BAState) → PMF (Fin 4 → Bool) := fun _ _ => PMF.pure (fun _ => false)
  let st := iterStep F 1 strat 0 (fun _ => false) (initBAState inp)
  refine ⟨F, 1, coinStrat, strat, inp, 1, st, 0, 1, false, true,
    by decide, ?_, by decide, by decide, by decide, by decide, by decide, fun h => by cases h.1⟩
  rw [baRun_succ, baRun_zero, PMF.pure_bind, PMF.pure_map, PMF.mem_support_pure_iff]

private theorem fmBA_validity_false_step {n : ℕ} (hn : 0 < n) (F : Finset (Fin n))
    (h0 : (⟨0, hn⟩ : Fin n) ∉ F)
    (hdec : (iterStep F 1 ⟨fun _ _ _ _ => false, fun _ _ _ _ _ => false,
      fun _ _ _ _ _ => false⟩ 0 (fun _ => false) (initBAState fun _ => true) ⟨0, hn⟩).decided =
      some false) :
    ∃ (coinStrat : ℕ → (Fin n → BAState) → PMF (Fin n → Bool)) (strat : BAStrategy (Fin n))
      (st : Fin n → BAState),
      st ∈ (baRun F 1 coinStrat strat (fun _ => true) 1).support ∧
      ¬ AllHonestDecidedBit F true st := by
  let strat : BAStrategy (Fin n) :=
    ⟨fun _ _ _ _ => false, fun _ _ _ _ _ => false, fun _ _ _ _ _ => false⟩
  let st := iterStep F 1 strat 0 (fun _ => false) (initBAState fun _ => true)
  refine ⟨fun _ _ => PMF.pure (fun _ => false), strat, st, ?_, fun hall => ?_⟩
  · rw [baRun_succ, baRun_zero, PMF.pure_bind, PMF.pure_map, PMF.mem_support_pure_iff]
  · have h1 := hall ⟨0, hn⟩ h0
    rw [hdec] at h1
    cases h1

/-- Necessity of `h3t : 3 * t < Fintype.card P` in `baRun_validity`: on `Fin 2, t = 1` with
`F = {1}` (`F.card ≤ 1`) and unanimous honest input `true`, the faulty sender drives honest `0`
below `t + 1 = 2` so `0` decides `false` in iteration `1`. -/
theorem fmBA_validity_drop_quorum_bound :
    ∃ (F : Finset (Fin 2)) (t : ℕ) (coinStrat : ℕ → (Fin 2 → BAState) → PMF (Fin 2 → Bool))
      (strat : BAStrategy (Fin 2)) (inp : Fin 2 → Bool) (b : Bool) (r : ℕ) (st : Fin 2 → BAState),
      F.card ≤ t ∧
      (∀ i ∉ F, inp i = b) ∧
      1 ≤ r ∧
      st ∈ (baRun F t coinStrat strat inp r).support ∧
      ¬ (3 * t < Fintype.card (Fin 2)) ∧
      ¬ AllHonestDecidedBit F b st := by
  obtain ⟨coinStrat, strat, st, hsupp, hnot⟩ :=
    fmBA_validity_false_step (n := 2) (by decide) {1} (by decide) (by decide)
  exact ⟨{1}, 1, coinStrat, strat, fun _ => true, true, 1, st,
    by decide, fun _ _ => rfl, le_rfl, hsupp, by decide, hnot⟩

/-- Necessity of `hF : F.card ≤ t` in `baRun_validity`: on `Fin 4, t = 1` (`3 * 1 < 4` holds) with
unanimous honest input `true` and two faulty parties `F = {2, 3}`, honest parties adopt a `false`
coin in `P_r` and decide `false` in `P_0`. -/
theorem fmBA_validity_drop_fault_bound :
    ∃ (F : Finset (Fin 4)) (t : ℕ) (coinStrat : ℕ → (Fin 4 → BAState) → PMF (Fin 4 → Bool))
      (strat : BAStrategy (Fin 4)) (inp : Fin 4 → Bool) (b : Bool) (r : ℕ) (st : Fin 4 → BAState),
      3 * t < Fintype.card (Fin 4) ∧
      (∀ i ∉ F, inp i = b) ∧
      1 ≤ r ∧
      st ∈ (baRun F t coinStrat strat inp r).support ∧
      ¬ (F.card ≤ t) ∧
      ¬ AllHonestDecidedBit F b st := by
  obtain ⟨coinStrat, strat, st, hsupp, hnot⟩ :=
    fmBA_validity_false_step (n := 4) (by decide) {2, 3} (by decide) (by decide)
  exact ⟨{2, 3}, 1, coinStrat, strat, fun _ => true, true, 1, st,
    by decide, fun _ _ => rfl, le_rfl, hsupp, by decide, hnot⟩

/-- Necessity of `1 ≤ r` in `baRun_validity`: at iteration `r = 0`, all honest parties are still
undecided in `initBAState inp`. -/
theorem fmBA_validity_drop_r_pos :
    ∃ (F : Finset (Fin 4)) (t : ℕ) (coinStrat : ℕ → (Fin 4 → BAState) → PMF (Fin 4 → Bool))
      (strat : BAStrategy (Fin 4)) (inp : Fin 4 → Bool) (b : Bool) (r : ℕ) (st : Fin 4 → BAState),
      3 * t < Fintype.card (Fin 4) ∧
      F.card ≤ t ∧
      (∀ i ∉ F, inp i = b) ∧
      st ∈ (baRun F t coinStrat strat inp r).support ∧
      ¬ (1 ≤ r) ∧
      ¬ AllHonestDecidedBit F b st := by
  let strat : BAStrategy (Fin 4) :=
    ⟨fun _ _ _ _ => false, fun _ _ _ _ _ => false, fun _ _ _ _ _ => false⟩
  let coinStrat : ℕ → (Fin 4 → BAState) → PMF (Fin 4 → Bool) := fun _ _ => PMF.pure (fun _ => false)
  refine ⟨{3}, 1, coinStrat, strat, fun _ => true, true, 0, initBAState (fun _ => true),
    by decide, by decide, fun _ _ => rfl, ?_, by decide, ?_⟩
  · rw [baRun_zero, PMF.mem_support_pure_iff]
  · intro hall
    have h0 := hall 0 (by decide)
    cases h0

/-- Necessity of `h3t : 3 * t < Fintype.card P` in `baRun_not_allHonestDecided_le`: on
`Fin 2, t = 1` with `F = {1}` (`F.card ≤ 1`) and a fair `1 / 2` common coin, the adversary prevents
honest `0` from deciding in iteration `1` regardless of the coin, giving `1 > 1 / 2`. -/
theorem fmBA_not_allHonestDecided_drop_quorum_bound :
    ∃ (F : Finset (Fin 2)) (t : ℕ) (coinStrat : ℕ → (Fin 2 → BAState) → PMF (Fin 2 → Bool))
      (p : ℝ≥0∞) (strat : BAStrategy (Fin 2)) (inp : Fin 2 → Bool) (r : ℕ),
      F.card ≤ t ∧
      (∀ k st, IsObliviousCommonCoin F p (coinStrat k st)) ∧
      ¬ (3 * t < Fintype.card (Fin 2)) ∧
      ¬ ((baRun F t coinStrat strat inp r).toOuterMeasure {st | ¬ AllHonestDecided F st} ≤
        (1 - p) ^ r) := by
  let F : Finset (Fin 2) := {1}
  let strat : BAStrategy (Fin 2) :=
    ⟨fun _ _ _ _ => true, fun _ _ _ _ _ => true, fun _ _ _ _ _ => false⟩
  refine ⟨F, 1, fun _ _ => commonCoinLaw (Fin 2), 1 / 2, strat, fun _ => true, 1,
    by decide, fun _ _ => commonCoin_isOblivious F, by decide, ?_⟩
  have hzero : (baRun F 1 (fun _ _ => commonCoinLaw (Fin 2)) strat (fun _ => true)
      1).toOuterMeasure {st | AllHonestDecided F st} = 0 :=
    toOuterMeasure_eq_zero_of_forall_notMem_support _ fun st hst hdec => by
      rw [baRun_succ, baRun_zero, PMF.pure_bind, PMF.mem_support_map_iff] at hst
      rcases hst with ⟨coin, _, rfl⟩
      set st₀ := initBAState (fun _ : Fin 2 => true)
      set st₁ := stepPr F 1 (strat.byzPr 0 st₀) coin st₀
      have hpr : st₁ 0 = ⟨true, none⟩ := by
        have hc : countOnes F (strat.byzPr 0 st₀) st₀ 0 = 2 := by decide
        simp only [st₁, stepPr, st₀, initBAState, hc, show ¬ (2 < 1 + 1) by decide,
          show ¬ (2 < Fintype.card (Fin 2) - 1) by decide, ↓reduceIte]
      set st₂ := stepP0 F 1 (strat.byzP0 0 st₀ coin) st₁
      have hp0 : st₂ 0 = ⟨true, none⟩ := by
        have hc : countOnes F (strat.byzP0 0 st₀ coin) st₁ 0 = 2 := by
          have hf : (Finset.univ.filter fun s : Fin 2 =>
              distInbox F (strat.byzP0 0 st₀ coin) st₁ 0 s = true) = Finset.univ := by
            ext s
            fin_cases s <;> simp [distInbox, F, strat, hpr, BAState.effectiveBit]
          simp only [countOnes, hf]
          decide
        simp only [st₂, stepP0, hpr, hc, show ¬ (2 < 1 + 1) by decide,
          show ¬ (2 < Fintype.card (Fin 2) - 1) by decide, ↓reduceIte]
      have hc1 : countOnes F (strat.byzP1 0 st₀ coin) st₂ 0 = 1 := by
        have hf : (Finset.univ.filter fun s : Fin 2 =>
            distInbox F (strat.byzP1 0 st₀ coin) st₂ 0 s = true) = {0} := by
          ext s
          fin_cases s <;> simp [distInbox, F, strat, hp0, BAState.effectiveBit]
        simp only [countOnes, hf]
        decide
      have hd := hdec 0 (by decide)
      change (stepP1 F 1 (strat.byzP1 0 st₀ coin) st₂ 0).decided.isSome = true at hd
      simp only [stepP1, hp0, hc1, show 1 < 1 + 1 by decide, ↓reduceIte, Option.isSome_none,
        Bool.false_eq_true] at hd
  have hcomp := toOuterMeasure_compl (baRun F 1 (fun _ _ => commonCoinLaw (Fin 2)) strat
    (fun _ => true) 1) {st | AllHonestDecided F st}
  rw [hzero, tsub_zero] at hcomp
  rw [show {st | ¬ AllHonestDecided F st} = {st | AllHonestDecided F st}ᶜ from rfl, hcomp]
  have hlt : (1 - (1 / 2 : ℝ≥0∞)) ^ 1 < 1 := by
    ennreal_to_real
    norm_num
  exact not_le_of_gt hlt

/-- Necessity of `hF : F.card ≤ t` in `baRun_not_allHonestDecided_le`: on `Fin 4, t = 1` with a
fair `1 / 2` common coin, two faulty parties `F = {2, 3}` hold honest `{0, 1}` undecided with
probability `1 > 1 / 2`. -/
theorem fmBA_not_allHonestDecided_drop_fault_bound :
    ∃ (F : Finset (Fin 4)) (t : ℕ) (coinStrat : ℕ → (Fin 4 → BAState) → PMF (Fin 4 → Bool))
      (p : ℝ≥0∞) (strat : BAStrategy (Fin 4)) (inp : Fin 4 → Bool) (r : ℕ),
      3 * t < Fintype.card (Fin 4) ∧
      (∀ k st, IsObliviousCommonCoin F p (coinStrat k st)) ∧
      ¬ (F.card ≤ t) ∧
      ¬ ((baRun F t coinStrat strat inp r).toOuterMeasure {st | ¬ AllHonestDecided F st} ≤
        (1 - p) ^ r) := by
  refine ⟨{2, 3}, 1, fun _ _ => commonCoinLaw (Fin 4), 1 / 2, fmTwoFaultStallStrat, fmTwoFaultInp,
    1, by decide, fun _ _ => commonCoin_isOblivious {2, 3}, by decide, ?_⟩
  rw [fmBA_twoFault_prob_one 1]
  have hlt : (1 - (1 / 2 : ℝ≥0∞)) ^ 1 < 1 := by
    ennreal_to_real
    norm_num
  exact not_le_of_gt hlt

/-- Necessity of `hcoin` in `baRun_not_allHonestDecided_le`: on `Fin 4, t = 1` with `F = {3}`, a
deterministic split coin `![false, true, true, false]` fails `IsObliviousCommonCoin F (1 / 2)` and
keeps non-termination probability `1 > 1 / 2` after `r = 1` iteration. -/
theorem fmBA_not_allHonestDecided_drop_hcoin :
    ∃ (F : Finset (Fin 4)) (t : ℕ) (coinStrat : ℕ → (Fin 4 → BAState) → PMF (Fin 4 → Bool))
      (p : ℝ≥0∞) (strat : BAStrategy (Fin 4)) (inp : Fin 4 → Bool) (r : ℕ),
      3 * t < Fintype.card (Fin 4) ∧
      F.card ≤ t ∧
      ¬ (∀ k st, IsObliviousCommonCoin F p (coinStrat k st)) ∧
      ¬ ((baRun F t coinStrat strat inp r).toOuterMeasure {st | ¬ AllHonestDecided F st} ≤
        (1 - p) ^ r) := by
  refine ⟨{3}, 1, fun _ _ => PMF.pure fmFixedCoin, 1 / 2, fmFixedStrat, fmFixedInp, 1,
    by decide, by decide, ?_, ?_⟩
  · intro h
    have h0 := h 0 (initBAState fmFixedInp) false
    rw [PMF.toOuterMeasure_pure_apply] at h0
    have hnot : fmFixedCoin ∉ {c : Fin 4 → Bool | ∀ i ∉ ({3} : Finset (Fin 4)), c i = false} := by
      intro hc
      have h1 := hc 1 (by decide)
      cases h1
    simp only [hnot, ↓reduceIte, nonpos_iff_eq_zero] at h0
    exact absurd h0 (by simp)
  · rw [fmBA_fixed_prob_one 1]
    have hlt : (1 - (1 / 2 : ℝ≥0∞)) ^ 1 < 1 := by
      ennreal_to_real
      norm_num
    exact not_le_of_gt hlt

/-- Necessity of `hp : 0 < p` in `tendsto_baRun_not_allHonestDecided`: at `p = 0`,
`IsObliviousCommonCoin F 0` holds vacuously for the fixed split coin, leaving honest parties
undecided with probability `1` for every `r`. -/
theorem fmBA_tendsto_not_allHonestDecided_drop_pos :
    ∃ (F : Finset (Fin 4)) (t : ℕ) (coinStrat : ℕ → (Fin 4 → BAState) → PMF (Fin 4 → Bool))
      (p : ℝ≥0∞) (strat : BAStrategy (Fin 4)) (inp : Fin 4 → Bool),
      3 * t < Fintype.card (Fin 4) ∧
      F.card ≤ t ∧
      (∀ k st, IsObliviousCommonCoin F p (coinStrat k st)) ∧
      ¬ (0 < p) ∧
      ¬ Tendsto (fun r => (baRun F t coinStrat strat inp r).toOuterMeasure
        {st | ¬ AllHonestDecided F st}) atTop (nhds 0) := by
  refine ⟨{3}, 1, fun _ _ => PMF.pure fmFixedCoin, 0, fmFixedStrat, fmFixedInp,
    by decide, by decide, fun _ _ _ => bot_le, by simp, ?_⟩
  intro hlim
  have hconst : (fun r => (baRun ({3} : Finset (Fin 4)) 1 (fun _ _ => PMF.pure fmFixedCoin)
      fmFixedStrat fmFixedInp r).toOuterMeasure
      {st | ¬ AllHonestDecided ({3} : Finset (Fin 4)) st}) = fun _ => 1 :=
    funext fmBA_fixed_prob_one
  rw [hconst] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Necessity of `hF : F.card ≤ t` in `expectedIterations_le`: on `Fin 4, t = 1` with a fair
`1 / 2` common coin, two faulty parties `F = {2, 3}` stall termination indefinitely so
`expectedIterations = ⊤ > (1 / 2)⁻¹`. -/
theorem fmBA_expectedIterations_drop_fault_bound :
    ∃ (F : Finset (Fin 4)) (t : ℕ) (coinStrat : ℕ → (Fin 4 → BAState) → PMF (Fin 4 → Bool))
      (p : ℝ≥0∞) (strat : BAStrategy (Fin 4)) (inp : Fin 4 → Bool),
      3 * t < Fintype.card (Fin 4) ∧
      (∀ k st, IsObliviousCommonCoin F p (coinStrat k st)) ∧
      ¬ (F.card ≤ t) ∧
      ¬ (expectedIterations F t coinStrat strat inp ≤ p⁻¹) := by
  refine ⟨{2, 3}, 1, fun _ _ => commonCoinLaw (Fin 4), 1 / 2, fmTwoFaultStallStrat, fmTwoFaultInp,
    by decide, fun _ _ => commonCoin_isOblivious {2, 3}, by decide, ?_⟩
  rw [expectedIterations_eq]
  simp only [fmBA_twoFault_prob_one]
  have htop : (∑' _ : ℕ, (1 : ℝ≥0∞)) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
  rw [htop]
  have hfin : ((1 / 2 : ℝ≥0∞)⁻¹) < ⊤ := by
    simp only [one_div, inv_inv]
    exact ENNReal.ofNat_lt_top
  exact not_le_of_gt hfin

/-- Necessity of `hcoin` in `expectedIterations_le`: on `Fin 4, t = 1` with `F = {3}`, the
deterministic split coin fails `IsObliviousCommonCoin F (1 / 2)` and stalls forever, yielding
`expectedIterations = ⊤ > (1 / 2)⁻¹`. -/
theorem fmBA_expectedIterations_drop_hcoin :
    ∃ (F : Finset (Fin 4)) (t : ℕ) (coinStrat : ℕ → (Fin 4 → BAState) → PMF (Fin 4 → Bool))
      (p : ℝ≥0∞) (strat : BAStrategy (Fin 4)) (inp : Fin 4 → Bool),
      3 * t < Fintype.card (Fin 4) ∧
      F.card ≤ t ∧
      ¬ (∀ k st, IsObliviousCommonCoin F p (coinStrat k st)) ∧
      ¬ (expectedIterations F t coinStrat strat inp ≤ p⁻¹) := by
  refine ⟨{3}, 1, fun _ _ => PMF.pure fmFixedCoin, 1 / 2, fmFixedStrat, fmFixedInp,
    by decide, by decide, ?_, ?_⟩
  · intro h
    have h0 := h 0 (initBAState fmFixedInp) false
    rw [PMF.toOuterMeasure_pure_apply] at h0
    have hnot : fmFixedCoin ∉ {c : Fin 4 → Bool | ∀ i ∉ ({3} : Finset (Fin 4)), c i = false} := by
      intro hc
      have h1 := hc 1 (by decide)
      cases h1
    simp only [hnot, ↓reduceIte, nonpos_iff_eq_zero] at h0
    exact absurd h0 (by simp)
  · rw [expectedIterations_eq]
    simp only [fmBA_fixed_prob_one]
    have htop : (∑' _ : ℕ, (1 : ℝ≥0∞)) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    rw [htop]
    have hfin : ((1 / 2 : ℝ≥0∞)⁻¹) < ⊤ := by
      simp only [one_div, inv_inv]
      exact ENNReal.ofNat_lt_top
    exact not_le_of_gt hfin

end CslibFrontierTests.HypothesisTightness
