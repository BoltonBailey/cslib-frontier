/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT.Model
import CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT.Safety

/-!
# Hypothesis-Tightness Counterexamples: PBFT Byzantine Quorum Safety

Kernel-checked necessity counterexamples showing that dropping each structural hypothesis of the
flagship PBFT safety theorems in
`CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT.Safety` (while keeping all remaining
hypotheses intact) breaks safety on concrete finite executions.

## Mapping from flagship theorems to counterexamples

* `preparedCert_unique_idealAuth`:
  * Drop `hn : 3 * f < Fintype.card P`: `pbft_preparedCert_drop_quorum_bound` (`Fin 3`, `f = 1`,
    `F = {0}`, 4-step trace producing conflicting prepared certificates in view `0`, slot `0`).
  * Drop `hF : F.card ≤ f`: `pbft_preparedCert_drop_fault_bound` (`Fin 4`, `f = 1`, `F = {0, 1}`,
    6-step trace producing conflicting prepared certificates in view `0`, slot `0`).
  * Drop `hst : PBFTReachable primary f F st`: `pbft_preparedCert_drop_reachable` (`Fin 4`,
    `f = 1`, `F = ∅`, synthetic conflicting network state).
* `committedLocal_preserves_higher_prepared_idealAuth`:
  * Drop `hF : F.card ≤ f`: `pbft_committedLocal_drop_fault_bound` (`Fin 4`, `f = 1`, `F = {0, 1}`,
    10-step trace where honest `2` commits `some false` in view `0` while `some true` prepares).
  * Drop `hst : PBFTReachable primary f F st`: `pbft_committedLocal_drop_reachable` (`Fin 4`,
    `f = 1`, `F = ∅`, synthetic state where honest `0` locally commits `some false` while
    `some true` holds a valid prepared certificate in view `0`).
  * Drop `v ≤ v'`: `pbft_committedLocal_drop_view_le` (`Fin 4`, `f = 1`, `F = {0}`, view-`0`
    uncommitted prepared certificate overridden by a view-`1` commit).
  * Note: dropping `hn : 3 * f < Fintype.card P` is already covered by `exists_pbft_splitBrain_fin3`
    in `PBFT/Liveness.lean` and `fin3_splitBrain_divergent_smr_states` in
    `CslibFrontierTests/Computability/Distributed/ByzantineQuorum.lean` and is omitted here to avoid
    duplication.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

open Cslib.Distributed.ByzantineQuorum

private def rrPrimary (n : ℕ) (hn : 0 < n) (v : ℕ) : Fin n :=
  ⟨v % n, Nat.mod_lt v hn⟩

/-- Necessity of `hn : 3 * f < Fintype.card P` in `preparedCert_unique_idealAuth`: on `Fin 3` with
`f = 1` and Byzantine primary `F = {0}` (`F.card ≤ 1`), a 4-step reachable trace produces valid
prepared certificates for `some false` and `some true` in view `0`, slot `0`. -/
theorem pbft_preparedCert_drop_quorum_bound :
    ∃ (primary : ℕ → Fin 3) (F : Finset (Fin 3)) (st : PBFTState (Fin 3) Bool)
      (c₁ c₂ : PreparedCert (Fin 3) Bool),
      F.card ≤ 1 ∧ PBFTReachable primary 1 F st ∧
      c₁.ValidIn primary 1 st.network ∧ c₂.ValidIn primary 1 st.network ∧
      c₁.view = c₂.view ∧ c₁.slot = c₂.slot ∧
      ¬ (3 * 1 < Fintype.card (Fin 3)) ∧ c₁.val ≠ c₂.val := by
  let primary := rrPrimary 3 (by decide)
  let F : Finset (Fin 3) := {0}
  let acts : List (PBFTAction (Fin 3) Bool) :=
    [ PBFTAction.byzSend (PBFTMsg.prePrepare 0 0 (some false))
    , PBFTAction.byzSend (PBFTMsg.prePrepare 0 0 (some true))
    , PBFTAction.acceptPrePrepare 1 0 0 (some false)
    , PBFTAction.acceptPrePrepare 2 0 0 (some true) ]
  let st := acts.foldl (pbftStep primary 1 F) (initPBFTState (Fin 3) Bool)
  let c₁ : PreparedCert (Fin 3) Bool := ⟨0, 0, some false, {1}⟩
  let c₂ : PreparedCert (Fin 3) Bool := ⟨0, 0, some true, {2}⟩
  refine ⟨primary, F, st, c₁, c₂, by decide, PBFTReachable.init.foldl_steps acts,
    ?_, ?_, rfl, rfl, by decide, by decide⟩
  · decide
  · decide

/-- Necessity of `hF : F.card ≤ f` in `preparedCert_unique_idealAuth`: on `Fin 4` with `f = 1`
(`3 * 1 < 4` holds) and two Byzantine replicas `F = {0, 1}`, a 6-step reachable trace produces
valid prepared certificates for `some false` and `some true` in view `0`, slot `0`. -/
theorem pbft_preparedCert_drop_fault_bound :
    ∃ (primary : ℕ → Fin 4) (F : Finset (Fin 4)) (st : PBFTState (Fin 4) Bool)
      (c₁ c₂ : PreparedCert (Fin 4) Bool),
      3 * 1 < Fintype.card (Fin 4) ∧ PBFTReachable primary 1 F st ∧
      c₁.ValidIn primary 1 st.network ∧ c₂.ValidIn primary 1 st.network ∧
      c₁.view = c₂.view ∧ c₁.slot = c₂.slot ∧
      ¬ (F.card ≤ 1) ∧ c₁.val ≠ c₂.val := by
  let primary := rrPrimary 4 (by decide)
  let F : Finset (Fin 4) := {0, 1}
  let acts : List (PBFTAction (Fin 4) Bool) :=
    [ PBFTAction.byzSend (PBFTMsg.prePrepare 0 0 (some false))
    , PBFTAction.byzSend (PBFTMsg.prePrepare 0 0 (some true))
    , PBFTAction.byzSend (PBFTMsg.prepare 0 0 (some false) 1)
    , PBFTAction.byzSend (PBFTMsg.prepare 0 0 (some true) 1)
    , PBFTAction.acceptPrePrepare 2 0 0 (some false)
    , PBFTAction.acceptPrePrepare 3 0 0 (some true) ]
  let st := acts.foldl (pbftStep primary 1 F) (initPBFTState (Fin 4) Bool)
  let c₁ : PreparedCert (Fin 4) Bool := ⟨0, 0, some false, {1, 2}⟩
  let c₂ : PreparedCert (Fin 4) Bool := ⟨0, 0, some true, {1, 3}⟩
  refine ⟨primary, F, st, c₁, c₂, by decide, PBFTReachable.init.foldl_steps acts,
    ?_, ?_, rfl, rfl, by decide, by decide⟩
  · decide
  · decide

/-- Necessity of `hst : PBFTReachable primary f F st` in `preparedCert_unique_idealAuth`: on
`Fin 4` with `f = 1` and `F = ∅` (both quorum and fault bounds hold), a synthetic unreachable
network log can carry valid conflicting prepared certificates. -/
theorem pbft_preparedCert_drop_reachable :
    ∃ (primary : ℕ → Fin 4) (F : Finset (Fin 4)) (st : PBFTState (Fin 4) Bool)
      (c₁ c₂ : PreparedCert (Fin 4) Bool),
      3 * 1 < Fintype.card (Fin 4) ∧ F.card ≤ 1 ∧
      c₁.ValidIn primary 1 st.network ∧ c₂.ValidIn primary 1 st.network ∧
      c₁.view = c₂.view ∧ c₁.slot = c₂.slot ∧
      ¬ PBFTReachable primary 1 F st ∧ c₁.val ≠ c₂.val := by
  let primary := rrPrimary 4 (by decide)
  let F : Finset (Fin 4) := ∅
  let net : Finset (PBFTMsg (Fin 4) Bool) :=
    { PBFTMsg.prePrepare 0 0 (some false), PBFTMsg.prePrepare 0 0 (some true)
    , PBFTMsg.prepare 0 0 (some false) 1, PBFTMsg.prepare 0 0 (some false) 2
    , PBFTMsg.prepare 0 0 (some true) 1, PBFTMsg.prepare 0 0 (some true) 2 }
  let st : PBFTState (Fin 4) Bool := { initPBFTState (Fin 4) Bool with network := net }
  let c₁ : PreparedCert (Fin 4) Bool := ⟨0, 0, some false, {1, 2}⟩
  let c₂ : PreparedCert (Fin 4) Bool := ⟨0, 0, some true, {1, 2}⟩
  have hc₁ : c₁.ValidIn primary 1 st.network := by decide
  have hc₂ : c₂.ValidIn primary 1 st.network := by decide
  refine ⟨primary, F, st, c₁, c₂, by decide, by decide, hc₁, hc₂, rfl, rfl, ?_, by decide⟩
  intro hreach
  have heq := preparedCert_unique_idealAuth (by decide) (by decide) hreach hc₁ hc₂ rfl rfl
  exact absurd heq (by decide)

/-- Necessity of `hst : PBFTReachable primary f F st` in
`committedLocal_preserves_higher_prepared_idealAuth`: on `Fin 4` with `f = 1` and `F = ∅` (both
quorum and fault bounds hold), a synthetic unreachable state can combine a local commit of
`some false` at honest replica `0` with a valid prepared certificate for `some true` in view `0`. -/
theorem pbft_committedLocal_drop_reachable :
    ∃ (primary : ℕ → Fin 4) (F : Finset (Fin 4)) (st : PBFTState (Fin 4) Bool)
      (i₀ : Fin 4) (v v' s : ℕ) (val : Option Bool) (c' : PreparedCert (Fin 4) Bool),
      3 * 1 < Fintype.card (Fin 4) ∧ F.card ≤ 1 ∧ i₀ ∉ F ∧
      CommittedLocal st i₀ v s val ∧ v ≤ v' ∧ c'.ValidIn primary 1 st.network ∧
      c'.view = v' ∧ c'.slot = s ∧ ¬ PBFTReachable primary 1 F st ∧ c'.val ≠ val := by
  let primary := rrPrimary 4 (by decide)
  let F : Finset (Fin 4) := ∅
  let net : Finset (PBFTMsg (Fin 4) Bool) :=
    { PBFTMsg.prePrepare 0 0 (some true)
    , PBFTMsg.prepare 0 0 (some true) 1
    , PBFTMsg.prepare 0 0 (some true) 2 }
  let r₀ : ReplicaState (Fin 4) Bool :=
    { (initPBFTState (Fin 4) Bool).replicas 0 with committed := {⟨0, 0, some false⟩} }
  let st : PBFTState (Fin 4) Bool :=
    ⟨net, Function.update (initPBFTState (Fin 4) Bool).replicas 0 r₀⟩
  let c' : PreparedCert (Fin 4) Bool := ⟨0, 0, some true, {1, 2}⟩
  have hcom : CommittedLocal st 0 0 0 (some false) := by decide
  have hc' : c'.ValidIn primary 1 st.network := by decide
  refine ⟨primary, F, st, 0, 0, 0, 0, some false, c', by decide, by decide, by decide, hcom,
    le_rfl, hc', rfl, rfl, ?_, by decide⟩
  intro hreach
  have heq := committedLocal_preserves_higher_prepared_idealAuth (by decide) (by decide) hreach
    (by decide) hcom le_rfl hc' rfl rfl
  exact absurd heq (by decide)

/-- Necessity of `hF : F.card ≤ f` in `committedLocal_preserves_higher_prepared_idealAuth`: on
`Fin 4` with `f = 1` (`3 * 1 < 4`) and two faulty replicas `F = {0, 1}`, honest replica `2 ∉ F`
commits `(0, 0, some false)` while a conflicting prepared certificate for `some true` is valid in
view `0`. -/
theorem pbft_committedLocal_drop_fault_bound :
    ∃ (primary : ℕ → Fin 4) (F : Finset (Fin 4)) (st : PBFTState (Fin 4) Bool)
      (i₀ : Fin 4) (v v' s : ℕ) (val : Option Bool) (c' : PreparedCert (Fin 4) Bool),
      3 * 1 < Fintype.card (Fin 4) ∧ PBFTReachable primary 1 F st ∧ i₀ ∉ F ∧
      CommittedLocal st i₀ v s val ∧ v ≤ v' ∧ c'.ValidIn primary 1 st.network ∧
      c'.view = v' ∧ c'.slot = s ∧ ¬ (F.card ≤ 1) ∧ c'.val ≠ val := by
  let primary := rrPrimary 4 (by decide)
  let F : Finset (Fin 4) := {0, 1}
  let c₁ : PreparedCert (Fin 4) Bool := ⟨0, 0, some false, {1, 2}⟩
  let c₂ : PreparedCert (Fin 4) Bool := ⟨0, 0, some true, {1, 3}⟩
  let acts : List (PBFTAction (Fin 4) Bool) :=
    [ PBFTAction.byzSend (PBFTMsg.prePrepare 0 0 (some false))
    , PBFTAction.byzSend (PBFTMsg.prePrepare 0 0 (some true))
    , PBFTAction.byzSend (PBFTMsg.prepare 0 0 (some false) 1)
    , PBFTAction.byzSend (PBFTMsg.prepare 0 0 (some true) 1)
    , PBFTAction.acceptPrePrepare 2 0 0 (some false)
    , PBFTAction.acceptPrePrepare 3 0 0 (some true)
    , PBFTAction.completePrepare 2 c₁
    , PBFTAction.byzSend (PBFTMsg.commit 0 0 (some false) 0)
    , PBFTAction.byzSend (PBFTMsg.commit 0 0 (some false) 1)
    , PBFTAction.completeCommit 2 c₁ {0, 1, 2} ]
  let st := acts.foldl (pbftStep primary 1 F) (initPBFTState (Fin 4) Bool)
  refine ⟨primary, F, st, 2, 0, 0, 0, some false, c₂, by decide,
    PBFTReachable.init.foldl_steps acts, by decide, ?_, le_rfl, ?_, rfl, rfl, by decide,
    by decide⟩
  · decide
  · decide

/-- Necessity of `v ≤ v'` in `committedLocal_preserves_higher_prepared_idealAuth`: on `Fin 4` with
`f = 1` and `F = {0}` (both `3 * f < n` and `F.card ≤ f` hold), an uncommitted prepared certificate
for `some false` in view `0` can be overridden by a view-`1` commit of `some true` at slot `0`. -/
theorem pbft_committedLocal_drop_view_le :
    ∃ (primary : ℕ → Fin 4) (F : Finset (Fin 4)) (st : PBFTState (Fin 4) Bool)
      (i₀ : Fin 4) (v v' s : ℕ) (val : Option Bool) (c' : PreparedCert (Fin 4) Bool),
      3 * 1 < Fintype.card (Fin 4) ∧ F.card ≤ 1 ∧ PBFTReachable primary 1 F st ∧ i₀ ∉ F ∧
      CommittedLocal st i₀ v s val ∧ c'.ValidIn primary 1 st.network ∧
      c'.view = v' ∧ c'.slot = s ∧ ¬ (v ≤ v') ∧ c'.val ≠ val := by
  let primary := rrPrimary 4 (by decide)
  let F : Finset (Fin 4) := {0}
  let c₀ : PreparedCert (Fin 4) Bool := ⟨0, 0, some false, {1, 2}⟩
  let vset₁ : Finset (ViewChangeMsg (Fin 4) Bool) := {⟨1, 1, ∅⟩, ⟨1, 2, ∅⟩, ⟨1, 3, ∅⟩}
  let c₁ : PreparedCert (Fin 4) Bool := ⟨1, 0, some true, {2, 3}⟩
  let acts : List (PBFTAction (Fin 4) Bool) :=
    [ PBFTAction.byzSend (PBFTMsg.prePrepare 0 0 (some false))
    , PBFTAction.acceptPrePrepare 1 0 0 (some false)
    , PBFTAction.acceptPrePrepare 2 0 0 (some false)
    , PBFTAction.startViewChange 1 1
    , PBFTAction.startViewChange 2 1
    , PBFTAction.startViewChange 3 1
    , PBFTAction.formNewView 1 vset₁
    , PBFTAction.enterNewView 2 1 vset₁ ∅
    , PBFTAction.enterNewView 3 1 vset₁ ∅
    , PBFTAction.propose 1 0 (some true)
    , PBFTAction.acceptPrePrepare 2 1 0 (some true)
    , PBFTAction.acceptPrePrepare 3 1 0 (some true)
    , PBFTAction.completePrepare 1 c₁
    , PBFTAction.completePrepare 2 c₁
    , PBFTAction.completePrepare 3 c₁
    , PBFTAction.completeCommit 1 c₁ {1, 2, 3} ]
  let st := acts.foldl (pbftStep primary 1 F) (initPBFTState (Fin 4) Bool)
  refine ⟨primary, F, st, 1, 1, 0, 0, some true, c₀, by decide, by decide,
    PBFTReachable.init.foldl_steps acts, by decide, ?_, ?_, rfl, rfl, by omega, by decide⟩
  · decide
  · decide

end CslibFrontierTests.HypothesisTightness
