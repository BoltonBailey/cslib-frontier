/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.Cooperative.MulticastLowerBounds
import Mathlib.Tactic.NormNum

/-!
# Multicast Cost Sharing Lower Bounds: Checked Witnesses

Kernel-checked witnesses exercising `CslibFrontier.GameTheory.Cooperative.MulticastLowerBounds`:

1. **Theorem 14.1 (`disjointnessMulticast`, `SH` randomized & deterministic lower bounds):**
   - Concrete `n = 3, m = 3` (`|P| = 9` receivers, `3 = |P| / 3` separating bridge links):
     - Exact disjointness separation: disjoint inputs `(x₀, y₀)` yield `serviced = ∅` and
       `disjointnessShBit = false`, while intersecting inputs `(x₁, y₁)` serve Bob's bottom
       receiver (`disjointnessShBit = true`).
     - Bridge link count (`(disjointnessBridgeLinks 3).card = 3`) and separation of all Alice
       upstream receivers from all Bob downstream receivers across every bridge link.
     - Concrete public-coin, private-coin, and deterministic lower bounds.
2. **Theorem 14.2 (`MC` bidirectional `2`-message and `Ω(diam(T))`-round lower bounds):**
   - Concrete upward and downward dependency witnesses on `twoLinkMC`.
   - Concrete diameter-`6` (`d = 3`) two-branch instance `vBranchMulticast 3`: reachability within
     `6` hops for all pairs, and `6 ≤ r` synchronous round lower bound for any synchronous protocol
     computing `MC`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.GameTheory.MulticastLowerBounds

open Cslib Cslib.GameTheory Cslib.Communication

/-! ### 1. Theorem 14.1 witnesses (`disjointnessMulticast 3 3`) -/

example :
    (disjointnessBridgeLinks 3).card = 3 ∧
    ∀ v ∈ disjointnessBridgeLinks 3,
      (∀ i : Fin 3, (disjointnessMulticast 3 3).loc (Sum.inl i) ∉
        (disjointnessMulticast 3 3).tree.subtreeNodes v) ∧
      (∀ p : Fin 3 × Bool, (disjointnessMulticast 3 3).loc (Sum.inr p) ∈
        (disjointnessMulticast 3 3).tree.subtreeNodes v) :=
  ⟨disjointnessBridgeLinks_card 3, fun _ hv => disjointnessBridgeLinks_separates 3 3 hv⟩

/-- Concrete disjoint vs. intersecting separation on `disjointnessMulticast 3 3`:
- Disjoint `(![true, false, false], ![false, true, false])`: `shMechanism.serviced = ∅`,
  `disjointnessShBit = false`.
- Intersecting `(![false, true, false], ![false, true, false])`: Bob's bottom receiver is served,
  `disjointnessShBit = true`. -/
example :
    let x₀ : BitString 3 := ![true, false, false]
    let y₀ : BitString 3 := ![false, true, false]
    let x₁ : BitString 3 := ![false, true, false]
    let y₁ : BitString 3 := ![false, true, false]
    (disjointnessMulticast 3 3).shMechanism.serviced (disjointnessBidProfile 3 x₀ y₀) = ∅ ∧
    disjointnessShBit 3 3 (by decide) x₀ y₀ = false ∧
    Sum.inr (⟨0, by decide⟩, false) ∈
      (disjointnessMulticast 3 3).shMechanism.serviced (disjointnessBidProfile 3 x₁ y₁) ∧
    disjointnessShBit 3 3 (by decide) x₁ y₁ = true := by
  intro x₀ y₀ x₁ y₁
  have hdisj0 : disjointness x₀ y₀ = true := by decide
  have hdisj1 : disjointness x₁ y₁ = false := by decide
  refine ⟨(disjointnessMulticast_shMechanism_serviced_eq_empty_iff (by decide) x₀ y₀).mpr hdisj0,
    ?_, (mem_disjointnessMulticast_shMechanism_serviced_iff (by decide) x₁ y₁).mpr hdisj1, ?_⟩
  · rw [disjointnessShBit_eq_not_disjointness, hdisj0]; rfl
  · rw [disjointnessShBit_eq_not_disjointness, hdisj1]; rfl

/-- Concrete public-coin, private-coin, and deterministic lower bounds on
`disjointnessMulticast 8192 8192` (`|P| = 24576`, `8192` separating bridge links). -/
example :
    (8192 : ℕ∞) ≤ 2 ^ 16 * PublicCoin.ecomplexityFun (1 / 3)
      (disjointnessShBit 8192 8192 (by decide)) + 2 ^ 12 ∧
    (8192 : ℕ∞) ≤ 2 ^ 16 * PrivateCoin.ecomplexityFun (1 / 3)
      (disjointnessShBit 8192 8192 (by decide)) + 2 ^ 12 ∧
    (8193 : ℕ∞) ≤ Protocol.ecomplexityFun (disjointnessShBit 8192 8192 (by decide)) :=
  ⟨PublicCoin.le_mul_ecomplexityFun_disjointnessMulticast_shServiced (by decide),
   PrivateCoin.le_mul_ecomplexityFun_disjointnessMulticast_shServiced (by decide),
   by
     have h := Protocol.le_ecomplexityFun_disjointnessMulticast_shServiced
       (n := 8192) (m := 8192) (by decide)
     norm_num at h
     exact h⟩

/-! ### 2. Theorem 14.2 witnesses (bidirectional messages and `diam(T)` rounds) -/

example :
    (∃ b₀ b₁ : Bool → ℝ,
      b₀ false = b₁ false ∧
      false ∉ twoLinkMC.mcMechanism.serviced b₀ ∧
      false ∈ twoLinkMC.mcMechanism.serviced b₁) ∧
    (∃ b₀ b₁ : Bool → ℝ,
      b₀ true = b₁ true ∧
      true ∉ twoLinkMC.mcMechanism.serviced b₀ ∧
      true ∈ twoLinkMC.mcMechanism.serviced b₁) :=
  ⟨⟨fun j => if j = false then 1 / 2 else 0, fun j => if j = false then 1 / 2 else 1,
     mc_requires_upward_info⟩,
   ⟨fun j => if j = true then 1 / 2 else 0, fun j => if j = true then 1 / 2 else 1,
     mc_requires_downward_info⟩⟩

/-- Concrete diameter-`6` (`d = 3`) two-branch multicast tree: every pair of nodes is within `6`
hops, and any synchronous protocol computing `MC` on `vBranchMulticast 3` needs at least `6`
rounds. -/
example {State Msg : Type*} (P : SyncTreeProtocol (vBranchTree 3) ℝ State Msg Bool) {r : ℕ}
    (hcorrect : ∀ (b : Bool → ℝ),
      let inp : VBranchNode 3 → ℝ := fun v =>
        if v = (vBranchMulticast 3 (by decide)).loc false then b false
        else if v = (vBranchMulticast 3 (by decide)).loc true then b true else 0
      P.runOutput inp r ((vBranchMulticast 3 (by decide)).loc false) =
        decide (false ∈ (vBranchMulticast 3 (by decide)).mcMechanism.serviced b)) :
    (∀ u v : VBranchNode 3, (vBranchTree 3).ReachableWithin 6 u v) ∧ 6 ≤ r :=
  ⟨fun u v => vBranchTree_reachableWithin_two_mul (by decide) u v,
   mc_syncRounds_ge_diam (by decide) P hcorrect⟩

end CslibFrontierTests.GameTheory.MulticastLowerBounds
