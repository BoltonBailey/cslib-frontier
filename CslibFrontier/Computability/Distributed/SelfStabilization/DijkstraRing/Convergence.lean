/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SelfStabilization.DijkstraRing.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Deadlock-freedom, circulation, and finite stabilization of Dijkstra's `K`-state token ring

This module proves deadlock-freedom, the two-plateau characterization of legitimate configurations,
closure under both daemons, exact `n`-step round-robin token circulation, and worst-case
finite-horizon convergence and self-stabilization for Dijkstra's `K`-state token ring under both
the simultaneous atomic-subset model (`dijkstraDistRing n K`, for `2 ≤ n ≤ K`) and the central
daemon (`dijkstraRing n K`, for `2 ≤ n`, `2 ≤ K`, `n - 1 ≤ K`, Note 1 on p. 644 of
[Dijkstra][Dijkstra1974]), using a discrepancy potential bounding steps between firings of the
bottom machine `0`.

## Main results

* `Cslib.Distributed.SelfStabilization.exists_dijkstraPrivileged`,
  `Cslib.Distributed.SelfStabilization.dijkstraRing_not_isTerminal`,
  `Cslib.Distributed.SelfStabilization.dijkstraDistRing_not_isTerminal`: deadlock-freedom on every
  configuration.
* `Cslib.Distributed.SelfStabilization.dijkstraPrivilegedSet_eq_singleton_iff`,
  `Cslib.Distributed.SelfStabilization.dijkstraPrivilegedSet_tokenConfig`,
  `Cslib.Distributed.SelfStabilization.dijkstraPrivilegedSet_step_of_eq_singleton`: explicit
  two-plateau characterization of unique-privilege configurations and one-step clockwise rotation
  of the privilege from `p` to `p + 1`.
* `Cslib.Distributed.SelfStabilization.dijkstraRing_legitimate_closed`,
  `Cslib.Distributed.SelfStabilization.dijkstraDistRing_tr_iff_dijkstraRing_of_legitimate`,
  `Cslib.Distributed.SelfStabilization.dijkstraDistRing_legitimate_closed`,
  `Cslib.Distributed.SelfStabilization.dijkstraRing_token_circulates`: closure of
  `DijkstraLegitimate` under central and simultaneous atomic-subset transitions, their coincidence
  on legitimate configurations, and exact `n`-step round-robin token circulation.
* `Cslib.Distributed.SelfStabilization.dijkstraDistRing_mTr_legitimate_of_le`,
  `Cslib.Distributed.SelfStabilization.dijkstraDistRing_selfStabilizing_of_le`,
  `Cslib.Distributed.SelfStabilization.dijkstraRing_mTr_legitimate_of_le`: original explicit
  `K * (n * (n - 1) / 2) + K` stabilization bounds for `2 ≤ n ≤ K` in the simultaneous
  atomic-subset and central-daemon models.
* `Cslib.Distributed.SelfStabilization.dijkstraRing_selfStabilizing_of_pred_le`: central-daemon
  self-stabilization for `n - 1 ≤ K` ([Dijkstra][Dijkstra1974], p. 644, Note 1).

## References

* [E. W. Dijkstra, *Self-stabilization in Spite of Distributed Control* (EWD391)][Dijkstra1973]
* [E. W. Dijkstra, *Self-stabilizing Systems in Spite of Distributed Control*][Dijkstra1974]
-/

public section

namespace Cslib.Distributed.SelfStabilization

open Cslib

/-! ### Modular `Fin` arithmetic helpers and deadlock-freedom -/

private theorem fin_add_one_val {n : ℕ} [NeZero n] (x : Fin n) :
    (x + 1).val = if x.val + 1 = n then 0 else x.val + 1 := by
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  split_ifs with h
  · simp [h]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem fin_add_one_ne_self {K : ℕ} [NeZero K] (hK : 2 ≤ K) (x : Fin K) :
    x + 1 ≠ x := fun h => by
  have hval := congrArg Fin.val h
  rw [fin_add_one_val] at hval
  split_ifs at hval <;> omega

private theorem eq_of_unprivileged_range {n K : ℕ} [NeZero n]
    {s : Fin n → Fin K} {a b : ℕ} (ha : a < n)
    (hunpriv : ∀ i : Fin n, a < i.val → i.val < b → ¬ dijkstraPrivileged s i) :
    ∀ i : Fin n, a ≤ i.val → i.val < b → s i = s ⟨a, ha⟩ := by
  intro ⟨k, hkn⟩ hka hkb
  dsimp only at hka hkb
  revert hkn hkb
  induction k, hka using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ k hka ih =>
    intro hkn hkb
    have hnot := hunpriv ⟨k + 1, hkn⟩ (by dsimp only; omega) hkb
    have hsub : (⟨k + 1, hkn⟩ : Fin n) - 1 = ⟨k, by omega⟩ := Fin.ext (by
      rw [Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne (by simp))]
      rfl)
    simp only [dijkstraPrivileged, Nat.succ_ne_zero, ↓reduceIte, not_not, hsub] at hnot
    exact hnot.trans (ih (by omega) (by omega))

/-- Every ring configuration has at least one privileged machine: if no machine `i > 0` differs
from its left neighbour, then all machines equal `s 0`, so bottom machine `0` is privileged. -/
theorem exists_dijkstraPrivileged {n K : ℕ} [NeZero n] (s : Fin n → Fin K) :
    ∃ i : Fin n, dijkstraPrivileged s i := by
  by_cases hall : ∀ i : Fin n, 0 < i.val → ¬ dijkstraPrivileged s i
  · have hconst := eq_of_unprivileged_range (b := n) (NeZero.pos n) fun i hi _ => hall i hi
    exact ⟨0, by
      simpa [dijkstraPrivileged] using
        (hconst ((0 : Fin n) - 1) (Nat.zero_le _) ((0 : Fin n) - 1).isLt).symm⟩
  · push Not at hall
    obtain ⟨i, _, hi⟩ := hall
    exact ⟨i, hi⟩

/-- Dijkstra's `K`-state ring has no terminal configurations under a central daemon. -/
theorem dijkstraRing_not_isTerminal {n K : ℕ} [NeZero n] [NeZero K]
    (s : Fin n → Fin K) : ¬ (dijkstraRing n K).IsTerminal s := fun hterm =>
  let ⟨i, hi⟩ := exists_dijkstraPrivileged s
  hterm i (dijkstraStep s i) ⟨hi, rfl⟩

/-- Dijkstra's `K`-state ring has no terminal configurations in the simultaneous atomic-subset
transition system `dijkstraDistRing n K`. -/
theorem dijkstraDistRing_not_isTerminal {n K : ℕ} [NeZero n] [NeZero K]
    (s : Fin n → Fin K) : ¬ (dijkstraDistRing n K).IsTerminal s := fun hterm =>
  let ⟨i, hi⟩ := exists_dijkstraPrivileged s
  hterm {i} (dijkstraDistStep s {i}) ⟨Finset.singleton_nonempty i, by simp [hi], rfl⟩

/-! ### Plateau characterization, closure, and round-robin circulation -/

/-- Explicit characterization of configurations whose unique privileged machine is `p`:
constant configurations when `p = 0`, and two-plateau configurations jumping at `p` when `p > 0`. -/
theorem dijkstraPrivilegedSet_eq_singleton_iff {n K : ℕ} [NeZero n]
    (s : Fin n → Fin K) (p : Fin n) :
    dijkstraPrivilegedSet s = {p} ↔
      (if p.val = 0 then
        ∀ j : Fin n, s j = s 0
      else
        s p ≠ s 0 ∧ (∀ j : Fin n, j.val < p.val → s j = s 0) ∧
          (∀ j : Fin n, p.val ≤ j.val → s j = s p)) := by
  constructor
  · intro heq
    have hmem (i : Fin n) : dijkstraPrivileged s i ↔ i = p := by
      simpa [dijkstraPrivilegedSet] using Finset.ext_iff.mp heq i
    split_ifs with hp0
    · exact fun j => eq_of_unprivileged_range (b := n) (NeZero.pos n)
        (fun i hi _ hp => by have := congrArg Fin.val ((hmem i).mp hp); omega)
        j (Nat.zero_le _) j.isLt
    · have hlt := eq_of_unprivileged_range (b := p.val) (NeZero.pos n)
        fun i _ hil hp => Nat.ne_of_lt hil (congrArg Fin.val ((hmem i).mp hp))
      have hge := eq_of_unprivileged_range (b := n) p.isLt
        fun i hig _ hp => Nat.ne_of_gt hig (congrArg Fin.val ((hmem i).mp hp))
      have hp_priv : s p ≠ s (p - 1) := by
        simpa only [dijkstraPrivileged, hp0, ↓reduceIte] using (hmem p).mpr rfl
      have hp_pred : s (p - 1) = s 0 := hlt (p - 1) (Nat.zero_le _) (by
        rw [Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne hp0)]
        omega)
      exact ⟨hp_pred ▸ hp_priv, fun j hj => hlt j (Nat.zero_le _) hj, fun j hj => hge j hj j.isLt⟩
  · intro hplat
    ext i
    simp only [dijkstraPrivilegedSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, dijkstraPrivileged]
    split_ifs at hplat with hp0
    · obtain rfl : p = 0 := Fin.ext hp0
      by_cases hi0 : i.val = 0 <;> simp [hi0, Fin.ext_iff, hplat]
    · obtain ⟨hne, hlt, hge⟩ := hplat
      by_cases hi0 : i.val = 0
      · obtain rfl : i = 0 := Fin.ext hi0
        have hlast : s ((0 : Fin n) - 1) = s p :=
          hge _ (by rw [fin_sub_one_val_zero]; omega)
        simpa [Fin.ext_iff, hlast, hne.symm] using Ne.symm hp0
      · have hleft : (i - 1).val = i.val - 1 :=
          Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne hi0)
        simp only [hi0, ↓reduceIte]
        by_cases hip : i = p
        · subst hip
          simp [hlt (i - 1) (by omega), hne]
        · have hne_v : i.val ≠ p.val := Fin.val_ne_of_ne hip
          simp only [hip, iff_false, not_not]
          by_cases hilt : i.val < p.val
          · rw [hlt i hilt, hlt (i - 1) (by omega)]
          · rw [hge i (by omega), hge (i - 1) (by omega)]

/-- Every canonical plateau configuration `dijkstraTokenConfig n K p c` has `p` as its unique
privileged machine when `2 ≤ K`. -/
theorem dijkstraPrivilegedSet_tokenConfig {n K : ℕ} [NeZero n] [NeZero K]
    (hK : 2 ≤ K) (p : Fin n) (c : Fin K) :
    dijkstraPrivilegedSet (dijkstraTokenConfig n K p c) = {p} := by
  rw [dijkstraPrivilegedSet_eq_singleton_iff]
  split_ifs with hp0
  · intro j
    simp [dijkstraTokenConfig, hp0]
  · refine ⟨?_, fun j hj => by simp [dijkstraTokenConfig, hp0, hj, Nat.pos_of_ne_zero hp0],
      fun j hj => by simp [dijkstraTokenConfig, hp0, Nat.not_lt.mpr hj]⟩
    simpa [dijkstraTokenConfig, hp0, Nat.pos_of_ne_zero hp0] using (fin_add_one_ne_self hK c).symm

/-- Firing the unique privileged machine `p` in a legitimate configuration transfers the unique
privilege to `p + 1` ([Dijkstra][Dijkstra1974], p. 644). -/
theorem dijkstraPrivilegedSet_step_of_eq_singleton {n K : ℕ} [NeZero n] [NeZero K]
    (hK : 2 ≤ K) {s : Fin n → Fin K} {p : Fin n}
    (hs : dijkstraPrivilegedSet s = {p}) :
    dijkstraPrivilegedSet (dijkstraStep s p) = {p + 1} := by
  have hplat := (dijkstraPrivilegedSet_eq_singleton_iff s p).mp hs
  by_cases hp0 : p.val = 0
  · simp only [hp0, ↓reduceIte] at hplat
    obtain rfl : p = 0 := Fin.ext hp0
    have heq : dijkstraStep s 0 =
        dijkstraTokenConfig n K (0 + 1) (if n = 1 then s 0 + 1 else s 0) := by
      have h01 : ((0 : Fin n) + 1).val = if n = 1 then 0 else 1 := by
        simpa [Nat.zero_add, eq_comm] using fin_add_one_val (0 : Fin n)
      funext j
      simp only [dijkstraStep, dijkstraNextVal, dijkstraTokenConfig, Function.update_apply,
        Fin.val_zero, ↓reduceIte, h01]
      by_cases hn1 : n = 1
      · have hj0 : j = 0 := Fin.ext (by omega)
        simp [hn1, hj0]
      · by_cases hj0 : j = 0
        · simp [hn1, hj0]
        · have hjpos : ¬ j.val < 1 := by
            have := Fin.val_ne_of_ne hj0
            simp only [Fin.val_zero] at this
            omega
          simp [hn1, hj0, hjpos, hplat j]
    rw [heq]
    exact dijkstraPrivilegedSet_tokenConfig hK _ _
  · simp only [hp0, ↓reduceIte] at hplat
    obtain ⟨hne, hlt, hge⟩ := hplat
    have hs' (j : Fin n) : dijkstraStep s p j = if j.val ≤ p.val then s 0 else s p := by
      simp only [dijkstraStep, dijkstraNextVal, Function.update_apply, hp0, ↓reduceIte]
      by_cases hjp : j = p
      · subst hjp
        simp only [le_refl, ↓reduceIte]
        exact hlt (j - 1) (by rw [Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne hp0)]; omega)
      · simp only [hjp, ↓reduceIte]
        split_ifs with hle
        · exact hlt j (Nat.lt_of_le_of_ne hle (Fin.val_ne_of_ne hjp))
        · exact hge j (by omega)
    rw [dijkstraPrivilegedSet_eq_singleton_iff]
    have hp1 := fin_add_one_val p
    simp only [hs', Fin.val_zero, Nat.zero_le, ↓reduceIte]
    by_cases hlast : p.val + 1 = n
    · have hp0' : (p + 1).val = 0 := by simp [hp1, hlast]
      simp only [hp0', ↓reduceIte]
      exact fun j => by simp [show j.val ≤ p.val by omega]
    · have hp1' : (p + 1).val = p.val + 1 := by simp [hp1, hlast]
      simp only [hp1', Nat.succ_ne_zero, ↓reduceIte, show ¬ p.val + 1 ≤ p.val by omega]
      exact ⟨hne, fun j hj => by simp [show j.val ≤ p.val by omega],
        fun j hj => by simp [show ¬ j.val ≤ p.val by omega]⟩

private theorem eq_of_privileged_of_eq_singleton {n K : ℕ} [NeZero n] {s : Fin n → Fin K}
    {p i : Fin n} (hs : dijkstraPrivilegedSet s = {p}) (hi : dijkstraPrivileged s i) : i = p := by
  simpa [dijkstraPrivilegedSet] using
    (Finset.ext_iff.mp hs i).mp (by simp [dijkstraPrivilegedSet, hi])

/-- Closure of `DijkstraLegitimate n K` under central-daemon transitions (`2 ≤ K`). -/
theorem dijkstraRing_legitimate_closed {n K : ℕ} [NeZero n] [NeZero K] (hK : 2 ≤ K)
    {s s' : Fin n → Fin K} {i : Fin n}
    (hs : s ∈ DijkstraLegitimate n K) (htr : (dijkstraRing n K).Tr s i s') :
    s' ∈ DijkstraLegitimate n K := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hs
  obtain ⟨hpriv, rfl⟩ := htr
  obtain rfl := eq_of_privileged_of_eq_singleton hp hpriv
  simp [DijkstraLegitimate, dijkstraPrivilegedSet_step_of_eq_singleton hK hp]

/-- On `DijkstraLegitimate n K`, simultaneous atomic-subset transitions (`dijkstraDistRing`)
coincide with central-daemon transitions (`dijkstraRing`) since only one machine is privileged. -/
theorem dijkstraDistRing_tr_iff_dijkstraRing_of_legitimate {n K : ℕ} [NeZero n] [NeZero K]
    {s s' : Fin n → Fin K} (hs : s ∈ DijkstraLegitimate n K) (S : Finset (Fin n)) :
    (dijkstraDistRing n K).Tr s S s' ↔ ∃ i, S = {i} ∧ (dijkstraRing n K).Tr s i s' := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hs
  refine ⟨fun ⟨hne, hpriv, hst⟩ => ?_, fun ⟨i, hS, htr⟩ =>
    hS ▸ (dijkstraRing_tr_iff_distRing_singleton s i s').mp htr⟩
  obtain rfl : S = {p} := hne.subset_singleton_iff.mp fun i hi =>
    Finset.mem_singleton.mpr (eq_of_privileged_of_eq_singleton hp (hpriv i hi))
  exact ⟨p, rfl, hpriv p (Finset.mem_singleton_self p), hst.trans (dijkstraDistStep_singleton s p)⟩

/-- Original closure theorem for the simultaneous atomic-subset model: `DijkstraLegitimate n K` is
closed under `dijkstraDistRing n K` transitions when `2 ≤ K`. -/
theorem dijkstraDistRing_legitimate_closed {n K : ℕ} [NeZero n] [NeZero K] (hK : 2 ≤ K)
    {s s' : Fin n → Fin K} {S : Finset (Fin n)}
    (hs : s ∈ DijkstraLegitimate n K) (htr : (dijkstraDistRing n K).Tr s S s') :
    s' ∈ DijkstraLegitimate n K :=
  let ⟨_, _, htr'⟩ := (dijkstraDistRing_tr_iff_dijkstraRing_of_legitimate hs S).mp htr
  dijkstraRing_legitimate_closed hK hs htr'

/-- Round-robin token circulation: along any multistep execution from a legitimate configuration
with unique privilege at `p`, the `k`-th step fires `(p + k) mod n` and the final configuration has
unique privilege at `(p + μs.length) mod n`. In particular, over any `n` consecutive steps every
machine fires once. -/
theorem dijkstraRing_token_circulates {n K : ℕ} [NeZero n] [NeZero K] (hK : 2 ≤ K)
    {s s' : Fin n → Fin K} {p : Fin n} {μs : List (Fin n)}
    (hs : dijkstraPrivilegedSet s = {p}) (hmtr : (dijkstraRing n K).MTr s μs s') :
    dijkstraPrivilegedSet s' =
        {⟨(p.val + μs.length) % n, Nat.mod_lt _ (NeZero.pos n)⟩} ∧
      ∀ k (hk : k < μs.length),
        μs[k] = ⟨(p.val + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
  induction hmtr generalizing p with
  | refl => exact ⟨by simpa [Nat.mod_eq_of_lt p.isLt] using hs, fun _ hk => by simp at hk⟩
  | @stepL s₁ i s₂ μs s₃ htr _ ih =>
    obtain ⟨hpriv, rfl⟩ := htr
    obtain rfl := eq_of_privileged_of_eq_singleton hs hpriv
    obtain ⟨hfinal, hsteps⟩ := ih (dijkstraPrivilegedSet_step_of_eq_singleton hK hs)
    have hr_mod (m : ℕ) : ((i + 1).val + m) % n = (i.val + (m + 1)) % n := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc,
        Nat.add_comm 1 m]
    refine ⟨by rw [hfinal]; congr 1; exact Fin.ext (hr_mod μs.length), fun k hk => ?_⟩
    rcases k with _ | k
    · simp [Nat.mod_eq_of_lt i.isLt]
    · rw [List.getElem_cons_succ, hsteps k (Nat.succ_lt_succ_iff.mp hk)]
      exact Fin.ext (hr_mod k)

private theorem dijkstraRing_mTr_to_distRing {n K : ℕ} [NeZero n] [NeZero K]
    {s s' : Fin n → Fin K} {μs : List (Fin n)}
    (hmtr : (dijkstraRing n K).MTr s μs s') :
    (dijkstraDistRing n K).MTr s (μs.map fun i => {i}) s' := by
  induction hmtr with
  | refl => exact .refl
  | stepL htr _ ih =>
    exact .stepL ((dijkstraRing_tr_iff_distRing_singleton _ _ _).mp htr) ih

/-! ### Discrepancy potential and worst-case finite stabilization -/

private def dijkstraPotential {n K : ℕ} [NeZero n] (s : Fin n → Fin K) : ℕ :=
  ∑ i : Fin n, if 0 < i.val ∧ s i ≠ s (i - 1) then n - i.val else 0

private theorem dijkstraPotential_le {n K : ℕ} [NeZero n] (s : Fin n → Fin K) :
    dijkstraPotential s ≤ n * (n - 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hle : dijkstraPotential s ≤ ∑ i : Fin (m + 1), if 0 < i.val then m + 1 - i.val else 0 :=
    Finset.sum_le_sum fun i _ => by split_ifs <;> omega
  have hstep : (∑ i : Fin (m + 1), if 0 < i.val then m + 1 - i.val else 0) =
      ∑ j : Fin (m + 1), j.val := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ,
      Nat.succ_pos, Nat.add_sub_add_right, Fin.val_castSucc, Fin.val_last]
    have hrev : (∑ j : Fin m, (m - j.val)) = ∑ j : Fin m, ((Fin.revPerm j).val + 1) :=
      Finset.sum_congr rfl fun j _ => by
        simp only [Fin.revPerm_apply, Fin.val_rev]
        omega
    rw [hrev, Finset.sum_add_distrib, Equiv.sum_comp Fin.revPerm Fin.val]
    simp
  have hrange : 2 * ∑ j : Fin (m + 1), j.val = (m + 1) * m := by
    rw [Fin.sum_univ_eq_sum_range (fun k => k) (m + 1), Nat.mul_comm 2,
      Finset.sum_range_id_mul_two]
    simp
  change dijkstraPotential s ≤ (m + 1) * m / 2
  omega

private theorem dijkstraPotential_distStep_le {n K : ℕ} [NeZero n] [NeZero K]
    {s s' : Fin n → Fin K} {S : Finset (Fin n)}
    (htr : (dijkstraDistRing n K).Tr s S s') (h0 : (0 : Fin n) ∉ S) :
    dijkstraPotential s' + S.card ≤ dijkstraPotential s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨_, hpriv, rfl⟩ := htr
  have hpt (i : Fin (m + 1)) :
      (if 0 < i.val ∧ dijkstraDistStep s S i ≠ dijkstraDistStep s S (i - 1)
          then m + 1 - i.val else 0) +
        (if i ∈ S then m + 1 - i.val else 0) ≤
      (if 0 < i.val ∧ s i ≠ s (i - 1) then m + 1 - i.val else 0) +
        (if 0 < i.val ∧ i - 1 ∈ S then m + 1 - i.val else 0) := by
    by_cases hi0 : 0 < i.val
    · by_cases hiS : i ∈ S <;> by_cases hpS : i - 1 ∈ S
      · have hp := hpriv i hiS
        simp only [dijkstraPrivileged, show i.val ≠ 0 by omega, ↓reduceIte] at hp
        simp only [hi0, hiS, hpS, hp, true_and, ne_eq, not_false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      · have hp := hpriv i hiS
        simp only [dijkstraPrivileged, show i.val ≠ 0 by omega, ↓reduceIte] at hp
        simp [dijkstraDistStep, dijkstraNextVal, show i.val ≠ 0 by omega, hi0, hiS, hpS, hp]
      · simp only [hi0, hiS, hpS, true_and, ↓reduceIte]
        split_ifs <;> omega
      · simp [dijkstraDistStep, hi0, hiS, hpS]
    · have : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      simp [this, h0]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  simp only [Finset.sum_add_distrib] at hsum
  have htele :
      (∑ i : Fin (m + 1), if 0 < i.val ∧ i - 1 ∈ S then m + 1 - i.val else 0) + S.card =
      ∑ i : Fin (m + 1), if i ∈ S then m + 1 - i.val else 0 := by
    have hcard : S.card = ∑ i : Fin (m + 1), if i ∈ S then 1 else 0 := by simp
    rw [hcard, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [Fin.val_zero, lt_self_iff_false, false_and, ↓reduceIte, zero_add, Fin.val_succ,
      Nat.succ_pos, true_and, Nat.add_sub_add_right, Fin.val_castSucc, Fin.val_last]
    have hsub (j : Fin m) : j.succ - 1 = j.castSucc := Fin.ext (by
      rw [Fin.val_sub_one_of_ne_zero (Fin.succ_ne_zero j)]
      simp)
    simp only [hsub, ← add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> omega
    · split_ifs <;> omega
  change dijkstraPotential (dijkstraDistStep s S) + _ ≤ dijkstraPotential s + _ at hsum
  omega

private def bottomSteps {n : ℕ} [NeZero n] (μs : List (Finset (Fin n))) : ℕ :=
  (μs.filter fun S => decide ((0 : Fin n) ∈ S)).length

private theorem bottomSteps_ge_of_length_ge {n K : ℕ} [NeZero n] [NeZero K]
    {s₀ s' : Fin n → Fin K} {μs : List (Finset (Fin n))} {b : ℕ}
    (hmtr : (dijkstraDistRing n K).MTr s₀ μs s')
    (hlen : b * (n * (n - 1) / 2) + b ≤ μs.length) :
    b ≤ bottomSteps μs := by
  set M := n * (n - 1) / 2
  have hlen_ub : ∀ {u t : Fin n → Fin K} {l : List (Finset (Fin n))},
      (dijkstraDistRing n K).MTr u l t →
      l.length + dijkstraPotential t ≤ dijkstraPotential u + bottomSteps l * (M + 1) := by
    intro u t l hm
    induction hm with
    | refl => simp [bottomSteps]
    | @stepL s₁ S s₂ l s₃ htr _ ih =>
      by_cases h0 : (0 : Fin n) ∈ S
      · have hb : bottomSteps (S :: l) = bottomSteps l + 1 := by simp [bottomSteps, h0]
        have hphi : dijkstraPotential s₂ ≤ M := dijkstraPotential_le s₂
        rw [List.length_cons, hb, Nat.add_mul, one_mul]
        omega
      · have hb : bottomSteps (S :: l) = bottomSteps l := by simp [bottomSteps, h0]
        have hcard : 1 ≤ S.card := Finset.card_pos.mpr htr.1
        have hdec := dijkstraPotential_distStep_le htr h0
        rw [List.length_cons, hb]
        omega
  have h1 := hlen_ub hmtr
  have h2 : dijkstraPotential s₀ ≤ M := dijkstraPotential_le s₀
  by_contra hlt
  have h3 := Nat.mul_le_mul_right (M + 1) (Nat.succ_le_of_lt (not_le.mp hlt))
  rw [Nat.mul_add, mul_one] at h1
  rw [Nat.succ_mul, Nat.mul_add, mul_one, Nat.mul_add, mul_one] at h3
  omega

private theorem bottomSteps_le_dist_of_prefix {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hK : 2 ≤ K) (v : Fin K) {u t : Fin n → Fin K} {l : List (Finset (Fin n))}
    {m : ℕ} (ht : t ∉ DijkstraLegitimate n K) (hm : m < n)
    (hlt : ∀ i : Fin n, i.val < m → u i = v) (hge : ∀ i : Fin n, m ≤ i.val → u i ≠ v)
    (hm' : (dijkstraDistRing n K).MTr u l t) :
    bottomSteps l ≤ if (u 0).val ≤ v.val then v.val - (u 0).val else v.val + K - (u 0).val := by
  induction hm' generalizing m with
  | refl => simp [bottomSteps]
  | @stepL s₁ S _ l s₃ htr hmtr' ih =>
    obtain ⟨_, hpriv, rfl⟩ := htr
    have hpred {i : Fin n} (hi : i.val ≠ 0) : (i - 1).val = i.val - 1 :=
      Fin.val_sub_one_of_ne_zero (Fin.ne_of_val_ne hi)
    have hgt (i : Fin n) (hi : m + 1 ≤ i.val) : dijkstraDistStep s₁ S i ≠ v :=
      if hiS : i ∈ S then by
        have hnz : i.val ≠ 0 := by omega
        simpa [dijkstraDistStep, hiS, dijkstraNextVal, hnz] using
          hge (i - 1) ((hpred hnz).symm ▸ Nat.le_sub_of_add_le hi)
      else by simpa [dijkstraDistStep, hiS] using hge i (by omega)
    cases m with
    | zero =>
      have ih' : bottomSteps l ≤
          (if (dijkstraDistStep s₁ S 0).val ≤ v.val then v.val - (dijkstraDistStep s₁ S 0).val
           else v.val + K - (dijkstraDistStep s₁ S 0).val) :=
        if hhit : dijkstraDistStep s₁ S 0 = v then
          ih ht hn (fun i hi => (Fin.ext (Nat.lt_one_iff.mp hi) : i = 0).symm ▸ hhit) hgt
        else ih ht (NeZero.pos n) (by simp) fun i _ =>
          if hi0 : i.val = 0 then (Fin.ext hi0 : i = 0).symm ▸ hhit else hgt i (by omega)
      by_cases h0 : (0 : Fin n) ∈ S
      · have hne : (s₁ 0).val ≠ v.val := Fin.val_ne_of_ne (hge 0 (Nat.zero_le _))
        have hb : bottomSteps (S :: l) = bottomSteps l + 1 := by simp [bottomSteps, h0]
        simp only [dijkstraDistStep, h0, ↓reduceIte, dijkstraNextVal, Fin.val_zero,
          fin_add_one_val] at ih'
        split_ifs at ih' ⊢ <;> omega
      · simp only [dijkstraDistStep, h0, ↓reduceIte] at ih'
        simpa [bottomSteps, h0] using ih'
    | succ m' =>
      have h0 : (0 : Fin n) ∉ S := fun h => hge (0 - 1)
        ((fin_sub_one_val_zero (n := n)).symm ▸ Nat.le_sub_one_of_lt hm)
        ((show s₁ 0 = s₁ (0 - 1) by simpa [dijkstraPrivileged] using hpriv 0 h).symm.trans
          (hlt 0 (by simp)))
      have hkeep (i : Fin n) (hi : i.val < m' + 1) : dijkstraDistStep s₁ S i = v := by
        have hiS : i ∉ S := fun h => if hi0 : i.val = 0 then h0 ((Fin.ext hi0 : i = 0) ▸ h) else
          (show s₁ i ≠ s₁ (i - 1) by simpa [dijkstraPrivileged, hi0] using hpriv i h)
            ((hlt i hi).trans (hlt (i - 1)
              ((hpred hi0).symm ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hi)).symm)
        simp [dijkstraDistStep, hiS, hlt i hi]
      let im : Fin n := ⟨m' + 1, hm⟩
      rw [show bottomSteps (S :: l) = bottomSteps l by simp [bottomSteps, h0],
        show s₁ 0 = dijkstraDistStep s₁ S 0 from (hlt 0 (by simp)).trans (hkeep 0 (by simp)).symm]
      by_cases him : im ∈ S
      · have hpref' (i : Fin n) (hi : i.val < m' + 2) : dijkstraDistStep s₁ S i = v :=
          if hil : i.val < m' + 1 then hkeep i hil else by
            simpa [show i = im from Fin.ext (by dsimp [im]; omega), dijkstraDistStep, him,
              dijkstraNextVal, show im.val ≠ 0 from Nat.succ_ne_zero m'] using
              hlt (im - 1) ((hpred (i := im) (Nat.succ_ne_zero m')).symm ▸ Nat.lt_succ_self m')
        by_cases hmn' : m' + 2 = n
        · exact (ht ((dijkstraDistRing n K).mtrInv_of_trInv
            (fun _ _ _ h hp => dijkstraDistRing_legitimate_closed hK hp h) _ _ _ hmtr'
            (by simp [DijkstraLegitimate,
              (dijkstraPrivilegedSet_eq_singleton_iff (dijkstraDistStep s₁ S) 0).mpr (by
                simpa only [Fin.val_zero, ↓reduceIte] using
                  fun i => (hpref' i (by omega)).trans (hpref' 0 (by simp)).symm)]))).elim
        · exact ih ht (by omega) hpref' hgt
      · refine ih ht hm hkeep fun i hi => if heq : i.val = m' + 1 then ?_ else hgt i (by omega)
        have hieq : i = im := Fin.ext heq
        simpa [hieq, dijkstraDistStep, him] using hge im le_rfl

private theorem bottomSteps_lt_of_missing_pos {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hK : 2 ≤ K) (v : Fin K) {s s' : Fin n → Fin K}
    {μs : List (Finset (Fin n))}
    (hv : ∀ i : Fin n, 0 < i.val → s i ≠ v)
    (hmtr : (dijkstraDistRing n K).MTr s μs s')
    (hs' : s' ∉ DijkstraLegitimate n K) :
    bottomSteps μs < K := by
  have hle : bottomSteps μs ≤
      if (s 0).val ≤ v.val then v.val - (s 0).val else v.val + K - (s 0).val := by
    by_cases h0 : s 0 = v
    · exact bottomSteps_le_dist_of_prefix hn hK v hs' hn
        (fun i hi => (Fin.ext (Nat.lt_one_iff.mp hi) : i = 0).symm ▸ h0) hv hmtr
    · exact bottomSteps_le_dist_of_prefix hn hK v hs' (NeZero.pos n) (by simp)
        (fun i _ => if hi0 : i.val = 0 then (Fin.ext hi0 : i = 0).symm ▸ h0 else hv i (by omega))
        hmtr
  split_ifs at hle <;> omega

private theorem bottomSteps_lt_of_image_card_lt {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hK : 2 ≤ K) {s s' : Fin n → Fin K} {μs : List (Finset (Fin n))}
    (hcard : ((Finset.univ.erase (0 : Fin n)).image s).card < K)
    (hmtr : (dijkstraDistRing n K).MTr s μs s')
    (hs' : s' ∉ DijkstraLegitimate n K) :
    bottomSteps μs < K := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := (Finset.univ.erase (0 : Fin n)).image s) (t := Finset.univ)
    (by simpa [Fintype.card_fin] using hcard)
  exact bottomSteps_lt_of_missing_pos hn hK v (fun i hi heq => hv (heq ▸
    Finset.mem_image_of_mem s
      (Finset.mem_erase.mpr ⟨Fin.pos_iff_ne_zero.mp hi, Finset.mem_univ i⟩)))
    hmtr hs'

/-- Original explicit worst-case convergence bound in the simultaneous atomic-subset model
`dijkstraDistRing n K`: when `2 ≤ n ≤ K`, every execution of length at least
`K * (n * (n - 1) / 2) + K` ends in `DijkstraLegitimate n K`, with zero fairness assumptions. -/
theorem dijkstraDistRing_mTr_legitimate_of_le {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hnK : n ≤ K) {s₀ s' : Fin n → Fin K} {μs : List (Finset (Fin n))}
    (hmtr : (dijkstraDistRing n K).MTr s₀ μs s')
    (hlen : K * (n * (n - 1) / 2) + K ≤ μs.length) :
    s' ∈ DijkstraLegitimate n K := by
  by_contra hs'
  have hb_ge := bottomSteps_ge_of_length_ge hmtr hlen
  have hcard : ((Finset.univ.erase (0 : Fin n)).image s₀).card < K := by
    have := Finset.card_image_le (s := Finset.univ.erase (0 : Fin n)) (f := s₀)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      at this
    omega
  have := bottomSteps_lt_of_image_card_lt hn (le_trans hn hnK) hcard hmtr hs'
  omega

/-- Original convergence theorem for the simultaneous atomic-subset model: whenever `2 ≤ n` and
`n ≤ K`, `dijkstraDistRing n K` is self-stabilizing to `DijkstraLegitimate n K`. -/
theorem dijkstraDistRing_selfStabilizing_of_le {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hnK : n ≤ K) :
    SelfStabilizing (dijkstraDistRing n K) (DijkstraLegitimate n K) :=
  SelfStabilizing.of_mTr_bound (K * (n * (n - 1) / 2) + K)
    (fun _ hs _ _ htr => dijkstraDistRing_legitimate_closed (le_trans hn hnK) hs htr)
    dijkstraDistRing_not_isTerminal
    (fun _ _ _ hmtr hlen => dijkstraDistRing_mTr_legitimate_of_le hn hnK hmtr hlen)

/-- Original explicit worst-case convergence bound under a central daemon when `2 ≤ n ≤ K`
(quantitative refinement of [Dijkstra][Dijkstra1974], p. 644). -/
theorem dijkstraRing_mTr_legitimate_of_le {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hnK : n ≤ K) {s₀ s' : Fin n → Fin K} {μs : List (Fin n)}
    (hmtr : (dijkstraRing n K).MTr s₀ μs s')
    (hlen : K * (n * (n - 1) / 2) + K ≤ μs.length) :
    s' ∈ DijkstraLegitimate n K :=
  dijkstraDistRing_mTr_legitimate_of_le hn hnK (dijkstraRing_mTr_to_distRing hmtr)
    (by simpa using hlen)

/-- Note 1 of [Dijkstra][Dijkstra1974] (p. 644): under a central daemon, `n - 1 ≤ K` (`K ≥ N` for
`n = N + 1` machines, with `2 ≤ n` and `2 ≤ K`) suffices for self-stabilization, within at most
`(K + 1) * (n * (n - 1) / 2) + (K + 1)` steps. -/
theorem dijkstraRing_selfStabilizing_of_pred_le {n K : ℕ} [NeZero n] [NeZero K]
    (hn : 2 ≤ n) (hK : 2 ≤ K) (hnK : n - 1 ≤ K) :
    SelfStabilizing (dijkstraRing n K) (DijkstraLegitimate n K) := by
  by_cases hle : n ≤ K
  · exact SelfStabilizing.of_subLTS (dijkstraDistRing_selfStabilizing_of_le hn hle)
      (fun _ i _ htr => ⟨{i}, (dijkstraRing_tr_iff_distRing_singleton _ i _).mp htr⟩)
      dijkstraRing_not_isTerminal
  · refine SelfStabilizing.of_mTr_bound ((K + 1) * (n * (n - 1) / 2) + (K + 1))
      (fun _ hs _ _ htr => dijkstraRing_legitimate_closed hK hs htr)
      dijkstraRing_not_isTerminal fun s₀ μs s' hmtr hlen => ?_
    by_contra hs'
    have hb_ge : K + 1 ≤ bottomSteps (μs.map fun i => {i}) :=
      bottomSteps_ge_of_length_ge (dijkstraRing_mTr_to_distRing hmtr) (by simpa using hlen)
    have hcons (a : Fin n) (l : List (Fin n)) : bottomSteps ((a :: l).map fun j => {j}) =
        bottomSteps (l.map fun j => {j}) + if a = 0 then 1 else 0 := by
      by_cases ha : a = 0 <;> simp [bottomSteps, ha, eq_comm]
    let posSet : Finset (Fin n) := Finset.univ.erase 0
    by_cases hsurj : posSet.image s₀ = Finset.univ
    · have hinj : Set.InjOn s₀ (posSet : Set (Fin n)) := Finset.injOn_of_card_image_eq (by
        simpa [posSet, hsurj, Fintype.card_fin] using show K = n - 1 by omega)
      have hstep_pos {u : Fin n → Fin K} {i : Fin n} {l : List (Fin n)}
          (hu : Set.InjOn u (posSet : Set (Fin n))) (hi0 : i ≠ 0) (hpriv : dijkstraPrivileged u i)
          (hml : (dijkstraRing n K).MTr (dijkstraStep u i) l s')
          (hbl : K ≤ bottomSteps (l.map fun j => {j})) : False := by
        have hw (j : Fin n) (hj : 0 < j.val) : dijkstraStep u i j ≠ u i :=
          if hji : j = i then by
            have hnz : i.val ≠ 0 := Fin.val_ne_of_ne hi0
            simpa [hji, dijkstraStep, dijkstraNextVal, hnz] using
              (show u i ≠ u (i - 1) by simpa [dijkstraPrivileged, hnz] using hpriv).symm
          else fun heq => hji (hu (by simp [posSet, Fin.pos_iff_ne_zero.mp hj])
            (by simp [posSet, hi0]) (by simpa [dijkstraStep, hji] using heq))
        exact absurd hbl (not_le.mpr
          (bottomSteps_lt_of_missing_pos hn hK (u i) hw (dijkstraRing_mTr_to_distRing hml) hs'))
      cases hmtr with
      | refl => simp [bottomSteps] at hb_ge
      | @stepL _ i₀ _ μs₁ _ htr₀ hmtr₁ =>
        obtain ⟨hpriv₀, rfl⟩ := htr₀
        rw [hcons] at hb_ge
        by_cases hi₀ : i₀ = 0
        · subst hi₀
          have hnot0 : ¬ dijkstraPrivileged (dijkstraStep s₀ 0) 0 := by
            have hne : (0 : Fin n) - 1 ≠ 0 := Fin.ne_of_val_ne
              (by simpa [fin_sub_one_val_zero] using show n - 1 ≠ 0 by omega)
            simpa [dijkstraPrivileged, dijkstraStep, dijkstraNextVal, hne,
              ← (show s₀ 0 = s₀ (0 - 1) by simpa [dijkstraPrivileged] using hpriv₀)] using
              fin_add_one_ne_self hK (s₀ 0)
          cases hmtr₁ with
          | refl => exact absurd hb_ge (by simp [bottomSteps]; omega)
          | @stepL _ i₁ _ μs₂ _ htr₁ hmtr₂ =>
            have hi₁ : i₁ ≠ 0 := fun h => hnot0 (h ▸ htr₁.1)
            rw [hcons, ite_eq_right hi₁, ite_eq_left rfl] at hb_ge
            exact hstep_pos (fun a ha b hb h => hinj ha hb (by
              simpa [dijkstraStep, Function.update_of_ne (Finset.mem_erase.mp ha).1,
                Function.update_of_ne (Finset.mem_erase.mp hb).1] using h))
              hi₁ htr₁.1 (htr₁.2 ▸ hmtr₂) (by omega)
        · simp only [hi₀, ↓reduceIte, add_zero] at hb_ge
          exact hstep_pos hinj hi₀ hpriv₀ hmtr₁ (by omega)
    · exact absurd (le_trans (Nat.le_succ K) hb_ge) (not_le.mpr
        (bottomSteps_lt_of_image_card_lt hn hK
          (by simpa [Fintype.card_fin] using
            Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ _) hsurj))
          (dijkstraRing_mTr_to_distRing hmtr) hs'))

end Cslib.Distributed.SelfStabilization
