/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound.ForestTrace
import Mathlib.Data.Fin.Basic

/-!
# Primitive-Recursive Hard Schedule and Universal `k * M` Crossing Lower Bound

This module constructs the primitive-recursive adversarial schedule (`hardRank`, `hardFindCount`)
and proves the universal `k * hardFindCount k d` color-crossing lower bound
(`exists_validForestExec_hardSchedule`) across all memoryless-on-forest-state strict-ancestor
rewiring policies (`AdversaryPolicy`) and all multi-token initial forests ([Tarjan1977];
[Tarjan1979]).

## Main definitions

* `Cslib.DataStructure.DisjointSet.LowerBound.hardRank`: primitive-recursive log-size schedule for
  the adversarial forest construction (`2 ^ hardRank k d` colors).
* `Cslib.DataStructure.DisjointSet.LowerBound.hardFindCount`: exact find-query count
  `d * 2 ^ hardRank k d / 4 ^ (k - 1)` at level `(k, d)`.
* `Cslib.DataStructure.DisjointSet.LowerBound.hardSize`: canonical forest size
  `2 ^ hardRank k (4 ^ (k - 1) * q)` at level `k` and query density `q`.
* `Cslib.DataStructure.DisjointSet.LowerBound.hardOpCount`: canonical operation count
  `(hardSize k q - 1) + q * hardSize k q` (`N - 1` links plus `q * N` finds).
* `Cslib.DataStructure.DisjointSet.LowerBound.ScheduleInit`,
  `Cslib.DataStructure.DisjointSet.LowerBound.ScheduleOutcome`,
  `Cslib.DataStructure.DisjointSet.LowerBound.HasSchedule`: inductive preconditions and
  postconditions for the multi-level hard-schedule construction.

## Main results

* `Cslib.DataStructure.DisjointSet.LowerBound.hardSchedule_aux`: inductive `ForestTrace` schedule
  yielding `k * hardFindCount k d` color crossings at every level `(k, d)` with `1 ≤ k`.
* `Cslib.DataStructure.DisjointSet.LowerBound.hardSchedule_blocks`: the same schedule on `K`
  disjoint blocks of `2 ^ hardRank k d` nodes inside a forest on any `n ≥ K * 2 ^ hardRank k d`
  nodes, which carries the lower bound from the sizes `2 ^ hardRank k d` to every `n`.

## Implementation notes

Inductive schedule invariants (`ScheduleInit`, `ScheduleOutcome`, `BlockDone`, `BlockPhaseOutcome`)
are packaged as `Prop`-valued `structure`s with named fields, and `hardRank` carries `@[simp]`
unfolding equations so arithmetic recurrences proceed cleanly via `calc` blocks.

## References

* [Tarjan1977]
* [Tarjan1979]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.DisjointSet.LowerBound

/-! ### Schedule parameters and recurrence arithmetic -/

/-- Primitive-recursive log-size `hardRank k d` (`2 ^ hardRank k d` colors). -/
@[expose] def hardRank : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, d => 2 * d
  | _ + 2, 0 => 2
  | k + 2, d + 1 =>
    let s := hardRank (k + 2) d
    s + hardRank (k + 1) (2 ^ (s - 2))

/-- Exact find-query count `d * 2 ^ hardRank k d / 4 ^ (k - 1)` of level `(k, d)`. -/
@[expose] def hardFindCount (k d : ℕ) : ℕ :=
  d * 2 ^ hardRank k d / 4 ^ (k - 1)

/-- Number of elements `2 ^ hardRank k (4 ^ (k - 1) * q)` in the `(k, q)`-parameterized hard
disjoint-set instance. -/
abbrev hardSize (k q : ℕ) : ℕ :=
  2 ^ hardRank k (4 ^ (k - 1) * q)

/-- Total operation count `(hardSize k q - 1) + q * hardSize k q` (`N - 1` links and `q * N`
finds) in the `(k, q)`-parameterized hard disjoint-set instance. -/
abbrev hardOpCount (k q : ℕ) : ℕ :=
  (hardSize k q - 1) + q * hardSize k q

@[simp] theorem hardRank_zero (d : ℕ) : hardRank 0 d = 0 := by rw [hardRank]

@[simp] theorem hardRank_one (d : ℕ) : hardRank 1 d = 2 * d := by rw [hardRank]

@[simp] theorem hardRank_succ_succ_zero (k : ℕ) : hardRank (k + 2) 0 = 2 := by rw [hardRank]

@[simp] theorem hardRank_succ_succ_succ (k d : ℕ) :
    hardRank (k + 2) (d + 1) =
      hardRank (k + 2) d + hardRank (k + 1) (2 ^ (hardRank (k + 2) d - 2)) := by
  rw [hardRank]

/-- At parameter `d = 4 ^ (k - 1) * q`, the hard schedule issues exactly `q * hardSize k q` find
queries. -/
theorem hardFindCount_hardParams (k q : ℕ) :
    hardFindCount k (4 ^ (k - 1) * q) = q * hardSize k q := by
  unfold hardFindCount hardSize
  rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]

/-- For every level `k + 2`, `hardRank (k + 2) d ≥ 2`. -/
theorem two_le_hardRank_succ_succ (k : ℕ) : ∀ d : ℕ, 2 ≤ hardRank (k + 2) d
  | 0 => by simp only [hardRank_succ_succ_zero, le_refl]
  | d + 1 => by
    rw [hardRank_succ_succ_succ]
    exact (two_le_hardRank_succ_succ k d).trans (Nat.le_add_right _ _)

/-- `hardRank k` is monotone in its second argument. -/
theorem hardRank_mono_right : ∀ (k : ℕ), Monotone (hardRank k)
  | 0 => fun _ _ _ => by simp only [hardRank_zero, le_refl]
  | 1 => fun _ _ h => by
    simp only [hardRank_one]
    exact Nat.mul_le_mul_left 2 h
  | k + 2 => monotone_nat_of_le_succ fun d => by
    rw [hardRank_succ_succ_succ]
    exact Nat.le_add_right _ _

/-- For `d ≥ 1`, `2 * k ≤ hardRank k d`. -/
theorem two_mul_le_hardRank :
    ∀ {k d : ℕ}, 1 ≤ d → 2 * k ≤ hardRank k d
  | 0, _, _ => Nat.zero_le _
  | 1, d, hd => by
    rw [hardRank_one]
    exact Nat.mul_le_mul_left 2 hd
  | k + 2, d + 1, _ => by
    have h1 : 2 * (k + 2) ≤ hardRank (k + 2) 1 := by
      have ih := two_mul_le_hardRank (k := k + 1) (d := 1) (Nat.le_refl 1)
      simp only [hardRank_succ_succ_succ, hardRank_succ_succ_zero, Nat.sub_self, Nat.pow_zero]
      omega
    exact h1.trans (hardRank_mono_right (k + 2) (Nat.succ_le_succ (Nat.zero_le d)))

private theorem four_pow_dvd_two_pow_hardRank {k d : ℕ} (hd : 1 ≤ d) :
    4 ^ (k - 1) ∣ 2 ^ hardRank k d := by
  have hle : 2 * (k - 1) ≤ hardRank k d := by
    have h := two_mul_le_hardRank (k := k) hd
    omega
  have h4 : 4 ^ (k - 1) = 2 ^ (2 * (k - 1)) := by
    calc 4 ^ (k - 1) = (2 ^ 2) ^ (k - 1) := rfl
      _ = 2 ^ (2 * (k - 1)) := (Nat.pow_mul 2 2 (k - 1)).symm
  rw [h4]
  exact Nat.pow_dvd_pow 2 hle

private theorem two_pow_eq_four_mul {s : ℕ} (hs : 2 ≤ s) : 2 ^ s = 4 * 2 ^ (s - 2) :=
  calc 2 ^ s = 2 ^ (2 + (s - 2)) := congrArg (2 ^ ·) (Nat.add_sub_cancel' hs).symm
    _ = 4 * 2 ^ (s - 2) := Nat.pow_add 2 2 (s - 2)

private theorem hardFindCount_succ_succ_succ (k d : ℕ) :
    2 ^ hardRank (k + 1) (2 ^ (hardRank (k + 2) d - 2)) * hardFindCount (k + 2) d +
      hardFindCount (k + 1) (2 ^ (hardRank (k + 2) d - 2)) =
        hardFindCount (k + 2) (d + 1) := by
  set s := hardRank (k + 2) d
  set b := 2 ^ (s - 2)
  have hs : 2 ≤ s := two_le_hardRank_succ_succ k d
  have hb_pos : 1 ≤ b := Nat.one_le_pow _ 2 (by decide)
  have hS_eq : 2 ^ s = 4 * b := two_pow_eq_four_mul hs
  set K := 2 ^ hardRank (k + 1) b
  obtain ⟨qK, hqK⟩ : 4 ^ k ∣ K := by
    simpa only [Nat.add_sub_cancel] using
      four_pow_dvd_two_pow_hardRank (k := k + 1) (d := b) hb_pos
  have h4pos : 0 < 4 ^ (k + 1) := Nat.pow_pos (by decide)
  have hpow_add : 2 ^ hardRank (k + 2) (d + 1) = 2 ^ s * K := by
    rw [hardRank_succ_succ_succ]
    exact Nat.pow_add 2 s _
  have hSK_mul : 2 ^ s * K = 4 ^ (k + 1) * (b * qK) := by
    calc 2 ^ s * K = 4 * b * (4 ^ k * qK) := by rw [hS_eq, hqK]
      _ = 4 * (b * (4 ^ k * qK)) := Nat.mul_assoc 4 b _
      _ = 4 * (4 ^ k * (b * qK)) := by rw [Nat.mul_left_comm b (4 ^ k) qK]
      _ = 4 * 4 ^ k * (b * qK) := (Nat.mul_assoc 4 (4 ^ k) _).symm
      _ = 4 ^ (k + 1) * (b * qK) := by rw [Nat.pow_succ']
  have hout : hardFindCount (k + 1) b = b * qK := by
    simp only [hardFindCount, Nat.add_sub_cancel]
    change b * K / 4 ^ k = b * qK
    rw [hqK, ← Nat.mul_assoc, Nat.mul_comm b (4 ^ k), Nat.mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
  have hin : K * hardFindCount (k + 2) d = d * (b * qK) := by
    cases d with
    | zero => simp [hardFindCount]
    | succ d' =>
      obtain ⟨qS, hqS⟩ : 4 ^ (k + 1) ∣ 2 ^ s :=
        four_pow_dvd_two_pow_hardRank (k := k + 2) (d := d' + 1) (Nat.succ_pos d')
      have hdivS : hardFindCount (k + 2) (d' + 1) = (d' + 1) * qS := by
        simp only [hardFindCount, Nat.succ_sub_one]
        change (d' + 1) * 2 ^ s / 4 ^ (k + 1) = (d' + 1) * qS
        rw [hqS, ← Nat.mul_assoc, Nat.mul_comm (d' + 1) (4 ^ (k + 1)), Nat.mul_assoc,
          Nat.mul_div_cancel_left _ h4pos]
      have hqSK : qS * K = b * qK := Nat.eq_of_mul_eq_mul_left h4pos (by
        rw [← hSK_mul, hqS, Nat.mul_assoc])
      rw [hdivS, Nat.mul_left_comm, Nat.mul_comm K qS, hqSK]
  have hrhs : hardFindCount (k + 2) (d + 1) = (d + 1) * (b * qK) := by
    simp only [hardFindCount, Nat.succ_sub_one, hpow_add]
    rw [hSK_mul, ← Nat.mul_assoc, Nat.mul_comm (d + 1) (4 ^ (k + 1)), Nat.mul_assoc,
      Nat.mul_div_cancel_left _ h4pos]
  rw [hin, hout, hrhs, Nat.add_mul, Nat.one_mul]

/-! ### Query-list execution and schedule invariants -/

private theorem queryList_exec {N V D : ℕ} (pol : AdversaryPolicy N V)
    (supply : Fin N → Fin D → Fin V) (w : Fin N) (rtW : Fin V) :
    ∀ (ps : List (Fin N × Fin D)) (F₀ : ColoredPointerForest N V) (grk : Fin V → ℕ),
      (∀ p ∈ ps, p.1 ≠ w) →
      (∀ c t, F₀.col (supply c t) = c) →
      (∀ c t, F₀.parent^[V] (supply c t) = rtW) →
      F₀.col rtW = w →
      ∃ (F₁ : ColoredPointerForest N V) (c : ℕ),
        ForestTrace pol (fun _ => False) F₀ grk F₁ grk 0 (ps.map fun p => supply p.1 p.2) c ∧
        ps.length ≤ c
  | [], F₀, grk, _, _, _, _ => ⟨F₀, 0, .refl F₀ grk, Nat.le_refl 0⟩
  | p :: rest, F₀, grk, hne, hsup_col, hsup_rt, hw_col => by
    let v := supply p.1 p.2
    have hne_rt : F₀.col (F₀.parent^[V] v) ≠ F₀.col v := by
      rw [hsup_rt p.1 p.2, hw_col, hsup_col p.1 p.2]
      exact (hne p List.mem_cons_self).symm
    have hpos_cc : 1 ≤ colorCrossings F₀.col (rootChain F₀ V v) := by
      refine colorCrossings_pos_of_ne F₀.col (rootChain F₀ V v) (rootChain_length_pos F₀ V v) ?_
      rw [rootChain_getElem_eq_iterate, Function.iterate_zero_apply,
        rootChain_last_eq_iterate F₀ V v (F₀.acyclic v)]
      exact hne_rt.symm
    have hrw := pol.valid_rewire F₀ v
    obtain ⟨F₁, cRest, htr, hle⟩ := queryList_exec pol supply w rtW rest (pol.rewire F₀ v) grk
      (fun q hq => hne q (List.mem_cons_of_mem p hq))
      (fun c t => by
        rw [hrw.col_eq]
        exact hsup_col c t)
      (fun c t => by
        rw [hrw.iterate_root_eq]
        exact hsup_rt c t)
      (by
        rw [hrw.col_eq]
        exact hw_col)
    refine ⟨F₁, colorCrossings F₀.col (rootChain F₀ V v) + cRest, .find v hne_rt htr, ?_⟩
    simp only [List.length_cons]
    omega

private theorem pairProduct_nodup {α β : Type} {as : List α} {bs : List β}
    (ha : as.Nodup) (hb : bs.Nodup) :
    (as.flatMap fun a => bs.map fun b => (a, b)).Nodup := by
  induction ha with
  | nil => exact List.nodup_nil
  | @cons a rest ha_not _ ih =>
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hb.map fun b₁ b₂ h => (Prod.mk.inj h).2, ih, fun p₁ hx₁ p₂ hx₂ hpq => ?_⟩
    subst hpq
    obtain ⟨a₂, ha₂, hmem⟩ := List.mem_flatMap.mp hx₂
    obtain ⟨b₂, _, heq⟩ := List.mem_map.mp hmem
    obtain ⟨b₁, _, rfl⟩ := List.mem_map.mp hx₁
    exact ha_not a₂ ha₂ (Prod.mk.inj heq).1.symm

private theorem pairProduct_length {α β : Type} (as : List α) (bs : List β) :
    (as.flatMap fun a => bs.map fun b => (a, b)).length = as.length * bs.length := by
  induction as with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
      Nat.succ_mul, Nat.add_comm]

/-- Preconditions for running an inductive hard schedule at ghost rank `r₀` with per-color root
representatives `rt` and query-token supply `supply`. -/
structure ScheduleInit {N V D : ℕ} (r₀ : ℕ)
    (F₀ : ColoredPointerForest N V) (grk₀ : Fin V → ℕ)
    (rt : Fin N → Fin V) (supply : Fin N → Fin D → Fin V) : Prop where
  /-- Each root representative `rt c` carries color `c`. -/
  rt_col : ∀ c, F₀.col (rt c) = c
  /-- Each `rt c` is initially a root. -/
  rt_par : ∀ c, F₀.parent (rt c) = rt c
  /-- Each `rt c` starts at ghost rank `r₀`. -/
  rt_grk : ∀ c, grk₀ (rt c) = r₀
  /-- Each supply token `supply c t` carries color `c`. -/
  sup_col : ∀ c t, F₀.col (supply c t) = c
  /-- Each supply token `supply c t` initially reaches `rt c`. -/
  sup_rt : ∀ c t, F₀.parent^[V] (supply c t) = rt c
  /-- Initially every pointer stays within its own color class. -/
  local_col : ∀ u : Fin V, F₀.col (F₀.parent u) = F₀.col u

/-- Postcondition witnessed by a completed level-`k` hard schedule of rank increment `rk` and
query budget `M`. -/
structure ScheduleOutcome (k rk M r₀ : ℕ) {N V D : ℕ} (pol : AdversaryPolicy N V)
    (F₀ F₁ : ColoredPointerForest N V) (grk₀ grk₁ : Fin V → ℕ)
    (rt : Fin N → Fin V) (supply : Fin N → Fin D → Fin V)
    (ps : List (Fin N × Fin D)) (crossSteps : ℕ) (w : Fin N) : Prop where
  /-- Valid trace linking only roots `rt c` with `N - 1` links and queries from `ps`. -/
  trace : ForestTrace pol (fun u => ∃ c, u = rt c) F₀ grk₀ F₁ grk₁
    (N - 1) (ps.map fun p => supply p.1 p.2) crossSteps
  /-- Each `(color, slot)` query pair is used at most once. -/
  ps_nodup : ps.Nodup
  /-- Exactly `M` queries are issued. -/
  ps_length : ps.length = M
  /-- Total color crossings are at least `k * M`. -/
  crossings_ge : k * M ≤ crossSteps
  /-- The winning representative `rt w` remains a root. -/
  win_parent : F₁.parent (rt w) = rt w
  /-- The winning representative reaches ghost rank `r₀ + rk`. -/
  win_grk : grk₁ (rt w) = r₀ + rk
  /-- Every root representative now reaches `rt w`. -/
  all_root : ∀ c : Fin N, F₁.parent^[V] (rt c) = rt w
  /-- For `rk ≥ 1`, `N / 2` distinct non-winning colors have no incoming cross-color pointers. -/
  exists_losers : 1 ≤ rk →
    ∃ lose : Fin (N / 2) → Fin N,
      Function.Injective lose ∧ (∀ j, lose j ≠ w) ∧
      ∀ j (u : Fin V), F₁.col u ≠ lose j → F₁.col (F₁.parent u) ≠ lose j

/-- Existence of a completed hard-schedule outcome at parameters `(k, rk, M, r₀)`. -/
abbrev HasSchedule (k rk M r₀ : ℕ) {N V D : ℕ} (pol : AdversaryPolicy N V)
    (F₀ : ColoredPointerForest N V) (grk₀ : Fin V → ℕ)
    (rt : Fin N → Fin V) (supply : Fin N → Fin D → Fin V) : Prop :=
  ∃ (F₁ : ColoredPointerForest N V) (grk₁ : Fin V → ℕ)
    (ps : List (Fin N × Fin D)) (crossSteps : ℕ) (w : Fin N),
    ScheduleOutcome k rk M r₀ pol F₀ F₁ grk₀ grk₁ rt supply ps crossSteps w

private def castPolicy {N₁ N₂ V : ℕ} (pol : AdversaryPolicy N₂ V) (hN : N₁ = N₂) :
    AdversaryPolicy N₁ V where
  firstWins := pol.firstWins
  rewire G v :=
    let F' := pol.rewire ⟨G.parent, Fin.cast hN ∘ G.col, G.acyclic⟩ v
    ⟨F'.parent, Fin.cast hN.symm ∘ F'.col, F'.acyclic⟩
  valid_rewire G v := by
    subst hN
    exact pol.valid_rewire G v

private theorem ScheduleInit.cast {N₁ N₂ V D : ℕ} (hN : N₁ = N₂) {r₀ : ℕ}
    {F₀ : ColoredPointerForest N₂ V} {grk₀ : Fin V → ℕ}
    {rt : Fin N₂ → Fin V} {supply : Fin N₂ → Fin D → Fin V}
    (h : ScheduleInit r₀ F₀ grk₀ rt supply) :
    ScheduleInit r₀ ⟨F₀.parent, Fin.cast hN.symm ∘ F₀.col, F₀.acyclic⟩ grk₀
      (fun x => rt (Fin.cast hN x)) (fun x t => supply (Fin.cast hN x) t) := by
  subst hN
  exact h

private theorem hardSchedule_cast {N₁ N₂ V D : ℕ} (hN : N₁ = N₂)
    {pol : AdversaryPolicy N₂ V} {F₀ : ColoredPointerForest N₂ V} {grk₀ : Fin V → ℕ}
    {rt : Fin N₂ → Fin V} {supply : Fin N₂ → Fin D → Fin V} {k rk M r₀ : ℕ}
    (h : HasSchedule k rk M r₀ (castPolicy pol hN)
      ⟨F₀.parent, Fin.cast hN.symm ∘ F₀.col, F₀.acyclic⟩ grk₀
      (fun x => rt (Fin.cast hN x)) (fun x t => supply (Fin.cast hN x) t)) :
    HasSchedule k rk M r₀ pol F₀ grk₀ rt supply := by
  subst hN
  exact h

/-! ### Base case (`k = 1`) and multi-block composition (`k + 2`) -/

private theorem hardSchedule_level_one_core {V : ℕ} (d r₀ : ℕ)
    (pol : AdversaryPolicy (2 ^ (2 * d)) V)
    (F₀ : ColoredPointerForest (2 ^ (2 * d)) V) (grk₀ : Fin V → ℕ)
    (rt : Fin (2 ^ (2 * d)) → Fin V)
    (supply : Fin (2 ^ (2 * d)) → Fin (2 * d) → Fin V)
    (hinit : ScheduleInit r₀ F₀ grk₀ rt supply) :
    HasSchedule 1 (2 * d) (hardFindCount 1 d) r₀ pol F₀ grk₀ rt supply := by
  -- Link all `2 ^ (2 * d)` roots via an equal-rank tournament.
  obtain ⟨F_mid, grk₁, w, htour⟩ :=
    tournament pol (2 * d) r₀ F₀ grk₀ rt
      (fun c₁ c₂ h => (hinit.rt_col c₁).symm.trans (h.trans (hinit.rt_col c₂)))
      hinit.rt_par hinit.rt_grk
  cases d with
  | zero =>
    have hM0 : hardFindCount 1 0 = 0 := by simp [hardFindCount]
    exact ⟨F_mid, grk₁, [], 0, w, htour.trace, List.nodup_nil, hM0.symm, by simp [hM0],
      htour.win_parent, htour.win_grk, htour.all_root, fun h => absurd h (by decide)⟩
  | succ d' =>
    -- Query all `2 * (d' + 1)` supply slots of each of the `2 ^ (2 * (d' + 1) - 1)` losers.
    have hm_pos : 1 ≤ 2 * (d' + 1) := by omega
    obtain ⟨ls, hlose_inj, hlose_ne, hlose_no⟩ := htour.exists_losers hm_pos
    let L := 2 ^ (2 * (d' + 1) - 1)
    let ps : List (Fin (2 ^ (2 * (d' + 1))) × Fin (2 * (d' + 1))) :=
      ((List.finRange L).map ls).flatMap fun c =>
        (List.finRange (2 * (d' + 1))).map fun t => (c, t)
    have hps_nd : ps.Nodup :=
      pairProduct_nodup ((List.nodup_finRange L).map hlose_inj) (List.nodup_finRange _)
    have hpow : 2 ^ (2 * (d' + 1)) = L * 2 := by
      calc 2 ^ (2 * (d' + 1)) = 2 ^ (2 * (d' + 1) - 1 + 1) :=
            congrArg (2 ^ ·) (Nat.sub_add_cancel hm_pos).symm
        _ = L * 2 := Nat.pow_succ 2 (2 * (d' + 1) - 1)
    have hps_len : ps.length = hardFindCount 1 (d' + 1) := by
      rw [pairProduct_length, List.length_map, List.length_finRange, List.length_finRange]
      simp only [hardFindCount, hardRank_one, Nat.sub_self, Nat.pow_zero, Nat.div_one]
      rw [hpow, ← Nat.mul_assoc L 2 (d' + 1), Nat.mul_comm (L * 2) (d' + 1)]
    have hps_ne : ∀ p ∈ ps, p.1 ≠ w := by
      intro p hp
      obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hm
      exact hlose_ne j
    have hsup_rt_mid : ∀ c t, F_mid.parent^[V] (supply c t) = rt w := fun c t =>
      (htour.trace.same_root ((hinit.sup_rt c t).trans
        (Function.iterate_fixed (hinit.rt_par c) V).symm)).trans (htour.all_root c)
    obtain ⟨F₁, crossSteps, htr₂, hle⟩ :=
      queryList_exec pol supply w (rt w) ps F_mid grk₁ hps_ne
        (fun c t => (htour.trace.col_eq ▸ hinit.sup_col c t))
        hsup_rt_mid (htour.trace.col_eq ▸ hinit.rt_col w)
    -- Combine the tournament and query traces and re-establish loser invariants on `F₁`.
    have htr_full := htour.trace.trans (htr₂.mono fun _ h => False.elim h)
    simp only [List.nil_append, Nat.zero_add, Nat.add_zero] at htr_full
    have hrt_all₁ : ∀ c, F₁.parent^[V] (rt c) = rt w := fun c =>
      (htr₂.iterate_root_eq_of_empty (rt c)).trans (htour.all_root c)
    have hpar_w₁ : F₁.parent (rt w) = rt w := by
      have h := F₁.acyclic (rt w)
      rwa [hrt_all₁ w] at h
    have hdiv : 2 ^ (2 * (d' + 1)) / 2 = L := by
      rw [hpow]
      exact Nat.mul_div_cancel L (by decide)
    refine ⟨F₁, grk₁, ps, crossSteps, w, htr_full, hps_nd, hps_len,
      by omega, hpar_w₁, htour.win_grk, hrt_all₁, fun _ => ?_⟩
    refine ⟨ls ∘ Fin.cast hdiv, hlose_inj.comp (Fin.cast_injective _),
      fun j => hlose_ne _, fun j => ?_⟩
    have hmid_no := hlose_no (Fin.cast hdiv j) fun u hu => by rwa [hinit.local_col u]
    rw [hinit.rt_col] at hmid_no
    exact htr₂.no_enter id (ls (Fin.cast hdiv j)) (fun _ h => False.elim h) hmid_no

section BlockComposition

private def blockJoin {K S : ℕ} (B : Fin K) (x : Fin S) : Fin (K * S) :=
  ⟨B.val * S + x.val, Nat.mul_comm S B.val ▸ Nat.mul_add_lt_mul_of_lt_of_lt B.isLt x.isLt⟩

@[simp] private theorem blockJoin_div {K S : ℕ} (B : Fin K) (x : Fin S) :
    (blockJoin B x).val / S = B.val := by
  have hS : 0 < S := Nat.zero_lt_of_lt x.isLt
  change (B.val * S + x.val) / S = B.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt x.isLt, Nat.zero_add]

@[simp] private theorem blockJoin_mod {K S : ℕ} (B : Fin K) (x : Fin S) :
    (blockJoin B x).val % S = x.val := by
  change (B.val * S + x.val) % S = x.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]

private theorem blockJoin_injective {K S : ℕ} :
    ∀ {B₁ B₂ : Fin K} {x₁ x₂ : Fin S}, blockJoin B₁ x₁ = blockJoin B₂ x₂ → B₁ = B₂ ∧ x₁ = x₂ := by
  intro B₁ B₂ x₁ x₂ h
  have hv := congrArg Fin.val h
  exact ⟨Fin.ext (by rw [← blockJoin_div B₁ x₁, hv, blockJoin_div B₂ x₂]),
    Fin.ext (by rw [← blockJoin_mod B₁ x₁, hv, blockJoin_mod B₂ x₂])⟩

private theorem blockJoin_eq_of_div_mod {K S : ℕ} (hS : 0 < S) (c : Fin (K * S)) :
    c = blockJoin (coarseColor c) ⟨c.val % S, Nat.mod_lt _ hS⟩ := by
  apply Fin.ext
  change c.val = c.val / S * S + c.val % S
  rw [Nat.mul_comm (c.val / S) S, Nat.div_add_mod]

private structure BlockDone {K S V : ℕ} (r₀ s : ℕ) (col₀ : Fin V → Fin (K * S))
    (rt : Fin (K * S) → Fin V) (G : ColoredPointerForest (K * S) V) (grk : Fin V → ℕ)
    (B : Fin K) (w : Fin S) (lose : Fin (S / 2) → Fin S) : Prop where
  win_par : G.parent (rt (blockJoin B w)) = rt (blockJoin B w)
  win_grk : grk (rt (blockJoin B w)) = r₀ + s
  all_root : ∀ x : Fin S, G.parent^[V] (rt (blockJoin B x)) = rt (blockJoin B w)
  lose_inj : Function.Injective lose
  lose_ne : ∀ j, lose j ≠ w
  lose_no_enter : ∀ j (u : Fin V), col₀ u ≠ blockJoin B (lose j) →
    col₀ (G.parent u) ≠ blockJoin B (lose j)

private theorem BlockDone.preserve_outside {K S V : ℕ} {r₀ s : ℕ}
    {pol : AdversaryPolicy (K * S) V} {col₀ : Fin V → Fin (K * S)}
    {rt : Fin (K * S) → Fin V} {Gt G₁ : ColoredPointerForest (K * S) V}
    {grkt grk₁ : Fin V → ℕ} {B B₀ : Fin K} {w : Fin S} {lose : Fin (S / 2) → Fin S}
    {nl c : ℕ} {qs : List (Fin V)}
    (hB : B ≠ B₀) (hrt_col : ∀ c, col₀ (rt c) = c)
    (htr : ForestTrace pol (fun u => ∃ x : Fin S, u = rt (blockJoin B₀ x))
      Gt grkt G₁ grk₁ nl qs c)
    (hcl : ∀ u : Fin V, (col₀ u).val / S = B₀.val → (col₀ (G₁.parent u)).val / S = B₀.val)
    (hout : ∀ u : Fin V, (col₀ u).val / S ≠ B₀.val → G₁.parent u = Gt.parent u)
    (hprev : BlockDone r₀ s col₀ rt Gt grkt B w lose) :
    BlockDone r₀ s col₀ rt G₁ grk₁ B w lose := by
  have hB_ne : ∀ x : Fin S, (col₀ (rt (blockJoin B x))).val / S ≠ B₀.val := fun x => by
    rw [hrt_col, blockJoin_div]
    exact Fin.val_ne_of_ne hB
  have hpar₁ : G₁.parent (rt (blockJoin B w)) = rt (blockJoin B w) :=
    (hout _ (hB_ne w)).trans hprev.win_par
  refine ⟨hpar₁, ?_, fun x => ?_, hprev.lose_inj, hprev.lose_ne, fun j u hu => ?_⟩
  · rw [htr.grk_of_not_R fun ⟨x, hx⟩ =>
      hB_ne w (by rw [hx, hrt_col, blockJoin_div])]
    exact hprev.win_grk
  · exact (htr.same_root ((hprev.all_root x).trans
      (Function.iterate_fixed hprev.win_par V).symm)).trans (Function.iterate_fixed hpar₁ V)
  · by_cases hut : (col₀ u).val / S = B₀.val
    · intro heq
      have hd := hcl u hut
      rw [heq, blockJoin_div] at hd
      exact Fin.val_ne_of_ne hB hd
    · rw [hout u hut]
      exact hprev.lose_no_enter j u hu

private theorem BlockDone.ofBlockTrace {K S V : ℕ} {r₀ s : ℕ}
    (hS : 0 < S) {col₀ : Fin V → Fin (K * S)} {rt : Fin (K * S) → Fin V}
    {Fblk₁ : ColoredPointerForest S V} {grk₁ : Fin V → ℕ}
    {B₀ : Fin K} {w₀ : Fin S} {lose₀ : Fin (S / 2) → Fin S}
    (hblk_col : Fblk₁.col = blockColor col₀ B₀ hS)
    (hblk_cl : ∀ u : Fin V, (col₀ (Fblk₁.parent u)).val / S = (col₀ u).val / S)
    (hpar : Fblk₁.parent (rt (blockJoin B₀ w₀)) = rt (blockJoin B₀ w₀))
    (hgrk : grk₁ (rt (blockJoin B₀ w₀)) = r₀ + s)
    (hall : ∀ x : Fin S, Fblk₁.parent^[V] (rt (blockJoin B₀ x)) = rt (blockJoin B₀ w₀))
    (hinj : Function.Injective lose₀) (hne : ∀ j, lose₀ j ≠ w₀)
    (hno : ∀ j (u : Fin V), Fblk₁.col u ≠ lose₀ j → Fblk₁.col (Fblk₁.parent u) ≠ lose₀ j) :
    BlockDone r₀ s col₀ rt ⟨Fblk₁.parent, col₀, Fblk₁.acyclic⟩ grk₁ B₀ w₀ lose₀ := by
  refine ⟨hpar, hgrk, hall, hinj, hne, fun j u hu => ?_⟩
  by_cases hut : (col₀ u).val / S = B₀.val
  · have hblk_ne : Fblk₁.col u ≠ lose₀ j := by
      rw [hblk_col]
      intro hmod
      have hmv : (col₀ u).val % S = (lose₀ j).val := by
        simpa only [blockColor, hut, ↓reduceIte] using congrArg Fin.val hmod
      apply hu
      apply Fin.ext
      rw [← Nat.div_add_mod (col₀ u).val S, ← Nat.div_add_mod (blockJoin B₀ (lose₀ j)).val S,
        hut, hmv, blockJoin_div, blockJoin_mod]
    have hres := hno j u hblk_ne
    intro heq
    apply hres
    rw [hblk_col]
    exact Fin.ext (by simp only [blockColor, heq, blockJoin_div, blockJoin_mod, ↓reduceIte])
  · intro heq
    have hd := hblk_cl u
    rw [heq, blockJoin_div] at hd
    exact hut hd.symm

private structure BlockPhaseOutcome {K S V d : ℕ} (k_lvl s M r₀ : ℕ)
    (pol : AdversaryPolicy (K * S) V) (G₀ Gt : ColoredPointerForest (K * S) V)
    (grk₀ grkt : Fin V → ℕ) (rt : Fin (K * S) → Fin V)
    (sup : Fin (K * S) → Fin (2 * (d + 1)) → Fin V) (t : ℕ) (ht : t ≤ K)
    (pst : List (Fin (K * S) × Fin (2 * (d + 1)))) (ct : ℕ)
    (wB : Fin t → Fin S) (loseB : Fin t → Fin (S / 2) → Fin S) : Prop where
  col_eq : Gt.col = G₀.col
  trace : ForestTrace pol
    (fun u => ∃ (B : Fin K) (x : Fin S), B.val < t ∧ u = rt (blockJoin B x))
    G₀ grk₀ Gt grkt (t * (S - 1)) (pst.map fun p => sup p.1 p.2) ct
  ps_nodup : pst.Nodup
  ps_mem : ∀ p ∈ pst, p.1.val / S < t ∧ p.2.val < 2 * d
  ps_length : pst.length = t * M
  crossings_ge : k_lvl * pst.length ≤ ct
  block_closed : ∀ u : Fin V, (G₀.col (Gt.parent u)).val / S = (G₀.col u).val / S
  outside_eq : ∀ u : Fin V, t ≤ (G₀.col u).val / S → Gt.parent u = G₀.parent u
  blocks : ∀ bIdx : Fin t,
    BlockDone r₀ s G₀.col rt Gt grkt ⟨bIdx.val, Nat.lt_of_lt_of_le bIdx.isLt ht⟩
      (wB bIdx) (loseB bIdx)

private def BlockPhaseState {K S V d : ℕ} (k_lvl s M r₀ : ℕ)
    (pol : AdversaryPolicy (K * S) V) (G₀ : ColoredPointerForest (K * S) V)
    (grk₀ : Fin V → ℕ) (rt : Fin (K * S) → Fin V)
    (sup : Fin (K * S) → Fin (2 * (d + 1)) → Fin V) (t : ℕ) (ht : t ≤ K) : Prop :=
  ∃ (Gt : ColoredPointerForest (K * S) V) (grkt : Fin V → ℕ)
    (pst : List (Fin (K * S) × Fin (2 * (d + 1)))) (ct : ℕ)
    (wB : Fin t → Fin S) (loseB : Fin t → Fin (S / 2) → Fin S),
    BlockPhaseOutcome k_lvl s M r₀ pol G₀ Gt grk₀ grkt rt sup t ht pst ct wB loseB

private theorem ScheduleInit.onBlock {K S V d r₀ : ℕ} (hS : 0 < S) {t : ℕ} (ht : t < K)
    {pol : AdversaryPolicy (K * S) V} {G₀ Gt : ColoredPointerForest (K * S) V}
    {grk₀ grkt : Fin V → ℕ} {rt : Fin (K * S) → Fin V}
    {sup : Fin (K * S) → Fin (2 * (d + 1)) → Fin V} {nl c : ℕ} {qs : List (Fin V)}
    (hinit : ScheduleInit r₀ G₀ grk₀ rt sup)
    (htr : ForestTrace pol
      (fun u => ∃ (B : Fin K) (x : Fin S), B.val < t ∧ u = rt (blockJoin B x))
      G₀ grk₀ Gt grkt nl qs c)
    (hblk_cl : ∀ u : Fin V, (G₀.col (Gt.parent u)).val / S = (G₀.col u).val / S)
    (hout : ∀ u : Fin V, t ≤ (G₀.col u).val / S → Gt.parent u = G₀.parent u) :
    ScheduleInit r₀ ⟨Gt.parent, blockColor G₀.col ⟨t, ht⟩ hS, Gt.acyclic⟩ grkt
      (fun x => rt (blockJoin ⟨t, ht⟩ x))
      (fun x (q : Fin (2 * d)) => sup (blockJoin ⟨t, ht⟩ x) ⟨q.val, by omega⟩) := by
  let B₀ : Fin K := ⟨t, ht⟩
  have hrt_par : ∀ x : Fin S, Gt.parent (rt (blockJoin B₀ x)) = rt (blockJoin B₀ x) := fun x =>
    (hout _ (by rw [hinit.rt_col, blockJoin_div])).trans (hinit.rt_par _)
  refine ⟨fun x => Fin.ext (by simp only [blockColor, hinit.rt_col, blockJoin_div, blockJoin_mod,
      ↓reduceIte]),
    hrt_par, fun x => ?_,
    fun x q => Fin.ext (by simp only [blockColor, hinit.sup_col, blockJoin_div, blockJoin_mod,
      ↓reduceIte]),
    fun x q => (htr.same_root ((hinit.sup_rt _ _).trans
      (Function.iterate_fixed (hinit.rt_par _) V).symm)).trans
        (Function.iterate_fixed (hrt_par x) V),
    fun u => by
      simp only [blockColor, hblk_cl u]
      by_cases hu : (G₀.col u).val / S = t
      · simp only [hu, ↓reduceIte, hout u (Nat.le_of_eq hu.symm), hinit.local_col u]
      · simp only [hu, ↓reduceIte]⟩
  rw [htr.grk_of_not_R fun ⟨B, y, hBt, heq⟩ => by
    have hB := (blockJoin_injective ((hinit.rt_col _).symm.trans
      ((congrArg G₀.col heq).trans (hinit.rt_col _)))).1
    simp only [Fin.ext_iff] at hB
    omega]
  exact hinit.rt_grk _

private theorem ScheduleInit.onCoarse {K S V d b r₀ s : ℕ} {hS_half : S / 2 = 2 * b}
    {pol : AdversaryPolicy (K * S) V} {G₀ GK : ColoredPointerForest (K * S) V}
    {grk₀ grkK : Fin V → ℕ} {rt : Fin (K * S) → Fin V}
    {sup : Fin (K * S) → Fin (2 * (d + 1)) → Fin V} {nl c : ℕ} {qs : List (Fin V)}
    {R : Fin V → Prop} {wB : Fin K → Fin S} {loseB : Fin K → Fin (S / 2) → Fin S}
    (hinit : ScheduleInit r₀ G₀ grk₀ rt sup)
    (htr : ForestTrace pol R G₀ grk₀ GK grkK nl qs c)
    (hblk : ∀ u : Fin V, (G₀.col (GK.parent u)).val / S = (G₀.col u).val / S)
    (hblocks : ∀ B, BlockDone r₀ s G₀.col rt GK grkK B (wB B) (loseB B)) :
    ScheduleInit (r₀ + s) ⟨GK.parent, coarseColor ∘ G₀.col, GK.acyclic⟩ grkK
      (fun B => rt (blockJoin B (wB B)))
      (fun B j => sup (blockJoin B (loseB B (Fin.cast hS_half.symm j))) ⟨2 * d, by omega⟩) :=
  { rt_col := fun B => Fin.ext (by
      change (G₀.col (rt (blockJoin B (wB B)))).val / S = B.val
      rw [hinit.rt_col, blockJoin_div])
    rt_par := fun B => (hblocks B).win_par
    rt_grk := fun B => (hblocks B).win_grk
    sup_col := fun B j => Fin.ext (by
      change (G₀.col (sup (blockJoin B _) _)).val / S = B.val
      rw [hinit.sup_col, blockJoin_div])
    sup_rt := fun B j =>
      (htr.same_root ((hinit.sup_rt _ _).trans
        (Function.iterate_fixed (hinit.rt_par _) V).symm)).trans ((hblocks B).all_root _)
    local_col := fun u => Fin.ext (hblk u) }

private theorem blockPhase_step {K S V d : ℕ} {k_lvl s M r₀ t : ℕ}
    (hS : 0 < S) (hs : 1 ≤ s) (ht : t + 1 ≤ K)
    {pol : AdversaryPolicy (K * S) V} {G₀ : ColoredPointerForest (K * S) V}
    {grk₀ : Fin V → ℕ} {rt : Fin (K * S) → Fin V}
    {sup : Fin (K * S) → Fin (2 * (d + 1)) → Fin V}
    (hinit : ScheduleInit r₀ G₀ grk₀ rt sup)
    (hinner : ∀ (Fblk₀ : ColoredPointerForest S V) (grk : Fin V → ℕ)
      (rtBlk : Fin S → Fin V) (supBlk : Fin S → Fin (2 * d) → Fin V),
      ScheduleInit r₀ Fblk₀ grk rtBlk supBlk →
      HasSchedule k_lvl s M r₀ (recolorPolicy pol G₀.col) Fblk₀ grk rtBlk supBlk)
    (hprev : BlockPhaseState k_lvl s M r₀ pol G₀ grk₀ rt sup t (Nat.le_of_succ_le ht)) :
    BlockPhaseState k_lvl s M r₀ pol G₀ grk₀ rt sup (t + 1) ht := by
  -- Run the inner schedule inside block `B₀ = ⟨t, ht⟩` and lift it back to `Fin (K * S)`.
  obtain ⟨Gt, grkt, pst, ct, wB, loseB, hp⟩ := hprev
  let B₀ : Fin K := ⟨t, ht⟩
  let Fblk₀ : ColoredPointerForest S V := ⟨Gt.parent, blockColor G₀.col B₀ hS, Gt.acyclic⟩
  let rtBlk : Fin S → Fin V := fun x => rt (blockJoin B₀ x)
  let supBlk : Fin S → Fin (2 * d) → Fin V := fun x q => sup (blockJoin B₀ x) ⟨q.val, by omega⟩
  obtain ⟨Fblk₁, grk₁, psBlk, cBlk, w₀, hblk⟩ :=
    hinner Fblk₀ grkt rtBlk supBlk (hinit.onBlock hS ht hp.trace hp.block_closed hp.outside_eq)
  obtain ⟨lose₀, hlose₀_inj, hlose₀_ne, hlose₀_no⟩ := hblk.exists_losers hs
  let G₁ : ColoredPointerForest (K * S) V := ⟨Fblk₁.parent, G₀.col, Fblk₁.acyclic⟩
  have hR_B₀ : ∀ u, (∃ x : Fin S, u = rtBlk x) → (G₀.col u).val / S = t := by
    rintro _ ⟨x, rfl⟩
    rw [hinit.rt_col, blockJoin_div]
  have hqs_B₀ : ∀ v ∈ psBlk.map fun p => supBlk p.1 p.2, (G₀.col v).val / S = t := by
    intro v hv
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
    rw [hinit.sup_col, blockJoin_div]
  have htrLift : ForestTrace pol (fun u => ∃ x : Fin S, u = rtBlk x) Gt grkt G₁ grk₁
      (S - 1) (psBlk.map fun p => supBlk p.1 p.2) cBlk := by
    have hGt_eq : Gt = ⟨Fblk₀.parent, G₀.col, Fblk₀.acyclic⟩ := by
      ext u <;> simp only [Fblk₀, hp.col_eq]
    rw [hGt_eq]
    exact ForestTrace.blockLift pol G₀.col B₀ hS hblk.trace rfl
      (fun u hu => (hp.block_closed u).trans hu) hR_B₀ hqs_B₀
  obtain ⟨hcl_B₀, hout_B₀⟩ := htrLift.closed_outside
    (S := fun u => (G₀.col u).val / S = t)
    (fun u hu => (hp.block_closed u).trans hu) hR_B₀ hqs_B₀
  -- Append block `B₀`'s queries and verify block-closure, disjointness, and per-block invariants.
  let liftPair : Fin S × Fin (2 * d) → Fin (K * S) × Fin (2 * (d + 1)) :=
    fun p => (blockJoin B₀ p.1, ⟨p.2.val, by omega⟩)
  let ps₁ := pst ++ psBlk.map liftPair
  have htr_comb : ForestTrace pol
      (fun u => ∃ (B : Fin K) (x : Fin S), B.val < t + 1 ∧ u = rt (blockJoin B x))
      G₀ grk₀ G₁ grk₁ ((t + 1) * (S - 1)) (ps₁.map fun p => sup p.1 p.2) (ct + cBlk) := by
    have hmap_eq : (ps₁.map fun p => sup p.1 p.2) =
        (pst.map fun p => sup p.1 p.2) ++ (psBlk.map fun p => supBlk p.1 p.2) := by
      simp only [ps₁, List.map_append, List.map_map]
      rfl
    rw [Nat.succ_mul, hmap_eq]
    exact (hp.trace.mono fun _ ⟨B, x, hB, hu⟩ => ⟨B, x, Nat.lt_succ_of_lt hB, hu⟩).trans
      (htrLift.mono fun _ ⟨x, hu⟩ => ⟨B₀, x, Nat.lt_succ_self t, hu⟩)
  have hps₁_nd : ps₁.Nodup := by
    refine List.nodup_append.mpr
      ⟨hp.ps_nodup, hblk.ps_nodup.map fun p₁ p₂ h => ?_, fun p₁ hp₁ p₂ hp₂ hpq => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (blockJoin_injective h1).2 (Fin.ext (Fin.mk.inj h2))
    · subst hpq
      have hlt_t := (hp.ps_mem p₁ hp₁).1
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp₂
      simp only [liftPair, blockJoin_div, B₀] at hlt_t
      omega
  have hps₁_mem : ∀ p ∈ ps₁, p.1.val / S < t + 1 ∧ p.2.val < 2 * d := by
    intro p hp_mem
    rcases List.mem_append.mp hp_mem with hp₁ | hp₂
    · exact ⟨Nat.lt_succ_of_lt (hp.ps_mem p hp₁).1, (hp.ps_mem p hp₁).2⟩
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp₂
      exact ⟨Nat.lt_succ_of_le (Nat.le_of_eq (blockJoin_div B₀ q.1)), q.2.isLt⟩
  have hblk_cl₁ : ∀ u : Fin V, (G₀.col (G₁.parent u)).val / S = (G₀.col u).val / S := fun u => by
    by_cases hu : (G₀.col u).val / S = t
    · exact (hcl_B₀ u hu).trans hu.symm
    · rw [hout_B₀ u hu]
      exact hp.block_closed u
  let wB' : Fin (t + 1) → Fin S := fun i => if hi : i.val < t then wB ⟨i.val, hi⟩ else w₀
  let loseB' : Fin (t + 1) → Fin (S / 2) → Fin S :=
    fun i => if hi : i.val < t then loseB ⟨i.val, hi⟩ else lose₀
  refine ⟨G₁, grk₁, ps₁, ct + cBlk, wB', loseB', rfl, htr_comb, hps₁_nd, hps₁_mem,
    by simp only [ps₁, List.length_append, List.length_map, hp.ps_length, hblk.ps_length,
      Nat.succ_mul],
    by rw [List.length_append, List.length_map, Nat.mul_add, hblk.ps_length]
       exact Nat.add_le_add hp.crossings_ge hblk.crossings_ge,
    hblk_cl₁, fun u hu => (hout_B₀ u (by omega)).trans (hp.outside_eq u (by omega)), fun bIdx => ?_⟩
  by_cases hi : bIdx.val < t
  · simp only [wB', loseB', hi, ↓reduceDIte]
    exact (hp.blocks ⟨bIdx.val, hi⟩).preserve_outside
      (Fin.ne_of_val_ne (Nat.ne_of_lt hi)) hinit.rt_col htrLift hcl_B₀ hout_B₀
  · have hB_eq : (⟨bIdx.val, Nat.lt_of_lt_of_le bIdx.isLt ht⟩ : Fin K) = B₀ :=
      Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ bIdx.isLt) (Nat.le_of_not_lt hi))
    simp only [wB', loseB', hi, ↓reduceDIte, hB_eq]
    exact BlockDone.ofBlockTrace hS hblk.trace.col_eq hblk_cl₁ hblk.win_parent hblk.win_grk
      hblk.all_root hlose₀_inj hlose₀_ne hlose₀_no

private theorem runBlockPhase {K S V d : ℕ} {k_lvl s M r₀ : ℕ}
    (hS : 0 < S) (hs : 1 ≤ s)
    {pol : AdversaryPolicy (K * S) V} {G₀ : ColoredPointerForest (K * S) V}
    {grk₀ : Fin V → ℕ} {rt : Fin (K * S) → Fin V}
    {sup : Fin (K * S) → Fin (2 * (d + 1)) → Fin V}
    (hinit : ScheduleInit r₀ G₀ grk₀ rt sup)
    (hinner : ∀ (Fblk₀ : ColoredPointerForest S V) (grk : Fin V → ℕ)
      (rtBlk : Fin S → Fin V) (supBlk : Fin S → Fin (2 * d) → Fin V),
      ScheduleInit r₀ Fblk₀ grk rtBlk supBlk →
      HasSchedule k_lvl s M r₀ (recolorPolicy pol G₀.col) Fblk₀ grk rtBlk supBlk) :
    ∀ (t : ℕ) (ht : t ≤ K), BlockPhaseState k_lvl s M r₀ pol G₀ grk₀ rt sup t ht
  | 0, _ => by
    refine ⟨G₀, grk₀, [], 0, Fin.elim0, Fin.elim0, rfl, ?_,
      List.nodup_nil, fun _ h => False.elim (List.not_mem_nil h),
      (Nat.zero_mul _).symm, Nat.le_refl 0,
      fun u => by rw [hinit.local_col u], fun _ _ => rfl, fun i => Fin.elim0 i⟩
    rw [Nat.zero_mul, List.map_nil]
    exact .refl G₀ grk₀
  | t + 1, ht => blockPhase_step hS hs ht hinit hinner (runBlockPhase hS hs hinit hinner t _)

private theorem combineBlockLosers {K S V b : ℕ} {r₀ s : ℕ}
    {pol : AdversaryPolicy (K * S) V} {col₀ : Fin V → Fin (K * S)}
    {rt : Fin (K * S) → Fin V} {GK G₂ : ColoredPointerForest (K * S) V}
    {grkK grk₂ : Fin V → ℕ} {nl c : ℕ} {qs : List (Fin V)}
    {wB : Fin K → Fin S} {loseB : Fin K → Fin (S / 2) → Fin S} (Bwin : Fin K)
    (hS_eq : S = 4 * b) (hb_pos : 0 < b) (hrt_col : ∀ c, col₀ (rt c) = c)
    (hGK_col : GK.col = col₀)
    (hblocks : ∀ B, BlockDone r₀ s col₀ rt GK grkK B (wB B) (loseB B))
    (htr : ForestTrace pol (fun u => ∃ B : Fin K, u = rt (blockJoin B (wB B)))
      GK grkK G₂ grk₂ nl qs c) :
    ∃ loseAll : Fin (K * S / 2) → Fin (K * S),
      Function.Injective loseAll ∧
      (∀ idx, loseAll idx ≠ blockJoin Bwin (wB Bwin)) ∧
      (∀ idx (u : Fin V), G₂.col u ≠ loseAll idx → G₂.col (G₂.parent u) ≠ loseAll idx) := by
  have hS_half : S / 2 = 2 * b := by omega
  have hSh_pos : 0 < S / 2 := by omega
  have hhalf_eq : K * (S / 2) = K * S / 2 := by
    calc K * (S / 2) = K * (2 * b) := by rw [hS_half]
      _ = K * (2 * b) * 2 / 2 := (Nat.mul_div_cancel _ (by decide)).symm
      _ = K * (4 * b) / 2 := by
        rw [Nat.mul_assoc]
        congr 2
        omega
      _ = K * S / 2 := by rw [← hS_eq]
  let idxB : Fin (K * S / 2) → Fin K := fun idx =>
    ⟨idx.val / (S / 2),
      Nat.div_lt_of_lt_mul (Nat.mul_comm (S / 2) K ▸ hhalf_eq.symm ▸ idx.isLt)⟩
  let idxJ : Fin (K * S / 2) → Fin (S / 2) := fun idx => ⟨idx.val % (S / 2), Nat.mod_lt _ hSh_pos⟩
  let loseAll : Fin (K * S / 2) → Fin (K * S) := fun idx =>
    blockJoin (idxB idx) (loseB (idxB idx) (idxJ idx))
  refine ⟨loseAll, ?_, ?_, ?_⟩
  · intro i₁ i₂ heq
    obtain ⟨hB, hl⟩ := blockJoin_injective heq
    have hj_eq : idxJ i₁ = idxJ i₂ := by
      have hl' : ∀ (a c : Fin K) (ja jc : Fin (S / 2)),
          a = c → loseB a ja = loseB c jc → ja = jc := by
        rintro a _ ja jc rfl h
        exact (hblocks a).lose_inj h
      exact hl' _ _ _ _ hB hl
    have hBval : i₁.val / (S / 2) = i₂.val / (S / 2) := congrArg Fin.val hB
    have hJval : i₁.val % (S / 2) = i₂.val % (S / 2) := congrArg Fin.val hj_eq
    exact Fin.ext (by
      rw [← Nat.div_add_mod i₁.val (S / 2), ← Nat.div_add_mod i₂.val (S / 2), hBval, hJval])
  · intro idx heq
    obtain ⟨hB, hl⟩ := blockJoin_injective heq
    cases hB
    exact (hblocks (idxB idx)).lose_ne (idxJ idx) hl
  · intro idx
    exact htr.no_enter id (loseAll idx)
      (fun _ ⟨B', hB'⟩ => by
        subst hB'
        change GK.col (rt (blockJoin B' (wB B'))) ≠ loseAll idx
        rw [hGK_col, hrt_col]
        intro heq
        obtain ⟨hBeq, hweq⟩ := blockJoin_injective heq
        cases hBeq
        exact (hblocks (idxB idx)).lose_ne (idxJ idx) hweq.symm)
      (by simpa only [hGK_col, id_eq] using (hblocks (idxB idx)).lose_no_enter (idxJ idx))

private theorem composeCoarsePhase {K S V d b k s rOut M_in M_out M_all r₀ : ℕ}
    (hS_eq : S = 4 * b) (hb_pos : 0 < b) (hK_pos : 1 ≤ K)
    (hM_eq : K * M_in + M_out = M_all)
    {pol : AdversaryPolicy (K * S) V} {G₀ : ColoredPointerForest (K * S) V}
    {grk₀ : Fin V → ℕ} {rt : Fin (K * S) → Fin V}
    {sup : Fin (K * S) → Fin (2 * (d + 1)) → Fin V}
    (hinit : ScheduleInit r₀ G₀ grk₀ rt sup)
    (hphase1 : BlockPhaseState (k + 2) s M_in r₀ pol G₀ grk₀ rt sup K (Nat.le_refl K))
    (houter : ∀ (Fout₀ : ColoredPointerForest K V) (grk : Fin V → ℕ)
      (rtOut : Fin K → Fin V) (supOut : Fin K → Fin (2 * b) → Fin V),
      ScheduleInit (r₀ + s) Fout₀ grk rtOut supOut →
      HasSchedule (k + 1) rOut M_out (r₀ + s) (recolorPolicy pol G₀.col) Fout₀ grk rtOut supOut) :
    HasSchedule (k + 2) (s + rOut) M_all r₀ pol G₀ grk₀ rt sup := by
  -- Coarsen each finished block to a single color and run the level-`(k + 1)` outer schedule.
  have hS_pos : 0 < S := by omega
  have hS_half : S / 2 = 2 * b := by omega
  obtain ⟨GK, grkK, psK, cK, wB, loseB, hp⟩ := hphase1
  let Fout₀ : ColoredPointerForest K V := ⟨GK.parent, coarseColor ∘ G₀.col, GK.acyclic⟩
  let rtOut : Fin K → Fin V := fun B => rt (blockJoin B (wB B))
  let qSlot : Fin (2 * (d + 1)) := ⟨2 * d, by omega⟩
  let liftOut : Fin K × Fin (2 * b) → Fin (K * S) × Fin (2 * (d + 1)) :=
    fun p => (blockJoin p.1 (loseB p.1 (Fin.cast hS_half.symm p.2)), qSlot)
  let supOut : Fin K → Fin (2 * b) → Fin V := fun B j => sup (liftOut (B, j)).1 qSlot
  have hliftOut_fst_inj : Function.Injective (fun p : Fin K × Fin (2 * b) => (liftOut p).1) := by
    rintro ⟨B₁, j₁⟩ ⟨B₂, j₂⟩ h
    obtain ⟨hB, hl⟩ := blockJoin_injective h
    subst hB
    exact Prod.ext rfl (Fin.cast_injective _ ((hp.blocks B₁).lose_inj hl))
  obtain ⟨Fout₁, grk₂, psOut, cCoarse, Bwin, hout⟩ :=
    houter Fout₀ grkK rtOut supOut
      (hinit.onCoarse (hS_half := hS_half) hp.trace hp.block_closed hp.blocks)
  -- Star-lift the coarse outer trace to gain `+1` crossing on every outer query.
  have hqsOut_nd : ((psOut.map fun p => supOut p.1 p.2).map G₀.col).Nodup := by
    rw [List.map_map]
    exact hout.ps_nodup.map fun p₁ p₂ h =>
      hliftOut_fst_inj (by simpa only [Function.comp_apply, supOut, hinit.sup_col] using h)
  obtain ⟨cFine, htrStar, hcFine_le⟩ := ForestTrace.starLift pol G₀.col hout.trace rfl hqsOut_nd
    (fun v hv _ ⟨B', hB'⟩ => by
      subst hB'
      obtain ⟨⟨Bp, jp⟩, _, rfl⟩ := List.mem_map.mp hv
      simp only [rtOut, supOut, hinit.rt_col, hinit.sup_col, liftOut]
      intro heq
      obtain ⟨hBeq, hweq⟩ := blockJoin_injective heq
      subst hBeq
      exact (hp.blocks B').lose_ne _ hweq.symm)
    (fun v hv u hu => by
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hv
      simp only [supOut, hinit.sup_col, liftOut] at hu ⊢
      exact (hp.blocks p.1).lose_no_enter _ u hu)
    (fun _ _ u hu => by
      change (G₀.col (GK.parent u)).val / S = _
      rw [hp.block_closed u, hu])
  -- Concatenate inner block traces with the star-lifted outer trace and verify `ScheduleOutcome`.
  let G₂ : ColoredPointerForest (K * S) V := ⟨Fout₁.parent, G₀.col, Fout₁.acyclic⟩
  have hGK_eq : GK = ⟨Fout₀.parent, G₀.col, Fout₀.acyclic⟩ := by
    ext u <;> simp only [Fout₀, hp.col_eq]
  let psAll := psK ++ psOut.map liftOut
  have htrAll : ForestTrace pol (fun u => ∃ c, u = rt c) G₀ grk₀ G₂ grk₂
      (K * S - 1) (psAll.map fun p => sup p.1 p.2) (cK + cFine) := by
    have hlinks_eq : K * (S - 1) + (K - 1) = K * S - 1 := by
      have hKS : K ≤ K * S := Nat.le_mul_of_pos_right K hS_pos
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      omega
    have hqs_eq : (psAll.map fun p => sup p.1 p.2) =
        (psK.map fun p => sup p.1 p.2) ++ (psOut.map fun p => supOut p.1 p.2) := by
      simp only [psAll, List.map_append, List.map_map]
      rfl
    rw [← hlinks_eq, hqs_eq]
    exact (hp.trace.mono fun _ ⟨B, x, _, hu⟩ => ⟨blockJoin B x, hu⟩).trans
      (hGK_eq.symm ▸ htrStar.mono fun _ ⟨B, hu⟩ => ⟨blockJoin B (wB B), hu⟩)
  have hpsAll_nd : psAll.Nodup := by
    refine List.nodup_append.mpr
      ⟨hp.ps_nodup, hout.ps_nodup.map fun p₁ p₂ h => hliftOut_fst_inj (Prod.mk.inj h).1,
        fun p₁ hp₁ p₂ hp₂ hpq => ?_⟩
    subst hpq
    have h2 := (hp.ps_mem p₁ hp₁).2
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp₂
    simp only [liftOut, qSlot] at h2
    omega
  have hpsAll_len : psAll.length = M_all := by
    simp only [psAll, List.length_append, List.length_map, hp.ps_length, hout.ps_length, hM_eq]
  have hcross_le : (k + 2) * M_all ≤ cK + cFine := by
    rw [← hpsAll_len, List.length_append, List.length_map, Nat.mul_add]
    have hfl : cCoarse + psOut.length ≤ cFine := by simpa only [List.length_map] using hcFine_le
    have hol : (k + 1) * psOut.length ≤ cCoarse := hout.ps_length.symm ▸ hout.crossings_ge
    have h2 : (k + 2) * psOut.length ≤ cFine := by
      rw [Nat.succ_mul (k + 1) psOut.length]
      omega
    exact Nat.add_le_add hp.crossings_ge h2
  refine ⟨G₂, grk₂, psAll, cK + cFine, blockJoin Bwin (wB Bwin), htrAll, hpsAll_nd, hpsAll_len,
    hcross_le, hout.win_parent, hout.win_grk.trans (Nat.add_assoc r₀ s rOut), fun c => ?_,
    fun _ => combineBlockLosers Bwin hS_eq hb_pos hinit.rt_col hp.col_eq hp.blocks
      (hGK_eq.symm ▸ htrStar)⟩
  let B : Fin K := coarseColor c
  let x : Fin S := ⟨c.val % S, Nat.mod_lt _ hS_pos⟩
  rw [blockJoin_eq_of_div_mod hS_pos c]
  have hmid :=
    ((hp.blocks B).all_root x).trans (Function.iterate_fixed (hp.blocks B).win_par V).symm
  exact ((hGK_eq.symm ▸ htrStar).same_root hmid).trans (hout.all_root B)

end BlockComposition

/-- Inductive ranked-trace schedule construction for all levels `k ≥ 1` and densities `d : ℕ`. -/
theorem hardSchedule_aux :
    ∀ (k : ℕ), 1 ≤ k → ∀ (d : ℕ) {V : ℕ} (r₀ : ℕ)
      (pol : AdversaryPolicy (2 ^ hardRank k d) V)
      (F₀ : ColoredPointerForest (2 ^ hardRank k d) V) (grk₀ : Fin V → ℕ)
      (rt : Fin (2 ^ hardRank k d) → Fin V)
      (supply : Fin (2 ^ hardRank k d) → Fin (2 * d) → Fin V),
      ScheduleInit r₀ F₀ grk₀ rt supply →
      HasSchedule k (hardRank k d) (hardFindCount k d) r₀ pol F₀ grk₀ rt supply
  | 0, hk, _, _, _, _, _, _, _, _, _ => absurd hk (by decide)
  | 1, _, d, V, r₀, pol, F₀, grk₀, rt, supply, hinit => by
    have hrk1 : hardRank 1 d = 2 * d := hardRank_one d
    have hN : 2 ^ (2 * d) = 2 ^ hardRank 1 d := by rw [hrk1]
    refine hardSchedule_cast hN ?_
    simpa only [hrk1] using hardSchedule_level_one_core d r₀ (castPolicy pol hN) _ grk₀ _ _
      (hinit.cast hN)
  | k + 2, _, 0, V, r₀, pol, F₀, grk₀, rt, _, hinit => by
    -- Base case `d = 0` at level `k + 2`: run a 4-element tournament with zero find queries.
    have hrk0 : hardRank (k + 2) 0 = 2 := hardRank_succ_succ_zero k
    have hN : 2 ^ 2 = 2 ^ hardRank (k + 2) 0 := by rw [hrk0]
    refine hardSchedule_cast hN ?_
    have hinit' := hinit.cast hN
    let G₀ : ColoredPointerForest (2 ^ 2) V := ⟨F₀.parent, Fin.cast hN.symm ∘ F₀.col, F₀.acyclic⟩
    obtain ⟨F₁, grk₁, w, htour⟩ :=
      tournament (castPolicy pol hN) 2 r₀ G₀ grk₀ (fun c => rt (Fin.cast hN c))
        (fun c₁ c₂ h => (hinit'.rt_col c₁).symm.trans (h.trans (hinit'.rt_col c₂)))
        hinit'.rt_par hinit'.rt_grk
    obtain ⟨ls, hlose_inj, hlose_ne, hlose_no⟩ := htour.exists_losers (by decide)
    have hM0 : hardFindCount (k + 2) 0 = 0 := by simp [hardFindCount]
    refine ⟨F₁, grk₁, [], 0, w, htour.trace, List.nodup_nil, hM0.symm, by simp [hM0],
      htour.win_parent, htour.win_grk.trans (congrArg (r₀ + ·) hrk0.symm), htour.all_root,
      fun _ => ⟨ls, hlose_inj, hlose_ne, fun j u hu => ?_⟩⟩
    have h := hlose_no j (fun x hx => by rwa [hinit'.local_col x]) u ((hinit'.rt_col _).symm ▸ hu)
    exact hinit'.rt_col (ls j) ▸ h
  | k + 2, _, d + 1, V, r₀, pol, F₀, grk₀, rt, supply, hinit => by
    -- Inductive step `(k + 2, d + 1)`: run `2 ^ rOut` inner blocks, then compose via star-lift.
    set s := hardRank (k + 2) d
    have hs : 2 ≤ s := two_le_hardRank_succ_succ k d
    set b := 2 ^ (s - 2)
    have hS_eq : 2 ^ s = 4 * b := two_pow_eq_four_mul hs
    set rOut := hardRank (k + 1) b
    have hrk_eq : hardRank (k + 2) (d + 1) = s + rOut := hardRank_succ_succ_succ k d
    have hN : 2 ^ rOut * 2 ^ s = 2 ^ hardRank (k + 2) (d + 1) := by
      rw [hrk_eq, Nat.pow_add, Nat.mul_comm]
    refine hardSchedule_cast hN ?_
    have hinit' := hinit.cast hN
    have hphase1 := runBlockPhase (pol := castPolicy pol hN) (Nat.pow_pos (by decide)) (by omega)
      hinit'
      (fun Fblk₀ grk rtBlk supBlk hbi =>
        hardSchedule_aux (k + 2) (by omega) d r₀ _ Fblk₀ grk rtBlk supBlk hbi)
      (2 ^ rOut) (Nat.le_refl _)
    have hres := composeCoarsePhase hS_eq (Nat.pow_pos (by decide))
      (Nat.one_le_pow rOut 2 (by decide)) (hardFindCount_succ_succ_succ k d) hinit' hphase1
      fun Fout₀ grk rtOut supOut hoi =>
        hardSchedule_aux (k + 1) (Nat.succ_pos k) b (r₀ + s) _ Fout₀ grk rtOut supOut hoi
    rwa [← hrk_eq] at hres

/-- Run the level-`k` schedule side by side on `K` disjoint blocks of `2 ^ hardRank k d` nodes of
the discrete forest on `n` nodes, under any `AdversaryPolicy`. Nodes outside the blocks stay
untouched, so `n` is arbitrary. -/
theorem hardSchedule_blocks {k d K n : ℕ} (hk : 1 ≤ k)
    (hKn : K * 2 ^ hardRank k d ≤ n) (pol : AdversaryPolicy n n) :
    ∃ (F₁ : ColoredPointerForest n n) (grk₁ : Fin n → ℕ) (qs : List (Fin n)) (crossSteps : ℕ),
      ForestTrace pol (fun _ => True) (ColoredPointerForest.discrete n) (fun _ => 0) F₁ grk₁
        (K * (2 ^ hardRank k d - 1)) qs crossSteps ∧
      qs.length = K * hardFindCount k d ∧ k * qs.length ≤ crossSteps := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · rw [Nat.zero_mul, Nat.zero_mul]
    exact ⟨_, _, [], 0, .refl _ _, rfl, Nat.le_refl 0⟩
  by_cases hs : 1 ≤ hardRank k d
  · set S := 2 ^ hardRank k d
    have hS : 0 < S := Nat.pow_pos (by decide)
    -- Nodes `< K * S` keep their own color; the remaining nodes share color `0`.
    let g : Fin n → Fin (K * S) := fun u =>
      if hu : u.val < K * S then ⟨u.val, hu⟩ else ⟨0, Nat.mul_pos hK hS⟩
    let rt : Fin (K * S) → Fin n := Fin.castLE hKn
    have hg : ∀ c, g (rt c) = c := fun c => dite_eq_left c.isLt
    have hinit : ScheduleInit (D := 2 * (d + 1)) 0 (⟨id, g, fun _ => rfl⟩ :
        ColoredPointerForest (K * S) n) (fun _ => 0) rt (fun c _ => rt c) :=
      ⟨hg, fun _ => rfl, fun _ => rfl, fun c _ => hg c,
        fun _ _ => congrFun (Function.iterate_id n) _, fun _ => rfl⟩
    obtain ⟨_, grk₁, pst, ct, _, _, hp⟩ :=
      runBlockPhase (pol := recolorPolicy pol id) hS hs hinit
        (fun Fblk₀ grk rtBlk supBlk hbi => hardSchedule_aux k hk d 0 _ Fblk₀ grk rtBlk supBlk hbi)
        K (Nat.le_refl K)
    obtain ⟨c', htr, hle⟩ := hp.trace.refineColor pol id g rfl
    exact ⟨_, grk₁, _, c', htr.mono fun _ _ => trivial, by rw [List.length_map, hp.ps_length],
      by rw [List.length_map]; exact hp.crossings_ge.trans hle⟩
  · have hd0 : d = 0 := by
      by_contra hd
      have := two_mul_le_hardRank (k := k) (Nat.pos_of_ne_zero hd)
      omega
    have hr0 : hardRank k d = 0 := by omega
    rw [hr0, hd0]
    simp only [Nat.pow_zero, Nat.sub_self, Nat.mul_zero, hardFindCount, Nat.zero_mul, Nat.zero_div]
    exact ⟨_, _, [], 0, .refl _ _, rfl, Nat.le_refl 0⟩

end Cslib.DataStructure.DisjointSet.LowerBound
