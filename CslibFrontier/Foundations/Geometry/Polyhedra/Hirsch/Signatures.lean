/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Modules

/-!
# Iterated forest signatures and reduction from `ModuleTheorem` to `SchedulerTheorem`

Defines `Cslib.Polyhedra.Hirsch.Forest.Signature` (a finite nonempty choice alphabet paired with a
forest height) and iterates the `Upgrade V` signature recursion from `(Unit, 0)` to construct a
degree-indexed tower of forest banks in [OpenAI2026Hirsch]. Combining the word-tree tracers of
`Forest.tracer` with `Forest.schedules` yields the conditional reduction
`Cslib.Polyhedra.Hirsch.Forest.scheduler_of_modules : ModuleTheorem → SchedulerTheorem`.

## Main definitions

* `Cslib.Polyhedra.Hirsch.Forest.Signature`: finite nonempty choice alphabet bundled with a forest
  height.

## Main results

* `Cslib.Polyhedra.Hirsch.Forest.scheduler_of_modules`: derives `SchedulerTheorem` from
  `ModuleTheorem` by instantiating an iterated tower of upgraded forest banks.

## Implementation notes

Ported from `OAI.Geometry.Hirsch.Signatures` of [OpenAI2026Hirsch] (source revision `3344da5`).

## References

* [OpenAI2026Hirsch]
-/

public section

noncomputable section

namespace Cslib.Polyhedra.Hirsch.Forest

/-- Parameters specifying a forest bank: a finite nonempty choice alphabet `Choice` and a maximum
path `height`. -/
structure Signature where
  /-- Finite nonempty choice alphabet for the forest. -/
  Choice : Type
  [finite : Fintype Choice]
  [inhabited : Nonempty Choice]
  /-- Maximum path height of the forest. -/
  height : ℕ

attribute [instance] Signature.finite Signature.inhabited

namespace Signature

variable (V h : ℕ) [NeZero V]

/-- Iterated tower of signatures starting from `(Unit, 0)` and applying `(Upgrade V ·, h + 2 * ·)`
at each level. -/
private def tower : ℕ → Signature
  | 0 => { Choice := Unit, height := 0 }
  | k + 1 => { Choice := Upgrade V (tower k).Choice, height := h + 2 * (tower k).height }

/-- Closed-form height identity `(tower V h k).height + h = 2 ^ k * h`. -/
private theorem depth (k : ℕ) : (tower V h k).height + h = 2 ^ k * h := by
  induction k with
  | zero => simp [tower]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← ih]
    change h + 2 * (tower V h k).height + h = _
    omega

/-- Upper bound `Fintype.card (tower V h k).Choice + 1 ≤ (2 * V) ^ (3 * k + 1)` on the alphabet
size at level `k`. -/
private theorem degree (k : ℕ) : Fintype.card (tower V h k).Choice + 1 ≤ (2 * V) ^ (3 * k + 1) := by
  have hv := NeZero.pos V
  induction k with
  | zero =>
    change Fintype.card Unit + 1 ≤ (2 * V) ^ 1
    rw [Fintype.card_unique, pow_one]
    omega
  | succ k ih =>
    change Fintype.card (Upgrade V (tower V h k).Choice) + 1 ≤ _
    rw [show 3 * (k + 1) + 1 = 3 + (3 * k + 1) by omega, pow_add]
    have hh : 4 * V ≤ (2 * V) ^ 3 := by
      calc
        _ ≤ (2 * V) ^ 2 := by nlinarith
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
    apply le_trans _ (Nat.mul_le_mul hh ih)
    simp only [Upgrade, Position, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_fin]
    nlinarith

/-- Span growth multiplier `(3 * k + 2) * 2 ^ k` for a degree-`k` signature tower. -/
private def growth (k : ℕ) := (3 * k + 2) * 2 ^ k

/-- Uniform height and degree-weighted height bounds for every level `k ≤ d` in terms of
`growth d * h`. -/
private theorem bounds {k d : ℕ} (hk : k ≤ d) :
    2 * (tower V h k).height ≤ growth d * h ∧
    (3 * k + 1) * (tower V h k).height ≤ growth d * h := by
  have hh : (tower V h k).height ≤ 2 ^ d * h := by
    calc
      _ ≤ 2 ^ k * h := by rw [← depth V h k]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)
  unfold growth
  rw [mul_assoc]
  exact ⟨Nat.mul_le_mul (by omega) hh, Nat.mul_le_mul (by omega) hh⟩

/-- Forest program bank at level `k` of the signature tower. -/
private def banks (k : ℕ) := bank (tower V h k).Choice (tower V h k).height

/-- Uniform `Bank.Tracer` bound for every level `k ≤ d` with span `growth d * h + (6 * V + 2)`. -/
private theorem trace_bound {k d : ℕ} (hk : k ≤ d) (limit : ℕ) :
    let span := growth d * h + (6 * V + 2)
    (banks V h k).Tracer limit ((limit + 1) * (2 * V) ^ span) span := by
  obtain ⟨prog, ha, hl, hc, hs⟩ := tracer (tower V h k).Choice (tower V h k).height limit
  obtain ⟨h₁, h₂⟩ := bounds V h hk
  refine ⟨prog, ha, hl, hc.trans (Nat.mul_le_mul_left _ ?_), fun idx => (hs idx).trans (by omega)⟩
  calc
    _ ≤ ((2 * V) ^ (3 * k + 1)) ^ (tower V h k).height := Nat.pow_le_pow_left (degree V h k) _
    _ ≤ _ := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by have := NeZero.pos V; omega) (by omega)

end Signature

/-- Conditional reduction from `ModuleTheorem` to `SchedulerTheorem` via the iterated signature
tower `Signature.banks`. -/
theorem scheduler_of_modules (input : ModuleTheorem) : SchedulerTheorem := by
  intro d rate
  obtain ⟨L, V, overhead, hL, hV, hr, ho, hs⟩ := input (Signature.growth d * rate)
  let : NeZero V := ⟨hV.ne'⟩
  refine ⟨L, V, Signature.growth d, 6 * V + 2, overhead, hL, hV, hr, fun h hh => ?_⟩
  refine ⟨Signature.banks V h, fun k hk limit => Signature.trace_bound V h hk limit, fun k hk => ?_⟩
  let sig := Signature.tower V h k
  have hb := (Signature.bounds V h (Nat.succ_le_of_lt hk)).1
  change 2 * (h + 2 * sig.height) ≤ _ at hb
  exact (schedules ho (hs h sig.height hh sig.Choice)).mono (by omega)

end Cslib.Polyhedra.Hirsch.Forest
