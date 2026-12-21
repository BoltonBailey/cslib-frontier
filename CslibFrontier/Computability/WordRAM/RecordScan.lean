/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Record
import CslibFrontier.Computability.WordRAM.GhostLoop

/-!
# Writing fixed-width records in permuted order

A loop visits the records in source order and scatters them to distinct physical rows.
Every iteration can read the original memory outside the output interval. The caller
supplies either a semantic progress invariant or a register holding the row number.

## Main results

* `ExecWithin.loop_permuteRows` tracks a semantic row number under an arbitrary guard.
* `ExecWithin.loop_scatterRows` uses a register counter and returns its final value.
-/

public section

namespace Cslib.WordRAM.ExecWithin

/-- A row scan and a one-word scatter differ only in the record width and the permutation of
the destinations. Track completed records in scan order and use injectivity to protect them. -/
theorem loop_permuteRows {B : Basis} {r w ticks count width : ℕ} (visit : Code B r)
    (guard : Cond r) (x : Data r) (base : ℕ)
    (dest : Equiv.Perm (Fin count)) (row : Fin count → Fin width → ℕ)
    (state : ℕ → Data r → Prop) (initial : state 0 x)
    (test : ∀ j z, state j z → (guard.Holds z ↔ j < count))
    (step : ∀ (j : Fin count) z, state j.val z →
      (∀ a, a < base ∨ base + width * count ≤ a → z.mem a = x.mem a) →
      ∃ y, ExecWithin w visit z y ticks ∧ state (j.val + 1) y ∧
        y.mem = writeWords z.mem (base + width * (dest j).val) (row j)) :
    ∃ y, ExecWithin w (.loop guard visit) x y ((ticks + 2) * count + 2) ∧
      state count y ∧ (∀ i c, y.mem (base + width * (dest i).val + c.val) = row i c) ∧
      ∀ a, a < base ∨ base + width * count ≤ a → y.mem a = x.mem a := by
  let offset (i : Fin count) := base + width * (dest i).val
  let I (j : ℕ) (z : Data r) := state j z ∧ j ≤ count ∧
    (∀ (i : Fin count) (c : Fin width), i.val < j → z.mem (offset i + c.val) = row i c) ∧
    ∀ a, a < base ∨ base + width * count ≤ a → z.mem a = x.mem a
  have start : I 0 x :=
    ⟨initial, Nat.zero_le _, fun _ _ h => (Nat.not_lt_zero _ h).elim, fun a _ => rfl⟩
  have sep {u v : ℕ} (h : u < v) : base + width * u + width ≤ base + width * v := by
    rw [Nat.add_assoc, ← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left width h) base
  have advance (j : ℕ) (z : Data r) (hz : I j z) (more : guard.Holds z) :
      ∃ k y, ExecWithin w visit z y ticks ∧ I k y ∧ count - k < count - j := by
    obtain ⟨fixed, _, prior, frame⟩ := hz
    have go := (test j z fixed).mp more
    let current : Fin count := ⟨j, go⟩
    obtain ⟨y, run, fixed', written⟩ := step current z fixed frame
    have keep (a : ℕ) (ha : a < offset current ∨ offset current + width ≤ a) :
        y.mem a = z.mem a := by
      rw [written, writeWords_of_not_owns]
      exact fun h => ha.elim (Nat.not_lt_of_ge h.1) (Nat.not_le_of_lt h.2)
    refine ⟨j + 1, y, run, ⟨fixed', go, ?_, ?_⟩, by omega⟩
    · intro i c hi
      by_cases now : i = current
      · subst i
        rw [written]
        exact writeWords_add_fin ..
      have earlier : i.val < j := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi)
        (fun he => now (Fin.ext he))
      refine (keep _ ?_).trans (prior i c earlier)
      rcases lt_or_gt_of_ne (dest.injective.ne now) with h | h
      · exact .inl ((Nat.add_lt_add_left c.isLt (offset i)).trans_le (sep h))
      · exact .inr ((sep h).trans (Nat.le_add_right ..))
    · intro a ha
      refine (keep a ?_).trans (frame a ha)
      exact ha.imp (fun h => h.trans_le (Nat.le_add_right ..))
        (fun h => (sep (dest current).isLt).trans h)
  obtain ⟨j, y, run, ⟨fixed, le, saved, frame⟩, halt⟩ :=
    loop_invariant_state I (fun k => count - k) advance start
  have last := le.antisymm (Nat.le_of_not_lt (mt (test j y fixed).mpr halt))
  subst j
  refine ⟨y, ?_, fixed, fun i c => saved i c i.isLt, frame⟩
  simpa only [Nat.sub_zero, Nat.mul_comm count] using run

/-- A register-controlled loop writes records in an arbitrary destination order.
Setting the permutation to the identity gives a sequential table scan. -/
theorem loop_scatterRows {B : Basis} {r w ticks count width : ℕ} (visit : Code B r)
    (index limit : Fin r) (x : Data r) (base : ℕ)
    (dest : Equiv.Perm (Fin count)) (row : Fin count → Fin width → ℕ)
    (state : Data r → Prop) (initial : state x) (zero : x.regs index = 0)
    (stop : ∀ z, state z → z.regs limit = count)
    (step : ∀ (j : Fin count) z, z.regs index = j.val → state z →
      (∀ a, a < base ∨ base + width * count ≤ a → z.mem a = x.mem a) →
      ∃ y, ExecWithin w visit z y ticks ∧ state y ∧ y.regs index = j.val + 1 ∧
        y.mem = writeWords z.mem (base + width * (dest j).val) (row j)) :
    ∃ y, ExecWithin w (.loop (.lt index limit) visit) x y ((ticks + 2) * count + 2) ∧
      state y ∧ y.regs index = count ∧
      (∀ i c, y.mem (base + width * (dest i).val + c.val) = row i c) ∧
      ∀ a, a < base ∨ base + width * count ≤ a → y.mem a = x.mem a := by
  obtain ⟨y, run, ⟨fixed, done⟩, saved, frame⟩ := loop_permuteRows (ticks := ticks) visit
    (.lt index limit) x base dest row (fun j z => state z ∧ z.regs index = j)
    ⟨initial, zero⟩ (by
      intro j z hz
      change z.regs index < z.regs limit ↔ j < count
      rw [stop z hz.1, hz.2]) (by
      intro j z hz frame
      obtain ⟨y, run, valid, inc, written⟩ := step j z hz.2 hz.1 frame
      exact ⟨y, run, ⟨valid, inc⟩, written⟩)
  exact ⟨y, run, fixed, done, saved, frame⟩

end Cslib.WordRAM.ExecWithin
