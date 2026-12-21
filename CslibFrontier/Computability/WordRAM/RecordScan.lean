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
* `ExecWithin.loop_scatterWords` writes a single word at each permuted destination.
* `ExecWithin.loop_checkRows` emits records in order and accumulates a Boolean verdict.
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

/-- Each visit writes a rectangular block given by its cells and preserves all other words.
The caller tracks the loop registers. The scan tracks the completed blocks and memory frame. -/
theorem loop_writeBlocks {B : Basis} {r w ticks count height width : ℕ} (visit : Code B r)
    (index limit : Fin r) (x : Data r) (base : ℕ)
    (cells : Fin count → Fin height → Fin width → ℕ)
    (state : ℕ → Data r → Prop) (initial : state 0 x)
    (test : ∀ k z, state k z → ((Cond.lt index limit).Holds z ↔ k < count))
    (step : ∀ (j : Fin count) z, state j.val z →
      (∀ a, a < base ∨ base + count * (width * height) ≤ a → z.mem a = x.mem a) →
      let dst := base + j.val * (width * height)
      ∃ y, ExecWithin w visit z y ticks ∧ state (j.val + 1) y ∧
        (∀ (i : Fin height) (c : Fin width), y.mem (dst + width * i.val + c.val) = cells j i c) ∧
        ∀ a, a < dst ∨ dst + width * height ≤ a → y.mem a = z.mem a) :
    ∃ y, ExecWithin w (.loop (.lt index limit) visit) x y ((ticks + 2) * count + 2) ∧
      state count y ∧
      (∀ (j : Fin count) (i : Fin height) (c : Fin width),
        y.mem (base + j.val * (width * height) + width * i.val + c.val) =
        cells j i c) ∧
      ∀ a, a < base ∨ base + count * (width * height) ≤ a → y.mem a = x.mem a := by
  let pos : Fin height × Fin width ≃ Fin (width * height) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_comm ..))
  let flat (j : Fin count) (k : Fin (width * height)) := Function.uncurry (cells j) (pos.symm k)
  have addr (d : ℕ) (i : Fin height) (c : Fin width) :
      d + (pos (i, c)).val = d + width * i.val + c.val := by
    change d + (c.val + width * i.val) = _
    omega
  have read (j : Fin count) (i : Fin height) (c : Fin width) :
      flat j (pos (i, c)) = cells j i c := by simp [flat]
  have run := loop_permuteRows (w := w) (ticks := ticks) visit (.lt index limit) x base
    (Equiv.refl _) flat state initial test
  simp only [Equiv.refl_apply, Nat.mul_comm (width * height)] at run
  obtain ⟨y, trace, done, saved, frame⟩ := run (by
    intro j z hz old
    obtain ⟨y, trace, next, stored, outside⟩ := step j z hz old
    refine ⟨y, trace, next, ?_⟩
    let d := base + j.val * (width * height)
    funext a
    by_cases inside : d ≤ a ∧ a < d + width * height
    · let k : Fin (width * height) := ⟨a - d, by omega⟩
      have eq : a = d + k.val := (Nat.add_sub_of_le inside.1).symm
      rw [eq, writeWords_add_fin]
      obtain ⟨⟨i, c⟩, hk⟩ := pos.surjective k
      rw [← hk, addr, read]
      exact stored i c
    · rw [writeWords_of_not_owns inside]
      exact outside a (by change a < d ∨ d + width * height ≤ a; omega))
  refine ⟨y, trace, done, ?_, frame⟩
  intro j i c
  rw [← addr, saved, read]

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

/-- Scatter a single word per visit. Both sides of the output interval remain available
for reads throughout the scan, and the final state retains the register invariant. -/
theorem loop_scatterWords {B : Basis} {r w ticks count : ℕ} (visit : Code B r)
    (index limit : Fin r) (x : Data r) (base : ℕ)
    (dest : Equiv.Perm (Fin count)) (word : Fin count → ℕ)
    (state : Data r → Prop) (initial : state x) (zero : x.regs index = 0)
    (stop : ∀ z, state z → z.regs limit = count)
    (step : ∀ (j : Fin count) z, z.regs index = j.val → state z →
      (∀ a, a < base ∨ base + count ≤ a → z.mem a = x.mem a) →
      ∃ y, ExecWithin w visit z y ticks ∧ state y ∧ y.regs index = j.val + 1 ∧
        y.mem = Function.update z.mem (base + (dest j).val) (word j)) :
    ∃ y, ExecWithin w (.loop (.lt index limit) visit) x y ((ticks + 2) * count + 2) ∧
      state y ∧ y.regs index = count ∧
      (∀ i, y.mem (base + (dest i).val) = word i) ∧
      ∀ a, a < base ∨ base + count ≤ a → y.mem a = x.mem a := by
  obtain ⟨y, run, fixed, done, cells, frame⟩ := loop_scatterRows (ticks := ticks) visit
    index limit x base dest (fun i (_ : Fin 1) => word i) state initial zero stop (by
      intro i z atIndex valid frame
      rw [Nat.one_mul] at frame ⊢
      exact step i z atIndex valid frame)
  rw [Nat.one_mul] at frame
  refine ⟨y, run, fixed, done, fun i => ?_, frame⟩
  simpa only [Nat.one_mul, Fin.val_zero, Nat.add_zero] using cells i 0

/-- A scan that checks each row and emits a fixed-width result, including on rejection.
The local step specifies just the stored words and the frame. The final bit is one
exactly when every row passes. -/
theorem loop_checkRows {B : Basis} {r w ticks count width : ℕ} (visit : Code B r)
    (index limit verdict : Fin r) (x : Data r) (base : ℕ)
    (row : Fin count → Fin width → ℕ) (accept : Fin count → Prop) (state : Data r → Prop)
    (initial : state x) (zero : x.regs index = 0) (one : x.regs verdict = 1)
    (stop : ∀ z, state z → z.regs limit = count)
    (step : ∀ (i : Fin count) z, z.regs index = i.val → state z →
      (z.regs verdict = 0 ∨ z.regs verdict = 1) →
      (∀ a, a < base ∨ base + count * width ≤ a → z.mem a = x.mem a) →
      ∃ y, ExecWithin w visit z y ticks ∧ state y ∧ y.regs index = i.val + 1 ∧
        (y.regs verdict = 0 ∨ y.regs verdict = 1) ∧
        (y.regs verdict = 1 ↔ z.regs verdict = 1 ∧ accept i) ∧
        (∀ j, y.mem (base + i.val * width + j.val) = row i j) ∧
        ∀ a, a < base + i.val * width ∨ base + i.val * width + width ≤ a → y.mem a = z.mem a) :
    ∃ y, ExecWithin w (.loop (.lt index limit) visit) x y ((ticks + 2) * count + 2) ∧
      state y ∧ y.regs index = count ∧ (y.regs verdict = 0 ∨ y.regs verdict = 1) ∧
      (y.regs verdict = 1 ↔ ∀ i, accept i) ∧
      (∀ i j, y.mem (base + i.val * width + j.val) = row i j) ∧
      ∀ a, a < base ∨ base + count * width ≤ a → y.mem a = x.mem a := by
  let inv (k : ℕ) (z : Data r) := state z ∧ z.regs index = k ∧
    (z.regs verdict = 0 ∨ z.regs verdict = 1) ∧
    (z.regs verdict = 1 ↔ ∀ i : Fin count, i.val < k → accept i)
  have start : inv 0 x := ⟨initial, zero, .inr one, by simp [one]⟩
  have test (j : ℕ) (z : Data r) (h : inv j z) : (Cond.lt index limit).Holds z ↔ j < count := by
    change z.regs index < z.regs limit ↔ _
    rw [stop _ h.1, h.2.1]
  have advance (i : Fin count) (z : Data r) (h : inv i.val z)
      (prior : ∀ a, a < base ∨ base + width * count ≤ a → z.mem a = x.mem a) :
      ∃ y, ExecWithin w visit z y ticks ∧ inv (i.val + 1) y ∧
        y.mem = writeWords z.mem (base + width * i.val) (row i) := by
    rw [Nat.mul_comm width count] at prior
    obtain ⟨y, run, keep, inc, bit, yes, stored, frame⟩ :=
      step i z h.2.1 h.1 h.2.2.1 prior
    refine ⟨y, run, ⟨keep, inc, bit, ?_⟩, ?_⟩
    · rw [yes, h.2.2.2]
      constructor
      · rintro ⟨before, now⟩ j hj
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
        · exact before j lt
        · exact (Fin.ext eq : j = i).symm ▸ now
      · intro all
        exact ⟨fun j hj => all j (Nat.lt_succ_of_lt hj), all i (Nat.lt_succ_self _)⟩
    · rw [Nat.mul_comm width i.val]
      let addr := base + i.val * width
      funext a
      by_cases inside : addr ≤ a ∧ a < addr + width
      · let j : Fin width := ⟨a - addr, by omega⟩
        rw [show a = addr + j.val from (Nat.add_sub_of_le inside.1).symm, writeWords_add_fin]
        exact stored j
      · rw [writeWords_of_not_owns inside]
        exact frame a (by change a < addr ∨ addr + width ≤ a; omega)
  obtain ⟨y, run, ⟨keep, done, bit, yes⟩, cells, frame⟩ :=
    loop_permuteRows visit (.lt index limit) x base (Equiv.refl _) row inv start test advance
  refine ⟨y, run, keep, done, bit, ?_, ?_, ?_⟩
  · exact yes.trans ⟨fun h i => h i i.isLt, fun h i _ => h i⟩
  · exact fun i j => by simpa only [Equiv.refl_apply, Nat.mul_comm width] using cells i j
  · rwa [Nat.mul_comm count width]

end Cslib.WordRAM.ExecWithin
