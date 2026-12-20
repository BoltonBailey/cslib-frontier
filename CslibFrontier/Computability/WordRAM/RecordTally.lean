/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.Fits
import Mathlib.Data.Fintype.Fin

/-!
# Native tally of counter addresses

Each iteration loads an address from the input stream, increments the counter at that address,
advances the cursor and decrements the length. The counters lie outside the stream. The proof
uses the final count at each target to bound all increments at that target.

## Main definitions

* `Cslib.WordRAM.RecordTally.code`: the six-register exact WordRAM tally loop.
* `Cslib.WordRAM.RecordTally.initial`: initialize the cursor, length and loop constants.

## Main results

* `Cslib.WordRAM.RecordTally.address_counts_exec`: each cell gains its address multiplicity,
  and execution takes exactly eight ticks per input address plus two for the exit.
* `add_numbered_exec` adds a stream of finite indices to a contiguous counter bank
  and preserves all memory outside it.
-/

public section

namespace Cslib.WordRAM.RecordTally

/-- Registers zero and one hold the cursor and count, registers two and three hold one and zero,
and registers four and five hold the current address and counter value. -/
@[expose] def code : Code .exact 6 :=
  .loop (.lt 3 1) <|
    .seq (.op (.load 4 0)) <|
      .seq (.op (.load 5 4)) <|
        .seq (.op (.exactBin .add 5 5 2)) <|
          .seq (.op (.store 4 5)) <|
            .seq (.op (.exactBin .add 0 0 2)) (.op (.exactBin .sub 1 1 2))

private def step (x : Data 6) :=
  let a := x.mem (x.regs 0)
  let t := x.mem a + 1
  let y := ((x.set 4 a).set 5 (x.mem a)).set 5 t
  ((y.write a t).set 0 (x.regs 0 + 1)).set 1 (x.regs 1 - 1)

private theorem fields (x : Data 6) :
    (step x).regs 0 = x.regs 0 + 1 ∧ (step x).regs 1 = x.regs 1 - 1 ∧
    (step x).regs 2 = x.regs 2 ∧ (step x).regs 3 = x.regs 3 ∧
    (step x).mem = Function.update x.mem (x.mem (x.regs 0)) (x.mem (x.mem (x.regs 0)) + 1) := by
  wram_simp [step]

/-- Tally the stream from an arbitrary state with the cursor, length, one and zero registers
initialized. The targets lie outside the stream, every streamed address and final targeted count
fits in `w` bits, and the unit register, input stream, and updated counters remain word-bounded. -/
theorem address_counts_exec (w : ℕ) (xs : List ℕ) (x : Data 6) (ho : x.regs 2 = 1)
    (hz : x.regs 3 = 0) (hlen : x.regs 1 = xs.length) (hcur : Fits w (x.regs 0 + xs.length))
    (hin : ∀ i (hi : i < xs.length), x.mem (x.regs 0 + i) = xs[i])
    (hsep : ∀ a ∈ xs, a < x.regs 0 ∨ x.regs 0 + xs.length ≤ a)
    (hcap : ∀ a ∈ xs, Fits w (x.mem a + xs.count a))
    (haddr : ∀ a ∈ xs, Fits w a) (h1 : Fits w 1) :
    ∃ y, Exec w code x y (8 * xs.length + 2) ∧
      (∀ a, y.mem a = x.mem a + xs.count a) ∧
      Fits w (y.regs 2) ∧
      (∀ i < xs.length, Fits w (y.mem (x.regs 0 + i))) ∧
      (∀ a ∈ xs, Fits w (y.mem a)) := by
  suffices ∃ y, Exec w code x y (8 * xs.length + 2) ∧ ∀ a, y.mem a = x.mem a + xs.count a by
    obtain ⟨y, hy, hym⟩ := this
    refine ⟨y, hy, hym, ?_, fun i hi => ?_, fun a ha => (hym a).symm ▸ hcap a ha⟩
    · rw [hy.regs_eq (by decide), ho]
      exact h1
    · have hnot : x.regs 0 + i ∉ xs := fun hmem => by
        rcases hsep _ hmem with h | h <;> omega
      rw [hym, hin i hi, List.count_eq_zero.mpr hnot, Nat.add_zero]
      exact haddr _ (List.getElem_mem hi)
  clear haddr h1
  induction xs generalizing x with
  | nil =>
    exact ⟨x, .loop_exit (by simp [Cond.holds_lt, hz, hlen]), by simp⟩
  | cons a xs ih =>
    obtain ⟨hc, hn, h2, h0, hm⟩ := fields x
    have head : x.mem (x.regs 0) = a := hin 0 (by simp)
    have hbound := hcap a (by simp)
    have hcur' : Fits w (x.regs 0 + 1) := hcur.of_le (by simp)
    have hvalue : Fits w (x.mem (x.mem (x.regs 0)) + 1) := by
      rw [head]
      simp only [List.count_cons_self] at hbound
      exact hbound.of_le (by omega)
    have hcount : Fits w (x.regs 1 - 1) := hcur.of_le (by simp [hlen]; omega)
    have hin' (i : ℕ) (hi : i < xs.length) : (step x).mem ((step x).regs 0 + i) = xs[i] := by
      have hs := hsep a (by simp)
      have hne : x.regs 0 + 1 + i ≠ a := by
        simp only [List.length_cons] at hs
        omega
      rw [hm, head, hc, Function.update_of_ne hne, Nat.add_assoc, Nat.add_comm 1 i]
      exact hin (i + 1) (by simp [hi])
    have hs' (b : ℕ) (hb : b ∈ xs) :
        b < (step x).regs 0 ∨ (step x).regs 0 + xs.length ≤ b := by
      have h := hsep b (by simp [hb])
      simp only [List.length_cons] at h
      omega
    have hcap' (b : ℕ) (hb : b ∈ xs) : Fits w ((step x).mem b + xs.count b) := by
      have hs := hcap b (by simp [hb])
      rw [hm, head]
      by_cases h : b = a
      · subst b
        simpa [List.count_cons_self, add_assoc, add_left_comm, add_comm] using hs
      · rw [Function.update_of_ne h]
        simpa only [List.count_cons_of_ne (Ne.symm h)] using hs
    obtain ⟨y, hy, hym⟩ := ih (step x) (h2.trans ho) (h0.trans hz) (by simp [hn, hlen])
      (by simpa [hc, Nat.add_right_comm, Nat.add_assoc] using hcur) hin' hs' hcap'
    refine ⟨y, ?_, fun j => ?_⟩
    · rw [show 8 * (a :: xs).length + 2 = 6 + (8 * xs.length + 2) + 2 by simp; omega]
      unfold code at hy ⊢
      refine Exec.loop_iter (by simp [Cond.holds_lt, hz, hlen]) ?_ hy
      have hle : 1 ≤ x.regs 1 := by simp [hlen]
      refine WP.Exact.exec ?_
      wram_exec [ho, hcur', hvalue, hcount, hle]
      rfl
    · rw [hym, hm, head]
      by_cases hj : j = a
      · subst j
        simp
        omega
      · simp [Function.update_of_ne hj, List.count_cons_of_ne (Ne.symm hj)]

/-- Initial registers for the six-register native tally pass. -/
@[expose] def initial (src size : ℕ) (mem : ℕ → ℕ) : Data 6 := ⟨![src, size, 1, 0, 0, 0], mem⟩

/-- Add the multiplicities of a numbered row to an existing bank. Only counters in
the row need room for their final value. All other memory is preserved. -/
theorem add_numbered_exec {w u k : ℕ} (entries counters : ℕ)
    (labels : Fin u → Fin k) (mem : ℕ → ℕ)
    (hSep : entries + u ≤ counters) (hEnd : Fits w (counters + k))
    (hRead : ∀ i : Fin u, mem (entries + i.val) = counters + (labels i).val)
    (hCap : ∀ i, Fits w (mem (counters + (labels i).val) + (List.ofFn labels).count (labels i))) :
    ∃ y, Exec w code (initial entries u mem) y (8 * u + 2) ∧
      (∀ j, y.mem (counters + j.val) = mem (counters + j.val) + (List.ofFn labels).count j) ∧
      ∀ a, a < counters ∨ counters + k ≤ a → y.mem a = mem a := by
  let x := initial entries u mem
  rcases u.eq_zero_or_pos with rfl | hu
  · refine ⟨x, .loop_exit (show ¬ (0 : ℕ) < 0 from lt_irrefl _), ?_, fun _ _ => rfl⟩
    intro j
    simp [x, initial]
  let addresses := List.ofFn fun i => counters + (labels i).val
  have len : addresses.length = u := List.length_ofFn
  have count (j : Fin k) :
      addresses.count (counters + j.val) = (List.ofFn labels).count j := by
    simp only [addresses, List.count_ofFn, Nat.add_left_cancel_iff, Fin.val_inj]
  have stream (i : ℕ) (hi : i < addresses.length) : x.mem (x.regs 0 + i) = addresses[i] := by
    change mem (entries + i) = _
    simpa only [addresses, List.getElem_ofFn] using hRead ⟨i, len ▸ hi⟩
  have atAddr {a : ℕ} (ha : a ∈ addresses) : ∃ i, counters + (labels i).val = a :=
    List.mem_ofFn.mp ha
  obtain ⟨y, run, counts, _⟩ := address_counts_exec w addresses x rfl rfl len.symm
    (by rw [len]; change Fits w (entries + u); fits) stream
    (fun a ha => by
      obtain ⟨i, rfl⟩ := atAddr ha
      rw [len]
      exact Or.inr (hSep.trans (Nat.le_add_right ..)))
    (fun a ha => by
      obtain ⟨i, rfl⟩ := atAddr ha
      rw [count]
      exact hCap i)
    (fun a ha => by obtain ⟨i, rfl⟩ := atAddr ha; fits) (by fits)
  refine ⟨y, by rwa [len] at run, fun j => by rw [counts, count]; rfl, ?_⟩
  intro a ha
  have outside : a ∉ addresses := by
    intro h
    obtain ⟨i, rfl⟩ := atAddr h
    omega
  rw [counts, List.count_eq_zero.mpr outside, Nat.add_zero]
  rfl

end Cslib.WordRAM.RecordTally
