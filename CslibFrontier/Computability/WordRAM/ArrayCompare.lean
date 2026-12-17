/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec
import Mathlib.Tactic.FinCases

/-!
# Comparing two intervals of word memory

The routine compares two contiguous natural-word vectors, retaining one exactly when they agree
at every position. It only reads memory, so its counter input can be used by subsequent code.

## Main definitions

* `initial` loads the two interval starts and length; these registers and the memory fit in
  `w` bits when the starts, the length, the constant one and every memory word do
  (`initial_bounded`). The comparison loop `code` uses twelve instructions (`code_size`) and
  writes a Boolean `verdict`.

## Main results

* `exec` specifies the verdict and memory preservation for `code` started by `initial`.
-/

public section

namespace Cslib.WordRAM.ArrayCompare

private abbrev counter : Fin 8 := 0
private abbrev query : Fin 8 := 1
private abbrev remaining : Fin 8 := 2
/-- The one-bit verdict of the dense comparison. -/
abbrev verdict : Fin 8 := 3
private abbrev one : Fin 8 := 4
private abbrev zero : Fin 8 := 5
private abbrev countWord : Fin 8 := 6
private abbrev queryWord : Fin 8 := 7

private def fetch : Code .exact 8 := ram_exact[countWord ← *counter; queryWord ← *query]
private def keep : Code .exact 8 := .op (.copy verdict verdict)
private def reject : Code .exact 8 := .op (.copy verdict zero)
private def compare : Code .exact 8 := .branch (.eq countWord queryWord) keep reject
private def advance : Code .exact 8 := ram_exact[
  counter ← counter + one; query ← query + one; remaining ← remaining - one ]
private def body : Code .exact 8 := .seq fetch (.seq compare advance)

/-- Compare the two vectors without modifying their memory. -/
def code : Code .exact 8 := .loop (.lt zero remaining) body

/-- The compiled comparison loop has twelve instructions. -/
theorem code_size : code.size = 12 := by
  unfold code
  rfl

/-- The comparison starts at the two vector bases, with an accepting empty prefix. -/
@[expose] def initial (base advice length : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  ⟨![base, advice, length, 1, 1, 0, 0, 0], mem⟩

/-- The starting registers hold the two bases, the length and the constants one and zero, so
the starting data is bounded when those values and every memory word fit in `w` bits. -/
theorem initial_bounded {w base advice length : ℕ} {mem : ℕ → ℕ} (hbase : Fits w base)
    (hadvice : Fits w advice) (hlength : Fits w length) (hone : Fits w 1)
    (hmem : ∀ a, Fits w (mem a)) : (initial base advice length mem).Bounded w := by
  refine ⟨fun i => ?_, hmem⟩
  fin_cases i <;>
    first | exact hbase | exact hadvice | exact hlength | exact hone | exact fits_zero w

private structure State where
  counter : ℕ
  query : ℕ
  remaining : ℕ
  ok : ℕ
  countWord : ℕ
  queryWord : ℕ
  mem : ℕ → ℕ

private def State.data (q : State) : Data 8 :=
  ⟨![q.counter, q.query, q.remaining, q.ok, 1, 0, q.countWord, q.queryWord], q.mem⟩

private def fetched (q : State) : State :=
  { q with countWord := q.mem q.counter, queryWord := q.mem q.query }

private def tested (q : State) : State :=
  { fetched q with ok := if q.mem q.counter = q.mem q.query then q.ok else 0 }

private def advanced (q : State) : State :=
  { q with counter := q.counter + 1, query := q.query + 1, remaining := q.remaining - 1 }

variable {w : ℕ}

private theorem fetch_exec (q : State) : Exec w fetch q.data (fetched q).data 2 := by
  refine WP.Exact.exec ?_
  wram_exec [fetch, State.data]
  apply Data.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

private theorem compare_exec (q : State) :
    ExecWithin w compare (fetched q).data (tested q).data 3 := by
  by_cases h : q.mem q.counter = q.mem q.query
  · have hc : (Cond.eq countWord queryWord).Holds (fetched q).data := h
    simp only [tested, h, ↓reduceIte, compare, keep]
    exact (Exec.copy_self.within.branch_pos hc).mono (by omega)
  · have hc : ¬(Cond.eq countWord queryWord).Holds (fetched q).data := h
    have he : (tested q).data = (fetched q).data.set verdict 0 := by
      simp only [tested, h, ↓reduceIte]
      apply Data.ext
      · funext i
        fin_cases i <;> rfl
      · rfl
    rw [he]
    exact Exec.copy.within.branch_neg hc

private theorem advance_exec (q : State) (hp : 0 < q.remaining)
    (hc : Fits w (q.counter + 1)) (hq : Fits w (q.query + 1)) (hr : Fits w q.remaining) :
    Exec w advance q.data (advanced q).data 3 := by
  have hsub := hr.of_le (Nat.sub_le q.remaining 1)
  refine WP.Exact.exec ?_
  wram_exec [advance, State.data, hc, hq, hsub, (by omega : 1 ≤ q.remaining)]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals assumption

private theorem loop_exec (k : ℕ) (q : State) (hk : q.remaining = k)
    (hc : Fits w (q.counter + k)) (hq : Fits w (q.query + k)) :
    ∃ y, ExecWithin w code q.data y (10 * k + 2) ∧ y.mem = q.mem ∧ y.regs verdict ≤ q.ok ∧
      (y.regs verdict = 1 ↔ q.ok = 1 ∧ ∀ i < k, q.mem (q.counter + i) = q.mem (q.query + i)) := by
  induction k generalizing q with
  | zero =>
    have hstop : ¬(Cond.lt zero remaining).Holds q.data := by
      change ¬0 < q.remaining
      omega
    exact ⟨q.data, .loop_exit hstop, rfl, Nat.le_refl _, by change q.ok = 1 ↔ _; simp⟩
  | succ k ih =>
    let q' := advanced (tested q)
    have hp : 0 < q.remaining := by omega
    have hgo : (Cond.lt zero remaining).Holds q.data := hp
    have h1 : Fits w (q.counter + 1) := hc.of_le (by omega)
    have h2 : Fits w (q.query + 1) := hq.of_le (by omega)
    have h3 : Fits w q.remaining := hc.of_le (by omega)
    have hbody := (fetch_exec q).within.seq
      ((compare_exec q).seq (advance_exec (tested q) hp h1 h2 h3).within)
    have hk' : q'.remaining = k := by change q.remaining - 1 = k; omega
    obtain ⟨y, hy, hm, hsmall, hv⟩ := ih q' hk'
      (hc.of_le (show q.counter + 1 + k ≤ q.counter + k.succ by omega))
      (hq.of_le (show q.query + 1 + k ≤ q.query + k.succ by omega))
    have hmono : q'.ok ≤ q.ok := by
      change (if q.mem q.counter = q.mem q.query then q.ok else 0) ≤ q.ok
      split <;> omega
    have hok : q'.ok = 1 ↔ q.ok = 1 ∧ q.mem q.counter = q.mem q.query := by
      change (if q.mem q.counter = q.mem q.query then q.ok else 0) = 1 ↔ _
      by_cases h : q.mem q.counter = q.mem q.query <;> simp [h]
    refine ⟨y, (ExecWithin.loop_iter hgo hbody hy).mono (by omega), hm, hsmall.trans hmono, ?_⟩
    rw [hv, hok]
    constructor
    · rintro ⟨⟨hvalid, hhead⟩, htail⟩
      refine ⟨hvalid, fun i hi => ?_⟩
      cases i with
      | zero => exact hhead
      | succ i =>
        have hh := htail i (by omega)
        change q.mem (q.counter + 1 + i) = q.mem (q.query + 1 + i) at hh
        simpa only [show q.counter + 1 + i = q.counter + i.succ by omega,
          show q.query + 1 + i = q.query + i.succ by omega] using hh
    · rintro ⟨hvalid, h⟩
      refine ⟨⟨hvalid, h 0 (by omega)⟩, fun i hi => ?_⟩
      change q.mem (q.counter + 1 + i) = q.mem (q.query + 1 + i)
      rw [show q.counter + 1 + i = q.counter + i.succ by omega,
        show q.query + 1 + i = q.query + i.succ by omega]
      exact h i.succ (by omega)

/-- Compare two `k`-word intervals in at most `10*k+2` ticks. The verdict is Boolean and all
memory cells are preserved. -/
theorem exec (base advice k : ℕ) (mem : ℕ → ℕ)
    (hc : Fits w (base + k)) (hq : Fits w (advice + k)) :
    ∃ y, ExecWithin w code (initial base advice k mem) y (10 * k + 2) ∧
      y.mem = mem ∧ y.regs verdict ≤ 1 ∧
      (y.regs verdict = 1 ↔ ∀ i < k, mem (base + i) = mem (advice + i)) := by
  obtain ⟨y, hy, hm, hsmall, hv⟩ := loop_exec k ⟨base, advice, k, 1, 0, 0, mem⟩ rfl hc hq
  exact ⟨y, hy, hm, hsmall, by simpa only [true_and] using hv⟩

end Cslib.WordRAM.ArrayCompare

end
