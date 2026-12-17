/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RecordWords
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native input histogram from parse-table records

A linear pass over the validated preorder records counts each leaf variable in its own
cell. A split advances the record cursor without altering the histogram.

## Main definitions

* `initial` supplies the source and counter bank to `code`.

## Main results

* `exec` bounds the execution time and describes all final memory cells.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 16, Lemma 16.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.LeafTally

open Cslib.WordRAM

private abbrev cursor : Fin 10 := 0
private abbrev remaining : Fin 10 := 1
private abbrev baseReg : Fin 10 := 2
private abbrev zero : Fin 10 := 3
private abbrev one : Fin 10 := 4
private abbrev six : Fin 10 := 5
private abbrev tag : Fin 10 := 6
private abbrev addr : Fin 10 := 7
private abbrev value : Fin 10 := 8
private abbrev two : Fin 10 := 9

private def readTag : Code .exact 10 := .op (.load tag cursor)

private def countLeaf : Code .exact 10 := ram_exact[
  addr ← cursor + two; addr ← *addr; addr ← baseReg + addr;
  value ← *addr; value ← value + one; *addr ← value ]

private def advance : Code .exact 10 := ram_exact[
  cursor ← cursor + six; remaining ← remaining - one ]

private def inspect : Code .exact 10 := .branch (.eq tag zero) countLeaf (.op (.copy tag tag))

private def body : Code .exact 10 := .seq readTag (.seq inspect advance)

/-- A fixed program that counts the leaves in a stream of six-word records. -/
def code : Code .exact 10 := .loop (.lt zero remaining) body

/-- Initial cursors, counter base, and fixed constants for the leaf tally. -/
@[expose] def initial (src count base : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![src, count, base, 0, 1, 6, 0, 0, 0, 2], mem⟩

/-- The fixed leaf tally compiles to fifteen flat instructions. -/
theorem code_size : code.size = 15 := by
  unfold code
  rfl

private structure State where
  src : ℕ
  count : ℕ
  tagVal : ℕ
  address : ℕ
  tally : ℕ
  mem : ℕ → ℕ

private def State.data (q : State) (base : ℕ) : Data 10 :=
  ⟨![q.src, q.count, base, 0, 1, 6, q.tagVal, q.address, q.tally, 2], q.mem⟩

private def State.read (q : State) : State := { q with tagVal := q.mem q.src }

private theorem read_exec {w base : ℕ} (q : State) :
    Exec w readTag (q.data base) (q.read.data base) 1 := by
  refine WP.Exact.exec ?_
  wram_exec [readTag, State.data]
  apply Data.ext
  · funext i
    fin_cases i <;> rfl
  · rfl

private def State.inc (q : State) (base id : ℕ) : State :=
  { q with
    address := base + id
    tally := q.mem (base + id) + 1
    mem := Function.update q.mem (base + id) (q.mem (base + id) + 1) }

private theorem leaf_exec {w base id : ℕ} (q : State)
    (hread : q.mem (q.src + 2) = id) (hs : Fits w (q.src + 2))
    (ha : Fits w (base + id)) (hv : Fits w (q.mem (base + id) + 1)) :
    Exec w countLeaf (q.data base) ((q.inc base id).data base) 6 := by
  subst id
  refine WP.Exact.exec ?_
  wram_exec [countLeaf, State.data, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one,
    hs, ha, hv]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals assumption

private def State.advance (q : State) : State := { q with src := q.src + 6, count := q.count - 1 }

private theorem advance_exec {w base : ℕ} (q : State) (hp : 0 < q.count)
    (hs : Fits w (q.src + 6)) (hc : Fits w q.count) :
    Exec w advance (q.data base) (q.advance.data base) 2 := by
  have hsub := hc.of_le (Nat.sub_le q.count 1)
  refine WP.Exact.exec ?_
  wram_exec [advance, State.data, hs, hsub, (by omega : 1 ≤ q.count)]
  · apply Data.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  all_goals assumption

variable {m s n w base : ℕ}

private def next (q : State) (base : ℕ) : Param m s n → State
  | .inl (_, i) => (q.read.inc base i.val).advance
  | .inr _ => q.read.advance

private theorem body_exec (q : State) (a : Param m s n)
    (hin : ∀ j : Fin 6, q.mem (q.src + j.val) = encode a j)
    (hp : 0 < q.count) (hs : Fits w (q.src + 6)) (hc : Fits w q.count)
    (hfit : Fits w (base + m)) (hcap : ∀ i : Fin m, Fits w (q.mem (base + i.val) + 1)) :
    ExecWithin w body (q.data base) ((next q base a).data base) 10 := by
  have htag := hin 0
  rw [show (0 : Fin 6).val = 0 from rfl, Nat.add_zero] at htag
  rcases a with ⟨g, i⟩ | split
  · have ht : (Cond.eq tag zero).Holds (q.read.data base) := htag
    have hi : q.read.mem (q.read.src + 2) = i.val := hin 2
    have ha := hfit.of_le (Nat.add_le_add_left i.isLt.le base)
    have hs' : Fits w (q.src + 2) := hs.of_le (by omega)
    have hleaf := leaf_exec q.read hi hs' ha (hcap i)
    exact (read_exec q).within.seq <|
      (hleaf.within.branch_pos ht).seq (advance_exec (q.read.inc base i.val) hp hs hc).within
  · have ht : ¬(Cond.eq tag zero).Holds (q.read.data base) := by
      change q.mem q.src = 1 at htag
      change q.mem q.src ≠ 0
      omega
    exact ((read_exec q).within.seq <|
      (Exec.copy_self (x := q.read.data base)).within.branch_neg ht |>.seq
        (advance_exec q.read hp hs hc).within).mono (by omega)

private theorem inputHistogram_cons (a : Param m s n) (xs : List (Param m s n)) :
    inputHistogram (a :: xs) = inputHistogram [a] + inputHistogram xs := by
  rw [show a :: xs = [a] ++ xs from rfl]
  simp only [inputHistogram, List.filterMap_append, ← Multiset.coe_add, map_add]

private theorem next_histogram (q : State) (a : Param m s n) (j : Fin m) :
    (next q base a).mem (base + j.val) = q.mem (base + j.val) + inputHistogram [a] j := by
  rcases a with ⟨g, i⟩ | split
  · change Function.update q.mem (base + i.val) (q.mem (base + i.val) + 1) (base + j.val) = _
    by_cases h : j = i
    · subst j
      simp [inputHistogram]
    · have haddr : base + j.val ≠ base + i.val := fun he => h (Fin.ext (Nat.add_left_cancel he))
      simp [inputHistogram, Function.update_of_ne haddr, Finsupp.single_eq_of_ne h]
  · simp [next, State.advance, State.read, inputHistogram]

private theorem next_frame (q : State) (a : Param m s n) {j : ℕ}
    (hj : j < base ∨ base + m ≤ j) : (next q base a).mem j = q.mem j := by
  rcases a with ⟨_, i⟩ | split
  · change Function.update q.mem (base + i.val) (q.mem (base + i.val) + 1) j = _
    exact Function.update_of_ne (by have := i.isLt; omega) ..
  · rfl

private theorem singleton_le_one (a : Param m s n) (i : Fin m) : inputHistogram [a] i ≤ 1 := by
  rcases a with ⟨g, j⟩ | split
  · by_cases h : i = j
    · subst i
      simp [inputHistogram]
    · simp [inputHistogram, Finsupp.single_eq_of_ne h]
  · simp [inputHistogram]

private theorem loop_exec (xs : List (Param m s n)) (q : State)
    (hlen : q.count = xs.length) (hsep : q.src + 6 * xs.length ≤ base)
    (hfit : Fits w (base + m)) (hcap : ∀ i : Fin m, Fits w (q.mem (base + i.val) + xs.length))
    (hin : ∀ i (hi : i < xs.length) (j : Fin 6), q.mem (q.src + 6 * i + j.val) = encode xs[i] j) :
    ∃ y, ExecWithin w code (q.data base) y (12 * xs.length + 2) ∧
      (∀ i : Fin m, y.mem (base + i.val) = q.mem (base + i.val) + inputHistogram xs i) ∧
      ∀ j, j < base ∨ base + m ≤ j → y.mem j = q.mem j := by
  induction xs generalizing q with
  | nil =>
    have hstop : ¬(Cond.lt zero remaining).Holds (q.data base) := by
      change ¬0 < q.count
      simp [hlen]
    exact ⟨q.data base, .loop_exit hstop, by simp [State.data, inputHistogram], fun _ _ => rfl⟩
  | cons a xs ih =>
    let q' := next q base a
    have hsrc : q'.src = q.src + 6 := by cases a <;> rfl
    have hcount : q'.count = q.count - 1 := by cases a <;> rfl
    have hhead (j : Fin 6) : q.mem (q.src + j.val) = encode a j := hin 0 (by simp) j
    have hp : 0 < q.count := by simp [hlen]
    have hc : Fits w q.count := hfit.of_le (by omega)
    have hs : Fits w (q.src + 6) := hfit.of_le (by omega)
    have hbody := body_exec q a hhead hp hs hc hfit fun i => (hcap i).of_le (by omega)
    have hlen' : q'.count = xs.length := by simp [hcount, hlen]
    have hsep' : q'.src + 6 * xs.length ≤ base := by
      rw [hsrc]
      omega
    have hcap' (i : Fin m) : Fits w (q'.mem (base + i.val) + xs.length) := by
      rw [next_histogram]
      exact (hcap i).of_le (by have := singleton_le_one a i; omega)
    have hin' (i : ℕ) (hi : i < xs.length) (j : Fin 6) :
        q'.mem (q'.src + 6 * i + j.val) = encode xs[i] j := by
      rw [hsrc, next_frame q a (Or.inl (by have := j.isLt; omega)),
        show q.src + 6 + 6 * i + j.val = q.src + 6 * (i + 1) + j.val by omega]
      exact hin (i + 1) (by simpa only [List.length_cons] using Nat.succ_lt_succ hi) j
    obtain ⟨y, hy, hhist, hframe⟩ := ih q' hlen' hsep' hcap' hin'
    have hgo : (Cond.lt zero remaining).Holds (q.data base) := hp
    refine ⟨y, (ExecWithin.loop_iter hgo hbody hy).mono (by omega), ?_,
      fun j hj => (hframe j hj).trans (next_frame q a hj)⟩
    intro i
    rw [hhist, next_histogram]
    rw [inputHistogram_cons a xs, add_apply, Nat.add_assoc]

/-- Tally the leaves of validated raw records in twelve ticks per row plus two. The caller can
supply prior counts. The source rows and every cell outside the counter bank are preserved. -/
theorem exec (xs : List (Param m s n)) (src base : ℕ) (mem : ℕ → ℕ)
    (hsep : src + 6 * xs.length ≤ base) (hfit : Fits w (base + m))
    (hcap : ∀ i : Fin m, Fits w (mem (base + i.val) + xs.length))
    (hin : ∀ i (hi : i < xs.length) (j : Fin 6), mem (src + 6 * i + j.val) = encode xs[i] j) :
    ∃ y, ExecWithin w code (initial src xs.length base mem) y (12 * xs.length + 2) ∧
      (∀ i : Fin m, y.mem (base + i.val) = mem (base + i.val) + inputHistogram xs i) ∧
      ∀ j, j < base ∨ base + m ≤ j → y.mem j = mem j :=
  loop_exec xs ⟨src, xs.length, 0, 0, 0, mem⟩ rfl hsep hfit hcap hin

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.LeafTally

end
