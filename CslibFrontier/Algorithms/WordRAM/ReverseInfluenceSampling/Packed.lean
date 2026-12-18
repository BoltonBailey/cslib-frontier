/-
Copyright (c) 2026 Joonion Bae. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joonion Bae
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Packed sample records

The sampling pass appends length-prefixed lists of distinct vertices. Different records
may coincide. The greedy pass reads them by address, with `Packed.layout` providing a
strictly increasing assignment of addresses to sample indices, including the final cursor.

## Main results

* `Packed.layout` gives the exact buffer length and the address of each record.
* `Packed.append_of_eqOn` appends a suffix when the original records are unchanged.
-/

public section

namespace Cslib.Algorithms.WordRAM

variable {n : ℕ}

/-- Consecutive length-prefixed vertex lists in a half-open memory interval. -/
inductive Packed (mem : ℕ → ℕ) : ℕ → ℕ → List (List (Fin n)) → Prop
  /-- Empty buffer at the current cursor. -/
  | nil (b : ℕ) : Packed mem b b []
  /-- A record stores a length and that many distinct vertices before the next record. -/
  | cons {b e : ℕ} {l : List (Fin n)} {ls : List (List (Fin n))}
      (hnd : l.Nodup) (hlen : mem b = l.length)
      (hdata : ∀ j (hj : j < l.length), mem (b + 1 + j) = l[j].val)
      (htail : Packed mem (b + 1 + l.length) e ls) : Packed mem b e (l :: ls)

/-- Each record can be retrieved from the address of its length word. The total space
is the number of records plus the sum of their lengths. -/
theorem Packed.layout {mem : ℕ → ℕ} {b e : ℕ} {ls : List (List (Fin n))}
    (h : Packed mem b e ls) :
    b + ls.length + (∑ i : Fin ls.length, (ls.get i).length) = e ∧
    ∃ p : ℕ → ℕ, StrictMono p ∧ p 0 = b ∧ p ls.length = e ∧
      ∀ i : Fin ls.length, let l := ls.get i
        p (i.val + 1) = p i.val + 1 + l.length ∧ l.Nodup ∧ mem (p i.val) = l.length ∧
          ∀ j (hj : j < l.length), mem (p i.val + 1 + j) = l[j].val := by
  induction h with
  | nil b => exact ⟨by simp, fun i => b + i, fun _ _ h => Nat.add_lt_add_left h _, by simp,
      by simp, fun i => Fin.elim0 i⟩
  | @cons b e l ls hnd hlen hdata _ ih =>
    obtain ⟨hs, p, hp, h0, he, hrow⟩ := ih
    constructor
    · simp only [List.length_cons, Fin.sum_univ_succ, List.get_cons_zero]
      change b + (ls.length + 1) + (l.length + ∑ i : Fin ls.length, (ls.get i).length) = e
      omega
    refine ⟨fun i => Nat.casesOn i b p, strictMono_nat_of_lt_succ ?_, rfl, he, ?_⟩
    · intro i
      cases i with
      | zero => change b < p 0; omega
      | succ i => exact hp (Nat.lt_succ_self i)
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨h0, hnd, hlen, hdata⟩
      · exact hrow j

/-- Append records in a new memory state that agrees with the old state on the
original buffer. An empty suffix transfers the buffer across unrelated writes. -/
theorem Packed.append_of_eqOn {a b : ℕ → ℕ} {l e endPos : ℕ} {rows extra : List (List (Fin n))}
    (h : Packed a l e rows) (hf : ∀ j, l ≤ j → j < e → b j = a j)
    (suffix : Packed b e endPos extra) : Packed b l endPos (rows ++ extra) := by
  induction h with
  | nil => exact suffix
  | @cons l e row rows nd len body tail ih =>
    have := tail.layout.1
    exact .cons nd ((hf l le_rfl (by omega)).trans len)
      (fun j hj => (hf _ (by omega) (by omega)).trans (body j hj))
      (ih (fun j hj => hf j (by omega)) suffix)

end Cslib.Algorithms.WordRAM
