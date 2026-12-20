/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.BerlekampMassey

/-!
# Berlekamp–Massey with fixed coefficient buffers

For a capacity `t`, keep two vectors of `t + 1` coefficients. The update reads only the
prefix seen so far and stops on the first length overflow. Since the minimal LFSR length
is nondecreasing, overflow occurs exactly when no LFSR of length at most `t` generates
the requested prefix. On success the length and every stored coefficient agree with
ordinary Berlekamp–Massey. This is an original refinement of the library algorithm.
The width bound concerns the vectors stored between steps. We make no runtime claim.

## Main results

* `Cslib.Code.BerlekampMasseyBCHForney.boundedBerlekampMassey_eq` identifies the result
  with the length and padded coefficients of the ordinary run whenever they fit.
* `Cslib.Code.BerlekampMasseyBCHForney.boundedBerlekampMassey_eq_none_iff` characterizes
  overflow by the absence of any sufficiently short register generating the prefix.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Code.BerlekampMasseyBCHForney

variable {F : Type*} [Field F] {t : ℕ}

/-- The synthesized register length and its connection coefficients in ascending order. -/
structure LFSRBuffer (F : Type*) (t : ℕ) where
  /-- Register length. Successful runs return a length at most `t`. -/
  len : ℕ
  /-- Coefficients through index `t`, starting at the constant term. -/
  conn : Vector F (t + 1)

/-- A fixed-width representation of the part of `BMState` used by the next update. -/
private structure BoundedBMState (F : Type*) (t : ℕ) where
  /-- Current length and connection coefficients. -/
  cur : LFSRBuffer F t
  /-- Saved coefficients at the last length increase. -/
  prev : Vector F (t + 1)
  /-- Shift of the saved coefficients in the next update. -/
  shift : ℕ
  /-- Discrepancy used to normalize the saved coefficients. -/
  prevDisc : F

namespace BoundedBMState

/-- Retain coefficients through index `t` from both LFSRs. -/
private def ofState (t : ℕ) (st : BMState F) : BoundedBMState F t :=
  ⟨⟨st.cur.len, Vector.ofFn (fun i => st.cur.conn i.val)⟩,
    Vector.ofFn (fun i => st.prev.conn i.val), st.shift, st.prevDisc⟩

variable [DecidableEq F]

/-- One discrepancy and coefficient update. The new length signals any overflow,
even though the vectors have fixed width. -/
private def step (r : BoundedBMState F t) (s : ℕ → F) (m : ℕ) : BoundedBMState F t :=
  let d := ∑ i : Fin (t + 1), r.cur.conn[i.val] * s (m - i.val)
  if d = 0 then { r with shift := r.shift + 1 }
  else
    let len := max r.cur.len (m + 1 - r.cur.len)
    let scale := d * r.prevDisc⁻¹
    let next := Vector.ofFn fun i : Fin (t + 1) =>
      if i.val ≤ len then
        r.cur.conn[i.val] - (if r.shift ≤ i.val then
          scale * r.prev[i.val - r.shift]'(by omega) else 0)
      else 0
    if 2 * r.cur.len ≤ m then ⟨⟨len, next⟩, r.cur.conn, 1, d⟩
    else ⟨⟨len, next⟩, r.prev, r.shift + 1, r.prevDisc⟩

/-- Process the first `N` symbols, stopping on the first length greater than `t`. -/
private def run (t : ℕ) (s : ℕ → F) : ℕ → Option (BoundedBMState F t)
  | 0 => some (ofState t (bmInitState F))
  | m + 1 => do
    let r ← run t s m
    let next := step r s m
    if next.cur.len ≤ t then some next else none

/-- Projection commutes with a step whenever the current length fits. This also
covers the first step that would overflow the buffers. -/
private theorem step_ofState (st : BMState F) (s : ℕ → F) (m : ℕ) (h : st.cur.len ≤ t) :
    step (ofState t st) s m = ofState t (bmStep st s m) := by
  have hd : (∑ i : Fin (t + 1), st.cur.conn i.val * s (m - i.val)) =
      lfsrDiscrepancy st.cur s m := by
    rw [lfsrDiscrepancy_eq_sum_of_le _ _ _ t h, Finset.sum_range]
  simp only [step, ofState, Vector.getElem_ofFn, hd, bmStep]
  split_ifs <;> try rfl
  all_goals
    congr 2
    apply Vector.ext
    intro i hi
    simp only [Vector.getElem_ofFn, Array.size_ofFn, Array.getElem_ofFn,
      Nat.lt_succ_iff, dite_eq_ite]

/-- The fixed-width state is the projection of the full state at every successful prefix. -/
private theorem run_eq (t : ℕ) (s : ℕ → F) (N : ℕ) :
    run t s N = if (berlekampMasseyLFSR s N).len ≤ t then
      some (ofState t (berlekampMasseyRun s N)) else none := by
  induction N with
  | zero =>
    rw [ite_eq_left (show (berlekampMasseyLFSR s 0).len ≤ t from Nat.zero_le t)]
    rfl
  | succ m ih =>
    rw [run, ih]
    split
    · rename_i h
      simp only [Bind.bind, Option.bind, step_ofState (berlekampMasseyRun s m) s m h]
      rfl
    · rename_i h
      rw [ite_eq_right (by rw [bmStep_len_eq]; split <;> omega)]
      rfl

end BoundedBMState

variable [DecidableEq F]

/-- Synthesize a minimal LFSR using two coefficient vectors of width `t + 1`.
Return the length and zero-padded coefficients, or `none` on capacity overflow. -/
def boundedBerlekampMassey (t : ℕ) (s : ℕ → F) (N : ℕ) :
    Option (LFSRBuffer F t) :=
  (BoundedBMState.run t s N).map BoundedBMState.cur

/-- Exact success criterion and contents of the fixed buffers for every input sequence.
No degree bound on intermediate updates is assumed. -/
theorem boundedBerlekampMassey_eq (t : ℕ) (s : ℕ → F) (N : ℕ) :
    let R := berlekampMasseyLFSR s N
    boundedBerlekampMassey t s N =
      if R.len ≤ t then some ⟨R.len, Vector.ofFn fun i : Fin (t + 1) => R.conn i.val⟩
      else none := by
  dsimp only [boundedBerlekampMassey]
  rw [BoundedBMState.run_eq]
  split <;> rfl

/-- Failure means that no register of length at most `t` generates this prefix. -/
theorem boundedBerlekampMassey_eq_none_iff (t : ℕ) (s : ℕ → F) (N : ℕ) :
    boundedBerlekampMassey t s N = none ↔
      ¬ ∃ R : LFSRConfig F, R.len ≤ t ∧ GeneratesSeqPrefix R s N := by
  obtain ⟨_, hg, hmin⟩ := berlekampMasseyLFSR_generates_and_minimal s N
  rw [boundedBerlekampMassey_eq]
  split
  · rename_i h
    exact iff_of_false (by simp) (fun hn => hn ⟨_, h, hg⟩)
  · rename_i h
    refine iff_of_true rfl ?_
    rintro ⟨R, hR, hgen⟩
    exact h ((hmin R hgen).trans hR)

end Cslib.Code.BerlekampMasseyBCHForney
