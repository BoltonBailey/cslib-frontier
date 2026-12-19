/-
Copyright (c) 2026 Clément Trecourt, Samuel Schlesinger, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Clément Trecourt, Samuel Schlesinger, Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.IterateWhile
import CslibFrontier.Tactic.PolyTime

/-!
# Unbounded search

An unbounded search tries the stages `0, 1, 2, …` of a polynomial-time computable
`f : α → ℕ → Option β`, with the stage in unary, until one succeeds. One fixed machine performs it
(`Turing.MultiTapeTM.exists_unboundedSearch`): on `a` it outputs the value of the first stage that
succeeds, in time and space polynomial in that stage and the length of the encoded input, and it
diverges when no stage succeeds. Levin's universal search is the search through the stages of the
dovetailed simulation, and a set `{a | ∃ t, P a t}` with `P` polynomial-time is recursively
enumerable by searching for `t`.

## Main results

* `Turing.MultiTapeTM.exists_unboundedSearch`: one fixed machine performing the search, with its
  time and space on inputs where a stage succeeds and its exact halting domain.
* `Turing.MultiTapeTM.isComputable_of_first_unboundedSearch`: any total function returned at the
  first hitting stage of a polynomial-time stage search is computable.
-/

public section

namespace Turing.MultiTapeTM

variable {α β : Type} {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}

/-- One round of the search, on the input and the current stage: `none` after a successful stage,
and otherwise the next stage. -/
private def searchStep (f : α → ℕ → Option β) (s : Option (α × ℕ)) : Option (α × ℕ) :=
  s.elim none fun p => if (f p.1 p.2).isSome then none else some (p.1, p.2 + 1)

private theorem searchStep_iterate {f : α → ℕ → Option β} {a : α} :
    ∀ n, (∀ m < n, f a m = none) → (searchStep f)^[n] (some (a, 0)) = some (a, n)
  | 0, _ => rfl
  | n + 1, h => by
    rw [Function.iterate_succ_apply',
      searchStep_iterate n fun m hm => h m (Nat.lt_succ_of_lt hm)]
    simp [searchStep, h n (Nat.lt_succ_self n)]

open ComputableInPolyTime in
/-- **Unbounded search.** For `f : α → ℕ → Option β` polynomial-time computable with the stage in
unary, there is one fixed binary multi-tape Turing machine with finitely many states, and constants
`C` and `D`, such that for every input `a`:
* if `t` is the first stage with `f a t = some b`, the machine computes `encOut b` from `encIn a`
  within time and space `C * (t + (encIn a).length + 1) ^ D`;
* the machine halts on `encIn a` exactly when some stage succeeds. -/
theorem exists_unboundedSearch {f : α → ℕ → Option β}
    (hf : ComputableInPolyTime (fun p : α × ℕ => f p.1 p.2) (encProd encIn encUnary)
      (encSilentOption encOut)) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (tm : MultiTapeTM k Bool State) (C D : ℕ),
      (∀ a t b, (∀ s < t, f a s = none) → f a t = some b →
        tm.ComputesInTimeAndSpace (encIn a) (encOut b)
          (C * (t + (encIn a).length + 1) ^ D) (C * (t + (encIn a).length + 1) ^ D)) ∧
      (∀ a, tm.Halts (encIn a) ↔ ∃ t, (f a t).isSome) := by
  let encS : Option (α × ℕ) ↪ List Bool := encSilentOption (encProd encIn encUnary)
  have hinit : ComputableInPolyTime (fun a => some (a, 0)) encIn encS := by polytime
  have hstep : ComputableInPolyTime (searchStep f) encS encS := by polytime [searchStep]
  have hout : ComputableInPolyTime (fun p : α × ℕ => (f p.1 p.2).elim [] encOut)
      (encProd encIn encUnary) encBits :=
    hf.optionElimWithInput (body := fun _ => encOut) (const []) (encoding_comp (snd _ encOut))
  have hfin : ComputableInPolyTime
      (fun s : Option (α × ℕ) => s.elim [] fun p => (f p.1 p.2).elim [] encOut) encS encBits := by
    polytime
  obtain ⟨k, State, hfinite, tm, c, d, hterm, hdiv⟩ := exists_partial_iterateWhile hinit hstep hfin
  have hrun (a t b) (hnone : ∀ s < t, f a s = none) (hb : f a t = some b) :
      tm.ComputesInTimeAndSpace (encIn a) (encOut b)
        (c * 4 ^ d * (t + (encIn a).length + 1) ^ (d + 1))
        (c * 4 ^ d * (t + (encIn a).length + 1) ^ (d + 1)) := by
    have hstate (n) (hn : n ≤ t) : (searchStep f)^[n] (some (a, 0)) = some (a, n) :=
      searchStep_iterate n fun m hm => hnone m (hm.trans_le hn)
    have hrun := hterm a t (2 * (encIn a).length + t + 2)
      (fun n hn => by
        rw [hstate n hn]
        simp only [encS, encSilentOption_some, encProd_apply, encUnary_apply, List.length_cons,
          List.length_append, length_delimit, List.length_replicate]
        omega)
      (fun n hn => by simp [hstate (n + 1) hn, encS])
      (by rw [Function.iterate_succ_apply', hstate t le_rfl]; simp [searchStep, hb, encS])
    rw [hstate t le_rfl] at hrun
    simp only [Option.elim_some, hb, encBits_apply] at hrun
    set N := t + (encIn a).length + 1
    have hpow : (2 * (encIn a).length + t + 2 + (encIn a).length + 1) ^ d ≤ 4 ^ d * N ^ d :=
      (Nat.pow_le_pow_left (by omega) d).trans_eq (Nat.mul_pow 4 N d)
    have hspace : c * (2 * (encIn a).length + t + 2 + (encIn a).length + 1) ^ d * N ≤
        c * 4 ^ d * N ^ (d + 1) :=
      (Nat.mul_le_mul_right N (Nat.mul_le_mul_left c hpow)).trans_eq (by ring)
    obtain ⟨hcomp, ht, hs⟩ := hrun
    refine ⟨hcomp, ht.mono ?_, hs.mono ((Nat.le_mul_of_pos_right _ (by omega)).trans hspace)⟩
    rw [Nat.mul_right_comm]
    exact (Nat.mul_le_mul_left _ (by omega)).trans hspace
  refine ⟨k, State, hfinite, tm, _, _, hrun, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hno
    exact hdiv a (fun n => by
      rw [searchStep_iterate (n + 1) fun m _ => by simpa using fun hm => hno ⟨m, hm⟩]
      simp [encS]) h
  · classical
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (Nat.find_spec h)
    exact (hrun a _ b (fun s hs => by simpa using Nat.find_min h hs) hb).1.halts

/-- Any total function `f` returned at the first hitting stage of a polynomial-time stage search
`g : α → ℕ → Option β` is computable via `exists_unboundedSearch`. -/
theorem isComputable_of_first_unboundedSearch {f : α → β} {g : α → ℕ → Option β}
    (hg : ComputableInPolyTime (fun p : α × ℕ => g p.1 p.2)
      (encProd encIn encUnary) (encSilentOption encOut))
    (hspec : ∀ a, ∃ t, (∀ s < t, g a s = none) ∧ g a t = some (f a)) :
    IsComputable f encIn encOut := by
  obtain ⟨k, State, hfin, tm, _, _, hrun, -⟩ := exists_unboundedSearch hg
  refine isComputable_iff.mpr ⟨k, State, hfin, tm, fun a => ?_⟩
  obtain ⟨t, hnone, hhit⟩ := hspec a
  exact (hrun a t (f a) hnone hhit).1

end Turing.MultiTapeTM
