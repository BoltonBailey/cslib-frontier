/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch.FlatMap
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time binary search

`Cslib.Algorithms.Lean.lowerBound` bisects `[lo, hi)` with a Boolean test. On a Turing machine
it runs for `Nat.log 2 (hi - lo) + 1` halving steps, each of which evaluates the test once. This
holds for every test: the iteration reproduces `lowerBound` without any monotonicity.

## Main results

* `Cslib.Algorithms.Lean.computableInPolyTime_lowerBound`: bisection with a polynomial-time test
  that may read the input, and binary endpoints.
* `Cslib.Algorithms.Lean.computableInPolyTime_locateBlock`: the block search of
  `Cslib.Algorithms.Lean.locateBlock` with a binary polynomial-time function `S`, which need not be
  monotone, and a binary block count and position.
-/

public section

namespace Cslib.Algorithms.Lean

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- One halving step of `lowerBound t` on the interval `[lo, hi)`. -/
private def lowerBoundStep (t : ℕ → Bool) (lh : ℕ × ℕ) : ℕ × ℕ :=
  if lh.2 ≤ lh.1 then lh
  else if t ((lh.1 + lh.2) / 2) then ((lh.1 + lh.2) / 2 + 1, lh.2)
  else (lh.1, (lh.1 + lh.2) / 2)

private theorem lowerBound_eq_iterate (t : ℕ → Bool) :
    ∀ fuel lo hi, hi < lo + 2 ^ fuel → lowerBound t lo hi = ((lowerBoundStep t)^[fuel] (lo, hi)).1
  | 0, lo, hi, h => by
    rw [pow_zero] at h
    rw [lowerBound, dite_eq_right (by omega)]
    rfl
  | fuel + 1, lo, hi, h => by
    rw [pow_succ] at h
    rw [lowerBound]
    by_cases hle : hi ≤ lo
    · have fixed : lowerBoundStep t (lo, hi) = (lo, hi) := ite_eq_left hle
      rw [dite_eq_right (not_lt.mpr hle), Function.iterate_fixed fixed]
    rw [dite_eq_left (lt_of_not_ge hle), Function.iterate_succ_apply,
      lowerBoundStep, ite_eq_right hle]
    split <;> exact lowerBound_eq_iterate t fuel _ _ (by omega)

/-- Bisection is polynomial-time for any polynomial-time test `t`, which may read the input, with
the endpoints `lo` and `hi` in binary. The test need not be monotone. -/
theorem computableInPolyTime_lowerBound {t : γ → ℕ → Bool} {lo hi : γ → ℕ}
    (ht : ComputableInPolyTime (fun p : γ × ℕ => t p.1 p.2) (encProd encIn encNat) encBool)
    (hlo : ComputableInPolyTime lo encIn encNat)
    (hhi : ComputableInPolyTime hi encIn encNat) :
    ComputableInPolyTime (fun a => lowerBound (t a) (lo a) (hi a)) encIn encNat := by
  have hstep : ComputableInPolyTime (fun q : γ × (ℕ × ℕ) => lowerBoundStep (t q.1) q.2)
      (encProd encIn (encProd encNat encNat)) (encProd encNat encNat) := by
    have hlh := snd encIn (encProd encNat encNat)
    have hl := hlh.fst'
    have hh := hlh.snd'
    have hmid := binary_div' (binary_add' hl hh) (const 2)
    exact ite_decide (binary_le' hh hl) (hl.prod hh)
      (ite_decide (ht.comp ((fst _ _).prod hmid))
        ((binary_add' hmid (const 1)).prod hh) (hl.prod hmid))
  have hfuel : ComputableInPolyTime (fun a => Nat.log 2 (hi a - lo a) + 1) encIn encUnary :=
    unary_add' (binary_log_two.comp (binary_sub' hhi hlo)) (const 1)
  have hiter := (iterateWith_spec (par := _root_.id) (step := fun a lh => lowerBoundStep (t a) lh)
    id' hfuel (hlo.prod hhi) hstep
    (fun a _ st => st.1 ≤ max (lo a) (hi a) ∧ st.2 ≤ max (lo a) (hi a))
    (fun _ => ⟨le_max_left _ _, le_max_right _ _⟩)
    (fun a _ st _ ⟨h1, h2⟩ => by
      dsimp only [lowerBoundStep]
      split_ifs <;> exact ⟨by omega, by omega⟩)
    (size := fun a => 3 * (encNat (max (lo a) (hi a))).length + 1)
    (by growth_poly [(binary_max' hlo hhi).polyBounded_length])
    (fun a _ st _ ⟨h1, h2⟩ => by
      simp only [length_encProd, length_encNat_eq_size]
      have := Nat.size_le_size h1
      have := Nat.size_le_size h2
      omega)).1
  refine ((fst encNat encNat).comp hiter).of_enc_eq fun a => congrArg encNat ?_
  exact lowerBound_eq_iterate (t a) (Nat.log 2 (hi a - lo a) + 1) (lo a) (hi a)
    (by grind [Nat.lt_pow_succ_log_self Nat.one_lt_two (hi a - lo a)])

/-- `locateBlock` is polynomial-time for any binary polynomial-time function `S`, indexed by a
parameter `par` and not necessarily monotone, with the block count `k` and the position `x` in
binary. -/
theorem computableInPolyTime_locateBlock {π : Type} {encP : π ↪ List Bool}
    {par : γ → π} {k x : γ → ℕ} {S : π → ℕ → ℕ}
    (hpar : ComputableInPolyTime par encIn encP)
    (hk : ComputableInPolyTime k encIn encNat)
    (hx : ComputableInPolyTime x encIn encNat)
    (hS : ComputableInPolyTime (fun p : π × ℕ => S p.1 p.2) (encProd encP encNat) encNat) :
    ComputableInPolyTime (fun a => locateBlock (S (par a)) (k a) (x a)) encIn encNat :=
  computableInPolyTime_lowerBound (t := fun a j => decide (S (par a) (j + 1) ≤ x a))
    (binary_le' (hS.comp ((hpar.comp (fst _ _)).prod (binary_add' (snd _ _) (const 1))))
      (hx.comp (fst _ _))) (const 0) (binary_sub' hk (const 1))

end Cslib.Algorithms.Lean
