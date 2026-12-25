/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Init
public import Mathlib.Data.Nat.Prime.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Tactic.PolyTime

/-!
# Bounded ascending prime search on unary naturals

Provides the executable ascending trial-division search `Cslib.leastPrimeIn lo hi` returning the
least prime `p` with `lo ≤ p ≤ hi` (or `0` when `[lo, hi]` contains no prime), its existence-based
specification and minimality (`Cslib.leastPrimeIn_spec`, `Cslib.leastPrimeIn_le_of_prime`,
`Cslib.leastPrimeIn_eq_of_least`), and its deterministic polynomial-time certificate on unary
inputs (`Turing.MultiTapeTM.ComputableInPolyTime.unary_leastPrimeIn`).

Both inclusive lower bounds (`lo = b`) and strict lower bounds (`m < p`, passed as `lo = m + 1`)
use `Cslib.leastPrimeIn` directly.

## Main definitions

* `Cslib.leastPrimeIn`: executable bounded ascending search for the least prime in `[lo, hi]`.

## Main results

* `Cslib.leastPrimeIn_spec`, `Cslib.leastPrimeIn_le_of_prime`, `Cslib.leastPrimeIn_eq_of_least`:
  primality, interval bounds, minimality among primes `≥ lo`, and uniqueness characterization.
* `Turing.MultiTapeTM.ComputableInPolyTime.unary_leastPrimeIn`: polynomial-time computability on
  unary bounds `lo` and `hi`.
-/

public section

namespace Cslib

/-- Executable bounded ascending search returning the least prime `p` satisfying `lo ≤ p ≤ hi`,
or `0` if no prime lies in `[lo, hi]`. -/
@[expose] def leastPrimeIn (lo hi : ℕ) : ℕ :=
  ((List.range (hi + 1)).find? fun p => decide (lo ≤ p) && decide p.Prime).getD 0

private theorem leastPrimeIn_aux {lo hi : ℕ} (h : ∃ q, q.Prime ∧ lo ≤ q ∧ q ≤ hi) :
    (leastPrimeIn lo hi).Prime ∧ lo ≤ leastPrimeIn lo hi ∧ leastPrimeIn lo hi ≤ hi ∧
      ∀ p, p.Prime → lo ≤ p → leastPrimeIn lo hi ≤ p := by
  obtain ⟨q, hqp, hqlo, hqhi⟩ := h
  have hmem : q ∈ List.range (hi + 1) := List.mem_range.mpr (Nat.lt_succ_of_le hqhi)
  have hpred : (decide (lo ≤ q) && decide q.Prime) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hqlo, hqp⟩
  rcases hfind : (List.range (hi + 1)).find?
      (fun p => decide (lo ≤ p) && decide p.Prime) with _ | r
  · exact absurd hpred (List.find?_eq_none.mp hfind _ hmem)
  · have hval : leastPrimeIn lo hi = r := by
      rw [leastPrimeIn, hfind]
      rfl
    rw [hval]
    obtain ⟨hr, i, hi_lt, heq, hmin⟩ := List.find?_eq_some_iff_getElem.mp hfind
    simp only [List.length_range, List.getElem_range] at hi_lt heq hmin
    subst heq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    refine ⟨hr.2, hr.1, Nat.lt_succ_iff.mp hi_lt, fun p hp hplo => ?_⟩
    by_contra! hlt
    have hpred_p : (decide (lo ≤ p) && decide p.Prime) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hplo, hp⟩
    have hfalse := hmin p hlt
    simp [hpred_p] at hfalse

/-- Whenever `[lo, hi]` contains at least one prime, `leastPrimeIn lo hi` is prime and lies in
`[lo, hi]`. -/
theorem leastPrimeIn_spec {lo hi : ℕ} (h : ∃ q, q.Prime ∧ lo ≤ q ∧ q ≤ hi) :
    (leastPrimeIn lo hi).Prime ∧ lo ≤ leastPrimeIn lo hi ∧ leastPrimeIn lo hi ≤ hi :=
  let ⟨h1, h2, h3, _⟩ := leastPrimeIn_aux h
  ⟨h1, h2, h3⟩

/-- `leastPrimeIn lo hi` is the least prime at least `lo` whenever `[lo, hi]` contains a prime. -/
theorem leastPrimeIn_le_of_prime {lo hi p : ℕ} (h : ∃ q, q.Prime ∧ lo ≤ q ∧ q ≤ hi)
    (hp : p.Prime) (hlo : lo ≤ p) : leastPrimeIn lo hi ≤ p :=
  (leastPrimeIn_aux h).2.2.2 p hp hlo

/-- `leastPrimeIn lo hi` equals any prime `p ∈ [lo, hi]` that is minimal among primes `≥ lo`
(covering both inclusive `lo ≤ p` and strict `m < p` via `lo = m + 1`). -/
theorem leastPrimeIn_eq_of_least {lo hi p : ℕ}
    (hp : p.Prime) (hlo : lo ≤ p) (hhi : p ≤ hi)
    (hmin : ∀ q, q.Prime → lo ≤ q → p ≤ q) :
    leastPrimeIn lo hi = p :=
  let hEx : ∃ q, q.Prime ∧ lo ≤ q ∧ q ≤ hi := ⟨p, hp, hlo, hhi⟩
  let hspec := leastPrimeIn_spec hEx
  le_antisymm (leastPrimeIn_le_of_prime hEx hp hlo) (hmin _ hspec.1 hspec.2.1)

end Cslib

namespace Turing.MultiTapeTM.ComputableInPolyTime

/-- `Cslib.leastPrimeIn` is computable in deterministic polynomial time when both interval bounds
are given in unary. -/
@[fun_prop]
theorem unary_leastPrimeIn {α : Type} {enc : α ↪ List Bool} {lo hi : α → ℕ}
    (hlo : ComputableInPolyTime lo enc encUnary)
    (hhi : ComputableInPolyTime hi enc encUnary) :
    ComputableInPolyTime (fun x => Cslib.leastPrimeIn (lo x) (hi x)) enc encUnary := by
  have _ : ComputableInPolyTime (fun q : α × ℕ => decide q.2.Prime)
      (encProd enc encUnary) encBool :=
    unary_decide_prime.comp (.snd _ _)
  polytime [Cslib.leastPrimeIn]

end Turing.MultiTapeTM.ComputableInPolyTime

end

/-! ### Boundary and non-vacuity checks -/

namespace Cslib

open Turing.MultiTapeTM

-- Inclusive lower bound hitting a prime endpoint, strict-style increment skipping a composite,
-- and empty/inverted-interval defaults (`0`).
private example :
    leastPrimeIn 7 10 = 7 ∧ leastPrimeIn 8 11 = 11 ∧
      leastPrimeIn 8 10 = 0 ∧ leastPrimeIn 10 5 = 0 := by
  decide

-- Compositional `@[fun_prop]` check for unary prime search.
private example :
    ComputableInPolyTime (fun m : ℕ => leastPrimeIn (m + 1) (2 * (m + 1)))
      encUnary encUnary := by
  fun_prop

end Cslib
