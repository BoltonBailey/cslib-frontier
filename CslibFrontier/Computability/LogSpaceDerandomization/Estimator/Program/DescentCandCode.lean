/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.Boolean
public import CslibFrontier.Foundations.Data.Nat.Pair
public import Mathlib.Logic.Encodable.Basic

/-!
# The codes of the candidates of a group

A candidate `c` of a group whose list before the group has length `N` is passed to a procedure by
its code `candCode N c`: Mathlib's code of `ℕ ⊕ ℕ` (`Encodable.encodeSum`) with an old candidate
`c < N` as `.inr c` and the new term `c - N` as `.inl (c - N)`, that is `2 * c + 1` and
`2 * (c - N)`. A procedure receives the codes of two candidates as one pair (`Nat.pair`).

A frame that holds such pairs is bounded by the pairs of each code with itself (the *diagonal*
pairs): they bound every pair of two codes (`Cslib.ForMathlib.Nat.pair_lt_of_diag`), and for the
candidates up to `c` they also bound `c` (`lt_two_pow_of_candCode_diag`). They do not bound the
length `N` of the old list, which a frame that holds `N` must bound separately.

## Main definitions

* `PositionDescent.candCode`: the code of a candidate.
* `PositionDescent.candCodeE`: the code as an expression of the counter programs.

## Main results

* `PositionDescent.candCode_eq`: the code in closed form.
* `PositionDescent.eval_candCodeE`: the expression computes the code.
* `PositionDescent.lt_two_pow_of_candCode_diag`: a bound on the diagonal pairs of the codes of
  the candidates up to `c` bounds `c`.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment

open Turing.CounterProgram

namespace PositionDescent

/-- The code of the candidate `c` of a group with an old list of length `N`: the code of
`ℕ ⊕ ℕ` (`Encodable.encodeSum`) of `.inr c` for an old candidate and of `.inl (c - N)` for a new
term. -/
@[expose] def candCode (N c : ℕ) : ℕ :=
  Encodable.encodeSum (if c < N then .inr c else .inl (c - N) : ℕ ⊕ ℕ)

/-- The code of a candidate: `2 * c + 1` for an old one and `2 * (c - N)` for the new term. -/
theorem candCode_eq (N c : ℕ) :
    candCode N c = if c < N then 2 * c + 1 else 2 * (c - N) := by
  unfold candCode
  split <;> simp [Encodable.encodeSum]

/-- The code of the candidate in `c`, with the length of the old list in `N`, as an expression. -/
def candCodeE (c N : Expr) : Expr :=
  .iteB (.ltB c N) (.add (.mul (.const 2) c) (.const 1)) (.mul (.const 2) (.sub c N))

/-- The expression `candCodeE` computes `candCode`. -/
theorem eval_candCodeE (c N : Expr) (r : List ℕ) :
    (candCodeE c N).eval r = candCode (N.eval r) (c.eval r) := by
  rw [candCodeE, Expr.eval_iteB Expr.eval_ltB, candCode]
  by_cases h : c.eval r < N.eval r <;> simp [h, Encodable.encodeSum]

/-- The candidates up to `c` are below `2 ^ s` if the diagonal pairs of their codes are. For
`N = 0` or `c < N` the code of `c` is at least `c`. For `1 ≤ N ≤ c` the code `2 * (N - 1) + 1` of
the last old candidate and the code `2 * (c - N)` of `c` sum to `2 * c - 1`; the diagonal pair of
the last old code is at least its square, and with the bound on the code of `c` this bounds
`c`. -/
theorem lt_two_pow_of_candCode_diag {N c s : ℕ}
    (hsz : ∀ j ≤ c, Nat.pair (candCode N j) (candCode N j) < 2 ^ s) : c < 2 ^ s := by
  have hc := (Nat.left_le_pair _ _).trans_lt (hsz c le_rfl)
  rw [candCode_eq] at hc
  by_cases hN : N = 0 ∨ c < N
  · split at hc <;> omega
  have hd := hsz (N - 1) (by omega)
  rw [candCode_eq, ite_eq_left (by omega), Nat.pair, ite_eq_right (lt_irrefl _)] at hd
  have := Nat.le_mul_self (2 * (N - 1) + 1)
  rw [ite_eq_right (by omega)] at hc
  omega

end PositionDescent

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
