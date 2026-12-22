/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import Cslib.Algorithms.Lean.Query.Arith.Defs
public import Cslib.Algorithms.Lean.Query.Bounds
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
import CslibFrontier.Algorithms.Lean.Query.Arith.Lemmas
import CslibFrontier.Algorithms.Lean.Query.FreeM.MOfFn
import CslibFrontier.Foundations.BooleanAnalysis.WalshHadamard
import Mathlib.Tactic.Ring

/-!
# Fast Walsh–Hadamard transform as an arithmetic query program

Implements the Fast Walsh–Hadamard Transform (`Cslib.Query.fwht`) in cslib's arithmetic query
model `FreeM (ArithQuery α)` [O'Donnell, Exercise 1.12(c)][ODonnell2014]. Every ring addition,
subtraction, and multiplication is counted as a query; index arithmetic is free.

For length `2 ^ n`, `fwht n a` splits `a` into its lower and upper halves, transforms each
recursively, and combines matching entries with one addition and one subtraction:

* **Correctness** (`Cslib.Query.eval_fwht`): under the honest ring oracle, `fwht n a` computes
  `Matrix.sylvesterHadamard α n *ᵥ a` over every commutative ring `α`.
* **Exact arithmetic cost** (`Cslib.Query.cost_fwht`, `Cslib.Query.countQueries_fwht`): under
  every oracle, `fwht n a` performs exactly `n * 2 ^ n` additions and subtractions and `0`
  multiplications.

## Main definitions

* `Cslib.Query.fwht`: the recursive Fast Walsh–Hadamard Transform of length `2 ^ n`.

## Main results

* `Cslib.Query.eval_fwht`: `fwht n a` computes `Matrix.sylvesterHadamard α n *ᵥ a`.
* `Cslib.Query.cost_fwht`: exact weighted cost `c_add * (n * 2 ^ n)` (zero multiplications).
* `Cslib.Query.countQueries_fwht`: exact query count `n * 2 ^ n`.

## References

* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
-/

public section

namespace Cslib.Query

open ArithQuery Cslib.BitString Matrix

/-- The additive Walsh–Hadamard butterfly: computes `(u + v, u - v)` using one addition, one
subtraction, and zero multiplications. -/
private def butterfly {α : Type} (u v : α) : FreeM (ArithQuery α) (α × α) := do
  let s ← doAdd u v
  let d ← doSub u v
  return (s, d)

/-- Under the honest ring oracle, `butterfly u v` evaluates to `(u + v, u - v)`. -/
private theorem eval_butterfly {α : Type} [CommRing α] (u v : α) :
    (butterfly u v).eval honest = (u + v, u - v) := by
  rfl

/-- Under every oracle, `butterfly u v` costs two additive operations and zero multiplications. -/
private theorem cost_butterfly {α : Type} (oracle : {ι : Type} → ArithQuery α ι → ι)
    (c_add c_mul : ℕ) (u v : α) :
    (butterfly u v).cost oracle (weight c_add c_mul) = 2 * c_add := by
  simp only [butterfly, doAdd, doSub, FreeM.cost_liftBind, FreeM.cost_pure, weight]
  omega

/-- **The Fast Walsh–Hadamard Transform** of `a : Fin (2 ^ n) → α`
[O'Donnell, Exercise 1.12(c)][ODonnell2014]. Length `1` is the identity; length `2 ^ (n + 1)`
transforms the lower and upper halves recursively and combines each pair `(u_j, v_j)` into
`(u_j + v_j, u_j - v_j)`. -/
def fwht {α : Type} : (n : ℕ) → (Fin (2 ^ n) → α) → FreeM (ArithQuery α) (Fin (2 ^ n) → α)
  | 0, a => pure a
  | n + 1, a => do
    let u ← fwht n fun j => a ⟨j.val, by rw [Nat.pow_succ]; omega⟩
    let v ← fwht n fun j => a ⟨j.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩
    let y ← List.Vector.mOfFn fun j : Fin (2 ^ n) => butterfly (u j) (v j)
    return fun i =>
      if h : i.val < 2 ^ n then (y.get ⟨i.val, h⟩).1
      else (y.get ⟨i.val - 2 ^ n, by have := i.isLt; have := Nat.pow_succ 2 n; omega⟩).2

/-- **Exact arithmetic cost of the Fast Walsh–Hadamard Transform**
[O'Donnell, Exercise 1.12(c)][ODonnell2014]: under every oracle, `fwht n a` performs `n * 2 ^ n`
additions and subtractions and zero multiplications. -/
theorem cost_fwht {α : Type} (oracle : {ι : Type} → ArithQuery α ι → ι) (c_add c_mul : ℕ)
    (n : ℕ) (a : Fin (2 ^ n) → α) :
    (fwht n a).cost oracle (weight c_add c_mul) = c_add * (n * 2 ^ n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fwht, FreeM.cost_bind, FreeM.cost_pure, ih, FreeM.cost_mOfFn, cost_butterfly,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, add_zero, Nat.pow_succ]
    ring

/-- **Exact query count of the Fast Walsh–Hadamard Transform**
[O'Donnell, Exercise 1.12(c)][ODonnell2014]: `fwht n a` makes exactly `n * 2 ^ n` arithmetic
queries (all additions and subtractions). -/
theorem countQueries_fwht {α : Type} (oracle : {ι : Type} → ArithQuery α ι → ι)
    (n : ℕ) (a : Fin (2 ^ n) → α) :
    (fwht n a).countQueries oracle = n * 2 ^ n := by
  rw [ArithQuery.countQueries_eq_cost_weight_one, cost_fwht, one_mul]

/-- **Correctness of the Fast Walsh–Hadamard Transform**
[O'Donnell, Exercise 1.12(c)][ODonnell2014]: over any commutative ring `α`, `fwht n a` computes
`Matrix.sylvesterHadamard α n *ᵥ a`. -/
theorem eval_fwht {α : Type} [CommRing α] (n : ℕ) (a : Fin (2 ^ n) → α) :
    (fwht n a).eval honest = sylvesterHadamard α n *ᵥ a := by
  induction n with
  | zero =>
    funext i
    fin_cases i
    simp [fwht, mulVec, dotProduct]
  | succ n ih =>
    funext i
    simp only [fwht, FreeM.eval_bind, FreeM.eval_pure, ih, FreeM.eval_mOfFn, List.Vector.get_ofFn,
      eval_butterfly]
    rw [mulVec, dotProduct]
    have hsplit : ∀ g : Fin (2 ^ (n + 1)) → α,
        ∑ j : Fin (2 ^ (n + 1)), g j =
          (∑ j : Fin (2 ^ n), g ⟨j.val, by rw [Nat.pow_succ]; omega⟩) +
          (∑ j : Fin (2 ^ n), g ⟨j.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩) := by
      intro g
      let e : Fin (2 ^ n + 2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
        finCongr (by rw [Nat.pow_succ]; omega)
      rw [← e.sum_comp, Fin.sum_univ_add]
      congr 1
      refine Finset.sum_congr rfl fun j _ =>
        congrArg g (Fin.ext (by simp [e]))
    rw [hsplit]
    split_ifs with hi
    · let i' : Fin (2 ^ n) := ⟨i.val, hi⟩
      have hi_eq : i = ⟨i'.val, by rw [Nat.pow_succ]; omega⟩ := Fin.ext rfl
      conv_rhs => rw [hi_eq]
      simp only [sylvesterHadamard_succ_lt_lt, sylvesterHadamard_succ_lt_ge, mulVec, dotProduct]
      rfl
    · let i' : Fin (2 ^ n) := ⟨i.val - 2 ^ n, by have := i.isLt; have := Nat.pow_succ 2 n; omega⟩
      have hi_eq : i = ⟨i'.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩ :=
        Fin.ext (by simp only [i']; omega)
      conv_rhs => rw [hi_eq]
      simp only [sylvesterHadamard_succ_ge_lt, sylvesterHadamard_succ_ge_ge, neg_mul,
        Finset.sum_neg_distrib, ← sub_eq_add_neg, mulVec, dotProduct]
      rfl

end Cslib.Query
