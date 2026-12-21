/-
Copyright (c) 2026 Samuel Schlesinger, Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Anton Kovsharov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Greedy selection of random parity tests

A *test list* `γ = ((e₁, c₁), …, (e_P, c_P))` of `P` pairs of an index `eⱼ < m` and a bit `cⱼ`
represents the test row `testRow γ` over `𝔽₂`, whose coordinate `e` is the sum of the bits `cⱼ`
with `eⱼ = e` (`Cslib.BitString.testRow`). The row rejects a bit string `z` when its parity
`testRow γ ⬝ᵥ z = Σⱼ cⱼ z_{eⱼ}` (`Cslib.BitString.testParity`) is `true`.

If `z` is nonzero with at least `m / P` ones, then at least a quarter of the `(2m) ^ P` lists reject
`z` (`Cslib.BitString.pow_le_four_mul_card_testParity_eq_true`). Exactly
`2 ^ (P - 1) (m ^ P - (m - weight z) ^ P)` lists do: for indices that hit a one of `z`, the parity
is the parity of the coefficients on a nonempty set, which is balanced
(`Cslib.card_filter_parityOn_eq`); and `(1 - 1/P) ^ P ≤ e⁻¹ < 1/2`.

Averaging then gives a deterministic procedure [OpenAI2026ETH, Lemma 6.2]. Given points `x`
with *violation vectors* `v x`, a list of rows *accepts* `x` when every row has parity zero on
`v x`. Starting from rows after which every accepted point with a nonzero violation vector has at
least `m / P` violations, append `3 n` rows `testRow γ`, each minimizing the number of accepted
points. Each step keeps at most three quarters of the accepted points with nonzero violation
vectors, so with at most `2 ^ n` points the final rows accept exactly the points whose violation
vector is zero (`Cslib.BitString.numPassing_greedy`). The procedure only compares counts of
accepted points, which exceed the unknown number of zero-violation points by the number of
accepted bad points (`Cslib.BitString.numPassing_eq`).

## Main definitions

* `Cslib.BitString.testRow`, `Cslib.BitString.testParity`: the row of a test list and its parity.
* `Cslib.BitString.PassesTests`, `Cslib.BitString.numPassing`: acceptance by a list of rows, and
  the number of accepted points.

## Main results

* `Cslib.BitString.weight_testRow_le`: a test row of list length `P` has Hamming weight at most `P`.
* `Cslib.BitString.two_mul_card_testParity_eq_true`: the exact number of rejecting lists.
* `Cslib.BitString.pow_le_four_mul_card_testParity_eq_true`: a quarter of the lists reject.
* `Cslib.BitString.four_mul_card_accept_le_of_forall_le`: a minimizing list accepts at most three
  quarters of a set of such vectors.
* `Cslib.BitString.numPassing_greedy`: the greedy procedure after `3 n` rounds.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §6.2
-/

@[expose] public section

namespace Cslib.BitString

open Finset

variable {m P : ℕ}

/-! ### Test lists -/

/-- The parity of the test list `γ = ((eⱼ, cⱼ))ⱼ` on the bit string `z`: `Σⱼ cⱼ z_{eⱼ}`. -/
def testParity (γ : Fin P → Fin m × Bool) (z : Fin m → Bool) : Bool :=
  ∑ j, (γ j).2 * z (γ j).1

/-- The test row of a list: coordinate `e` is the sum of the bits `cⱼ` with `eⱼ = e`. -/
def testRow (γ : Fin P → Fin m × Bool) : Fin m → Bool :=
  fun e => ∑ j, if (γ j).1 = e then (γ j).2 else 0

/-- The parity of a list is the inner product of its row with the bit string. -/
theorem testRow_dotProduct (γ : Fin P → Fin m × Bool) (z : Fin m → Bool) :
    testRow γ ⬝ᵥ z = testParity γ z := by
  simpa [testRow, dotProduct, testParity, Finset.sum_mul, ite_mul] using
    (Finset.sum_comm (s := univ) (t := univ)
      (f := fun j e => if (γ j).1 = e then (γ j).2 * z e else 0)).symm

/-- A test row built from a list `γ` of `P` index-bit pairs has Hamming weight at most `P`. -/
theorem weight_testRow_le (γ : Fin P → Fin m × Bool) : weight (testRow γ) ≤ P := by
  refine (card_le_card (t := univ.image (Prod.fst ∘ γ)) fun e he => ?_).trans
    (card_image_le.trans_eq (by simp))
  exact (exists_ne_zero_of_sum_ne_zero (f := fun j => if (γ j).1 = e then (γ j).2 else 0)
    (by simpa [testRow, Bool.zero_eq_false] using (mem_filter.mp he).2)).elim fun j hj =>
      mem_image.mpr ⟨j, mem_univ _, by grind⟩

/-- Exactly half of the coefficient strings have inner product `true` with a nonzero string: the
inner product with `w` is the parity on the support of `w` (`dotProduct_eq_parityOn`), which is
balanced (`Cslib.card_filter_parityOn_eq`). -/
theorem two_mul_card_dotProduct_eq_true {w : Fin P → Bool} {j : Fin P} (hj : w j = true) :
    2 * #{c : Fin P → Bool | c ⬝ᵥ w = true} = 2 ^ P := by
  simp only [dotProduct_eq_parityOn]
  rw [card_filter_parityOn_eq ⟨j, by simpa using hj⟩, Fintype.card_fin, ← pow_succ',
    Nat.sub_add_cancel j.pos]

/-- **The exact number of rejecting lists**: `2 ^ (P - 1) (m ^ P - (m - weight z) ^ P)`, written
without division. -/
theorem two_mul_card_testParity_eq_true (z : Fin m → Bool) :
    2 * #{γ : Fin P → Fin m × Bool | testParity γ z = true} =
      2 ^ P * (m ^ P - #{i | z i = false} ^ P) := by
  rw [card_filter, ← (Equiv.arrowProdEquivProdArrow (Fin P) (fun _ => Fin m)
    (fun _ => Bool)).symm.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  trans ∑ e : Fin P → Fin m, if ∃ j, z (e j) = true then 2 ^ P else 0
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [← card_filter]
    split_ifs with h
    · exact h.elim fun _ hj => two_mul_card_dotProduct_eq_true (w := z ∘ e) hj
    · simp [testParity, show ∀ j, z (e j) = false by grind, ← Bool.zero_eq_false]
  · have hfilt : ({e : Fin P → Fin m | ∃ j, z (e j) = true} : Finset _) =
        (Fintype.piFinset fun _ : Fin P => {i | z i = false})ᶜ :=
      ext fun _ => by simp [Fintype.mem_piFinset]
    simp [sum_ite, hfilt, card_compl, mul_comm]

/-- **A quarter of the lists reject** a bit string with at least `m / P` ones. -/
theorem pow_le_four_mul_card_testParity_eq_true (z : Fin m → Bool) (hP : 1 ≤ P)
    (hz : m ≤ P * weight z) :
    (2 * m) ^ P ≤ 4 * #{γ : Fin P → Fin m × Bool | testParity γ z = true} := by
  set t₀ := #{i | z i = false}
  have hsplit : t₀ + weight z = m := by
    simpa [weight] using card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
      (p := (z · = false))
  have hP' : (1 : ℝ) ≤ P := Nat.one_le_cast.mpr hP
  have hle : (t₀ : ℝ) ≤ m * (1 - 1 / P) := by
    rw [one_sub_div (by linarith), ← mul_div_assoc, le_div_iff₀ (by linarith)]
    nlinarith [show (m : ℝ) ≤ P * weight z by exact_mod_cast hz,
      show (t₀ : ℝ) + weight z = m by exact_mod_cast hsplit]
  have h1 : (t₀ : ℝ) ^ P ≤ (m : ℝ) ^ P * (1 / 2) :=
    (pow_le_pow_left₀ (by positivity) hle P).trans <| (mul_pow ..).trans_le <|
      mul_le_mul_of_nonneg_left
        ((Real.one_sub_div_pow_le_exp_neg hP').trans Real.exp_neg_one_lt_half.le) (by positivity)
  have hkey : 2 * t₀ ^ P ≤ m ^ P := by
    exact_mod_cast (by linarith : (2 : ℝ) * (t₀ : ℝ) ^ P ≤ (m : ℝ) ^ P)
  rw [mul_pow]
  linarith [two_mul_card_testParity_eq_true (P := P) z,
    Nat.mul_le_mul_left (2 ^ P) (show m ^ P ≤ 2 * (m ^ P - t₀ ^ P) by omega)]

/-! ### Averaging and iteration -/

/-- **Averaging.** A list minimizing the number of accepted strings accepts at most three quarters
of a set of nonzero bit strings, each with at least `m / P` ones. -/
theorem four_mul_card_accept_le_of_forall_le {ι : Type*} (S : Finset ι) (z : ι → Fin m → Bool)
    (hP : 1 ≤ P) (hz₀ : ∀ x ∈ S, z x ≠ 0) (hz : ∀ x ∈ S, m ≤ P * weight (z x))
    (γ : Fin P → Fin m × Bool)
    (hγ : ∀ γ' : Fin P → Fin m × Bool,
      #{x ∈ S | testParity γ (z x) = false} ≤ #{x ∈ S | testParity γ' (z x) = false}) :
    4 * #{x ∈ S | testParity γ (z x) = false} ≤ 3 * #S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have : 0 < m := Nat.pos_of_ne_zero fun h => hz₀ x₀ hx₀ (funext fun i => Fin.elim0 (h ▸ i))
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (2 * m) ^ P)
  calc (2 * m) ^ P * (4 * #{x ∈ S | testParity γ (z x) = false})
      = 4 * (#(univ : Finset (Fin P → Fin m × Bool)) • #{x ∈ S | testParity γ (z x) = false}) := by
        simp [mul_comm, mul_left_comm]
    _ ≤ 4 * ∑ γ' : Fin P → Fin m × Bool, #{x ∈ S | testParity γ' (z x) = false} :=
        Nat.mul_le_mul_left _ (card_nsmul_le_sum _ _ _ fun γ' _ => hγ γ')
    _ = ∑ x ∈ S, 4 * #{γ' : Fin P → Fin m × Bool | testParity γ' (z x) = false} :=
        (congrArg (4 * ·) (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
          (fun γ' x => testParity γ' (z x) = false))).trans (mul_sum ..)
    _ ≤ ∑ _x ∈ S, 3 * (2 * m) ^ P := sum_le_sum fun x hx => by
        have := pow_le_four_mul_card_testParity_eq_true (z x) hP (hz x hx)
        have hsp := card_filter_add_card_filter_not (s := (univ : Finset (Fin P → Fin m × Bool)))
          (p := fun γ' => testParity γ' (z x) = true)
        simp [mul_comm m 2] at hsp
        omega
    _ = (2 * m) ^ P * (3 * #S) := by simp [mul_comm, mul_left_comm]

/-- **Iteration.** A sequence of naturals that starts at most `2 ^ n`, with `n ≥ 1`, and shrinks
by a factor of at least `3/4` at each step vanishes after `3 n` steps, since
`(3/4) ^ (3n) 2 ^ n = (27/32) ^ n < 1`. -/
theorem eq_zero_of_four_mul_le_three_mul (D : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) (h₀ : D 0 ≤ 2 ^ n)
    (hstep : ∀ i, 4 * D (i + 1) ≤ 3 * D i) : D (3 * n) = 0 := by
  have hpow : ∀ i, 4 ^ i * D i ≤ 3 ^ i * D 0 := Nat.rec (by simp) fun i ih => by
    rw [pow_succ', pow_succ']
    linarith [Nat.mul_le_mul_left (4 ^ i) (hstep i)]
  have hlt : 3 ^ (3 * n) * D 0 < 4 ^ (3 * n) := by
    rw [pow_mul, pow_mul]
    exact (Nat.mul_le_mul_left _ h₀).trans_lt <| (mul_pow ..).symm.trans_lt <|
      Nat.pow_lt_pow_left (by norm_num) (by omega)
  simpa using (hpow (3 * n)).trans_lt hlt

/-! ### The greedy procedure -/

variable {X : Type*}

/-- The rows `A` accept the point `x`: every row has parity zero on its violation vector. -/
def PassesTests (v : X → Fin m → Bool) (A : List (Fin m → Bool)) (x : X) : Prop :=
  ∀ h ∈ A, h ⬝ᵥ v x = false

instance (v : X → Fin m → Bool) (A : List (Fin m → Bool)) : DecidablePred (PassesTests v A) :=
  fun _ => List.decidableBAll _ _

theorem passesTests_append_singleton (v : X → Fin m → Bool) (A : List (Fin m → Bool))
    (h : Fin m → Bool) (x : X) :
    PassesTests v (A ++ [h]) x ↔ PassesTests v A x ∧ h ⬝ᵥ v x = false := by
  simp [PassesTests, or_imp, forall_and]

variable [Fintype X]

/-- `N(A)`: the number of points accepted by the rows `A`. -/
def numPassing (v : X → Fin m → Bool) (A : List (Fin m → Bool)) : ℕ :=
  #{x | PassesTests v A x}

/-- `N(A) = #F + D(A)`: every point with zero violation vector is accepted, so the number of
accepted points is the number of such points plus the number of accepted points with a nonzero
violation vector. -/
theorem numPassing_eq (v : X → Fin m → Bool) (A : List (Fin m → Bool)) :
    numPassing v A = #{x | v x = 0} + #{x | PassesTests v A x ∧ v x ≠ 0} := by
  rw [numPassing, ← card_filter_add_card_filter_not (s := {x | PassesTests v A x}) (p := (v · = 0)),
    filter_filter, filter_filter]
  exact congrArg (· + _) (congrArg card (ext fun _ => by
    simpa [and_iff_right_iff_imp] using
      show _ → PassesTests v A _ from fun hx h _ => hx.symm ▸ dotProduct_zero h))

/-- **Greedy selection of parity tests** [OpenAI2026ETH, Lemma 6.2]. Suppose that after the
initial rows `A 0`, every accepted point with a nonzero violation vector has at least `m / P`
violations, and that there are at most `2 ^ n` points, with `n ≥ 1`. Append rows
`A (i + 1) = A i ++ [testRow (γ i)]`, where each list `γ i` minimizes the number of accepted
points among all lists. Then after `3 n` rounds the rows accept exactly the points with zero
violation vector. -/
theorem numPassing_greedy (v : X → Fin m → Bool) {n : ℕ} (hn : 1 ≤ n)
    (hX : Fintype.card X ≤ 2 ^ n) (hP : 1 ≤ P) (A : ℕ → List (Fin m → Bool))
    (hinit : ∀ x, PassesTests v (A 0) x → v x ≠ 0 → m ≤ P * weight (v x))
    (γ : ℕ → Fin P → Fin m × Bool) (hA : ∀ i, A (i + 1) = A i ++ [testRow (γ i)])
    (hγ : ∀ i (γ' : Fin P → Fin m × Bool),
      numPassing v (A i ++ [testRow (γ i)]) ≤ numPassing v (A i ++ [testRow γ'])) :
    numPassing v (A (3 * n)) = #{x | v x = 0} := by
  let S i : Finset X := {x | PassesTests v (A i) x ∧ v x ≠ 0}
  have hpre (i x) : PassesTests v (A i) x → PassesTests v (A 0) x :=
    Nat.rec id (fun i ih h => ih ((passesTests_append_singleton ..).mp (hA i ▸ h)).1) i
  have hcount (i) (γ' : Fin P → Fin m × Bool) :
      #{x | PassesTests v (A i ++ [testRow γ']) x ∧ v x ≠ 0} =
        #{x ∈ S i | testParity γ' (v x) = false} :=
    congrArg card (ext fun _ => by
      simp [S, passesTests_append_singleton, testRow_dotProduct, and_right_comm])
  rw [numPassing_eq, eq_zero_of_four_mul_le_three_mul (fun i => #(S i)) hn
    ((card_le_univ _).trans hX) fun i => ?_, add_zero]
  simp only [S, hA, hcount]
  refine four_mul_card_accept_le_of_forall_le _ v hP (fun _ hx => (mem_filter.mp hx).2.2)
    (fun x hx => hinit x (hpre i x (mem_filter.mp hx).2.1) (mem_filter.mp hx).2.2) (γ i)
    fun γ' => ?_
  have := hγ i γ'
  simp only [numPassing_eq, hcount, S] at this
  omega

end Cslib.BitString
