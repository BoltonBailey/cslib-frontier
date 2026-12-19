/-
Copyright (c) 2026 Alexej Hörner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexej Hörner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.BooleanAnalysis.CoordinateOperators
import CslibFrontier.Foundations.BooleanAnalysis.FourierDegree
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypercube edge slicing needs `n / (20 ⌊log₃ n⌋ + 8)` hyperplanes

If `m` affine forms `L_j(x) = b_j + ∑ₖ a_{jk} xₖ` on the cube `{±1}^n` slice every edge strictly
(for every vertex `x` and coordinate `i`, some `L_j` has `L_j(x) · L_j(x^i) < 0`), then
`n ≤ (20 ⌊log₃ n⌋ + 8) · m`. This is inequality (2) of Theorem 1.1 of [WangZhang2026]
(arXiv:2612.20555v1, §1.1, p. 2), which §2.4 of the source derives from its inequality (1) at
`a = 3`, `k = ⌊log₃ n⌋` for `n ≥ 3`. Only inequality (2) is formalized here; inequality (1) for
general parameters is not stated.

The proof follows §2 of the source. The commutator inequality (Lemma 2.1) is proved by finite sums
over the cube, splitting a function into its average `coordExpect` and its `derivative` in one
coordinate, instead of by Fourier analysis. Lemma 2.2 assigns every edge to the row that minimises
`|L_j(x) L_j(x^i)| / a_{ji}²`, and Lemma 2.3 averages over states `s ∈ {0, …, k}^m` with
geometric weights. Expectations of the source are replaced by unnormalised sums over the cube.
Forms that vanish on a vertex are first moved off the cube by a small shift of their offsets.
For `n = 0` the bound is trivial (`Nat.log 3 0 = 0`).

## Main definitions

- `affineForm b a`: the affine form `x ↦ b + ∑ₖ aₖ · signVal (x k)` on the cube.
- `Slices b a`: the forms `affineForm (b j) (a j)` slice every edge of the cube strictly.

## Main results

- `slicing_bound`: if `Slices b a` holds for `m` forms on `Fin n → Bool`, then
  `n ≤ (20 * Nat.log 3 n + 8) * m` ([WangZhang2026], Theorem 1.1, inequality (2)).

## References

- [WangZhang2026]
-/

public section

namespace Cslib.BitString.EdgeSlicing

open Finset Function

/-! ### Affine forms and edge slicing -/

section Forms

variable {ι : Type*} [Fintype ι]

/-- The affine form `x ↦ b + ∑ₖ aₖ xₖ` on the cube, reading bit `false` as the sign `1` and bit
`true` as `-1` (`signVal`). -/
@[expose] noncomputable def affineForm (b : ℝ) (a : ι → ℝ) (x : ι → Bool) : ℝ :=
  b + ∑ k, a k * signVal (x k)

/-- The forms `affineForm (b j) (a j)`, `j : Fin m`, **slice every edge** of the cube
`Fin n → Bool` strictly: for every vertex `x` and coordinate `i`, some form takes values of
opposite strict signs at `x` and at `x` with bit `i` flipped. -/
@[expose] def Slices {n m : ℕ} (b : Fin m → ℝ) (a : Fin m → Fin n → ℝ) : Prop :=
  ∀ (x : Fin n → Bool) (i : Fin n), ∃ j,
    affineForm (b j) (a j) x * affineForm (b j) (a j) (update x i (!x i)) < 0

variable [DecidableEq ι]

/-- Flipping bit `i` changes an affine form by `-2 aᵢ xᵢ`. -/
private theorem affineForm_update_not (b : ℝ) (a : ι → ℝ) (i : ι) (x : ι → Bool) :
    affineForm b a (update x i (!x i)) = affineForm b a x - 2 * a i * signVal (x i) := by
  unfold affineForm
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i)]
  have : ∑ k ∈ univ.erase i, a k * signVal (update x i (!x i) k) =
      ∑ k ∈ univ.erase i, a k * signVal (x k) :=
    sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]
  rw [this, update_self, signVal_not]
  ring

end Forms

/-! ### Lemma 2.1: the commutator inequality, by finite sums -/

section Commutator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem update_not_update_not (i : ι) (x : ι → Bool) :
    update (update x i (!x i)) i (!(update x i (!x i)) i) = x := by
  simp

omit [Fintype ι] in
/-- The derivative in coordinate `i`, written with the flip of bit `i`. -/
private theorem derivative_eq (i : ι) (F : (ι → Bool) → ℝ) (x : ι → Bool) :
    derivative i F x = signVal (x i) * (F x - F (update x i (!x i))) / 2 := by
  unfold derivative
  cases h : x i
  · rw [show update x i false = x by rw [← h, update_eq_self]]
    simp
  · rw [show update x i true = x by rw [← h, update_eq_self]]
    simp only [signVal_true, Bool.not_true]
    ring

omit [Fintype ι] in
/-- The average over coordinate `i`, written with the flip of bit `i`. -/
private theorem coordExpect_eq (i : ι) (F : (ι → Bool) → ℝ) (x : ι → Bool) :
    coordExpect i F x = (F x + F (update x i (!x i))) / 2 := by
  unfold coordExpect
  cases h : x i
  · rw [show update x i false = x by rw [← h, update_eq_self]]
    simp
  · rw [show update x i true = x by rw [← h, update_eq_self]]
    simp only [Bool.not_true]
    ring

/-- Overlap `C_i = ∑ₓ F(x) F(x^i)`. -/
private noncomputable def overlap (i : ι) (F : (ι → Bool) → ℝ) : ℝ :=
  ∑ x, F x * F (update x i (!x i))

/-- Energy `E_i = ∑ₓ (Dᵢ F)(x)²`, the unnormalised influence of coordinate `i`. -/
private noncomputable def energy (i : ι) (F : (ι → Bool) → ℝ) : ℝ := ∑ x, derivative i F x ^ 2

/-- Mass `∑ₓ F(x)²`. -/
private noncomputable def mass (F : (ι → Bool) → ℝ) : ℝ := ∑ x, F x ^ 2

private theorem energy_eq (i : ι) (F : (ι → Bool) → ℝ) :
    energy i F = (1 / 4) * ∑ x, (F x - F (update x i (!x i))) ^ 2 := by
  unfold energy
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [derivative_eq]
  linear_combination ((F x - F (update x i (!x i))) ^ 2 / 4) * signVal_mul_self (x i)

private theorem energy_nonneg (i : ι) (F : (ι → Bool) → ℝ) : 0 ≤ energy i F := by
  unfold energy
  positivity

private theorem mass_nonneg (F : (ι → Bool) → ℝ) : 0 ≤ mass F := by
  unfold mass
  positivity

private theorem overlap_eq (i : ι) (F : (ι → Bool) → ℝ) :
    overlap i F = mass F - 2 * energy i F := by
  rw [energy_eq]
  unfold overlap mass
  have h := sum_update_not i (fun x => F x ^ 2)
  have : ∑ x, (F x - F (update x i (!x i))) ^ 2
      = ∑ x, F x ^ 2 + ∑ x, F (update x i (!x i)) ^ 2 - 2 * ∑ x, F x * F (update x i (!x i)) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [this, h]
  ring

private theorem overlap_le_mass (i : ι) (F : (ι → Bool) → ℝ) : overlap i F ≤ mass F := by
  rw [overlap_eq]
  linarith [energy_nonneg i F]

/-- Identity (8) of [WangZhang2026]: `∑ₓ L(x) F(x) · xᵢ F(x^i) = aᵢ Cᵢ`. -/
private theorem sum_affineForm_mul (b : ℝ) (a : ι → ℝ) (F : (ι → Bool) → ℝ) (i : ι) :
    ∑ x, affineForm b a x * F x * (signVal (x i) * F (update x i (!x i))) = a i * overlap i F := by
  set S := ∑ x, affineForm b a x * F x * (signVal (x i) * F (update x i (!x i)))
  have h1 : S = ∑ x, affineForm b a (update x i (!x i)) * F (update x i (!x i)) *
      (signVal (update x i (!x i) i) * F x) := by
    simp only [S]
    rw [← sum_update_not i]
    simp only [update_not_update_not]
  have h2 : 2 * S = 2 * (a i * overlap i F) := by
    rw [two_mul S]
    nth_rewrite 2 [h1]
    unfold overlap
    rw [← sum_add_distrib, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [affineForm_update_not, update_self, signVal_not]
    linear_combination (2 * a i * F x * F (update x i (!x i))) * signVal_mul_self (x i)
  linarith

/-- Off-diagonal vanishing: `∑ₓ xᵢ xⱼ F(x) F(x^j) = 0` for `i ≠ j`. -/
private theorem sum_sign_sign_update_not {i j : ι} (hij : i ≠ j) (F : (ι → Bool) → ℝ) :
    ∑ x, signVal (x i) * signVal (x j) * (F x * F (update x j (!x j))) = 0 := by
  set S := ∑ x, signVal (x i) * signVal (x j) * (F x * F (update x j (!x j)))
  have h1 : S = ∑ x, signVal (update x j (!x j) i) * signVal (update x j (!x j) j) *
      (F (update x j (!x j)) * F x) := by
    simp only [S]
    rw [← sum_update_not j]
    simp only [update_not_update_not]
  have : S = -S := by
    conv_lhs => rw [h1]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [update_of_ne hij, update_self, signVal_not]
    ring
  linarith

/-- The pair identity behind `[A, A*] = ∑ uᵢ² Rᵢ` in the proof of Lemma 2.1. -/
private theorem sum_pair (i j : ι) (F : (ι → Bool) → ℝ) :
    ∑ x, (signVal (x i) * coordExpect i F x * (signVal (x j) * coordExpect j F x) -
        derivative i F x * derivative j F x)
      = if i = j then overlap i F else 0 := by
  split_ifs with h
  · subst h
    unfold overlap
    refine sum_congr rfl fun x _ => ?_
    rw [coordExpect_eq, derivative_eq]
    linear_combination ((F x + F (update x i (!x i))) ^ 2 / 4 -
      (F x - F (update x i (!x i))) ^ 2 / 4) * signVal_mul_self (x i)
  · have e : ∀ x, signVal (x i) * coordExpect i F x * (signVal (x j) * coordExpect j F x)
        - derivative i F x * derivative j F x
        = (1 / 2) * (signVal (x i) * signVal (x j) * (F x * F (update x j (!x j))))
          + (1 / 2) * (signVal (x j) * signVal (x i) * (F x * F (update x i (!x i)))) := by
      intro x
      simp only [coordExpect_eq, derivative_eq]
      ring
    simp_rw [e]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sign_sign_update_not h,
      sum_sign_sign_update_not (Ne.symm h)]
    simp

private theorem sum_sq_sum (J : Finset ι) (v : ι → (ι → Bool) → ℝ) :
    ∑ x, (∑ i ∈ J, v i x) ^ 2 = ∑ i ∈ J, ∑ j ∈ J, ∑ x, v i x * v j x := by
  simp_rw [sq, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]

/-- **Lemma 2.1 of [WangZhang2026]** (§2.1, p. 3), unnormalised, with indicator weights on the
coordinates of `J`: `∑_{i∈J} aᵢ² Cᵢ² ≤ (∑ₓ L(x)² F(x)²) (4 ∑_{i∈J} Eᵢ + 2 ∑ₓ F(x)²)`. -/
private theorem commutator_ineq (b : ℝ) (a : ι → ℝ) (F : (ι → Bool) → ℝ) (J : Finset ι) :
    ∑ i ∈ J, a i ^ 2 * overlap i F ^ 2
      ≤ (∑ x, affineForm b a x ^ 2 * F x ^ 2) * (4 * ∑ i ∈ J, energy i F + 2 * mass F) := by
  set u : ι → ℝ := fun i => a i * overlap i F with hu
  set Q := ∑ i ∈ J, a i ^ 2 * overlap i F ^ 2 with hQ
  have hQu : Q = ∑ i ∈ J, u i ^ 2 := sum_congr rfl fun i _ => by simp only [hu, mul_pow]
  set T := ∑ x, affineForm b a x ^ 2 * F x ^ 2
  set Etot := ∑ i ∈ J, energy i F
  have hE : 0 ≤ Etot := sum_nonneg fun i _ => energy_nonneg i F
  have hZ := mass_nonneg F
  have hT : 0 ≤ T := sum_nonneg fun x _ => by positivity
  have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => by positivity
  -- `D`, `A` and `A*` of the source
  set D : (ι → Bool) → ℝ := fun x => ∑ i ∈ J, u i * (signVal (x i) * F (update x i (!x i)))
  set A : (ι → Bool) → ℝ := fun x => ∑ i ∈ J, u i * derivative i F x
  set As : (ι → Bool) → ℝ := fun x => ∑ i ∈ J, u i * (signVal (x i) * coordExpect i F x)
  have hD : ∀ x, D x = As x - A x := by
    intro x
    simp only [D, A, As]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [coordExpect_eq, derivative_eq]
    ring
  -- identity (8)
  have h8 : ∑ x, affineForm b a x * F x * D x = Q := by
    simp only [D, mul_sum]
    rw [sum_comm, hQu]
    refine sum_congr rfl fun i _ => ?_
    calc ∑ x, affineForm b a x * F x * (u i * (signVal (x i) * F (update x i (!x i))))
        = u i * ∑ x, affineForm b a x * F x * (signVal (x i) * F (update x i (!x i))) := by
          rw [mul_sum]
          exact sum_congr rfl fun x _ => by ring
      _ = u i ^ 2 := by rw [sum_affineForm_mul, hu, sq]
  -- Cauchy–Schwarz
  have hCS : Q ^ 2 ≤ T * ∑ x, D x ^ 2 := by
    rw [← h8]
    simpa only [mul_pow, T] using sum_mul_sq_le_sq_mul_sq univ (fun x => affineForm b a x * F x) D
  -- `‖A‖² ≤ Q · Etot`
  have hA : ∑ x, A x ^ 2 ≤ Q * Etot := by
    calc ∑ x, A x ^ 2 ≤ ∑ x, (∑ i ∈ J, u i ^ 2) * ∑ i ∈ J, derivative i F x ^ 2 :=
          sum_le_sum fun x _ => sum_mul_sq_le_sq_mul_sq J u (fun i => derivative i F x)
      _ = Q * Etot := by
          rw [← mul_sum, sum_comm, hQu]
          rfl
  -- `‖A*‖² = ‖A‖² + ∑ uᵢ² Cᵢ`
  have hAs : ∑ x, As x ^ 2 = ∑ x, A x ^ 2 + ∑ i ∈ J, u i ^ 2 * overlap i F := by
    simp only [As, A]
    rw [sum_sq_sum, sum_sq_sum, ← sub_eq_iff_eq_add', ← sum_sub_distrib]
    calc ∑ i ∈ J, (∑ j ∈ J, ∑ x, u i * (signVal (x i) * coordExpect i F x) *
            (u j * (signVal (x j) * coordExpect j F x))
          - ∑ j ∈ J, ∑ x, u i * derivative i F x * (u j * derivative j F x))
        = ∑ i ∈ J, ∑ j ∈ J, u i * u j * (if i = j then overlap i F else 0) := by
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun j _ => ?_
          rw [← sum_pair i j F, ← sum_sub_distrib, mul_sum]
          exact sum_congr rfl fun x _ => by ring
      _ = ∑ i ∈ J, u i ^ 2 * overlap i F := by
          refine sum_congr rfl fun i hi => ?_
          simp only [mul_ite, mul_zero]
          rw [sum_ite_eq J i]
          simp only [hi, ↓reduceIte]
          ring
  have hCZ : ∑ i ∈ J, u i ^ 2 * overlap i F ≤ Q * mass F := by
    rw [hQu, sum_mul]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (overlap_le_mass i F) (sq_nonneg _)
  have hDsq : ∑ x, D x ^ 2 ≤ Q * (4 * Etot + 2 * mass F) := by
    have : ∑ x, D x ^ 2 ≤ 2 * ∑ x, As x ^ 2 + 2 * ∑ x, A x ^ 2 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_le_sum fun x _ => by
        rw [hD]
        nlinarith [sq_nonneg (As x + A x)]
    nlinarith [hA, hAs, hCZ]
  -- conclude
  rcases hQ0.eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · have : Q ^ 2 ≤ T * (Q * (4 * Etot + 2 * mass F)) :=
      hCS.trans (mul_le_mul_of_nonneg_left hDsq hT)
    nlinarith

/-! ### Degree bound for the energies -/

/-- Energies sum to at most degree times mass (from `totalInfluence_le_mul_expect_sq_of_degree`). -/
private theorem sum_energy_le_of_mem_lowDegree (g : (ι → Bool) → ℝ) {d : ℕ}
    (hg : g ∈ lowDegree ℝ ι d) : ∑ i, energy i g ≤ d * mass g := by
  have h := totalInfluence_le_mul_expect_sq_of_degree g hg
  unfold totalInfluence influence at h
  simp only [Finset.expect_eq_sum_div_card] at h
  rw [← Finset.sum_div] at h
  have hc : (0 : ℝ) < (#(univ : Finset (ι → Bool)) : ℝ) := mod_cast card_pos.mpr univ_nonempty
  unfold mass energy
  rw [div_le_iff₀ hc, mul_div_assoc', div_mul_cancel₀ _ hc.ne'] at h
  exact h

private theorem energy_abs_le (i : ι) (g : (ι → Bool) → ℝ) :
    energy i (fun x => |g x|) ≤ energy i g := by
  rw [energy_eq, energy_eq]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (by norm_num)
  exact sq_le_sq.mpr (by simpa using abs_abs_sub_abs_le_abs_sub (g x) (g (update x i (!x i))))

private theorem mass_abs (g : (ι → Bool) → ℝ) : mass (fun x => |g x|) = mass g := by
  unfold mass
  simp

omit [DecidableEq ι] in
private theorem affineForm_mem_lowDegree (b : ℝ) (a : ι → ℝ) :
    affineForm b a ∈ lowDegree ℝ ι 1 := by
  have h : affineForm b a = (fun _ => b) + ∑ k, a k • chi ℝ {k} := by
    funext x
    simp only [affineForm, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      chi_singleton]
  rw [h]
  exact Submodule.add_mem _ (const_mem_lowDegree 1 b) (sum_mem_lowDegree _ fun k _ =>
    Submodule.smul_mem _ _ (by simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) {k}))

omit [Fintype ι] [DecidableEq ι] in
/-- A product `∏_{j∈t} f_j^{s_j}` of functions of degree at most one has degree at most
`∑_{j∈t} s_j`. -/
private theorem prod_pow_mem_lowDegree {α : Type*} (t : Finset α) (f : α → (ι → Bool) → ℝ)
    (s : α → ℕ) (hf : ∀ j ∈ t, f j ∈ lowDegree ℝ ι 1) :
    ∏ j ∈ t, f j ^ s j ∈ lowDegree ℝ ι (∑ j ∈ t, s j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using one_mem_lowDegree (R := ℝ) (ι := ι) 0
  | insert j t hj ih =>
    rw [prod_insert hj, sum_insert hj]
    have h1 := pow_mem_lowDegree (hf j (mem_insert_self j t)) (s j)
    rw [mul_one] at h1
    exact mul_mem_lowDegree h1 (ih fun k hk => hf k (mem_insert_of_mem hk))

end Commutator

/-! ### Lemma 2.3: geometric averaging over states -/

section Averaging

variable {m : ℕ}

/-- The box `{0, …, k}^m` of states. -/
private def stateBox (m k : ℕ) : Finset (Fin m → ℕ) := Fintype.piFinset fun _ => range (k + 1)

/-- Geometric weight `p(b) = 2 · 3^b / (3^(k+1) - 1)` of a level `b ≤ k`. -/
private noncomputable def levelWeight (k b : ℕ) : ℝ := 2 * 3 ^ b / (3 ^ (k + 1) - 1)

/-- Product weight `∏_j p(s_j)` of a state. -/
private noncomputable def stateWeight (k : ℕ) (s : Fin m → ℕ) : ℝ := ∏ j, levelWeight k (s j)

private theorem levelWeight_den_pos (k : ℕ) : (0 : ℝ) < 3 ^ (k + 1) - 1 := by
  have : (1 : ℝ) < 3 ^ (k + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)
  linarith

private theorem levelWeight_nonneg (k b : ℕ) : 0 ≤ levelWeight k b := by
  unfold levelWeight
  have := levelWeight_den_pos k
  positivity

private theorem stateWeight_nonneg (k : ℕ) (s : Fin m → ℕ) : 0 ≤ stateWeight k s :=
  prod_nonneg fun j _ => levelWeight_nonneg k (s j)

private theorem sum_levelWeight (k : ℕ) : ∑ b ∈ range (k + 1), levelWeight k b = 1 := by
  unfold levelWeight
  rw [← Finset.sum_div, ← mul_sum, geom_sum_eq (by norm_num : (3 : ℝ) ≠ 1)]
  have := levelWeight_den_pos k
  field_simp
  ring

private theorem levelWeight_succ (k b : ℕ) : levelWeight k (b + 1) = 3 * levelWeight k b := by
  unfold levelWeight
  ring

private theorem mem_stateBox {k : ℕ} {s : Fin m → ℕ} : s ∈ stateBox m k ↔ ∀ l, s l ≤ k := by
  simp only [stateBox, Fintype.mem_piFinset, mem_range]
  exact forall_congr' fun l => Nat.lt_add_one_iff

private theorem sum_stateWeight (k : ℕ) : ∑ s ∈ stateBox m k, stateWeight k s = 1 := by
  unfold stateBox stateWeight
  rw [sum_prod_piFinset]
  simp [sum_levelWeight]

private theorem sum_stateWeight_filter_eq_zero (k : ℕ) (j : Fin m) :
    ∑ s ∈ (stateBox m k).filter (fun s => s j = 0), stateWeight k s = levelWeight k 0 := by
  have hset : (stateBox m k).filter (fun s => s j = 0)
      = Fintype.piFinset (fun l => if l = j then ({0} : Finset ℕ) else range (k + 1)) := by
    ext s
    simp only [mem_filter, stateBox, Fintype.mem_piFinset, mem_range]
    constructor
    · rintro ⟨h1, h2⟩ l
      split_ifs with h
      · subst h
        simp [h2]
      · simpa using h1 l
    · intro h
      refine ⟨fun l => ?_, ?_⟩
      · have := h l
        split_ifs at this with hl
        · simp only [mem_singleton] at this
          omega
        · simpa using this
      · simpa using h j
  rw [hset]
  unfold stateWeight
  rw [← prod_univ_sum]
  have : ∀ l, ∑ b ∈ (if l = j then ({0} : Finset ℕ) else range (k + 1)), levelWeight k b
      = if l = j then levelWeight k 0 else 1 := by
    intro l
    split_ifs <;> simp [sum_levelWeight]
  simp_rw [this]
  rw [prod_ite_eq' univ j]
  simp

private theorem stateWeight_eq (k : ℕ) (s : Fin m → ℕ) (j : Fin m) :
    stateWeight k s = levelWeight k (s j) * ∏ l ∈ univ.erase j, levelWeight k (s l) :=
  (mul_prod_erase univ (fun l => levelWeight k (s l)) (mem_univ j)).symm

private theorem stateWeight_update (k : ℕ) (s : Fin m → ℕ) (j : Fin m) (v : ℕ) :
    stateWeight k (Function.update s j v) =
      levelWeight k v * ∏ l ∈ univ.erase j, levelWeight k (s l) := by
  rw [stateWeight_eq k _ j, Function.update_self]
  congr 1
  exact prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]

/-- Raising coordinate `j` by one. -/
private def raise (s : Fin m → ℕ) (j : Fin m) : Fin m → ℕ := Function.update s j (s j + 1)

/-- **Lemma 2.3 of [WangZhang2026]** (§2.3, p. 6) for base `a = 3` and one coordinate `j`: for
`0 ≤ φ ≤ 1`, `E_s φ(s + δ_j) ≥ (E_s φ(s) - p(0)) / 3`, with `E_s` the average over the box with
the product weights. -/
private theorem shift_ge (k : ℕ) (j : Fin m) (φ : (Fin m → ℕ) → ℝ) (h0 : ∀ s, 0 ≤ φ s)
    (h1 : ∀ s, φ s ≤ 1) :
    (∑ s ∈ stateBox m k, stateWeight k s * φ s - levelWeight k 0) / 3 ≤
      ∑ s ∈ stateBox m k, stateWeight k s * φ (raise s j) := by
  classical
  -- drop the top layer
  have hdrop : ∑ s ∈ (stateBox m k).filter (fun s => s j < k), stateWeight k s * φ (raise s j)
      ≤ ∑ s ∈ stateBox m k, stateWeight k s * φ (raise s j) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun s _ _ => mul_nonneg (stateWeight_nonneg k s) (h0 _))
  -- shift bijection
  have hbij : ∑ s ∈ (stateBox m k).filter (fun s => s j < k), stateWeight k s * φ (raise s j)
      = ∑ s ∈ (stateBox m k).filter (fun s => 0 < s j), (stateWeight k s / 3) * φ s := by
    refine sum_nbij' (fun s => raise s j) (fun s => Function.update s j (s j - 1)) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      simp only [mem_filter, mem_stateBox, raise] at hs ⊢
      refine ⟨fun l => ?_, by simp⟩
      by_cases hl : l = j
      · subst hl
        simp only [update_self, Order.add_one_le_iff]
        omega
      · rw [Function.update_of_ne hl]
        exact hs.1 l
    · intro s hs
      simp only [mem_filter, mem_stateBox] at hs ⊢
      refine ⟨fun l => ?_, ?_⟩
      · by_cases hl : l = j
        · subst hl
          simp only [update_self, tsub_le_iff_right]
          have := hs.1 l
          omega
        · rw [Function.update_of_ne hl]
          exact hs.1 l
      · have := hs.1 j
        have := hs.2
        simp only [update_self, gt_iff_lt]
        omega
    · intro s _
      simp [raise]
    · intro s hs
      simp only [mem_filter] at hs
      simp [raise, Nat.sub_add_cancel hs.2]
    · intro s hs
      congr 1
      simp only [raise]
      rw [stateWeight_update, stateWeight_eq k _ j, levelWeight_succ]
      ring
  -- split off the face s_j = 0
  have hsplit : ∑ s ∈ stateBox m k, stateWeight k s * φ s
      = ∑ s ∈ (stateBox m k).filter (fun s => 0 < s j), stateWeight k s * φ s
        + ∑ s ∈ (stateBox m k).filter (fun s => s j = 0), stateWeight k s * φ s := by
    rw [← sum_filter_add_sum_filter_not (stateBox m k) (fun s => 0 < s j)]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext s
    simp [Nat.pos_iff_ne_zero]
  have hface :
      ∑ s ∈ (stateBox m k).filter (fun s => s j = 0), stateWeight k s * φ s ≤ levelWeight k 0 := by
    rw [← sum_stateWeight_filter_eq_zero k j]
    exact sum_le_sum fun s _ => mul_le_of_le_one_right (stateWeight_nonneg k s) (h1 s)
  have hdiv : ∑ s ∈ (stateBox m k).filter (fun s => 0 < s j), (stateWeight k s / 3) * φ s
      = (∑ s ∈ (stateBox m k).filter (fun s => 0 < s j), stateWeight k s * φ s) / 3 := by
    rw [Finset.sum_div]
    exact sum_congr rfl fun s _ => by ring
  linarith

end Averaging

/-! ### Lemma 2.2: comparison after raising one exponent -/

section Comparison

variable {n m : ℕ} (b : Fin m → ℝ) (a : Fin m → Fin n → ℝ)

/-- No form vanishes on a vertex of the cube. -/
private def NonVanishing : Prop := ∀ j x, affineForm (b j) (a j) x ≠ 0

private theorem cut_facts {j : Fin m} {x : Fin n → Bool} {i : Fin n}
    (h : affineForm (b j) (a j) x * affineForm (b j) (a j) (update x i (!x i)) < 0) :
    a j i ≠ 0 ∧
      |affineForm (b j) (a j) x * affineForm (b j) (a j) (update x i (!x i))| ≤ a j i ^ 2 := by
  have hf : affineForm (b j) (a j) (update x i (!x i)) =
      affineForm (b j) (a j) x - 2 * a j i * signVal (x i) := affineForm_update_not _ _ _ _
  have hs := signVal_mul_self (x i)
  set c := affineForm (b j) (a j) x - a j i * signVal (x i)
  have hprod : affineForm (b j) (a j) x * affineForm (b j) (a j) (update x i (!x i)) =
      c ^ 2 - a j i ^ 2 := by
    rw [hf]
    simp only [c]
    linear_combination (-(a j i) ^ 2) * hs
  rw [hprod] at h ⊢
  refine ⟨fun h0 => ?_, ?_⟩
  · rw [h0] at h
    nlinarith [sq_nonneg c]
  rw [abs_of_neg h]
  nlinarith [sq_nonneg c]

/-- The rows `j` whose form reads coordinate `i` (`a j i ≠ 0`). -/
private noncomputable def rowsReading (i : Fin n) : Finset (Fin m) :=
  univ.filter fun j => a j i ≠ 0

/-- The normalised product `|L_j(x) L_j(x^i)| / a_{ji}²` on the edge `{x, x^i}`. -/
private noncomputable def edgeRatio (j : Fin m) (i : Fin n) (x : Fin n → Bool) : ℝ :=
  |affineForm (b j) (a j) x * affineForm (b j) (a j) (update x i (!x i))| / a j i ^ 2

variable {b a}

private theorem rowsReading_nonempty (hS : Slices b a) (i : Fin n) :
    (rowsReading a i).Nonempty := by
  obtain ⟨j, hj⟩ := hS (fun _ => false) i
  exact ⟨j, by simp [rowsReading, (cut_facts b a hj).1]⟩

/-- The row that the edge `{x, x^i}` is assigned to: one minimising `edgeRatio` among the rows
reading `i`. -/
private noncomputable def assignedRow (hS : Slices b a) (i : Fin n) (x : Fin n → Bool) : Fin m :=
  Classical.choose (exists_min_image (rowsReading a i) (fun j => edgeRatio b a j i x)
    (rowsReading_nonempty hS i))

private theorem assignedRow_mem (hS : Slices b a) (i : Fin n) (x : Fin n → Bool) :
    assignedRow hS i x ∈ rowsReading a i :=
  (Classical.choose_spec (exists_min_image (rowsReading a i) (fun j => edgeRatio b a j i x)
    (rowsReading_nonempty hS i))).1

private theorem assignedRow_min (hS : Slices b a) (i : Fin n) (x : Fin n → Bool) {j : Fin m}
    (hj : j ∈ rowsReading a i) :
    edgeRatio b a (assignedRow hS i x) i x ≤ edgeRatio b a j i x :=
  (Classical.choose_spec (exists_min_image (rowsReading a i) (fun j => edgeRatio b a j i x)
    (rowsReading_nonempty hS i))).2 j hj

private theorem a_ne_of_mem {i : Fin n} {j : Fin m} (hj : j ∈ rowsReading a i) : a j i ≠ 0 := by
  simpa [rowsReading] using hj

private theorem edgeRatio_assignedRow_le_one (hS : Slices b a) (i : Fin n) (x : Fin n → Bool) :
    edgeRatio b a (assignedRow hS i x) i x ≤ 1 := by
  obtain ⟨j, hj⟩ := hS x i
  obtain ⟨ha, hle⟩ := cut_facts b a hj
  have hjI : j ∈ rowsReading a i := by simp [rowsReading, ha]
  refine (assignedRow_min hS i x hjI).trans ?_
  unfold edgeRatio
  rw [div_le_one (by positivity)]
  exact hle

private theorem abs_mul_eq_edgeRatio {i : Fin n} {j : Fin m} (hj : j ∈ rowsReading a i)
    (x : Fin n → Bool) :
    |affineForm (b j) (a j) x * affineForm (b j) (a j) (update x i (!x i))| =
      a j i ^ 2 * edgeRatio b a j i x := by
  unfold edgeRatio
  have : a j i ^ 2 ≠ 0 := pow_ne_zero 2 (a_ne_of_mem hj)
  rw [mul_div_cancel₀ _ this]

/-! ### States -/

variable (b a) in
/-- The function `F_s = ∏_j |L_j|^{s_j}` of a state `s`. -/
private noncomputable def statePower (s : Fin m → ℕ) (x : Fin n → Bool) : ℝ :=
  ∏ j, |affineForm (b j) (a j) x| ^ s j

private theorem statePower_nonneg (s : Fin m → ℕ) (x : Fin n → Bool) : 0 ≤ statePower b a s x :=
  prod_nonneg fun _ _ => by positivity

private theorem statePower_pos (hN : NonVanishing b a) (s : Fin m → ℕ) (x : Fin n → Bool) :
    0 < statePower b a s x :=
  prod_pos fun j _ => pow_pos (abs_pos.mpr (hN j x)) _

private theorem mass_statePower_pos (hN : NonVanishing b a) (s : Fin m → ℕ) :
    0 < mass (statePower b a s) := by
  unfold mass
  exact sum_pos (fun x _ => pow_pos (statePower_pos hN s x) 2) univ_nonempty

private theorem statePower_raise (s : Fin m → ℕ) (j : Fin m) (x : Fin n → Bool) :
    statePower b a (raise s j) x = statePower b a s x * |affineForm (b j) (a j) x| := by
  unfold statePower raise
  rw [← mul_prod_erase univ _ (mem_univ j), ← mul_prod_erase univ _ (mem_univ j),
    Function.update_self, pow_succ]
  have : ∏ l ∈ univ.erase j, |affineForm (b l) (a l) x| ^ Function.update s j (s j + 1) l
      = ∏ l ∈ univ.erase j, |affineForm (b l) (a l) x| ^ s l :=
    prod_congr rfl fun l hl => by rw [Function.update_of_ne (ne_of_mem_erase hl)]
  rw [this]
  ring

private theorem mass_statePower_raise (s : Fin m → ℕ) (j : Fin m) :
    mass (statePower b a (raise s j)) =
      ∑ x, affineForm (b j) (a j) x ^ 2 * statePower b a s x ^ 2 := by
  unfold mass
  refine sum_congr rfl fun x _ => ?_
  rw [statePower_raise, mul_pow, sq_abs]
  ring

private theorem sum_energy_statePower_le (s : Fin m → ℕ) :
    ∑ i, energy i (statePower b a s) ≤ (∑ j, s j : ℕ) * mass (statePower b a s) := by
  set P : (Fin n → Bool) → ℝ := ∏ j, (affineForm (b j) (a j)) ^ s j
  have hP : P ∈ lowDegree ℝ (Fin n) (∑ j, s j) :=
    prod_pow_mem_lowDegree univ _ s fun j _ => affineForm_mem_lowDegree (b j) (a j)
  have hF : statePower b a s = fun x => |P x| := by
    funext x
    simp only [statePower, P, Finset.prod_apply, Pi.pow_apply, abs_prod, abs_pow]
  have h := sum_energy_le_of_mem_lowDegree P hP
  rw [hF, mass_abs]
  exact (sum_le_sum fun i _ => energy_abs_le i P).trans h

/-! ### Assignment of edges and the quantity `U_i(s)` -/

/-- `f_{ji}(s)`: normalised overlap carried by the edges in direction `i` assigned to row `j`. -/
private noncomputable def assignedOverlap (hS : Slices b a) (j : Fin m) (i : Fin n)
    (s : Fin m → ℕ) : ℝ :=
  (∑ x, if assignedRow hS i x = j then
      statePower b a s x * statePower b a s (update x i (!x i)) else 0) / mass (statePower b a s)

/-- The quantity `U_i(s)` of the source, written edge by edge. -/
private noncomputable def raisedOverlap (hS : Slices b a) (i : Fin n) (s : Fin m → ℕ) : ℝ :=
  ∑ x, statePower b a s x * statePower b a s (update x i (!x i)) *
    |affineForm (b (assignedRow hS i x)) (a (assignedRow hS i x)) x *
      affineForm (b (assignedRow hS i x)) (a (assignedRow hS i x)) (update x i (!x i))| /
    mass (statePower b a (raise s (assignedRow hS i x)))

private theorem sum_assignedOverlap (hS : Slices b a) (i : Fin n) (s : Fin m → ℕ) :
    ∑ j, assignedOverlap hS j i s = overlap i (statePower b a s) / mass (statePower b a s) := by
  unfold assignedOverlap overlap
  rw [← Finset.sum_div, sum_comm]
  congr 1
  exact sum_congr rfl fun x _ => by simp

private theorem sum_assignedOverlap_raise (hS : Slices b a) (i : Fin n) (s : Fin m → ℕ) :
    ∑ j, assignedOverlap hS j i (raise s j) = raisedOverlap hS i s := by
  unfold assignedOverlap raisedOverlap
  simp_rw [Finset.sum_div]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (assignedRow hS i x)]
  · simp only [ite_true, statePower_raise, abs_mul]
    ring
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem overlap_nonneg (s : Fin m → ℕ) (i : Fin n) : 0 ≤ overlap i (statePower b a s) :=
  sum_nonneg fun x _ => mul_nonneg (statePower_nonneg s x) (statePower_nonneg s _)

private theorem assignedOverlap_nonneg (hS : Slices b a) (hN : NonVanishing b a) (j : Fin m)
    (i : Fin n) (s : Fin m → ℕ) : 0 ≤ assignedOverlap hS j i s :=
  div_nonneg (sum_nonneg fun x _ => by
    split_ifs
    · exact mul_nonneg (statePower_nonneg s x) (statePower_nonneg s _)
    · exact le_rfl) (mass_statePower_pos hN s).le

private theorem assignedOverlap_le_one (hS : Slices b a) (hN : NonVanishing b a) (j : Fin m)
    (i : Fin n) (s : Fin m → ℕ) : assignedOverlap hS j i s ≤ 1 := by
  unfold assignedOverlap
  rw [div_le_one (mass_statePower_pos hN s)]
  refine le_trans ?_ (overlap_le_mass i (statePower b a s))
  unfold overlap
  exact sum_le_sum fun x _ => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (statePower_nonneg s x) (statePower_nonneg s _)

/-! ### Lemma 2.2 -/

/-- A row `j₀` reading `i` that maximises `a_{ji}² / ∑ F_{s+δ_j}²` (minimises `μ_j`). -/
private noncomputable def bestRow (hS : Slices b a) (i : Fin n) (s : Fin m → ℕ) : Fin m :=
  Classical.choose (exists_max_image (rowsReading a i)
    (fun j => a j i ^ 2 / mass (statePower b a (raise s j))) (rowsReading_nonempty hS i))

private theorem bestRow_mem (hS : Slices b a) (i : Fin n) (s : Fin m → ℕ) :
    bestRow hS i s ∈ rowsReading a i :=
  (Classical.choose_spec (exists_max_image (rowsReading a i)
    (fun j => a j i ^ 2 / mass (statePower b a (raise s j))) (rowsReading_nonempty hS i))).1

private theorem bestRow_max (hS : Slices b a) (i : Fin n) (s : Fin m → ℕ) {j : Fin m}
    (hj : j ∈ rowsReading a i) :
    a j i ^ 2 / mass (statePower b a (raise s j)) ≤
      a (bestRow hS i s) i ^ 2 / mass (statePower b a (raise s (bestRow hS i s))) :=
  (Classical.choose_spec (exists_max_image (rowsReading a i)
    (fun j => a j i ^ 2 / mass (statePower b a (raise s j))) (rowsReading_nonempty hS i))).2 j hj

private theorem raisedOverlap_term_eq (hS : Slices b a) (i : Fin n) (s : Fin m → ℕ)
    (x : Fin n → Bool) :
    statePower b a s x * statePower b a s (update x i (!x i)) *
        |affineForm (b (assignedRow hS i x)) (a (assignedRow hS i x)) x *
          affineForm (b (assignedRow hS i x)) (a (assignedRow hS i x)) (update x i (!x i))| /
        mass (statePower b a (raise s (assignedRow hS i x))) =
      statePower b a s x * statePower b a s (update x i (!x i)) *
          edgeRatio b a (assignedRow hS i x) i x *
        (a (assignedRow hS i x) i ^ 2 / mass (statePower b a (raise s (assignedRow hS i x)))) := by
  rw [abs_mul_eq_edgeRatio (assignedRow_mem hS i x)]
  ring

private theorem raisedOverlap_le_one (hS : Slices b a) (hN : NonVanishing b a) (i : Fin n)
    (s : Fin m → ℕ) : raisedOverlap hS i s ≤ 1 := by
  set j0 := bestRow hS i s
  have hj0 : j0 ∈ rowsReading a i := bestRow_mem hS i s
  have hZ0 := mass_statePower_pos hN (raise s j0)
  calc raisedOverlap hS i s
      ≤ ∑ x, statePower b a s x * statePower b a s (update x i (!x i)) * edgeRatio b a j0 i x *
          (a j0 i ^ 2 / mass (statePower b a (raise s j0))) := by
        unfold raisedOverlap
        refine sum_le_sum fun x _ => ?_
        rw [raisedOverlap_term_eq]
        have hF := mul_nonneg (statePower_nonneg (b := b) (a := a) s x)
          (statePower_nonneg (b := b) (a := a) s (update x i (!x i)))
        have hr0 : 0 ≤ edgeRatio b a (assignedRow hS i x) i x :=
          div_nonneg (abs_nonneg _) (sq_nonneg _)
        have hq0 : 0 ≤ a (assignedRow hS i x) i ^ 2 /
            mass (statePower b a (raise s (assignedRow hS i x))) :=
          div_nonneg (sq_nonneg _) (mass_statePower_pos hN _).le
        have h1 := assignedRow_min hS i x hj0
        have h2 := bestRow_max hS i s (assignedRow_mem hS i x)
        calc statePower b a s x * statePower b a s (update x i (!x i)) *
                edgeRatio b a (assignedRow hS i x) i x *
              (a (assignedRow hS i x) i ^ 2 / mass (statePower b a (raise s (assignedRow hS i x))))
            ≤ statePower b a s x * statePower b a s (update x i (!x i)) * edgeRatio b a j0 i x *
              (a (assignedRow hS i x) i ^ 2 /
                mass (statePower b a (raise s (assignedRow hS i x)))) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hF) hq0
          _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg hF (hr0.trans h1))
    _ = overlap i (statePower b a (raise s j0)) / mass (statePower b a (raise s j0)) := by
        unfold overlap
        rw [Finset.sum_div]
        refine sum_congr rfl fun x _ => ?_
        have hm := abs_mul_eq_edgeRatio (b := b) hj0 x
        rw [abs_mul] at hm
        rw [statePower_raise, statePower_raise]
        linear_combination (-(statePower b a s x * statePower b a s (update x i (!x i)) /
          mass (statePower b a (raise s j0)))) * hm
    _ ≤ 1 := by
        rw [div_le_one hZ0]
        exact overlap_le_mass _ _

private theorem raisedOverlap_le_overlap (hS : Slices b a) (hN : NonVanishing b a) (i : Fin n)
    (s : Fin m → ℕ) :
    raisedOverlap hS i s ≤ overlap i (statePower b a s) *
      (a (bestRow hS i s) i ^ 2 / mass (statePower b a (raise s (bestRow hS i s)))) := by
  unfold raisedOverlap overlap
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [raisedOverlap_term_eq]
  have hF := mul_nonneg (statePower_nonneg (b := b) (a := a) s x)
    (statePower_nonneg (b := b) (a := a) s (update x i (!x i)))
  have hr1 := edgeRatio_assignedRow_le_one hS i x
  have hq0 :
      0 ≤ a (assignedRow hS i x) i ^ 2 / mass (statePower b a (raise s (assignedRow hS i x))) :=
    div_nonneg (sq_nonneg _) (mass_statePower_pos hN _).le
  have h2 := bestRow_max hS i s (assignedRow_mem hS i x)
  calc statePower b a s x * statePower b a s (update x i (!x i)) *
          edgeRatio b a (assignedRow hS i x) i x *
        (a (assignedRow hS i x) i ^ 2 / mass (statePower b a (raise s (assignedRow hS i x))))
      ≤ statePower b a s x * statePower b a s (update x i (!x i)) * 1 *
        (a (assignedRow hS i x) i ^ 2 / mass (statePower b a (raise s (assignedRow hS i x)))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr1 hF) hq0
    _ ≤ statePower b a s x * statePower b a s (update x i (!x i)) * 1 *
        (a (bestRow hS i s) i ^ 2 / mass (statePower b a (raise s (bestRow hS i s)))) :=
        mul_le_mul_of_nonneg_left h2 (by simpa using hF)
    _ = _ := by ring

/-- **Lemma 2.2 of [WangZhang2026]** (§2.2, p. 5), summed over all coordinates:
`∑_i U_i(s) ≤ 6 |s| + 2 m` for forms that vanish on no vertex. -/
private theorem sum_raisedOverlap_le (hS : Slices b a) (hN : NonVanishing b a) (s : Fin m → ℕ) :
    ∑ i, raisedOverlap hS i s ≤ 6 * ((∑ j, s j : ℕ) : ℝ) + 2 * m := by
  set Z0 := mass (statePower b a s)
  have hZ0 : 0 < Z0 := mass_statePower_pos hN s
  set C : Fin n → ℝ := fun i => overlap i (statePower b a s)
  set E : Fin n → ℝ := fun i => energy i (statePower b a s)
  set J : Fin n → Fin m := fun i => bestRow hS i s
  set q : Fin n → ℝ := fun i => a (J i) i ^ 2 / mass (statePower b a (raise s (J i)))
  -- step 1: pointwise
  have h1 : ∀ i, raisedOverlap hS i s ≤ (1 - C i / Z0) + (C i / Z0) * (C i * q i) := by
    intro i
    have hu1 := raisedOverlap_le_one hS hN i s
    have hu2 := raisedOverlap_le_overlap hS hN i s
    have hc0 : 0 ≤ C i / Z0 := div_nonneg (overlap_nonneg s i) hZ0.le
    have hc1 : C i / Z0 ≤ 1 := (div_le_one hZ0).mpr (overlap_le_mass i _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (sub_nonneg.mpr hu1),
      mul_nonneg hc0 (sub_nonneg.mpr hu2)]
  -- step 2
  have h2 : ∑ i, (1 - C i / Z0) = 2 * (∑ i, E i) / Z0 := by
    have : ∀ i, 1 - C i / Z0 = 2 * E i / Z0 := by
      intro i
      simp only [C, E]
      rw [overlap_eq]
      field_simp
      simp only [Z0]
      ring
    simp_rw [this]
    rw [← Finset.sum_div, ← mul_sum]
  -- step 3: commutator inequality, row by row
  have hrow : ∀ j : Fin m, ∑ i ∈ univ.filter (fun i => J i = j), (C i / Z0) * (C i * q i)
      ≤ (4 * ∑ i ∈ univ.filter (fun i => J i = j), E i + 2 * Z0) / Z0 := by
    intro j
    set T := univ.filter (fun i => J i = j)
    have hZj : 0 < mass (statePower b a (raise s j)) := mass_statePower_pos hN _
    have hcomm := commutator_ineq (b j) (a j) (statePower b a s) T
    rw [← mass_statePower_raise] at hcomm
    have : ∑ i ∈ T, (C i / Z0) * (C i * q i)
        = (∑ i ∈ T, a j i ^ 2 * overlap i (statePower b a s) ^ 2) /
            (Z0 * mass (statePower b a (raise s j))) := by
      rw [Finset.sum_div]
      refine sum_congr rfl fun i hi => ?_
      have hJ : J i = j := (mem_filter.mp hi).2
      simp only [q, C, hJ]
      field_simp
    rw [this, div_le_div_iff₀ (mul_pos hZ0 hZj) hZ0]
    calc (∑ i ∈ T, a j i ^ 2 * overlap i (statePower b a s) ^ 2) * Z0
        ≤ (mass (statePower b a (raise s j)) *
            (4 * ∑ i ∈ T, energy i (statePower b a s) + 2 * mass (statePower b a s))) * Z0 :=
          mul_le_mul_of_nonneg_right hcomm hZ0.le
      _ = (4 * ∑ i ∈ T, E i + 2 * Z0) * (Z0 * mass (statePower b a (raise s j))) := by
          simp only [E, Z0]
          ring
  have h3 : ∑ i, (C i / Z0) * (C i * q i) ≤ (4 * ∑ i, E i + 2 * m * Z0) / Z0 := by
    rw [← sum_fiberwise univ J (fun i => (C i / Z0) * (C i * q i))]
    refine (sum_le_sum fun j _ => hrow j).trans (le_of_eq ?_)
    rw [← Finset.sum_div, sum_add_distrib, ← mul_sum, sum_fiberwise univ J E]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- step 4
  have h4 : ∑ i, E i ≤ ((∑ j, s j : ℕ) : ℝ) * Z0 := sum_energy_statePower_le s
  have hsum :
      ∑ i, raisedOverlap hS i s ≤ 2 * (∑ i, E i) / Z0 + (4 * ∑ i, E i + 2 * m * Z0) / Z0 := by
    calc ∑ i, raisedOverlap hS i s ≤ ∑ i, ((1 - C i / Z0) + (C i / Z0) * (C i * q i)) :=
          sum_le_sum fun i _ => h1 i
      _ = _ := by rw [sum_add_distrib, h2]
      _ ≤ _ := by linarith [h3]
  have : 2 * (∑ i, E i) / Z0 + (4 * ∑ i, E i + 2 * m * Z0) / Z0
      = 6 * ((∑ i, E i) / Z0) + 2 * m := by
    field_simp
    ring
  rw [this] at hsum
  have h5 : (∑ i, E i) / Z0 ≤ ((∑ j, s j : ℕ) : ℝ) := (div_le_iff₀ hZ0).mpr h4
  linarith

end Comparison

/-! ### Theorem 1.1, inequality (2) -/

section Main

variable {n m : ℕ} {b : Fin m → ℝ} {a : Fin m → Fin n → ℝ}

private theorem sum_overlap_div_ge (hN : NonVanishing b a) (s : Fin m → ℕ) :
    (n : ℝ) - 2 * ((∑ j, s j : ℕ) : ℝ) ≤
      ∑ i, overlap i (statePower b a s) / mass (statePower b a s) := by
  have hZ := mass_statePower_pos hN s
  have h4 := sum_energy_statePower_le (b := b) (a := a) s
  have : ∑ i, overlap i (statePower b a s) / mass (statePower b a s)
      = n - 2 * ((∑ i, energy i (statePower b a s)) / mass (statePower b a s)) := by
    simp_rw [overlap_eq]
    rw [← Finset.sum_div, sum_sub_distrib, ← mul_sum]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sub_div, mul_div_assoc, div_self (ne_of_gt hZ), mul_one, mul_div_assoc]
  rw [this]
  linarith [(div_le_iff₀ hZ).mpr h4]

private theorem card_le_of_box {k : ℕ} {s : Fin m → ℕ} (hs : s ∈ stateBox m k) :
    ((∑ j, s j : ℕ) : ℝ) ≤ (k : ℝ) * m := by
  have : ∑ j, s j ≤ ∑ _j : Fin m, k := sum_le_sum fun j _ => mem_stateBox.mp hs j
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
  rw [mul_comm] at this
  exact_mod_cast this

/-- Moving the weighted sum over states outside the sums over coordinates and rows. -/
private theorem sum_sum_sum_stateWeight (k : ℕ) (f : Fin n → Fin m → (Fin m → ℕ) → ℝ) :
    ∑ i, ∑ j, ∑ s ∈ stateBox m k, stateWeight k s * f i j s =
      ∑ s ∈ stateBox m k, stateWeight k s * ∑ i, ∑ j, f i j s := by
  calc ∑ i, ∑ j, ∑ s ∈ stateBox m k, stateWeight k s * f i j s
      = ∑ i, ∑ s ∈ stateBox m k, ∑ j, stateWeight k s * f i j s :=
        sum_congr rfl fun i _ => sum_comm
    _ = ∑ s ∈ stateBox m k, ∑ i, ∑ j, stateWeight k s * f i j s := sum_comm
    _ = _ := by simp_rw [mul_sum]

/-- Step of the proof of `slicing_bound`: the bound for forms that vanish on no vertex, by
Lemmas 2.1–2.3 of [WangZhang2026] as in §2.4 (p. 7) of the source. -/
private theorem slicing_bound_of_nonVanishing (hS : Slices b a) (hN : NonVanishing b a) :
    (n : ℝ) ≤ (20 * (Nat.log 3 n : ℝ) + 8) * m := by
  set k := Nat.log 3 n
  set B := stateBox m k
  set p0 := levelWeight k 0
  -- Lemma 2.3 for every coordinate `i` and row `j`
  have hshift : ∀ (i : Fin n) (j : Fin m),
      (∑ s ∈ B, stateWeight k s * assignedOverlap hS j i s - p0) / 3
      ≤ ∑ s ∈ B, stateWeight k s * assignedOverlap hS j i (raise s j) := fun i j =>
    shift_ge k j (fun s => assignedOverlap hS j i s) (fun s => assignedOverlap_nonneg hS hN j i s)
      (fun s => assignedOverlap_le_one hS hN j i s)
  -- right side: Lemma 2.2
  have hR : ∑ i, ∑ j, ∑ s ∈ B, stateWeight k s * assignedOverlap hS j i (raise s j) ≤
      6 * (k * m) + 2 * m := by
    refine (sum_sum_sum_stateWeight k fun i j s => assignedOverlap hS j i (raise s j)).le.trans ?_
    calc ∑ s ∈ B, stateWeight k s * ∑ i, ∑ j, assignedOverlap hS j i (raise s j)
        ≤ ∑ s ∈ B, stateWeight k s * (6 * (k * m) + 2 * m) := by
          refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (stateWeight_nonneg k s)
          simp_rw [sum_assignedOverlap_raise]
          linarith [sum_raisedOverlap_le hS hN s, card_le_of_box hs]
      _ = 6 * (k * m) + 2 * m := by rw [← sum_mul, sum_stateWeight, one_mul]
  -- left side: the overlaps and the energy bound
  have hL :
      (n : ℝ) - 2 * (k * m) ≤ ∑ i, ∑ j, ∑ s ∈ B, stateWeight k s * assignedOverlap hS j i s := by
    refine le_of_le_of_eq ?_ (sum_sum_sum_stateWeight k fun i j s => assignedOverlap hS j i s).symm
    calc (n : ℝ) - 2 * (k * m) = ∑ s ∈ B, stateWeight k s * ((n : ℝ) - 2 * (k * m)) := by
          rw [← sum_mul, sum_stateWeight, one_mul]
      _ ≤ _ := by
          refine sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ (stateWeight_nonneg k s)
          simp_rw [sum_assignedOverlap]
          linarith [sum_overlap_div_ge hN s, card_le_of_box hs]
  have hsum : ∑ i, ∑ j, (∑ s ∈ B, stateWeight k s * assignedOverlap hS j i s - p0) / 3 =
      (∑ i, ∑ j, ∑ s ∈ B, stateWeight k s * assignedOverlap hS j i s - n * m * p0) / 3 := by
    simp only [sub_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_div]
    ring
  -- the mass of the faces `s_j = 0`
  have hp0 : (n : ℝ) * m * p0 ≤ 2 * m := by
    have hn : n < 3 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hn' : (n : ℝ) ≤ 3 ^ (k + 1) - 1 := by cast_linarith [hn]
    have hd := levelWeight_den_pos k
    have : (n : ℝ) / (3 ^ (k + 1) - 1) ≤ 1 := (div_le_one hd).mpr hn'
    have hm : (0 : ℝ) ≤ 2 * m := by positivity
    simp only [p0, levelWeight, pow_zero, mul_one]
    rw [show (n : ℝ) * m * (2 / (3 ^ (k + 1) - 1)) = 2 * m * (n / (3 ^ (k + 1) - 1)) by ring]
    nlinarith
  have htot := (sum_le_sum fun i _ => sum_le_sum fun j _ => hshift i j).trans hR
  rw [hsum] at htot
  nlinarith

/-! ### Removing the non-vanishing assumption -/

private theorem affineForm_add_const (b c : ℝ) (a : Fin n → ℝ) (x : Fin n → Bool) :
    affineForm (b + c) a x = affineForm b a x + c := by
  unfold affineForm
  ring

/-- Shifting the offset of each `L_j` by `ε_j`, half the minimum over the cube of `|L_j(x)|` with
the value `1` taken at the zeros of `L_j` (so `ε_j = 1/2` when `L_j` vanishes everywhere), keeps
every slice and makes every form nonzero on the cube. -/
private theorem exists_nonVanishing (hS : Slices b a) :
    ∃ b' : Fin m → ℝ, Slices b' a ∧ NonVanishing b' a := by
  classical
  set g : Fin m → (Fin n → Bool) → ℝ := fun j x =>
    if affineForm (b j) (a j) x = 0 then 1 else |affineForm (b j) (a j) x|
  set ε : Fin m → ℝ := fun j => univ.inf' univ_nonempty (g j) / 2
  have hgpos : ∀ j x, 0 < g j x := by
    intro j x
    simp only [g]
    split_ifs with h
    · exact one_pos
    · exact abs_pos.mpr h
  have hεpos : ∀ j, 0 < ε j := fun j =>
    half_pos ((lt_inf'_iff univ_nonempty).mpr fun x _ => hgpos j x)
  have hεlt : ∀ j x, affineForm (b j) (a j) x ≠ 0 → ε j < |affineForm (b j) (a j) x| := by
    intro j x hx
    have h1 : univ.inf' univ_nonempty (g j) ≤ g j x := inf'_le _ (mem_univ x)
    have h2 : g j x = |affineForm (b j) (a j) x| := by simp [g, hx]
    have h3 := hεpos j
    simp only [ε] at h3 ⊢
    linarith
  refine ⟨fun j => b j + ε j, fun x i => ?_, fun j x => ?_⟩
  · obtain ⟨j, hj⟩ := hS x i
    refine ⟨j, ?_⟩
    rw [affineForm_add_const, affineForm_add_const]
    have hu := hεlt j x (left_ne_zero_of_mul hj.ne)
    have hv := hεlt j _ (right_ne_zero_of_mul hj.ne)
    have h0 := hεpos j
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hj.ne) with h | h
    · have h' := pos_of_mul_neg_right hj h.le
      rw [abs_of_neg h] at hu
      rw [abs_of_pos h'] at hv
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · have h' := neg_of_mul_neg_right hj h.le
      rw [abs_of_pos h] at hu
      rw [abs_of_neg h'] at hv
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  · rw [affineForm_add_const]
    by_cases h : affineForm (b j) (a j) x = 0
    · rw [h, zero_add]
      exact (hεpos j).ne'
    · intro h'
      have := hεlt j x h
      rw [show affineForm (b j) (a j) x = -ε j by linarith, abs_neg, abs_of_pos (hεpos j)] at this
      exact lt_irrefl _ this

/-- **Hypercube edge slicing** ([WangZhang2026], arXiv:2612.20555v1, Theorem 1.1, inequality (2),
§1.1, p. 2): if `m` affine forms strictly slice every edge of the cube `Fin n → Bool`, then
`n ≤ (20 ⌊log₃ n⌋ + 8) · m`, in the division-free form. This is the source's inequality (2),
which §2.4 derives from inequality (1) at `a = 3`, `k = ⌊log₃ n⌋` for `n ≥ 3`; inequality (1)
itself is not stated. The source assumes `n ≥ 1`; for `n = 0` the statement is trivial. -/
theorem slicing_bound (hS : Slices b a) : n ≤ (20 * Nat.log 3 n + 8) * m := by
  obtain ⟨b', hS', hN'⟩ := exists_nonVanishing hS
  exact_mod_cast slicing_bound_of_nonVanishing hS' hN'

end Main

end Cslib.BitString.EdgeSlicing
