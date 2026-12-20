/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Pless Moment Identities and the All-Alphabet Delsarte LP Bound

This module develops two algebraic consequences of MacWilliams–Krawtchouk theory without importing
`Real`:

1. **Pless binomial and Stirling power moments (`pless_binomial_moment`, `pless_power_moment`):**
   Relates the binomial moments `∑_{w=0}^n A_w(C) C(n - w, r)` and power moments
   `∑_{w=0}^n A_w(C) (n - w)^m` of any linear code `C ≤ Fin n → F` over a finite field `F` to the
   low-weight counts of its orthogonal dual `C^⊥` ([Pless1963]).
2. **All-alphabet Krawtchouk positivity and `ℚ`-Delsarte LP bound
   (`sum_krawtchoukInt_vecHammingDist_nonneg`, `card_code_le_delsarte_rat`):**
   Establishes `0 ≤ ∑_{x, y ∈ C} K_k(d(x, y); n, |α|)` in `ℤ` and the rational Delsarte
   linear-programming upper bound on `|C|` for arbitrary (possibly nonlinear) codes over any
   nonempty finite alphabet `α`, including composite alphabet sizes such as `|α| = 6`
   ([Delsarte1973]).

## Main definitions

* `Cslib.Code.MacWilliamsGleason.stirlingSnd`: Stirling numbers of the second kind `S(m, r)`.

## Main results

* `Cslib.Code.MacWilliamsGleason.pless_binomial_moment`: unconditional Pless binomial-moment
  identity for all `r : ℕ`.
* `Cslib.Code.MacWilliamsGleason.pless_power_moment`: Pless Stirling power-moment identity.
* `Cslib.Code.MacWilliamsGleason.sum_krawtchoukInt_vecHammingDist_nonneg`: all-alphabet Krawtchouk
  sum nonnegativity in `ℤ` for unrestricted codes.
* `Cslib.Code.MacWilliamsGleason.card_code_le_delsarte_rat`: rational `q`-ary Delsarte
  linear-programming bound for unrestricted codes over any nonempty finite alphabet.

## Implementation notes

The Pless binomial moments are extracted directly as the `X^r` coefficient of `W_C(1 + X, 1)` via
the homogeneous MacWilliams identity applied to `C^⊥`. Krawtchouk positivity is proved over `ℤ`
without complex roots of unity by representing `|α|^k K_k(d(x, y); n, |α|)` as an inner product of
explicit `ℤ`-valued coordinate-subset vectors `krawtchoukVec`, turning the double sum into a sum of
integer squares.

## References

* V. Pless, *Power moment identities on weight distributions in error correcting codes*, Inform.
  and Control 6 (1963).
* [P. Delsarte, *An algebraic approach to the association schemes of coding theory*][Delsarte1973].
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977].
-/

assert_not_exists Real

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset

universe u

/-- Computable Stirling numbers of the second kind `S(m, r)`. -/
@[expose] def stirlingSnd : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, r + 1 => stirlingSnd m r + (r + 1) * stirlingSnd m (r + 1)

/-! ### Pless binomial and Stirling power moments -/

private theorem coeff_C_add_X_pow (a : ℤ) (m r : ℕ) :
    ((Polynomial.C a + Polynomial.X) ^ m).coeff r = a ^ (m - r) * (m.choose r : ℤ) := by
  rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
  simp only [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_C,
    Polynomial.coeff_X_pow, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range]
  split_ifs with hr
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

private theorem sum_range_ite_le {R : Type*} [AddCommMonoid R] {r n : ℕ} (hr : r ≤ n)
    (f : ℕ → R) :
    ∑ j ∈ range (n + 1), (if j ≤ r then f j else 0) = ∑ j ∈ range (r + 1), f j := by
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr))]
  · exact Finset.sum_congr rfl fun j hj => ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hj))
  · exact fun j _ hnot => ite_eq_right fun hle => hnot (mem_range.mpr (Nat.lt_succ_of_le hle))

section PlessMoments

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

/-- Pless binomial-moment identity (Pless 1963): for every `r : ℕ`,
`q^r ∑_{w=0}^n A_w(C) C(n - w, r) = |C| ∑_{j=0}^r A_j(C^⊥) C(n - j, r - j)`. -/
theorem pless_binomial_moment {r : ℕ} (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ orthoDualCode C)] :
    Fintype.card F ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r =
      Fintype.card F ^ Module.finrank F C *
        ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) := by
  classical
  rcases le_or_gt r n with hr | hr
  · obtain ⟨hdim, hbidual_eq⟩ := finrank_add_finrank_orthoDualCode_and_bidual C
    set q := Fintype.card F
    set d := Module.finrank F (orthoDualCode C)
    -- Apply MacWilliams to `C^⊥`, specialize at `(X, Y) = (1 + T, 1)`, and read off `[T^r]`.
    have hm := macwilliams_homWeightEnum (orthoDualCode C)
    rw [homWeightEnum_congr hbidual_eq] at hm
    let φ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] Polynomial ℤ :=
      MvPolynomial.aeval ![Polynomial.C 1 + Polynomial.X, 1]
    let ψ : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] MvPolynomial (Fin 2) ℤ :=
      MvPolynomial.aeval
        ![MvPolynomial.X 0 + MvPolynomial.C ((q : ℤ) - 1) * MvPolynomial.X 1,
          MvPolynomial.X 0 - MvPolynomial.X 1]
    have hφ := congrArg (fun p => (φ p).coeff r) hm
    have hφψ :
        φ.comp ψ = MvPolynomial.aeval ![Polynomial.C (q : ℤ) + Polynomial.X, Polynomial.X] := by
      ext i
      fin_cases i
      · simp [φ, ψ]
        ring
      · simp [φ, ψ]
    change _ = (φ.comp ψ (homWeightEnum (orthoDualCode C))).coeff r at hφ
    rw [hφψ] at hφ
    simp only [φ, homWeightEnum, map_mul, map_sum, map_pow, MvPolynomial.aeval_C,
      MvPolynomial.aeval_X, Polynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_pow, mul_one, mul_assoc, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow', coeff_C_add_X_pow, one_mul, mul_ite,
      mul_zero, sum_range_ite_le hr] at hφ
    have hnat : q ^ d * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r =
        q ^ (n - r) *
          ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) := by
      refine Nat.cast_injective (R := ℤ) ?_
      have hφ' := hφ.trans (sum_congr rfl fun j hj => by
        have := mem_range.mp hj
        rw [show n - j - (r - j) = n - r by omega])
      rw [Nat.cast_pow] at hφ'
      sum_ring [q, d, hφ', Nat.cast_mul, Nat.cast_pow, Nat.cast_sum]
    refine Nat.mul_left_cancel (pow_pos (Fintype.card_pos (α := F)) d) ?_
    rw [mul_left_comm, hnat, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hr,
      show q ^ n = q ^ d * q ^ Module.finrank F C by rw [← pow_add, add_comm, hdim], mul_assoc]
  · rw [sum_eq_zero fun w _ => by rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero],
      sum_eq_zero fun j _ => by
        by_cases hjn : j ≤ n
        · rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
        · rw [weightCount_eq_zero_of_gt (orthoDualCode C) (by omega), zero_mul],
      mul_zero, mul_zero]

end PlessMoments

private theorem stirlingSnd_eq_zero_of_lt : ∀ {m r : ℕ}, m < r → stirlingSnd m r = 0
  | 0, _ + 1, _ => rfl
  | m + 1, r + 1, h => by
    have hmr := Nat.lt_of_succ_lt_succ h
    simp [stirlingSnd, stirlingSnd_eq_zero_of_lt hmr,
      stirlingSnd_eq_zero_of_lt (Nat.lt_succ_of_lt hmr)]

private theorem mul_choose_eq_succ_choose_add (x r : ℕ) :
    x * x.choose r = (r + 1) * x.choose (r + 1) + r * x.choose r := by
  rcases le_or_gt r x with hr | hlt
  · have h := Nat.choose_succ_right_eq x r
    zify [hr] at h ⊢
    linarith
  · simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (by omega : x < r + 1)]

private theorem pow_eq_sum_stirlingSnd (x : ℕ) :
    ∀ m : ℕ, x ^ m = ∑ r ∈ range (m + 1), r.factorial * stirlingSnd m r * x.choose r
  | 0 => by simp [stirlingSnd]
  | m + 1 => by
    rw [pow_succ, pow_eq_sum_stirlingSnd x m, sum_mul]
    rw [sum_congr rfl fun r _ => show r.factorial * stirlingSnd m r * x.choose r * x =
        (r + 1).factorial * stirlingSnd m r * x.choose (r + 1) +
          r.factorial * (r * stirlingSnd m r) * x.choose r by
        rw [mul_assoc, mul_comm (x.choose r), mul_choose_eq_succ_choose_add, Nat.factorial_succ]
        ring,
      sum_add_distrib, sum_range_succ' (fun r => r.factorial * (r * stirlingSnd m r) * x.choose r)]
    conv_rhs => rw [sum_range_succ']
    rw [show ∑ k ∈ range m,
          (k + 1).factorial * ((k + 1) * stirlingSnd m (k + 1)) * x.choose (k + 1) =
        ∑ k ∈ range (m + 1),
          (k + 1).factorial * ((k + 1) * stirlingSnd m (k + 1)) * x.choose (k + 1) by
      rw [sum_range_succ, stirlingSnd_eq_zero_of_lt (Nat.lt_succ_self m)]
      ring]
    sum_ring [stirlingSnd]

/-- Pless Stirling power-moment identity (Pless 1963): expresses
`q^m ∑_{w=0}^n A_w(C) (n - w)^m` in terms of `A_0(C^⊥), …, A_{min m n}(C^⊥)`. -/
theorem pless_power_moment {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    [DecidablePred (· ∈ orthoDualCode C)] (m : ℕ) :
    Fintype.card F ^ m * ∑ w ∈ range (n + 1), weightCount C w * (n - w) ^ m =
      Fintype.card F ^ Module.finrank F C *
        ∑ j ∈ range (min m n + 1), weightCount (orthoDualCode C) j *
          ∑ r ∈ Icc j (min m n),
            r.factorial * stirlingSnd m r * Fintype.card F ^ (m - r) * (n - j).choose (r - j) := by
  set q := Fintype.card F
  set M := min m n
  have hpow_trunc (w : ℕ) :
      (n - w) ^ m = ∑ r ∈ range (M + 1), r.factorial * stirlingSnd m r * (n - w).choose r := by
    rw [pow_eq_sum_stirlingSnd]
    refine (sum_subset (range_mono (by omega)) fun r hr hnot => ?_).symm
    simp only [mem_range] at hr hnot
    rw [Nat.choose_eq_zero_of_lt (by omega), mul_zero]
  calc q ^ m * ∑ w ∈ range (n + 1), weightCount C w * (n - w) ^ m
      = ∑ r ∈ range (M + 1), r.factorial * stirlingSnd m r * q ^ (m - r) *
          (q ^ r * ∑ w ∈ range (n + 1), weightCount C w * (n - w).choose r) := by
        simp_rw [hpow_trunc, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun r hr => ?_
        have hqm : q ^ m = q ^ (m - r) * q ^ r := by
          rw [← pow_add, Nat.sub_add_cancel
            ((Nat.lt_succ_iff.mp (mem_range.mp hr)).trans (min_le_left m n))]
        sum_ring [q, hqm]
    _ = q ^ Module.finrank F C * ∑ r ∈ range (M + 1), ∑ j ∈ range (M + 1),
          if j ≤ r then weightCount (orthoDualCode C) j *
            (r.factorial * stirlingSnd m r * q ^ (m - r) * (n - j).choose (r - j)) else 0 := by
        dsimp only [q]
        simp_rw [pless_binomial_moment C, mul_sum, mul_ite, mul_zero]
        refine sum_congr rfl fun r hr => ?_
        rw [sum_range_ite_le (Nat.lt_succ_iff.mp (mem_range.mp hr))]
        sum_ring
    _ = _ := by
        rw [sum_comm]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum, ← sum_filter]
        congr 1
        ext r
        simp only [mem_filter, mem_range, mem_Icc]
        omega

/-! ### All-alphabet Krawtchouk nonnegativity and `ℚ`-Delsarte LP bound -/

section Delsarte

variable {α : Type u} [Fintype α] [DecidableEq α] {n : ℕ}

private def krawtchoukVec (x : Fin n → α) (T : Finset (Fin n)) (f : T → α) : ℤ :=
  ∏ i : T, if f i = x i.val then (Fintype.card α : ℤ) - 1 else -1

private theorem sum_krawtchoukVec_coord (u v : α) :
    ∑ a : α,
        (if a = u then (Fintype.card α : ℤ) - 1 else -1) *
          (if a = v then (Fintype.card α : ℤ) - 1 else -1) =
      (Fintype.card α : ℤ) * if u = v then (Fintype.card α : ℤ) - 1 else -1 := by
  have hexp (a : α) :
      (if a = u then (Fintype.card α : ℤ) - 1 else -1) *
          (if a = v then (Fintype.card α : ℤ) - 1 else -1) =
        (if a = u then (if u = v then (Fintype.card α : ℤ) ^ 2 else 0) else 0) -
          (if a = u then (Fintype.card α : ℤ) else 0) -
          (if a = v then (Fintype.card α : ℤ) else 0) + 1 := by
    split_ifs <;> grind
  simp only [hexp, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte,
    sum_const, card_univ, nsmul_eq_mul, mul_one]
  split_ifs <;> ring

private theorem sum_krawtchoukVec_mul (x y : Fin n → α) (T : Finset (Fin n)) :
    ∑ f : T → α, krawtchoukVec x T f * krawtchoukVec y T f =
      (Fintype.card α : ℤ) ^ T.card *
        ((-1 : ℤ) ^ (T.filter fun i => x i ≠ y i).card *
          ((Fintype.card α : ℤ) - 1) ^ (T.card - (T.filter fun i => x i ≠ y i).card)) := by
  unfold krawtchoukVec
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum fun (i : T) (a : α) =>
      (if a = x i.val then (Fintype.card α : ℤ) - 1 else -1) *
        (if a = y i.val then (Fintype.card α : ℤ) - 1 else -1)]
  simp_rw [sum_krawtchoukVec_coord]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_coe,
    prod_coe_sort T (fun i => if x i = y i then (Fintype.card α : ℤ) - 1 else -1),
    prod_ite, prod_const, prod_const]
  have hcard := card_filter_add_card_filter_not (s := T) (fun i => x i = y i)
  rw [show (T.filter fun i => x i = y i).card = T.card - (T.filter fun i => x i ≠ y i).card by
    change _ = T.card - (T.filter fun i => ¬ x i = y i).card
    omega]
  ring

/-- Partitioning `univ.powersetCard k` by intersection size with a fixed subset `D : Finset (Fin n)`
splits a sum depending only on `(T ∩ D).card` into a Vandermonde-weighted sum over `j ≤ k`. -/
private theorem sum_powersetCard_inter_card {R : Type*} [CommRing R] (D : Finset (Fin n)) (k : ℕ)
    (g : ℕ → R) :
    ∑ T ∈ (univ : Finset (Fin n)).powersetCard k, g (T ∩ D).card =
      ∑ j ∈ range (k + 1), (D.card.choose j : R) * (Dᶜ.card.choose (k - j) : R) * g j := by
  rw [← sum_fiberwise_of_maps_to (g := fun T => (T ∩ D).card) (t := range (k + 1))
    fun T hT => mem_range.mpr
      (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq (mem_powersetCard.mp hT).2))]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_congr rfl fun T hT => by rw [(mem_filter.mp hT).2], sum_const, nsmul_eq_mul]
  congr 1
  have hinter {E A B : Finset (Fin n)} (hA : A ⊆ E) (hB : Disjoint B E) : (A ∪ B) ∩ E = A := by
    rw [union_inter_distrib_right, inter_eq_left.mpr hA, disjoint_iff_inter_eq_empty.mp hB,
      union_empty]
  have hcard :
      ((univ : Finset (Fin n)).powersetCard k |>.filter fun T => (T ∩ D).card = j).card =
        (D.powersetCard j ×ˢ Dᶜ.powersetCard (k - j)).card := by
    refine card_bij' (fun T _ => (T ∩ D, T ∩ Dᶜ)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro T hT
      simp only [mem_filter, mem_powersetCard, mem_product, subset_univ, true_and] at hT ⊢
      have hsum : (T ∩ D).card + (T ∩ Dᶜ).card = k := by
        rw [← card_union_of_disjoint
          (Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right),
          ← inter_union_distrib_left, union_compl, inter_univ, hT.1]
      exact ⟨⟨inter_subset_right, hT.2⟩, ⟨inter_subset_right, by omega⟩⟩
    · rintro ⟨T₁, T₂⟩ hp
      simp only [mem_product, mem_powersetCard, mem_filter, subset_univ, true_and] at hp ⊢
      have hjk := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hdisj := Disjoint.mono hp.1.1 hp.2.1 disjoint_compl_right
      refine ⟨?_, ?_⟩
      · rw [card_union_of_disjoint hdisj, hp.1.2, hp.2.2]
        omega
      · rw [hinter hp.1.1 (Disjoint.mono_left hp.2.1 disjoint_compl_left), hp.1.2]
    · intro T _
      rw [← inter_union_distrib_left, union_compl, inter_univ]
    · rintro ⟨T₁, T₂⟩ hp
      simp only [mem_product, mem_powersetCard] at hp
      exact Prod.ext (hinter hp.1.1 (Disjoint.mono_left hp.2.1 disjoint_compl_left))
        (union_comm T₁ T₂ ▸ hinter hp.2.1 (Disjoint.mono_left hp.1.1 disjoint_compl_right))
  rw [hcard, card_product, card_powersetCard, card_powersetCard, Nat.cast_mul]

private theorem pow_mul_krawtchoukInt_eq_sum_powersetCard (x y : Fin n → α) (k : ℕ) :
    (Fintype.card α : ℤ) ^ k * krawtchoukInt (Fintype.card α) n k (vecHammingDist x y) =
      ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
        ∑ f : T → α, krawtchoukVec x T f * krawtchoukVec y T f := by
  set D : Finset (Fin n) := univ.filter fun i => x i ≠ y i
  rw [sum_congr rfl fun T hT => by
        rw [sum_krawtchoukVec_mul, (mem_powersetCard.mp hT).2,
          show (T.filter fun i => x i ≠ y i) = T ∩ D by
            ext i
            simp [D]],
    sum_powersetCard_inter_card D k fun j =>
      (Fintype.card α : ℤ) ^ k * ((-1 : ℤ) ^ j * ((Fintype.card α : ℤ) - 1) ^ (k - j)),
    card_compl, Fintype.card_fin]
  sum_ring [krawtchoukInt, vecHammingDist, D]

/-- All-alphabet MacWilliams–Delsarte `ℤ`-positivity [Delsarte1973]: for every finite alphabet
`α`, unrestricted code `C : Finset (Fin n → α)`, and `k : ℕ`,
`0 ≤ ∑_{x, y ∈ C} K_k(d(x, y); n, |α|)`. -/
theorem sum_krawtchoukInt_vecHammingDist_nonneg (C : Finset (Fin n → α)) (k : ℕ) :
    0 ≤ ∑ x ∈ C, ∑ y ∈ C, krawtchoukInt (Fintype.card α) n k (vecHammingDist x y) := by
  by_cases hq : 0 < Fintype.card α
  · refine nonneg_of_mul_nonneg_right ?_ (pow_pos (Nat.cast_pos.mpr hq) k)
    rw [show (Fintype.card α : ℤ) ^ k *
          ∑ x ∈ C, ∑ y ∈ C, krawtchoukInt (Fintype.card α) n k (vecHammingDist x y) =
        ∑ T ∈ (univ : Finset (Fin n)).powersetCard k,
          ∑ f : T → α, (∑ x ∈ C, krawtchoukVec x T f) ^ 2 by
      simp_rw [mul_sum, pow_mul_krawtchoukInt_eq_sum_powersetCard]
      sum_ring]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · have hq0 : Fintype.card α = 0 := by omega
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
      rw [hq0, show vecHammingDist x y = 0 by simp [vecHammingDist]]
      cases k with
      | zero => simp [krawtchoukInt]
      | succ k => exact le_of_eq (sum_eq_zero fun j _ => by cases j <;> simp).symm
    · simp [eq_empty_of_forall_notMem (s := C) fun x _ => hq (Fintype.card_pos_iff.mpr ⟨x ⟨0, hn⟩⟩)]

/-- Rational `q`-ary Delsarte linear-programming bound [Delsarte1973] for unrestricted codes `C`
over any nonempty finite alphabet `α` (`1 ≤ Fintype.card α`). -/
theorem card_code_le_delsarte_rat {d : ℕ}
    (hq : 1 ≤ Fintype.card α) (C : Finset (Fin n → α))
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ vecHammingDist x y)
    (c : ℕ → ℚ) (hc0 : 0 < c 0) (hck : ∀ k ∈ Icc 1 n, 0 ≤ c k)
    (hfw : ∀ w ∈ Icc d n,
      ∑ k ∈ range (n + 1), c k * (krawtchoukInt (Fintype.card α) n k w : ℚ) ≤ 0) :
    (C.card : ℚ) ≤
      (∑ k ∈ range (n + 1), c k * (krawtchoukInt (Fintype.card α) n k 0 : ℚ)) / c 0 := by
  set q := Fintype.card α
  let f : ℕ → ℚ := fun w => ∑ k ∈ range (n + 1), c k * (krawtchoukInt q n k w : ℚ)
  rw [le_div_iff₀ hc0]
  rcases C.eq_empty_or_nonempty with rfl | hC
  · simp only [card_empty, Nat.cast_zero, zero_mul]
    refine sum_nonneg fun k hk => mul_nonneg ?_ ?_
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact hc0.le
      · exact hck k (mem_Icc.mpr ⟨hkpos, Nat.lt_succ_iff.mp (mem_range.mp hk)⟩)
    · rw [krawtchoukInt, sum_range_succ', sum_eq_zero fun _ _ => by simp, zero_add]
      simp only [pow_zero, Nat.sub_zero, Nat.choose_self, Nat.cast_one, one_mul, mul_one]
      exact_mod_cast mul_nonneg (pow_nonneg (by omega : (0 : ℤ) ≤ (q : ℤ) - 1) k)
        (Nat.cast_nonneg _)
  · have hupper : ∑ x ∈ C, ∑ y ∈ C, f (vecHammingDist x y) ≤ (C.card : ℚ) * f 0 := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun x hx => ?_
      rw [← add_sum_erase C _ hx, show vecHammingDist x x = 0 by simp [vecHammingDist]]
      exact add_le_of_nonpos_right (sum_nonpos fun y hy => hfw _ (mem_Icc.mpr
        ⟨hd x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm,
          (card_filter_le _ _).trans (by simp)⟩))
    have hlower :
        (C.card : ℚ) * ((C.card : ℚ) * c 0) ≤ ∑ x ∈ C, ∑ y ∈ C, f (vecHammingDist x y) := by
      rw [show ∑ x ∈ C, ∑ y ∈ C, f (vecHammingDist x y) = ∑ k ∈ range (n + 1), c k *
            ((∑ x ∈ C, ∑ y ∈ C, krawtchoukInt q n k (vecHammingDist x y) : ℤ) : ℚ) by
          sum_ring [f, Int.cast_sum], sum_range_succ']
      have hk0 :
          c 0 * ((∑ x ∈ C, ∑ y ∈ C, krawtchoukInt q n 0 (vecHammingDist x y) : ℤ) : ℚ) =
            (C.card : ℚ) * ((C.card : ℚ) * c 0) := by
        simp [krawtchoukInt]
        ring
      rw [hk0]
      exact le_add_of_nonneg_left (sum_nonneg fun k hk => mul_nonneg
        (hck (k + 1) (mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (mem_range.mp hk)⟩))
        (by exact_mod_cast sum_krawtchoukInt_vecHammingDist_nonneg C (k + 1)))
    exact le_of_mul_le_mul_left (hlower.trans hupper) (Nat.cast_pos.mpr hC.card_pos)

end Delsarte

end Cslib.Code.MacWilliamsGleason
