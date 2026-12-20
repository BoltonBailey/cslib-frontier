/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Algebra.Polynomial.RootCount
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Pollard's bound at an attained representation count

Let `A` and `B` be arbitrary subsets of a finite cyclic group, of sizes `a` and `b`.
If one sum has exactly `t` representations, then counting at most `t` representations
at each sum gives a total of at least `t * (a + b - t)`. This is an original result.
No unit-difference condition is needed. The hypothesis concerns a sum of the two
sets, not a difference. A level skipped by the representation count need not work.

## Main results

* `Cslib.cyclic_pollard_of_exact` proves the sharp truncated sum bound at an attained level.

## Determinant argument

Embed the group multiplicatively in a field and put `p = a - t`. The columns of a
square matrix correspond to the images `x` of the first set. Its top `t` rows are
the powers of `x` starting at exponent zero. Its bottom `p` rows are the analogous
powers multiplied by the polynomial whose roots are the products of `x` with
the images of the second set.

* At the specified sum, exactly `t` columns vanish in the lower block. Two
  Vandermonde determinants show that the determinant polynomial is nonzero.
* At a sum with `r` representations, each determinant term has at least `r - t`
  vanishing factors, counted with multiplicity.
* In expanding a lower row, choosing `k` constant terms increases the exponent
  of `x` by `k` and lowers the polynomial degree by `k`. Equal row exponents
  annihilate the determinant. Distinct exponents cost at least `p * t` in degree.

Thus the total excess over the cap is at most `p * (b - t)`. The final step
uses the complex exponential to realize every finite cyclic group.
-/

open Finset Polynomial Matrix

namespace Cslib.ExactLevel

variable {K : Type*} [Field K] {t p : ℕ}

private noncomputable def factor (B : Finset K) (x : K) : K[X] :=
  ∏ y ∈ B, (X - C (x * y))

private noncomputable def cert (B : Finset K) (a : Fin t ⊕ Fin p → K) :
    Matrix (Fin t ⊕ Fin p) (Fin t ⊕ Fin p) K[X] :=
  Matrix.of fun i j => Sum.elim (fun r : Fin t => C (a j ^ r.val))
    (fun r : Fin p => C (a j ^ r.val) * factor B (a j)) i

private theorem sum_ge_index (f : Fin p → ℕ) (hf : Function.Injective f) :
    ∑ i : Fin p, i.val ≤ ∑ i, f i := by
  have hc : #(univ.image f) = p := by simp [card_image_of_injective _ hf]
  let e := (univ.image f).orderEmbOfFin hc
  rw [show ∑ i, f i = ∑ i ∈ univ.image f, i from (sum_image (f := id) hf.injOn).symm,
    ← (univ.image f).image_orderEmbOfFin_univ hc, sum_image e.injective.injOn]
  refine sum_le_sum fun i _ ↦ ?_
  simpa only [card_image_of_injective _ e.injective, Fin.card_Iio, card_range] using
    card_le_card (image_subset_iff.mpr fun _ hj ↦ mem_range.mpr (e.strictMono (mem_Iio.mp hj)))

-- In a nonzero term, the new exponents avoid the first t and one another.
private theorem exponent_bound (b : ℕ) (hb : t ≤ b) (k : Fin p → ℕ) (hk : ∀ i, k i ≤ b)
    (hinj : Function.Injective (Sum.elim (fun i : Fin t => i.val)
      (fun i : Fin p => i.val + k i))) : ∑ i, (b - k i) ≤ p * (b - t) := by
  have ht (i : Fin p) : t ≤ i.val + k i := by_contra fun h ↦
    Sum.inl_ne_inr (hinj (a₁ := Sum.inl ⟨_, Nat.lt_of_not_ge h⟩) (a₂ := Sum.inr i) rfl)
  have h := sum_ge_index (fun i : Fin p ↦ i.val + k i - t) fun i j h ↦
    Sum.inr.inj (hinj (a₁ := Sum.inr i) (a₂ := Sum.inr j) ((tsub_left_inj (ht i) (ht j)).mp h))
  have eq : ∑ i, (b - k i) + ∑ i : Fin p, (i.val + k i - t) =
      p * (b - t) + ∑ i : Fin p, i.val := by
    rw [← sum_add_distrib, show p * (b - t) = ∑ _i : Fin p, (b - t) by simp, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by grind [ht i, hk i]
  omega

private theorem row_expansion (B : Finset K) (x : K) (r : ℕ) :
    C (x ^ r) * factor B x =
      ∑ S ∈ B.powerset, ((∏ y ∈ S, C (-y)) * X ^ (#B - #S)) * C (x ^ (r + #S)) := by
  classical
  simp only [factor, show ∀ y : K, X - C (x * y) = C (-y) * C x + X from fun y ↦ by
    rw [sub_eq_add_neg, map_neg, neg_mul, ← map_mul, mul_comm y, add_comm],
    Finset.prod_add, Finset.mul_sum]
  refine sum_congr rfl fun S hS ↦ by
    rw [prod_mul_distrib, prod_const, prod_const, card_sdiff_of_subset (mem_powerset.mp hS),
      pow_add, map_mul, map_pow, map_pow]
    ring

private def powers (a : Fin t ⊕ Fin p → K) (S : Fin p → Finset K) :
    Matrix (Fin t ⊕ Fin p) (Fin t ⊕ Fin p) K :=
  Matrix.of fun i j => a j ^ Sum.elim (fun r : Fin t => r.val)
    (fun r : Fin p => r.val + #(S r)) i

-- Multilinearity separates the polynomial weight from the determinant of powers.
private theorem det_expansion
    (B : Finset K) (a : Fin t ⊕ Fin p → K) :
    (cert B a).det = ∑ S ∈ Fintype.piFinset (fun _ : Fin p => B.powerset),
      (∏ i, (∏ y ∈ S i, C (-y)) * X ^ (#B - #(S i))) * C (powers a S).det := by
  rw [← det_transpose, det_apply']
  simp only [Fintype.prod_sum_type, transpose_apply, cert, of_apply, Sum.elim_inl,
    Sum.elim_inr, row_expansion, prod_univ_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ ↦ by
    rw [RingHom.map_det, ← det_transpose, det_apply', mul_sum]
    refine sum_congr rfl fun σ _ ↦ by
      simp only [Fintype.prod_sum_type, transpose_apply, RingHom.mapMatrix_apply,
        Matrix.map_apply, powers, of_apply, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib]
      ring

private theorem degree_bound
    (B : Finset K) (a : Fin t ⊕ Fin p → K) (hb : t ≤ #B) :
    (cert B a).det.natDegree ≤ p * (#B - t) := by
  rw [det_expansion]
  refine natDegree_sum_le_of_forall_le _ _ fun S hS ↦ ?_
  by_cases hn : Function.Injective (Sum.elim (fun i : Fin t ↦ i.val)
      (fun i : Fin p ↦ i.val + #(S i)))
  · refine (natDegree_mul_le.trans_eq (by rw [natDegree_C, add_zero])).trans
      ((natDegree_prod_le _ _).trans ((sum_le_sum fun i _ ↦ by
        rw [← map_prod]
        exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_pow, zero_add])).trans
        (exponent_bound #B hb (fun i ↦ #(S i))
          (fun i ↦ card_le_card (mem_powerset.mp (Fintype.mem_piFinset.mp hS i))) hn)))
  · simp only [Function.Injective, not_forall] at hn
    obtain ⟨i, j, hij, hne⟩ := hn
    simp [det_zero_of_row_eq (M := powers a S) hne
      (funext fun _ ↦ by simp only [powers, of_apply, hij])]

-- At the given level the matrix specializes to two Vandermonde blocks
-- on the diagonal, with a nonzero multiplier on each remaining column.
private theorem nonzero [DecidableEq K] (B : Finset K) (a : Fin t ⊕ Fin p → K)
    (ha : Function.Injective a) (z : K)
    (hz : ∀ j, z ∈ B.image (fun y => a j * y) ↔ Sum.isLeft j = true) :
    (cert B a).det ≠ 0 := by
  have hf (j) : eval z (factor B (a j)) = 0 ↔ Sum.isLeft j = true := by
    simp only [← hz, mem_image, factor, eval_prod, eval_sub, eval_X, eval_C,
      prod_eq_zero_iff, sub_eq_zero, eq_comm (a := z)]
  have hm : (evalRingHom z).mapMatrix (cert B a) =
      fromBlocks (vandermonde (a ∘ .inl))ᵀ (Matrix.of fun i j ↦ a (.inr j) ^ i.val)
        0 (Matrix.of fun i j ↦ eval z (factor B (a (.inr j))) *
          (vandermonde (a ∘ .inr))ᵀ i j) := by
    ext (i | i) (j | j) <;>
      simp [cert, fromBlocks, vandermonde, (hf (.inl _)).mpr rfl, mul_comm]
  intro h
  have he := congrArg (evalRingHom z) h
  rw [RingHom.map_det, hm, det_fromBlocks_zero₂₁, det_mul_row, det_transpose,
    det_transpose, map_zero] at he
  exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr (ha.comp Sum.inl_injective))
    (mul_ne_zero (prod_ne_zero_iff.mpr fun j _ h ↦ Bool.false_ne_true ((hf (.inr j)).mp h))
      (det_vandermonde_ne_zero_iff.mpr (ha.comp Sum.inr_injective))) he

-- For each determinant term, at most t columns use a row from the first block.
-- Every other column containing a representation contributes a linear factor.
private theorem root_bound [DecidableEq K] (B : Finset K) (a : Fin t ⊕ Fin p → K) (z : K)
    (hn : (cert B a).det ≠ 0) :
    #{j | z ∈ B.image (fun y => a j * y)} - t ≤ (cert B a).det.rootMultiplicity z := by
  rw [le_rootMultiplicity_iff hn, det_apply']
  refine Finset.dvd_sum fun σ _ ↦ dvd_mul_of_dvd_right ?_ _
  let S := univ.filter fun j ↦ z ∈ B.image (fun y ↦ a j * y)
  let T := univ.image (fun i : Fin t ↦ σ.symm (Sum.inl i))
  refine (pow_dvd_pow (X - C z)
    ((Nat.sub_le_sub_left (card_image_le.trans (by simp)) _).trans (le_card_sdiff T S))).trans ?_
  refine Dvd.dvd.trans ?_ (prod_dvd_prod_of_subset (S \ T) univ _ (subset_univ _))
  rw [← Finset.prod_const]
  refine prod_dvd_prod_of_dvd _ _ fun j hj ↦ ?_
  obtain ⟨hs, ht'⟩ := mem_sdiff.mp hj
  rcases hσ : σ j with i | i
  · exact False.elim (ht' (mem_image.mpr ⟨i, mem_univ _, by rw [← hσ, σ.symm_apply_apply]⟩))
  obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_filter.mp hs).2
  exact dvd_mul_of_dvd_right (dvd_prod_of_mem (fun w ↦ X - C (a j * w)) hy) _

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

-- Enumerate the active columns first.
private theorem order_columns (A B : Finset G) (w : G) {t : ℕ}
    (hw : #{x ∈ A | w - x ∈ B} = t) :
    ∃ a : Fin t ⊕ Fin (#A - t) → G, Function.Injective a ∧ univ.image a = A ∧
      ∀ j, w - a j ∈ B ↔ Sum.isLeft j = true := by
  let P (x : A) := w - x.val ∈ B
  have hc : Fintype.card {x // P x} = t := by
    rw [Fintype.card_subtype, show (univ : Finset A) = A.attach from rfl,
      filter_attach (fun x ↦ w - x ∈ B), card_map, card_attach, hw]
  have hd : Fintype.card {x // ¬ P x} = #A - t := by
    rw [Fintype.card_subtype_compl, hc, Fintype.card_coe]
  let e := (Fintype.equivFinOfCardEq hc).symm
  let f := (Fintype.equivFinOfCardEq hd).symm
  refine ⟨Subtype.val ∘ ((Equiv.sumCongr e f).trans (Equiv.sumCompl P)),
    Subtype.val_injective.comp ((Equiv.sumCongr e f).trans (Equiv.sumCompl P)).injective, ?_,
    fun | .inl i => iff_of_true (e i).property rfl
        | .inr i => iff_of_false (f i).property (by simp)⟩
  rw [← image_image, image_univ_equiv, show (univ : Finset A) = A.attach from rfl, attach_image_val]

private theorem total [Fintype G] (A B : Finset G) :
    ∑ z : G, #{x ∈ A | z - x ∈ B} = #A * #B := by
  simp_rw [card_filter]
  rw [sum_comm]
  have h (x : G) : (∑ z : G, if z - x ∈ B then 1 else 0 : ℕ) = #B :=
    (Equiv.sum_comp (Equiv.subRight x) (fun z ↦ if z ∈ B then 1 else 0)).trans (by simp)
  simp [h]

-- Convert the determinant bounds into a count by subtracting the excess.
private theorem estimate [Fintype G] (χ : G → K) (hi : Function.Injective χ)
    (hm : ∀ x y, χ (x + y) = χ x * χ y)
    (A B : Finset G) (w : G) (t : ℕ) (hw : #{x ∈ A | w - x ∈ B} = t) :
    t * (#A + #B - t) ≤ ∑ z : G, min t #{x ∈ A | z - x ∈ B} := by
  classical
  obtain ⟨a, ha, him, hs⟩ := order_columns A B w hw
  let D := B.image χ
  let c := χ ∘ a
  have mem (z : G) (j) : χ z ∈ D.image (fun y ↦ c j * y) ↔ z - a j ∈ B := by
    simp only [D, c, Function.comp_apply, mem_image, exists_exists_and_eq_and, ← hm, hi.eq_iff]
    exact ⟨fun ⟨y, hy, h⟩ ↦ by rwa [← h, add_sub_cancel_left],
      fun h ↦ ⟨z - a j, h, add_sub_cancel (a j) z⟩⟩
  have hna : t ≤ #A := hw ▸ card_filter_le A _
  have hnb : t ≤ #B := hw ▸ card_le_card_of_injOn (w - ·) (fun _ h ↦ (mem_filter.mp h).2)
    (fun _ _ _ _ h ↦ sub_right_inj.mp h)
  have hn := nonzero D c (hi.comp ha) (χ w) fun j ↦ (mem w j).trans (hs j)
  have hdeg : (cert D c).det.natDegree ≤ (#A - t) * (#B - t) :=
    card_image_of_injective B hi ▸ degree_bound D c (card_image_of_injective B hi ▸ hnb)
  have hroots : ∑ z : G, (cert D c).det.rootMultiplicity (χ z) ≤ (cert D c).det.natDegree := by
    simpa only [sum_image hi.injOn] using
      ForMathlib.Polynomial.sum_rootMultiplicity_le_natDegree (cert D c).det (univ.image χ)
  have h : ∑ z : G, (#{x ∈ A | z - x ∈ B} - t) ≤ (#A - t) * (#B - t) :=
    (sum_le_sum fun z _ ↦ by
      simpa only [← him, filter_image, card_image_of_injective _ ha, mem] using
        root_bound D c (χ z) hn).trans (hroots.trans hdeg)
  have he : (∑ z : G, min t #{x ∈ A | z - x ∈ B}) +
      ∑ z : G, (#{x ∈ A | z - x ∈ B} - t) = #A * #B := by
    rw [← total, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by omega
  have eq : t * (#A + #B - t) + (#A - t) * (#B - t) = #A * #B := by
    zify [hna, hnb, show t ≤ #A + #B by omega]
    ring
  omega

end Cslib.ExactLevel

namespace Cslib

/-- Pollard's inequality in a cyclic group at a level attained by the representation count. -/
public theorem cyclic_pollard_of_exact {N : ℕ} [NeZero N] (A B : Finset (ZMod N))
    (w : ZMod N) (t : ℕ) (hw : #{x ∈ A | w - x ∈ B} = t) :
    t * (#A + #B - t) ≤ ∑ z : ZMod N, min t #{x ∈ A | z - x ∈ B} :=
  ExactLevel.estimate (ZMod.stdAddChar (N := N)) ZMod.injective_stdAddChar
    ZMod.stdAddChar.map_add_eq_mul A B w t hw

end Cslib
