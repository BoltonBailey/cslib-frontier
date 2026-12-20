/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Convolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Symmetric-to-Canonical Real Convolution 3SUM Bridges

Finite-set Real 3SUM (`HasFinsetThreeSum`) and bidirectional exact equivalences between symmetric
`[-M, M]` Real Convolution 3SUM (`HasSymmThreeRealConv`, `HasSymmRealConv`), canonical three-array
convolution (`HasThreeArrayConvolution`), and canonical one-array convolution
(`HasRealConvolution`), supporting §2.2 (p. 9) and §4–§5 of [FischerPolakSchmidt2026].

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.HasFinsetThreeSum`,
  `Cslib.Algorithms.ThreeSum.RealToInt.HasSymmThreeRealConv`,
  `Cslib.Algorithms.ThreeSum.RealToInt.HasSymmRealConv`: set-based and symmetric `[-M, M]`
  convolution 3SUM predicates.
* `Cslib.Algorithms.ThreeSum.RealToInt.threeArrayToOneArray`,
  `Cslib.Algorithms.ThreeSum.RealToInt.symmThreeConvToOneArray`,
  `Cslib.Algorithms.ThreeSum.RealToInt.oneArrayToSymmConv`: explicit array-packing reductions.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.hasFinsetThreeSum_iff_hasThreeSetSum`,
  `Cslib.Algorithms.ThreeSum.RealToInt.hasThreeArrayConvolution_iff_hasRealConvolution`,
  `Cslib.Algorithms.ThreeSum.RealToInt.hasSymmThreeRealConv_iff_hasRealConvolution`,
  `Cslib.Algorithms.ThreeSum.RealToInt.hasSymmRealConv_iff_hasRealConvolution`,
  `Cslib.Algorithms.ThreeSum.RealToInt.hasRealConvolution_iff_hasSymmRealConv`: exact bridges.

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], §2.2 (p. 9) and §4–§5 (pp. 20–26).
-/

public section

namespace Cslib.Algorithms.ThreeSum.RealToInt

open Finset Cslib.Query.ThreeSum

/-- Set-based Real 3SUM predicate (§2.2 of [FischerPolakSchmidt2026], p. 9):
there exist `a, b, c ∈ A` with `a + b + c = 0`. -/
@[expose] def HasFinsetThreeSum (A : Finset ℝ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = 0

/-- Symmetric three-sequence Real Convolution 3SUM on `[-M, M]`: there exist
`i, j, k ∈ [-M, M]` with `i + j + k = 0` and defined real entries summing to zero. -/
@[expose] def HasSymmThreeRealConv (M : ℕ) (u v w : ℤ → Option ℝ) : Prop :=
  ∃ i ∈ Finset.Icc (-(M : ℤ)) M, ∃ j ∈ Finset.Icc (-(M : ℤ)) M,
    ∃ k ∈ Finset.Icc (-(M : ℤ)) M, i + j + k = 0 ∧
      ∃ a b c : ℝ, u i = some a ∧ v j = some b ∧ w k = some c ∧ a + b + c = 0

/-- Symmetric one-sequence Real Convolution 3SUM on `[-M, M]` (§2.2, p. 9 & §5.2, pp. 25–26 of
[FischerPolakSchmidt2026]). -/
@[expose] def HasSymmRealConv (M : ℕ) (v : ℤ → Option ℝ) : Prop :=
  HasSymmThreeRealConv M v v v

/-- Bridge between finite-set Real 3SUM and canonical 3-set Real 3SUM on an enumeration. -/
theorem hasFinsetThreeSum_iff_hasThreeSetSum {n : ℕ} (x : Fin n → ℝ) :
    HasFinsetThreeSum (Finset.univ.image x) ↔ HasThreeSetSum x x x := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, hsum⟩
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := mem_image.mp hb
    obtain ⟨k, -, rfl⟩ := mem_image.mp hc
    exact ⟨i, j, k, hsum⟩
  · rintro ⟨i, j, k, hsum⟩
    exact ⟨x i, mem_image_of_mem x (mem_univ i), x j, mem_image_of_mem x (mem_univ j),
      x k, mem_image_of_mem x (mem_univ k), hsum⟩

/-- Strict upper bound `1 + ∑ |entry|` over all entries of three arrays `A, B, C : Fin N → ℝ`. -/
private def threeArrayScale {N : ℕ} (A B C : Fin N → ℝ) : ℝ :=
  1 + ∑ i : Fin N, (|A i| + |B i| + |C i|)

private theorem threeArrayScale_pos {N : ℕ} (A B C : Fin N → ℝ) :
    0 < threeArrayScale A B C :=
  add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => by positivity)

private theorem abs_le_threeArrayScale {N : ℕ} (A B C : Fin N → ℝ) (i : Fin N) :
    |A i| < threeArrayScale A B C ∧
    |B i| < threeArrayScale A B C ∧
    |C i| < threeArrayScale A B C := by
  have hmem := Finset.single_le_sum (f := fun t : Fin N => |A t| + |B t| + |C t|)
    (fun _ _ => by positivity) (mem_univ i)
  unfold threeArrayScale
  refine ⟨?_, ?_, ?_⟩ <;> linarith [abs_nonneg (A i), abs_nonneg (B i), abs_nonneg (C i)]

/-- Pack three length-`N` real arrays `(A, B, C)` into a single length-`4 * N` array for canonical
one-array `HasRealConvolution`:
* `[0, N)` receives large filler `1000 * W`,
* `[N, 2N)` holds `A i + W`,
* `[2N, 3N)` holds `B j + 10 * W`,
* `[3N, 4N)` holds `C k + 11 * W`,
where `W = 100 * threeArrayScale A B C`. -/
def threeArrayToOneArray {N : ℕ} (A B C : Fin N → ℝ) (p : Fin (4 * N)) : ℝ :=
  let W := 100 * threeArrayScale A B C
  if h1 : p.val < N then 1000 * W
  else if h2 : p.val < 2 * N then A ⟨p.val - N, by omega⟩ + W
  else if h3 : p.val < 3 * N then B ⟨p.val - 2 * N, by omega⟩ + 10 * W
  else C ⟨p.val - 3 * N, by omega⟩ + 11 * W

private theorem threeArrayToOneArray_block1 {N : ℕ} (A B C : Fin N → ℝ) {p : Fin (4 * N)}
    (h1 : N ≤ p.val) (h2 : p.val < 2 * N) :
    threeArrayToOneArray A B C p = A ⟨p.val - N, by omega⟩ + 100 * threeArrayScale A B C := by
  unfold threeArrayToOneArray
  rw [dite_eq_right (by omega), dite_eq_left h2]

private theorem threeArrayToOneArray_block2 {N : ℕ} (A B C : Fin N → ℝ) {p : Fin (4 * N)}
    (h1 : 2 * N ≤ p.val) (h2 : p.val < 3 * N) :
    threeArrayToOneArray A B C p =
      B ⟨p.val - 2 * N, by omega⟩ + 10 * (100 * threeArrayScale A B C) := by
  unfold threeArrayToOneArray
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left h2]

private theorem threeArrayToOneArray_block3 {N : ℕ} (A B C : Fin N → ℝ) {p : Fin (4 * N)}
    (h1 : 3 * N ≤ p.val) :
    threeArrayToOneArray A B C p =
      C ⟨p.val - 3 * N, by omega⟩ + 11 * (100 * threeArrayScale A B C) := by
  unfold threeArrayToOneArray
  rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Guard-band center classification for `threeArrayToOneArray A B C`. -/
private theorem threeArrayToOneArray_center {N : ℕ} (A B C : Fin N → ℝ) (r : Fin (4 * N)) :
    let Bnd := threeArrayScale A B C
    let W := 100 * Bnd
    ∃ c : ℝ, (c = 1000 ∨ c = 1 ∨ c = 10 ∨ c = 11) ∧
      |threeArrayToOneArray A B C r - c * W| < Bnd ∧
      (c = 1 → N ≤ r.val ∧ r.val < 2 * N) ∧
      (c = 10 → 2 * N ≤ r.val ∧ r.val < 3 * N) := by
  dsimp only
  by_cases h1 : r.val < N
  · refine ⟨1000, Or.inl rfl, ?_, by norm_num, by norm_num⟩
    unfold threeArrayToOneArray
    rw [dite_eq_left h1, sub_self, abs_zero]
    exact threeArrayScale_pos A B C
  · by_cases h2 : r.val < 2 * N
    · refine ⟨1, Or.inr (Or.inl rfl), ?_, fun _ => ⟨by omega, h2⟩, by norm_num⟩
      rw [threeArrayToOneArray_block1 A B C (by omega) h2, one_mul, add_sub_cancel_right]
      exact (abs_le_threeArrayScale A B C ⟨r.val - N, by omega⟩).1
    · by_cases h3 : r.val < 3 * N
      · refine ⟨10, Or.inr (Or.inr (Or.inl rfl)), ?_, by norm_num, fun _ => ⟨by omega, h3⟩⟩
        rw [threeArrayToOneArray_block2 A B C (by omega) h3, add_sub_cancel_right]
        exact (abs_le_threeArrayScale A B C ⟨r.val - 2 * N, by omega⟩).2.1
      · refine ⟨11, Or.inr (Or.inr (Or.inr rfl)), ?_, by norm_num, by norm_num⟩
        rw [threeArrayToOneArray_block3 A B C (by omega), add_sub_cancel_right]
        exact (abs_le_threeArrayScale A B C ⟨r.val - 3 * N, by omega⟩).2.2

/-- Decoding an in-band solution `(a, b)` of `threeArrayToOneArray A B C` back to
`HasThreeArrayConvolution A B C`. -/
private theorem hasThreeArrayConvolution_of_inBand {N : ℕ} (A B C : Fin N → ℝ)
    (a b : Fin (4 * N)) (hab : a.val + b.val < 4 * N)
    (ha : N ≤ a.val ∧ a.val < 2 * N) (hb : 2 * N ≤ b.val ∧ b.val < 3 * N)
    (heq : threeArrayToOneArray A B C a + threeArrayToOneArray A B C b =
      threeArrayToOneArray A B C ⟨a.val + b.val, hab⟩) :
    HasThreeArrayConvolution A B C := by
  refine ⟨⟨a.val - N, by omega⟩, ⟨b.val - 2 * N, by omega⟩, by grind, ?_⟩
  rw [threeArrayToOneArray_block1 A B C ha.1 ha.2,
    threeArrayToOneArray_block2 A B C hb.1 hb.2,
    threeArrayToOneArray_block3 A B C (by grind)] at heq
  have hidx : (⟨a.val + b.val - 3 * N, by omega⟩ : Fin N) =
      ⟨a.val - N + (b.val - 2 * N), by omega⟩ := Fin.ext (by grind)
  rw [hidx] at heq
  linarith

/-- Exact equivalence between canonical three-array and canonical one-array
Real Convolution 3SUM. -/
theorem hasThreeArrayConvolution_iff_hasRealConvolution {N : ℕ} (A B C : Fin N → ℝ) :
    HasThreeArrayConvolution A B C ↔ HasRealConvolution (threeArrayToOneArray A B C) := by
  set Bnd := threeArrayScale A B C
  have hBnd : 0 < Bnd := threeArrayScale_pos A B C
  set W := 100 * Bnd
  constructor
  · rintro ⟨i, j, hij, hsum⟩
    refine ⟨⟨N + i.val, by omega⟩, ⟨2 * N + j.val, by omega⟩, by grind, ?_⟩
    rw [threeArrayToOneArray_block1 A B C (by grind) (by grind),
      threeArrayToOneArray_block2 A B C (by grind) (by grind),
      threeArrayToOneArray_block3 A B C (by grind)]
    have hfi : (⟨N + i.val - N, by omega⟩ : Fin N) = i := Fin.ext (by grind)
    have hfj : (⟨2 * N + j.val - 2 * N, by omega⟩ : Fin N) = j := Fin.ext (by grind)
    have hfc : (⟨N + i.val + (2 * N + j.val) - 3 * N, by omega⟩ : Fin N) =
        ⟨i.val + j.val, hij⟩ := Fin.ext (by grind)
    rw [hfi, hfj, hfc]
    linarith
  · rintro ⟨p, q, hpq, hsum⟩
    obtain ⟨cp, hcp_in, hcp_b, hcp1, hcp10⟩ := threeArrayToOneArray_center A B C p
    obtain ⟨cq, hcq_in, hcq_b, hcq1, hcq10⟩ := threeArrayToOneArray_center A B C q
    obtain ⟨cr, hcr_in, hcr_b, _, _⟩ := threeArrayToOneArray_center A B C ⟨p.val + q.val, hpq⟩
    have hcdiff : |(cp + cq - cr) * W| < 3 * Bnd :=
      abs_lt.mpr ⟨by linarith [abs_lt.mp hcp_b, abs_lt.mp hcq_b, abs_lt.mp hcr_b],
        by linarith [abs_lt.mp hcp_b, abs_lt.mp hcq_b, abs_lt.mp hcr_b]⟩
    have hcase : (cp = 1 ∧ cq = 10 ∧ cr = 11) ∨ (cp = 10 ∧ cq = 1 ∧ cr = 11) := by
      rcases hcp_in with rfl | rfl | rfl | rfl <;>
        rcases hcq_in with rfl | rfl | rfl | rfl <;>
        rcases hcr_in with rfl | rfl | rfl | rfl <;>
        first | exact Or.inl ⟨rfl, rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl, rfl⟩ |
          exact absurd (abs_lt.mp hcdiff) fun h => by linarith
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact hasThreeArrayConvolution_of_inBand A B C p q hpq (hcp1 rfl) (hcq10 rfl) hsum
    · have hpq' : q.val + p.val < 4 * N := by omega
      have hfin : (⟨q.val + p.val, hpq'⟩ : Fin (4 * N)) = ⟨p.val + q.val, hpq⟩ :=
        Fin.ext (Nat.add_comm _ _)
      exact hasThreeArrayConvolution_of_inBand A B C q p hpq' (hcq1 rfl) (hcp10 rfl) (by
        rw [hfin, add_comm]
        exact hsum)

/-- Nonnegative magnitude `|x|` on `some x` and `0` on `none`. -/
private def optAbs (o : Option ℝ) : ℝ := o.elim 0 (|·|)

private theorem optAbs_nonneg (o : Option ℝ) : 0 ≤ optAbs o := by
  cases o with
  | none => exact le_refl 0
  | some x => exact abs_nonneg x

/-- Strict magnitude bound `1 + ∑ |entries|` over `[-M, M]` for three optional sequences. -/
private def symmConvScale (M : ℕ) (u v w : ℤ → Option ℝ) : ℝ :=
  1 + ∑ i ∈ Finset.Icc (-(M : ℤ)) M, (optAbs (u i) + optAbs (v i) + optAbs (w i))

private theorem symmConvScale_pos (M : ℕ) (u v w : ℤ → Option ℝ) :
    0 < symmConvScale M u v w :=
  add_pos_of_pos_of_nonneg one_pos <| Finset.sum_nonneg fun i _ =>
    add_nonneg (add_nonneg (optAbs_nonneg (u i)) (optAbs_nonneg (v i))) (optAbs_nonneg (w i))

private theorem optAbs_lt_symmConvScale (M : ℕ) (u v w : ℤ → Option ℝ)
    {i : ℤ} (hi : i ∈ Finset.Icc (-(M : ℤ)) M) :
    optAbs (u i) < symmConvScale M u v w ∧
    optAbs (v i) < symmConvScale M u v w ∧
    optAbs (w i) < symmConvScale M u v w := by
  have hle := Finset.single_le_sum (f := fun j => optAbs (u j) + optAbs (v j) + optAbs (w j))
    (fun _ _ => add_nonneg (add_nonneg (optAbs_nonneg _) (optAbs_nonneg _)) (optAbs_nonneg _)) hi
  unfold symmConvScale
  refine ⟨?_, ?_, ?_⟩ <;> linarith [optAbs_nonneg (u i), optAbs_nonneg (v i), optAbs_nonneg (w i)]

/-- Length-`(4 * M + 1)` array encoding an optional sequence `f` on `[-M, M]` at `i + M ∈ [0, 2M]`
with out-of-domain filler `fill`. -/
private def symmConvArrPos (M : ℕ) (f : ℤ → Option ℝ) (fill : ℝ) (p : Fin (4 * M + 1)) : ℝ :=
  if p.val ≤ 2 * M then (f ((p.val : ℤ) - M)).getD fill else fill

/-- Third length-`(4 * M + 1)` array encoding `-w` on `[-M, M]` at index `2M - k ∈ [M, 3M]`, with
filler `1000 * symmConvScale`. -/
private def symmConvArrC (M : ℕ) (u v w : ℤ → Option ℝ) (p : Fin (4 * M + 1)) : ℝ :=
  if M ≤ p.val ∧ p.val ≤ 3 * M then
    match w (2 * (M : ℤ) - p.val) with
    | some c => -c
    | none => 1000 * symmConvScale M u v w
  else 1000 * symmConvScale M u v w

private theorem symmConvArrPos_eq_some {M : ℕ} {f : ℤ → Option ℝ} {fill a : ℝ}
    {p : Fin (4 * M + 1)} (hp : p.val ≤ 2 * M) (hf : f ((p.val : ℤ) - M) = some a) :
    symmConvArrPos M f fill p = a := by
  unfold symmConvArrPos
  rw [ite_eq_left hp, hf, Option.getD_some]

private theorem symmConvArrPos_cases {M : ℕ} {f : ℤ → Option ℝ} {Bnd fill : ℝ}
    (hf : ∀ i ∈ Finset.Icc (-(M : ℤ)) M, optAbs (f i) < Bnd)
    (p : Fin (4 * M + 1)) :
    (p.val ≤ 2 * M ∧ ∃ x, f ((p.val : ℤ) - M) = some x ∧
      symmConvArrPos M f fill p = x ∧ |x| < Bnd) ∨
    symmConvArrPos M f fill p = fill := by
  unfold symmConvArrPos
  split_ifs with hp
  · have hlt := hf ((p.val : ℤ) - M) (mem_Icc.mpr ⟨by omega, by omega⟩)
    cases hfx : f ((p.val : ℤ) - M) with
    | none => exact Or.inr rfl
    | some x =>
      exact Or.inl ⟨hp, x, rfl, rfl, by simpa only [hfx, optAbs, Option.elim_some] using hlt⟩
  · exact Or.inr rfl

private theorem symmConvArrC_cases (M : ℕ) (u v w : ℤ → Option ℝ) (r : Fin (4 * M + 1)) :
    ((M ≤ r.val ∧ r.val ≤ 3 * M) ∧
      ∃ c, w (2 * (M : ℤ) - r.val) = some c ∧
      symmConvArrC M u v w r = -c ∧ |c| < symmConvScale M u v w) ∨
    symmConvArrC M u v w r = 1000 * symmConvScale M u v w := by
  unfold symmConvArrC
  split_ifs with hr
  · have hlt := (optAbs_lt_symmConvScale M u v w
      (i := 2 * (M : ℤ) - r.val) (mem_Icc.mpr ⟨by omega, by omega⟩)).2.2
    cases hw : w (2 * (M : ℤ) - r.val) with
    | none => exact Or.inr rfl
    | some c =>
      exact Or.inl ⟨hr, c, rfl, rfl, by simpa only [hw, optAbs, Option.elim_some] using hlt⟩
  · exact Or.inr rfl

/-- Exact equivalence between symmetric three-sequence `[-M, M]` Real Convolution 3SUM and
canonical `HasThreeArrayConvolution` of length `4 * M + 1`. -/
private theorem hasSymmThreeRealConv_iff_hasThreeArrayConvolution (M : ℕ) (u v w : ℤ → Option ℝ) :
    HasSymmThreeRealConv M u v w ↔
      HasThreeArrayConvolution
        (symmConvArrPos M u (10 * symmConvScale M u v w))
        (symmConvArrPos M v (100 * symmConvScale M u v w))
        (symmConvArrC M u v w) := by
  set Bnd := symmConvScale M u v w
  have hBnd : 0 < Bnd := symmConvScale_pos M u v w
  constructor
  · rintro ⟨i, hi, j, hj, k, hk, hijk, a, b, c, hu, hv, hw, habc⟩
    have hi_b := mem_Icc.mp hi
    have hj_b := mem_Icc.mp hj
    have hk_b := mem_Icc.mp hk
    let p : Fin (4 * M + 1) := ⟨(i + M).toNat, by omega⟩
    let q : Fin (4 * M + 1) := ⟨(j + M).toNat, by omega⟩
    have hpq : p.val + q.val < 4 * M + 1 := by grind
    refine ⟨p, q, hpq, ?_⟩
    have hA := symmConvArrPos_eq_some (fill := 10 * Bnd) (p := p) (by grind)
      (by rwa [show (p.val : ℤ) - M = i by grind])
    have hB := symmConvArrPos_eq_some (fill := 100 * Bnd) (p := q) (by grind)
      (by rwa [show (q.val : ℤ) - M = j by grind])
    have hC : symmConvArrC M u v w ⟨p.val + q.val, hpq⟩ = -c := by
      unfold symmConvArrC
      rw [ite_eq_left (by grind),
        show 2 * (M : ℤ) - ((p.val + q.val : ℕ) : ℤ) = k by grind, hw]
    rw [hA, hB, hC]
    linarith
  · rintro ⟨p, q, hpq, hsum⟩
    have hA_c := symmConvArrPos_cases (fill := 10 * Bnd)
      (fun _ hi => (optAbs_lt_symmConvScale M u v w hi).1) p
    have hB_c := symmConvArrPos_cases (fill := 100 * Bnd)
      (fun _ hi => (optAbs_lt_symmConvScale M u v w hi).2.1) q
    have hC_c := symmConvArrC_cases M u v w ⟨p.val + q.val, hpq⟩
    rcases hA_c with ⟨hp, a, hu, hA, ha⟩ | hA <;>
      rcases hB_c with ⟨hq, b, hv, hB, hb⟩ | hB <;>
      rcases hC_c with ⟨hr, c, hw, hC, hc⟩ | hC
    · dsimp only at hr
      refine ⟨(p.val : ℤ) - M, mem_Icc.mpr ⟨by omega, by omega⟩,
        (q.val : ℤ) - M, mem_Icc.mpr ⟨by omega, by omega⟩,
        2 * (M : ℤ) - (p.val + q.val : ℕ), mem_Icc.mpr ⟨by omega, by omega⟩,
        by omega, a, b, c, hu, hv, hw, ?_⟩
      rw [hA, hB, hC] at hsum
      linarith
    all_goals
      rw [hA, hB, hC] at hsum
      try have := abs_lt.mp ha
      try have := abs_lt.mp hb
      try have := abs_lt.mp hc
      linarith

/-- One-array reduction from symmetric three-sequence `[-M, M]` Real Convolution 3SUM to canonical
`Cslib.Query.ThreeSum.HasRealConvolution` of length `4 * (4 * M + 1) = 16 * M + 4`. -/
def symmThreeConvToOneArray (M : ℕ) (u v w : ℤ → Option ℝ) :
    Fin (4 * (4 * M + 1)) → ℝ :=
  threeArrayToOneArray
    (symmConvArrPos M u (10 * symmConvScale M u v w))
    (symmConvArrPos M v (100 * symmConvScale M u v w))
    (symmConvArrC M u v w)

/-- Exact equivalence between symmetric three-sequence `[-M, M]` Real Convolution 3SUM and
canonical one-array `Cslib.Query.ThreeSum.HasRealConvolution`. -/
theorem hasSymmThreeRealConv_iff_hasRealConvolution (M : ℕ) (u v w : ℤ → Option ℝ) :
    HasSymmThreeRealConv M u v w ↔
      HasRealConvolution (symmThreeConvToOneArray M u v w) :=
  (hasSymmThreeRealConv_iff_hasThreeArrayConvolution M u v w).trans
    (hasThreeArrayConvolution_iff_hasRealConvolution _ _ _)

/-- Exact equivalence between symmetric one-sequence `[-M, M]` Real Convolution 3SUM and
canonical one-array `Cslib.Query.ThreeSum.HasRealConvolution`. -/
theorem hasSymmRealConv_iff_hasRealConvolution (M : ℕ) (v : ℤ → Option ℝ) :
    HasSymmRealConv M v ↔ HasRealConvolution (symmThreeConvToOneArray M v v v) :=
  hasSymmThreeRealConv_iff_hasRealConvolution M v v v

/-- Explicit reduction from canonical length-`N` one-array `HasRealConvolution` to symmetric
one-sequence `HasSymmRealConv (3 * N + 2)`: encodes `i ∈ [0, N)` at positive index `i + (N + 1)`
with value `x i + 10 * S`, and `k ∈ [0, N)` at negative index `-(k + 2 * (N + 1))` with value
`-x k - 20 * S`, where `S = (∑ i, |x i|) + 1`. -/
@[expose] def oneArrayToSymmConv {N : ℕ} (x : Fin N → ℝ) (idx : ℤ) : Option ℝ :=
  let S : ℝ := (∑ i : Fin N, |x i|) + 1
  if h1 : (N + 1 : ℤ) ≤ idx ∧ idx < 2 * N + 1 then
    some (x ⟨(idx - (N + 1)).toNat, by omega⟩ + 10 * S)
  else if h2 : -(3 * (N : ℤ) + 1) ≤ idx ∧ idx ≤ -(2 * (N : ℤ) + 2) then
    some (-x ⟨(-idx - 2 * (N + 1)).toNat, by omega⟩ - 20 * S)
  else none

private theorem oneArrayToSymmConv_eq_some {N : ℕ} (x : Fin N → ℝ) (idx : ℤ) (v : ℝ) :
    let S : ℝ := (∑ i : Fin N, |x i|) + 1
    oneArrayToSymmConv x idx = some v →
      (∃ i : Fin N, idx = (i.val : ℤ) + (N + 1) ∧ v = x i + 10 * S ∧ 9 * S < v ∧ v < 11 * S) ∨
      (∃ k : Fin N, idx = -((k.val : ℤ) + 2 * (N + 1)) ∧ v = -x k - 20 * S ∧
        -21 * S < v ∧ v < -19 * S) := by
  intro S h
  have hx_lt : ∀ i : Fin N, |x i| < S := fun i =>
    lt_add_of_le_of_pos (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (mem_univ i)) one_pos
  unfold oneArrayToSymmConv at h
  dsimp only at h
  split_ifs at h with h1 h2
  · obtain ⟨rfl⟩ := Option.some.inj h
    set i : Fin N := ⟨(idx - (N + 1)).toNat, by omega⟩
    exact Or.inl ⟨i, by grind, rfl, by linarith [abs_lt.mp (hx_lt i)],
      by linarith [abs_lt.mp (hx_lt i)]⟩
  · obtain ⟨rfl⟩ := Option.some.inj h
    set k : Fin N := ⟨(-idx - 2 * (N + 1)).toNat, by omega⟩
    exact Or.inr ⟨k, by grind, rfl, by linarith [abs_lt.mp (hx_lt k)],
      by linarith [abs_lt.mp (hx_lt k)]⟩

/-- Exact equivalence between canonical length-`N` one-array
`Cslib.Query.ThreeSum.HasRealConvolution` and symmetric one-sequence
`HasSymmRealConv (3 * N + 2) (oneArrayToSymmConv x)`. Connects Stage 1 (`RealToConv.lean`)
directly into Stage 2 (`ConvToInt.lean`). -/
theorem hasRealConvolution_iff_hasSymmRealConv {N : ℕ} (x : Fin N → ℝ) :
    HasRealConvolution x ↔ HasSymmRealConv (3 * N + 2) (oneArrayToSymmConv x) := by
  set S : ℝ := (∑ i : Fin N, |x i|) + 1
  have hS_pos : 0 < S :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
  constructor
  · rintro ⟨i, j, hij, hsum⟩
    have hpos : ∀ t : Fin N, oneArrayToSymmConv x ((t.val : ℤ) + (N + 1)) = some (x t + 10 * S) :=
      fun t => by
        unfold oneArrayToSymmConv
        dsimp only
        rw [dite_eq_left (by omega), show (⟨((t.val : ℤ) + (N + 1) - (N + 1)).toNat,
          by omega⟩ : Fin N) = t from Fin.ext (by grind)]
    refine ⟨(i.val : ℤ) + (N + 1), mem_Icc.mpr ⟨by omega, by omega⟩,
      (j.val : ℤ) + (N + 1), mem_Icc.mpr ⟨by omega, by omega⟩,
      -(((i.val + j.val : ℕ) : ℤ) + 2 * (N + 1)), mem_Icc.mpr ⟨by omega, by omega⟩,
      by omega, x i + 10 * S, x j + 10 * S, -x ⟨i.val + j.val, hij⟩ - 20 * S,
      hpos i, hpos j, ?_, by linarith⟩
    unfold oneArrayToSymmConv
    dsimp only
    rw [dite_eq_right (by omega), dite_eq_left (by omega),
      show (⟨(-(-(((i.val + j.val : ℕ) : ℤ) + 2 * (N + 1))) - 2 * (N + 1)).toNat,
        by omega⟩ : Fin N) = ⟨i.val + j.val, hij⟩ from Fin.ext (by grind)]
  · rintro ⟨p, _, q, _, r, _, hpqr, vp, vq, vr, hp, hq, hr, hv⟩
    have mkSol : ∀ (i j k : Fin N),
        ((i.val : ℤ) + (N + 1)) + ((j.val : ℤ) + (N + 1)) + -((k.val : ℤ) + 2 * (N + 1)) = 0 →
        (x i + 10 * S) + (x j + 10 * S) + (-x k - 20 * S) = 0 → HasRealConvolution x :=
      fun i j k hidx hval => ⟨i, j, (by omega : i.val + j.val = k.val) ▸ k.isLt, by
        rw [show (⟨i.val + j.val, _⟩ : Fin N) = k from Fin.ext (by grind)]
        linarith⟩
    rcases oneArrayToSymmConv_eq_some x p vp hp with
      ⟨ip, rfl, rfl, _, _⟩ | ⟨kp, rfl, rfl, _, _⟩ <;>
    rcases oneArrayToSymmConv_eq_some x q vq hq with
      ⟨iq, rfl, rfl, _, _⟩ | ⟨kq, rfl, rfl, _, _⟩ <;>
    rcases oneArrayToSymmConv_eq_some x r vr hr with
      ⟨ir, rfl, rfl, _, _⟩ | ⟨kr, rfl, rfl, _, _⟩
    · linarith
    · exact mkSol ip iq kr hpqr hv
    · exact mkSol ip ir kq (by linarith) (by linarith)
    · linarith
    · exact mkSol iq ir kp (by linarith) (by linarith)
    all_goals linarith

/-! ### Inline Non-Vacuity Examples -/

private example :
    HasRealConvolution (symmThreeConvToOneArray 1
      (fun i => if i = 0 then some (0 : ℝ) else none)
      (fun i => if i = 0 then some (0 : ℝ) else none)
      (fun i => if i = 0 then some (0 : ℝ) else none)) :=
  (hasSymmThreeRealConv_iff_hasRealConvolution 1 _ _ _).mp
    ⟨0, by decide, 0, by decide, 0, by decide, by decide, 0, 0, 0,
      by simp, by simp, by simp, by norm_num⟩

private example :
    ¬HasRealConvolution (symmThreeConvToOneArray 1
      (fun _ => (none : Option ℝ)) (fun _ => none) (fun _ => none)) := by
  intro h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hu, -⟩ :=
    (hasSymmThreeRealConv_iff_hasRealConvolution 1 _ _ _).mpr h
  cases hu

end Cslib.Algorithms.ThreeSum.RealToInt
