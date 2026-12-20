/-
Copyright (c) 2026 Anthropic, PBC, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Full
public import CslibFrontier.Foundations.Algebra.FiniteMagnitude
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Shared coordinate transforms in flat arrays

After `j` coordinates have been transformed, the array has `10^j * 7^k` entries, where
`j + k = L`. Its entry at `(p, r)` sums the input entries with suffix `r`, weighting their
prefixes by the product of the selected coefficients. The next coordinate transform computes
each new entry from seven entries of this shared array. It does not independently enumerate
all input entries for every final leaf.

## Main definitions

* `CoordinateTransform.weight`: product of coefficients along the transformed prefix.
* `CoordinateTransform.value`: prefix expansion at a mixed-radix array position.
* `CoordinateTransform.lsbStage`, `CoordinateTransform.lsbStages`: least-significant-first
  multi-stage Kronecker butterfly for arbitrary radices `inR → outR`.

## Main results

* `CoordinateTransform.value_step`: the seven-to-ten shared coordinate update.
* `CoordinateTransform.stageSize_le`: every stage has at most `10^L` entries.
* `CoordinateTransform.lsbStages_spec`, `CoordinateTransform.lsbStages_full`,
  `CoordinateTransform.lsbStages_eq_value`, `CoordinateTransform.lsbStages_natAbs_le`: exact
  Kronecker-product invariant, agreement with `value` at full depth, and `ℓ₁`-norm growth bound.

## References

An iterative implementation invariant for [AlmanWilliams2026, Section 2.4.1]. The coefficients
are those of the existing encoding API, adapted from Anthropic, PBC's formal source at
`16a5ce41304fcdaea4e0be7c132e1c361dc26da5`. This module defines mathematical arrays and sums,
not a separate machine or an instruction-counting semantics.
-/

@[expose] public section

open Cslib.ForMathlib.Finset (abs_sum_mul_le)

namespace Cslib.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform

open Finset

/-- Product of `j` coefficients, reading prefix digits from least significant to most
significant. Values at noncanonical indices are harmless; clients use indices below the powers. -/
def weight (c : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | j + 1, p, v => weight c j (p / 10) (v / 7) * c (p % 10) (v % 7)

/-- Value at transformed prefix `p` and original suffix `r`. The remaining suffix has `k`
base-seven digits; the original input index is `v * 7^k + r`. -/
def value (c : ℕ → ℕ → ℤ) (j k : ℕ) (a : ℕ → ℤ) (p r : ℕ) : ℤ :=
  ∑ v ∈ range (7 ^ j), weight c j p v * a (v * 7 ^ k + r)

private theorem sum_blocks (m n : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (m * n), f i = ∑ q ∈ range m, ∑ s ∈ range n, f (q * n + s) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

/-- At the initial stage no coordinate is transformed, so the entry is the input itself. -/
theorem value_zero (c : ℕ → ℕ → ℤ) (k : ℕ) (a : ℕ → ℤ) (p r : ℕ) :
    value c 0 k a p r = a r := by
  simp [value, weight]

/-- The next array entry uses seven already shared values. This is the exact algebraic
invariant of the mixed-radix native loop. -/
theorem value_step (c : ℕ → ℕ → ℤ) (j k : ℕ) (a : ℕ → ℤ) (p r : ℕ)
    {t : ℕ} (ht : t < 10) :
    value c (j + 1) k a (p * 10 + t) r =
      ∑ s ∈ range 7, c t s * value c j (k + 1) a p (s * 7 ^ k + r) := by
  simp only [value, pow_succ, sum_blocks]
  rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  have hs7 := mem_range.mp hs
  simp only [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  simp only [weight, show (p * 10 + t) / 10 = p by omega, show (q * 7 + s) / 7 = q by omega,
    Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hs7, zero_add]
  rw [show (q * 7 + s) * 7 ^ k + r = q * (7 ^ k * 7) + (s * 7 ^ k + r) by ring]; ring

/-- Each prefix product has absolute value at most one. -/
theorem abs_weight_le {c : ℕ → ℕ → ℤ} (hc : ∀ t < 10, ∀ s < 7, |c t s| ≤ 1)
    (j p v : ℕ) : |weight c j p v| ≤ 1 := by
  induction j generalizing p v with
  | zero => simp [weight]
  | succ j ih =>
    rw [weight, abs_mul]
    exact (mul_le_mul (ih _ _) (hc _ (Nat.mod_lt _ (by decide)) _
      (Nat.mod_lt _ (by decide))) (abs_nonneg _) (by decide : (0 : ℤ) ≤ 1)).trans
        (by norm_num)

/-- Intermediate transformed values are bounded from the original input values. -/
theorem abs_value_le {c : ℕ → ℕ → ℤ} (hc : ∀ t < 10, ∀ s < 7, |c t s| ≤ 1)
    (j k p r : ℕ) {a : ℕ → ℤ} {A : ℤ}
    (ha : ∀ v < 7 ^ j, |a (v * 7 ^ k + r)| ≤ A) :
    |value c j k a p r| ≤ (7 ^ j : ℕ) * A := by
  exact (abs_sum_mul_le (range (7 ^ j)) (fun v _ => abs_weight_le hc j p v)
    (fun v hv => ha v (mem_range.mp hv))).trans_eq (by simp)

/-- Input bounds suffice for every shared intermediate value, including all depths and all
prefixes. Only the original input segment is used in this estimate. -/
theorem abs_value_le_of_input {c : ℕ → ℕ → ℤ}
    (hc : ∀ t < 10, ∀ s < 7, |c t s| ≤ 1) {L j k : ℕ} (hjk : j + k = L)
    (p r : ℕ) (hr : r < 7 ^ k) {a : ℕ → ℤ} {A : ℤ}
    (ha : ∀ i < 7 ^ L, |a i| ≤ A) : |value c j k a p r| ≤ (7 ^ j : ℕ) * A := by
  refine abs_value_le hc j k p r fun v hv => ha _ ?_
  have hprod := Nat.mul_le_mul_right (7 ^ k) (Nat.succ_le_of_lt hv)
  rw [← hjk, pow_add]; nlinarith only [hprod, hr]

private theorem index_cons {b L : ℕ} (s : Fin b) (u : Fin L → Fin b) :
    (finFunctionFinEquiv (Fin.cons s u) : ℕ) = s.val + b * (finFunctionFinEquiv u : ℕ) := by
  sum_ring [finFunctionFinEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, pow_zero, Fin.val_succ, pow_succ]

/-- Digitwise coefficients as a total flat table. Only the first ten rows and seven columns
are read by the transform. -/
def table (c : Fin 10 → Fin 7 → ℤ) (t s : ℕ) : ℤ :=
  c ⟨t % 10, Nat.mod_lt _ (by decide)⟩ ⟨s % 7, Nat.mod_lt _ (by decide)⟩

/-- Flat prefix weights are exactly the product of the original coordinate coefficients.
`finFunctionFinEquiv` supplies the existing Mathlib digit numbering, least significant first. -/
theorem weight_index (c : Fin 10 → Fin 7 → ℤ) {L : ℕ}
    (τ : Fin L → Fin 10) (u : Fin L → Fin 7) :
    weight (table c) L (finFunctionFinEquiv τ) (finFunctionFinEquiv u) =
      ∏ i, c (τ i) (u i) := by
  induction L with
  | zero => simp [weight]
  | succ L ih =>
    rw [← Fin.cons_self_tail τ, ← Fin.cons_self_tail u, index_cons, index_cons, weight]
    set a := (finFunctionFinEquiv (Fin.tail τ) : ℕ)
    set b := (finFunctionFinEquiv (Fin.tail u) : ℕ)
    rw [show ((τ 0).val + 10 * a) / 10 = a by omega, show ((u 0).val + 7 * b) / 7 = b by omega,
      show ((τ 0).val + 10 * a) % 10 = (τ 0).val by omega,
      show ((u 0).val + 7 * b) % 7 = (u 0).val by omega, ih, Fin.prod_univ_succ]
    simp only [table, Nat.mod_eq_of_lt (τ 0).isLt, Nat.mod_eq_of_lt (u 0).isLt,
      Fin.cons_zero, Fin.cons_succ]
    exact mul_comm _ _

/-- At the final stage the flat transform is the tensor encoding sum on digit strings.
The input array is supplied explicitly by its values at Mathlib's numbered string positions. -/
theorem value_final (c : Fin 10 → Fin 7 → ℤ) (L : ℕ)
    (a : (Fin L → Fin 7) → ℤ) (arr : ℕ → ℤ)
    (harr : ∀ u, arr (finFunctionFinEquiv u) = a u) (τ : Fin L → Fin 10) :
    value (table c) L 0 arr (finFunctionFinEquiv τ) 0 =
      ∑ u, a u * ∏ i, c (τ i) (u i) := by
  simp only [value, pow_zero, mul_one, add_zero]
  rw [← Fin.sum_univ_eq_sum_range]
  rw [← (finFunctionFinEquiv (m := 7) (n := L)).sum_comp]
  apply sum_congr rfl
  intro u _
  rw [weight_index, harr, mul_comm]

/-- The mixed-radix stage fits into a buffer of `10^(j+k)` entries. -/
theorem stageSize_le (j k : ℕ) : 10 ^ j * 7 ^ k ≤ 10 ^ (j + k) := by
  rw [pow_add]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 7 ≤ 10) k)

/-- Even charging every one of the `L` stages at the maximum array size gives only
`L * 10^L` cells. This is a combinatorial bound; native loop and arithmetic costs are separate. -/
theorem total_stageSize_le (L : ℕ) :
    ∑ j ∈ range L, 10 ^ (j + 1) * 7 ^ (L - (j + 1)) ≤ L * 10 ^ L := by
  calc
    _ ≤ ∑ _j ∈ range L, 10 ^ L := sum_le_sum fun j hj => by
      simpa only [Nat.add_sub_of_le (mem_range.mp hj)] using stageSize_le (j + 1) (L - (j + 1))
    _ = _ := by simp

/-! ### Least-significant-first multi-stage Kronecker butterfly -/

/-- One least-significant-first Kronecker butterfly stage mapping radix `inR` to `outR` at digit
position `t` (stride `outR ^ t`). -/
def lsbStage (inR outR : ℕ) (c : ℕ → ℕ → ℤ) (t : ℕ) (a : ℕ → ℤ) (idx : ℕ) : ℤ :=
  let stride := outR ^ t
  let lo := idx % stride
  let q := idx / stride
  ∑ d ∈ range inR, c (q % outR) d * a ((q / outR * inR + d) * stride + lo)

/-- Iterating `t` least-significant-first Kronecker stages `0, 1, …, t - 1`. -/
def lsbStages (inR outR : ℕ) (c : ℕ → ℕ → ℤ) : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, a => a
  | t + 1, a => lsbStage inR outR c t (lsbStages inR outR c t a)

/-- Explicit evaluation of `lsbStage` at a decomposed index `(hi * outR + d) * outR ^ t + lo`. -/
theorem lsbStage_at_triple {inR outR : ℕ} (c : ℕ → ℕ → ℤ) (a : ℕ → ℤ) (t hi d lo : ℕ)
    (hd : d < outR) (hlo : lo < outR ^ t) :
    lsbStage inR outR c t a ((hi * outR + d) * outR ^ t + lo) =
      ∑ s ∈ range inR, c d s * a ((hi * inR + s) * outR ^ t + lo) := by
  have hmod_s : ((hi * outR + d) * outR ^ t + lo) % outR ^ t = lo := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlo]
  have hdiv_s : ((hi * outR + d) * outR ^ t + lo) / outR ^ t = hi * outR + d :=
    Nat.mul_add_div_of_lt _ hlo
  have hmod_o : (hi * outR + d) % outR = d := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd]
  have hdiv_o : (hi * outR + d) / outR = hi := Nat.mul_add_div_of_lt _ hd
  simp only [lsbStage, hmod_s, hdiv_s, hmod_o, hdiv_o]

private theorem digit_add_mul_pow_right {b t r : ℕ} (hb : 0 < b) (hr : r < t) (d u : ℕ) :
    (d * b ^ t + u) / b ^ r % b = u / b ^ r % b := by
  have hsplit : d * b ^ t + u = u + (d * b ^ (t - r - 1) * b) * b ^ r := by
    have : b ^ t = b ^ (t - r - 1) * b * b ^ r := by
      rw [← pow_succ, ← pow_add, show t - r - 1 + 1 + r = t by omega]
    rw [this]
    ring
  rw [hsplit, Nat.add_mul_div_right _ _ (Nat.pow_pos hb), Nat.add_mul_mod_self_right]

/-- Exact Kronecker-product invariant after `t` least-significant-first stages. -/
theorem lsbStages_spec (inR outR : ℕ)
    (c : ℕ → ℕ → ℤ) (t : ℕ) (a : ℕ → ℤ) (hi lo : ℕ) (hlo : lo < outR ^ t) :
    lsbStages inR outR c t a (hi * outR ^ t + lo) =
      ∑ u ∈ range (inR ^ t),
        (∏ r : Fin t, c (lo / outR ^ r.val % outR) (u / inR ^ r.val % inR)) *
          a (hi * inR ^ t + u) := by
  induction t generalizing hi lo with
  | zero =>
    have hlo0 : lo = 0 := by simpa using hlo
    subst hlo0
    simp [lsbStages]
  | succ t ih =>
    have hout : 0 < outR := Nat.pos_of_ne_zero fun h => by simp [h] at hlo
    set d' := lo / outR ^ t
    set lo0 := lo % outR ^ t
    have hd'_lt : d' < outR := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hout), ← pow_succ']
      exact hlo
    have hlo0_lt : lo0 < outR ^ t := Nat.mod_lt _ (Nat.pow_pos hout)
    have hlo_eq : d' * outR ^ t + lo0 = lo := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod lo (outR ^ t)
    have hdecomp : hi * outR ^ (t + 1) + lo = (hi * outR + d') * outR ^ t + lo0 := by
      rw [← hlo_eq, pow_succ]
      ring
    rw [lsbStages, hdecomp, lsbStage_at_triple c _ t hi d' lo0 hd'_lt hlo0_lt]
    rw [pow_succ', sum_blocks]
    refine sum_congr rfl fun d hd => ?_
    have hd_lt : d < inR := mem_range.mp hd
    have hin : 0 < inR := Nat.lt_of_le_of_lt (Nat.zero_le d) hd_lt
    rw [ih (hi * inR + d) lo0 hlo0_lt, mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have hu_lt : u < inR ^ t := mem_range.mp hu
    have haddr : (hi * inR + d) * inR ^ t + u = hi * (inR * inR ^ t) + (d * inR ^ t + u) := by
      ring
    rw [haddr, ← mul_assoc, Fin.prod_univ_castSucc, mul_comm (c d' d)]
    congr 1
    refine congrArg₂ (· * ·) (prod_congr rfl fun r _ => ?_) ?_
    · simp only [Fin.val_castSucc, ← hlo_eq, digit_add_mul_pow_right hout r.isLt,
        digit_add_mul_pow_right hin r.isLt]
    · simp only [Fin.val_last, Nat.mul_add_div_of_lt _ hu_lt, Nat.mod_eq_of_lt hd_lt,
        show lo / outR ^ t % outR = d' from Nat.mod_eq_of_lt hd'_lt]

/-- Full-depth (`t = L`) evaluation of `lsbStages`. -/
theorem lsbStages_full (inR outR : ℕ)
    (c : ℕ → ℕ → ℤ) (L : ℕ) (a : ℕ → ℤ) (idx : ℕ) (hidx : idx < outR ^ L) :
    lsbStages inR outR c L a idx =
      ∑ u ∈ range (inR ^ L),
        (∏ r : Fin L, c (idx / outR ^ r.val % outR) (u / inR ^ r.val % inR)) * a u := by
  simpa only [Nat.zero_mul, Nat.zero_add] using lsbStages_spec inR outR c L a 0 idx hidx

private theorem weight_eq_prod (c : ℕ → ℕ → ℤ) (j p v : ℕ) :
    weight c j p v = ∏ r : Fin j, c (p / 10 ^ r.val % 10) (v / 7 ^ r.val % 7) := by
  induction j generalizing p v with
  | zero => simp [weight]
  | succ j ih =>
    rw [weight, ih, Fin.prod_univ_succ, mul_comm]
    congr 1
    · simp
    · refine prod_congr rfl fun r _ => ?_
      simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul]

/-- At full depth `L`, the least-significant-first butterfly `lsbStages 7 10` agrees with the
most-significant-first `CoordinateTransform.value`. -/
theorem lsbStages_eq_value (c : ℕ → ℕ → ℤ) (L : ℕ) (a : ℕ → ℤ) (idx : ℕ)
    (hidx : idx < 10 ^ L) :
    lsbStages 7 10 c L a idx = value c L 0 a idx 0 := by
  rw [lsbStages_full 7 10 c L a idx hidx, value]
  refine sum_congr rfl fun u _ => ?_
  simp only [pow_zero, mul_one, add_zero, weight_eq_prod]

/-- Row-`ℓ₁` magnitude growth bound across `t` stages of `lsbStages`. -/
theorem lsbStages_natAbs_le (inR outR : ℕ) (c : ℕ → ℕ → ℤ) (R1 : ℕ)
    (hR1 : ∀ d' < outR, ∑ d ∈ range inR, (c d' d).natAbs ≤ R1)
    (L t : ℕ) (a : ℕ → ℤ) (B : ℕ) (ha : ∀ i < inR ^ L, (a i).natAbs ≤ B)
    (ht : t ≤ L) (idx : ℕ) (hidx : idx < inR ^ (L - t) * outR ^ t) :
    (lsbStages inR outR c t a idx).natAbs ≤ R1 ^ t * B := by
  induction t generalizing idx with
  | zero =>
    simp only [Nat.sub_zero, pow_zero, mul_one] at hidx
    simpa only [lsbStages, pow_zero, one_mul] using ha idx hidx
  | succ t ih =>
    have hout : 0 < outR := Nat.pos_of_ne_zero fun h => by simp [h] at hidx
    rw [lsbStages, lsbStage]
    have hpow : 0 < outR ^ t := Nat.pow_pos hout
    have hq : idx / outR ^ t < inR ^ (L - (t + 1)) * outR := by
      rw [Nat.div_lt_iff_lt_mul hpow]
      simpa only [pow_succ', Nat.mul_assoc] using hidx
    have hhi : idx / outR ^ t / outR < inR ^ (L - (t + 1)) :=
      (Nat.div_lt_iff_lt_mul hout).mpr hq
    have hsum :
        (∑ d ∈ range inR, c (idx / outR ^ t % outR) d *
            lsbStages inR outR c t a
              ((idx / outR ^ t / outR * inR + d) * outR ^ t + idx % outR ^ t)).natAbs ≤
          ∑ d ∈ range inR, (c (idx / outR ^ t % outR) d).natAbs * (R1 ^ t * B) := by
      refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
      rw [Int.natAbs_mul]
      refine Nat.mul_le_mul_left _ (ih (by omega) _ ?_)
      have hhi_in : idx / outR ^ t / outR * inR + d < inR ^ (L - t) := by
        rw [show L - t = L - (t + 1) + 1 by omega, pow_succ]
        have := Nat.mul_le_mul_right inR hhi
        have := mem_range.mp hd
        nlinarith
      have hlo : idx % outR ^ t < outR ^ t := Nat.mod_lt _ hpow
      have := Nat.mul_le_mul_right (outR ^ t) hhi_in
      nlinarith
    refine hsum.trans ?_
    rw [← sum_mul, pow_succ, Nat.mul_comm (R1 ^ t) R1, Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (hR1 _ (Nat.mod_lt _ hout))

end Cslib.Algorithms.MatrixMultiplication.Schonhage.CoordinateTransform
