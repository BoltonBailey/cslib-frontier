/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Foundations.Data.List.Blocks
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sylvester Sequence Arithmetic and LP-Dual Weights for Online Bin Packing

Defines the Sylvester sequence `2, 3, 7, 43, 1807, 3263443, ...` (`sylvester`), minimal and
arbitrary-capacity item sizes (`sylvesterCap`, `sylvesterSize`, `sylvesterCapSize`), LP-dual item
weights, phase multipliers, and rational bound constants (`sylvesterIdxWeight`, `sylvesterWeight`,
`sylvesterPhaseMult`, `sylvesterNum`, `sylvesterDen`, `sylvesterOptCount`), their telescoping and
feasibility identities, and exact numerical evaluations for `k = 2, …, 6`.

## Main definitions

- `Cslib.Algorithms.Lean.BinPacking.sylvester`, `Cslib.Algorithms.Lean.BinPacking.sylvesterPred`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterCap`, `Cslib.Algorithms.Lean.BinPacking.sylvesterSize`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterCapSize`: Sylvester sequence, minimal capacities, and
  phase item sizes.
- `Cslib.Algorithms.Lean.BinPacking.sylvesterIdxWeight`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterWeight`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterPhaseMult`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterNum`, `Cslib.Algorithms.Lean.BinPacking.sylvesterDen`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterOptCount`: LP-dual weights, phase multipliers, exact
  rational bound constants, and optimal phase bin counts.

## Main results

- `Cslib.Algorithms.Lean.BinPacking.sum_sylvesterSize_Ico`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterPred_mul_sum_sylvesterSize_le`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterPred_mul_sum_sylvesterCapSize_le`: telescoping sum
  and optimal-bin feasibility for minimal and arbitrary capacities `C ≥ k * sylvesterPred k`.
- `Cslib.Algorithms.Lean.BinPacking.sum_sylvesterPhaseMult`,
  `Cslib.Algorithms.Lean.BinPacking.sum_sylvesterPhaseMult_mul_optCount`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterDen_pos`: phase-multiplier identities and positivity.
- `Cslib.Algorithms.Lean.BinPacking.sylvesterCap_two`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterNum_six`,
  `Cslib.Algorithms.Lean.BinPacking.sylvesterDen_six`: exact evaluations for `k = 2, …, 6`.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.BinPacking

public section

/-! ### 1. Sylvester Sequence and Item Sizes -/

/-- The Sylvester sequence `t₀ = 2`, `t_{i+1} = (tᵢ - 1) * tᵢ + 1`:
`2, 3, 7, 43, 1807, 3263443, ...`. -/
@[expose] def sylvester : ℕ → ℕ
  | 0 => 2
  | i + 1 => (sylvester i - 1) * sylvester i + 1

/-- Predecessor of the `i`-th Sylvester number (`tᵢ - 1`): `1, 2, 6, 42, 1806, 3263442, ...`. -/
@[expose] def sylvesterPred (i : ℕ) : ℕ :=
  sylvester i - 1

/-- Minimal integer bin capacity for the `k`-phase Sylvester adversary (`sylvesterPred k - 1`):
`5` (`k = 2`), `41` (`k = 3`), `1805` (`k = 4`), `3263441` (`k = 5`),
`10650056950805` (`k = 6`). -/
@[expose] def sylvesterCap (k : ℕ) : ℕ :=
  sylvesterPred k - 1

/-- Exact-division item size for phase index `i < k` at minimal capacity `sylvesterCap k`. -/
@[expose] def sylvesterSize (k i : ℕ) : ℕ :=
  sylvesterPred k / sylvester i

/-- Arbitrary-capacity item size `C / sylvester i + 1` for phase index `i`. -/
@[expose] def sylvesterCapSize (C i : ℕ) : ℕ :=
  C / sylvester i + 1

/-- Every Sylvester number is at least `2`. -/
theorem two_le_sylvester (i : ℕ) : 2 ≤ sylvester i := by
  induction i with
  | zero => decide
  | succ i ih =>
    have h1 : 1 ≤ sylvester i - 1 := by omega
    simp only [sylvester]
    nlinarith

/-- `sylvesterPred i` is strictly positive for every `i`. -/
theorem sylvesterPred_pos (i : ℕ) : 0 < sylvesterPred i := by
  have := two_le_sylvester i
  unfold sylvesterPred
  omega

/-- `sylvesterPred i + 1 = sylvester i`. -/
theorem sylvesterPred_add_one (i : ℕ) : sylvesterPred i + 1 = sylvester i := by
  have := two_le_sylvester i
  unfold sylvesterPred
  omega

/-- Recurrence `sylvesterPred (i + 1) = sylvesterPred i * sylvester i`. -/
theorem sylvesterPred_succ (i : ℕ) :
    sylvesterPred (i + 1) = sylvesterPred i * sylvester i := by
  simp [sylvesterPred, sylvester]

scoped grind_pattern two_le_sylvester => sylvester i
scoped grind_pattern sylvesterPred_pos => sylvesterPred i
scoped grind_pattern sylvesterPred_add_one => sylvesterPred i

/-- `sylvester` is strictly increasing. -/
theorem sylvester_strictMono : StrictMono sylvester :=
  strictMono_nat_of_lt_succ fun i => by
    have := two_le_sylvester i
    have : 1 ≤ sylvester i - 1 := by omega
    simp only [sylvester]
    nlinarith

/-- `sylvesterPred i` divides `sylvesterPred j` whenever `i ≤ j`. -/
theorem sylvesterPred_dvd_sylvesterPred {i j : ℕ} (hij : i ≤ j) :
    sylvesterPred i ∣ sylvesterPred j := by
  induction j, hij using Nat.le_induction with
  | base => exact dvd_refl _
  | succ m _ ih => exact sylvesterPred_succ m ▸ dvd_mul_of_dvd_left ih _

/-- `sylvester i` divides `sylvesterPred k` whenever `i < k`. -/
theorem sylvester_dvd_sylvesterPred {i k : ℕ} (hik : i < k) :
    sylvester i ∣ sylvesterPred k :=
  dvd_trans (sylvesterPred_succ i ▸ dvd_mul_left _ _) (sylvesterPred_dvd_sylvesterPred hik)

/-- Exact product identity `sylvester i * sylvesterSize k i = sylvesterPred k` for `i < k`. -/
theorem sylvester_mul_sylvesterSize {k i : ℕ} (hik : i < k) :
    sylvester i * sylvesterSize k i = sylvesterPred k :=
  Nat.mul_div_cancel' (sylvester_dvd_sylvesterPred hik)

/-- Every phase item size `sylvesterSize k i` (`i < k`) is positive. -/
theorem sylvesterSize_pos {k i : ℕ} (hik : i < k) : 0 < sylvesterSize k i :=
  Nat.pos_of_mul_pos_left (a := sylvester i)
    (sylvester_mul_sylvesterSize hik ▸ sylvesterPred_pos k)

/-- `sylvesterCap k + 1 = sylvesterPred k` for `k ≥ 1`. -/
theorem sylvesterCap_add_one {k : ℕ} (hk : 1 ≤ k) :
    sylvesterCap k + 1 = sylvesterPred k := by
  have : 2 ≤ sylvesterPred k :=
    Nat.le_of_dvd (sylvesterPred_pos k) (sylvesterPred_dvd_sylvesterPred hk)
  unfold sylvesterCap
  omega

/-- Every minimal-capacity item size fits in a bin of capacity `sylvesterCap k` (`k ≥ 1`). -/
theorem sylvesterSize_le_cap {k i : ℕ} (hk : 1 ≤ k) (hik : i < k) :
    sylvesterSize k i ≤ sylvesterCap k := by
  have := two_le_sylvester i
  have := sylvesterSize_pos hik
  have := sylvester_mul_sylvesterSize hik
  have := sylvesterCap_add_one hk
  nlinarith

/-- Minimal-capacity item sizes `sylvesterSize k i` strictly decrease with `i < k`. -/
theorem sylvesterSize_strictAnti {k i j : ℕ} (hij : i < j) (hjk : j < k) :
    sylvesterSize k j < sylvesterSize k i := by
  have := sylvester_strictMono hij
  have := sylvesterSize_pos hjk
  have := sylvester_mul_sylvesterSize (lt_trans hij hjk)
  have := sylvester_mul_sylvesterSize hjk
  nlinarith

/-- Adjacent size ratio inequality: `sylvesterSize k (i + 1) * sylvesterPred i ≤ sylvesterSize k i`.
-/
theorem sylvesterSize_step_le {k i : ℕ} (hi : i + 1 < k) :
    sylvesterSize k (i + 1) * sylvesterPred i ≤ sylvesterSize k i := by
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.mul_pos (by grind) (by grind) :
    0 < sylvester i * sylvester (i + 1))
  have h1 := sylvester_mul_sylvesterSize (lt_trans (Nat.lt_succ_self i) hi)
  have h2 := sylvester_mul_sylvesterSize hi
  have h3 := sylvesterPred_succ i
  have h4 : sylvesterPred (i + 1) ≤ sylvester (i + 1) := by grind
  nlinarith

private theorem sylvesterPred_mul_sum_sylvesterSize_add_one {k p : ℕ} (hp : p ≤ k) :
    sylvesterPred p * ((∑ i ∈ Finset.Ico p k, sylvesterSize k i) + 1) = sylvesterPred k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hp
  induction d generalizing p with
  | zero =>
    obtain rfl : p = k := by omega
    simp
  | succ d ih =>
    have hlt : p < k := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt, add_assoc]
    refine Nat.eq_of_mul_eq_mul_left (by grind : 0 < sylvester p) ?_
    have hih := ih (p := p + 1) (by omega) (by omega)
    have hmul := sylvester_mul_sylvesterSize hlt
    have hsucc := sylvesterPred_succ p
    have hadd := sylvesterPred_add_one p
    calc
      sylvester p * (sylvesterPred p *
          (sylvesterSize k p + ((∑ i ∈ Finset.Ico (p + 1) k, sylvesterSize k i) + 1)))
          = sylvesterPred p * (sylvester p * sylvesterSize k p) +
              sylvesterPred (p + 1) *
                ((∑ i ∈ Finset.Ico (p + 1) k, sylvesterSize k i) + 1) := by
            rw [hsucc]
            ring
      _ = sylvesterPred p * sylvesterPred k + sylvesterPred k := by rw [hmul, hih]
      _ = sylvester p * sylvesterPred k := by
            rw [← hadd]
            ring

/-- Telescoping Sylvester sum: `(∑ i ∈ Ico p k, sylvesterSize k i) + 1 = m_k / m_p`. -/
theorem sum_sylvesterSize_Ico {k p : ℕ} (hp : p ≤ k) :
    (∑ i ∈ Finset.Ico p k, sylvesterSize k i) + 1 = sylvesterPred k / sylvesterPred p :=
  Nat.eq_div_of_mul_eq_right (by grind) (sylvesterPred_mul_sum_sylvesterSize_add_one hp)

/-- Packing feasibility for the optimal phase-`p` bin at minimal capacity `sylvesterCap k`. -/
theorem sylvesterPred_mul_sum_sylvesterSize_le {k p : ℕ} (hp : p < k) :
    sylvesterPred p * (∑ i ∈ Finset.Ico p k, sylvesterSize k i) ≤ sylvesterCap k := by
  have htele := sylvesterPred_mul_sum_sylvesterSize_add_one (Nat.le_of_lt hp)
  have hcap := sylvesterCap_add_one (by omega : 1 ≤ k)
  rw [Nat.mul_add, mul_one] at htele
  grind

/-- Overflow property for arbitrary-capacity items: `sylvester i` copies exceed `C`. -/
theorem lt_sylvester_mul_sylvesterCapSize (C i : ℕ) :
    C < sylvester i * sylvesterCapSize C i :=
  Nat.lt_mul_div_succ C (by grind)

/-- At minimal capacity `C = sylvesterCap k`, `sylvesterCapSize` coincides with `sylvesterSize`. -/
theorem sylvesterCapSize_sylvesterCap {k i : ℕ} (hk : 1 ≤ k) (hik : i < k) :
    sylvesterCapSize (sylvesterCap k) i = sylvesterSize k i := by
  have hmul := sylvester_mul_sylvesterSize hik
  have hcap := sylvesterCap_add_one hk
  have hpos := sylvesterSize_pos hik
  have hti := two_le_sylvester i
  have hdiv : sylvesterCap k / sylvester i = sylvesterSize k i - 1 :=
    Nat.div_eq_of_lt_le (by nlinarith [Nat.sub_add_cancel hpos])
      (by nlinarith [Nat.sub_add_cancel hpos])
  unfold sylvesterCapSize
  omega

/-- Adjacent ratio inequality for arbitrary-capacity items when `sylvesterPred k ≤ C`. -/
theorem sylvesterCapSize_step_le {k C i : ℕ} (hC : sylvesterPred k ≤ C) (hi : i + 1 < k) :
    sylvesterCapSize C (i + 1) * sylvesterPred i ≤ sylvesterCapSize C i := by
  have hm2 : sylvesterPred (i + 2) ≤ C :=
    le_trans (Nat.le_of_dvd (sylvesterPred_pos k) (sylvesterPred_dvd_sylvesterPred hi)) hC
  have hq_ge : sylvesterPred (i + 1) ≤ C / sylvester (i + 1) :=
    (Nat.le_div_iff_mul_le (by grind)).mpr (sylvesterPred_succ (i + 1) ▸ hm2)
  have hrem_le : (sylvesterPred i - 1) * sylvester i ≤ C / sylvester (i + 1) :=
    le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (sylvesterPred_succ i ▸ hq_ge)
  have ht_rec : sylvester (i + 1) = sylvesterPred i * sylvester i + 1 := by
    simp [sylvester, sylvesterPred]
  have hdiv_le : (C / sylvester (i + 1)) * sylvesterPred i + (sylvesterPred i - 1) ≤
      C / sylvester i :=
    (Nat.le_div_iff_mul_le (by grind)).mpr
      (by nlinarith [Nat.div_mul_le_self C (sylvester (i + 1))])
  have hsub : (sylvesterPred i - 1) + 1 = sylvesterPred i :=
    Nat.sub_add_cancel (sylvesterPred_pos i)
  unfold sylvesterCapSize
  nlinarith

/-- Arbitrary-capacity item sizes `sylvesterCapSize C i` strictly decrease for `i < k`
when `sylvesterPred k ≤ C`. -/
theorem sylvesterCapSize_strictAnti {k C i j : ℕ} (hC : sylvesterPred k ≤ C)
    (hij : i < j) (hjk : j < k) :
    sylvesterCapSize C j < sylvesterCapSize C i := by
  have hstep : ∀ m, m + 1 < k → sylvesterCapSize C (m + 1) < sylvesterCapSize C m := by
    intro m hm
    cases m with
    | zero =>
      have : 6 ≤ C := le_trans (Nat.le_of_dvd (sylvesterPred_pos k)
        (sylvesterPred_dvd_sylvesterPred hm)) hC
      simp only [sylvesterCapSize, sylvester]
      omega
    | succ m' =>
      have : 2 ≤ sylvesterPred (m' + 1) :=
        Nat.le_of_dvd (sylvesterPred_pos _) (sylvesterPred_dvd_sylvesterPred (Nat.succ_pos m'))
      have := sylvesterCapSize_step_le hC hm
      have : 0 < sylvesterCapSize C (m' + 2) := Nat.succ_pos _
      nlinarith
  induction j, hij using Nat.le_induction with
  | base => exact hstep i hjk
  | succ m _ ih => exact lt_trans (hstep m hjk) (ih (by omega))

/-- Optimal phase-`p` bin feasibility for arbitrary capacities `C ≥ k * sylvesterPred k`. -/
theorem sylvesterPred_mul_sum_sylvesterCapSize_le {k C p : ℕ}
    (hC : k * sylvesterPred k ≤ C) (hp : p < k) :
    sylvesterPred p * (∑ i ∈ Finset.Ico p k, sylvesterCapSize C i) ≤ C := by
  refine Nat.le_of_mul_le_mul_left ?_ (sylvesterPred_pos k)
  have hsum_split : ∑ i ∈ Finset.Ico p k, sylvesterCapSize C i =
      (∑ i ∈ Finset.Ico p k, C / sylvester i) + (k - p) := by
    simp only [sylvesterCapSize, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul, Nat.cast_id, mul_one]
  have hterm_le : sylvesterPred k * (∑ i ∈ Finset.Ico p k, C / sylvester i) ≤
      (∑ i ∈ Finset.Ico p k, sylvesterSize k i) * C := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← sylvester_mul_sylvesterSize (Finset.mem_Ico.mp hi).2, mul_comm (sylvester i), mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le C (sylvester i))
  have htele := sylvesterPred_mul_sum_sylvesterSize_add_one (Nat.le_of_lt hp)
  have hkp_le : (k - p) * sylvesterPred k ≤ C :=
    le_trans (Nat.mul_le_mul_right _ (Nat.sub_le k p)) hC
  rw [hsum_split]
  nlinarith

/-- Every arbitrary-capacity phase item `sylvesterCapSize C i` (`i < k`) fits in `C`
whenever `k * sylvesterPred k ≤ C`. -/
theorem sylvesterCapSize_le_cap {k C i : ℕ} (hC : k * sylvesterPred k ≤ C) (hi : i < k) :
    sylvesterCapSize C i ≤ C :=
  le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.left_mem_Ico.mpr hi))
    (le_trans (Nat.le_mul_of_pos_left _ (sylvesterPred_pos i))
      (sylvesterPred_mul_sum_sylvesterCapSize_le hC hi))

/-! ### 2. Dual Weights, Phase Multipliers, and Rational Bound Constants -/

/-- Dual weight assigned to the `i`-th item size in the `k`-phase Sylvester instance:
`∏ j ∈ Ico i (k - 1), sylvesterPred j`. -/
@[expose] def sylvesterIdxWeight (k i : ℕ) : ℕ :=
  ∏ j ∈ Finset.Ico i (k - 1), sylvesterPred j

/-- Weight function on item sizes `a : ℕ` for the minimal-capacity `k`-phase Sylvester instance. -/
@[expose] def sylvesterWeight (k a : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, if a = sylvesterSize k i then sylvesterIdxWeight k i else 0

/-- Dual phase multiplier `λ_k p` on the number of bins after phase `p`. -/
@[expose] def sylvesterPhaseMult (k p : ℕ) : ℕ :=
  match p with
  | 0 => sylvesterIdxWeight k 0
  | p' + 1 => sylvesterIdxWeight k p'

/-- Exact integer numerator of the `k`-phase Sylvester competitive-ratio lower bound. -/
@[expose] def sylvesterNum (k : ℕ) : ℕ :=
  sylvesterPred (k - 1) * ∑ i ∈ Finset.range k, sylvesterIdxWeight k i

/-- Exact integer denominator of the `k`-phase Sylvester competitive-ratio lower bound. -/
@[expose] def sylvesterDen (k : ℕ) : ℕ :=
  ∑ p ∈ Finset.range k, sylvesterPhaseMult k p * (sylvesterPred (k - 1) / sylvesterPred p)

/-- Exact optimal bin count for `sylvesterPrefix k r p`: `(m_{k-1} / m_p) * r`. -/
@[expose] def sylvesterOptCount (k r p : ℕ) : ℕ :=
  (sylvesterPred (k - 1) / sylvesterPred p) * r

/-- Every dual item weight `sylvesterIdxWeight k i` is strictly positive. -/
theorem sylvesterIdxWeight_pos (k i : ℕ) : 0 < sylvesterIdxWeight k i :=
  Finset.prod_pos fun j _ => sylvesterPred_pos j

/-- Step recurrence `sylvesterIdxWeight k i = sylvesterPred i * sylvesterIdxWeight k (i + 1)`. -/
theorem sylvesterIdxWeight_succ {k i : ℕ} (hi : i + 1 < k) :
    sylvesterIdxWeight k i = sylvesterPred i * sylvesterIdxWeight k (i + 1) :=
  Finset.prod_eq_prod_Ico_succ_bot (show i < k - 1 by omega) _

/-- Smaller-index weights are multiples of larger-index weights. -/
theorem sylvesterIdxWeight_dvd {k j i : ℕ} (hji : j ≤ i) (hik : i < k) :
    sylvesterIdxWeight k i ∣ sylvesterIdxWeight k j := by
  induction i, hji using Nat.le_induction with
  | base => exact dvd_refl _
  | succ m _ ih =>
    have hstep : sylvesterIdxWeight k (m + 1) ∣ sylvesterIdxWeight k m := by
      rw [sylvesterIdxWeight_succ hik]
      exact dvd_mul_left _ _
    exact dvd_trans hstep (ih (by omega))

/-- Telescoping identity for the phase multipliers:
`∑ j ∈ range (p + 1), sylvesterPhaseMult k j = sylvesterPred p * sylvesterIdxWeight k p`. -/
theorem sum_sylvesterPhaseMult {k p : ℕ} (hp : p < k) :
    ∑ j ∈ Finset.range (p + 1), sylvesterPhaseMult k j =
      sylvesterPred p * sylvesterIdxWeight k p := by
  induction p with
  | zero => simp [sylvesterPhaseMult, sylvesterPred, sylvester]
  | succ p ih =>
    rw [Finset.sum_range_succ, ih (by omega), sylvesterPhaseMult]
    have := sylvesterPred_add_one p
    have := sylvesterPred_succ p
    have := sylvesterIdxWeight_succ hp
    nlinarith

/-- Weighted sum of optimal phase bin counts equals `sylvesterDen k * r`. -/
theorem sum_sylvesterPhaseMult_mul_optCount (k r : ℕ) :
    ∑ p ∈ Finset.range k, sylvesterPhaseMult k p * sylvesterOptCount k r p =
      sylvesterDen k * r := by
  unfold sylvesterDen sylvesterOptCount
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Positivity of the Sylvester lower-bound denominator for every `k ≥ 1`. -/
theorem sylvesterDen_pos {k : ℕ} (hk : 1 ≤ k) : 0 < sylvesterDen k := by
  have hterm : 0 < sylvesterPhaseMult k 0 * (sylvesterPred (k - 1) / sylvesterPred 0) :=
    Nat.mul_pos (sylvesterIdxWeight_pos k 0) (by
      rw [show sylvesterPred 0 = 1 from rfl, Nat.div_one]
      exact sylvesterPred_pos (k - 1))
  unfold sylvesterDen
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum
      (f := fun p => sylvesterPhaseMult k p * (sylvesterPred (k - 1) / sylvesterPred p))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk))

/-! ### 3. Exact Numerical Evaluations (`k = 2, …, 6`) -/

private def idxWeightList (k i : ℕ) : ℕ :=
  ((List.range (k - 1 - i)).map fun t => sylvesterPred (i + t)).prod

private theorem sylvesterIdxWeight_eq_list (k i : ℕ) :
    sylvesterIdxWeight k i = idxWeightList k i := by
  unfold sylvesterIdxWeight idxWeightList
  generalize k - 1 = n
  obtain hle | hge := le_total i n
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    clear hle
    rw [Nat.add_sub_cancel_left]
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right i d), List.range_succ,
        List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ← ih]
  · rw [Finset.Ico_eq_empty_of_le hge, Finset.prod_empty, Nat.sub_eq_zero_of_le hge,
      List.range_zero, List.map_nil, List.prod_nil]

private theorem sylvesterNum_eq_list (k : ℕ) :
    sylvesterNum k = sylvesterPred (k - 1) * ((List.range k).map (idxWeightList k)).sum := by
  simp only [sylvesterNum, sylvesterIdxWeight_eq_list, ← List.sum_map_range_eq_sum_range]

private theorem sylvesterDen_eq_list (k : ℕ) :
    sylvesterDen k = ((List.range k).map fun p =>
      (match p with | 0 => idxWeightList k 0 | p' + 1 => idxWeightList k p') *
        (sylvesterPred (k - 1) / sylvesterPred p)).sum := by
  rw [sylvesterDen, ← List.sum_map_range_eq_sum_range]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  cases p <;> simp only [sylvesterPhaseMult, sylvesterIdxWeight_eq_list]

/-- Exact minimal capacity for `k = 2` (`5`). -/
theorem sylvesterCap_two : sylvesterCap 2 = 5 := rfl

/-- Exact numerator for `k = 2` (`4`). -/
theorem sylvesterNum_two : sylvesterNum 2 = 4 := sylvesterNum_eq_list 2

/-- Exact denominator for `k = 2` (`3`). -/
theorem sylvesterDen_two : sylvesterDen 2 = 3 := sylvesterDen_eq_list 2

/-- Exact minimal capacity for `k = 3` (`41`). -/
theorem sylvesterCap_three : sylvesterCap 3 = 41 := rfl

/-- Exact numerator for `k = 3` (`30 = 10 * 3`). -/
theorem sylvesterNum_three : sylvesterNum 3 = 30 := sylvesterNum_eq_list 3

/-- Exact denominator for `k = 3` (`20 = 10 * 2`). -/
theorem sylvesterDen_three : sylvesterDen 3 = 20 := sylvesterDen_eq_list 3

/-- Exact minimal capacity for `k = 4` (`1805`). -/
theorem sylvesterCap_four : sylvesterCap 4 = 1805 := rfl

/-- Exact numerator for `k = 4` (`1302 = 6 * 217`). -/
theorem sylvesterNum_four : sylvesterNum 4 = 1302 := sylvesterNum_eq_list 4

/-- Exact denominator for `k = 4` (`846 = 6 * 141`). -/
theorem sylvesterDen_four : sylvesterDen 4 = 846 := sylvesterDen_eq_list 4

/-- Exact minimal capacity for `k = 5` (`3263441`). -/
theorem sylvesterCap_five : sylvesterCap 5 = 3263441 := rfl

/-- Exact numerator for `k = 5` (`2353218 = 42 * 56029`). -/
theorem sylvesterNum_five : sylvesterNum 5 = 2353218 := sylvesterNum_eq_list 5

/-- Exact denominator for `k = 5` (`1527918 = 42 * 36379`). -/
theorem sylvesterDen_five : sylvesterDen 5 = 1527918 := sylvesterDen_eq_list 5

/-- Exact minimal capacity for `k = 6` (`10650056950805`). -/
theorem sylvesterCap_six : sylvesterCap 6 = 10650056950805 := by
  rw [sylvesterCap, sylvesterPred_succ]
  decide

/-- Exact numerator for `k = 6` (`7679593719798 = 19866 * 386569703`). -/
theorem sylvesterNum_six : sylvesterNum 6 = 7679593719798 := sylvesterNum_eq_list 6

/-- Exact denominator for `k = 6` (`4986271775562 = 19866 * 250995257`). -/
theorem sylvesterDen_six : sylvesterDen 6 = 4986271775562 := sylvesterDen_eq_list 6

end

end Cslib.Algorithms.Lean.BinPacking
