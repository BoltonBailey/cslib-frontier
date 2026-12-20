/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Combinatorics/Enumerative/Partition/Glaisher.lean`)

public import CslibFrontier.Foundations.Combinatorics.Partition.Basis
public import CslibFrontier.Foundations.Data.Nat.Bitwise.SwarOnes
import CslibFrontier.Foundations.Combinatorics.Partition.RestrictedCount

/-!
# Counting partitions with packed integers

Kernel reduction is fast on natural-number literals: addition, shifts and bitwise operations
run on big integers. This file evaluates truncated power series with natural coefficients as one
natural number each ("Kronecker packing"), and proves the evaluators correct.

A series `∑ cᵢ qⁱ` truncated to `n` terms is stored as
`rpack W c n = ∑_{i < n} cᵢ 2^(W (n - 1 - i))`: the coefficient of `qⁱ` sits in the `W`-bit slot
`n - 1 - i`, so the highest degree is in the lowest slot. Multiplying by `q^e` and truncating is
then a right shift by `W e` bits, and multiplying by `1 + q^e` costs one shift and one addition.

Packing is faithful while every coefficient fits in a slot. All series computed here have
nondecreasing coefficients, so their largest coefficient is the one of `q^(n - 1)`, in the lowest
slot. Each step checks that this coefficient is below `2 ^ (W - 1)`
(`Cslib.ForMathlib.Nat.Partition.Packed.safe`); then the next addition cannot overflow. An
evaluator returns `none` when a check fails.

## Main definitions

* `Cslib.ForMathlib.Nat.Partition.Packed.rpack`: the packing.
* `Cslib.ForMathlib.Nat.Partition.Packed.restrictedPacked`: the packed counts of partitions into
  parts satisfying `p`, by multiplying by `1 / (1 - q^k) = (1 + q^k)(1 + q^(2k))(1 + q^(4k))⋯` for
  each part `k`.
* `Cslib.ForMathlib.Nat.Partition.Packed.basisPacked`: the packed counts of basis partitions, from
  `∑_d q^(d²) ∏_{k ≤ d} (1 + q^k) / (1 - q^k)`.
* `Cslib.ForMathlib.Nat.Partition.Packed.checkAll`: checks a predicate on all slots of two packed
  numbers, splitting them in halves.

## Main results

* `Cslib.ForMathlib.Nat.Partition.Packed.restrictedPacked_spec`,
  `Cslib.ForMathlib.Nat.Partition.Packed.basisPacked_spec`: the slots are the counts.
* `Cslib.ForMathlib.Nat.Partition.Packed.checkAll_spec`: `checkAll` checks every slot.
-/

public section

open Finset PowerSeries Nat.Partition Cslib.ForMathlib.PowerSeries
open Cslib.BitString (swarOnes swarOnes_eq_sum)

namespace Cslib.ForMathlib.Nat.Partition.Packed

/-! ### Packing -/

/-- `rpack W c n = ∑_{i < n} c i * 2 ^ (W * (n - 1 - i))`: the first `n` values of `c` in `W`-bit
slots, `c 0` in the highest one. -/
def rpack (W : ℕ) (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rpack W c n * 2 ^ W + c n

variable {W : ℕ}

private theorem rpack_congr {c d : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, c i = d i) :
    rpack W c n = rpack W d n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rpack, rpack, ih fun i hi => h i (by omega), h n (by omega)]

private theorem rpack_add_rpack (c : ℕ → ℕ) (h k : ℕ) :
    rpack W c (h + k) = rpack W c h * 2 ^ (W * k) + rpack W (fun i => c (h + i)) k := by
  induction k with
  | zero => simp [rpack]
  | succ k ih =>
    rw [← Nat.add_assoc, rpack, ih, rpack, Nat.mul_succ, Nat.pow_add]
    ring

private theorem rpack_lt {c : ℕ → ℕ} {n : ℕ} (hc : ∀ i < n, c i < 2 ^ W) :
    rpack W c n < 2 ^ (W * n) := by
  induction n with
  | zero => simp [rpack]
  | succ n ih =>
    have h1 := ih fun i hi => hc i (by omega)
    have h2 := hc n (by omega)
    rw [rpack, Nat.mul_succ, Nat.pow_add]
    calc rpack W c n * 2 ^ W + c n < (rpack W c n + 1) * 2 ^ W := by nlinarith
      _ ≤ 2 ^ (W * n) * 2 ^ W := Nat.mul_le_mul_right _ h1

private theorem rpack_add (c d : ℕ → ℕ) (n : ℕ) :
    rpack W c n + rpack W d n = rpack W (fun i => c i + d i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rpack, rpack, rpack, ← ih]
    ring

private theorem rpack_zero (n : ℕ) : rpack W (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rpack, ih, Nat.zero_mul]

/-- The high slots: dropping the last `k` coefficients. -/
private theorem rpack_shiftRight {c : ℕ → ℕ} {h k : ℕ} (hc : ∀ i < k, c (h + i) < 2 ^ W) :
    rpack W c (h + k) >>> (W * k) = rpack W c h := by
  rw [Nat.shiftRight_eq_div_pow, rpack_add_rpack, Nat.mul_comm, Nat.mul_add_div (by positivity),
    Nat.div_eq_of_lt (rpack_lt hc), Nat.add_zero]

/-- The low slots: the last `k` coefficients. -/
private theorem rpack_and_lowMask {c : ℕ → ℕ} {h k : ℕ} (hc : ∀ i < k, c (h + i) < 2 ^ W) :
    rpack W c (h + k) &&& (2 ^ (W * k) - 1) = rpack W (fun i => c (h + i)) k := by
  rw [Nat.and_two_pow_sub_one_eq_mod, rpack_add_rpack, Nat.mul_add_mod_of_lt (rpack_lt hc)]

/-- Multiplying by `q ^ e` and truncating is a right shift. -/
private theorem rpack_shift {c : ℕ → ℕ} {n : ℕ} (hc : ∀ i < n, c i < 2 ^ W) (e : ℕ) :
    rpack W c n >>> (W * e) = rpack W (fun i => if e ≤ i then c (i - e) else 0) n := by
  rcases le_or_gt n e with hne | hne
  · rw [rpack_congr (d := fun _ => 0) fun i hi => ite_eq_right (by omega), rpack_zero,
      Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt]
    exact (rpack_lt hc).trans_le (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hne))
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hne.le
    rw [Nat.add_comm e k, rpack_shiftRight fun i hi => hc _ (by omega), Nat.add_comm k e,
      rpack_add_rpack, rpack_congr (n := e) (d := fun _ => 0) fun i hi => ite_eq_right (by omega),
      rpack_zero, Nat.zero_mul, Nat.zero_add]
    exact rpack_congr fun i hi => by simp

/-! ### Operations on packed series -/

/-- `2 ^ (W * k) - 1`, the mask of the `k` lowest slots. -/
@[expose] def lowMask (W k : ℕ) : ℕ := 2 ^ (W * k) - 1

/-- `A + q^e B` for packed series `A` and `B`. -/
@[expose] def addShift (W e A B : ℕ) : ℕ := A + (B >>> (W * e))

/-- The coefficient in the lowest slot is below `2 ^ (W - 1)`. -/
@[expose] def safe (W S : ℕ) : Bool := decide (S &&& lowMask W 1 < 2 ^ (W - 1))

/-- `S` packs the first `n` coefficients of `F`, which are natural numbers, nondecreasing, and below
`2 ^ (W - 1)`. -/
private def Good (W n S : ℕ) (F : ℚ⟦X⟧) : Prop :=
  ∃ c : ℕ → ℕ, S = rpack W c n ∧ (∀ i < n, (c i : ℚ) = coeff i F) ∧
    (∀ i j, i ≤ j → j < n → c i ≤ c j) ∧ ∀ i < n, c i < 2 ^ (W - 1)

private theorem lt_two_pow (hW : 0 < W) {x : ℕ} (h : x < 2 ^ (W - 1)) : x < 2 ^ W :=
  h.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))

private theorem Good.congr {n S : ℕ} {F G : ℚ⟦X⟧} (h : Good W n S F)
    (hFG : ∀ i < n, coeff i F = coeff i G) : Good W n S G := by
  obtain ⟨c, hS, hc, hm, hb⟩ := h
  exact ⟨c, hS, fun i hi => (hc i hi).trans (hFG i hi), hm, hb⟩

private theorem Good.shiftRight (hW : 0 < W) {n S : ℕ} {F : ℚ⟦X⟧} (h : Good W n S F) (e : ℕ) :
    Good W n (S >>> (W * e)) (X ^ e * F) := by
  obtain ⟨c, rfl, hc, hm, hb⟩ := h
  refine ⟨fun i => if e ≤ i then c (i - e) else 0,
    rpack_shift (fun i hi => lt_two_pow hW (hb i hi)) e, fun i hi => ?_, fun i j hij hj => ?_,
    fun i hi => ?_⟩
  · rw [coeff_X_pow_mul']
    dsimp only
    split_ifs
    · exact hc _ (by omega)
    · exact Nat.cast_zero
  · dsimp only
    split_ifs with h1 h2 h2
    · exact hm _ _ (by omega) (by omega)
    · omega
    · exact Nat.zero_le _
    · exact le_rfl
  · dsimp only
    split_ifs
    · exact hb _ (by omega)
    · positivity

private theorem lowSlot {c : ℕ → ℕ} {n : ℕ} (hn : 0 < n) (hc : ∀ i < n, c i < 2 ^ W) :
    rpack W c n &&& lowMask W 1 = c (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [lowMask, Nat.zero_add, rpack_and_lowMask fun i hi => hc _ (by omega)]
  simp [rpack]

private theorem Good.addShift (hW : 0 < W) {n A B e : ℕ} {F G : ℚ⟦X⟧} (hn : 0 < n)
    (hA : Good W n A F) (hB : Good W n B G) (hs : safe W (addShift W e A B) = true) :
    Good W n (addShift W e A B) (F + X ^ e * G) := by
  obtain ⟨b, hb, hbc, hbm, hbb⟩ := hB.shiftRight hW e
  obtain ⟨a, rfl, hac, ham, hab⟩ := hA
  have hsum : Packed.addShift W e (rpack W a n) B = rpack W (fun i => a i + b i) n := by
    rw [Packed.addShift, hb, rpack_add]
  have hlt : ∀ i < n, a i + b i < 2 ^ W := fun i hi => by
    have := hab i hi
    have := hbb i hi
    have := Nat.two_pow_pred_add_two_pow_pred hW
    omega
  rw [safe, hsum, lowSlot hn hlt, decide_eq_true_eq] at hs
  refine ⟨fun i => a i + b i, hsum, fun i hi => ?_, fun i j hij hj => ?_, fun i hi => ?_⟩
  · rw [map_add, ← hac i hi, ← hbc i hi]
    push_cast
    rfl
  · exact Nat.add_le_add (ham i j hij hj) (hbm i j hij hj)
  · exact (Nat.add_le_add (ham i (n - 1) (by omega) (by omega))
      (hbm i (n - 1) (by omega) (by omega))).trans_lt hs

/-- `swarOnes W n`, with a one in each of `n` slots, packs the series `1 / (1 - q)`. -/
private theorem swarOnes_eq_rpack (hW : 0 < W) (n : ℕ) :
    swarOnes W n = rpack W (fun _ => 1) n := by
  rw [swarOnes_eq_sum hW]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ', rpack, ← ih]
    simp only [Nat.add_mul, Nat.one_mul, Nat.pow_add, ← sum_mul, Nat.zero_mul, Nat.pow_zero]

private theorem good_swarOnes (hW : 1 < W) (n : ℕ) : Good W n (swarOnes W n) (1 - X)⁻¹ := by
  refine ⟨fun _ => 1, swarOnes_eq_rpack (by omega) n, fun i _ => ?_, fun _ _ _ _ => le_rfl,
    fun _ _ => Nat.one_lt_two_pow (by omega)⟩
  rw [← pow_one (X : ℚ⟦X⟧), coeff_inv_one_sub_X_pow Nat.one_pos, ite_eq_left (one_dvd i),
    Nat.cast_one]

private theorem inv_one_sub_X_pow_sub_one {e : ℕ} (he : 0 < e) :
    (1 - X ^ e : ℚ⟦X⟧)⁻¹ - 1 = X ^ e * (1 - X ^ e)⁻¹ := by
  have h0 : constantCoeff (1 - X ^ e : ℚ⟦X⟧) ≠ 0 := by simp [he.ne']
  linear_combination PowerSeries.inv_mul_cancel _ h0

private theorem one_add_mul_inv {e : ℕ} (he : 0 < e) :
    (1 + X ^ e : ℚ⟦X⟧) * (1 - X ^ (2 * e))⁻¹ = (1 - X ^ e)⁻¹ := by
  have h0 : constantCoeff (1 - X ^ e : ℚ⟦X⟧) ≠ 0 := by simp [he.ne']
  have h2 : constantCoeff (1 - X ^ (2 * e) : ℚ⟦X⟧) ≠ 0 := by simp [he.ne']
  rw [PowerSeries.eq_inv_iff_mul_eq_one h0]
  have := PowerSeries.inv_mul_cancel _ h2
  rw [pow_mul'] at this ⊢
  linear_combination this

/-- Multiplies the packed series `S` by `1 / (1 - q^e) = (1 + q^e)(1 + q^(2e))(1 + q^(4e))⋯`, until
the exponent exceeds `N`. Returns `none` if a check fails or the fuel runs out. -/
@[expose] def invStep (W N : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | f + 1, e, S =>
    if N < e then some S else
      let T := addShift W e S S
      if safe W T then invStep W N f (2 * e) T else none

private theorem invStep_spec (hW : 0 < W) {N : ℕ} :
    ∀ (f e S T : ℕ) (F : ℚ⟦X⟧), 0 < e → Good W (N + 1) S F → invStep W N f e S = some T →
      Good W (N + 1) T (F * (1 - X ^ e)⁻¹) := by
  intro f
  induction f with
  | zero => intro e S T F _ _ h; simp [invStep] at h
  | succ f ih =>
    intro e S T F he hS h
    rw [invStep] at h
    dsimp only at h
    split_ifs at h with hNe hs
    · cases h
      refine hS.congr fun i hi => (coeff_mul_of_X_pow_dvd_sub_one ?_).symm
      rw [inv_one_sub_X_pow_sub_one he]
      exact (pow_dvd_pow X (by omega)).mul_right _
    · refine (ih _ _ _ _ (by omega) (hS.addShift hW (by omega) hS hs) h).congr fun i _ => ?_
      rw [← one_add_mul_inv he]
      ring_nf

/-! ### Partitions into parts satisfying `p` -/

/-- Multiplies the packed series `S` by `restrictedFactor p j` for `i ≤ j < i + f`. -/
@[expose] def restrictedLoop (p : ℕ → Prop) [DecidablePred p] (W N : ℕ) :
    ℕ → ℕ → ℕ → Option ℕ
  | 0, _, S => some S
  | f + 1, i, S =>
    if p (i + 1) then
      match invStep W N (N + 1) (i + 1) S with
      | none => none
      | some T => restrictedLoop p W N f (i + 1) T
    else restrictedLoop p W N f (i + 1) S

private theorem restrictedLoop_spec (p : ℕ → Prop) [DecidablePred p] (hW : 0 < W) {N : ℕ} :
    ∀ (f i S T : ℕ) (F : ℚ⟦X⟧), Good W (N + 1) S F → restrictedLoop p W N f i S = some T →
      Good W (N + 1) T (F * ∏ j ∈ Ico i (i + f), restrictedFactor p j) := by
  intro f
  induction f with
  | zero => intro i S T F hS h; cases h; simpa using hS
  | succ f ih =>
    intro i S T F hS h
    rw [prod_eq_prod_Ico_succ_bot (by omega), show i + (f + 1) = i + 1 + f by omega,
      restrictedFactor_def]
    rw [restrictedLoop] at h
    split_ifs at h with hp
    · rcases hT : invStep W N (N + 1) (i + 1) S with _ | T'
      · simp [hT] at h
      · simp only [hT] at h
        have := ih _ _ _ _ (invStep_spec hW _ _ _ _ _ (by omega) hS hT) h
        rwa [ite_eq_left hp, ← mul_assoc]
    · rw [ite_eq_right hp, one_mul]
      exact ih _ _ _ _ hS h

/-- The packed numbers of partitions of `0, …, N` into parts satisfying `p`, assuming `p 1`. -/
@[expose] def restrictedPacked (p : ℕ → Prop) [DecidablePred p] (W N : ℕ) : Option ℕ :=
  restrictedLoop p W N (N - 1) 1 (swarOnes W (N + 1))

/-- **Correctness of `restrictedPacked`**: its slots are the numbers of partitions of `m ≤ N` into
parts satisfying `p`. -/
theorem restrictedPacked_spec (p : ℕ → Prop) [DecidablePred p] (hW : 1 < W) {N P : ℕ}
    (hp : p 1) (h : restrictedPacked p W N = some P) :
    ∃ c : ℕ → ℕ, P = rpack W c (N + 1) ∧ ∀ m ≤ N, c m = #(restricted m p) ∧ c m < 2 ^ W := by
  have h0 : Good W (N + 1) (swarOnes W (N + 1)) (restrictedFactor p 0) := by
    rw [restrictedFactor_def, ite_eq_left hp, zero_add, pow_one]
    exact good_swarOnes hW _
  obtain ⟨c, rfl, hc, -, hb⟩ := restrictedLoop_spec p (by omega) _ _ _ _ _ h0 h
  refine ⟨c, rfl, fun m hm => ⟨?_, lt_two_pow (by omega) (hb m (by omega))⟩⟩
  have := hc m (by omega)
  rw [← prod_range_one (restrictedFactor p), prod_range_mul_prod_Ico _ (Nat.le_add_right 1 _),
    coeff_prod_restrictedFactor,
    ← card_restricted_eq_restrictedCount_of_le p (show m ≤ 1 + (N - 1) by omega)] at this
  exact_mod_cast this

/-! ### Basis partitions -/

/-- `∏_{k < d} (1 + q^(k+1)) / (1 - q^(k+1))`. -/
private noncomputable def gapProd (d : ℕ) : ℚ⟦X⟧ :=
  ∏ k ∈ range d, (1 + X ^ (k + 1)) * (1 - X ^ (k + 1))⁻¹

/-- Adds the terms `q^(e²) ∏_{k ≤ e} (1 + q^k) / (1 - q^k)` for `d < e`, `e² ≤ N`, to `Q`, where
`P` is the term for `d`. -/
@[expose] def basisLoop (W N : ℕ) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, _ => none
  | f + 1, d, P, Q =>
    if N < (d + 1) * (d + 1) then some Q else
      match invStep W N (N + 1) (d + 1) (P >>> (W * (2 * d + 1))) with
      | none => none
      | some P' =>
        let P'' := addShift W (d + 1) P' P'
        if safe W P'' then
          let Q' := addShift W 0 Q P''
          if safe W Q' then basisLoop W N f (d + 1) P'' Q' else none
        else none

private theorem coeff_basisSum {N d m : ℕ} (hdN : N < (d + 1) * (d + 1)) (hm : m ≤ N) :
    coeff m (∑ e ∈ range (d + 1), X ^ (e * e) * gapProd e) = (basisCount m : ℚ) := by
  have hle : ∀ e, e * e ≤ m → e ≤ d ∧ e ≤ m := fun e he => by
    constructor <;> nlinarith
  let g : ℕ → ℚ := fun e => ((if e * e ≤ m then gapCount e (m - e * e) else 0 : ℕ) : ℚ)
  have hg : ∀ e, coeff m (X ^ (e * e) * gapProd e) = g e := fun e => by
    rw [coeff_X_pow_mul', gapProd, coeff_prod_gapFactor]
    simp only [g]
    split_ifs <;> simp
  have hz : ∀ k, ∀ e ∈ range (max d m + 1), e ∉ range (k + 1) → (k = d ∨ k = m) → g e = 0 :=
    fun k e _ he hk => by
      rw [mem_range, Nat.lt_succ_iff, not_le] at he
      simp only [g]
      rw [ite_eq_right fun h => by have := hle e h; omega, Nat.cast_zero]
  rw [map_sum, basisCount, Nat.cast_sum, sum_congr rfl fun e _ => hg e,
    sum_subset (range_subset_range.mpr (Nat.succ_le_succ (le_max_left d m)))
      fun e h1 h2 => hz d e h1 h2 (Or.inl rfl)]
  exact (sum_subset (range_subset_range.mpr (Nat.succ_le_succ (le_max_right d m)))
      fun e h1 h2 => hz m e h1 h2 (Or.inr rfl)).symm

private theorem basisLoop_spec (hW : 0 < W) {N : ℕ} :
    ∀ (f d P Q T : ℕ), Good W (N + 1) P (X ^ (d * d) * gapProd d) →
      Good W (N + 1) Q (∑ e ∈ range (d + 1), X ^ (e * e) * gapProd e) →
      basisLoop W N f d P Q = some T → ∃ c : ℕ → ℕ, T = rpack W c (N + 1) ∧
        ∀ i ≤ N, (c i : ℚ) = basisCount i ∧ c i < 2 ^ W := by
  intro f
  induction f with
  | zero => intro d P Q T _ _ h; simp [basisLoop] at h
  | succ f ih =>
    intro d P Q T hP hQ h
    rw [basisLoop] at h
    split_ifs at h with hdN
    · cases h
      obtain ⟨c, rfl, hc, -, hb⟩ := hQ
      exact ⟨c, rfl, fun i hi => ⟨(hc i (by omega)).trans (coeff_basisSum hdN hi),
        lt_two_pow hW (hb i (by omega))⟩⟩
    rcases hT : invStep W N (N + 1) (d + 1) (P >>> (W * (2 * d + 1))) with _ | P'
    · simp [hT] at h
    simp only [hT] at h
    split_ifs at h with hs1 hs2
    have h1 := invStep_spec hW _ _ _ _ _ (by omega) (hP.shiftRight hW (2 * d + 1)) hT
    have h2 := h1.addShift hW (by omega) h1 hs1
    have hser : X ^ (2 * d + 1) * (X ^ (d * d) * gapProd d) * (1 - X ^ (d + 1))⁻¹ +
        X ^ (d + 1) * (X ^ (2 * d + 1) * (X ^ (d * d) * gapProd d) * (1 - X ^ (d + 1))⁻¹) =
        X ^ ((d + 1) * (d + 1)) * gapProd (d + 1) := by
      rw [show gapProd (d + 1) = gapProd d * ((1 + X ^ (d + 1)) * (1 - X ^ (d + 1))⁻¹) from
        prod_range_succ _ _, show (d + 1) * (d + 1) = 2 * d + 1 + d * d by ring, pow_add]
      ring
    refine ih _ _ _ _ (h2.congr fun i _ => by rw [hser])
      ((hQ.addShift hW (by omega) h2 hs2).congr fun i _ => ?_) h
    rw [sum_range_succ _ (d + 1), pow_zero, one_mul, hser]

/-- The packed numbers of basis partitions of `0, …, N`. -/
@[expose] def basisPacked (W N : ℕ) : Option ℕ :=
  let O := swarOnes W (N + 1)
  let P := addShift W 1 (O >>> (W * 1)) (O >>> (W * 1))
  let Q := addShift W 2 O O
  if safe W P && safe W Q then basisLoop W N (N + 1) 1 P Q else none

/-- **Correctness of `basisPacked`**: its slots are the numbers of basis partitions of `m ≤ N`. -/
theorem basisPacked_spec (hW : 1 < W) {N T : ℕ} (h : basisPacked W N = some T) :
    ∃ c : ℕ → ℕ, T = rpack W c (N + 1) ∧ ∀ m ≤ N, c m = basisCount m ∧ c m < 2 ^ W := by
  rw [basisPacked] at h
  dsimp only at h
  split_ifs at h with hs
  rw [Bool.and_eq_true] at hs
  have hO := good_swarOnes hW (N + 1)
  have hO1 := hO.shiftRight (by omega) 1
  have hu : (1 - X : ℚ⟦X⟧)⁻¹ * (1 - X) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
  have hP := (hO1.addShift (by omega) (by omega) hO1 hs.1).congr (G := X ^ (1 * 1) * gapProd 1)
    fun i _ => by
      congr 1
      rw [gapProd, prod_range_one]
      ring_nf
  have hQ := (hO.addShift (by omega) (by omega) hO hs.2).congr
    (G := ∑ e ∈ range (1 + 1), X ^ (e * e) * gapProd e) fun i _ => by
      congr 1
      rw [sum_range_succ, sum_range_one, gapProd, gapProd, prod_range_zero, prod_range_one,
        zero_add, pow_one]
      linear_combination hu
  obtain ⟨c, rfl, hc⟩ := basisLoop_spec (by omega) _ _ _ _ _ hP hQ h
  exact ⟨c, rfl, fun m hm => ⟨by exact_mod_cast (hc m hm).1, (hc m hm).2⟩⟩

/-! ### Checking all slots -/

/-- Checks `pred (off + i) aᵢ bᵢ` for the `len` slots `aᵢ`, `bᵢ` of `A` and `B`, splitting them in
halves (fuel `f`). -/
@[expose] def checkAll (W : ℕ) (pred : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, off, len, A, B =>
    if len = 0 then true else if len = 1 then pred off A B else
      checkAll W pred f off (len / 2) (A >>> (W * (len - len / 2)))
          (B >>> (W * (len - len / 2))) &&
        checkAll W pred f (off + len / 2) (len - len / 2) (A &&& lowMask W (len - len / 2))
          (B &&& lowMask W (len - len / 2))

/-- **Correctness of `checkAll`**. -/
theorem checkAll_spec (pred : ℕ → ℕ → ℕ → Bool) :
    ∀ (f off len : ℕ) (a b : ℕ → ℕ), (∀ i < len, a i < 2 ^ W) → (∀ i < len, b i < 2 ^ W) →
      checkAll W pred f off len (rpack W a len) (rpack W b len) = true →
      ∀ i < len, pred (off + i) (a i) (b i) = true := by
  intro f
  induction f with
  | zero => intro off len a b _ _ h; simp [checkAll] at h
  | succ f ih =>
    intro off len a b ha hb h i hi
    rw [checkAll] at h
    split_ifs at h with h0 h1
    · omega
    · subst h1
      obtain rfl : i = 0 := by omega
      simpa [rpack] using h
    rw [Bool.and_eq_true] at h
    have hsplit : len / 2 + (len - len / 2) = len := by omega
    have hA1 := rpack_shiftRight (W := W) (c := a) (h := len / 2) (k := len - len / 2)
      fun j _ => ha _ (by omega)
    have hB1 := rpack_shiftRight (W := W) (c := b) (h := len / 2) (k := len - len / 2)
      fun j _ => hb _ (by omega)
    have hA2 := rpack_and_lowMask (W := W) (c := a) (h := len / 2) (k := len - len / 2)
      fun j _ => ha _ (by omega)
    have hB2 := rpack_and_lowMask (W := W) (c := b) (h := len / 2) (k := len - len / 2)
      fun j _ => hb _ (by omega)
    rw [hsplit] at hA1 hB1 hA2 hB2
    rw [hA1, hB1, lowMask, hA2, hB2] at h
    rcases lt_or_ge i (len / 2) with hil | hil
    · exact ih _ _ _ _ (fun j _ => ha _ (by omega)) (fun j _ => hb _ (by omega)) h.1 i hil
    · have := ih _ _ (fun j => a (len / 2 + j)) (fun j => b (len / 2 + j))
        (fun j _ => ha _ (by omega)) (fun j _ => hb _ (by omega)) h.2 (i - len / 2) (by omega)
      rwa [show off + len / 2 + (i - len / 2) = off + i by omega,
        show len / 2 + (i - len / 2) = i by omega] at this

end Cslib.ForMathlib.Nat.Partition.Packed
