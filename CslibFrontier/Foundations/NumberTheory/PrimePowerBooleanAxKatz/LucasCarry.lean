/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.PrimePowerBooleanAxKatz.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Prime.Defs

import CslibFrontier.Foundations.Data.Nat.Choose.PrimePowerDvd
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Ring

/-!
# Boolean Monomials, Lucas Carry Reduction, and Cube Partition Helpers

This internal support module provides the shared Boolean-cube algebra used across the prime-power
Ax–Katz, Fleck–Weisman, Marshall–Ramage/McEliece, and `MOD_{p^e}` degree-pincer modules:

* Normal forms for `(-1) ^ k`, Hamming-weight cardinality fibers, coordinate-flip parity, and
  ceiling-division identities.
* Boolean monomials `boolMonom`, evaluation on `{0, 1}ⁿ`, Chu–Vandermonde binomial expansion, and
  Lucas prime-power carry reduction `lucas_prime_pow_zero_iff`.
* Disjoint block partitions by `v / d`, product equivalences on Boolean cubes, and block-`OR` /
  block-`AND` polynomial evaluation and degree bounds.

## Main definitions

* `Cslib.NumberTheory.BooleanAxKatz.boolMonom`: `{0, 1}`-valued indicator of `∀ v ∈ A, x v = true`.
* `Cslib.NumberTheory.BooleanAxKatz.partitionBoolEquiv`: equivalence splitting `Fin n → Bool`
  along a disjoint covering family `B : Fin m → Finset (Fin n)`.

## Main results

* `Cslib.NumberTheory.BooleanAxKatz.lucas_prime_pow_zero_iff`: reduces `evalOnBool P x = 0` over
  `ZMod (p ^ e)` to `e` modulo-`p` divisibility conditions on bounded-degree Boolean monomial sums.
* `Cslib.NumberTheory.BooleanAxKatz.sum_sign_boolMonom_eq_zero_of_ne_univ`: alternating cube sum
  of a proper Boolean monomial vanishes.
* `Cslib.NumberTheory.BooleanAxKatz.sum_ite_boolCubeWeight_mod_eq_fleckSum`: expresses
  `fleckSum q m c` as a signed Boolean cube sum over Hamming weight residues.

## Implementation notes

This module is imported privately by sibling submodules under `PrimePowerBooleanAxKatz/` and is not
re-exported by the top-level `PrimePowerBooleanAxKatz` umbrella module.
-/

assert_not_exists Real

public section

open Cslib.ForMathlib.Nat (pow_dvd_iff_forall_dvd_choose)

namespace Cslib.NumberTheory.BooleanAxKatz

open Finset MvPolynomial

/-! ### Parity and ceiling-division normal forms -/

/-- Normal form for `(-1 : R) ^ k` in terms of `k % 2 = 0`. -/
theorem neg_one_pow_eq_ite {R : Type*} [Ring R] (k : ℕ) :
    (-1 : R) ^ k = if k % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · rw [pow_mul, neg_one_sq, one_pow, ite_eq_left (by omega)]
  · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, ite_eq_right (by omega)]

/-- Iterated ceiling division collapses: `⌈⌈A / M⌉ / B⌉ = ⌈A / (B * M)⌉`. -/
theorem ceil_div_ceil_div_eq (A M B : ℕ) (hM : 1 ≤ M) (hB : 1 ≤ B) :
    ((A + M - 1) / M + B - 1) / B = (A + B * M - 1) / (B * M) := by
  have hBM : 1 ≤ B * M := Nat.mul_pos hB hM
  by_cases hA : A = 0
  · subst hA
    have h1 : (0 + M - 1) / M = 0 := Nat.div_eq_of_lt (by omega)
    have h2 : (0 + B - 1) / B = 0 := Nat.div_eq_of_lt (by omega)
    have h3 : (0 + B * M - 1) / (B * M) = 0 := Nat.div_eq_of_lt (by omega)
    rw [h1, h2, h3]
  · have hA1 : 1 ≤ A := by omega
    have hAM : A + M - 1 = (A - 1) + M := by omega
    have hABM : A + B * M - 1 = (A - 1) + B * M := by omega
    have h1 : (A + M - 1) / M = (A - 1) / M + 1 := by
      rw [hAM, Nat.add_div_right _ (by omega)]
    have h2 : (A + B * M - 1) / (B * M) = (A - 1) / (B * M) + 1 := by
      rw [hABM, Nat.add_div_right _ (by omega)]
    have h3 : (A - 1) / M + 1 + B - 1 = (A - 1) / M + B := by
      have : (A - 1) / M + 1 + B = (A - 1) / M + B + 1 := by ring
      rw [this, Nat.add_sub_cancel]
    rw [h1, h2, h3, Nat.add_div_right _ (by omega), Nat.div_div_eq_div_mul, mul_comm M B]

/-- Block-scaling ceiling-division identity `⌈(⌈n / d⌉ - A) / B⌉ = ⌈(n - A * d) / (B * d)⌉`. -/
theorem ceil_div_block_eq (n d A B : ℕ) (hd : 1 ≤ d) (hB : 1 ≤ B) :
    ((n + d - 1) / d - A + B - 1) / B = (n - A * d + B * d - 1) / (B * d) := by
  have hBd : 1 ≤ B * d := Nat.mul_pos hB hd
  by_cases hle : n ≤ A * d
  · have h1 : n - A * d = 0 := Nat.sub_eq_zero_of_le hle
    have h2 : (n + d - 1) / d ≤ A := by
      rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
      have hcomm : A * d = d * A := mul_comm A d
      omega
    have h3 : (n + d - 1) / d - A = 0 := Nat.sub_eq_zero_of_le h2
    rw [h1, h3, zero_add, zero_add, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  · push Not at hle
    let k := n - A * d
    have hk : 1 ≤ k := by omega
    have hn : n = A * d + k := by omega
    have hm : (n + d - 1) / d = A + (k - 1) / d + 1 := by
      have hrew : A * d + k + d - 1 = (k - 1) + (A + 1) * d := by
        have hmul : (A + 1) * d = A * d + d := by ring
        omega
      rw [hn, hrew, Nat.add_mul_div_right _ _ (by omega)]
      ring
    have hlhs : ((n + d - 1) / d - A + B - 1) / B = (k - 1) / (d * B) + 1 := by
      have h0 : 0 ≤ (k - 1) / d := Nat.zero_le _
      have hrew : A + (k - 1) / d + 1 - A + B - 1 = (k - 1) / d + B := by omega
      rw [hm, hrew, Nat.add_div_right _ (by omega), Nat.div_div_eq_div_mul]
    have hrhs : (n - A * d + B * d - 1) / (B * d) = (k - 1) / (B * d) + 1 := by
      have hrew : n - A * d + B * d - 1 = (k - 1) + B * d := by
        change k + B * d - 1 = k - 1 + B * d
        omega
      rw [hrew, Nat.add_div_right _ (by omega)]
    rw [hlhs, hrhs, mul_comm d B]

/-! ### Boolean cube weights, flips, and Fleck fiber identities -/

/-- The Hamming weight of an `n`-bit Boolean vector is at most `n`. -/
theorem boolCubeWeight_le {n : ℕ} (x : Fin n → Bool) : boolCubeWeight x ≤ n := by
  simpa only [boolCubeWeight, card_univ, Fintype.card_fin] using
    card_filter_le (univ : Finset (Fin n)) (fun v => x v = true)

/-- Flipping coordinate `v₀` toggles the parity of `boolCubeWeight`. -/
theorem boolCubeWeight_flip_mod_two_iff {n : ℕ} (v₀ : Fin n) (x : Fin n → Bool) :
    (boolCubeWeight (Function.update x v₀ (!x v₀)) % 2 = 0) ↔ ¬ (boolCubeWeight x % 2 = 0) := by
  let rest := (univ.erase v₀).filter (fun v : Fin n => x v = true)
  have hnot : v₀ ∉ rest := by simp [rest]
  have h1 : boolCubeWeight x = rest.card + (if x v₀ = true then 1 else 0) := by
    dsimp only [boolCubeWeight]
    rw [← insert_erase (mem_univ v₀), filter_insert]
    cases hx : x v₀
    · simp [rest]
    · simp [rest, card_insert_of_notMem hnot]
  have h2 : boolCubeWeight (Function.update x v₀ (!x v₀)) =
      rest.card + (if x v₀ = true then 0 else 1) := by
    dsimp only [boolCubeWeight]
    rw [← insert_erase (mem_univ v₀), filter_insert]
    have hfilt :
        (univ.erase v₀).filter (fun v : Fin n => Function.update x v₀ (!x v₀) v = true) = rest :=
      filter_congr fun v hv => by simp [ne_of_mem_erase hv]
    rw [hfilt]
    cases hx : x v₀
    · simp [card_insert_of_notMem hnot]
    · simp
  cases hx : x v₀ <;> simp only [hx, reduceCtorEq, ↓reduceIte] at h1 h2 <;> omega

/-- The number of `m`-bit Boolean vectors of Hamming weight `w` is `m.choose w`. -/
theorem card_filter_boolCubeWeight_eq (m w : ℕ) :
    (univ.filter fun x : Fin m → Bool => boolCubeWeight x = w).card = m.choose w := by
  let emb : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun x => univ.filter fun v : Fin m => x v = true
      invFun := fun S v => decide (v ∈ S)
      left_inv := fun x => by
        ext v
        simp
      right_inv := fun S => by
        ext v
        simp }
  have hcard : (univ.filter fun x : Fin m → Bool => boolCubeWeight x = w).card =
      (univ.filter fun S : Finset (Fin m) => S.card = w).card := by
    refine card_nbij' emb emb.symm ?_ ?_ ?_ ?_
    · intro x hx
      rw [mem_coe, mem_filter] at hx ⊢
      exact ⟨mem_univ _, hx.right⟩
    · intro S hS
      rw [mem_coe, mem_filter] at hS ⊢
      refine ⟨mem_univ _, ?_⟩
      simpa only [boolCubeWeight, emb, Equiv.coe_fn_symm_mk, decide_eq_true_eq,
        filter_mem_eq_inter, univ_inter] using hS.right
    · intro x _
      exact emb.left_inv x
    · intro S _
      exact emb.right_inv S
  rw [hcard]
  have hpow : (univ.filter fun S : Finset (Fin m) => S.card = w) =
      Finset.powersetCard w (univ : Finset (Fin m)) := by
    ext S
    simp [Finset.mem_powersetCard]
  rw [hpow, Finset.card_powersetCard, card_univ, Fintype.card_fin]

/-- Simplifies `signedBoolZeroSum` for a single polynomial whose zero locus matches `p`. -/
theorem signedBoolZeroSum_single_eq {n q : ℕ} (P : MvPolynomial (Fin n) (ZMod q))
    {p : (Fin n → Bool) → Prop} [DecidablePred p]
    (hiff : ∀ x, evalOnBool P x = 0 ↔ p x) :
    signedBoolZeroSum (m := fun _ : Fin 1 => q) (fun _ => P) =
      ∑ x : Fin n → Bool,
        if p x then (if boolCubeWeight x % 2 = 0 then (1 : ℤ) else -1) else 0 := by
  simp only [signedBoolZeroSum]
  refine sum_congr rfl fun x _ => ?_
  have h : (∀ _ : Fin 1, evalOnBool P x = 0) ↔ p x := by simp [hiff x]
  rw [if_congr h rfl rfl]
  split_ifs <;> ring

/-- Expresses `fleckSum q m c` as the alternating sum over `Fin m → Bool` of weight `≡ c [MOD q]`.
-/
theorem sum_ite_boolCubeWeight_mod_eq_fleckSum (q m c : ℕ) :
    ∑ y : Fin m → Bool,
      (if boolCubeWeight y % q = c % q then
        (if boolCubeWeight y % 2 = 0 then (1 : ℤ) else -1) else 0) =
      fleckSum q m c := by
  simp only [fleckSum]
  have hfib := sum_fiberwise_of_maps_to
    (s := univ) (t := range (m + 1)) (g := fun y : Fin m → Bool => boolCubeWeight y)
    (fun y _ => mem_range.mpr (Nat.lt_succ_of_le (boolCubeWeight_le y)))
    (fun y => if boolCubeWeight y % q = c % q then
      (if boolCubeWeight y % 2 = 0 then (1 : ℤ) else -1) else 0)
  rw [← hfib]
  have hbyw : ∀ w ∈ range (m + 1),
      ∑ y ∈ univ.filter (fun y : Fin m → Bool => boolCubeWeight y = w),
        (if boolCubeWeight y % q = c % q then
          (if boolCubeWeight y % 2 = 0 then (1 : ℤ) else -1) else 0) =
      if w % q = c % q then
        (if w % 2 = 0 then (1 : ℤ) else -1) * (m.choose w : ℤ)
      else 0 := by
    intro w _
    by_cases hwm : w % q = c % q
    · rw [ite_eq_left hwm]
      have hinner : ∑ y ∈ univ.filter (fun y : Fin m → Bool => boolCubeWeight y = w),
          (if boolCubeWeight y % q = c % q then
            (if boolCubeWeight y % 2 = 0 then (1 : ℤ) else -1) else 0) =
          ∑ _ ∈ univ.filter (fun y : Fin m → Bool => boolCubeWeight y = w),
            (if w % 2 = 0 then (1 : ℤ) else -1) := by
        refine sum_congr rfl fun y hy => ?_
        rw [(mem_filter.mp hy).right, ite_eq_left hwm]
      rw [hinner, sum_const, nsmul_eq_mul, card_filter_boolCubeWeight_eq, mul_comm]
    · rw [ite_eq_right hwm]
      refine sum_eq_zero fun y hy => ?_
      rw [(mem_filter.mp hy).right, ite_eq_right hwm]
  rw [sum_congr rfl hbyw, ← sum_filter]

/-! ### Boolean monomials and Lucas prime-power carry reduction -/

/-- `{0, 1}`-valued Boolean monomial indicator `∏_{v ∈ A} x_v`. -/
@[expose] def boolMonom {n : ℕ} (A : Finset (Fin n)) (x : Fin n → Bool) : ℕ :=
  if ∀ v ∈ A, x v = true then 1 else 0

/-- The empty Boolean monomial evaluates to `1`. -/
theorem boolMonom_empty {n : ℕ} (x : Fin n → Bool) : boolMonom ∅ x = 1 := by
  simp [boolMonom]

private theorem boolMonom_mul {n : ℕ} (A B : Finset (Fin n)) (x : Fin n → Bool) :
    boolMonom A x * boolMonom B x = boolMonom (A ∪ B) x := by
  unfold boolMonom
  by_cases hA : ∀ v ∈ A, x v = true
  · by_cases hB : ∀ v ∈ B, x v = true
    · have hAB : ∀ v ∈ A ∪ B, x v = true := fun v hv =>
        (mem_union.mp hv).elim (hA v) (hB v)
      rw [ite_eq_left hA, ite_eq_left hB, ite_eq_left hAB, mul_one]
    · have hAB : ¬ ∀ v ∈ A ∪ B, x v = true := fun h =>
        hB fun v hv => h v (mem_union_right A hv)
      rw [ite_eq_left hA, ite_eq_right hB, ite_eq_right hAB, mul_zero]
  · have hAB : ¬ ∀ v ∈ A ∪ B, x v = true := fun h =>
      hA fun v hv => h v (mem_union_left B hv)
    rw [ite_eq_right hA, ite_eq_right hAB, zero_mul]

private theorem prod_boolMonom {α : Type*} {n : ℕ} (s : Finset α) (f : α → Finset (Fin n))
    (x : Fin n → Bool) :
    ∏ a ∈ s, boolMonom (f a) x = boolMonom (s.biUnion f) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [boolMonom_empty]
  | insert a s ha ih =>
    rw [prod_insert ha, biUnion_insert, ih, boolMonom_mul]

/-- Ring-cast form of finite products of Boolean monomials. -/
theorem prod_boolMonom_cast {α R : Type*} [CommSemiring R] {n : ℕ}
    (s : Finset α) (f : α → Finset (Fin n)) (x : Fin n → Bool) :
    ∏ a ∈ s, (boolMonom (f a) x : R) = (boolMonom (s.biUnion f) x : R) := by
  rw [← Nat.cast_prod, prod_boolMonom]

/-- Every Boolean monomial takes values in `{0, 1}`. -/
theorem boolMonom_eq_zero_or_one {n : ℕ} (A : Finset (Fin n)) (x : Fin n → Bool) :
    boolMonom A x = 0 ∨ boolMonom A x = 1 := by
  unfold boolMonom
  split_ifs <;> simp

private theorem evalOnBool_monomial {R : Type*} [CommSemiring R] {n : ℕ}
    (m : Fin n →₀ ℕ) (a : R) (x : Fin n → Bool) :
    evalOnBool (monomial m a) x = a * (boolMonom m.support x : R) := by
  simp only [evalOnBool, eval_monomial, Finsupp.prod]
  congr 1
  have hpow : ∀ v ∈ m.support, (boolPoint (R := R) x v) ^ m v = if x v = true then 1 else 0 := by
    intro v hv
    have hm : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
    simp only [boolPoint]
    cases hx : x v <;> simp [zero_pow hm]
  rw [prod_congr rfl hpow]
  by_cases h : ∀ v ∈ m.support, x v = true
  · rw [boolMonom, ite_eq_left h, Nat.cast_one]
    exact prod_eq_one fun v hv => ite_eq_left (h v hv)
  · simp only [boolMonom, h, ↓reduceIte, Nat.cast_zero]
    push Not at h
    obtain ⟨v, hv, hxv⟩ := h
    exact prod_eq_zero hv (by simp [hxv])

private theorem evalOnBool_eq_natCast_boolMonom_sum {n q d : ℕ} [NeZero q]
    (P : MvPolynomial (Fin n) (ZMod q)) (hdeg : P.totalDegree ≤ d) :
    ∃ (c₀ : ℕ) (supp : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℕ),
      (∀ A ∈ supp, A.card ≤ d) ∧
      ∀ x : Fin n → Bool,
        evalOnBool P x = ((c₀ + ∑ A ∈ supp, c A * boolMonom A x : ℕ) : ZMod q) := by
  classical
  let img := P.support.image Finsupp.support
  let supp := img.erase ∅
  let c : Finset (Fin n) → ℕ := fun A =>
    ∑ m ∈ P.support.filter (fun m => m.support = A), (P.coeff m).val
  refine ⟨c ∅, supp, c, ?_, ?_⟩
  · -- Support cardinality bound from `totalDegree ≤ d`
    intro A hA
    have hA' : A ∈ img := mem_of_mem_erase hA
    rw [mem_image] at hA'
    obtain ⟨m, hm, rfl⟩ := hA'
    have h1 : m.support.card ≤ m.sum (fun _ k => k) := by
      rw [Finsupp.sum]
      calc m.support.card = ∑ _ ∈ m.support, 1 := by simp
        _ ≤ ∑ v ∈ m.support, m v := sum_le_sum fun v hv =>
            Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    exact h1.trans ((MvPolynomial.le_totalDegree hm).trans hdeg)
  · -- Fiberwise aggregation by monomial support
    intro x
    have hev : evalOnBool P x =
        ∑ m ∈ P.support, P.coeff m * (boolMonom m.support x : ZMod q) := by
      conv_lhs => rw [P.as_sum]
      simp only [evalOnBool, map_sum]
      exact sum_congr rfl fun m _ => evalOnBool_monomial m (P.coeff m) x
    rw [hev]
    have hfib : ∑ m ∈ P.support, P.coeff m * (boolMonom m.support x : ZMod q) =
        ∑ A ∈ img, ∑ m ∈ P.support.filter (fun m => m.support = A),
          P.coeff m * (boolMonom m.support x : ZMod q) :=
      (sum_fiberwise_of_maps_to (fun m hm => mem_image_of_mem Finsupp.support hm) _).symm
    rw [hfib]
    have hinner : ∀ A ∈ img,
        ∑ m ∈ P.support.filter (fun m => m.support = A),
          P.coeff m * (boolMonom m.support x : ZMod q) =
        ((c A * boolMonom A x : ℕ) : ZMod q) := by
      intro A _
      have hsub : ∀ m ∈ P.support.filter (fun m => m.support = A),
          P.coeff m * (boolMonom m.support x : ZMod q) =
          ((P.coeff m).val : ZMod q) * (boolMonom A x : ZMod q) := by
        intro m hm
        rw [(mem_filter.mp hm).right, ZMod.natCast_zmod_val]
      rw [sum_congr rfl hsub, ← sum_mul, Nat.cast_mul, ← Nat.cast_sum]
    rw [sum_congr rfl hinner]
    by_cases h0 : ∅ ∈ img
    · rw [← insert_erase h0, sum_insert (notMem_erase ∅ img)]
      simp only [boolMonom_empty, mul_one, Nat.cast_add, Nat.cast_sum, supp]
    · have hc0 : c ∅ = 0 := by
        have hemp : P.support.filter (fun m => m.support = ∅) = ∅ := by
          rw [filter_eq_empty_iff]
          intro m hm hsupp
          exact h0 (mem_image.mpr ⟨m, hm, hsupp⟩)
        simp only [c, hemp, sum_empty]
      have hsupp_eq : supp = img := erase_eq_of_notMem h0
      simp only [hc0, zero_add, Nat.cast_sum, hsupp_eq]

private theorem choose_mul_boolMonom {n : ℕ} (a s : ℕ) (hs : 1 ≤ s)
    (A : Finset (Fin n)) (x : Fin n → Bool) :
    (a * boolMonom A x).choose s = a.choose s * boolMonom A x := by
  rcases boolMonom_eq_zero_or_one A x with h | h
  · rw [h, mul_zero, mul_zero]
    cases s with
    | zero => omega
    | succ s' => exact Nat.choose_zero_succ s'
  · rw [h, mul_one, mul_one]

private theorem exists_choose_boolMonom_sum {n d : ℕ} (c₀ : ℕ)
    (supp : Finset (Finset (Fin n))) (c : Finset (Fin n) → ℕ)
    (hcard : ∀ A ∈ supp, A.card ≤ d) :
    ∀ K : ℕ, ∃ b : Finset (Fin n) → ℕ,
      (∀ B : Finset (Fin n), b B ≠ 0 → B.card ≤ K * d) ∧
      ∀ x : Fin n → Bool,
        (c₀ + ∑ A ∈ supp, c A * boolMonom A x).choose K =
          ∑ B : Finset (Fin n), b B * boolMonom B x := by
  classical
  induction supp using Finset.induction_on with
  | empty =>
    intro K
    refine ⟨fun B => if B = ∅ then c₀.choose K else 0, ?_, ?_⟩
    · intro B hB
      have hBeq : B = ∅ := by
        by_contra hne
        simp [hne] at hB
      subst hBeq
      simp
    · intro x
      simp [boolMonom_empty]
  | insert A supp hA ih =>
    have hcard_supp : ∀ A' ∈ supp, A'.card ≤ d := fun A' hA' =>
      hcard A' (mem_insert_of_mem hA')
    have hA_card : A.card ≤ d := hcard A (mem_insert_self A supp)
    choose b hb_deg hb_eq using ih hcard_supp
    intro K
    let posAnti := (Finset.antidiagonal K).filter (fun p => 1 ≤ p.snd)
    let b' : Finset (Fin n) → ℕ := fun B' =>
      b K B' + ∑ p ∈ posAnti,
        ∑ B ∈ univ.filter (fun B : Finset (Fin n) => B ∪ A = B'),
          b p.fst B * (c A).choose p.snd
    refine ⟨b', ?_, ?_⟩
    · -- Degree bound for the updated monomial coefficients
      intro B' hB'
      by_cases h1 : b K B' ≠ 0
      · exact hb_deg K B' h1
      · push Not at h1
        simp only [b', h1, zero_add] at hB'
        obtain ⟨p, hp, hsum⟩ := exists_ne_zero_of_sum_ne_zero hB'
        obtain ⟨B, hB, hterm⟩ := exists_ne_zero_of_sum_ne_zero hsum
        have hp_anti : p.fst + p.snd = K :=
          Finset.mem_antidiagonal.mp (mem_filter.mp hp).left
        have hp_pos : 1 ≤ p.snd := (mem_filter.mp hp).right
        have hBuA : B ∪ A = B' := (mem_filter.mp hB).right
        have hBdeg : B.card ≤ p.fst * d := hb_deg p.fst B (left_ne_zero_of_mul hterm)
        calc B'.card = (B ∪ A).card := by rw [hBuA]
          _ ≤ B.card + A.card := card_union_le B A
          _ ≤ p.fst * d + d := Nat.add_le_add hBdeg hA_card
          _ = (p.fst + 1) * d := by ring
          _ ≤ (p.fst + p.snd) * d := Nat.mul_le_mul_right d (by omega)
          _ = K * d := by rw [hp_anti]
    · -- Evaluation identity via Chu–Vandermonde
      intro x
      have hadd_rearr :
          c₀ + (c A * boolMonom A x + ∑ A' ∈ supp, c A' * boolMonom A' x) =
            (c₀ + ∑ A' ∈ supp, c A' * boolMonom A' x) + c A * boolMonom A x := by ring
      rw [sum_insert hA, hadd_rearr, Nat.add_choose_eq]
      have hsplit : Finset.antidiagonal K = insert (K, 0) posAnti := by
        ext ⟨u, v⟩
        simp only [posAnti, mem_insert, mem_filter, Finset.mem_antidiagonal, Prod.mk.injEq]
        omega
      have hnotmem : (K, 0) ∉ posAnti := by simp [posAnti]
      rw [hsplit, sum_insert hnotmem, Nat.choose_zero_right, mul_one, hb_eq K x]
      have hpos_eq :
          ∑ p ∈ posAnti, (c₀ + ∑ A' ∈ supp, c A' * boolMonom A' x).choose p.fst *
            (c A * boolMonom A x).choose p.snd =
          ∑ B' : Finset (Fin n),
            (∑ p ∈ posAnti,
              ∑ B ∈ univ.filter (fun B : Finset (Fin n) => B ∪ A = B'),
                b p.fst B * (c A).choose p.snd) * boolMonom B' x := by
        have hterm : ∀ p ∈ posAnti,
            (c₀ + ∑ A' ∈ supp, c A' * boolMonom A' x).choose p.fst *
              (c A * boolMonom A x).choose p.snd =
            ∑ B' : Finset (Fin n),
              (∑ B ∈ univ.filter (fun B : Finset (Fin n) => B ∪ A = B'),
                b p.fst B * (c A).choose p.snd) * boolMonom B' x := by
          intro p hp
          have hp_pos : 1 ≤ p.snd := (mem_filter.mp hp).right
          rw [hb_eq p.fst x, choose_mul_boolMonom (c A) p.snd hp_pos A x, sum_mul]
          have hmul : ∀ B : Finset (Fin n),
              b p.fst B * boolMonom B x * ((c A).choose p.snd * boolMonom A x) =
              (b p.fst B * (c A).choose p.snd) * boolMonom (B ∪ A) x := by
            intro B
            rw [← boolMonom_mul B A x]
            ring
          simp_rw [hmul]
          rw [← sum_fiberwise (g := fun B : Finset (Fin n) => B ∪ A) univ]
          refine sum_congr rfl fun B' _ => ?_
          rw [sum_mul]
          refine sum_congr rfl fun B hB => ?_
          rw [(mem_filter.mp hB).right]
        rw [sum_congr rfl hterm]
        sum_ring
      rw [hpos_eq]
      sum_ring [b']

/-- **Lucas prime-power carry reduction:** vanishing of `P : MvPolynomial (Fin n) (ZMod (p ^ e))`
at `x` is equivalent to `e` modulo-`p` divisibility conditions on Boolean monomial sums of
degrees at most `p ^ k * d`. -/
theorem lucas_prime_pow_zero_iff {n p e d : ℕ} [hp : Fact p.Prime]
    (P : MvPolynomial (Fin n) (ZMod (p ^ e))) (hdeg : P.totalDegree ≤ d) :
    ∃ (b₀ : Fin e → ℕ) (supp : Fin e → Finset (Finset (Fin n)))
      (b : Fin e → Finset (Fin n) → ℕ),
      (∀ k : Fin e, ∀ B ∈ supp k, B.Nonempty ∧ B.card ≤ p ^ k.val * d) ∧
      ∀ x : Fin n → Bool,
        evalOnBool P x = 0 ↔
          ∀ k : Fin e, p ∣ b₀ k + ∑ B ∈ supp k, b k B * boolMonom B x := by
  classical
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.out.ne_zero⟩
  obtain ⟨c₀, supp₀, c, hcard₀, hev⟩ := evalOnBool_eq_natCast_boolMonom_sum P hdeg
  choose b_all hb_deg hb_eq using exists_choose_boolMonom_sum c₀ supp₀ c hcard₀
  refine ⟨fun k => b_all (p ^ k.val) ∅,
    fun k => (univ.erase ∅).filter (fun B => b_all (p ^ k.val) B ≠ 0),
    fun k => b_all (p ^ k.val), ?_, ?_⟩
  · intro k B hB
    have hmem := mem_filter.mp hB
    exact ⟨ne_empty_iff_nonempty.mp (ne_of_mem_erase hmem.left), hb_deg (p ^ k.val) B hmem.right⟩
  · intro x
    have hsplit : ∀ k : ℕ, ∑ B : Finset (Fin n), b_all k B * boolMonom B x =
        b_all k ∅ +
          ∑ B ∈ (univ.erase ∅).filter (fun B => b_all k B ≠ 0),
            b_all k B * boolMonom B x := by
      intro k
      conv_lhs => rw [← insert_erase (mem_univ (∅ : Finset (Fin n)))]
      rw [sum_insert (notMem_erase _ _), boolMonom_empty, mul_one]
      congr 1
      exact (sum_filter_of_ne (s := univ.erase ∅) (f := fun B => b_all k B * boolMonom B x)
        (fun B _ hne => left_ne_zero_of_mul hne)).symm
    rw [hev x, ZMod.natCast_eq_zero_iff, pow_dvd_iff_forall_dvd_choose hp.out e]
    constructor
    · intro h k
      have hk := h k.val k.isLt
      rw [hb_eq (p ^ k.val) x, hsplit (p ^ k.val)] at hk
      exact hk
    · intro h k hk
      rw [hb_eq (p ^ k) x, hsplit (p ^ k)]
      exact h ⟨k, hk⟩

/-- The alternating Boolean cube sum of any proper monomial `T ≠ univ` vanishes in any ring. -/
theorem sum_sign_boolMonom_eq_zero_of_ne_univ {R : Type*} [CommRing R] {n : ℕ}
    {T : Finset (Fin n)} (hT : T ≠ univ) :
    ∑ x : Fin n → Bool,
      (if boolCubeWeight x % 2 = 0 then (1 : R) else -1) * (boolMonom T x : R) = 0 := by
  have hex : ∃ v₀ : Fin n, v₀ ∉ T := by
    by_contra h
    push Not at h
    exact hT (eq_univ_iff_forall.mpr h)
  obtain ⟨v₀, hv₀⟩ := hex
  let flip : (Fin n → Bool) → (Fin n → Bool) := fun x => Function.update x v₀ (!x v₀)
  have hflip_inv : ∀ x, flip (flip x) = x := by
    intro x
    ext v
    by_cases hv : v = v₀
    · subst hv
      simp [flip]
    · simp [flip, hv]
  have hflip_monom : ∀ x, boolMonom T (flip x) = boolMonom T x := by
    intro x
    simp only [boolMonom]
    congr 1
    exact propext
      ⟨fun h v hv => by
        have hne : v ≠ v₀ := fun heq => hv₀ (heq ▸ hv)
        simpa [flip, hne] using h v hv,
      fun h v hv => by
        have hne : v ≠ v₀ := fun heq => hv₀ (heq ▸ hv)
        simpa [flip, hne] using h v hv⟩
  have hterm : ∀ x : Fin n → Bool,
      (if boolCubeWeight (flip x) % 2 = 0 then (1 : R) else -1) * (boolMonom T (flip x) : R) =
        -((if boolCubeWeight x % 2 = 0 then (1 : R) else -1) * (boolMonom T x : R)) := by
    intro x
    rw [hflip_monom x]
    have hwt := boolCubeWeight_flip_mod_two_iff v₀ x
    by_cases h : boolCubeWeight x % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (hwt.not.mpr (not_not.mpr h))]
      ring
    · rw [ite_eq_right h, ite_eq_left (hwt.mpr h)]
      ring
  -- Pair `x v₀ = false` with `x v₀ = true` via `flip`
  let S0 := univ.filter (fun x : Fin n → Bool => x v₀ = false)
  let S1 := univ.filter (fun x : Fin n → Bool => x v₀ = true)
  have hdisj : Disjoint S0 S1 := by
    rw [disjoint_left]
    intro x hx0 hx1
    have h0 := (mem_filter.mp hx0).right
    have h1 := (mem_filter.mp hx1).right
    simp [h0] at h1
  have hunion : S0 ∪ S1 = univ := by
    ext x
    simp only [S0, S1, mem_union, mem_filter, mem_univ, true_and]
    cases x v₀ <;> simp
  rw [← hunion, sum_union hdisj]
  have hS1 : ∑ x ∈ S1,
      (if boolCubeWeight x % 2 = 0 then (1 : R) else -1) * (boolMonom T x : R) =
      ∑ x ∈ S0,
        -((if boolCubeWeight x % 2 = 0 then (1 : R) else -1) * (boolMonom T x : R)) := by
    refine sum_nbij' flip flip ?_ ?_ (fun x _ => hflip_inv x) (fun x _ => hflip_inv x) ?_
    · intro x hx
      simp only [S0, S1, mem_filter, mem_univ, true_and] at hx ⊢
      simp [flip, hx]
    · intro x hx
      simp only [S0, S1, mem_filter, mem_univ, true_and] at hx ⊢
      simp [flip, hx]
    · intro x _
      have := hterm (flip x)
      rw [hflip_inv] at this
      exact this
  rw [hS1, sum_neg_distrib, add_neg_cancel]

/-! ### Disjoint block partitions and block-`OR` / block-`AND` helpers -/

/-- Distinct quotients modulo `d` induce disjoint blocks of `Fin n`. -/
theorem disjoint_filter_div_eq {n d m : ℕ} {t₁ t₂ : Fin m} (hne : t₁ ≠ t₂) :
    Disjoint (univ.filter fun v : Fin n => v.val / d = t₁.val)
      (univ.filter fun v : Fin n => v.val / d = t₂.val) := by
  rw [disjoint_left]
  intro v hv₁ hv₂
  exact hne (Fin.ext ((mem_filter.mp hv₁).right.symm.trans (mem_filter.mp hv₂).right))

/-- Every block `t < ⌈n / d⌉` of `{v : Fin n | v / d = t}` is nonempty. -/
theorem nonempty_filter_div_eq {n d : ℕ} (hd : 1 ≤ d) (t : Fin ((n + d - 1) / d)) :
    (univ.filter fun v : Fin n => v.val / d = t.val).Nonempty := by
  have hlt : t.val * d < n := by
    have h2 : (t.val + 1) * d ≤ n + d - 1 := (Nat.le_div_iff_mul_le (by omega)).mp t.isLt
    have h3 : (t.val + 1) * d = t.val * d + d := by ring
    omega
  exact ⟨⟨t.val * d, hlt⟩, mem_filter.mpr ⟨mem_univ _, Nat.mul_div_left t.val (by omega)⟩⟩

/-- The block-`OR` polynomial `1 - ∏_{v ∈ S} (1 - X v)` has total degree at most `S.card`. -/
theorem totalDegree_block_or_le {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (S : Finset (Fin n)) :
    (1 - ∏ v ∈ S, (1 - X v) : MvPolynomial (Fin n) R).totalDegree ≤ S.card := by
  refine (totalDegree_sub _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ v ∈ S, (1 - X v : MvPolynomial (Fin n) R).totalDegree
      ≤ ∑ _ ∈ S, 1 := sum_le_sum fun v _ =>
        (totalDegree_sub _ _).trans (max_le (by simp) (by rw [totalDegree_X]))
    _ = S.card := by simp

/-- Evaluating the block-`OR` polynomial `1 - ∏_{v ∈ S} (1 - X v)` on `x` tests whether some
`v ∈ S` has `x v = true`. -/
theorem eval_block_or {R : Type*} [CommRing R] {n : ℕ}
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    eval (boolPoint x) (1 - ∏ v ∈ S, (1 - X v) : MvPolynomial (Fin n) R) =
      if ∃ v ∈ S, x v = true then 1 else 0 := by
  simp only [map_sub, map_one, map_prod, eval_X, boolPoint]
  by_cases h : ∃ v ∈ S, x v = true
  · obtain ⟨v, hv, hxv⟩ := h
    rw [ite_eq_left ⟨v, hv, hxv⟩, prod_eq_zero hv (by simp [hxv]), sub_zero]
  · rw [ite_eq_right h]
    push Not at h
    have h1 : ∀ v ∈ S, (1 : R) - (if x v = true then 1 else 0) = 1 := fun v hv => by
      simp [h v hv]
    rw [prod_congr rfl h1, prod_const_one, sub_self]

/-- Evaluating the block-`AND` polynomial `∏_{v ∈ S} X v` on `x` tests whether every `v ∈ S` has
`x v = true`. -/
theorem eval_block_and {R : Type*} [CommSemiring R] {n : ℕ}
    (S : Finset (Fin n)) (x : Fin n → Bool) :
    eval (boolPoint x) (∏ v ∈ S, X v : MvPolynomial (Fin n) R) =
      if ∀ v ∈ S, x v = true then 1 else 0 := by
  simp only [map_prod, eval_X, boolPoint]
  by_cases h : ∀ v ∈ S, x v = true
  · rw [ite_eq_left h]
    exact prod_eq_one fun v hv => ite_eq_left (h v hv)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨v, hv, hxv⟩ := h
    exact prod_eq_zero hv (ite_eq_right hxv)

/-- Equivalence splitting `Fin n → Bool` into independent Boolean assignments on each block of a
disjoint covering family `B : Fin m → Finset (Fin n)`. -/
@[expose] noncomputable def partitionBoolEquiv {n m : ℕ}
    (B : Fin m → Finset (Fin n))
    (hdisj : ∀ t₁ t₂ : Fin m, t₁ ≠ t₂ → Disjoint (B t₁) (B t₂))
    (hcov : ∀ v : Fin n, ∃ t : Fin m, v ∈ B t) :
    (Fin n → Bool) ≃ ∀ t : Fin m, {v : Fin n // v ∈ B t} → Bool where
  toFun x t v := x v.val
  invFun f v := f (hcov v).choose ⟨v, (hcov v).choose_spec⟩
  left_inv x := by
    ext v
    rfl
  right_inv f := by
    funext t ⟨v, hv⟩
    dsimp only
    have ht : (hcov v).choose = t := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj _ _ hne) (hcov v).choose_spec hv
    have hstep : ∀ (t' : Fin m) (ht' : t' = t) (hmem : v ∈ B t'),
        f t' ⟨v, hmem⟩ = f t ⟨v, hv⟩ := by
      rintro _ rfl _
      rfl
    exact hstep (hcov v).choose ht (hcov v).choose_spec

/-- The alternating weight sum over all Boolean assignments to a nonempty block `S` vanishes. -/
theorem sum_neg_one_pow_card_eq_zero {n : ℕ} {S : Finset (Fin n)} (hS : S.Nonempty) :
    ∑ g : {v : Fin n // v ∈ S} → Bool,
      (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ S} => g v = true).card = 0 := by
  have h1 : ∀ g : {v : Fin n // v ∈ S} → Bool,
      (-1 : ℤ) ^ (univ.filter fun v : {v : Fin n // v ∈ S} => g v = true).card =
        ∏ v : {v : Fin n // v ∈ S}, if g v = true then (-1 : ℤ) else 1 := fun g => by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  simp_rw [h1]
  have hps :
      ∏ v : {v : Fin n // v ∈ S}, ∑ b : Bool, (if b = true then (-1 : ℤ) else 1) =
        ∑ g : {v : Fin n // v ∈ S} → Bool,
          ∏ v : {v : Fin n // v ∈ S}, if g v = true then (-1 : ℤ) else 1 :=
    Fintype.prod_sum (fun (_ : {v : Fin n // v ∈ S}) (b : Bool) =>
      if b = true then (-1 : ℤ) else 1)
  rw [← hps]
  obtain ⟨v₀, hv₀⟩ := hS
  exact prod_eq_zero (mem_univ ⟨v₀, hv₀⟩) (by simp)

end Cslib.NumberTheory.BooleanAxKatz
