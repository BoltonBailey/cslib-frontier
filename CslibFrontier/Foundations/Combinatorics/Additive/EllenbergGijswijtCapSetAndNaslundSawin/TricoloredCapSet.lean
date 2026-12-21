/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin.Internal
import CslibFrontier.Foundations.Combinatorics.Additive.EllenbergGijswijtCapSetAndNaslundSawin.SliceRank
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tri-colored sum-free, Ellenberg–Gijswijt cap-set, and Pellegrino bounds

Pure-algebraic, zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of the Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans tri-colored sum-free bounds
([BlasiakChurchCohnGrochowNaslundSawinUmans2017]), Ellenberg–Gijswijt odd-prime cap-set bounds on
Mathlib's `ThreeAPFree` ([EllenbergGijswijt2017]), rational Cramer monomial-count bounds, and the
explicit `20`-element Pellegrino cap set in `AG(4, 3)` ([Pellegrino1970], [Edel2004]) with its
coordinate-concatenation product powers.

## Main definitions

* `Cslib.Combinatorics.SliceRankMethod.lowDegMonomialCount`: degree-bounded monomial count
  `#{α : Fin n → Fin p | 3 * ∑ i, (α i).val ≤ (p - 1) * n}`.
* `Cslib.Combinatorics.SliceRankMethod.pellegrinoCap4`: the `20`-element punctured quadric cap set
  in `Fin 4 → ZMod 3`.

## Main results

* `Cslib.Combinatorics.SliceRankMethod.card_tricoloredSumFree_shift_le_lowDeg`,
  `Cslib.Combinatorics.SliceRankMethod.card_tricoloredSumFree_prod_le_lowDeg`,
  `Cslib.Combinatorics.SliceRankMethod.card_tricoloredSumFree_le_lowDeg`,
  `Cslib.Combinatorics.SliceRankMethod.tricoloredSumFree_pow_mul_le_all_prime`: all-prime
  tri-colored sum-free bounds with label shifts and uniform saving `20 ^ n * m ≤ 3 * (19 * p) ^ n`.
* `Cslib.Combinatorics.SliceRankMethod.lowDegMonomialCount_pow_le_of_weight`,
  `Cslib.Combinatorics.SliceRankMethod.lowDegMonomialCount_pow_le_all_prime`: integer-weight
  Cramer certificates and all-prime monomial-count saving.
* `Cslib.Combinatorics.SliceRankMethod.threeAPFree_zmod3_iff`,
  `Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_le_lowDeg`,
  `Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_zmod3_cube_le`,
  `Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_all_odd_prime_le`: Ellenberg–Gijswijt
  odd-prime cap-set bounds on `ThreeAPFree`.
* `Cslib.Combinatorics.SliceRankMethod.exists_threeAPFree_prodConcat`,
  `Cslib.Combinatorics.SliceRankMethod.threeAPFree_and_card_pellegrinoCap4`,
  `Cslib.Combinatorics.SliceRankMethod.exists_threeAPFree_zmod3_twenty_pow`: product cap sets,
  verification of `#pellegrinoCap4 = 20`, and `20 ^ m > 2 ^ (4 * m)` cap sets in `(ZMod 3)^(4 * m)`.

## References

* J. Blasiak, T. Church, H. Cohn, J. A. Grochow, E. Naslund, W. F. Sawin, and C. Umans, *On cap
  sets and the group-theoretic approach to matrix multiplication*, Discrete Analysis (2017)
  [BlasiakChurchCohnGrochowNaslundSawinUmans2017].
* J. S. Ellenberg and D. Gijswijt, *On large subsets of `𝔽_q^n` with no three-term arithmetic
  progression*, Annals of Mathematics (2017) [EllenbergGijswijt2017].
* G. Pellegrino, *Sul massimo ordine delle calotte in `S_{4, 3}`*, Matematiche (1970)
  [Pellegrino1970]; Y. Edel, *Extensions of generalized product caps*, Designs, Codes and
  Cryptography (2004) [Edel2004].
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SliceRankMethod

open Finset
open scoped BigOperators
open Internal

/-- Degree-bounded monomial count `#{α : Fin n → Fin p | 3 * ∑ i, (α i).val ≤ (p - 1) * n}`. -/
@[expose] def lowDegMonomialCount (p n : ℕ) : ℕ :=
  #(univ.filter fun α : Fin n → Fin p => 3 * (∑ i : Fin n, (α i).val) ≤ (p - 1) * n)

/-- Pure-`ℕ` homogenized Cramer bound for `lowDegMonomialCount` cubed. -/
private theorem homog_cramer_cube_le {p n a b : ℕ} (hab : a ≤ b) :
    (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n * lowDegMonomialCount p n ^ 3 ≤
      (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ (3 * n) := by
  let K : ℕ := (p - 1) * n
  let M : Finset (Fin n → Fin p) := univ.filter fun α => 3 * (∑ i : Fin n, (α i).val) ≤ K
  let wt (α : Fin n → Fin p) : ℕ := ∏ i : Fin n, (a ^ (α i).val * b ^ (p - 1 - (α i).val))
  have hwt_eq (α : Fin n → Fin p) :
      wt α = a ^ (∑ i : Fin n, (α i).val) * b ^ (K - ∑ i : Fin n, (α i).val) := by
    have hsum : (∑ i : Fin n, (p - 1 - (α i).val)) + ∑ i : Fin n, (α i).val = K := by
      rw [← sum_add_distrib,
        sum_congr rfl fun i _ => Nat.sub_add_cancel (Nat.le_sub_one_of_lt (α i).isLt)]
      simp [K, mul_comm]
    simp only [wt, prod_mul_distrib, prod_pow_eq_pow_sum,
      show ∑ i : Fin n, (p - 1 - (α i).val) = K - ∑ i : Fin n, (α i).val by omega]
  have hterm {α β γ} (hα : α ∈ M) (hβ : β ∈ M) (hγ : γ ∈ M) :
      (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n ≤ wt α * wt β * wt γ := by
    have ⟨_, _, _⟩ := And.intro (mem_filter.mp hα).right
      (And.intro (mem_filter.mp hβ).right (mem_filter.mp hγ).right)
    set d := (∑ i : Fin n, (α i).val) + (∑ i : Fin n, (β i).val) + (∑ i : Fin n, (γ i).val)
    rw [show (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n = a ^ d * a ^ (K - d) * b ^ (2 * K) by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc 2, ← pow_add, show d + (K - d) = K by omega],
      show wt α * wt β * wt γ = a ^ d * b ^ (K - d) * b ^ (2 * K) by
        rw [hwt_eq α, hwt_eq β, hwt_eq γ, mul_assoc (a ^ d), ← pow_add,
          show (K - d) + 2 * K =
            (K - ∑ i, (α i).val) + (K - ∑ i, (β i).val) + (K - ∑ i, (γ i).val) by omega]
        simp only [d, pow_add]
        ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab _))
  calc (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n * lowDegMonomialCount p n ^ 3
      = ∑ _α ∈ M, ∑ _β ∈ M, ∑ _γ ∈ M, (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n := by
          sum_ring [lowDegMonomialCount, M, K, pow_three]
    _ ≤ (∑ α, wt α) ^ 3 := (sum_le_sum fun _ hα => sum_le_sum fun _ hβ =>
          sum_le_sum fun _ hγ => hterm hα hβ hγ).trans <|
        (by sum_ring [pow_three] : _ = (∑ α ∈ M, wt α) ^ 3).trans_le
          (Nat.pow_le_pow_left (sum_le_sum_of_subset (subset_univ M)) 3)
    _ = (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ (3 * n) := by
          rw [← Fintype.prod_sum fun (_ : Fin n) (j : Fin p) => a ^ j.val * b ^ (p - 1 - j.val),
            prod_const, card_univ, Fintype.card_fin,
            Fin.sum_univ_eq_sum_range (fun j => a ^ j * b ^ (p - 1 - j)) p, ← pow_mul, mul_comm n 3]

private theorem lowDeg_pow_le_of_cramer_cube {p n a b q r : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (h : q ^ 3 * (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ 3 ≤
      r ^ 3 * (a ^ (p - 1) * b ^ (2 * (p - 1)))) :
    q ^ n * lowDegMonomialCount p n ≤ r ^ n := by
  let D := a ^ (p - 1) * b ^ (2 * (p - 1))
  refine (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp (Nat.le_of_mul_le_mul_left ?_
    (pow_pos (Nat.mul_pos (pow_pos ha (p - 1)) (pow_pos (ha.trans_le hab) (2 * (p - 1)))) n))
  rw [mul_pow (q ^ n), pow_right_comm q n 3, mul_left_comm, pow_right_comm r n 3,
    mul_comm (D ^ n) ((r ^ 3) ^ n), ← mul_pow]
  refine (Nat.mul_le_mul_left _ (homog_cramer_cube_le hab)).trans ?_
  rw [pow_mul _ 3 n, ← mul_pow]
  exact Nat.pow_le_pow_left h n

private theorem zmod_one_sub_pow_eq_ite (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    1 - x ^ (p - 1) = if x = 0 then 1 else 0 := by
  split_ifs with hx
  · rw [hx, zero_pow (Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt), sub_zero]
  · rw [ZMod.pow_card_sub_one_eq_one hx, sub_self]

private def expDeg (p : ℕ) [NeZero p] : Option (Fin (p - 1) → Fin 4) → Fin 3 → Fin p
  | none, _ => 0
  | some s, j => ⟨#{t : Fin (p - 1) | s t = j.castSucc},
      (card_le_univ _).trans_lt (by simpa using Nat.sub_lt (NeZero.pos p) Nat.zero_lt_one)⟩

private def expCoef (p : ℕ) : Option (Fin (p - 1) → Fin 4) → ZMod p → ZMod p
  | none, _ => 1
  | some s, d => -(d ^ #{t : Fin (p - 1) | s t = 3})

private theorem shifted_expansion (p : ℕ) [Fact p.Prime] (a b c d : ZMod p) :
    (1 : ZMod p) - (a + b + c + d) ^ (p - 1) =
      ∑ e : Option (Fin (p - 1) → Fin 4), expCoef p e d *
        (a ^ (expDeg p e 0).val * b ^ (expDeg p e 1).val * c ^ (expDeg p e 2).val) := by
  rw [Fintype.sum_option, sub_eq_add_neg]
  simp only [expCoef, expDeg, Fin.val_zero, pow_zero, mul_one, add_right_inj, neg_mul,
    sum_neg_distrib]
  refine congrArg (-·) (Eq.trans (by simp [Fin.sum_univ_four, add_assoc] :
      (a + b + c + d) ^ (p - 1) = ∏ _ : Fin (p - 1), ∑ j : Fin 4, ![a, b, c, d] j) ?_)
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← prod_fiberwise_of_maps_to (g := s) (t := (univ : Finset (Fin 4))) (fun _ _ => mem_univ _)]
  refine (prod_congr rfl fun j _ =>
    (prod_congr rfl fun _ hi => by rw [(mem_filter.mp hi).right]).trans (prod_const _)).trans ?_
  simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc]
  ring

private theorem tagged_sum_rank {F A H ι μ : Type*} [CommSemiring F] [Fintype H] {k : ℕ}
    (S : Finset ι) (M : Finset μ) (tag : Fin k → A → H)
    (coef : ι → (Fin k → H) → F) (lbl : ι → Fin k → μ) (basis : Fin k → μ → A → F)
    (hcov : ∀ ω ∈ S, ∃ j : Fin k, lbl ω j ∈ M)
    {T : (Fin k → A) → F}
    (hT : ∀ x, T x = ∑ ω ∈ S, coef ω (fun j => tag j (x j)) *
      ∏ j, basis j (lbl ω j) (x j)) :
    HasOrderSliceRankLe F k T (k * #M * Fintype.card H) := by
  classical
  rw [mul_assoc, ← card_univ, ← card_product]
  refine hasOrderSliceRankLe_of_covered_sum (S ×ˢ (univ : Finset (Fin k → H))) _
    (fun w => coef w.fst w.snd) (fun w j => (lbl w.fst j, w.snd j))
    (fun j l a => if l.snd = tag j a then basis j l.fst a else 0)
    (fun w hw => (hcov w.fst (mem_product.mp hw).left).imp fun j hj =>
      mem_product.mpr ⟨hj, mem_univ _⟩)
    fun x => ?_
  rw [hT, sum_product]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_eq_single (fun j => tag j (x j)) (fun b _ hb =>
    let ⟨i, hi⟩ := Function.ne_iff.mp hb
    mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (ite_eq_right hi))) (by simp)]
  simp

/-- A labelled slice-rank bound for tricolored families with a shift depending
on the labels. Both the admissibility test and the shift may be arbitrary.
This original variant permits carries from any section of a quotient map. -/
theorem card_tricoloredSumFree_shift_le_lowDeg (p : ℕ) [Fact p.Prime] {n m : ℕ}
    {H : Type*} [Fintype H]
    (x y z : Fin m → Fin n → ZMod p) (X Y Z : Fin m → H)
    (ok : H → H → H → Prop) (c : H → H → H → Fin n → ZMod p)
    (hdiag : ∀ i j k : Fin m, x i + y j + z k + c (X i) (Y j) (Z k) = 0 ∧
      ok (X i) (Y j) (Z k) ↔ i = j ∧ j = k) :
    m ≤ 3 * lowDegMonomialCount p n * Fintype.card H := by
  classical
  let tag : Fin 3 → Fin m → H := ![X, Y, Z]
  let g (a : Fin 3 → H) : ZMod p := if ok (a 0) (a 1) (a 2) then 1 else 0
  let T (f : Fin 3 → Fin m) : ZMod p :=
    (∏ l : Fin n, (1 - (x (f 0) l + y (f 1) l + z (f 2) l +
      c (X (f 0)) (Y (f 1)) (Z (f 2)) l) ^ (p - 1))) * g (fun i => tag i (f i))
  have hT_diag (f : Fin 3 → Fin m) : T f ≠ 0 ↔ ∀ i j : Fin 3, f i = f j := by
    have h := hdiag (f 0) (f 1) (f 2)
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply] at h
    change (∏ l, _) * (if ok (X (f 0)) (Y (f 1)) (Z (f 2)) then (1 : ZMod p) else 0) ≠ 0 ↔ _
    simp only [mul_ne_zero_iff, prod_ne_zero_iff, zmod_one_sub_pow_eq_ite p, mem_univ,
      forall_true_left, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not, h]
    exact ⟨fun ⟨h₁, h₂⟩ i j => by fin_cases i <;> fin_cases j <;> simp [h₁, h₂],
      fun h => ⟨h 0 1, h 1 2⟩⟩
  let M := univ.filter fun α : Fin n → Fin p => 3 * (∑ l : Fin n, (α l).val) ≤ (p - 1) * n
  let lbl (ω : Fin n → Option (Fin (p - 1) → Fin 4)) (j : Fin 3) (l : Fin n) := expDeg p (ω l) j
  have hcov (ω : Fin n → Option (Fin (p - 1) → Fin 4)) (_ : ω ∈ univ) : ∃ j, lbl ω j ∈ M := by
    have hsum : ∑ l, ((lbl ω 0 l).val + (lbl ω 1 l).val + (lbl ω 2 l).val) ≤ (p - 1) * n :=
      (sum_le_sum (g := fun _ => p - 1) fun l _ => by
        dsimp only [lbl, expDeg]
        rcases ω l with _ | s
        · simp
        · simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc]
          have hf := card_eq_sum_card_fiberwise (f := s) (s := univ)
            (t := (univ : Finset (Fin 4))) (fun _ _ => mem_univ _)
          simp only [Fin.sum_univ_four, card_univ, Fintype.card_fin] at hf
          omega).trans_eq (by simp [mul_comm])
    by_contra! h
    simp only [M, mem_filter, mem_univ, true_and, not_le] at h
    simp only [sum_add_distrib] at hsum
    linarith [h 0, h 1, h 2]
  simpa only [Fintype.card_fin, lowDegMonomialCount, M] using
    (hasOrderSliceRankLe_diagonal_iff (ZMod p) (by decide : 2 ≤ 3) hT_diag _).mp
      (tagged_sum_rank univ M tag
        (fun ω a => (∏ l : Fin n, expCoef p (ω l) (c (a 0) (a 1) (a 2) l)) * g a)
        lbl (fun j α i => ∏ l : Fin n, ![x, y, z] j i l ^ (α l).val) hcov fun f => by
          simp_rw [T, shifted_expansion p]
          rw [Fintype.prod_sum, sum_mul]
          refine sum_congr rfl fun ω _ => ?_
          rw [prod_mul_distrib, Fin.prod_univ_three, mul_right_comm, ← prod_mul_distrib,
            ← prod_mul_distrib]
          rfl)

/-- Helper for the mixed pair-sumset bound, after
[BlasiakChurchCohnGrochowNaslundSawinUmans2017, Theorem 4.14]. This proves the
prime-field slice step with a label factor, leaving the prime-power case and
the real exponential estimate to the source. Splitting each slice on a label
requires only addition and zero on the label type. -/
theorem card_tricoloredSumFree_prod_le_lowDeg (p : ℕ) [Fact p.Prime] {n m : ℕ}
    {H : Type*} [Fintype H] [Add H] [Zero H]
    (x y z : Fin m → Fin n → ZMod p) (X Y Z : Fin m → H)
    (hdiag : ∀ i j k : Fin m, x i + y j + z k = 0 ∧ X i + Y j + Z k = 0 ↔ i = j ∧ j = k) :
    m ≤ 3 * lowDegMonomialCount p n * Fintype.card H :=
  card_tricoloredSumFree_shift_le_lowDeg p x y z X Y Z (fun a b c => a + b + c = 0)
    (fun _ _ _ => 0) (by simpa using hdiag)

/-- **Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans (2017) All-Prime Tri-Colored Sum-Free
Theorem** (covering every prime `p ≥ 2`, including `p = 2`, and all `n, m : ℕ`). -/
theorem card_tricoloredSumFree_le_lowDeg (p : ℕ) [Fact p.Prime] {n m : ℕ}
    (x y z : Fin m → Fin n → ZMod p)
    (hdiag : ∀ i j k : Fin m, x i + y j + z k = 0 ↔ i = j ∧ j = k) :
    m ≤ 3 * lowDegMonomialCount p n := by
  simpa using card_tricoloredSumFree_prod_le_lowDeg p x y z (fun _ => (0 : ZMod 1))
    (fun _ => 0) (fun _ => 0) (by simpa using hdiag)

/-- Over `ZMod 3`, Mathlib's `ThreeAPFree` is equivalent to `x + y + z = 0 → x = y ∧ y = z`. -/
theorem threeAPFree_zmod3_iff {n : ℕ} (A : Set (Fin n → ZMod 3)) :
    ThreeAPFree A ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z := by
  have heq (x y z : Fin n → ZMod 3) : x + y = z + z ↔ x + y + z = 0 := by
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply,
      show ∀ a b c : ZMod 3, a + b = c + c ↔ a + b + c = 0 by decide]
  refine ⟨fun hA x hx y hy z hz h =>
    ⟨(hA hx hz hy ((heq x y z).mpr h)).trans (hA.eq_right hx hz hy ((heq x y z).mpr h)),
     (hA.eq_right hx hz hy ((heq x y z).mpr h)).symm⟩,
    fun hA a ha b hb c hc h => let ⟨h1, h2⟩ := hA a ha c hc b hb ((heq a c b).mp h)
      h1.trans h2⟩

/-- **Ellenberg–Gijswijt (2017) Cap-Set Theorem** for every odd prime `p` (`p ≠ 2`) and `n : ℕ`,
stated on Mathlib's `ThreeAPFree`. -/
theorem card_threeAPFree_le_lowDeg (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {n : ℕ}
    {A : Finset (Fin n → ZMod p)} (hA : ThreeAPFree (A : Set (Fin n → ZMod p))) :
    #A ≤ 3 * lowDegMonomialCount p n := by
  have h2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ fun h20 =>
    hp (le_antisymm (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h20))
      (Fact.out : p.Prime).two_le)
  let e : Fin #A ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  refine card_tricoloredSumFree_le_lowDeg p (fun i => (2 : ZMod p)⁻¹ • (e i).val)
    (fun i => (2 : ZMod p)⁻¹ • (e i).val) (fun i => -(e i).val) fun i j k => ⟨fun hsum => ?_, ?_⟩
  · have hxy : (e i).val + (e j).val = (e k).val + (e k).val := funext fun l => by
      have hl := congr_fun hsum l
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] at hl ⊢
      linear_combination 2 * hl - ((e i).val l + (e j).val l) * h2
    have hkj := hA.eq_right (mem_coe.mpr (e i).prop) (mem_coe.mpr (e k).prop)
      (mem_coe.mpr (e j).prop) hxy
    exact ⟨e.injective (Subtype.ext ((hA (mem_coe.mpr (e i).prop) (mem_coe.mpr (e k).prop)
      (mem_coe.mpr (e j).prop) hxy).trans hkj)), e.injective (Subtype.ext hkj.symm)⟩
  · rintro ⟨rfl, rfl⟩
    exact funext fun l => by
      change (2 : ZMod p)⁻¹ * (e i).val l + (2 : ZMod p)⁻¹ * (e i).val l + -(e i).val l = 0
      linear_combination (e i).val l * h2

/-- **Division-free rational Ellenberg–Gijswijt bound on `(ZMod 3)^n`:**
`5625 ^ n * #A ^ 3 ≤ 27 * 117649 ^ n` (`117649 / 5625 ≈ 20.9154 < 27`, effective base
`(117649 / 5625)^(1/3) ≈ 2.7552 < 3`). -/
theorem card_threeAPFree_zmod3_cube_le {n : ℕ} {A : Finset (Fin n → ZMod 3)}
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    5625 ^ n * #A ^ 3 ≤ 27 * 117649 ^ n := by
  have hc := homog_cramer_cube_le (p := 3) (n := n) (a := 3) (b := 5) (by decide)
  rw [show (3 ^ (3 - 1) * 5 ^ (2 * (3 - 1)) : ℕ) = 5625 by decide, pow_mul,
    show (∑ j ∈ range 3, 3 ^ j * 5 ^ (3 - 1 - j)) ^ 3 = 117649 by decide] at hc
  exact (Nat.mul_le_mul_left (5625 ^ n) (Nat.pow_le_pow_left
    (card_threeAPFree_le_lowDeg 3 (by decide) hA) 3)).trans <| (by ring :
      5625 ^ n * (3 * lowDegMonomialCount 3 n) ^ 3 =
      27 * (5625 ^ n * lowDegMonomialCount 3 n ^ 3)) ▸ Nat.mul_le_mul_left 27 hc

private theorem weight_le (p n u v : ℕ) :
    (u ^ (p - 1) * v ^ (2 * (p - 1))) ^ n * lowDegMonomialCount p n ^ 3 ≤
      (∑ j ∈ range p, u ^ j * v ^ (p - 1 - j)) ^ (3 * n) := by
  rcases le_total u v with h | h
  · exact homog_cramer_cube_le h
  rw [← sum_range_reflect, sum_congr rfl fun j hj => by
    rw [Nat.sub_sub_self (Nat.le_sub_one_of_lt (mem_range.mp hj)), mul_comm]]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ n)) (homog_cramer_cube_le h)
  rw [two_mul, pow_add, pow_add]
  nlinarith only [Nat.mul_le_mul_left (u ^ (p - 1) * v ^ (p - 1)) (Nat.pow_le_pow_left h (p - 1))]

/-- An integer weight certificate for a rational monomial-count exponent. -/
theorem lowDegMonomialCount_pow_le_of_weight {p u v a e : ℕ} (hu : 0 < u)
    (h : (∑ j ∈ range p, u ^ j * v ^ (p - 1 - j)) ^ (3 * e) ≤
      (u ^ (p - 1) * v ^ (2 * (p - 1))) ^ e * p ^ (3 * a)) (n : ℕ) :
    lowDegMonomialCount p n ^ e ≤ (p ^ n) ^ a := by
  have hp : 0 < (u ^ (p - 1) * v ^ (2 * (p - 1))) ^ e := by
    by_cases h1 : p ≤ 1
    · simp [Nat.sub_eq_zero_of_le h1]
    have hn := single_le_sum (f := fun j => u ^ j * v ^ (p - 1 - j))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show p - 1 < p by omega))
    exact Nat.pos_of_mul_pos_right ((Nat.pow_pos (n := 3 * e)
      ((by simpa using pow_pos hu (p - 1) :
        0 < u ^ (p - 1) * v ^ (p - 1 - (p - 1))).trans_le hn)).trans_le h)
  have H := Nat.pow_le_pow_left (weight_le p n u v) e
  rw [mul_pow, pow_right_comm _ n, pow_right_comm _ 3, ← pow_mul _ (3 * n),
    show 3 * n * e = 3 * e * n by ring, pow_mul _ (3 * e)] at H
  have H' := H.trans (Nat.pow_le_pow_left h n)
  rw [mul_pow _ (p ^ (3 * a)), pow_right_comm p, mul_comm 3 a, pow_mul _ a 3] at H'
  exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left H' (by positivity))

private theorem cramer_rat_ratio_le {p : ℕ} (hp : 13 ≤ p) :
    25 ^ 3 * (∑ j ∈ range p, (p - 1) ^ j * p ^ (p - 1 - j)) ^ 3 ≤
      (23 * p) ^ 3 * ((p - 1) ^ (p - 1) * p ^ (2 * (p - 1))) := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
  have hpm : 44 * (m + 1) ^ (m + 1) ≤ 125 * m ^ (m + 1) := by
    induction m, (by omega : 12 ≤ m) using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      have h3 : k ^ (k + 1) * (k + 2) ^ (k + 2) ≤ (k + 1) ^ (k + 1) * (k + 1) ^ (k + 2) := by
        have h2 := Nat.mul_le_mul_left (k + 1) <|
          (sum_le_sum_of_subset (f := fun i => (k * (k + 2)) ^ i * 1 ^ (k + 1 - i) *
            (k + 1).choose i) (insert_subset (mem_range.mpr (Nat.lt_succ_of_lt k.lt_succ_self))
              (singleton_subset_iff.mpr (mem_range.mpr (k + 1).lt_succ_self)))).trans_eq
            ((add_pow ..).symm.trans (congrArg (· ^ (k + 1)) (by ring : _ = (k + 1) ^ 2)))
        simp only [sum_pair (by omega : k ≠ k + 1), one_pow, mul_one, Nat.choose_succ_self_right,
          Nat.choose_self, pow_succ' (k * (k + 2)) k] at h2
        rw [← pow_mul, two_mul, pow_add (k + 1), mul_left_comm, ← pow_succ' (k + 1)] at h2
        rw [pow_succ (k + 2), ← mul_assoc, ← mul_pow, pow_succ' (k * (k + 2)) k]
        exact (Nat.le_add_right _ ((k * (k + 2)) ^ k)).trans (h2.trans' (le_of_eq (by ring)))
      exact Nat.le_of_mul_le_mul_left ((mul_left_comm ..).trans_le ((mul_assoc 44 ..).symm.trans_le
        ((Nat.mul_le_mul_right _ (ih (by omega))).trans ((mul_assoc 125 ..).trans_le
          ((Nat.mul_le_mul_left 125 h3).trans_eq (mul_left_comm ..)))))) (by positivity)
  set P := (m + 1) ^ (m + 1)
  have hsum : (∑ j ∈ range (m + 1), m ^ j * (m + 1) ^ (m - j)) + m ^ (m + 1) = P := by
    zify [P]
    linarith [by simpa using geom_sum₂_mul (m : ℤ) (m + 1) (m + 1)]
  have hS : 125 * (∑ j ∈ range (m + 1), m ^ j * (m + 1) ^ (m - j)) ≤ 81 * P := by omega
  have hD : 44 * P ^ 3 ≤ 125 * ((m + 1) ^ 3 * (m ^ m * (m + 1) ^ (2 * m))) := by
    convert Nat.mul_le_mul_right (P ^ 2) (hpm.trans (Nat.mul_le_mul_left 125
      (pow_succ' m m ▸ Nat.mul_le_mul_right (m ^ m) (by omega : m ≤ m + 1)))) using 1 <;>
      simp only [P, pow_succ'] <;> ring
  have hS3 := mul_pow 125 _ 3 ▸ mul_pow 81 P 3 ▸ Nat.pow_le_pow_left hS 3
  refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 125 ^ 3)
  rw [Nat.add_sub_cancel, mul_pow, mul_left_comm (125 ^ 3) (25 ^ 3), mul_assoc (23 ^ 3)]
  exact (Nat.mul_le_mul_left (25 ^ 3) hS3).trans <| (mul_assoc (25 ^ 3) _ _).symm.trans_le <|
    (Nat.mul_le_mul_right (P ^ 3) (by decide : 25 ^ 3 * 81 ^ 3 ≤ 125 ^ 2 * 23 ^ 3 * 44)).trans <|
      (mul_assoc _ 44 _).trans_le <| (Nat.mul_le_mul_left _ hD).trans_eq (by ring)

private theorem odd_prime_lowDeg_pow_le (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ℕ) :
    25 ^ n * lowDegMonomialCount p n ≤ (23 * p) ^ n := by
  have hp3 : 3 ≤ p := Nat.lt_of_le_of_ne (Fact.out : p.Prime).two_le hp.symm
  by_cases hp3eq : p = 3
  · subst hp3eq
    exact lowDeg_pow_le_of_cramer_cube (a := 3) (b := 5) (by decide) (by decide) (by decide)
  refine lowDeg_pow_le_of_cramer_cube (a := p - 1) (b := p) (by omega) (Nat.sub_le p 1) ?_
  by_cases hp13 : p < 13
  · have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
    have h9 : p ≠ 9 := fun h => (by decide : ¬ Nat.Prime 9) (h ▸ Fact.out)
    rcases (by omega : p = 5 ∨ p = 7 ∨ p = 11) with rfl | rfl | rfl <;> decide
  · exact cramer_rat_ratio_le (by omega)

/-- Uniform monomial-count estimate for every prime, including two. -/
theorem lowDegMonomialCount_pow_le_all_prime (p : ℕ) [Fact p.Prime] (n : ℕ) :
    20 ^ n * lowDegMonomialCount p n ≤ (19 * p) ^ n := by
  by_cases hp2 : p = 2
  · subst hp2
    exact lowDeg_pow_le_of_cramer_cube (a := 1) (b := 2) (by decide) (by decide) (by decide)
  · refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 25 ^ n)
    exact (mul_left_comm ..).trans_le <| (Nat.mul_le_mul_left (20 ^ n)
      (odd_prime_lowDeg_pow_le p hp2 n)).trans <| (mul_pow 20 _ n).symm ▸ (mul_pow 25 _ n).symm ▸
        Nat.pow_le_pow_left (by omega) n

/-- **Universal all-prime (`p ≥ 2`, including `p = 2`) zero-`Real` exponential tri-colored saving:**
`20 ^ n * m ≤ 3 * (19 * p) ^ n`. -/
theorem tricoloredSumFree_pow_mul_le_all_prime (p : ℕ) [Fact p.Prime] {n m : ℕ}
    (x y z : Fin m → Fin n → ZMod p)
    (hdiag : ∀ i j k : Fin m, x i + y j + z k = 0 ↔ i = j ∧ j = k) :
    20 ^ n * m ≤ 3 * (19 * p) ^ n :=
  (Nat.mul_le_mul_left (20 ^ n) (card_tricoloredSumFree_le_lowDeg p x y z hdiag)).trans <|
    (mul_left_comm (20 ^ n) 3 _).trans_le
      (Nat.mul_le_mul_left 3 (lowDegMonomialCount_pow_le_all_prime p n))

/-- **Universal all-odd-prime (`p ≥ 3`) pure-`ℕ` exponential cap-set bound:**
`25 ^ n * #A ≤ 3 * (23 * p) ^ n`. -/
theorem card_threeAPFree_all_odd_prime_le (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {n : ℕ}
    {A : Finset (Fin n → ZMod p)} (hA : ThreeAPFree (A : Set (Fin n → ZMod p))) :
    25 ^ n * #A ≤ 3 * (23 * p) ^ n :=
  (Nat.mul_le_mul_left (25 ^ n) (card_threeAPFree_le_lowDeg p hp hA)).trans <|
    (mul_left_comm (25 ^ n) 3 _).trans_le (Nat.mul_le_mul_left 3 (odd_prime_lowDeg_pow_le p hp n))

private theorem threeAPFree_prodConcatFinset {p n₁ n₂ : ℕ} {A : Finset (Fin n₁ → ZMod p)}
    {B : Finset (Fin n₂ → ZMod p)} (hA : ThreeAPFree (A : Set (Fin n₁ → ZMod p)))
    (hB : ThreeAPFree (B : Set (Fin n₂ → ZMod p))) :
    ThreeAPFree (prodConcatFinset A B : Set (Fin (n₁ + n₂) → ZMod p)) := fun _ ha _ hb _ hc h => by
  obtain ⟨_, _, _, haA, haB, hcA, hcB, hbA, hbB, rfl, rfl, rfl, h1, h2⟩ :=
    prodConcatFinset_threeAP_decomp (mem_coe.mp ha) (mem_coe.mp hc) (mem_coe.mp hb)
      (by rwa [two_nsmul])
  rw [two_nsmul] at h1 h2
  rw [hA (mem_coe.mpr haA) (mem_coe.mpr hbA) (mem_coe.mpr hcA) h1,
    hB (mem_coe.mpr haB) (mem_coe.mpr hbB) (mem_coe.mpr hcB) h2]

/-- Coordinate-concatenation product preserves `ThreeAPFree` and multiplies cardinalities. -/
theorem exists_threeAPFree_prodConcat {p n₁ n₂ : ℕ} {A : Finset (Fin n₁ → ZMod p)}
    {B : Finset (Fin n₂ → ZMod p)} (hA : ThreeAPFree (A : Set (Fin n₁ → ZMod p)))
    (hB : ThreeAPFree (B : Set (Fin n₂ → ZMod p))) :
    ∃ C : Finset (Fin (n₁ + n₂) → ZMod p),
      ThreeAPFree (C : Set (Fin (n₁ + n₂) → ZMod p)) ∧ #C = #A * #B :=
  ⟨prodConcatFinset A B, threeAPFree_prodConcatFinset hA hB, card_prodConcatFinset A B⟩

/-- **Explicit `20`-element cap set in `AG(4, 3)`** (realizing the maximum cap size `20` established
for `PG(4, 3)` by Pellegrino, 1970): the punctured isotropic cone
`{x : Fin 4 → ZMod 3 | x ≠ 0 ∧ x 0 * x 1 = x 2 ^ 2 + x 3 ^ 2}` of an elliptic quadric. -/
@[expose] def pellegrinoCap4 : Finset (Fin 4 → ZMod 3) :=
  univ.filter fun x => x ≠ 0 ∧ x 0 * x 1 = x 2 ^ 2 + x 3 ^ 2

/-- `pellegrinoCap4` is `ThreeAPFree` of cardinality `20` in `Fin 4 → ZMod 3`. -/
theorem threeAPFree_and_card_pellegrinoCap4 :
    ThreeAPFree (pellegrinoCap4 : Set (Fin 4 → ZMod 3)) ∧ #pellegrinoCap4 = 20 := by
  refine ⟨(threeAPFree_zmod3_iff _).mpr fun x hx y hy z hz hsum => ?_, by decide⟩
  obtain ⟨⟨hx0, hxQ⟩, ⟨hy0, hyQ⟩, ⟨hz0, hzQ⟩⟩ := And.intro (mem_filter.mp (mem_coe.mp hx)).right
    (And.intro (mem_filter.mp (mem_coe.mp hy)).right (mem_filter.mp (mem_coe.mp hz)).right)
  have hc : (3 : ZMod 3) = 0 := rfl
  have hz_eq : z = -(x + y) := eq_neg_of_add_eq_zero_right hsum
  have hsq : ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by decide
  have hB : x 0 * y 1 + x 1 * y 0 + x 2 * y 2 + x 3 * y 3 = 0 := by
    have hQz : (-(x 0 + y 0)) * (-(x 1 + y 1)) = (-(x 2 + y 2)) ^ 2 + (-(x 3 + y 3)) ^ 2 := by
      simpa only [hz_eq, Pi.neg_apply, Pi.add_apply] using hzQ
    linear_combination hQz - hxQ - hyQ + (x 2 * y 2 + x 3 * y 3) * hc
  have hrow r (hr : x r * y r * (x 0 * y 1 + x 1 * y 0) =
      y r ^ 2 * (x 0 * x 1) + x r ^ 2 * (y 0 * y 1)) :
      y r * x 2 - x r * y 2 = 0 ∧ y r * x 3 - x r * y 3 = 0 := hsq _ _ <| by
    linear_combination -hr - y r ^ 2 * hxQ - x r ^ 2 * hyQ + x r * y r * hB -
      x r * y r * (x 2 * y 2 + x 3 * y 3) * hc
  obtain ⟨⟨h02, h03⟩, ⟨h12, h13⟩, ⟨h01, h23⟩⟩ := And.intro (hrow 0 (by ring))
    (And.intro (hrow 1 (by ring)) (hsq (y 0 * x 1 - x 0 * y 1) (x 2 * y 3 - x 3 * y 2) (by
      linear_combination (x 0 * y 1 + x 1 * y 0 - x 2 * y 2 - x 3 * y 3) * hB -
        (y 2 ^ 2 + y 3 ^ 2) * hxQ - x 0 * x 1 * hyQ - x 0 * x 1 * y 0 * y 1 * hc)))
  have hmin (i j : Fin 4) : y j * x i = x j * y i := by
    clear * - h01 h02 h03 h12 h13 h23
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> grind
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
  have h0 : x j = y j :=
    (by decide : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → a = b) _ _ hj
      (fun h => hy0 (funext fun i =>
        (mul_eq_zero.mp (by simpa [h] using (hmin i j).symm)).resolve_left hj))
      fun h => hz0 (funext fun i => (mul_eq_zero.mp (by
        rw [hz_eq, Pi.neg_apply, Pi.add_apply]
        linear_combination hmin i j - x i * h)).resolve_left hj)
  have hxy : x = y := funext fun i => mul_left_cancel₀ hj (h0.symm ▸ hmin i j)
  exact ⟨hxy, funext fun i => (by decide : ∀ a b : ZMod 3, a + a + b = 0 → a = b) (y i) (z i)
    (by simpa only [hxy, Pi.add_apply, Pi.zero_apply] using congr_fun hsum i)⟩

/-- **Super-`2^n` cap-set product lower bound on `(ZMod 3)^(4 * m)`:** explicit `ThreeAPFree` sets
of size `20 ^ m`, strictly exceeding `2 ^ (4 * m) = 16 ^ m` for every `1 ≤ m`. -/
theorem exists_threeAPFree_zmod3_twenty_pow (m : ℕ) :
    ∃ A : Finset (Fin (4 * m) → ZMod 3),
      ThreeAPFree (A : Set (Fin (4 * m) → ZMod 3)) ∧ #A = 20 ^ m ∧
      (1 ≤ m → 2 ^ (4 * m) < #A) :=
  ⟨prodConcatPow pellegrinoCap4 m,
    prodConcatPow_preserves
      (fun {n} (A : Finset (Fin n → ZMod 3)) => ThreeAPFree (A : Set (Fin n → ZMod 3)))
      (by simpa only [coe_singleton] using threeAPFree_singleton 0)
      threeAPFree_and_card_pellegrinoCap4.left threeAPFree_prodConcatFinset m,
    by rw [card_prodConcatPow, threeAPFree_and_card_pellegrinoCap4.right],
    fun hm => by
      rw [card_prodConcatPow, threeAPFree_and_card_pellegrinoCap4.right, pow_mul]
      exact Nat.pow_lt_pow_left (by decide : 2 ^ 4 < 20) (by omega)⟩

end Cslib.Combinatorics.SliceRankMethod
