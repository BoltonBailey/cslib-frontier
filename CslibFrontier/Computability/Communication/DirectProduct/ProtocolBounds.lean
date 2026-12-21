/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.DirectProduct.TensorSubmult
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Product Theorems for Discrepancy and Public-Coin Communication

Establishes the multiplicative direct product theorem for communication discrepancy under product
distributions (`pmfProd`, `pmfPow`) and the discrepancy-method Strong Direct Product Theorem for
deterministic and public-coin randomized communication complexity ([LeeShraibmanSpalek2008]).
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString Probability
open Cslib.ForMathlib.Matrix (krivineConstant krivineConstant_pos)
open scoped BigOperators Kronecker

/-! ### Multiplicative Direct Product Theorem for Discrepancy -/

private theorem gamma2Dual_probMatrix_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) :
    gamma2Dual (Matrix.of fun x y => (ν (x, y)).toReal) ≤ 1 := by
  refine (gamma2Dual_le_sum_abs _).trans ?_
  have h1 : ∑ x : X, ∑ y : Y, |(Matrix.of fun x y => (ν (x, y)).toReal) x y| =
      ∑ x : X, ∑ y : Y, (ν (x, y)).toReal := by
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp [abs_of_nonneg ENNReal.toReal_nonneg]
  rw [h1, ← Fintype.sum_prod_type', Probability.PMF.sum_toReal ν]

/-- Independent product of two finite input distributions `ν₁` and `ν₂`. -/
@[expose] noncomputable def pmfProd {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (ν₁ : PMF (X₁ × Y₁)) (ν₂ : PMF (X₂ × Y₂)) : PMF ((X₁ × X₂) × (Y₁ × Y₂)) :=
  PMF.ofFintype (fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ => ν₁ (x₁, y₁) * ν₂ (x₂, y₂)) <| by
    let e : ((X₁ × X₂) × (Y₁ × Y₂)) ≃ (X₁ × Y₁) × (X₂ × Y₂) :=
      { toFun := fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ => ((x₁, y₁), (x₂, y₂))
        invFun := fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ => ((x₁, x₂), (y₁, y₂))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    refine (Fintype.sum_equiv e _ (fun ⟨p₁, p₂⟩ => ν₁ p₁ * ν₂ p₂)
      (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl)).trans ?_
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum]
    have h2 : ∑ b : X₂ × Y₂, ν₂ b = 1 := by simpa [tsum_fintype] using ν₂.tsum_coe
    have h1 : ∑ a : X₁ × Y₁, ν₁ a = 1 := by simpa [tsum_fintype] using ν₁.tsum_coe
    simp [h2, h1]

/-- `k`-fold independent product distribution `ν^{⊗k}` on `(Fin k → X) × (Fin k → Y)`. -/
@[expose] noncomputable def pmfPow {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (k : ℕ) : PMF ((Fin k → X) × (Fin k → Y)) :=
  PMF.ofFintype (fun q => ∏ i : Fin k, ν (q.1 i, q.2 i)) <| by
    let e : ((Fin k → X) × (Fin k → Y)) ≃ (Fin k → X × Y) :=
      { toFun := fun q i => (q.1 i, q.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv e (fun q => ∏ i : Fin k, ν (q.1 i, q.2 i))
      (fun f => ∏ i : Fin k, ν (f i)) (fun _ => rfl), ← Fintype.prod_sum, Finset.prod_eq_one]
    intro _ _
    simpa [tsum_fintype] using ν.tsum_coe

private theorem pmfPow_apply_toReal {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (k : ℕ) (x : Fin k → X) (y : Fin k → Y) :
    (pmfPow ν k (x, y)).toReal = ∏ i : Fin k, (ν (x i, y i)).toReal := by
  simp [pmfPow, ENNReal.toReal_prod]

/-- The `k`-fold tuple direct product `f^k(x, y) := fun i => f (x i) (y i)`. -/
@[expose] def tuplePow {X Y : Type*} (f : X → Y → Bool) (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) : Fin k → Bool :=
  fun i => f (x i) (y i)

/-- The subset-parity product `f^{⊕S}(x, y) := ⨁_{i ∈ S} f (x i) (y i)`. -/
@[expose] def xorSubsetPow {X Y : Type*} (f : X → Y → Bool) {k : ℕ} (S : Finset (Fin k))
    (x : Fin k → X) (y : Fin k → Y) : Bool :=
  parityOn S (tuplePow f k x y)

/-- The `k`-fold XOR direct product `f^{⊕k}(x, y) := ⨁_{i : Fin k} f (x i) (y i)`. -/
@[expose] def xorPow {X Y : Type*} (f : X → Y → Bool) (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) : Bool :=
  xorSubsetPow f Finset.univ x y

private theorem signVal_xorSubsetPow {X Y : Type*} (f : X → Y → Bool) {k : ℕ} (S : Finset (Fin k))
    (x : Fin k → X) (y : Fin k → Y) :
    signVal (xorSubsetPow f S x y) = ∏ i ∈ S, signVal (f (x i) (y i)) := by
  rw [xorSubsetPow, ← BitString.chi_eq_signVal_parityOn, BitString.chi_eq_prod_signVal]
  rfl

/-- **Direct product bound on `gamma2Dual` for any subset parity `xorSubsetPow f S`**. -/
private theorem gamma2Dual_weightedSign_xorSubsetPow_le {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) {k : ℕ} (S : Finset (Fin k)) :
    gamma2Dual (weightedSign (pmfPow ν k) (xorSubsetPow f S)) ≤
      gamma2Dual (weightedSign ν f) ^ #S := by
  let M : Fin k → Matrix X Y ℝ := fun i =>
    if i ∈ S then weightedSign ν f else Matrix.of fun x y => (ν (x, y)).toReal
  have hmat : weightedSign (pmfPow ν k) (xorSubsetPow f S) = tensorProdMat M := by
    ext x y
    simp only [weightedSign, tensorProdMat, Matrix.of_apply, pmfPow_apply_toReal,
      signMatrix_apply_eq_signVal, signVal_xorSubsetPow]
    have hprod_ite : ∏ i : Fin k, (if i ∈ S then signVal (f (x i) (y i)) else 1) =
        ∏ i ∈ S, signVal (f (x i) (y i)) := by
      simp
    rw [← hprod_ite, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp only [M, hi, ↓reduceIte, weightedSign, Matrix.of_apply, signMatrix_apply_eq_signVal]
    · simp only [M, hi, ↓reduceIte, Matrix.of_apply, mul_one]
  rw [hmat, gamma2Dual_tensorProdMat]
  calc ∏ i : Fin k, gamma2Dual (M i)
      ≤ ∏ i : Fin k, if i ∈ S then gamma2Dual (weightedSign ν f) else 1 := by
        refine prod_le_prod₀ (fun i _ => gamma2Dual_nonneg _) fun i _ => ?_
        by_cases hi : i ∈ S
        · simp [M, hi]
        · simpa [M, hi] using gamma2Dual_probMatrix_le_one ν
    _ = gamma2Dual (weightedSign ν f) ^ #S := by
        simp

/-- **Multiplicative Direct Product Theorem for Discrepancy (subset-parity `γ₂*` form)**
[LeeShraibmanSpalek2008]. -/
theorem discrepancy_xorSubsetPow_le_gamma2Dual_pow {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) {k : ℕ} (S : Finset (Fin k)) :
    discrepancy (pmfPow ν k) (xorSubsetPow f S) ≤ gamma2Dual (weightedSign ν f) ^ #S :=
  (discrepancy_le_gamma2Dual_weightedSign _ _).trans
    (gamma2Dual_weightedSign_xorSubsetPow_le ν f S)

/-- **Multiplicative Direct Product Theorem for Discrepancy (`k`-fold XOR `γ₂*` form)**:
`discrepancy (pmfPow ν k) (xorPow f k) ≤ (gamma2Dual (weightedSign ν f)) ^ k`. -/
theorem discrepancy_xorPow_le_gamma2Dual_pow {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) (k : ℕ) :
    discrepancy (pmfPow ν k) (xorPow f k) ≤ gamma2Dual (weightedSign ν f) ^ k := by
  have h := discrepancy_xorSubsetPow_le_gamma2Dual_pow ν f (Finset.univ : Finset (Fin k))
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- **Multiplicative Direct Product Theorem for Discrepancy (`k`-fold XOR Grothendieck form)**
[LeeShraibmanSpalek2008]:
`discrepancy (pmfPow ν k) (xorPow f k) ≤ (4 * krivineConstant * discrepancy ν f) ^ k`. -/
theorem discrepancy_xorPow_le_mul_discrepancy_pow {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) (k : ℕ) :
    discrepancy (pmfPow ν k) (xorPow f k) ≤
      (4 * krivineConstant * discrepancy ν f) ^ k :=
  (discrepancy_xorPow_le_gamma2Dual_pow ν f k).trans
    (pow_le_pow_left₀ (gamma2Dual_nonneg _)
      (gamma2Dual_weightedSign_le_four_mul_krivineConstant_mul_discrepancy ν f) k)

/-- Binary direct product for discrepancy:
`discrepancy (pmfProd ν₁ ν₂) (f₁ ⊕ f₂) ≤ (4 * K_G)² * discrepancy ν₁ f₁ * discrepancy ν₂ f₂`. -/
theorem discrepancy_xor_pmfProd_le {X₁ Y₁ X₂ Y₂ : Type*}
    [Fintype X₁] [Fintype Y₁] [Fintype X₂] [Fintype Y₂]
    (ν₁ : PMF (X₁ × Y₁)) (ν₂ : PMF (X₂ × Y₂))
    (f₁ : X₁ → Y₁ → Bool) (f₂ : X₂ → Y₂ → Bool) :
    discrepancy (pmfProd ν₁ ν₂) (fun x y => xor (f₁ x.1 y.1) (f₂ x.2 y.2)) ≤
      (4 * krivineConstant * discrepancy ν₁ f₁) *
        (4 * krivineConstant * discrepancy ν₂ f₂) := by
  have hmat : weightedSign (pmfProd ν₁ ν₂) (fun x y => xor (f₁ x.1 y.1) (f₂ x.2 y.2)) =
      weightedSign ν₁ f₁ ⊗ₖ weightedSign ν₂ f₂ := by
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    simp only [weightedSign, pmfProd, Matrix.of_apply, Matrix.kroneckerMap_apply,
      PMF.ofFintype_apply, ENNReal.toReal_mul, signMatrix_apply_eq_signVal]
    have hxor : signVal (xor (f₁ x₁ y₁) (f₂ x₂ y₂)) = signVal (f₁ x₁ y₁) * signVal (f₂ x₂ y₂) := by
      cases f₁ x₁ y₁ <;> cases f₂ x₂ y₂ <;> norm_num [signVal]
    rw [hxor]
    ring
  calc discrepancy (pmfProd ν₁ ν₂) (fun x y => xor (f₁ x.1 y.1) (f₂ x.2 y.2))
      ≤ gamma2Dual (weightedSign (pmfProd ν₁ ν₂) (fun x y => xor (f₁ x.1 y.1) (f₂ x.2 y.2))) :=
        discrepancy_le_gamma2Dual_weightedSign _ _
    _ = gamma2Dual (weightedSign ν₁ f₁) * gamma2Dual (weightedSign ν₂ f₂) := by
        rw [hmat, gamma2Dual_kronecker]
    _ ≤ (4 * krivineConstant * discrepancy ν₁ f₁) *
          (4 * krivineConstant * discrepancy ν₂ f₂) :=
        mul_le_mul (gamma2Dual_weightedSign_le_four_mul_krivineConstant_mul_discrepancy ν₁ f₁)
          (gamma2Dual_weightedSign_le_four_mul_krivineConstant_mul_discrepancy ν₂ f₂)
          (gamma2Dual_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) krivineConstant_pos.le)
            (discrepancy_nonneg (ν := ν₁) (f := f₁)))

/-! ### Discrepancy-Method Strong Direct Product Theorem for Public-Coin Communication -/

/-- Elementary rational binomial lower-tail bound:
`(#{S : Finset (Fin k) | #S ≤ k / 4} : ℝ) / 2 ^ k ≤ (81 / 128 : ℝ) ^ (k / 4)`. -/
private theorem card_powerset_le_div_four_le (k : ℕ) :
    (#(Finset.univ.filter fun S : Finset (Fin k) => #S ≤ k / 4) : ℝ) / (2 : ℝ) ^ k ≤
      (81 / 128 : ℝ) ^ (k / 4) := by
  have hsum_all : ∑ S : Finset (Fin k), ((1 / 2 : ℝ) ^ #S) = (3 / 2 : ℝ) ^ k := by
    have h := (Finset.prod_one_add (f := fun _ : Fin k => (1 / 2 : ℝ)) Finset.univ).symm
    have h1 : ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, ∏ _i ∈ S, (1 / 2 : ℝ) =
        ∑ S : Finset (Fin k), (1 / 2 : ℝ) ^ #S := by
      rw [Finset.powerset_univ]
      exact sum_congr rfl fun S _ => by simp
    rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
    exact h
  have htail :
      (#(Finset.univ.filter fun S : Finset (Fin k) => #S ≤ k / 4) : ℝ) ≤
        (2 : ℝ) ^ (k / 4) * (3 / 2 : ℝ) ^ k := by
    rw [← hsum_all, mul_sum]
    have hsub : Finset.univ.filter (fun S : Finset (Fin k) => #S ≤ k / 4) ⊆ Finset.univ :=
      filter_subset _ _
    calc (#(Finset.univ.filter fun S : Finset (Fin k) => #S ≤ k / 4) : ℝ)
        = ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin k) => #S ≤ k / 4), (1 : ℝ) := by simp
      _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => #S ≤ k / 4),
            (2 : ℝ) ^ (k / 4) * (1 / 2 : ℝ) ^ #S := by
          refine sum_le_sum fun S hS => ?_
          have hle : #S ≤ k / 4 := (mem_filter.mp hS).2
          have hpow : (2 : ℝ) ^ #S ≤ (2 : ℝ) ^ (k / 4) :=
            pow_le_pow_right₀ (by norm_num) hle
          rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact hpow
      _ ≤ ∑ S : Finset (Fin k), (2 : ℝ) ^ (k / 4) * (1 / 2 : ℝ) ^ #S :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have hdiv :
      (#(Finset.univ.filter fun S : Finset (Fin k) => #S ≤ k / 4) : ℝ) / (2 : ℝ) ^ k ≤
        (2 : ℝ) ^ (k / 4) * (3 / 4 : ℝ) ^ k := by
    calc _ ≤ ((2 : ℝ) ^ (k / 4) * (3 / 2 : ℝ) ^ k) / (2 : ℝ) ^ k :=
          div_le_div_of_nonneg_right htail (by positivity)
      _ = (2 : ℝ) ^ (k / 4) * ((3 / 2 : ℝ) ^ k / (2 : ℝ) ^ k) := mul_div_assoc _ _ _
      _ = (2 : ℝ) ^ (k / 4) * ((3 / 2 : ℝ) / 2) ^ k := by rw [← div_pow]
      _ = (2 : ℝ) ^ (k / 4) * (3 / 4 : ℝ) ^ k := by norm_num
  have h4 : 4 * (k / 4) ≤ k := Nat.mul_div_le k 4
  have hpow34 : (3 / 4 : ℝ) ^ k ≤ (3 / 4 : ℝ) ^ (4 * (k / 4)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h4
  calc _ ≤ (2 : ℝ) ^ (k / 4) * (3 / 4 : ℝ) ^ k := hdiv
    _ ≤ (2 : ℝ) ^ (k / 4) * (3 / 4 : ℝ) ^ (4 * (k / 4)) :=
        mul_le_mul_of_nonneg_left hpow34 (by positivity)
    _ = (2 * (3 / 4 : ℝ) ^ 4) ^ (k / 4) := by rw [pow_mul, ← mul_pow]
    _ = (81 / 128 : ℝ) ^ (k / 4) := by norm_num

/-- Boolean Fourier expansion of the exact-match success probability of a deterministic protocol
computing `tuplePow f k` into the average of its subset-parity correlations. -/
private theorem Protocol.successProb_tuplePow_eq_avg_parityOn {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) (k : ℕ)
    (p : Protocol (Fin k → X) (Fin k → Y) (Fin k → Bool)) :
    1 - p.distributionalError (pmfPow ν k) (fun x y out => tuplePow f k x y = out) =
      (1 / (2 : ℝ) ^ k) * ∑ S : Finset (Fin k),
        ∑ x : Fin k → X, ∑ y : Fin k → Y,
          (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
            signVal ((p.map (parityOn S)).run x y) := by
  classical
  have hsucc_eq :
      1 - p.distributionalError (pmfPow ν k) (fun x y out => tuplePow f k x y = out) =
        ∑ x : Fin k → X, ∑ y : Fin k → Y,
          if tuplePow f k x y = p.run x y then (pmfPow ν k (x, y)).toReal else 0 := by
    rw [Protocol.distributionalError, PMF.errorProb_eq_sum,
      ← Probability.PMF.sum_toReal (pmfPow ν k), ← sum_sub_distrib, ← Fintype.sum_prod_type']
    refine sum_congr rfl fun q _ => ?_
    by_cases h : tuplePow f k q.1 q.2 = p.run q.1 q.2 <;> simp [h]
  rw [hsucc_eq]
  have hpt (x : Fin k → X) (y : Fin k → Y) :
      (if tuplePow f k x y = p.run x y then (pmfPow ν k (x, y)).toReal else 0) =
        (1 / (2 : ℝ) ^ k) * ∑ S : Finset (Fin k),
          (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
            signVal ((p.map (parityOn S)).run x y) := by
    have hpull :
        ∑ S : Finset (Fin k),
            (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
              signVal ((p.map (parityOn S)).run x y) =
          (pmfPow ν k (x, y)).toReal *
            ∑ S : Finset (Fin k), BitString.chi ℝ S (tuplePow f k x y) *
              BitString.chi ℝ S (p.run x y) := by
      sum_ring [xorSubsetPow, Protocol.run_map, BitString.chi_eq_signVal_parityOn]
    rw [hpull, BitString.sum_chi_mul_chi, Fintype.card_fin]
    by_cases h : tuplePow f k x y = p.run x y <;> simp [h, mul_comm]
  simp_rw [hpt, ← mul_sum]
  congr 1
  sum_ring

/-- **Deterministic distributional Strong Direct Product Theorem (`γ₂*` form)**
[LeeShraibmanSpalek2008]: any deterministic protocol `p` computing `tuplePow f k`
under the product distribution `pmfPow ν k` has success probability at most
`(81 / 128) ^ (k / 4) + 2 ^ p.depth * (gamma2Dual (weightedSign ν f)) ^ (k / 4 + 1)`. -/
theorem Protocol.successProb_tuplePow_le_gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y]
    (ν : PMF (X × Y)) (f : X → Y → Bool) (k : ℕ)
    (p : Protocol (Fin k → X) (Fin k → Y) (Fin k → Bool)) :
    1 - p.distributionalError (pmfPow ν k) (fun x y out => tuplePow f k x y = out) ≤
      (81 / 128 : ℝ) ^ (k / 4) +
        (2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) := by
  classical
  rw [p.successProb_tuplePow_eq_avg_parityOn ν f k]
  let Low := Finset.univ.filter fun S : Finset (Fin k) => #S ≤ k / 4
  let High := Finset.univ.filter fun S : Finset (Fin k) => ¬ (#S ≤ k / 4)
  let corr (S : Finset (Fin k)) : ℝ :=
    ∑ x : Fin k → X, ∑ y : Fin k → Y,
      (pmfPow ν k (x, y)).toReal * signVal (xorSubsetPow f S x y) *
        signVal ((p.map (parityOn S)).run x y)
  have hsplit : ∑ S : Finset (Fin k), corr S = (∑ S ∈ Low, corr S) + (∑ S ∈ High, corr S) :=
    (sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin k) => #S ≤ k / 4) corr).symm
  change (1 / (2 : ℝ) ^ k) * ∑ S : Finset (Fin k), corr S ≤ _
  rw [hsplit, mul_add]
  have hlow : (1 / (2 : ℝ) ^ k) * ∑ S ∈ Low, corr S ≤ (81 / 128 : ℝ) ^ (k / 4) := by
    have htriv (S : Finset (Fin k)) : corr S ≤ 1 := by
      refine (le_abs_self _).trans ?_
      dsimp only [corr]
      rw [← Fintype.sum_prod_type']
      simp_rw [mul_assoc]
      exact Probability.PMF.abs_sum_toReal_mul_le_of_support (pmfPow ν k) fun _ _ => by
        rw [abs_mul, abs_signVal, abs_signVal, mul_one]
    calc (1 / (2 : ℝ) ^ k) * ∑ S ∈ Low, corr S
        ≤ (1 / (2 : ℝ) ^ k) * ∑ _S ∈ Low, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun S _ => htriv S) (by positivity)
      _ = (#Low : ℝ) / (2 : ℝ) ^ k := by simp [div_eq_mul_inv, mul_comm]
      _ ≤ (81 / 128 : ℝ) ^ (k / 4) := card_powerset_le_div_four_le k
  have hhigh : (1 / (2 : ℝ) ^ k) * ∑ S ∈ High, corr S ≤
      (2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) := by
    have hterm (S : Finset (Fin k)) (hS : S ∈ High) :
        corr S ≤ (2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) := by
      have hge : k / 4 + 1 ≤ #S := Nat.succ_le_of_lt (Nat.lt_of_not_le (mem_filter.mp hS).2)
      have hdisc := (le_abs_self _).trans
        ((p.map (parityOn S)).abs_sum_mul_signVal_le (pmfPow ν k) (xorSubsetPow f S))
      rw [Protocol.leafCount_map] at hdisc
      have hleaves : (p.leafCount : ℝ) ≤ (2 : ℝ) ^ p.depth := by
        exact_mod_cast p.leafCount_le_two_pow_depth
      have hpow : gamma2Dual (weightedSign ν f) ^ #S ≤
          gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) :=
        pow_le_pow_of_le_one (gamma2Dual_nonneg _) (gamma2Dual_weightedSign_le_one ν f) hge
      calc corr S
          ≤ (p.leafCount : ℝ) * discrepancy (pmfPow ν k) (xorSubsetPow f S) := hdisc
        _ ≤ (2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ #S :=
            mul_le_mul hleaves (discrepancy_xorSubsetPow_le_gamma2Dual_pow ν f S)
              discrepancy_nonneg (by positivity)
        _ ≤ (2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
    have hcard_high : (#High : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (card_le_univ High).trans_eq (by rw [Fintype.card_finset, Fintype.card_fin])
    calc (1 / (2 : ℝ) ^ k) * ∑ S ∈ High, corr S
        ≤ (1 / (2 : ℝ) ^ k) * ∑ _S ∈ High,
            ((2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
      _ = ((#High : ℝ) / (2 : ℝ) ^ k) *
            ((2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1)) := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ ≤ 1 * ((2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1)) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard_high)
            (mul_nonneg (by positivity) (pow_nonneg (gamma2Dual_nonneg _) _))
      _ = (2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) := one_mul _
  linarith

/-- **Public-coin Strong Direct Product Theorem (`γ₂*` form)** [LeeShraibmanSpalek2008]:
any depth-`≤ c` public-coin protocol computing `tuplePow f k` with worst-case error at most `1 - s`
(i.e. success probability at least `s` on every input) satisfies
`s ≤ (81 / 128) ^ (k / 4) + 2 ^ c * (gamma2Dual (weightedSign ν f)) ^ (k / 4 + 1)`
for every distribution `ν : PMF (X × Y)`. -/
theorem PublicCoin.Solves.successProb_tuplePow_le_gamma2Dual {X Y : Type*} [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {k c : ℕ} {s : ℝ}
    {μ : PublicCoin (Fin k → X) (Fin k → Y) (Fin k → Bool)}
    (hsol : μ.Solves (1 - s) (fun x y out => tuplePow f k x y = out) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) (ν : PMF (X × Y)) :
    s ≤ (81 / 128 : ℝ) ^ (k / 4) +
      (2 : ℝ) ^ c * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) := by
  obtain ⟨p, hp_supp, hp_err⟩ := hsol.exists_distributionalError_le (pmfPow ν k)
    fun _ _ => ⟨trivial, trivial⟩
  have hp_depth : p.depth ≤ c := Nat.cast_le.mp ((PublicCoin.depth_le_depth hp_supp).trans hdepth)
  have h1 := p.successProb_tuplePow_le_gamma2Dual ν f k
  have h2 : (2 : ℝ) ^ p.depth ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) hp_depth
  have h3 : (2 : ℝ) ^ p.depth * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) ≤
      (2 : ℝ) ^ c * gamma2Dual (weightedSign ν f) ^ (k / 4 + 1) :=
    mul_le_mul_of_nonneg_right h2 (pow_nonneg (gamma2Dual_nonneg _) _)
  linarith

/-- **Public-coin Strong Direct Product Theorem (discrepancy form)** [LeeShraibmanSpalek2008]:
any depth-`≤ c` public-coin protocol computing `tuplePow f k` with error at most `1 - s` on every
input satisfies
`s ≤ (81 / 128) ^ (k / 4) + 2 ^ c * (4 * krivineConstant * discrepancy ν f) ^ (k / 4 + 1)`. -/
theorem PublicCoin.Solves.successProb_tuplePow_le_discrepancy {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {k c : ℕ} {s : ℝ}
    {μ : PublicCoin (Fin k → X) (Fin k → Y) (Fin k → Bool)}
    (hsol : μ.Solves (1 - s) (fun x y out => tuplePow f k x y = out) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) (ν : PMF (X × Y)) :
    s ≤ (81 / 128 : ℝ) ^ (k / 4) +
      (2 : ℝ) ^ c * (4 * krivineConstant * discrepancy ν f) ^ (k / 4 + 1) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  exact (hsol.successProb_tuplePow_le_gamma2Dual hdepth ν).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (gamma2Dual_nonneg _)
        (gamma2Dual_weightedSign_le_four_mul_krivineConstant_mul_discrepancy ν f) _)
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ c)))

/-- Communication-complexity form of the Strong Direct Product Theorem: if
`PublicCoin.ecomplexityFun (1 - s) (tuplePow f k) ≤ c`, then
`s ≤ (81 / 128) ^ (k / 4) + 2 ^ c * (4 * krivineConstant * discrepancy ν f) ^ (k / 4 + 1)`. -/
theorem PublicCoin.ecomplexityFun_tuplePow_lower_bound {X Y : Type*} [Finite X] [Finite Y]
    {f : X → Y → Bool} {k c : ℕ} {s : ℝ}
    (hc : PublicCoin.ecomplexityFun (1 - s) (tuplePow f k) ≤ c) (ν : PMF (X × Y)) :
    s ≤ (81 / 128 : ℝ) ^ (k / 4) +
      (2 : ℝ) ^ c * (4 * krivineConstant * discrepancy ν f) ^ (k / 4 + 1) := by
  obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc
  exact hsol.successProb_tuplePow_le_discrepancy hdepth ν

end Cslib.Communication
