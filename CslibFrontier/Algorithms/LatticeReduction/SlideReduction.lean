/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LatticeReduction.SlideReductionLift
import CslibFrontier.Foundations.Analysis.Lattice.SublatticeDet
import CslibFrontier.Tactic.LinarithCast

/-!
# Gama–Nguyen and Aggarwal–Li–Nguyen–Stephens-Davidowitz slide reduction

This module formalizes blockwise slide reduction and its structural SVP/HSVP approximation bounds
and algorithmic convergence following [AggarwalLiNguyenStephensDavidowitz2019] (reviewing and
generalizing Gama and Nguyen, STOC 2008). See `SlideReductionBlocks` for Hermite's constant,
projected blocks `projBlock`, reversed dual bases `revDualFamily`, Fact 2.1, and Lemma 2.2, and
see `SlideReductionLift` for `blockLift`, `IsBlockUpdate`, `slideDetPotential`, `IsDualSwapStep`,
and `slideSwapCount_le`.

Note on dual reduction: in `[AggarwalLiNguyenStephensDavidowitz2019]` (§2.3, p. 8), the full
`δ`-DSVP-reduced predicate additionally bundles `1/3`-LLL-reducedness of the dual block to bound
intermediate bit-sizes. `IsDualSVPReduced`, `IsSlideReduced`, and
`slideReduce_isSlideReduced_of_integral` omit that `1/3`-LLL dual-block clause (weakening the
output predicate relative to full `δ`-DSVP); all geometric approximation guarantees and
potential-decrease bounds depend only on `IsDualSVPReduced`.

Note on computability and algorithmic scope: `BlockSVPOracle`, `exactBlockSVPOracle`, `slideReduce`,
and its step helpers are `noncomputable` functions over arbitrary real inner product spaces `E`,
without integer/rational bit-length representation, oracle query-monad accounting, or Word-RAM /
Turing-machine running-time claims; `slideReduce_isSlideReduced_of_integral` bounds the outer round
count `T` only. The algorithm formalizes the standard `n = p * k` dual-swap schedule with the
Gram–Schmidt norm check `θ * ‖b*_{(i+1)k}‖ < ‖c*_{(i+1)k}‖` (§4.1, p. 15); the §4.1 Algorithm 3 /
Theorem 4.3 DBKZ-head schedule for non-divisible ranks and bit-size bounds remain out of scope.

## Main definitions

* `Cslib.Algorithms.LatticeReduction.IsPrimalBlockSVPReduced`,
  `Cslib.Algorithms.LatticeReduction.IsDualBlockReduced`,
  `Cslib.Algorithms.LatticeReduction.IsSlideReduced`: Gama–Nguyen blockwise `δ`-slide reduction
  (§2.3, Appendix A).
* `Cslib.Algorithms.LatticeReduction.IsSmallSlideReduced`: generalized `(δ, k)`-slide reduction for
  `n = k + q ≤ 2k` (§3, Definition 3.1).
* `Cslib.Algorithms.LatticeReduction.IsGenSlideReduced`: generalized `(δ, k)`-slide reduction for
  `n = pk + q ≥ 2k` (§4, Definition 4.1).
* `Cslib.Algorithms.LatticeReduction.BlockSVPOracle`,
  `Cslib.Algorithms.LatticeReduction.slideReduce`,
  `Cslib.Algorithms.LatticeReduction.exactBlockSVPOracle`: block-SVP oracle specification,
  iterative slide-reduction algorithm, and existence of exact rank-`k` block oracles.

## Main results

* `Cslib.Algorithms.LatticeReduction.IsSlideReduced.norm_gramSchmidt_chain`,
  `Cslib.Algorithms.LatticeReduction.IsSlideReduced.blockDet_chain`,
  `Cslib.Algorithms.LatticeReduction.IsSlideReduced.isHSVPReduced`,
  `Cslib.Algorithms.LatticeReduction.IsSlideReduced.isSVPReduced`: telescopic Gram–Schmidt and
  block-determinant chains, Hermite-factor bound `(δ² γ_k)^{(n-1)/(2(k-1))}`, and SVP
  approximation factor `δ (δ² γ_k)^{(n-k)/(k-1)}` (Gama–Nguyen Theorem 1; Appendix A, Eqs. (7)–(9)).
* `Cslib.Algorithms.LatticeReduction.IsSmallSlideReduced.minimum_projBlock_le`: sublinear SVP
  approximation bound for `k + 2 ≤ n ≤ 2k` (Theorem 3.2).
* `Cslib.Algorithms.LatticeReduction.IsGenSlideReduced.isHSVPReduced`,
  `Cslib.Algorithms.LatticeReduction.IsGenSlideReduced.isSVPReduced_of_lt`: generalized HSVP and
  conditional SVP bound when `λ₁(B) < λ₁(B_{[0..k+q)})` (Theorem 4.2, eqs. (5)–(6)).
* `Cslib.Algorithms.LatticeReduction.slideReduce_isSlideReduced_of_integral`,
  `Cslib.Algorithms.LatticeReduction.slideReduce_exists_isSlideReduced`: polynomial round bound on
  integral-Gram lattices and arbitrary-lattice termination guarantees (`slideSwapCount_le` lives in
  `SlideReductionLift`).
* `Cslib.Algorithms.LatticeReduction.mordell_inequality`: Mordell's inequality
  `γ_n ≤ γ_k^{(n-1)/(k-1)}` for `2 ≤ k ≤ n` (§4, p. 14; Mordell 1944).

## References

* [D. Aggarwal, J. Li, P. Q. Nguyen, and N. Stephens-Davidowitz, *Slide Reduction,
  Revisited—Filling the Gaps in SVP Approximation*][AggarwalLiNguyenStephensDavidowitz2019]
-/

public section

namespace Cslib.Algorithms.LatticeReduction

open InnerProductSpace Module ZLattice
open Cslib.ForMathlib.ZLattice Cslib.ForMathlib.InnerProductSpace
open scoped RealInnerProductSpace

/-! ### 4. Slide reduction predicates and structural SVP/HSVP approximation theorems -/

section SlideReductionStruct

private theorem eta_sq_eq (δ : ℝ) {k : ℕ} (hk : 0 < k) :
    (δ * Real.sqrt (hermiteConstant k)) ^ 2 = δ ^ 2 * hermiteConstant k := by
  rw [mul_pow, Real.sq_sqrt (hermiteConstant_pos hk).le]

private theorem eta_rpow_two (δ : ℝ) (hδ : 0 ≤ δ) {k : ℕ} (hk : 0 < k) (x : ℝ) :
    (δ * Real.sqrt (hermiteConstant k)) ^ (2 * x) = (δ ^ 2 * hermiteConstant k) ^ x := by
  rw [Real.rpow_mul (mul_nonneg hδ (Real.sqrt_nonneg _)), Real.rpow_two, eta_sq_eq δ hk]

private theorem one_le_delta_sq_mul_hermite {δ : ℝ} (hδ : 1 ≤ δ) {k : ℕ} (hk : 0 < k) :
    1 ≤ δ ^ 2 * hermiteConstant k := by
  have h1 : (1 : ℝ) ≤ δ ^ 2 := one_le_pow₀ hδ
  exact one_le_mul_of_one_le_of_one_le h1 (one_le_hermiteConstant hk)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A family `b : Fin n → E` has `δ`-SVP-reduced primal blocks of size `k` if every contiguous
projected block `B_{[i*k .. (i+1)*k)}` (`0 < k`) is `δ`-SVP-reduced. -/
@[expose] def IsPrimalBlockSVPReduced (k : ℕ) (δ : ℝ) {n : ℕ} (b : Fin n → E) : Prop :=
  ∀ i : ℕ, 0 < k → (hi : (i + 1) * k ≤ n) →
    IsSVPReduced δ (projBlock b (i * k) k (by rw [Nat.add_one_mul] at hi; omega))

/-- A family `b : Fin n → E` has `δ`-dual-SVP-reduced dual blocks of size `k` if every shifted
projected block `B_{[i*k+1 .. (i+1)*k+1)}` (`0 < k`) is `δ`-dual-SVP-reduced. -/
@[expose] def IsDualBlockReduced (k : ℕ) (δ : ℝ) {n : ℕ} (b : Fin n → E) : Prop :=
  ∀ i : ℕ, 0 < k → (hi : (i + 1) * k + 1 ≤ n) →
    IsDualSVPReduced δ (projBlock b (i * k + 1) k (by rw [Nat.add_one_mul] at hi; omega))

/-- Gama–Nguyen blockwise `(δ, k)`-slide reduction (`[AggarwalLiNguyenStephensDavidowitz2019]`,
§2.3 and Appendix A): `b : Fin n → E` is `ℝ`-linearly independent, every primal block
`B_{[ik..(i+1)k)}` is `δ`-SVP-reduced, and every dual block `B_{[ik+1..(i+1)k+1)}` is
`δ`-dual-SVP-reduced. Note: when `k = 0` or `n < k`, both block conditions hold vacuously so
`IsSlideReduced k δ b` degenerates to `LinearIndependent ℝ b`; when `k ∤ n`, entries at indices
`≥ ⌊n / k⌋ * k + 1` remain unconstrained. -/
structure IsSlideReduced (k : ℕ) (δ : ℝ) {n : ℕ} (b : Fin n → E) : Prop where
  /-- The basis vectors are linearly independent over `ℝ`. -/
  linearIndependent : LinearIndependent ℝ b
  /-- All primal blocks `B_{[ik..(i+1)k)}` are `δ`-SVP-reduced. -/
  primalBlocks : IsPrimalBlockSVPReduced k δ b
  /-- All dual blocks `B_{[ik+1..(i+1)k+1)}` are `δ`-dual-SVP-reduced. -/
  dualBlocks : IsDualBlockReduced k δ b

theorem IsSlideReduced.one_le {k : ℕ} {δ : ℝ} {n : ℕ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 0 < k) (hkn : k ≤ n) : 1 ≤ δ :=
  (hb.primalBlocks 0 hk (by simpa using hkn)).one_le
    (linearIndependent_projBlock hb.linearIndependent _)

theorem IsSlideReduced.pos {k : ℕ} {δ : ℝ} {n : ℕ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 0 < k) (hkn : k ≤ n) : 0 < δ :=
  lt_of_lt_of_le zero_lt_one (hb.one_le hk hkn)

theorem IsSlideReduced.mono {k : ℕ} {δ δ' : ℝ} {n : ℕ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hδ : δ ≤ δ') : IsSlideReduced k δ' b :=
  { linearIndependent := hb.linearIndependent
    primalBlocks := fun i hk hi => (hb.primalBlocks i hk hi).mono hδ
    dualBlocks := fun i hk hi => (hb.dualBlocks i hk hi).mono hδ }

private theorem projBlock_congr_eq {n a₁ a₂ l : ℕ} (b : Fin n → E) (ha : a₁ = a₂)
    (h₁ : a₁ + l ≤ n) (h₂ : a₂ + l ≤ n) :
    projBlock b a₁ l h₁ = projBlock b a₂ l h₂ := by
  subst ha
  rfl

/-- Dropping the first `k`-block preserves `IsSlideReduced k δ`. -/
theorem IsSlideReduced.tail {k m n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hkm : k + m ≤ n) :
    IsSlideReduced k δ (projBlock b k m hkm) := by
  refine ⟨linearIndependent_projBlock hb.linearIndependent hkm, ?_, ?_⟩
  · intro i hk hi
    rw [projBlock_projBlock b hkm (by nlinarith),
      projBlock_congr_eq b (show k + i * k = (i + 1) * k by ring) (by nlinarith) (by nlinarith)]
    exact hb.primalBlocks (i + 1) hk (by nlinarith)
  · intro i hk hi
    rw [projBlock_projBlock b hkm (by nlinarith),
      projBlock_congr_eq b (show k + (i * k + 1) = (i + 1) * k + 1 by ring)
        (by nlinarith) (by nlinarith)]
    exact hb.dualBlocks (i + 1) hk (by nlinarith)

/-- Shifting by `d` into a `(p * k)`-suffix whose shifted blocks satisfy primal SVP and dual DSVP
reduction yields `IsSlideReduced k δ (projBlock b d (p * k) _)`. -/
private theorem isSlideReduced_projBlock_of_shift {k d p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hli : LinearIndependent ℝ b) (hdp : d + p * k ≤ n)
    (hp : ∀ i : ℕ, 0 < k → (hi : i < p) →
      IsSVPReduced δ (projBlock b (d + i * k) k
        (by have := Nat.mul_le_mul_right k hi; rw [Nat.add_one_mul] at this; omega)))
    (hd : ∀ i : ℕ, (hk0 : 0 < k) → (hi : i + 1 < p) →
      IsDualSVPReduced δ (projBlock b (d + i * k + 1) k
        (by
          have := Nat.mul_le_mul_right k hi
          rw [Nat.add_one_mul, Nat.add_one_mul] at this
          omega))) :
    IsSlideReduced k δ (projBlock b d (p * k) hdp) := by
  refine ⟨linearIndependent_projBlock hli hdp, ?_, ?_⟩
  · intro i hk hi
    have hi' : i * k + k ≤ p * k := by rw [← Nat.add_one_mul]; exact hi
    have hip : i < p := Nat.lt_of_mul_lt_mul_right (show i * k < p * k by omega)
    rw [projBlock_projBlock b hdp hi']
    exact hp i hk hip
  · intro i hk hi
    have hi' : i * k + k + 1 ≤ p * k := by rw [Nat.add_one_mul] at hi; exact hi
    have hip : i + 1 < p :=
      Nat.lt_of_mul_lt_mul_right (show (i + 1) * k < p * k by omega)
    rw [projBlock_projBlock b hdp (by omega),
      projBlock_congr_eq b (show d + (i * k + 1) = d + i * k + 1 by ring)
        (by omega) (by omega)]
    exact hd i hk hip

/-- Any prefix `B_{[0..k+1)}` of a `δ`-slide-reduced family (`k ≥ 1`) is
`δ · √(γ_k)`-twin-reduced. -/
theorem IsSlideReduced.twinReduced_head {k n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 0 < k) (hkn : k + 1 ≤ n) :
    IsTwinReduced (δ * Real.sqrt (hermiteConstant k)) (projBlock b 0 (k + 1) (by omega)) := by
  refine ⟨linearIndependent_projBlock hb.linearIndependent (by omega), ?_, ?_⟩
  · rw [projBlock_projBlock b (by omega) (by omega),
      projBlock_congr_eq b (show 0 + 0 = 0 * k by omega) (by omega) (by omega)]
    exact (hb.primalBlocks 0 hk
      (by simp only [zero_add, one_mul]; exact Nat.le_of_succ_le hkn)).isHSVPReduced
      (linearIndependent_projBlock hb.linearIndependent _)
  · rw [projBlock_projBlock b (by omega) (by omega),
      projBlock_congr_eq b (show 0 + 1 = 0 * k + 1 by omega) (by omega) (by omega)]
    exact (hb.dualBlocks 0 hk (by simpa using hkn)).isDualHSVPReduced

/-- Single-block Gram–Schmidt bound: `‖b 0‖ ≤ (δ² γ_k)^{k/(k-1)} · ‖b*_k‖`. -/
private theorem IsSlideReduced.norm_zero_le_gramSchmidt {k n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    ‖b ⟨0, by omega⟩‖ ≤
      (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / ((k : ℝ) - 1)) *
        ‖gramSchmidt ℝ b ⟨k, by omega⟩‖ := by
  have hk0 : 0 < k := by omega
  have hδ : 0 ≤ δ := (hb.pos hk0 (by omega)).le
  have htw := (hb.twinReduced_head hk0 hkn).norm_zero_le hk
  have hb0 : projBlock b 0 (k + 1) (by omega) 0 = b ⟨0, by omega⟩ := by
    rw [projBlock_zero]; rfl
  have hgs : gramSchmidt ℝ (projBlock b 0 (k + 1) (by omega)) ⟨k, Nat.lt_succ_self k⟩ =
      gramSchmidt ℝ b ⟨k, by omega⟩ := by
    rw [gramSchmidt_projBlock]
    simp
  rw [hb0, hgs, show 2 * (k : ℝ) / ((k : ℝ) - 1) = 2 * ((k : ℝ) / ((k : ℝ) - 1)) by ring,
    eta_rpow_two δ hδ hk0] at htw
  exact htw

/-- Telescopic Gram–Schmidt norm ratio (`Theorem A.1`, eq. (7)):
`‖b 0‖ ≤ (δ² γ_k)^{(ik)/(k-1)} · ‖b*_{ik}‖` whenever `i * k < n`. -/
theorem IsSlideReduced.norm_gramSchmidt_chain {k n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) :
    ∀ {i : ℕ} (hi : i * k < n),
      ‖b ⟨0, Nat.zero_lt_of_lt hi⟩‖ ≤
        (δ ^ 2 * hermiteConstant k) ^ (((i * k : ℕ) : ℝ) / ((k : ℝ) - 1)) *
          ‖gramSchmidt ℝ b ⟨i * k, hi⟩‖ := by
  intro i
  induction i generalizing n b with
  | zero =>
    intro hi
    have hi0 : 0 < n := by simpa using hi
    have hfin : (⟨0 * k, hi⟩ : Fin n) = ⟨0, hi0⟩ := Fin.ext (Nat.zero_mul k)
    rw [hfin, gramSchmidt_mk_zero ℝ b hi0, show ((0 * k : ℕ) : ℝ) / ((k : ℝ) - 1) = 0 by simp,
      Real.rpow_zero, one_mul]
  | succ i ih =>
    intro hi
    have hki : k + i * k < n := by rw [add_comm, ← Nat.add_one_mul]; exact hi
    have hkn : k + 1 ≤ n := by omega
    have h1 := hb.norm_zero_le_gramSchmidt hk hkn
    have htail := ih (hb.tail (m := n - k) (by omega)) (by omega : i * k < n - k)
    have hgs0 : projBlock b k (n - k) (by omega) ⟨0, by omega⟩ =
        gramSchmidt ℝ b ⟨k, by omega⟩ :=
      projBlock_zero_eq_gramSchmidt b (by omega) (by omega)
    have hgsi : gramSchmidt ℝ (projBlock b k (n - k) (by omega)) ⟨i * k, by omega⟩ =
        gramSchmidt ℝ b ⟨(i + 1) * k, hi⟩ := by
      rw [gramSchmidt_projBlock]
      congr 1
      ext
      simp only
      ring
    rw [hgs0, hgsi] at htail
    have hk0 : 0 < k := by omega
    have h1pos : 0 < δ ^ 2 * hermiteConstant k :=
      lt_of_lt_of_le zero_lt_one (one_le_delta_sq_mul_hermite (hb.one_le hk0 (by omega)) hk0)
    calc ‖b ⟨0, Nat.zero_lt_of_lt hi⟩‖
        ≤ (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / ((k : ℝ) - 1)) *
            ‖gramSchmidt ℝ b ⟨k, by omega⟩‖ := h1
      _ ≤ (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / ((k : ℝ) - 1)) *
            ((δ ^ 2 * hermiteConstant k) ^ (((i * k : ℕ) : ℝ) / ((k : ℝ) - 1)) *
              ‖gramSchmidt ℝ b ⟨(i + 1) * k, hi⟩‖) := by
          gcongr
      _ = (δ ^ 2 * hermiteConstant k) ^ ((((i + 1) * k : ℕ) : ℝ) / ((k : ℝ) - 1)) *
            ‖gramSchmidt ℝ b ⟨(i + 1) * k, hi⟩‖ := by
          rw [← mul_assoc, ← Real.rpow_add h1pos]
          congr 2
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          ring

/-- **Theorem A.1, Eq. (7)** of `[AggarwalLiNguyenStephensDavidowitz2019]` (p. 18): for a projected
suffix `B_{[d..d+m)}` that is `(δ, k)`-slide-reduced (`k ≥ 2`),
`‖b*_d‖ ≤ (δ² γ_k)^{(ik)/(k-1)} · ‖b*_{d+ik}‖`. -/
theorem norm_gramSchmidt_projBlock_chain {k d m n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hdm : d + m ≤ n) (hb : IsSlideReduced k δ (projBlock b d m hdm)) (hk : 2 ≤ k)
    {i : ℕ} (hi : i * k < m) :
    ‖gramSchmidt ℝ b ⟨d, by omega⟩‖ ≤
      (δ ^ 2 * hermiteConstant k) ^ (((i * k : ℕ) : ℝ) / ((k : ℝ) - 1)) *
        ‖gramSchmidt ℝ b ⟨d + i * k, by omega⟩‖ := by
  have hc := hb.norm_gramSchmidt_chain hk hi
  have h0 : projBlock b d m hdm ⟨0, Nat.zero_lt_of_lt hi⟩ = gramSchmidt ℝ b ⟨d, by omega⟩ :=
    projBlock_zero_eq_gramSchmidt b hdm (Nat.zero_lt_of_lt hi)
  have hi' : gramSchmidt ℝ (projBlock b d m hdm) ⟨i * k, hi⟩ =
      gramSchmidt ℝ b ⟨d + i * k, by omega⟩ := by
    rw [gramSchmidt_projBlock]
  rwa [h0, hi'] at hc

private theorem blockDet_step_zero {k n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) (h2k : 2 * k ≤ n) :
    latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 k (by omega)))) ≤
      (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
        latticeDet (Submodule.span ℤ (Set.range (projBlock b k k (by omega)))) := by
  have hk0 : 0 < k := by omega
  have hδ : 0 ≤ δ := (hb.pos hk0 (by omega)).le
  have h1pos : 0 < δ ^ 2 * hermiteConstant k :=
    lt_of_lt_of_le zero_lt_one (one_le_delta_sq_mul_hermite (hb.one_le hk0 (by omega)) hk0)
  have hk1 : (k : ℝ) - 1 ≠ 0 := by cast_linarith
  have hpre := (hb.twinReduced_head hk0 (by omega)).latticeDet_prefix_le hk
  rw [projBlock_projBlock b (by omega) (by omega),
    projBlock_congr_eq b (zero_add 0) (by omega) (by omega), gramSchmidt_projBlock] at hpre
  simp only [zero_add] at hpre
  rw [show (k : ℝ) * ((k : ℝ) + 1) / ((k : ℝ) - 1) =
      2 * ((k : ℝ) * ((k : ℝ) + 1) / (2 * ((k : ℝ) - 1))) by field_simp [hk1],
    eta_rpow_two δ hδ hk0] at hpre
  have htail := isHSVPReduced_pow_le hk0
    ((hb.primalBlocks 1 hk0 (by omega)).isHSVPReduced
      (linearIndependent_projBlock hb.linearIndependent (a := 1 * k) (l := k) (by omega)))
  have hgs : projBlock b (1 * k) k (by omega) ⟨0, hk0⟩ = gramSchmidt ℝ b ⟨k, by omega⟩ := by
    rw [projBlock_congr_eq b (one_mul k) (by omega) (by omega),
      projBlock_zero_eq_gramSchmidt b (by omega) hk0]
  rw [hgs, latticeDet_span_projBlock_congr b (one_mul k) rfl (by omega) (by omega),
    ← Real.rpow_natCast (δ * _), show (k : ℝ) = 2 * ((k : ℝ) / 2) by ring,
    eta_rpow_two δ hδ hk0] at htail
  calc latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 k (by omega))))
      ≤ (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) * ((k : ℝ) + 1) / (2 * ((k : ℝ) - 1))) *
          ‖gramSchmidt ℝ b ⟨k, by omega⟩‖ ^ k := hpre
    _ ≤ (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) * ((k : ℝ) + 1) / (2 * ((k : ℝ) - 1))) *
          ((δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / 2) *
            latticeDet (Submodule.span ℤ (Set.range (projBlock b k k (by omega))))) :=
        mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg h1pos.le _)
    _ = (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
          latticeDet (Submodule.span ℤ (Set.range (projBlock b k k (by omega)))) := by
        rw [← mul_assoc, ← Real.rpow_add h1pos]
        congr 2
        field_simp [hk1]
        ring

private theorem IsSlideReduced.blockDet_step {k n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) {i : ℕ} (hi : (i + 2) * k ≤ n) :
    latticeDet (Submodule.span ℤ (Set.range (projBlock b (i * k) k (by nlinarith)))) ≤
      (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
        latticeDet
          (Submodule.span ℤ (Set.range (projBlock b ((i + 1) * k) k (by nlinarith)))) := by
  have hik2 : i * k + 2 * k ≤ n := by rw [← Nat.add_mul]; exact hi
  have hsh : IsSlideReduced k δ (projBlock b (i * k) (2 * k) hik2) :=
    isSlideReduced_projBlock_of_shift hb.linearIndependent hik2
      (fun j hk0 hj => by
        have hmul : (j + 1) * k ≤ 2 * k := Nat.mul_le_mul_right k hj
        rw [Nat.add_one_mul] at hmul
        rw [projBlock_congr_eq b (show i * k + j * k = (i + j) * k by ring)
          (by omega) (by rw [Nat.add_mul]; omega)]
        exact hb.primalBlocks (i + j) hk0 (by rw [Nat.add_one_mul, Nat.add_mul]; omega))
      (fun j hk0 hj => by
        have hmul : (j + 1 + 1) * k ≤ 2 * k := Nat.mul_le_mul_right k hj
        rw [Nat.add_one_mul, Nat.add_one_mul] at hmul
        rw [projBlock_congr_eq b (show i * k + j * k + 1 = (i + j) * k + 1 by ring)
          (by omega) (by rw [Nat.add_mul]; omega)]
        exact hb.dualBlocks (i + j) hk0 (by rw [Nat.add_one_mul, Nat.add_mul]; omega))
  have hstep := blockDet_step_zero hsh hk le_rfl
  rw [projBlock_projBlock b hik2 (by omega),
    projBlock_congr_eq b (show i * k + 0 = i * k by ring) (by nlinarith) (by nlinarith),
    projBlock_projBlock b hik2 (by omega),
    projBlock_congr_eq b (show i * k + k = (i + 1) * k by ring) (by nlinarith) (by nlinarith)]
    at hstep
  exact hstep

/-- Telescopic block-determinant ratio (`Gama–Nguyen Theorem 1`): for `i ≤ j` with `(j+1)k ≤ n`,
`det(B_{[ik..(i+1)k)}) ≤ (δ² γ_k)^{(j-i)k²/(k-1)} · det(B_{[jk..(j+1)k)})`. -/
theorem IsSlideReduced.blockDet_chain {k n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) {i j : ℕ} (hij : i ≤ j)
    (hj : (j + 1) * k ≤ n) :
    latticeDet (Submodule.span ℤ (Set.range (projBlock b (i * k) k (by nlinarith)))) ≤
      (δ ^ 2 * hermiteConstant k) ^ (((j - i : ℕ) : ℝ) * (k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
        latticeDet
          (Submodule.span ℤ (Set.range (projBlock b (j * k) k (by nlinarith)))) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left]
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    have hk0 : 0 < k := by omega
    have h1pos : 0 < δ ^ 2 * hermiteConstant k :=
      lt_of_lt_of_le zero_lt_one (one_le_delta_sq_mul_hermite (hb.one_le hk0 (by nlinarith)) hk0)
    have hstep := hb.blockDet_step hk (i := i) (by nlinarith)
    have ihstep := ih (i := i + 1) (by nlinarith) (by nlinarith)
    have hcongr := latticeDet_span_projBlock_congr b
      (a₁ := (i + 1 + t) * k) (a₂ := (i + (t + 1)) * k) (l₁ := k) (l₂ := k)
      (by ring_nf) rfl (by nlinarith) (by nlinarith)
    calc latticeDet (Submodule.span ℤ (Set.range (projBlock b (i * k) k (by nlinarith))))
        ≤ (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
            latticeDet
              (Submodule.span ℤ (Set.range (projBlock b ((i + 1) * k) k (by nlinarith)))) := hstep
      _ ≤ (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
            ((δ ^ 2 * hermiteConstant k) ^ ((t : ℝ) * (k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
              latticeDet
                (Submodule.span ℤ
                  (Set.range (projBlock b ((i + 1 + t) * k) k (by nlinarith))))) := by
          gcongr
      _ = (δ ^ 2 * hermiteConstant k) ^ (((t + 1 : ℕ) : ℝ) * (k : ℝ) ^ 2 / ((k : ℝ) - 1)) *
            latticeDet
              (Submodule.span ℤ
                (Set.range (projBlock b ((i + (t + 1)) * k) k (by nlinarith)))) := by
          rw [← mul_assoc, ← Real.rpow_add h1pos, hcongr]
          congr 2
          rw [Nat.cast_add, Nat.cast_one]
          ring

/-- **Gama–Nguyen Theorem 1 / Theorem A.1, Eq. (8)** (`[AggarwalLiNguyenStephensDavidowitz2019]`,
p. 18): every `(δ, k)`-slide-reduced basis of dimension `n = p * k` (`k ≥ 2`, `p ≥ 1`) satisfies the
Hermite-factor bound `‖b 0‖ ≤ (δ² γ_k)^{(n-1)/(2(k-1))} · det(B)^{1/n}`. -/
theorem IsSlideReduced.isHSVPReduced {k p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) (hp : 1 ≤ p) (hn : n = p * k) :
    IsHSVPReduced ((δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - 1) / (2 * ((k : ℝ) - 1)))) b := by
  induction p generalizing n b with
  | zero => omega
  | succ p ih =>
    have hk0 : 0 < k := by omega
    have hk1 : (k : ℝ) - 1 ≠ 0 := by cast_linarith
    have hδ : 0 ≤ δ := (hb.pos hk0 (by nlinarith)).le
    have h1pos : 0 < δ ^ 2 * hermiteConstant k :=
      lt_of_lt_of_le zero_lt_one (one_le_delta_sq_mul_hermite (hb.one_le hk0 (by nlinarith)) hk0)
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · have hnk : n = k := by nlinarith
      subst hnk
      have hp0' := (hb.primalBlocks 0 hk0 (by simp)).isHSVPReduced
        (linearIndependent_projBlock hb.linearIndependent (a := 0 * n) (l := n) (by simp))
      rw [projBlock_congr_eq b (zero_mul n) (by simp) (by simp), projBlock_zero_self] at hp0'
      have heq : δ * Real.sqrt (hermiteConstant n) =
          (δ ^ 2 * hermiteConstant n) ^ (((n : ℝ) - 1) / (2 * ((n : ℝ) - 1))) := by
        rw [show ((n : ℝ) - 1) / (2 * ((n : ℝ) - 1)) = (1 : ℝ) / 2 by field_simp [hk1],
          ← eta_rpow_two δ hδ hk0 ((1 : ℝ) / 2), mul_one_div_cancel two_ne_zero, Real.rpow_one]
      rwa [heq] at hp0'
    · let η := (δ ^ 2 * hermiteConstant k) ^ (1 / (2 * ((k : ℝ) - 1)))
      have hη : 0 ≤ η := Real.rpow_nonneg h1pos.le _
      have hp1_base := (hb.primalBlocks 0 hk0 (by nlinarith)).isHSVPReduced
        (linearIndependent_projBlock hb.linearIndependent (a := 0 * k) (l := k) (by nlinarith))
      rw [projBlock_congr_eq b (zero_mul k) (by nlinarith) (by nlinarith)] at hp1_base
      have hp1_exp : η ^ ((k : ℝ) - 1) = δ * Real.sqrt (hermiteConstant k) := by
        dsimp [η]
        rw [← Real.rpow_mul h1pos.le,
          show 1 / (2 * ((k : ℝ) - 1)) * ((k : ℝ) - 1) = (1 : ℝ) / 2 by field_simp [hk1],
          ← eta_rpow_two δ hδ hk0 ((1 : ℝ) / 2), mul_one_div_cancel two_ne_zero, Real.rpow_one]
      have hkn : k ≤ n := by rw [hn, Nat.add_one_mul]; omega
      have hp2 := ih (hb.tail (m := n - k) (by omega)) hp0 (by rw [hn, Nat.succ_mul]; omega)
      have hp2_exp : η ^ (((n - k : ℕ) : ℝ) - 1) =
          (δ ^ 2 * hermiteConstant k) ^ ((((n - k : ℕ) : ℝ) - 1) / (2 * ((k : ℝ) - 1))) := by
        dsimp [η]
        rw [← Real.rpow_mul h1pos.le, one_div_mul_eq_div]
      have hgap := hb.norm_zero_le_gramSchmidt hk (by nlinarith)
      have hgap_exp : η ^ (2 * k) = (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / ((k : ℝ) - 1)) := by
        dsimp [η]
        rw [← Real.rpow_natCast η (2 * k), ← Real.rpow_mul h1pos.le]
        congr 1
        rw [Nat.cast_mul, Nat.cast_ofNat]
        field_simp [hk1]
      have hgl := gluing_hsvp hb.linearIndependent hk0 (by nlinarith : k < n) hη
        (hp1_exp ▸ hp1_base) (hp2_exp ▸ hp2) (hgap_exp ▸ hgap)
      have hres_exp : η ^ ((n : ℝ) - 1) =
          (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - 1) / (2 * ((k : ℝ) - 1))) := by
        dsimp [η]
        rw [← Real.rpow_mul h1pos.le, one_div_mul_eq_div]
      rwa [hres_exp] at hgl

/-- **Gama–Nguyen Theorem 1 / Theorem A.1, Eq. (9)** (`[AggarwalLiNguyenStephensDavidowitz2019]`,
p. 18): every `(δ, k)`-slide-reduced basis of dimension `n = p * k` (`k ≥ 2`, `p ≥ 1`) satisfies the
SVP approximation bound `‖b 0‖ ≤ δ · (δ² γ_k)^{(n-k)/(k-1)} · λ₁(L)`. -/
theorem IsSlideReduced.isSVPReduced {k p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSlideReduced k δ b) (hk : 2 ≤ k) (hp : 1 ≤ p) (hn : n = p * k) :
    IsSVPReduced (δ * (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - k) / ((k : ℝ) - 1))) b := by
  induction p generalizing n b with
  | zero => omega
  | succ p ih =>
    have hk0 : 0 < k := by omega
    have h1le := one_le_delta_sq_mul_hermite (hb.one_le hk0 (by nlinarith)) hk0
    have h1pos : 0 < δ ^ 2 * hermiteConstant k := lt_of_lt_of_le zero_lt_one h1le
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · have hnk : n = k := by nlinarith
      subst hnk
      have hp0' := hb.primalBlocks 0 hk0 (by simp)
      rw [projBlock_congr_eq b (zero_mul n) (by simp) (by simp), projBlock_zero_self] at hp0'
      simpa [sub_self, zero_div, Real.rpow_zero, mul_one] using hp0'
    · by_cases hlt : ZLattice.minimum (Submodule.span ℤ (Set.range b)) <
          ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 k (by nlinarith))))
      · have hkn : k ≤ n := by rw [hn, Nat.add_one_mul]; omega
        have htail := ih (hb.tail (m := n - k) (by omega)) hp0 (by rw [hn, Nat.succ_mul]; omega)
        have hgap := hb.norm_zero_le_gramSchmidt hk (by nlinarith)
        have hgl := gluing_svp hb.linearIndependent hk0 (by nlinarith : k < n) htail hgap hlt
        have hexp : (δ ^ 2 * hermiteConstant k) ^ ((k : ℝ) / ((k : ℝ) - 1)) *
              (δ * (δ ^ 2 * hermiteConstant k) ^ ((((n - k : ℕ) : ℝ) - k) / ((k : ℝ) - 1))) =
            δ * (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - k) / ((k : ℝ) - 1)) := by
          rw [mul_left_comm, ← Real.rpow_add h1pos]
          congr 2
          rw [Nat.cast_sub (by nlinarith)]
          ring
        rwa [hexp] at hgl
      · have hle := not_lt.1 hlt
        obtain ⟨_, h0⟩ := hb.primalBlocks 0 hk0 (by nlinarith)
        rw [projBlock_congr_eq b (zero_mul k) (by nlinarith) (by nlinarith)] at h0
        have h0' : ‖b ⟨0, by nlinarith⟩‖ ≤
            δ * ZLattice.minimum (Submodule.span ℤ (Set.range b)) := by
          have hb0_eq : projBlock b 0 k (by nlinarith) ⟨0, hk0⟩ = b ⟨0, by nlinarith⟩ := by
            rw [projBlock_zero]; rfl
          rw [hb0_eq] at h0
          exact h0.trans (mul_le_mul_of_nonneg_left hle (hb.pos hk0 (by nlinarith)).le)
        refine ⟨by nlinarith, h0'.trans ?_⟩
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (hb.pos hk0 (by nlinarith)).le
        have hpow_ge : 1 ≤ (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - k) / ((k : ℝ) - 1)) := by
          have hkn' : k ≤ n := by nlinarith
          exact Real.one_le_rpow h1le (div_nonneg (by cast_linarith) (by cast_linarith))
        exact le_mul_of_one_le_left (ZLattice.minimum_nonneg _) hpow_ge

/-- Generalized `(δ, k)`-slide reduction for `n = k + q` with `2 ≤ q ≤ k`
(`[AggarwalLiNguyenStephensDavidowitz2019]`, §3, Definition 3.1, p. 11): `B_{[0..q)}` is
`δ`-SVP-reduced, `B_{[i..n)}` is `δ`-SVP-reduced for `q ≤ i ≤ max (k - 1) q`, and `B_{[1..q+1)}`
is `δ`-dual-SVP-reduced. -/
structure IsSmallSlideReduced (k q : ℕ) (δ : ℝ) {n : ℕ} (b : Fin n → E) : Prop where
  /-- The basis vectors are linearly independent over `ℝ`. -/
  linearIndependent : LinearIndependent ℝ b
  /-- The overlap parameter `q = n - k` is at least `2`. -/
  hq : 2 ≤ q
  /-- The rank `n = k + q` satisfies `n ≤ 2k`. -/
  hqk : q ≤ k
  /-- Rank decomposition `n = k + q`. -/
  hn : n = k + q
  /-- `B_{[0..q)}` is `δ`-SVP-reduced. -/
  primalZero : IsSVPReduced δ (projBlock b 0 q (by omega))
  /-- `B_{[i..n)}` is `δ`-SVP-reduced for `q ≤ i ≤ max (k - 1) q`. -/
  primalTail : ∀ i : ℕ, (hiq : q ≤ i) → (him : i ≤ max (k - 1) q) →
    IsSVPReduced δ (projBlock b i (n - i)
      (by have : i ≤ k := le_trans him (max_le (Nat.sub_le k 1) hqk); omega))
  /-- `B_{[1..q+1)}` is `δ`-dual-SVP-reduced. -/
  dual : IsDualSVPReduced δ (projBlock b 1 q (by omega))

private theorem IsSmallSlideReduced.one_le {k q n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSmallSlideReduced k q δ b) : 1 ≤ δ :=
  hb.primalZero.one_le (linearIndependent_projBlock hb.linearIndependent (by have := hb.hn; omega))

private theorem smallSlide_twinReduced {k q n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSmallSlideReduced k q δ b) :
    IsTwinReduced (δ * Real.sqrt (hermiteConstant q))
      (projBlock b 0 (q + 1) (by have := hb.hq; have := hb.hqk; have := hb.hn; omega)) := by
  have hq := hb.hq
  have hqk := hb.hqk
  have hn := hb.hn
  refine ⟨linearIndependent_projBlock hb.linearIndependent (by omega), ?_, ?_⟩
  · rw [projBlock_projBlock b (by omega) (by omega),
      projBlock_congr_eq b (zero_add 0) (by omega) (by omega)]
    exact hb.primalZero.isHSVPReduced (linearIndependent_projBlock hb.linearIndependent _)
  · rw [projBlock_projBlock b (by omega) (by omega),
      projBlock_congr_eq b (zero_add 1) (by omega) (by omega)]
    exact hb.dual.isDualHSVPReduced

private theorem smallSlide_case_gap {k q n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSmallSlideReduced k q δ b) (i : ℕ) (hiq : q ≤ i) (himax : i ≤ max (k - 1) q)
    (hgt : δ * ZLattice.minimum (Submodule.span ℤ (Set.range b)) <
      ‖gramSchmidt ℝ b ⟨i, by
        have := le_trans himax (max_le (Nat.sub_le k 1) hb.hqk)
        have := hb.hq; have := hb.hn; omega⟩‖) :
    ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 k
        (by have := hb.hqk; have := hb.hn; omega)))) ≤
      ZLattice.minimum (Submodule.span ℤ (Set.range b)) := by
  have hq := hb.hq; have hqk := hb.hqk; have hn := hb.hn
  have hik : i ≤ k := le_trans himax (max_le (Nat.sub_le k 1) hqk)
  have hin : i < n := by omega
  by_contra! hnot
  obtain ⟨u, hu_mem, hu0, hu_norm⟩ := exists_shortest_vector_span
    (linearIndependent_projBlock hb.linearIndependent (a := 0) (l := i) (by omega)) (by omega)
  have hu_sub : Submodule.span ℤ (Set.range (projBlock b 0 i (by omega))) ≤
      Submodule.span ℤ (Set.range (projBlock b 0 k (by omega))) := by
    refine Submodule.span_le.2 fun _ ⟨j, hj⟩ => ?_
    rw [← hj, projBlock_zero b (by omega), projBlock_zero b (by omega)]
    exact Submodule.subset_span ⟨Fin.castLE hik j, by simp⟩
  have hlt_i : ZLattice.minimum (Submodule.span ℤ (Set.range b)) <
      ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 i (by omega)))) :=
    hnot.trans_le (hu_norm ▸ ZLattice.minimum_le_norm (hu_sub hu_mem) hu0)
  exact hgt.not_ge (norm_gramSchmidt_le_of_isSVPReduced_tail hb.linearIndependent hin
    (hb.primalTail i hiq himax) hlt_i)

private theorem smallSlide_case_det {k q n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSmallSlideReduced k q δ b)
    (hle : ∀ i : ℕ, (hiq : q ≤ i) → (him : i ≤ max (k - 1) q) →
      ‖gramSchmidt ℝ b ⟨i, by
        have := le_trans him (max_le (Nat.sub_le k 1) hb.hqk)
        have := hb.hq; have := hb.hn; omega⟩‖ ≤
        δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) :
    ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 k
        (by have := hb.hqk; have := hb.hn; omega)))) ≤
      δ * Real.sqrt (hermiteConstant k) *
        (δ ^ 2 * hermiteConstant q) ^
          ((((q : ℝ) + 1) / ((q : ℝ) - 1)) * (((n : ℝ) - k) / (2 * k))) *
        ZLattice.minimum (Submodule.span ℤ (Set.range b)) := by
  have hq := hb.hq; have hqk := hb.hqk; have hn := hb.hn
  have hk0 : 0 < k := by omega
  have hq0 : 0 < q := by omega
  have hδ : 0 ≤ δ := le_trans zero_le_one hb.one_le
  have hlam_nn : 0 ≤ δ * ZLattice.minimum (Submodule.span ℤ (Set.range b)) :=
    mul_nonneg hδ (ZLattice.minimum_nonneg _)
  have hbase_nn : 0 ≤ δ ^ 2 * hermiteConstant q :=
    (lt_of_lt_of_le zero_lt_one (one_le_delta_sq_mul_hermite hb.one_le hq0)).le
  have hq1 : (q : ℝ) - 1 ≠ 0 := by cast_linarith
  have hhead_pre := (smallSlide_twinReduced hb).latticeDet_prefix_le hq
  rw [projBlock_projBlock b (by omega) (by omega),
    projBlock_congr_eq b (zero_add 0) (by omega) (by omega), gramSchmidt_projBlock] at hhead_pre
  simp only [zero_add] at hhead_pre
  rw [show (q : ℝ) * ((q : ℝ) + 1) / ((q : ℝ) - 1) =
      2 * ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((q : ℝ) - 1))) by field_simp [hq1],
    eta_rpow_two δ hδ hq0] at hhead_pre
  have hhead_le := hhead_pre.trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hle q le_rfl (le_max_right _ _)) q)
    (Real.rpow_nonneg hbase_nn _)
  have htail_le :
      latticeDet (Submodule.span ℤ (Set.range (projBlock b q (k - q) (by omega)))) ≤
        (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) ^ (k - q) := by
    rw [latticeDet_span_projBlock hb.linearIndependent]
    calc _ ≤ ∏ _j : Fin (k - q), (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun (j : Fin (k - q)) _ =>
            hle (q + j) (by omega) (le_max_of_le_left (by have := j.isLt; omega))
      _ = _ := by simp
  have hcomb : latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 k (by omega)))) ≤
      (δ ^ 2 * hermiteConstant q) ^ ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((q : ℝ) - 1))) *
        (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) ^ k := by
    rw [latticeDet_span_projBlock_congr b rfl (Nat.add_sub_of_le hqk).symm (by omega) (by omega),
      latticeDet_span_projBlock_add hb.linearIndependent (a := 0) (l₁ := q) (l₂ := k - q)
        (by omega), latticeDet_span_projBlock_congr b (zero_add q) rfl (by omega) (by omega)]
    calc _ ≤ ((δ ^ 2 * hermiteConstant q) ^ ((q : ℝ) * ((q : ℝ) + 1) / (2 * ((q : ℝ) - 1))) *
          (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) ^ q) *
          (δ * ZLattice.minimum (Submodule.span ℤ (Set.range b))) ^ (k - q) :=
          mul_le_mul hhead_le htail_le (latticeDet_nonneg _) (by positivity)
      _ = _ := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hqk]
  have hrpow := Real.rpow_le_rpow (latticeDet_nonneg _) hcomb (inv_nonneg.2 (Nat.cast_nonneg k))
  have hnk : (n : ℝ) - k = q := by rw [hn, Nat.cast_add]; ring
  have hk1' : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
  rw [Real.mul_rpow (Real.rpow_nonneg hbase_nn _) (pow_nonneg hlam_nn _),
    ← Real.rpow_mul hbase_nn, Real.pow_rpow_inv_natCast hlam_nn hk0.ne',
    show (q : ℝ) * ((q : ℝ) + 1) / (2 * ((q : ℝ) - 1)) * (k : ℝ)⁻¹ =
      (((q : ℝ) + 1) / ((q : ℝ) - 1)) * (((n : ℝ) - k) / (2 * k)) by
      rw [hnk]; field_simp [hq1, hk1']] at hrpow
  calc ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 k (by omega))))
      ≤ Real.sqrt (hermiteConstant k) *
          latticeDet (Submodule.span ℤ (Set.range (projBlock b 0 k (by omega)))) ^ ((k : ℝ)⁻¹) :=
        minimum_le_sqrt_hermiteConstant_mul_latticeDet hk0
          (linearIndependent_projBlock hb.linearIndependent (a := 0) (l := k) (by omega))
    _ ≤ Real.sqrt (hermiteConstant k) * _ := mul_le_mul_of_nonneg_left hrpow (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- **Theorem 3.2** of `[AggarwalLiNguyenStephensDavidowitz2019]` (p. 11): if `b : Fin n → E` with
`n = k + q` (`2 ≤ q ≤ k`) is `(δ, k)`-slide-reduced (`IsSmallSlideReduced k q δ b`), then
`λ₁(B_{[0..k)}) ≤ δ √(γ_k) (δ² γ_q)^{((q+1)/(q-1))·((n-k)/(2k))} λ₁(B)`. -/
theorem IsSmallSlideReduced.minimum_projBlock_le {k q n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsSmallSlideReduced k q δ b) :
    ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 k
        (by have := hb.hqk; have := hb.hn; omega)))) ≤
      δ * Real.sqrt (hermiteConstant k) *
        (δ ^ 2 * hermiteConstant q) ^
          ((((q : ℝ) + 1) / ((q : ℝ) - 1)) * (((n : ℝ) - k) / (2 * k))) *
        ZLattice.minimum (Submodule.span ℤ (Set.range b)) := by
  by_cases hgap : ∃ i : ℕ, ∃ (_ : q ≤ i) (him : i ≤ max (k - 1) q),
      δ * ZLattice.minimum (Submodule.span ℤ (Set.range b)) <
        ‖gramSchmidt ℝ b ⟨i, by
          have := le_trans him (max_le (Nat.sub_le k 1) hb.hqk)
          have := hb.hq; have := hb.hn; omega⟩‖
  · obtain ⟨i, hiq, himax, hgt⟩ := hgap
    have hq' := hb.hq; have hkn' : k ≤ n := by have := hb.hn; omega
    have h1le_k : 1 ≤ δ * Real.sqrt (hermiteConstant k) := one_le_mul_of_one_le_of_one_le
      hb.one_le (Real.one_le_sqrt.2 (one_le_hermiteConstant (by have := hb.hqk; omega)))
    have h1le_q : 1 ≤ (δ ^ 2 * hermiteConstant q) ^
        ((((q : ℝ) + 1) / ((q : ℝ) - 1)) * (((n : ℝ) - k) / (2 * k))) :=
      Real.one_le_rpow (one_le_delta_sq_mul_hermite hb.one_le (by omega))
        (mul_nonneg (div_nonneg (by positivity) (by cast_linarith))
          (div_nonneg (by cast_linarith) (by positivity)))
    exact (smallSlide_case_gap hb i hiq himax hgt).trans
      (le_mul_of_one_le_left (ZLattice.minimum_nonneg _)
        (one_le_mul_of_one_le_of_one_le h1le_k h1le_q))
  · push Not at hgap
    exact smallSlide_case_det hb hgap

/-- Generalized `(δ, k)`-slide reduction for `n = p * k + q ≥ 2k` (`2 ≤ k, p`, `q < k`)
(`[AggarwalLiNguyenStephensDavidowitz2019]`, §4, Definition 4.1, p. 14). -/
structure IsGenSlideReduced (k q p : ℕ) (δ : ℝ) {n : ℕ} (b : Fin n → E) : Prop where
  /-- The basis vectors are linearly independent over `ℝ`. -/
  linearIndependent : LinearIndependent ℝ b
  /-- Block size `k ≥ 2`. -/
  hk : 2 ≤ k
  /-- Block count `p ≥ 2` (`n ≥ 2k`). -/
  hp : 2 ≤ p
  /-- Remainder `0 ≤ q < k`. -/
  hq : q < k
  /-- Rank decomposition `n = p * k + q`. -/
  hn : n = p * k + q
  /-- Primal Mordell condition on `B_{[0..k+q)}`. -/
  mordellPrimal : IsHSVPReduced
    ((δ ^ 2 * hermiteConstant k) ^ (((k + q : ℝ) - 1) / (2 * ((k : ℝ) - 1))))
    (projBlock b 0 (k + q) (by nlinarith))
  /-- Dual Mordell condition on `B_{[1..k+q+1)}`. -/
  mordellDual : IsDualHSVPReduced
    ((δ ^ 2 * hermiteConstant k) ^ (((k + q : ℝ) - 1) / (2 * ((k : ℝ) - 1))))
    (projBlock b 1 (k + q) (by nlinarith))
  /-- Primal `δ`-SVP blocks `B_{[i*k+q .. (i+1)*k+q)}` for `1 ≤ i ≤ p - 1`. -/
  primalBlocks : ∀ i : ℕ, 1 ≤ i → (hi : i * k + q + k ≤ n) →
    IsSVPReduced δ (projBlock b (i * k + q) k (by omega))
  /-- Dual `δ`-dual-SVP blocks `B_{[i*k+q+1 .. (i+1)*k+q+1)}` for `1 ≤ i ≤ p - 2`. -/
  dualBlocks : ∀ i : ℕ, 1 ≤ i → (hi : i * k + q + 1 + k ≤ n) →
    IsDualSVPReduced δ (projBlock b (i * k + q + 1) k (by omega))

private theorem sub_one_mul_add {p k : ℕ} (hp : 1 ≤ p) : (p - 1) * k + k = p * k := by
  rw [← Nat.add_one_mul, Nat.sub_add_cancel hp]

private theorem projBlock_isHSVPReduced_congr {n a l₁ l₂ : ℕ} {c : ℝ} {b : Fin n → E}
    (hl : l₁ = l₂) (h₁ : a + l₁ ≤ n) (h₂ : a + l₂ ≤ n) :
    IsHSVPReduced c (projBlock b a l₁ h₁) → IsHSVPReduced c (projBlock b a l₂ h₂) := by
  subst hl; exact id

private theorem projBlock_isSVPReduced_congr {n a l₁ l₂ : ℕ} {c : ℝ} {b : Fin n → E}
    (hl : l₁ = l₂) (h₁ : a + l₁ ≤ n) (h₂ : a + l₂ ≤ n) :
    IsSVPReduced c (projBlock b a l₁ h₁) → IsSVPReduced c (projBlock b a l₂ h₂) := by
  subst hl; exact id

private theorem IsGenSlideReduced.tail_slideReduced {k q p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsGenSlideReduced k q p δ b) :
    IsSlideReduced k δ (projBlock b (k + q) ((p - 1) * k)
      (by
        have h := sub_one_mul_add (k := k) (le_trans (by decide) hb.hp)
        have := hb.hn
        omega)) := by
  have hk := hb.hk
  have hp := hb.hp
  have hq := hb.hq
  have hn := hb.hn
  have hmul := sub_one_mul_add (k := k) (le_trans (by decide) hp)
  have hdp : (k + q) + (p - 1) * k ≤ n := by omega
  refine isSlideReduced_projBlock_of_shift hb.linearIndependent hdp ?_ ?_
  · intro i _ hi
    have hi1 : (i + 1) * k ≤ (p - 1) * k := Nat.mul_le_mul_right k hi
    have hik : (i + 1) * k + q + k ≤ n := by omega
    have h1 : (k + q) + i * k + k ≤ n := by
      have ha : (i + 1) * k = i * k + k := Nat.add_one_mul i k
      omega
    rw [projBlock_congr_eq b (a₁ := (k + q) + i * k) (a₂ := (i + 1) * k + q) (l := k)
      (by ring) h1 hik]
    exact hb.primalBlocks (i + 1) (by omega) hik
  · intro i _ hi
    have hi1 : (i + 1) * k + k ≤ (p - 1) * k := by
      have h := Nat.mul_le_mul_right k hi
      rwa [Nat.add_one_mul] at h
    have hik : (i + 1) * k + q + 1 + k ≤ n := by omega
    have h1 : (k + q) + i * k + 1 + k ≤ n := by
      have ha : (i + 1) * k = i * k + k := Nat.add_one_mul i k
      omega
    rw [projBlock_congr_eq b (a₁ := (k + q) + i * k + 1) (a₂ := (i + 1) * k + q + 1) (l := k)
      (by ring) h1 hik]
    exact hb.dualBlocks (i + 1) (by omega) hik

private theorem IsGenSlideReduced.head_gap {k q p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsGenSlideReduced k q p δ b) :
    ‖b ⟨0, by have := hb.hk; have := hb.hp; have := hb.hn; nlinarith⟩‖ ≤
      (δ ^ 2 * hermiteConstant k) ^ (((k + q : ℕ) : ℝ) / ((k : ℝ) - 1)) *
        ‖gramSchmidt ℝ b ⟨k + q,
          by have := hb.hk; have := hb.hp; have := hb.hq; have := hb.hn; nlinarith⟩‖ := by
  have hk := hb.hk
  have hp := hb.hp
  have hq := hb.hq
  have hn := hb.hn
  have hd : 2 ≤ k + q := by omega
  have hdn : k + q + 1 ≤ n := by nlinarith
  have htw : IsTwinReduced
      ((δ ^ 2 * hermiteConstant k) ^ (((k + q : ℝ) - 1) / (2 * ((k : ℝ) - 1))))
      (projBlock b 0 (k + q + 1) (by omega)) := by
    refine ⟨linearIndependent_projBlock hb.linearIndependent (by omega), ?_, ?_⟩
    · rw [projBlock_projBlock b (by omega) (by omega),
        projBlock_congr_eq b (zero_add 0) (by omega) (by omega)]
      exact hb.mordellPrimal
    · rw [projBlock_projBlock b (by omega) (by omega),
        projBlock_congr_eq b (zero_add 1) (by omega) (by omega)]
      exact hb.mordellDual
  have hnorm := htw.norm_zero_le hd
  have hb0 : projBlock b 0 (k + q + 1) (by omega) 0 = b ⟨0, by nlinarith⟩ := by
    rw [projBlock_zero]; rfl
  have hgs :
      gramSchmidt ℝ (projBlock b 0 (k + q + 1) (by omega)) ⟨k + q, Nat.lt_succ_self (k + q)⟩ =
      gramSchmidt ℝ b ⟨k + q, by nlinarith⟩ := by
    rw [gramSchmidt_projBlock]; simp
  rw [hb0, hgs] at hnorm
  have h1pos : 0 < δ ^ 2 * hermiteConstant k :=
    lt_of_lt_of_le zero_lt_one (one_le_delta_sq_mul_hermite
      ((hb.primalBlocks 1 le_rfl (by nlinarith)).one_le
        (linearIndependent_projBlock hb.linearIndependent _)) (by omega))
  have hk1 : (k : ℝ) - 1 ≠ 0 := by cast_linarith
  have hd1 : ((k + q : ℝ) - 1) ≠ 0 := by cast_linarith [show 2 ≤ k + q from hd]
  rw [← Real.rpow_mul h1pos.le] at hnorm
  have hexp : (((k + q : ℝ) - 1) / (2 * ((k : ℝ) - 1))) *
        (2 * ((k + q : ℕ) : ℝ) / (((k + q : ℕ) : ℝ) - 1)) =
      ((k + q : ℕ) : ℝ) / ((k : ℝ) - 1) := by
    rw [Nat.cast_add]
    field_simp [hk1, hd1]
  rwa [hexp] at hnorm

/-- **Theorem 4.2, Eq. (5)** of `[AggarwalLiNguyenStephensDavidowitz2019]` (p. 14): every
generalized `(δ, k)`-slide-reduced basis of rank `n = pk + q ≥ 2k` is
`(δ² γ_k)^{(n-1)/(2(k-1))}`-HSVP-reduced. -/
theorem IsGenSlideReduced.isHSVPReduced {k q p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsGenSlideReduced k q p δ b) :
    IsHSVPReduced ((δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - 1) / (2 * ((k : ℝ) - 1)))) b := by
  have hk := hb.hk
  have hp := hb.hp
  have hq := hb.hq
  have hn := hb.hn
  have hk0 : 0 < k := by omega
  have h1le := one_le_delta_sq_mul_hermite
    ((hb.primalBlocks 1 le_rfl (by nlinarith)).one_le
      (linearIndependent_projBlock hb.linearIndependent _)) hk0
  have h1pos : 0 < δ ^ 2 * hermiteConstant k := lt_of_lt_of_le zero_lt_one h1le
  let η := (δ ^ 2 * hermiteConstant k) ^ (1 / (2 * ((k : ℝ) - 1)))
  have hη : 0 ≤ η := Real.rpow_nonneg h1pos.le _
  have htail := hb.tail_slideReduced.isHSVPReduced hk (by omega : 1 ≤ p - 1) rfl
  have hmul := sub_one_mul_add (k := k) (le_trans (by decide) hp)
  have hsub_len : (p - 1) * k = n - (k + q) := by omega
  have htail' : IsHSVPReduced (η ^ (((n - (k + q) : ℕ) : ℝ) - 1))
      (projBlock b (k + q) (n - (k + q)) (by omega)) := by
    refine projBlock_isHSVPReduced_congr hsub_len (by omega) (by omega) ?_
    have hexp2 : η ^ (((n - (k + q) : ℕ) : ℝ) - 1) =
        (δ ^ 2 * hermiteConstant k) ^
          (((((p - 1) * k : ℕ) : ℝ) - 1) / (2 * ((k : ℝ) - 1))) := by
      dsimp [η]
      rw [← Real.rpow_mul h1pos.le, one_div_mul_eq_div, ← hsub_len]
    rwa [hexp2]
  have hp1' : IsHSVPReduced (η ^ ((k + q : ℝ) - 1)) (projBlock b 0 (k + q) (by nlinarith)) := by
    have hexp1 : η ^ ((k + q : ℝ) - 1) =
        (δ ^ 2 * hermiteConstant k) ^ (((k + q : ℝ) - 1) / (2 * ((k : ℝ) - 1))) := by
      dsimp [η]
      rw [← Real.rpow_mul h1pos.le, one_div_mul_eq_div]
    rw [hexp1]
    exact hb.mordellPrimal
  have hgap' : ‖b ⟨0, by nlinarith⟩‖ ≤ η ^ (2 * (k + q)) *
      ‖gramSchmidt ℝ b ⟨k + q, by nlinarith⟩‖ := by
    have hk1 : (k : ℝ) - 1 ≠ 0 := by cast_linarith
    have hexpg : η ^ (2 * (k + q)) =
        (δ ^ 2 * hermiteConstant k) ^ (((k + q : ℕ) : ℝ) / ((k : ℝ) - 1)) := by
      dsimp [η]
      rw [← Real.rpow_natCast η _, ← Real.rpow_mul h1pos.le]
      congr 1
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add]
      field_simp [hk1]
    rw [hexpg]
    exact hb.head_gap
  have hgl := gluing_hsvp hb.linearIndependent (by omega : 0 < k + q) (by nlinarith : k + q < n)
    hη (by simpa [Nat.cast_add] using hp1') htail' hgap'
  have hexpf : η ^ ((n : ℝ) - 1) =
      (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - 1) / (2 * ((k : ℝ) - 1))) := by
    dsimp [η]
    rw [← Real.rpow_mul h1pos.le, one_div_mul_eq_div]
  rwa [hexpf] at hgl

/-- **Theorem 4.2, Eq. (6)** of `[AggarwalLiNguyenStephensDavidowitz2019]` (p. 14): for a
generalized `(δ, k)`-slide-reduced basis of rank `n = pk + q ≥ 2k`, when `λ₁(B) < λ₁(B_{[0..k+q)})`,
`b` is `δ (δ² γ_k)^{(n-k)/(k-1)}`-SVP-reduced. -/
theorem IsGenSlideReduced.isSVPReduced_of_lt {k q p n : ℕ} {δ : ℝ} {b : Fin n → E}
    (hb : IsGenSlideReduced k q p δ b)
    (hlt : ZLattice.minimum (Submodule.span ℤ (Set.range b)) <
      ZLattice.minimum (Submodule.span ℤ (Set.range (projBlock b 0 (k + q)
        (by have := hb.hk; have := hb.hp; have := hb.hn; nlinarith))))) :
    IsSVPReduced (δ * (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - k) / ((k : ℝ) - 1))) b := by
  have hk := hb.hk
  have hp := hb.hp
  have hq := hb.hq
  have hn := hb.hn
  have hk0 : 0 < k := by omega
  have h1le := one_le_delta_sq_mul_hermite
    ((hb.primalBlocks 1 le_rfl (by nlinarith)).one_le
      (linearIndependent_projBlock hb.linearIndependent _)) hk0
  have h1pos : 0 < δ ^ 2 * hermiteConstant k := lt_of_lt_of_le zero_lt_one h1le
  have hmul := sub_one_mul_add (k := k) (le_trans (by decide) hp)
  have hsub_len : (p - 1) * k = n - (k + q) := by omega
  have htail := hb.tail_slideReduced.isSVPReduced hk (by omega : 1 ≤ p - 1) rfl
  have htail' : IsSVPReduced (δ * (δ ^ 2 * hermiteConstant k) ^
        ((((n - (k + q) : ℕ) : ℝ) - k) / ((k : ℝ) - 1)))
      (projBlock b (k + q) (n - (k + q)) (by omega)) := by
    refine projBlock_isSVPReduced_congr hsub_len (by omega) (by omega) ?_
    rw [← hsub_len]
    exact htail
  have hgl := gluing_svp hb.linearIndependent (by omega : 0 < k + q) (by nlinarith : k + q < n)
    htail' hb.head_gap hlt
  have hexp : (δ ^ 2 * hermiteConstant k) ^ (((k + q : ℕ) : ℝ) / ((k : ℝ) - 1)) *
        (δ * (δ ^ 2 * hermiteConstant k) ^ ((((n - (k + q) : ℕ) : ℝ) - k) / ((k : ℝ) - 1))) =
      δ * (δ ^ 2 * hermiteConstant k) ^ (((n : ℝ) - k) / ((k : ℝ) - 1)) := by
    rw [mul_left_comm, ← Real.rpow_add h1pos]
    congr 2
    rw [Nat.cast_add, Nat.cast_sub (by nlinarith), Nat.cast_add]
    ring
  rwa [hexp] at hgl

end SlideReductionStruct

/-! ### 5. Blockwise slide-reduction algorithm, oracle construction, and Mordell's inequality -/

section SlideReductionAlgorithm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A `δ`-SVP oracle on rank-`k` lattices in `E`: given an `ℝ`-linearly independent family
`u : Fin k → E`, returns a `δ`-SVP-reduced `ℤ`-basis of `span ℤ (range u)`. -/
structure BlockSVPOracle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (k : ℕ) (δ : ℝ) where
  /-- Returns a `δ`-SVP-reduced basis of the lattice spanned by `u`. -/
  solve : {u : Fin k → E} → LinearIndependent ℝ u → (Fin k → E)
  /-- The returned family spans the same integer lattice as `u`. -/
  span_eq : ∀ {u : Fin k → E} (hu : LinearIndependent ℝ u),
    Submodule.span ℤ (Set.range (solve hu)) = Submodule.span ℤ (Set.range u)
  /-- The returned family is `δ`-SVP-reduced. -/
  svpReduced : ∀ {u : Fin k → E} (hu : LinearIndependent ℝ u), IsSVPReduced δ (solve hu)

/-- A `BlockSVPOracle` output is automatically `ℝ`-linearly independent since it has cardinality
`k` and spans the `k`-dimensional real space `span ℝ (range u)`. -/
theorem BlockSVPOracle.li {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    {u : Fin k → E} (hu : LinearIndependent ℝ u) : LinearIndependent ℝ (oracle.solve hu) := by
  rw [linearIndependent_iff_card_eq_finrank_span]
  have hV : Submodule.span ℝ (Set.range (oracle.solve hu)) = Submodule.span ℝ (Set.range u) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range (oracle.solve hu)), oracle.span_eq hu,
      Submodule.span_span_of_tower ℤ ℝ]
  dsimp only [Set.finrank]
  rw [hV, finrank_span_eq_card hu]

private noncomputable def primalSolve {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    (i : ℕ) {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) (hi : (i + 1) * k ≤ n) :
    Fin n → E :=
  blockLift b (i * k) k (by rw [Nat.add_one_mul] at hi; omega)
    (oracle.solve (linearIndependent_projBlock hli (by rw [Nat.add_one_mul] at hi; omega)))

private theorem isBlockUpdate_primalSolve {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    (i : ℕ) {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) (hi : (i + 1) * k ≤ n) :
    IsBlockUpdate (i * k) k b (primalSolve oracle i b hli hi) :=
  isBlockUpdate_blockLift hli (i * k) k _ _ (oracle.span_eq _)

private theorem isSVPReduced_primalSolve {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    (i : ℕ) {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) (hi : (i + 1) * k ≤ n) :
    IsSVPReduced δ (projBlock (primalSolve oracle i b hli hi) (i * k) k
      (by rw [Nat.add_one_mul] at hi; omega)) := by
  have ha : i * k + k ≤ n := by rw [Nat.add_one_mul] at hi; omega
  have hmem : ∀ j : Fin k, oracle.solve (linearIndependent_projBlock hli ha) j ∈
      Submodule.span ℤ (Set.range (projBlock b (i * k) k ha)) := fun j =>
    (oracle.span_eq _) ▸ Submodule.subset_span ⟨j, rfl⟩
  rw [primalSolve, projBlock_blockLift b (i * k) k ha _ hmem]
  exact oracle.svpReduced _

private noncomputable def primalSweepAux {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) :
    ℕ → { c : Fin n → E // LinearIndependent ℝ c ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) ∧
      slideDetPotential k c = slideDetPotential k b }
  | 0 => ⟨b, hli, rfl, rfl⟩
  | m + 1 =>
    let prev := primalSweepAux oracle b hli m
    if hm : (m + 1) * k ≤ n then
      let c := primalSolve oracle m prev.val prev.property.1 hm
      have hupd := isBlockUpdate_primalSolve oracle m prev.val prev.property.1 hm
      ⟨c, hupd.li, hupd.span_eq.trans prev.property.2.1,
        hupd.slideDetPotential_eq_of_primal.trans prev.property.2.2⟩
    else prev

private theorem primalSweepAux_primal {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) (m : ℕ) :
    ∀ i < m, 0 < k → (hi : (i + 1) * k ≤ n) →
      IsSVPReduced δ (projBlock (primalSweepAux oracle b hli m).val (i * k) k
        (by rw [Nat.add_one_mul] at hi; omega)) := by
  induction m with
  | zero => intro i hi0; omega
  | succ m ih =>
    intro i him hk hi
    dsimp only [primalSweepAux]
    by_cases hm : (m + 1) * k ≤ n
    · simp only [hm, ↓reduceDIte]
      have hupd := isBlockUpdate_primalSolve oracle m
        (primalSweepAux oracle b hli m).val (primalSweepAux oracle b hli m).property.1 hm
      rcases Nat.lt_succ_iff_lt_or_eq.1 him with hlt | rfl
      · rw [hupd.projBlock_eq_of_primal_before hlt]
        exact ih i hlt hk hi
      · exact isSVPReduced_primalSolve oracle i _ _ hi
    · simp only [hm, ↓reduceDIte]
      rcases Nat.lt_succ_iff_lt_or_eq.1 him with hlt | rfl
      · exact ih i hlt hk hi
      · exact absurd hi hm

open Classical in
private noncomputable def dualSolve {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ) (θ : ℝ)
    (i : ℕ) {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) (hi : (i + 1) * k + 1 ≤ n) :
    { c : Fin n → E // LinearIndependent ℝ c ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) } × Bool :=
  let ha : i * k + 1 + k ≤ n := by rw [Nat.add_one_mul] at hi; omega
  let hli_u : LinearIndependent ℝ (projBlock b (i * k + 1) k ha) :=
    linearIndependent_projBlock hli ha
  let hw_li := oracle.li (linearIndependent_revDualFamily hli_u)
  let c_proj := revDualFamily hw_li
  let hc_span : Submodule.span ℤ (Set.range c_proj) =
      Submodule.span ℤ (Set.range (projBlock b (i * k + 1) k ha)) := by
    have hrw := span_revDualFamily_eq_of_span_eq hw_li (linearIndependent_revDualFamily hli_u)
      (oracle.span_eq (linearIndependent_revDualFamily hli_u))
    rwa [revDualFamily_revDualFamily hli_u] at hrw
  let c := blockLift b (i * k + 1) k ha c_proj
  let hupd := isBlockUpdate_blockLift hli (i * k + 1) k ha c_proj hc_span
  if θ * ‖gramSchmidt ℝ b ⟨(i + 1) * k, by omega⟩‖ <
      ‖gramSchmidt ℝ c ⟨(i + 1) * k, by omega⟩‖ then
    (⟨c, hupd.li, hupd.span_eq⟩, true)
  else
    (⟨b, hli, rfl⟩, false)

private theorem dualSolve_spec {k : ℕ} (hk : 0 < k) {θ δ : ℝ} (hθ : 1 ≤ θ)
    (oracle : BlockSVPOracle E k δ) (i : ℕ) {n : ℕ} (b : Fin n → E)
    (hli : LinearIndependent ℝ b) (hi : (i + 1) * k + 1 ≤ n) :
    ((dualSolve oracle θ i b hli hi).2 = false →
      (dualSolve oracle θ i b hli hi).1.val = b ∧
        IsDualSVPReduced (θ * δ) (projBlock b (i * k + 1) k
          (by rw [Nat.add_one_mul] at hi; omega))) ∧
    ((dualSolve oracle θ i b hli hi).2 = true →
      slideDetPotential k (dualSolve oracle θ i b hli hi).1.val <
        θ⁻¹ * slideDetPotential k b) ∧
    slideDetPotential k (dualSolve oracle θ i b hli hi).1.val ≤ slideDetPotential k b := by
  classical
  have ha : i * k + 1 + k ≤ n := by rw [Nat.add_one_mul] at hi; omega
  let hli_u := linearIndependent_projBlock hli ha
  let hw_li := oracle.li (linearIndependent_revDualFamily hli_u)
  let c_proj := revDualFamily hw_li
  have hc_span : Submodule.span ℤ (Set.range c_proj) =
      Submodule.span ℤ (Set.range (projBlock b (i * k + 1) k ha)) := by
    have hrw := span_revDualFamily_eq_of_span_eq hw_li (linearIndependent_revDualFamily hli_u)
      (oracle.span_eq (linearIndependent_revDualFamily hli_u))
    rwa [revDualFamily_revDualFamily hli_u] at hrw
  let c := blockLift b (i * k + 1) k ha c_proj
  have hupd := isBlockUpdate_blockLift hli (i * k + 1) k ha c_proj hc_span
  have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  dsimp only [dualSolve]
  split_ifs with hlt
  · have hstep := dualSwapStep_of_gramSchmidt_lt hθ0 hi hupd hlt
    have hlt_pot := hstep.slideDetPotential_lt hk
    have hle_pot : slideDetPotential k c ≤ slideDetPotential k b :=
      hlt_pot.le.trans (mul_le_of_le_one_left (slideDetPotential_pos k hli).le
        (inv_le_one_of_one_le₀ hθ))
    exact ⟨False.elim, fun _ => hlt_pot, hle_pot⟩
  · have hc_mem :
        ∀ j : Fin k, c_proj j ∈ Submodule.span ℤ (Set.range (projBlock b (i * k + 1) k ha)) :=
      fun j => hc_span ▸ Submodule.subset_span ⟨j, rfl⟩
    have hdual_c : IsDualSVPReduced δ (projBlock c (i * k + 1) k ha) := by
      rw [show projBlock c (i * k + 1) k ha = c_proj from
        projBlock_blockLift b (i * k + 1) k ha c_proj hc_mem]
      refine ⟨linearIndependent_revDualFamily hw_li, ?_⟩
      rw [revDualFamily_revDualFamily hw_li]
      exact oracle.svpReduced _
    have hdual_b := isDualSVPReduced_of_gramSchmidt_le hθ0 hupd hdual_c (not_lt.1 hlt)
    exact ⟨fun _ => ⟨rfl, hdual_b⟩, False.elim, le_rfl⟩

private noncomputable def dualSweepAux {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ) (θ : ℝ)
    {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) :
    ℕ → { c : Fin n → E // LinearIndependent ℝ c ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) } × Bool
  | 0 => (⟨b, hli, rfl⟩, false)
  | m + 1 =>
    let prev := dualSweepAux oracle θ b hli m
    if hm : (m + 1) * k + 1 ≤ n then
      let step := dualSolve oracle θ m prev.1.val prev.1.property.1 hm
      (⟨step.1.val, step.1.property.1, step.1.property.2.trans prev.1.property.2⟩,
        prev.2 || step.2)
    else prev

private theorem dualSweepAux_spec {k : ℕ} (hk : 0 < k) {θ δ : ℝ} (hθ : 1 ≤ θ)
    (oracle : BlockSVPOracle E k δ) {n : ℕ} (b : Fin n → E)
    (hli : LinearIndependent ℝ b) (m : ℕ) :
    ((dualSweepAux oracle θ b hli m).2 = false →
      (dualSweepAux oracle θ b hli m).1.val = b ∧
        ∀ i < m, (hi : (i + 1) * k + 1 ≤ n) →
          IsDualSVPReduced (θ * δ) (projBlock b (i * k + 1) k
            (by rw [Nat.add_one_mul] at hi; omega))) ∧
    ((dualSweepAux oracle θ b hli m).2 = true →
      slideDetPotential k (dualSweepAux oracle θ b hli m).1.val <
        θ⁻¹ * slideDetPotential k b) ∧
    slideDetPotential k (dualSweepAux oracle θ b hli m).1.val ≤ slideDetPotential k b := by
  have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  induction m with
  | zero => exact ⟨fun _ => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩,
      fun h => Bool.noConfusion h, le_rfl⟩
  | succ m ih =>
    dsimp only [dualSweepAux]
    by_cases hm : (m + 1) * k + 1 ≤ n
    · simp only [hm, ↓reduceDIte]
      have hs := dualSolve_spec hk hθ oracle m _ (dualSweepAux oracle θ b hli m).1.property.1 hm
      refine ⟨fun hfalse => ?_, fun htrue => ?_, hs.2.2.trans ih.2.2⟩
      · rcases Bool.or_eq_false_iff.1 hfalse with ⟨hprev, hstep⟩
        obtain ⟨hprev_eq, hprev_all⟩ := ih.1 hprev
        obtain ⟨hstep_eq, hstep_red⟩ := hs.1 hstep
        refine ⟨hstep_eq.trans hprev_eq, fun i him hi => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 him with hlt | rfl
        · exact hprev_all i hlt hi
        · simpa [hprev_eq] using hstep_red
      · rcases Bool.or_eq_true_iff.1 htrue with hprev | hstep
        · exact hs.2.2.trans_lt (ih.2.1 hprev)
        · exact (hs.2.1 hstep).trans_le
            (mul_le_mul_of_nonneg_left ih.2.2 (inv_nonneg.2 hθ0.le))
    · simp only [hm, ↓reduceDIte]
      refine ⟨fun hfalse => ?_, ih.2.1, ih.2.2⟩
      obtain ⟨hprev_eq, hprev_all⟩ := ih.1 hfalse
      refine ⟨hprev_eq, fun i him hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 him with hlt | rfl
      · exact hprev_all i hlt hi
      · exact absurd hi hm

private noncomputable def slideInit {k : ℕ} (hk : 0 < k) {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) :
    { c : Fin n → E // LinearIndependent ℝ c ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b) ∧
      IsPrimalBlockSVPReduced k δ c } :=
  let s := primalSweepAux oracle b hli (n / k)
  ⟨s.val, s.property.1, s.property.2.1, fun i _ hi => by
    have hil : i < n / k :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self i) ((Nat.le_div_iff_mul_le hk).2 hi)
    exact primalSweepAux_primal oracle b hli (n / k) i hil hk hi⟩

private theorem slideInit_pot_eq {k : ℕ} (hk : 0 < k) {δ : ℝ} (oracle : BlockSVPOracle E k δ)
    {n : ℕ} (b : Fin n → E) (hli : LinearIndependent ℝ b) :
    slideDetPotential k (slideInit hk oracle b hli).val = slideDetPotential k b :=
  (primalSweepAux oracle b hli (n / k)).property.2.2

private noncomputable def slideRound {k : ℕ} (hk : 0 < k) (θ : ℝ) {δ : ℝ}
    (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (s : { c : Fin n → E // LinearIndependent ℝ c ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b₀) ∧
      IsPrimalBlockSVPReduced k δ c }) :
    { c : Fin n → E // LinearIndependent ℝ c ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b₀) ∧
      IsPrimalBlockSVPReduced k δ c } :=
  let sd := dualSweepAux oracle θ s.val s.property.1 (n / k)
  if sd.2 then
    let sp := slideInit hk oracle sd.1.val sd.1.property.1
    ⟨sp.val, sp.property.1, sp.property.2.1.trans (sd.1.property.2.trans s.property.2.1),
      sp.property.2.2⟩
  else s

/-- `T` rounds of Gama–Nguyen blockwise slide reduction using a `δ`-SVP rank-`k` oracle `oracle`
and slack `θ` (`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3 & §4.1). Note: `slideReduce` is
`noncomputable` over `ℝ` (with no bit-size representation or runtime accounting), uses the standard
`n = p * k` dual-swap loop with the §4.1 norm comparison `θ * ‖b*_{(i+1)k}‖ < ‖c*_{(i+1)k}‖`, and
omits the `1/3`-LLL dual-block clause. -/
noncomputable def slideReduce {k : ℕ} (hk : 0 < k) (θ : ℝ) {δ : ℝ}
    (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (T : ℕ) : Fin n → E :=
  (Nat.iterate (slideRound hk θ oracle b₀) T (slideInit hk oracle b₀ hli)).val

/-- `slideReduce` preserves `ℝ`-linear independence for any round count `T`. -/
theorem slideReduce_li {k : ℕ} (hk : 0 < k) (θ : ℝ) {δ : ℝ}
    (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (T : ℕ) :
    LinearIndependent ℝ (slideReduce hk θ oracle b₀ hli T) := by
  unfold slideReduce
  exact (Nat.iterate (slideRound hk θ oracle b₀) T (slideInit hk oracle b₀ hli)).property.1

/-- `slideReduce` preserves the generated lattice `span ℤ (range b₀)` for any round count `T`. -/
theorem slideReduce_span_eq {k : ℕ} (hk : 0 < k) (θ : ℝ) {δ : ℝ}
    (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (T : ℕ) :
    Submodule.span ℤ (Set.range (slideReduce hk θ oracle b₀ hli T)) =
      Submodule.span ℤ (Set.range b₀) := by
  unfold slideReduce
  exact (Nat.iterate (slideRound hk θ oracle b₀) T (slideInit hk oracle b₀ hli)).property.2.1

private theorem slideReduce_primal {k : ℕ} (hk : 0 < k) (θ : ℝ) {δ : ℝ}
    (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (T : ℕ) :
    IsPrimalBlockSVPReduced k δ (slideReduce hk θ oracle b₀ hli T) := by
  unfold slideReduce
  exact (Nat.iterate (slideRound hk θ oracle b₀) T (slideInit hk oracle b₀ hli)).property.2.2

private theorem dualSweepAux_snd_congr {k : ℕ} {δ : ℝ} (oracle : BlockSVPOracle E k δ) (θ : ℝ)
    {n : ℕ} {b₁ b₂ : Fin n → E} (h : b₁ = b₂) (h1 : LinearIndependent ℝ b₁)
    (h2 : LinearIndependent ℝ b₂) (m : ℕ) :
    (dualSweepAux oracle θ b₁ h1 m).2 = (dualSweepAux oracle θ b₂ h2 m).2 := by
  subst h; rfl

private theorem slideRound_val_of_false {k : ℕ} (hk : 0 < k) (θ : ℝ) {δ : ℝ}
    (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (s : { c : Fin n → E // LinearIndependent ℝ c ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b₀) ∧
      IsPrimalBlockSVPReduced k δ c })
    (hf : (dualSweepAux oracle θ s.val s.property.1 (n / k)).2 = false) :
    (slideRound hk θ oracle b₀ s).val = s.val := by
  simp [slideRound, hf]

private theorem slideRound_val_of_true {k : ℕ} (hk : 0 < k) (θ : ℝ) {δ : ℝ}
    (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (s : { c : Fin n → E // LinearIndependent ℝ c ∧
      Submodule.span ℤ (Set.range c) = Submodule.span ℤ (Set.range b₀) ∧
      IsPrimalBlockSVPReduced k δ c })
    (ht : (dualSweepAux oracle θ s.val s.property.1 (n / k)).2 = true) :
    (slideRound hk θ oracle b₀ s).val =
      (slideInit hk oracle
        (dualSweepAux oracle θ s.val s.property.1 (n / k)).1.val
        (dualSweepAux oracle θ s.val s.property.1 (n / k)).1.property.1).val := by
  simp [slideRound, ht]

private theorem slideReduce_round_dichotomy {k : ℕ} (hk : 0 < k) {θ δ : ℝ} (hθ : 1 ≤ θ)
    (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (T : ℕ) :
    (dualSweepAux oracle θ (slideReduce hk θ oracle b₀ hli T)
        (slideReduce_li hk θ oracle b₀ hli T) (n / k)).2 = false ∨
      slideDetPotential k (slideReduce hk θ oracle b₀ hli T) * θ ^ T ≤
        slideDetPotential k b₀ := by
  have hθ0 : 0 < θ := lt_of_lt_of_le zero_lt_one hθ
  induction T with
  | zero =>
    right
    rw [slideReduce, Function.iterate_zero_apply, pow_zero, mul_one]
    exact (slideInit_pot_eq hk oracle b₀ hli).le
  | succ T ih =>
    rcases ih with hfalse | hpot
    · left
      have heq : slideReduce hk θ oracle b₀ hli (T + 1) =
          slideReduce hk θ oracle b₀ hli T := by
        rw [slideReduce, Function.iterate_succ_apply']
        exact slideRound_val_of_false hk θ oracle b₀ _ hfalse
      exact (dualSweepAux_snd_congr oracle θ heq _ _ (n / k)).trans hfalse
    · by_cases hsw : (dualSweepAux oracle θ (slideReduce hk θ oracle b₀ hli T)
          (slideReduce_li hk θ oracle b₀ hli T) (n / k)).2 = true
      · right
        have hlt_dual := (dualSweepAux_spec hk hθ oracle
          (slideReduce hk θ oracle b₀ hli T) (slideReduce_li hk θ oracle b₀ hli T) (n / k)).2.1
          hsw
        have heq_pot : slideDetPotential k (slideReduce hk θ oracle b₀ hli (T + 1)) =
            slideDetPotential k
              (dualSweepAux oracle θ (slideReduce hk θ oracle b₀ hli T)
                (slideReduce_li hk θ oracle b₀ hli T) (n / k)).1.val := by
          rw [slideReduce, Function.iterate_succ_apply',
            slideRound_val_of_true hk θ oracle b₀ _ hsw, slideInit_pot_eq]; rfl
        have hmul : slideDetPotential k (slideReduce hk θ oracle b₀ hli (T + 1)) * θ ≤
            slideDetPotential k (slideReduce hk θ oracle b₀ hli T) := by
          rw [← heq_pot, inv_mul_eq_div, lt_div_iff₀ hθ0] at hlt_dual
          exact hlt_dual.le
        calc slideDetPotential k (slideReduce hk θ oracle b₀ hli (T + 1)) * θ ^ (T + 1)
            = slideDetPotential k (slideReduce hk θ oracle b₀ hli (T + 1)) * θ * θ ^ T := by
              rw [pow_succ]; ring
          _ ≤ slideDetPotential k (slideReduce hk θ oracle b₀ hli T) * θ ^ T :=
              mul_le_mul_of_nonneg_right hmul (pow_nonneg hθ0.le T)
          _ ≤ slideDetPotential k b₀ := hpot
      · left
        have hfalse : (dualSweepAux oracle θ (slideReduce hk θ oracle b₀ hli T)
            (slideReduce_li hk θ oracle b₀ hli T) (n / k)).2 = false :=
          Bool.eq_false_iff.2 hsw
        have heq : slideReduce hk θ oracle b₀ hli (T + 1) =
            slideReduce hk θ oracle b₀ hli T := by
          rw [slideReduce, Function.iterate_succ_apply']
          exact slideRound_val_of_false hk θ oracle b₀ _ hfalse
        exact (dualSweepAux_snd_congr oracle θ heq _ _ (n / k)).trans hfalse

private theorem slideReduce_isSlideReduced_of_pot_lt {k : ℕ} (hk : 0 < k) {θ δ L_pot : ℝ}
    (hθ : 1 ≤ θ) (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (T : ℕ)
    (hL_low : L_pot ≤ slideDetPotential k (slideReduce hk θ oracle b₀ hli T))
    (hT : slideDetPotential k b₀ < L_pot * θ ^ T) :
    IsSlideReduced k (θ * δ) (slideReduce hk θ oracle b₀ hli T) := by
  have hfalse : (dualSweepAux oracle θ (slideReduce hk θ oracle b₀ hli T)
      (slideReduce_li hk θ oracle b₀ hli T) (n / k)).2 = false := by
    rcases slideReduce_round_dichotomy hk hθ oracle b₀ hli T with h | hpot
    · exact h
    · exfalso
      have hθ0 : 0 ≤ θ ^ T := pow_nonneg (le_trans zero_le_one hθ) T
      have hcontra : L_pot * θ ^ T ≤ slideDetPotential k b₀ :=
        (mul_le_mul_of_nonneg_right hL_low hθ0).trans hpot
      linarith
  have hdual_all := (dualSweepAux_spec hk hθ oracle (slideReduce hk θ oracle b₀ hli T)
    (slideReduce_li hk θ oracle b₀ hli T) (n / k)).1 hfalse |>.2
  exact
    { linearIndependent := slideReduce_li hk θ oracle b₀ hli T
      primalBlocks := fun i hk0 hi => by
        have hpr := slideReduce_primal hk θ oracle b₀ hli T i hk0 hi
        have hδ1 := hpr.one_le (linearIndependent_projBlock (slideReduce_li hk θ oracle b₀ hli T) _)
        exact hpr.mono (le_mul_of_one_le_left (le_trans zero_le_one hδ1) hθ)
      dualBlocks := fun i hk0 hi => hdual_all i
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self i)
          ((Nat.le_div_iff_mul_le hk0).2 (by rw [Nat.succ_eq_add_one]; omega))) hi }

/-- **Polynomial round complexity on integral-Gram lattices**
(`[AggarwalLiNguyenStephensDavidowitz2019]`, §2.3, p. 8; §4.1, p. 15): running `slideReduce` for
`T > (k · (⌊n/k⌋(⌊n/k⌋ + 1)/2)) * log B / (2 * log θ)` rounds from an integral-Gram basis `b₀`
with `‖b₀ j‖² ≤ B` produces a `(θ * δ, k)`-slide-reduced basis of `span ℤ (range b₀)` (outer
round count only, omitting bit-size bounds and the `1/3`-LLL dual-block clause). -/
theorem slideReduce_isSlideReduced_of_integral {k : ℕ} (hk : 0 < k) {θ δ B : ℝ}
    (hθ : 1 < θ) (oracle : BlockSVPOracle E k δ) {n : ℕ} (b₀ : Fin n → E)
    (hli : LinearIndependent ℝ b₀) (hint : HasIntegralGram b₀)
    (hB : ∀ j : Fin n, ‖b₀ j‖ ^ 2 ≤ B) (T : ℕ)
    (hT : ((k * ((n / k) * (n / k + 1) / 2) : ℕ) : ℝ) * Real.log B / (2 * Real.log θ) < T) :
    IsSlideReduced k (θ * δ) (slideReduce hk θ oracle b₀ hli T) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · exact
      { linearIndependent := slideReduce_li hk θ oracle b₀ hli T
        primalBlocks := fun i hk0 hi => by
          have : 1 ≤ (i + 1) * k := Nat.mul_pos (Nat.succ_pos i) hk0
          omega
        dualBlocks := fun i _ hi => by omega }
  · have hBpos : 0 < B :=
      lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.2 (hli.ne_zero ⟨0, hn0⟩))) (hB ⟨0, hn0⟩)
    have hθ0 : 0 < θ := by linarith
    have h2log : 0 < 2 * Real.log θ := mul_pos zero_lt_two (Real.log_pos hθ)
    have hlog := (div_lt_iff₀ h2log).1 hT
    have hlog' : Real.log (B ^ (k * ((n / k) * (n / k + 1) / 2))) < Real.log (θ ^ (2 * T)) := by
      rw [Real.log_pow, Real.log_pow]
      simp only [Nat.cast_mul, Nat.cast_ofNat] at hlog ⊢
      linarith
    have hpow := (Real.log_lt_log_iff (pow_pos hBpos _) (pow_pos hθ0 _)).1 hlog'
    have hsq_lt : slideDetPotential k b₀ ^ 2 < (θ ^ T) ^ 2 := by
      calc slideDetPotential k b₀ ^ 2
          ≤ B ^ (k * ((n / k) * (n / k + 1) / 2)) := slideDetPotential_sq_le k hB
        _ < θ ^ (2 * T) := hpow
        _ = (θ ^ T) ^ 2 := by rw [mul_comm 2 T, pow_mul]
    have hpot_lt : slideDetPotential k b₀ < 1 * θ ^ T := by
      rw [one_mul]
      have habs := sq_lt_sq.1 hsq_lt
      rwa [abs_of_pos (slideDetPotential_pos k hli), abs_of_nonneg (pow_nonneg hθ0.le T)] at habs
    have hintT : HasIntegralGram (slideReduce hk θ oracle b₀ hli T) :=
      hint.of_span_le fun j =>
        (slideReduce_span_eq hk θ oracle b₀ hli T) ▸ Submodule.subset_span ⟨j, rfl⟩
    exact slideReduce_isSlideReduced_of_pot_lt hk hθ.le oracle b₀ hli T
      (one_le_slideDetPotential k (slideReduce_li hk θ oracle b₀ hli T) hintT) hpot_lt

/-- Termination of `slideReduce` on arbitrary real lattices via `minNormalizedDet`. -/
theorem slideReduce_exists_isSlideReduced {k : ℕ} (hk : 0 < k)
    {θ δ : ℝ} (hθ : 1 < θ) (oracle : BlockSVPOracle E k δ) {n : ℕ}
    (b₀ : Fin n → E) (hli : LinearIndependent ℝ b₀) :
    ∃ T : ℕ, IsSlideReduced k (θ * δ) (slideReduce hk θ oracle b₀ hli T) := by
  let L_pot := ∏ i ∈ Finset.Icc 1 (n / k),
    minNormalizedDet (Submodule.span ℤ (Set.range b₀)) ^ (i * k)
  have hL_pos : 0 < L_pot := prod_minNormalizedDet_pos k hli
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (slideDetPotential k b₀ / L_pot) hθ
  have hT' : slideDetPotential k b₀ < L_pot * θ ^ T := by
    rw [div_lt_iff₀ hL_pos, mul_comm] at hT
    exact hT
  exact ⟨T, slideReduce_isSlideReduced_of_pot_lt hk hθ.le oracle b₀ hli T
    (slideDetPotential_ge_minNormalizedDet k (slideReduce_li hk θ oracle b₀ hli T)
      (slideReduce_span_eq hk θ oracle b₀ hli T).le) hT'⟩

open Classical in
private noncomputable def exactBlockSVPAux (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (hk : 0 < k)
    {u : Fin k → E} (hli : LinearIndependent ℝ u) :
    { w : Fin k → E // LinearIndependent ℝ w ∧
      Submodule.span ℤ (Set.range w) = Submodule.span ℤ (Set.range u) ∧
      IsSVPReduced 1 w } :=
  let V := Submodule.span ℝ (Set.range u)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
  let uV : Fin k → V := fun i => ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hliV : LinearIndependent ℝ uV := hli.of_comp V.subtype
  let N := Submodule.span ℤ (Set.range u)
  let NV := Submodule.span ℤ (Set.range uV)
  let v₁ := Classical.choose (exists_shortest_vector_span hli hk)
  let hv₁ := Classical.choose_spec (exists_shortest_vector_span hli hk)
  have hv₁V_mem : v₁ ∈ V := by
    rw [show V = Submodule.span ℝ (Set.range u) from rfl, ← Submodule.span_span_of_tower ℤ ℝ]
    exact Submodule.subset_span hv₁.1
  let v₁V : V := ⟨v₁, hv₁V_mem⟩
  have hv₁V_NV : v₁V ∈ NV := by
    obtain ⟨z, hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hv₁.1
    have hsum : ∑ i : Fin k, z i • uV i = v₁V := by
      exact Subtype.ext (by simpa [uV, v₁V] using hz)
    exact hsum ▸ Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let SV := Submodule.span ℤ {v₁V}
  letI : DiscreteTopology NV := ZLattice.discreteTopology_span_int hliV
  have hNV_map : NV.map (V.subtype.restrictScalars ℤ) = N := by
    simp only [NV, N, Submodule.map_span]
    congr 1; ext x; simp [uV]
  have hSN : IsSaturated SV NV := by
    have hinf := Cslib.ForMathlib.ZLattice.inf_span_singleton_eq_of_minimum N hv₁.1 hv₁.2.1 hv₁.2.2
    refine ⟨Submodule.span_le.2 (Set.singleton_subset_iff.2 hv₁V_NV), fun x hx hxsp => ?_⟩
    have hxN : (x : E) ∈ N := hNV_map ▸ Submodule.mem_map_of_mem hx
    have hle : Submodule.span ℝ (SV : Set V) ≤ ℝ ∙ v₁V := Submodule.span_le.2 fun y hy => by
      obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 hy
      rw [← Int.cast_smul_eq_zsmul ℝ]
      exact Submodule.smul_mem _ (m : ℝ) (Submodule.mem_span_singleton_self v₁V)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (hle hxsp)
    have hxr : (x : E) ∈ (ℝ ∙ v₁).restrictScalars ℤ :=
      Submodule.mem_span_singleton.2 ⟨r, congrArg Subtype.val hr⟩
    have hmem_inf : (x : E) ∈ N ⊓ (ℝ ∙ v₁).restrictScalars ℤ := ⟨hxN, hxr⟩
    rw [hinf] at hmem_inf
    obtain ⟨m, hm⟩ := Submodule.mem_span_singleton.1 hmem_inf
    exact Submodule.mem_span_singleton.2 ⟨m, Subtype.ext hm⟩
  have h1_li : LinearIndependent ℝ (fun _ : Fin 1 => v₁V) :=
    linearIndependent_unique_iff.2 (fun h0 => hv₁.2.1 (congrArg Subtype.val h0))
  have h1_sp : Submodule.span ℤ (Set.range fun _ : Fin 1 => v₁V) = SV := by
    simp [SV, Set.range_const]
  let ext := Cslib.ForMathlib.ZLattice.exists_basis_extend_of_isSaturated
    hSN (fun _ : Fin 1 => v₁V) h1_li h1_sp
  let k₂ := Classical.choose ext
  let cV := Classical.choose (Classical.choose_spec ext)
  have hcV := Classical.choose_spec (Classical.choose_spec ext)
  have hrk : Module.finrank ℤ NV = k := by
    rw [Module.finrank_eq_card_basis (Basis.span (hliV.restrict_scalars' ℤ)), Fintype.card_fin]
  have hk_sum : 1 + k₂ = k := hcV.1.trans hrk
  let wV : Fin k → V := fun i => Fin.append (fun _ : Fin 1 => v₁V) cV (finCongr hk_sum.symm i)
  let w : Fin k → E := fun i => (wV i : E)
  have hwV_sp : Submodule.span ℤ (Set.range wV) = NV := by
    change Submodule.span ℤ (Set.range ((Fin.append (fun _ : Fin 1 => v₁V) cV) ∘
      finCongr hk_sum.symm)) = NV
    rw [Set.range_comp, (finCongr hk_sum.symm).range_eq_univ, Set.image_univ]
    exact hcV.2.2.1
  have hw_sp : Submodule.span ℤ (Set.range w) = N := by
    have hmap := congrArg (Submodule.map (V.subtype.restrictScalars ℤ)) hwV_sp
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    exact hmap.trans hNV_map
  have hw_li : LinearIndependent ℝ w :=
    (hcV.2.1.comp _ (finCongr hk_sum.symm).injective).map' V.subtype (Submodule.ker_subtype V)
  ⟨w, hw_li, hw_sp, hk, by
    have hidx : finCongr hk_sum.symm ⟨0, hk⟩ = Fin.castAdd k₂ (0 : Fin 1) := Fin.ext rfl
    rw [show w ⟨0, hk⟩ = ((Fin.append (fun _ : Fin 1 => v₁V) cV
      (finCongr hk_sum.symm ⟨0, hk⟩) : V) : E) from rfl, hidx, Fin.append_left, hw_sp, one_mul]
    exact hv₁.2.2.le⟩

/-- Every real inner product space admits a `noncomputable` exact (`1`-SVP) rank-`k` block
oracle for every `k > 0` (without bit-complexity bounds), obtained by restricting to the `k`-span
and extending a shortest nonzero vector to a `ℤ`-basis via `exists_basis_extend_of_isSaturated`. -/
noncomputable def exactBlockSVPOracle (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (hk : 0 < k) : BlockSVPOracle E k 1 where
  solve hu := (exactBlockSVPAux E hk hu).val
  span_eq hu := (exactBlockSVPAux E hk hu).property.2.1
  svpReduced hu := (exactBlockSVPAux E hk hu).property.2.2

private theorem le_rpow_of_forall_one_lt_sq {a b e : ℝ} (hb : 0 < b) (_he : 0 ≤ e)
    (h : ∀ θ : ℝ, 1 < θ → a ≤ (θ ^ 2 * b) ^ e) : a ≤ b ^ e := by
  have h_tend : Filter.Tendsto (fun θ : ℝ => (θ ^ 2 * b) ^ e)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (b ^ e)) := by
    have hbase : Filter.Tendsto (fun θ : ℝ => θ ^ 2 * b)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds b) := by
      have hcw : Filter.Tendsto (fun θ : ℝ => θ ^ 2 * b)
          (nhdsWithin 1 (Set.Ioi 1)) (nhds ((1 : ℝ) ^ 2 * b)) :=
        (((continuousAt_id (x := (1 : ℝ))).pow 2).mul_const b).continuousWithinAt
      simpa only [one_pow, one_mul] using hcw
    exact hbase.rpow_const (Or.inl hb.ne')
  exact le_of_tendsto_of_tendsto tendsto_const_nhds h_tend
    (eventually_nhdsWithin_of_forall fun θ (hθ : θ ∈ Set.Ioi (1 : ℝ)) => h θ hθ)

private theorem exists_basis_isZLattice {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ b : Fin n → EuclideanSpace ℝ (Fin n),
      LinearIndependent ℝ b ∧ Submodule.span ℤ (Set.range b) = L := by
  obtain ⟨b, hb_li, hb_sp⟩ := ZLattice.exists_basis_of_discrete L
  have hdim : Module.finrank ℝ (Submodule.span ℝ (L : Set (EuclideanSpace ℝ (Fin n)))) = n := by
    rw [IsZLattice.span_top (K := ℝ) (L := L), finrank_top, finrank_euclideanSpace_fin]
  refine ⟨fun i => b (finCongr hdim.symm i), hb_li.comp _ (finCongr hdim.symm).injective, ?_⟩
  change Submodule.span ℤ (Set.range (b ∘ finCongr hdim.symm)) = L
  rw [Set.range_comp, (finCongr hdim.symm).range_eq_univ, Set.image_univ]
  exact hb_sp

private theorem ratio_le_of_norm_zero_le {n : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : 0 < n) {b : Fin n → EuclideanSpace ℝ (Fin n)} (hli : LinearIndependent ℝ b)
    (hsp : Submodule.span ℤ (Set.range b) = L) {C : ℝ}
    (hb0 : ‖b ⟨0, hn⟩‖ ≤ C * latticeDet L ^ (((n : ℕ) : ℝ)⁻¹)) :
    ZLattice.minimum L ^ 2 /
        ZLattice.covolume L MeasureTheory.volume ^ ((2 : ℝ) / n) ≤ C ^ 2 := by
  have hmem : b ⟨0, hn⟩ ∈ L := hsp ▸ Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩
  have hmin : ZLattice.minimum L ≤ ‖b ⟨0, hn⟩‖ :=
    ZLattice.minimum_le_norm hmem (hli.ne_zero ⟨0, hn⟩)
  have hdet_pos : 0 < latticeDet L := latticeDet_pos L
  have hsq : ZLattice.minimum L ^ 2 ≤ C ^ 2 * latticeDet L ^ ((2 : ℝ) / n) := by
    have h1 := pow_le_pow_left₀ (ZLattice.minimum_nonneg L) (hmin.trans hb0) 2
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hdet_pos.le, Nat.cast_ofNat,
      inv_mul_eq_div] at h1
    exact h1
  rw [← latticeDet_eq_covolume L]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hdet_pos _)).2 hsq

/-- One-step Mordell inequality (`γ_{d + 1} ≤ γ_d^{d / (d - 1)}` for `d ≥ 2`), obtained from
`slideReduce` with `k = d` and `Fact 2.1` (`IsTwinReduced.latticeDet_rpow_bounds`). -/
private theorem mordell_inequality_succ {d : ℕ} (hd : 2 ≤ d) :
    hermiteConstant (d + 1) ≤ hermiteConstant d ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
  have hd0 : 0 < d := by omega
  have h2d : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp_nn : 0 ≤ (d : ℝ) / ((d : ℝ) - 1) :=
    div_nonneg (Nat.cast_nonneg d) (by linarith)
  refine hermiteConstant_le_of_forall (Nat.succ_pos d) fun L _ _ => ?_
  obtain ⟨b₀, hli₀, hsp₀⟩ := exists_basis_isZLattice L
  refine le_rpow_of_forall_one_lt_sq (hermiteConstant_pos hd0) hexp_nn fun θ hθ => ?_
  let oracle := exactBlockSVPOracle (EuclideanSpace ℝ (Fin (d + 1))) hd0
  obtain ⟨T, hb⟩ := slideReduce_exists_isSlideReduced hd0 hθ oracle b₀ hli₀
  have hb_sp : Submodule.span ℤ (Set.range (slideReduce hd0 θ oracle b₀ hli₀ T)) = L :=
    (slideReduce_span_eq hd0 θ oracle b₀ hli₀ T).trans hsp₀
  rw [mul_one] at hb
  have hθ0 : 0 ≤ θ := by linarith
  have hlow := ((hb.twinReduced_head hd0 le_rfl).latticeDet_rpow_bounds hd).1
  rw [projBlock_zero_self, hb_sp, show (0 : Fin (d + 1)) = ⟨0, Nat.succ_pos d⟩ from Fin.ext rfl]
    at hlow
  have hbase_pos : 0 < θ * Real.sqrt (hermiteConstant d) :=
    mul_pos (by linarith) (Real.sqrt_pos.2 (hermiteConstant_pos hd0))
  have hnorm : ‖slideReduce hd0 θ oracle b₀ hli₀ T ⟨0, Nat.succ_pos d⟩‖ ≤
      (θ * Real.sqrt (hermiteConstant d)) ^ ((d : ℝ) / ((d : ℝ) - 1)) *
        latticeDet L ^ (((d + 1 : ℕ) : ℝ)⁻¹) := by
    have hmul := mul_le_mul_of_nonneg_left hlow
      (Real.rpow_nonneg hbase_pos.le ((d : ℝ) / ((d : ℝ) - 1)))
    rw [← mul_assoc, ← Real.rpow_add hbase_pos,
      show (d : ℝ) / ((d : ℝ) - 1) + -(d : ℝ) / ((d : ℝ) - 1) = 0 by ring,
      Real.rpow_zero, one_mul] at hmul
    exact hmul
  have hC := ratio_le_of_norm_zero_le L (Nat.succ_pos d) hb.linearIndependent hb_sp hnorm
  have hsq : ((θ * Real.sqrt (hermiteConstant d)) ^ ((d : ℝ) / ((d : ℝ) - 1))) ^ 2 =
      (θ ^ 2 * hermiteConstant d) ^ ((d : ℝ) / ((d : ℝ) - 1)) := by
    rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hbase_pos.le, Nat.cast_ofNat,
      mul_comm _ 2, ← eta_rpow_two θ hθ0 hd0]
  exact hC.trans_eq hsq

/-- **Mordell's inequality** (`[AggarwalLiNguyenStephensDavidowitz2019]`, §4, p. 14; Mordell 1944):
for all `2 ≤ k ≤ n`, `γ_n ≤ γ_k^{(n - 1) / (k - 1)}`. -/
theorem mordell_inequality {k n : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n) :
    hermiteConstant n ≤ hermiteConstant k ^ (((n : ℝ) - 1) / ((k : ℝ) - 1)) := by
  have h2k : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (k : ℝ) - 1 ≠ 0 := by linarith
  induction n, hkn using Nat.le_induction with
  | base =>
    simp [div_self hk1]
  | succ m hkm ih =>
    have hm2 : 2 ≤ m := hk.trans hkm
    have h2m : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have hpow_nn : 0 ≤ (m : ℝ) / ((m : ℝ) - 1) := div_nonneg (Nat.cast_nonneg m) (by linarith)
    calc hermiteConstant (m + 1)
        ≤ hermiteConstant m ^ ((m : ℝ) / ((m : ℝ) - 1)) := mordell_inequality_succ hm2
      _ ≤ (hermiteConstant k ^ (((m : ℝ) - 1) / ((k : ℝ) - 1))) ^ ((m : ℝ) / ((m : ℝ) - 1)) :=
          Real.rpow_le_rpow (hermiteConstant_pos (by omega)).le ih hpow_nn
      _ = hermiteConstant k ^ (((((m + 1 : ℕ) : ℝ) - 1) / ((k : ℝ) - 1))) := by
          rw [← Real.rpow_mul (hermiteConstant_pos (by omega)).le]
          congr 1
          rw [Nat.cast_succ]
          field_simp [hm1, hk1]
          ring

end SlideReductionAlgorithm

/-! ### 6. Concrete non-vacuity and counterexample checks -/

section SlideReductionExamples

private lemma isSVPReduced_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {l : ℕ} (hl : 0 < l) {u : Fin l → E} (hu : Orthonormal ℝ u) :
    IsSVPReduced 1 u := by
  have hL : Submodule.span ℤ (Set.range u) ≠ ⊥ := fun h0 => hu.linearIndependent.ne_zero ⟨0, hl⟩ <|
    (Submodule.mem_bot ℤ).1 (h0 ▸ Submodule.subset_span ⟨⟨0, hl⟩, rfl⟩)
  refine ⟨hl, ?_⟩
  rw [hu.1 ⟨0, hl⟩, one_mul]
  exact (ZLattice.le_minimum_iff hL).2 fun _ hv hv0 => orthonormal_norm_ge_one hu hv hv0

private lemma isDualSVPReduced_of_orthonormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {l : ℕ} (hl : 0 < l) {u : Fin l → E} (hu : Orthonormal ℝ u) :
    IsDualSVPReduced 1 u := by
  have hli := hu.linearIndependent
  have heq : revDualFamily hli = u ∘ Fin.rev := by
    ext i
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (Submodule.sub_mem _ (revDualFamily_mem_span hli i) (Submodule.subset_span ⟨Fin.rev i, rfl⟩))
    have hc0 : ∀ t : Fin l, c t = 0 := fun t => by
      have hinner : c t = ⟪revDualFamily hli i - u (Fin.rev i), u t⟫_ℝ := by
        rw [← hc, sum_inner, Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
        · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hu.1 t, one_pow, mul_one]
        · intro s _ hst
          rw [real_inner_smul_left, hu.2 hst, mul_zero]
      rw [hinner, inner_sub_left, inner_revDualFamily hli]
      by_cases hit : Fin.rev i = t
      · subst hit; simp [hu.1 _]
      · simp [hit, hu.2 hit]
    exact sub_eq_zero.1 <| hc.symm.trans <| Finset.sum_eq_zero fun t _ => by rw [hc0 t, zero_smul]
  have hu_rev : Orthonormal ℝ (u ∘ Fin.rev) :=
    ⟨fun i => hu.1 (Fin.rev i), fun {_ _} h => hu.2 (Fin.rev_injective.ne h)⟩
  exact ⟨hli, heq ▸ isSVPReduced_of_orthonormal hl hu_rev⟩

private example :
    IsSlideReduced 2 1 (EuclideanSpace.basisFun (Fin 4) ℝ) := by
  let e := EuclideanSpace.basisFun (Fin 4) ℝ
  refine
    { linearIndependent := e.orthonormal.linearIndependent
      primalBlocks := fun i hk hi => by
        have hblk : Orthonormal ℝ (projBlock e (i * 2) 2 (by omega)) := by
          rw [projBlock_of_orthogonal e.orthonormal.2]
          exact ⟨fun j => e.orthonormal.1 _, fun {_ _} h =>
            e.orthonormal.2 (fun h' => h (Fin.ext (by simp [Fin.ext_iff] at h'; omega)))⟩
        exact isSVPReduced_of_orthonormal hk hblk
      dualBlocks := fun i hk hi => by
        have hblk : Orthonormal ℝ (projBlock e (i * 2 + 1) 2 (by omega)) := by
          rw [projBlock_of_orthogonal e.orthonormal.2]
          exact ⟨fun j => e.orthonormal.1 _, fun {_ _} h =>
            e.orthonormal.2 (fun h' => h (Fin.ext (by simp [Fin.ext_iff] at h'; omega)))⟩
        exact isDualSVPReduced_of_orthonormal hk hblk }

private example :
    let s : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i =>
      (if i = 0 then (2 : ℝ) else 1) • EuclideanSpace.basisFun (Fin 4) ℝ i
    ¬ IsSVPReduced 1 s ∧ ¬ IsSlideReduced 2 1 s := by
  intro s
  have hs0_norm : ‖s 0‖ = 2 := by
    have hnorm : ‖(EuclideanSpace.basisFun (Fin 4) ℝ) 0‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 0
    simp only [s, ↓reduceIte, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      hnorm, mul_one]
  have hs1_norm : ‖s 1‖ = 1 := by
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    have hnorm : ‖(EuclideanSpace.basisFun (Fin 4) ℝ) 1‖ = 1 :=
      (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal.1 1
    simp only [s, h10, ↓reduceIte, one_smul, hnorm]
  have hs1_ne : s 1 ≠ 0 := norm_ne_zero_iff.1 (by rw [hs1_norm]; norm_num)
  have hmin : ZLattice.minimum (Submodule.span ℤ (Set.range s)) ≤ 1 :=
    (ZLattice.minimum_le_norm (L := Submodule.span ℤ (Set.range s))
      (Submodule.subset_span ⟨(1 : Fin 4), rfl⟩) hs1_ne).trans_eq hs1_norm
  refine ⟨fun ⟨h0, hle⟩ => by
    rw [show (⟨0, h0⟩ : Fin 4) = 0 from Fin.ext rfl] at hle
    linarith, fun hslide => ?_⟩
  have hp0 := hslide.primalBlocks 0 (by decide) (by decide)
  rw [projBlock_congr_eq s (zero_mul 2) (by decide) (by decide),
    projBlock_zero s (by decide)] at hp0
  let s2 : Fin 2 → EuclideanSpace ℝ (Fin 4) := s ∘ Fin.castLE (by decide : 2 ≤ 4)
  change IsSVPReduced 1 s2 at hp0
  obtain ⟨h0', hle⟩ := hp0
  have hs0' : ‖s2 ⟨0, h0'⟩‖ = 2 := by
    have h0eq : s2 ⟨0, h0'⟩ = s 0 := congrArg s (Fin.ext rfl)
    rw [h0eq, hs0_norm]
  have hs1_mem : s 1 ∈ Submodule.span ℤ (Set.range s2) :=
    Submodule.subset_span ⟨(1 : Fin 2), congrArg s (Fin.ext rfl)⟩
  have hmin2 : ZLattice.minimum (Submodule.span ℤ (Set.range s2)) ≤ 1 :=
    (ZLattice.minimum_le_norm (L := Submodule.span ℤ (Set.range s2)) hs1_mem hs1_ne).trans_eq
      hs1_norm
  linarith

end SlideReductionExamples

end Cslib.Algorithms.LatticeReduction
