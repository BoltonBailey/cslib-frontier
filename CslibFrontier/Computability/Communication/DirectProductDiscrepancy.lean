/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.DirectProduct.ProtocolBounds
import CslibFrontier.Computability.Communication.InnerProductRank
import CslibFrontier.Computability.Communication.QuadFormSignRank
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lee–Shraibman–Špalek `γ₂` Tensor Multiplicativity and Strong Direct Product for Discrepancy

Formalizes the tensor-product multiplicativity of the factorization norm `γ₂` and its dual `γ₂*`,
the multiplicative direct product theorem for communication discrepancy, and the discrepancy-method
Strong Direct Product Theorem for public-coin randomized communication complexity
([Lee, Shraibman, and Špalek][LeeShraibmanSpalek2008]), directly over the canonical
`Cslib.Communication.HasFactorNorm`, `Cslib.Communication.gamma2Norm`,
`Cslib.Communication.discrepancy`, and `Cslib.Communication.PublicCoin` interfaces.

1. **Kronecker product submultiplicativity (`HasFactorNorm.kronecker`,
   `gamma2Norm_kronecker_le`):**
   Vector tensor products give `HasFactorNorm (B₁ * B₂) (A ⊗ₖ B)` and
   `gamma2Norm (A ⊗ₖ B) ≤ gamma2Norm A * gamma2Norm B`; Kronecker submultiplicativity in the
   `L2Operator` norm is imported from `Cslib.ForMathlib.Matrix.l2_opNorm_kronecker_le`.
2. **Dual factorization norm `γ₂*` (`gamma2Dual`) and Grothendieck–cut-norm equivalence:**
   - `gamma2Dual W := sSup {|⟨W, F⟩| | HasFactorNorm 1 F}` satisfies
     `cutNorm W ≤ gamma2Dual W ≤ 4 * Cslib.ForMathlib.Matrix.krivineConstant * cutNorm W` (via
     `Cslib.ForMathlib.Matrix.abs_sum_inner_le_four_mul_krivineConstant_cutNorm`), and for
     distribution-weighted sign matrices
     `discrepancy ν f ≤ gamma2Dual (weightedSign ν f) ≤ 4 * K_G * discrepancy ν f`.
   - Exact Gram-matrix characterization: `HasFactorNorm 1 F` holds if and only if `F` is the
     off-diagonal block of a real symmetric positive semidefinite matrix `G` on `X ⊕ Y` with
     diagonal entries at most `1` (proved via `CStarAlgebra.nonneg_iff_eq_star_mul_self`).
3. **Strong conic duality and exact tensor multiplicativity
   ([Lee, Shraibman, and Špalek][LeeShraibmanSpalek2008]):**
   - Applying `geometric_hahn_banach_closed_point` to the closed convex Minkowski difference of
     the diagonal trace simplex and the positive semidefinite cone proves the SDP dual formula for
     `γ₂*`: for every `t ≥ gamma2Dual W`, there exist nonnegative `p, q` with
     `(∑ p + ∑ q) / 2 ≤ t` and `fromBlocks (diagonal p) (-W) (-Wᵀ) (diagonal q) ≽ 0`.
   - Rescaling by `(p + ε)^{-1/2}, (q + ε)^{-1/2}` produces a real contraction `C` (`‖C‖ ≤ 1`),
     whose Kronecker product with a second contraction stays a contraction (`‖C₁ ⊗ₖ C₂‖ ≤ 1`),
     proving `gamma2Dual (W₁ ⊗ₖ W₂) = gamma2Dual W₁ * gamma2Dual W₂`.
   - Applying `geometric_hahn_banach_closed_point` to the compact convex unit ball of `γ₂` yields
     bipolar duality and **exact tensor multiplicativity**:
     - `gamma2Norm_kronecker`: `gamma2Norm (A ⊗ₖ B) = gamma2Norm A * gamma2Norm B`,
     - `gamma2Norm_tensorProdMat` and `gamma2Norm_tensorPow`: `γ₂(A^{⊗k}) = γ₂(A)^k`,
     - `gamma2Dual_tensorProdMat` and `gamma2Dual_tensorPow`: `γ₂*(W^{⊗k}) = γ₂*(W)^k`.
4. **Multiplicative Direct Product Theorem for Discrepancy
   ([Lee, Shraibman, and Špalek][LeeShraibmanSpalek2008]):**
   For the `k`-fold product distribution `pmfPow ν k` and any subset parity `xorSubsetPow f S`
   (in particular `xorPow f k`):
   - `discrepancy_xorSubsetPow_le_gamma2Dual_pow`:
     `discrepancy (pmfPow ν k) (xorSubsetPow f S) ≤ (gamma2Dual (weightedSign ν f)) ^ #S`.
   - `discrepancy_xorPow_le_mul_discrepancy_pow`:
     `discrepancy (pmfPow ν k) (xorPow f k) ≤ (4 * krivineConstant * discrepancy ν f) ^ k`.
5. **Discrepancy-Method Strong Direct Product Theorem for Public-Coin Randomized Communication
   ([Lee, Shraibman, and Špalek][LeeShraibmanSpalek2008]):**
   Expanding the exact correctness indicator `1_{a = b}` of the `k`-tuple function `tuplePow f k`
   in the Boolean Fourier basis of subset parities `Cslib.parityOn S`, bounding low-weight subsets
   `#S ≤ k / 4` via the binomial tail `(81 / 128) ^ (k / 4)` and high-weight subsets `#S > k / 4`
   via `Protocol.abs_sum_mul_signVal_le` on `p.map (Cslib.parityOn S)`, proves for every depth-`≤ c`
   public-coin protocol computing `tuplePow f k` with success probability `s` on every input
   (a discrepancy-method SDPT, non-trivial when `4 * K_G * discrepancy ν f < 1`, not a general
   randomized communication SDPT):
   - `PublicCoin.Solves.successProb_tuplePow_le_gamma2Dual`:
     `s ≤ (81 / 128) ^ (k / 4) + 2 ^ c * (gamma2Dual (weightedSign ν f)) ^ (k / 4 + 1)`.
   - `PublicCoin.Solves.successProb_tuplePow_le_discrepancy`:
     `s ≤ (81 / 128) ^ (k / 4) + 2 ^ c * (4 * K_G * discrepancy ν f) ^ (k / 4 + 1)`.
   - Explicit tight instantiations for **Inner Product `IP_n^k`** (`R_{1 - 2^{-Ω(k)}}(IP_n^k) =
     Ω(k · n)` with closed-form `n * (k / 4 + 1) ≤ 2 * c + 2 * (k / 4)`), **Hadamard functions
     `H^k`**, and **`GF(2)` quadratic forms `(quadForm Q)^k`** (`Ω(k · cutRank)`).

The conference proceedings text of [LeeShraibmanSpalek2008] was not directly consulted for
theorem-level locators; the statements below are presented as self-contained formalizations in
this library's exact models.

## Main definitions

* `Cslib.Communication.gamma2Dual`: the dual factorization norm `γ₂*(W)`.
* `Cslib.Communication.weightedSign`: the distribution-weighted sign matrix of a Boolean function.
* `Cslib.Communication.tensorProdMat`, `Cslib.Communication.tensorPow`: `k`-fold tensor products
  of matrices.
* `Cslib.Communication.pmfProd`, `Cslib.Communication.pmfPow`: independent product distributions.
* `Cslib.Communication.xorSubsetPow`, `Cslib.Communication.xorPow`,
  `Cslib.Communication.tuplePow`: subset parities, `k`-fold XOR, and `k`-fold tuple direct product
  of a two-party Boolean function.

## Main results

* `Cslib.Communication.HasFactorNorm.kronecker`, `Cslib.Communication.gamma2Norm_kronecker_le`:
  Kronecker product submultiplicativity.
* `Cslib.Communication.gamma2Dual_kronecker`, `Cslib.Communication.gamma2Norm_kronecker`,
  `Cslib.Communication.gamma2Norm_tensorPow`, `Cslib.Communication.gamma2Dual_tensorPow`: exact
  tensor-product multiplicativity of `γ₂` and `γ₂*` [LeeShraibmanSpalek2008].
* `Cslib.Communication.discrepancy_xorPow_le_gamma2Dual_pow`,
  `Cslib.Communication.discrepancy_xorPow_le_mul_discrepancy_pow`: multiplicative direct product
  theorem for discrepancy [LeeShraibmanSpalek2008].
* `Cslib.Communication.PublicCoin.Solves.successProb_tuplePow_le_gamma2Dual`,
  `Cslib.Communication.PublicCoin.Solves.successProb_tuplePow_le_discrepancy`,
  `Cslib.Communication.PublicCoin.ecomplexityFun_tuplePow_lower_bound`: discrepancy-method Strong
  Direct Product Theorem for public-coin randomized communication complexity.
* `Cslib.Communication.PublicCoin.Solves.successProb_tuplePow_dotProduct_le`,
  `Cslib.Communication.PublicCoin.ecomplexityFun_tuplePow_dotProduct_lower_bound`,
  `Cslib.Communication.PublicCoin.Solves.successProb_tuplePow_of_isHadamard_le`,
  `Cslib.Communication.PublicCoin.Solves.successProb_tuplePow_quadForm_le`: explicit `Ω(k · n)`,
  Hadamard, and quadratic-form strong direct product lower bounds.

## References

* [T. Lee, A. Shraibman, and R. Špalek, *A Direct Product Theorem for
  Discrepancy*][LeeShraibmanSpalek2008]
* [N. Linial and A. Shraibman, *Lower Bounds in Communication Complexity Based on Factorization
  Norms*][LinialShraibman2009]
* [J.-L. Krivine, *Constantes de Grothendieck et fonctions de type positif sur les
  sphères*][Krivine1979]
* [N. Alon and A. Naor, *Approximating the Cut-Norm via Grothendieck's
  Inequality*][AlonNaor2006]
-/

public section

namespace Cslib.Communication

open Finset Matrix BitString Probability
open scoped Matrix.Norms.L2Operator

/-! ### Explicit Strong Direct Product Lower Bounds (`IP_n^k`, Hadamard, `quadForm`) -/

private theorem weightedSign_uniformOfFintype {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] (f : X → Y → Bool) :
    weightedSign (PMF.uniformOfFintype (X × Y)) f =
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ • signMatrix ℝ f := by
  ext x y
  simp only [weightedSign, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  ennreal_to_real

private theorem gamma2Dual_weightedSign_uniform_le_inv_sqrt {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (f : X → Y → Bool) {D : ℝ}
    (hD : 0 < D)
    (hF : ∀ F : Matrix X Y ℝ, HasFactorNorm 1 F →
      |∑ x : X, ∑ y : Y, F x y * signMatrix ℝ f x y| ≤
        ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / Real.sqrt D) :
    gamma2Dual (weightedSign (PMF.uniformOfFintype (X × Y)) f) ≤ 1 / Real.sqrt D := by
  have hXY_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card Y : ℝ) := by positivity
  rw [weightedSign_uniformOfFintype, gamma2Dual_smul, abs_inv, abs_of_pos hXY_pos]
  have h1 : gamma2Dual (signMatrix ℝ f) ≤
      ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / Real.sqrt D := by
    refine gamma2Dual_le fun F hF1 => ?_
    have hrew : ∑ x : X, ∑ y : Y, signMatrix ℝ f x y * F x y =
        ∑ x : X, ∑ y : Y, F x y * signMatrix ℝ f x y :=
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
    exact hrew ▸ hF F hF1
  calc ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ * gamma2Dual (signMatrix ℝ f)
      ≤ ((Fintype.card X : ℝ) * (Fintype.card Y : ℝ))⁻¹ *
          (((Fintype.card X : ℝ) * (Fintype.card Y : ℝ)) / Real.sqrt D) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / Real.sqrt D := by
        field_simp [hXY_pos.ne', (Real.sqrt_pos.mpr hD).ne']

private theorem successProb_tuplePow_le_of_gamma2Dual_le_inv_sqrt {X Y : Type*}
    [Fintype X] [Fintype Y] {f : X → Y → Bool} {k c : ℕ} {s D : ℝ}
    {μ : PublicCoin (Fin k → X) (Fin k → Y) (Fin k → Bool)}
    (hsol : μ.Solves (1 - s) (fun x y out => tuplePow f k x y = out) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) (ν : PMF (X × Y))
    (hdual : gamma2Dual (weightedSign ν f) ≤ 1 / Real.sqrt D) :
    s ≤ (81 / 128 : ℝ) ^ (k / 4) + (2 : ℝ) ^ c / (Real.sqrt D) ^ (k / 4 + 1) := by
  have h1 := hsol.successProb_tuplePow_le_gamma2Dual hdepth ν
  have hpow := pow_le_pow_left₀ (gamma2Dual_nonneg _) hdual (k / 4 + 1)
  rw [_root_.one_div_pow] at hpow
  have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ c)
  rw [mul_one_div] at hmul
  linarith

/-- Exact uniform-distribution `γ₂*` bound for any Boolean function with a Hadamard sign matrix:
`gamma2Dual (weightedSign uniform f) ≤ 1 / √|X|`. -/
theorem gamma2Dual_weightedSign_uniform_of_isHadamard_le {X : Type*} [Fintype X] [DecidableEq X]
    [Nonempty X] {f : X → X → Bool} (hH : (signMatrix ℝ f).IsHadamard) :
    gamma2Dual (weightedSign (PMF.uniformOfFintype (X × X)) f) ≤
      1 / Real.sqrt (Fintype.card X : ℝ) := by
  have hX_pos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine gamma2Dual_weightedSign_uniform_le_inv_sqrt f hX_pos fun F hF => ?_
  have hspec := hF.abs_sum_mul_le_l2_opNorm (M := signMatrix ℝ f)
  have hsq : Real.sqrt (Fintype.card X : ℝ) * Real.sqrt (Fintype.card X : ℝ) =
      (Fintype.card X : ℝ) := Real.mul_self_sqrt hX_pos.le
  calc |∑ x : X, ∑ y : X, F x y * signMatrix ℝ f x y|
      ≤ 1 * Real.sqrt ((Fintype.card X : ℝ) * (Fintype.card X : ℝ)) * ‖signMatrix ℝ f‖ := hspec
    _ = (Fintype.card X : ℝ) * ‖signMatrix ℝ f‖ := by
        rw [one_mul, Real.sqrt_mul_self hX_pos.le]
    _ ≤ (Fintype.card X : ℝ) * Real.sqrt (Fintype.card X : ℝ) :=
        mul_le_mul_of_nonneg_left (l2_opNorm_le_sqrt_card_of_isHadamard hH) hX_pos.le
    _ = ((Fintype.card X : ℝ) * (Fintype.card X : ℝ)) / Real.sqrt (Fintype.card X : ℝ) := by
        field_simp [(Real.sqrt_pos.mpr hX_pos).ne']
        nlinarith

/-- Sharp constant-`1` uniform `γ₂*` bound for Inner Product mod 2 (`IP_n`):
`gamma2Dual (weightedSign uniform IP_n) ≤ 1 / √(2 ^ n)`. -/
theorem gamma2Dual_weightedSign_uniform_dotProduct_le (n : ℕ) :
    gamma2Dual (weightedSign (PMF.uniformOfFintype (BitString n × BitString n))
        (fun x y => x ⬝ᵥ y)) ≤
      1 / Real.sqrt ((2 : ℝ) ^ n) := by
  have h := gamma2Dual_weightedSign_uniform_of_isHadamard_le (X := BitString n)
    (isHadamard_signMatrix_dotProduct (ι := Fin n) ℝ)
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by
    simp
  rwa [hcard] at h

/-- **Strong Direct Product Theorem for Hadamard functions `H^k`**:
any depth-`≤ c` public-coin protocol computing `tuplePow f k` with success probability `s`
satisfies `s ≤ (81 / 128) ^ (k / 4) + 2 ^ c / (√|X|) ^ (k / 4 + 1)`. -/
theorem PublicCoin.Solves.successProb_tuplePow_of_isHadamard_le {X : Type*} [Fintype X]
    [DecidableEq X] [Nonempty X]
    {f : X → X → Bool} (hH : (signMatrix ℝ f).IsHadamard) {k c : ℕ} {s : ℝ}
    {μ : PublicCoin (Fin k → X) (Fin k → X) (Fin k → Bool)}
    (hsol : μ.Solves (1 - s) (fun x y out => tuplePow f k x y = out) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    s ≤ (81 / 128 : ℝ) ^ (k / 4) +
      (2 : ℝ) ^ c / (Real.sqrt (Fintype.card X : ℝ)) ^ (k / 4 + 1) :=
  successProb_tuplePow_le_of_gamma2Dual_le_inv_sqrt hsol hdepth
    (PMF.uniformOfFintype (X × X)) (gamma2Dual_weightedSign_uniform_of_isHadamard_le hH)

/-- **Strong Direct Product Theorem for Inner Product `IP_n^k` (success-probability form)**:
any depth-`≤ c` public-coin protocol computing `k` independent copies of `IP_n` with success
probability `s` on every input satisfies
`s ≤ (81 / 128) ^ (k / 4) + 2 ^ c / (√(2 ^ n)) ^ (k / 4 + 1)`. -/
theorem PublicCoin.Solves.successProb_tuplePow_dotProduct_le {n k c : ℕ} {s : ℝ}
    {μ : PublicCoin (Fin k → BitString n) (Fin k → BitString n) (Fin k → Bool)}
    (hsol : μ.Solves (1 - s)
      (fun x y out => tuplePow (fun a b : BitString n => a ⬝ᵥ b) k x y = out) Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    s ≤ (81 / 128 : ℝ) ^ (k / 4) +
      (2 : ℝ) ^ c / (Real.sqrt ((2 : ℝ) ^ n)) ^ (k / 4 + 1) := by
  have h := hsol.successProb_tuplePow_of_isHadamard_le (X := BitString n)
    (isHadamard_signMatrix_dotProduct (ι := Fin n) ℝ) hdepth
  have hcard : (Fintype.card (BitString n) : ℝ) = (2 : ℝ) ^ n := by simp
  rwa [hcard] at h

/-- **Explicit `Ω(k · n)` Strong Direct Product communication lower bound for `IP_n^k`**:
computing `k` independent copies of `IP_n` with exponentially small success probability
`2 * (81 / 128) ^ (k / 4)` requires depth `c` satisfying `n * (k / 4 + 1) ≤ 2 * c + 2 * (k / 4)`.
For `k ≥ 8` the error threshold `1 - 2 * (81 / 128) ^ (k / 4)` lies strictly in `(0, 1)` so the
hypothesis is satisfiable, and for `n ≥ 3` the conclusion yields the non-trivial `Ω(k · n)` bound
`2 * c ≥ (n - 2) * (k / 4) + n`. -/
theorem PublicCoin.ecomplexityFun_tuplePow_dotProduct_lower_bound {n k c : ℕ}
    (hc : PublicCoin.ecomplexityFun (1 - 2 * (81 / 128 : ℝ) ^ (k / 4))
      (tuplePow (fun a b : BitString n => a ⬝ᵥ b) k) ≤ c) :
    n * (k / 4 + 1) ≤ 2 * c + 2 * (k / 4) := by
  obtain ⟨μ, hsol, hdepth⟩ := PublicCoin.ecomplexity_le_iff.mp hc
  have h := hsol.successProb_tuplePow_dotProduct_le hdepth
  have h1 : (81 / 128 : ℝ) ^ (k / 4) ≤
      (2 : ℝ) ^ c / (Real.sqrt ((2 : ℝ) ^ n)) ^ (k / 4 + 1) := by linarith
  have hhalf : (1 / 2 : ℝ) ^ (k / 4) ≤ (81 / 128 : ℝ) ^ (k / 4) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 := hhalf.trans h1
  have hden_pos : (0 : ℝ) < (Real.sqrt ((2 : ℝ) ^ n)) ^ (k / 4 + 1) := by positivity
  rw [le_div_iff₀ hden_pos] at h2
  have hsq := pow_le_pow_left₀ (by positivity) h2 2
  have hsq_half : ((1 / 2 : ℝ) ^ (k / 4)) ^ 2 = ((2 : ℝ) ^ (2 * (k / 4)))⁻¹ := by
    rw [one_div, ← pow_mul, mul_comm (k / 4) 2, inv_pow]
  have hsq_rt : (Real.sqrt ((2 : ℝ) ^ n) ^ (k / 4 + 1)) ^ 2 = (2 : ℝ) ^ (n * (k / 4 + 1)) := by
    rw [← pow_mul, mul_comm (k / 4 + 1) 2, pow_mul, Real.sq_sqrt (by positivity), ← pow_mul]
  have hsq_rhs : ((2 : ℝ) ^ c) ^ 2 = (2 : ℝ) ^ (2 * c) := by
    rw [← pow_mul, mul_comm c 2]
  rw [mul_pow, hsq_half, hsq_rt, hsq_rhs, inv_mul_le_iff₀ (by positivity), ← pow_add] at hsq
  have hnat : (2 : ℝ) ^ (n * (k / 4 + 1)) ≤ (2 : ℝ) ^ (2 * c + 2 * (k / 4)) := by
    simpa [add_comm] using hsq
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hnat

open scoped Classical in
/-- **Strong Direct Product Theorem for `GF(2)` quadratic forms `(BitString.quadForm Q)^k`**:
across any cut `(X, Xᶜ)`, any depth-`≤ c` public-coin protocol computing `k` independent copies
of `BitString.quadForm Q` with success probability `s` satisfies
`s ≤ (81 / 128) ^ (k / 4) + 2 ^ c / (√(2 ^ (Q + Qᵀ).cutRank X)) ^ (k / 4 + 1)`. -/
theorem PublicCoin.Solves.successProb_tuplePow_quadForm_le {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι (ZMod 2)) (X : Set ι) {k c : ℕ} {s : ℝ}
    {μ : PublicCoin (Fin k → (↥X → Bool)) (Fin k → (↥Xᶜ → Bool)) (Fin k → Bool)}
    (hsol : μ.Solves (1 - s)
      (fun x y out => tuplePow (fun (a : ↥X → Bool) (b : ↥Xᶜ → Bool) =>
        BitString.quadForm Q
          ((Equiv.piEquivPiSubtypeProd (fun i => i ∈ X) fun _ => Bool).symm (a, b))) k x y = out)
      Set.univ Set.univ)
    (hdepth : μ.depth ≤ c) :
    s ≤ (81 / 128 : ℝ) ^ (k / 4) +
      (2 : ℝ) ^ c / (Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X)) ^ (k / 4 + 1) := by
  let fQ : (↥X → Bool) → (↥Xᶜ → Bool) → Bool := fun a b =>
    BitString.quadForm Q
      ((Equiv.piEquivPiSubtypeProd (fun i => i ∈ X) fun _ => Bool).symm (a, b))
  let ν := PMF.uniformOfFintype ((↥X → Bool) × (↥Xᶜ → Bool))
  have hcard : (Fintype.card (↥X → Bool) : ℝ) * (Fintype.card (↥Xᶜ → Bool) : ℝ) =
      (2 : ℝ) ^ Fintype.card ι := by
    have h1 : Fintype.card ((↥X → Bool) × (↥Xᶜ → Bool)) = 2 ^ Fintype.card ι :=
      (Fintype.card_congr
        (Equiv.piEquivPiSubtypeProd (fun i => i ∈ X) fun _ => Bool).symm).trans
        (by rw [Fintype.card_fun, Fintype.card_bool])
    rw [Fintype.card_prod] at h1
    exact_mod_cast h1
  have hdual_le : gamma2Dual (weightedSign ν fQ) ≤
      1 / Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) := by
    refine gamma2Dual_weightedSign_uniform_le_inv_sqrt fQ (by positivity) fun F hF => ?_
    have hspec := hF.abs_sum_mul_le_of_bilinear (M := signMatrix ℝ fQ)
      (Real.sqrt_nonneg _) (abs_sum_mul_signMatrix_quadForm_le Q X)
    rw [hcard, one_mul, Real.sqrt_div (by positivity)] at hspec
    calc |∑ a, ∑ b, F a b * signMatrix ℝ fQ a b|
        ≤ Real.sqrt ((2 : ℝ) ^ Fintype.card ι) *
            (Real.sqrt ((2 : ℝ) ^ Fintype.card ι) / Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X)) :=
          hspec
      _ = ((Fintype.card (↥X → Bool) : ℝ) * (Fintype.card (↥Xᶜ → Bool) : ℝ)) /
            Real.sqrt ((2 : ℝ) ^ (Q + Qᵀ).cutRank X) := by
          rw [hcard, mul_div_assoc', Real.mul_self_sqrt (by positivity)]
  exact successProb_tuplePow_le_of_gamma2Dual_le_inv_sqrt hsol hdepth ν hdual_le

end Cslib.Communication
