/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Bernoulli
public import CslibFrontier.Foundations.Data.BitString.Support.Equiv
public import CslibFrontier.Foundations.Probability.FinDist
public import CslibFrontier.Probability.MinEntropy
import CslibFrontier.Foundations.Probability.BinaryEntropy

/-!
# Sequential Maximal Uniform Coupling for High Min-Entropy Distributions

General discrete-probability building blocks implementing Marton's sequential maximal coupling of
a finite distribution on the Boolean cube `Fin m → Bool` with the uniform distribution `U_m`
(Part of #20320, motivated by the sequential coupling and hybrid collision-probability bounds in
Section 3, pp. 5–6, and Section 4, p. 7 of [DahiyaGoosHarmsHatamiHatamiLovettYuan2026], which
attributes the coupling construction to [Marton1986]).

At each coordinate, `bitCoupling` couples `Ber(p)` and `Ber(1/2)` maximally with disagreement
probability `|2 p - 1| / 2`, and the recursion continues on the conditional tail distribution
`condTail μ (x 0)` (falling back to the uniform law on zero-mass branches). Unconditional
algebraic marginal and normalization identities are stated for any weight function
`μ : (Fin m → Bool) → ℝ`, while distribution-level objects (`uniformCouplingDist`, `hybridLawDist`,
`condProbDist`) and probability inequalities are formulated over `Cslib.Probability.FinDist ℝ _`
and canonical `Cslib.Probability.PMF.{entropy, minEntropy, collisionProbability}` via
`FinDist.toPMF`, reusing `Cslib.BitString.supportEquiv`, `Finset.piecewise`,
`Equiv.piEquivPiSubtypeProd`, and `CslibFrontier.Foundations.Probability.BinaryEntropy`.

## Main definitions

* `Cslib.Probability.UniformCoupling.bitCoupling`: explicit 4-point maximal coupling of `Ber(p)`
  and `Ber(1/2)`.
* `Cslib.Probability.UniformCoupling.headMarginal`, `Cslib.Probability.UniformCoupling.condTail`,
  `Cslib.Probability.UniformCoupling.condTailDist`: first-bit marginal and conditional tail
  distribution on `Fin m → Bool`.
* `Cslib.Probability.UniformCoupling.uniformCoupling`,
  `Cslib.Probability.UniformCoupling.uniformCouplingDist`: sequential maximal coupling of a
  distribution on `Fin m → Bool` with the uniform distribution.
* `Cslib.Probability.UniformCoupling.restrict`,
  `Cslib.Probability.UniformCoupling.restrictCompl`: coordinate restriction to `I` and `Iᶜ`.
* `Cslib.Probability.UniformCoupling.expectedHammingDist`: expected Hamming distance under
  `uniformCoupling`.
* `Cslib.Probability.UniformCoupling.hybridLaw`,
  `Cslib.Probability.UniformCoupling.hybridLawDist`,
  `Cslib.Probability.UniformCoupling.condProb`,
  `Cslib.Probability.UniformCoupling.condProbDist`: induced spliced law of `I.piecewise U X` and
  conditional distribution `Pr[X_{Iᶜ} = y | U_I = u]`.

## Main results

* `Cslib.Probability.UniformCoupling.uniformCoupling_nonneg`,
  `Cslib.Probability.UniformCoupling.sum_uniformCoupling_right`,
  `Cslib.Probability.UniformCoupling.sum_uniformCoupling_left`,
  `Cslib.Probability.UniformCoupling.sum_uniformCoupling`,
  `Cslib.Probability.UniformCoupling.map_fst_uniformCouplingDist`,
  `Cslib.Probability.UniformCoupling.map_snd_uniformCouplingDist`: coupling marginal and
  normalization identities.
* `Cslib.Probability.UniformCoupling.expectedHammingDist_le_sqrt`: expected Hamming distance bound
  `E[dist(X, U)] ≤ √(m * D)` whenever `m - PMF.minEntropy μ.toPMF ≤ D`.
* `Cslib.Probability.UniformCoupling.collisionProb_hybridLaw_le_of_mass_le`,
  `Cslib.Probability.UniformCoupling.collisionProb_hybridLaw_le`: collision-probability bounds
  for `PMF.collisionProbability (hybridLawDist μ I).toPMF` in terms of a pointwise mass bound and
  `2 ^ (-PMF.minEntropy μ.toPMF)`.
* `Cslib.Probability.UniformCoupling.prob_condProb_gt_le`: conditional tail bound
  `Pr[condProb μ.pmf I U_I X_{Iᶜ} > 2 ^ (-(m - |I|) + D + s)] ≤ 2 ^ (-s)`.
* `Cslib.Probability.UniformCoupling.bernoulliAverage_expectedHammingDist_restrict`,
  `Cslib.Probability.UniformCoupling.bernoulliAverage_expectedHammingDist_restrict_le`: expected
  Hamming distance over a random `Ber(ρ)^m` coordinate subset.

## References

* [Y. Dahiya, M. Göös, N. Harms, H. Hatami, P. Hatami, S. Lovett, and W. Yuan, *Communication
  Complexity of Disambiguations of Gap Hamming Distance*, Section 3 (pp. 5–6) and Section 4 (p. 7)
  ][DahiyaGoosHarmsHatamiHatamiLovettYuan2026]
* [K. Marton, *A Simple Proof of the Blowing-Up Lemma*][Marton1986]
-/

public section

namespace Cslib.Probability.UniformCoupling

open Finset Cslib.BitString Cslib.Probability
open scoped BigOperators

/-! ### Bit-level maximal coupling of `Ber(p)` and `Ber(1/2)` -/

/-- Explicit 4-point maximal coupling of `Ber(p)` (first bit) and `Ber(1/2)` (second bit). -/
@[expose] noncomputable def bitCoupling (p : ℝ) : Bool → Bool → ℝ
  | true, true => min p (1 / 2)
  | true, false => max (p - 1 / 2) 0
  | false, true => max (1 / 2 - p) 0
  | false, false => min (1 - p) (1 / 2)

/-- Simplification of `bitCoupling p true true`. -/
@[simp]
theorem bitCoupling_true_true (p : ℝ) : bitCoupling p true true = min p (1 / 2) := rfl

/-- Simplification of `bitCoupling p true false`. -/
@[simp]
theorem bitCoupling_true_false (p : ℝ) : bitCoupling p true false = max (p - 1 / 2) 0 := rfl

/-- Simplification of `bitCoupling p false true`. -/
@[simp]
theorem bitCoupling_false_true (p : ℝ) : bitCoupling p false true = max (1 / 2 - p) 0 := rfl

/-- Simplification of `bitCoupling p false false`. -/
@[simp]
theorem bitCoupling_false_false (p : ℝ) : bitCoupling p false false = min (1 - p) (1 / 2) := rfl

/-- Every entry of `bitCoupling p` is nonnegative when `p ∈ [0, 1]`. -/
theorem bitCoupling_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a b : Bool) :
    0 ≤ bitCoupling p a b := by
  cases a <;> cases b <;> simp only [bitCoupling]
  · exact le_min (by linarith) (by norm_num)
  · exact le_max_right _ _
  · exact le_max_right _ _
  · exact le_min hp0 (by norm_num)

/-- Summing `bitCoupling p a b` over the second bit recovers the `Ber(p)` marginal. -/
theorem sum_bitCoupling_right (p : ℝ) (a : Bool) :
    ∑ b : Bool, bitCoupling p a b = if a then p else 1 - p := by
  rw [Fintype.sum_bool]
  cases a <;> simp only [bitCoupling, Bool.false_eq_true, ite_false, ite_true]
  · rcases le_total p (1 / 2) with h | h
    · rw [max_eq_left (by linarith), min_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
  · rcases le_total p (1 / 2) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_left (by linarith)]
      ring

/-- Summing `bitCoupling p a b` over the first bit recovers the uniform `Ber(1/2)` marginal. -/
theorem sum_bitCoupling_left (p : ℝ) (b : Bool) :
    ∑ a : Bool, bitCoupling p a b = 1 / 2 := by
  rw [Fintype.sum_bool]
  cases b <;> simp only [bitCoupling]
  · rcases le_total p (1 / 2) with h | h
    · rw [max_eq_right (by linarith), min_eq_right (by linarith)]
      ring
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      ring
  · rcases le_total p (1 / 2) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right h, max_eq_right (by linarith)]
      ring

/-- Disagreement probability under `bitCoupling p` equals `|2 p - 1| / 2`. -/
theorem bitCoupling_disagree (p : ℝ) :
    bitCoupling p true false + bitCoupling p false true = |2 * p - 1| / 2 := by
  simp only [bitCoupling]
  rcases le_total p (1 / 2) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    ring

/-! ### Coordinate restriction helpers -/

/-- Restrict a bit string on `Fin m` to the coordinates in `I`. -/
@[expose] def restrict {m : ℕ} (I : Finset (Fin m)) (x : Fin m → Bool) :
    {i : Fin m // i ∈ I} → Bool :=
  fun i => x i.val

/-- Restrict a bit string on `Fin m` to the coordinates outside `I`. -/
@[expose] def restrictCompl {m : ℕ} (I : Finset (Fin m)) (x : Fin m → Bool) :
    {i : Fin m // i ∉ I} → Bool :=
  fun i => x i.val

/-- Coordinate evaluation of `restrict`. -/
@[scoped grind =]
theorem restrict_apply {m : ℕ} (I : Finset (Fin m)) (x : Fin m → Bool) (i : {i : Fin m // i ∈ I}) :
    restrict I x i = x i.val := rfl

/-- Coordinate evaluation of `restrictCompl`. -/
@[scoped grind =]
theorem restrictCompl_apply {m : ℕ} (I : Finset (Fin m)) (x : Fin m → Bool)
    (i : {i : Fin m // i ∉ I}) :
    restrictCompl I x i = x i.val := rfl

/-- Shift a coordinate subset of `Fin (m + 1)` to the tail coordinates `Fin m`. -/
private def tailFinset {m : ℕ} (I : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun j => j.succ ∈ I

/-- Membership characterization for `tailFinset`. -/
private theorem mem_tailFinset {m : ℕ} (I : Finset (Fin (m + 1))) (j : Fin m) :
    j ∈ tailFinset I ↔ j.succ ∈ I := by
  simp only [tailFinset, mem_filter, mem_univ, true_and]

/-- `Finset.piecewise` decomposes cleanly under `Fin.cons`. -/
private theorem piecewise_cons {m : ℕ} (I : Finset (Fin (m + 1))) (b a : Bool)
    (u' x' : Fin m → Bool) :
    I.piecewise (Fin.cons b u' : Fin (m + 1) → Bool) (Fin.cons a x') =
      Fin.cons (if (0 : Fin (m + 1)) ∈ I then b else a) ((tailFinset I).piecewise u' x') := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [Finset.piecewise, Fin.cons_zero]
  · intro j
    simp only [Finset.piecewise, Fin.cons_succ, mem_tailFinset]

/-- Gluing `restrict I u` and `restrictCompl I x` via `Equiv.piEquivPiSubtypeProd` equals
`I.piecewise u x`. -/
private theorem piSubtypeProd_symm_restrict {m : ℕ} (I : Finset (Fin m)) (u x : Fin m → Bool) :
    (Equiv.piEquivPiSubtypeProd (· ∈ I) fun _ => Bool).symm (restrict I u, restrictCompl I x) =
      I.piecewise u x := by
  funext i
  by_cases hi : i ∈ I
  · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, restrict, Finset.piecewise, hi, dite_true,
      ite_true]
  · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, restrictCompl, Finset.piecewise, hi,
      dite_false, ite_false]

/-- Sum over `Fin (m + 1) → Bool` by splitting into head bit and tail string. -/
private theorem sum_fin_cons {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    ∑ x : Fin (m + 1) → Bool, f x = ∑ a : Bool, ∑ x' : Fin m → Bool, f (Fin.cons a x') := by
  rw [← Fintype.sum_prod_type (f := fun p : Bool × (Fin m → Bool) => f (Fin.cons p.1 p.2))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)) _ _ fun _ => rfl).symm

/-- Equality of `Fin.cons` bit strings splits into equality of head and tail. -/
private theorem cons_eq_cons_iff {m : ℕ} (a b : Bool) (x y : Fin m → Bool) :
    (Fin.cons a x : Fin (m + 1) → Bool) = Fin.cons b y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    refine ⟨?_, funext fun j => ?_⟩
    · simpa only [Fin.cons_zero] using congrFun h 0
    · simpa only [Fin.cons_succ] using congrFun h j.succ
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ### Head marginal, conditional tail, and sequential maximal coupling -/

/-- Marginal probability `Pr_{X ∼ μ}[X_0 = a]` of the first coordinate. -/
@[expose] noncomputable def headMarginal {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ) (a : Bool) : ℝ :=
  ∑ x' : Fin m → Bool, μ (Fin.cons a x')

/-- Conditional distribution of `Fin.tail X` given `X_0 = a`, falling back to the uniform law
`2⁻¹ ^ m` when `headMarginal μ a = 0` so every branch is unconditionally a probability law. -/
@[expose] noncomputable def condTail {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ) (a : Bool) :
    (Fin m → Bool) → ℝ :=
  if headMarginal μ a = 0 then fun _ => (2 : ℝ)⁻¹ ^ m
  else fun x' => μ (Fin.cons a x') / headMarginal μ a

/-- **Sequential maximal uniform coupling** on `Fin m → Bool` [Marton1986].
Given `μ : (Fin m → Bool) → ℝ`, inductively couples `X_0` with a uniform bit `U_0` via
`bitCoupling (headMarginal μ true)` and recurses on the conditional tail distribution
`condTail μ (x 0)`. -/
@[expose] noncomputable def uniformCoupling :
    ∀ {m : ℕ}, ((Fin m → Bool) → ℝ) → (Fin m → Bool) × (Fin m → Bool) → ℝ
  | 0, _, _ => 1
  | _ + 1, μ, (x, u) =>
    bitCoupling (headMarginal μ true) (x 0) (u 0) *
      uniformCoupling (condTail μ (x 0)) (Fin.tail x, Fin.tail u)

/-- Base case of `uniformCoupling` at `m = 0`. -/
@[simp, scoped grind =]
theorem uniformCoupling_zero (μ : (Fin 0 → Bool) → ℝ)
    (p : (Fin 0 → Bool) × (Fin 0 → Bool)) :
    uniformCoupling μ p = 1 := rfl

/-- Recursive step of `uniformCoupling` at `m + 1`. -/
@[simp, scoped grind =]
theorem uniformCoupling_succ {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ)
    (x u : Fin (m + 1) → Bool) :
    uniformCoupling μ (x, u) =
      bitCoupling (headMarginal μ true) (x 0) (u 0) *
        uniformCoupling (condTail μ (x 0)) (Fin.tail x, Fin.tail u) := rfl

/-- The head marginals sum to the total mass of `μ`. -/
theorem headMarginal_true_add_false {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ) :
    headMarginal μ true + headMarginal μ false = ∑ x : Fin (m + 1) → Bool, μ x := by
  unfold headMarginal
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool]
  simp only [Fin.consEquiv_apply]

/-- For a nonnegative weight function `μ`, every head marginal is nonnegative. -/
theorem headMarginal_nonneg {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ} (hμ₀ : ∀ x, 0 ≤ μ x)
    (a : Bool) : 0 ≤ headMarginal μ a :=
  Finset.sum_nonneg fun x' _ => hμ₀ (Fin.cons a x')

/-- For a unit-mass weight function `μ`, `headMarginal μ false = 1 - headMarginal μ true`. -/
theorem headMarginal_false_eq_one_sub {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₁ : ∑ x, μ x = 1) :
    headMarginal μ false = 1 - headMarginal μ true := by
  linarith [headMarginal_true_add_false μ]

/-- For a probability distribution `μ`, every head marginal is at most `1`. -/
theorem headMarginal_le_one {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (hμ₁ : ∑ x, μ x = 1) (a : Bool) :
    headMarginal μ a ≤ 1 := by
  have hsum := headMarginal_true_add_false μ
  have ht := headMarginal_nonneg hμ₀ true
  have hf := headMarginal_nonneg hμ₀ false
  cases a <;> linarith

/-- Every branch of `condTail μ a` is nonnegative. -/
theorem condTail_nonneg {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ} (hμ₀ : ∀ x, 0 ≤ μ x)
    (a : Bool) (x' : Fin m → Bool) :
    0 ≤ condTail μ a x' := by
  unfold condTail
  split_ifs with h
  · positivity
  · exact div_nonneg (hμ₀ (Fin.cons a x')) (headMarginal_nonneg hμ₀ a)

/-- Every branch of `condTail μ a` sums to `1`. -/
theorem sum_condTail {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ) (a : Bool) :
    ∑ x' : Fin m → Bool, condTail μ a x' = 1 := by
  unfold condTail
  split_ifs with h
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow, mul_inv_cancel₀ (by positivity)]
  · rw [← Finset.sum_div]
    exact div_self h

/-- Conditional tail distribution wrapped as a `FinDist ℝ (Fin m → Bool)`. -/
@[expose] noncomputable def condTailDist {m : ℕ} (μ : FinDist ℝ (Fin (m + 1) → Bool))
    (a : Bool) : FinDist ℝ (Fin m → Bool) where
  pmf := condTail μ.pmf a
  nonneg := condTail_nonneg μ.nonneg a
  sum_eq_one := sum_condTail μ.pmf a

/-- Pointwise mass of `condTailDist μ a`. -/
@[simp, scoped grind =]
theorem condTailDist_pmf {m : ℕ} (μ : FinDist ℝ (Fin (m + 1) → Bool)) (a : Bool)
    (x' : Fin m → Bool) :
    (condTailDist μ a).pmf x' = condTail μ.pmf a x' := rfl

/-- First-bit marginal distribution wrapped as a `FinDist ℝ Bool`. -/
private noncomputable def headDist {m : ℕ} (μ : FinDist ℝ (Fin (m + 1) → Bool)) :
    FinDist ℝ Bool where
  pmf := headMarginal μ.pmf
  nonneg := headMarginal_nonneg μ.nonneg
  sum_eq_one := by
    rw [Fintype.sum_bool, headMarginal_true_add_false, μ.sum_eq_one]

/-- If `headMarginal μ a = 0` and `μ ≥ 0`, then `μ (Fin.cons a x') = 0` for all `x'`. -/
private theorem eq_zero_of_headMarginal_eq_zero {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) {a : Bool} (ha : headMarginal μ a = 0) (x' : Fin m → Bool) :
    μ (Fin.cons a x') = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hμ₀ (Fin.cons a y)).mp ha x' (Finset.mem_univ x')

/-- Summing `bitCoupling (headMarginal μ true) a b` over `b` recovers `headMarginal μ a`. -/
private theorem sum_bitCoupling_right_headMarginal {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₁ : ∑ x, μ x = 1) (a : Bool) :
    ∑ b : Bool, bitCoupling (headMarginal μ true) a b = headMarginal μ a := by
  rw [sum_bitCoupling_right]
  cases a
  · simp only [Bool.false_eq_true, ite_false, headMarginal_false_eq_one_sub hμ₁]
  · simp only [ite_true]

/-- Fundamental product identity `headMarginal μ a * condTail μ a x' = μ (Fin.cons a x')`. -/
theorem headMarginal_mul_condTail {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₀ : ∀ x, 0 ≤ μ x) (a : Bool) (x' : Fin m → Bool) :
    headMarginal μ a * condTail μ a x' = μ (Fin.cons a x') := by
  unfold condTail
  split_ifs with h
  · rw [h, zero_mul, eq_zero_of_headMarginal_eq_zero hμ₀ h x']
  · exact mul_div_cancel₀ _ h

/-- Every probability mass of `uniformCoupling μ` is nonnegative. -/
theorem uniformCoupling_nonneg : ∀ {m : ℕ} {μ : (Fin m → Bool) → ℝ},
    (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) → ∀ p, 0 ≤ uniformCoupling μ p
  | 0, _, _, _, _ => zero_le_one
  | _ + 1, μ, hμ₀, hμ₁, (x, _) =>
    mul_nonneg
      (bitCoupling_nonneg (headMarginal_nonneg hμ₀ true) (headMarginal_le_one hμ₀ hμ₁ true) _ _)
      (uniformCoupling_nonneg (condTail_nonneg hμ₀ (x 0)) (sum_condTail μ (x 0)) _)

/-- Left marginal of `uniformCoupling μ` equals `μ`. -/
theorem sum_uniformCoupling_right : ∀ {m : ℕ} {μ : (Fin m → Bool) → ℝ},
    (∀ x, 0 ≤ μ x) → (∑ x, μ x = 1) → ∀ x, ∑ u, uniformCoupling μ (x, u) = μ x
  | 0, μ, _, hμ₁, x => by
    have huniq : ∑ y : Fin 0 → Bool, μ y = μ x := by
      rw [Fintype.sum_unique]
      exact congrArg μ (Subsingleton.elim _ x)
    rw [Fintype.sum_unique, uniformCoupling_zero, ← huniq, hμ₁]
  | m + 1, μ, hμ₀, hμ₁, x => by
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, uniformCoupling_succ, Fin.cons_zero, Fin.tail_cons,
      ← Finset.mul_sum]
    have ih := sum_uniformCoupling_right (condTail_nonneg hμ₀ (x 0)) (sum_condTail μ (x 0))
      (Fin.tail x)
    simp only [ih, ← Finset.sum_mul, sum_bitCoupling_right_headMarginal hμ₁]
    rw [headMarginal_mul_condTail hμ₀ (x 0) (Fin.tail x), Fin.cons_self_tail]

/-- Right marginal of `uniformCoupling μ` is unconditionally the uniform distribution `2⁻¹ ^ m`. -/
theorem sum_uniformCoupling_left : ∀ {m : ℕ} (μ : (Fin m → Bool) → ℝ) (u : Fin m → Bool),
    ∑ x, uniformCoupling μ (x, u) = (2 : ℝ)⁻¹ ^ m
  | 0, _, _ => by
    rw [Fintype.sum_unique, uniformCoupling_zero, pow_zero]
  | m + 1, μ, u => by
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, uniformCoupling_succ, Fin.cons_zero, Fin.tail_cons,
      ← Finset.mul_sum]
    simp only [sum_uniformCoupling_left, ← Finset.sum_mul, sum_bitCoupling_left, one_div,
      pow_succ']

/-- Total mass of `uniformCoupling μ` unconditionally equals `1`. -/
theorem sum_uniformCoupling {m : ℕ} (μ : (Fin m → Bool) → ℝ) :
    ∑ p : (Fin m → Bool) × (Fin m → Bool), uniformCoupling μ p = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [sum_uniformCoupling_left, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
  exact mul_inv_cancel₀ (pow_ne_zero m (by norm_num : (2 : ℝ) ≠ 0))

/-- Sequential maximal uniform coupling of `μ : FinDist ℝ (Fin m → Bool)` packaged as a
`FinDist ℝ ((Fin m → Bool) × (Fin m → Bool))`. -/
@[expose] noncomputable def uniformCouplingDist {m : ℕ} (μ : FinDist ℝ (Fin m → Bool)) :
    FinDist ℝ ((Fin m → Bool) × (Fin m → Bool)) where
  pmf := uniformCoupling μ.pmf
  nonneg := uniformCoupling_nonneg μ.nonneg μ.sum_eq_one
  sum_eq_one := sum_uniformCoupling μ.pmf

/-- Pointwise mass of `uniformCouplingDist μ`. -/
@[simp, scoped grind =]
theorem uniformCouplingDist_pmf {m : ℕ} (μ : FinDist ℝ (Fin m → Bool))
    (p : (Fin m → Bool) × (Fin m → Bool)) :
    (uniformCouplingDist μ).pmf p = uniformCoupling μ.pmf p := rfl

/-- Pushing `uniformCouplingDist μ` forward along `Prod.fst` recovers `μ`. -/
theorem map_fst_uniformCouplingDist {m : ℕ} (μ : FinDist ℝ (Fin m → Bool)) :
    (uniformCouplingDist μ).map Prod.fst = μ := by
  ext x
  rw [FinDist.map_pmf, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [uniformCouplingDist_pmf]
  have hrow (y : Fin m → Bool) :
      ∑ u : Fin m → Bool, (if y = x then uniformCoupling μ.pmf (y, u) else 0) =
        if y = x then μ.pmf x else 0 := by
    split_ifs with h
    · subst h
      exact sum_uniformCoupling_right μ.nonneg μ.sum_eq_one y
    · exact Finset.sum_const_zero
  simp_rw [hrow]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Pushing `uniformCouplingDist μ` forward along `Prod.snd` yields the uniform distribution. -/
theorem map_snd_uniformCouplingDist {m : ℕ} (μ : FinDist ℝ (Fin m → Bool)) :
    (uniformCouplingDist μ).map Prod.snd = FinDist.uniform ℝ (Fin m → Bool) := by
  ext u
  rw [FinDist.map_pmf, Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [uniformCouplingDist_pmf, FinDist.uniform_pmf, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow]
  have hcol (v : Fin m → Bool) :
      ∑ x : Fin m → Bool, (if v = u then uniformCoupling μ.pmf (x, v) else 0) =
        if v = u then (2 : ℝ)⁻¹ ^ m else 0 := by
    split_ifs with h
    · exact sum_uniformCoupling_left μ.pmf v
    · exact Finset.sum_const_zero
  simp_rw [hcol]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### Expected Hamming distance bound via `PMF.entropy` and `PMF.minEntropy` -/

/-- Expected Hamming distance `E_{(X, U)}[dist(X, U)]` under `uniformCoupling μ`. -/
@[expose] noncomputable def expectedHammingDist {m : ℕ} (μ : (Fin m → Bool) → ℝ) : ℝ :=
  ∑ p : (Fin m → Bool) × (Fin m → Bool),
    uniformCoupling μ p * (hammingDist p.1 p.2 : ℝ)

/-- Conditional quadratic bias sum `∑_{i=1}^m E[(2 Pr[X_i = true | X_{<i}] - 1)²]`. -/
private noncomputable def biasSumSq : ∀ {m : ℕ}, ((Fin m → Bool) → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, μ =>
    (2 * headMarginal μ true - 1) ^ 2 +
      ∑ a : Bool, headMarginal μ a * biasSumSq (condTail μ a)

/-- `expectedHammingDist` vanishes at `m = 0`. -/
@[simp, scoped grind =]
theorem expectedHammingDist_zero (μ : (Fin 0 → Bool) → ℝ) :
    expectedHammingDist μ = 0 := by
  rw [expectedHammingDist, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique,
    hammingDist_self, Nat.cast_zero, mul_zero]

/-- `biasSumSq` is nonnegative for any nonnegative weight function `μ`. -/
private theorem biasSumSq_nonneg : ∀ {m : ℕ} {μ : (Fin m → Bool) → ℝ},
    (∀ x, 0 ≤ μ x) → 0 ≤ biasSumSq μ
  | 0, _, _ => le_rfl
  | _ + 1, _, hμ₀ =>
    add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun a _ =>
        mul_nonneg (headMarginal_nonneg hμ₀ a) (biasSumSq_nonneg (condTail_nonneg hμ₀ a)))

/-- `expectedHammingDist` is nonnegative for any probability distribution. -/
theorem expectedHammingDist_nonneg {m : ℕ} (μ : FinDist ℝ (Fin m → Bool)) :
    0 ≤ expectedHammingDist μ.pmf :=
  (uniformCouplingDist μ).expect_nonneg fun _ => Nat.cast_nonneg _

/-- Splitting Hamming distance under `Fin.cons`. -/
private theorem hammingDist_cons {m : ℕ} (a b : Bool) (x' u' : Fin m → Bool) :
    (hammingDist (Fin.cons a x' : Fin (m + 1) → Bool) (Fin.cons b u') : ℝ) =
      (if a ≠ b then (1 : ℝ) else 0) + (hammingDist x' u' : ℝ) := by
  have hnat : hammingDist (Fin.cons a x' : Fin (m + 1) → Bool) (Fin.cons b u') =
      (if a ≠ b then 1 else 0) + hammingDist x' u' := by
    simp only [hammingDist, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [hnat, Nat.cast_add]
  split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]

/-- Recursive decomposition of `expectedHammingDist` on `Fin (m + 1) → Bool`, requiring only
unit total mass `∑ x, μ x = 1`. -/
theorem expectedHammingDist_succ {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₁ : ∑ x, μ x = 1) :
    expectedHammingDist μ =
      |2 * headMarginal μ true - 1| / 2 +
        ∑ a : Bool, headMarginal μ a * expectedHammingDist (condTail μ a) := by
  unfold expectedHammingDist
  rw [Fintype.sum_prod_type, ← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp,
    Fintype.sum_prod_type]
  have hinner (a : Bool) :
      ∑ x' : Fin m → Bool, ∑ u : Fin (m + 1) → Bool,
        uniformCoupling μ (Fin.cons a x', u) * (hammingDist (Fin.cons a x') u : ℝ) =
      (∑ b : Bool, bitCoupling (headMarginal μ true) a b * (if a ≠ b then (1 : ℝ) else 0)) +
        headMarginal μ a * expectedHammingDist (condTail μ a) := by
    have hrewrite (x' : Fin m → Bool) :
        ∑ u : Fin (m + 1) → Bool,
          uniformCoupling μ (Fin.cons a x', u) * (hammingDist (Fin.cons a x') u : ℝ) =
        ∑ b : Bool, ∑ u' : Fin m → Bool,
          bitCoupling (headMarginal μ true) a b *
            uniformCoupling (condTail μ a) (x', u') *
            ((if a ≠ b then (1 : ℝ) else 0) + (hammingDist x' u' : ℝ)) := by
      rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun u' _ => ?_
      simp only [Fin.consEquiv_apply, uniformCoupling_succ, Fin.cons_zero, Fin.tail_cons,
        hammingDist_cons]
    simp_rw [hrewrite, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      have htot := sum_uniformCoupling (condTail μ a)
      rw [Fintype.sum_prod_type] at htot
      calc ∑ x' : Fin m → Bool, ∑ u' : Fin m → Bool,
              bitCoupling (headMarginal μ true) a b *
                uniformCoupling (condTail μ a) (x', u') * (if a ≠ b then (1 : ℝ) else 0)
          = bitCoupling (headMarginal μ true) a b * (if a ≠ b then (1 : ℝ) else 0) *
              ∑ x' : Fin m → Bool, ∑ u' : Fin m → Bool,
                uniformCoupling (condTail μ a) (x', u') := by
            simp only [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        _ = bitCoupling (headMarginal μ true) a b * (if a ≠ b then (1 : ℝ) else 0) := by
            rw [htot, mul_one]
    · rw [expectedHammingDist, Fintype.sum_prod_type,
        ← sum_bitCoupling_right_headMarginal hμ₁ a, Finset.sum_mul, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => by simp only [Finset.mul_sum, mul_assoc]
  simp only [Fin.consEquiv_apply, hinner, Finset.sum_add_distrib]
  congr 1
  simp only [Fintype.sum_bool, ne_eq, not_true_eq_false, ite_false, mul_zero,
    Bool.true_eq_false, Bool.false_eq_true, not_false_eq_true, ite_true, mul_one,
    zero_add, add_zero]
  exact bitCoupling_disagree (headMarginal μ true)

/-- First-bit chain rule for `PMF.entropy μ.toPMF`, derived from `PMF.entropy_bind_pair`. -/
private theorem entropy_cons {m : ℕ} (μ : FinDist ℝ (Fin (m + 1) → Bool)) :
    PMF.entropy μ.toPMF =
      binaryEntropy (headMarginal μ.pmf true) +
        ∑ a : Bool, headMarginal μ.pmf a * PMF.entropy (condTailDist μ a).toPMF := by
  have hdist : (((headDist μ).bind fun a => (condTailDist μ a).map (a, ·)).map
      (Fin.consEquiv fun _ : Fin (m + 1) => Bool)) = μ := by
    ext x
    rw [FinDist.map_pmf, Finset.sum_filter,
      Finset.sum_eq_single (x 0, Fin.tail x)
        (fun p _ hp => by
          rw [ite_eq_right]
          exact fun heq => hp ((Fin.consEquiv _).injective (heq.trans (Fin.cons_self_tail x).symm)))
        (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [Fin.consEquiv_apply, Fin.cons_self_tail, ite_true, FinDist.bind_pmf,
      FinDist.map_pmf, Finset.sum_filter, Prod.mk.injEq, headDist, condTailDist_pmf]
    rw [Finset.sum_eq_single (x 0)
      (fun a _ ha => by simp only [ha, false_and, ite_false, Finset.sum_const_zero, mul_zero])
      (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      headMarginal_mul_condTail μ.nonneg, Fin.cons_self_tail]
  have hpmf := congrArg FinDist.toPMF hdist
  rw [FinDist.toPMF_map, FinDist.toPMF_bind] at hpmf
  simp_rw [FinDist.toPMF_map] at hpmf
  rw [← hpmf, PMF.entropy_map_of_injective _ (Fin.consEquiv _).injective, PMF.entropy_bind_pair]
  simp only [FinDist.toPMF_apply_toReal, headDist, PMF.entropy_eq_sum, Fintype.sum_bool,
    headMarginal_false_eq_one_sub μ.sum_eq_one,
    ← Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, binaryEntropy]

/-- Entropy upper bound via conditional biases:
`PMF.entropy μ.toPMF ≤ m - biasSumSq μ.pmf / 4`. -/
private theorem entropy_le_sub_biasSumSq : ∀ {m : ℕ} (μ : FinDist ℝ (Fin m → Bool)),
    PMF.entropy μ.toPMF ≤ (m : ℝ) - biasSumSq μ.pmf / 4
  | 0, μ => by
    have huniq (x : Fin 0 → Bool) : μ.pmf x = 1 :=
      (Finset.sum_eq_single x (fun y _ hne => (hne (Subsingleton.elim y x)).elim)
        (fun h => (h (Finset.mem_univ x)).elim)).symm.trans μ.sum_eq_one
    simp only [PMF.entropy_eq_sum, FinDist.toPMF_apply_toReal, huniq, Real.negMulLog_one,
      Finset.sum_const_zero, zero_div, Nat.cast_zero, biasSumSq, sub_zero, le_rfl]
  | m + 1, μ => by
    rw [entropy_cons μ, biasSumSq, Nat.cast_succ]
    have hbit := binaryEntropy_le_one_sub_sq_div_four
      (headMarginal_nonneg μ.nonneg true) (headMarginal_le_one μ.nonneg μ.sum_eq_one true)
    have htail : ∑ a : Bool, headMarginal μ.pmf a * PMF.entropy (condTailDist μ a).toPMF ≤
        ∑ a : Bool, headMarginal μ.pmf a * ((m : ℝ) - biasSumSq (condTail μ.pmf a) / 4) :=
      Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (entropy_le_sub_biasSumSq (condTailDist μ a))
          (headMarginal_nonneg μ.nonneg a)
    have hsum_hm : ∑ a : Bool, headMarginal μ.pmf a = 1 := by
      rw [Fintype.sum_bool, headMarginal_true_add_false, μ.sum_eq_one]
    have hlin : ∑ a : Bool, headMarginal μ.pmf a * ((m : ℝ) - biasSumSq (condTail μ.pmf a) / 4) =
        (m : ℝ) - (∑ a : Bool, headMarginal μ.pmf a * biasSumSq (condTail μ.pmf a)) / 4 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_hm, one_mul,
        ← mul_div_assoc, ← Finset.sum_div]
    linarith

/-- Elementary two-term Cauchy–Schwarz step used in the inductive Hamming distance bound. -/
private theorem add_sq_le_succ_mul_add {u v A B : ℝ} {m : ℕ}
    (hA : u ^ 2 ≤ A) (hB0 : 0 ≤ B) (hB : v ^ 2 ≤ (m : ℝ) * B) :
    (u + v) ^ 2 ≤ ((m : ℝ) + 1) * (A + B) := by
  have hA0 : 0 ≤ A := (sq_nonneg u).trans hA
  have hprod : (2 * u * v) ^ 2 ≤ ((m : ℝ) * A + B) ^ 2 := by
    have h1 : u ^ 2 * v ^ 2 ≤ A * ((m : ℝ) * B) := mul_le_mul hA hB (sq_nonneg v) hA0
    nlinarith [sq_nonneg ((m : ℝ) * A - B)]
  have hnonneg : 0 ≤ (m : ℝ) * A + B := by positivity
  nlinarith [sq_nonneg (2 * u * v - ((m : ℝ) * A + B))]

/-- Inductive Cauchy–Schwarz bound:
`(expectedHammingDist μ.pmf) ^ 2 ≤ m * (biasSumSq μ.pmf / 4)`. -/
private theorem sq_expectedHammingDist_le_mul_biasSumSq :
    ∀ {m : ℕ} (μ : FinDist ℝ (Fin m → Bool)),
      expectedHammingDist μ.pmf ^ 2 ≤ (m : ℝ) * (biasSumSq μ.pmf / 4)
  | 0, _ => by
    simp only [expectedHammingDist_zero, zero_pow two_ne_zero, Nat.cast_zero, zero_mul, le_rfl]
  | m + 1, μ => by
    rw [expectedHammingDist_succ μ.sum_eq_one, biasSumSq, Nat.cast_succ, add_div]
    set p := headMarginal μ.pmf true
    set v := ∑ a : Bool, headMarginal μ.pmf a * expectedHammingDist (condTail μ.pmf a)
    set B := (∑ a : Bool, headMarginal μ.pmf a * biasSumSq (condTail μ.pmf a)) / 4
    have hB0 : 0 ≤ B := div_nonneg (Finset.sum_nonneg fun a _ =>
      mul_nonneg (headMarginal_nonneg μ.nonneg a) (biasSumSq_nonneg (condTail_nonneg μ.nonneg a)))
      (by norm_num)
    have hu_sq : (|2 * p - 1| / 2) ^ 2 ≤ (2 * p - 1) ^ 2 / 4 := by
      rw [div_pow, sq_abs]
      norm_num
    have hjensen : v ^ 2 ≤
        ∑ a : Bool, headMarginal μ.pmf a * expectedHammingDist (condTail μ.pmf a) ^ 2 := by
      have hp0 : 0 ≤ p := headMarginal_nonneg μ.nonneg true
      have hp1 : p ≤ 1 := headMarginal_le_one μ.nonneg μ.sum_eq_one true
      simp only [v, Fintype.sum_bool, headMarginal_false_eq_one_sub μ.sum_eq_one]
      nlinarith [mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1))
        (sq_nonneg (expectedHammingDist (condTail μ.pmf true) -
          expectedHammingDist (condTail μ.pmf false)))]
    have hv_sq : v ^ 2 ≤ (m : ℝ) * B := by
      calc v ^ 2
          ≤ ∑ a : Bool, headMarginal μ.pmf a * expectedHammingDist (condTail μ.pmf a) ^ 2 := hjensen
        _ ≤ ∑ a : Bool, headMarginal μ.pmf a * ((m : ℝ) * (biasSumSq (condTail μ.pmf a) / 4)) :=
            Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left
                (sq_expectedHammingDist_le_mul_biasSumSq (condTailDist μ a))
                (headMarginal_nonneg μ.nonneg a)
        _ = (m : ℝ) * B := by
            simp only [B, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
            exact congrArg (· / 4) (Finset.sum_congr rfl fun _ _ => by ring)
    exact add_sq_le_succ_mul_add hu_sq hB0 hv_sq

/-- **Expected Hamming distance bound for sequential uniform coupling**:
if `μ : FinDist ℝ (Fin m → Bool)` has min-entropy deficit `(m : ℝ) - PMF.minEntropy μ.toPMF ≤ D`,
then `expectedHammingDist μ.pmf ≤ Real.sqrt (m * D)`. -/
theorem expectedHammingDist_le_sqrt {m : ℕ} (μ : FinDist ℝ (Fin m → Bool)) {D : ℝ}
    (hD : (m : ℝ) - PMF.minEntropy μ.toPMF ≤ D) :
    expectedHammingDist μ.pmf ≤ Real.sqrt ((m : ℝ) * D) := by
  have hbias : biasSumSq μ.pmf / 4 ≤ D := by
    linarith [entropy_le_sub_biasSumSq μ, PMF.minEntropy_le_entropy μ.toPMF, hD]
  exact Real.le_sqrt_of_sq_le <| (sq_expectedHammingDist_le_mul_biasSumSq μ).trans
    (mul_le_mul_of_nonneg_left hbias (Nat.cast_nonneg m))

/-! ### Hybrid spliced law, collision probability, and conditional tail bound -/

/-- Distribution of the spliced string `Z = I.piecewise U X` (bijectively encoding `(U_I, X_{Iᶜ})`)
under `uniformCoupling μ`. -/
@[expose] noncomputable def hybridLaw {m : ℕ} (μ : (Fin m → Bool) → ℝ)
    (I : Finset (Fin m)) (z : Fin m → Bool) : ℝ :=
  ∑ p : (Fin m → Bool) × (Fin m → Bool),
    if I.piecewise p.2 p.1 = z then uniformCoupling μ p else 0

/-- Pushforward distribution of `I.piecewise U X` under `uniformCouplingDist μ`. -/
@[expose] noncomputable def hybridLawDist {m : ℕ} (μ : FinDist ℝ (Fin m → Bool))
    (I : Finset (Fin m)) : FinDist ℝ (Fin m → Bool) :=
  (uniformCouplingDist μ).map fun p => I.piecewise p.2 p.1

/-- Pointwise mass of `hybridLawDist μ I` agrees with `hybridLaw μ.pmf I`. -/
@[simp, scoped grind =]
theorem hybridLawDist_pmf {m : ℕ} (μ : FinDist ℝ (Fin m → Bool))
    (I : Finset (Fin m)) (z : Fin m → Bool) :
    (hybridLawDist μ I).pmf z = hybridLaw μ.pmf I z := by
  rw [hybridLawDist, FinDist.map_pmf, Finset.sum_filter, hybridLaw]
  rfl

/-- Every entry of `hybridLaw μ.pmf I` is nonnegative. -/
theorem hybridLaw_nonneg {m : ℕ} (μ : FinDist ℝ (Fin m → Bool)) (I : Finset (Fin m))
    (z : Fin m → Bool) :
    0 ≤ hybridLaw μ.pmf I z := by
  rw [← hybridLawDist_pmf]
  exact (hybridLawDist μ I).nonneg z

/-- Base case of `hybridLaw` at `m = 0`. -/
@[simp, scoped grind =]
theorem hybridLaw_zero (μ : (Fin 0 → Bool) → ℝ) (I : Finset (Fin 0)) (z : Fin 0 → Bool) :
    hybridLaw μ I z = 1 := by
  rw [hybridLaw, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique,
    Subsingleton.elim (I.piecewise _ _) z, ite_eq_left rfl, uniformCoupling_zero]

/-- Unified recursive expansion of `hybridLaw` at `Fin.cons c z'`. -/
private theorem hybridLaw_cons {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ)
    (I : Finset (Fin (m + 1))) (c : Bool) (z' : Fin m → Bool) :
    hybridLaw μ I (Fin.cons c z') =
      ∑ a : Bool, ∑ b : Bool,
        if (if (0 : Fin (m + 1)) ∈ I then b else a) = c then
          bitCoupling (headMarginal μ true) a b * hybridLaw (condTail μ a) (tailFinset I) z'
        else 0 := by
  unfold hybridLaw
  rw [Fintype.sum_prod_type, sum_fin_cons]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [sum_fin_cons]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hterm (x' u' : Fin m → Bool) :
      (if I.piecewise (Fin.cons b u' : Fin (m + 1) → Bool) (Fin.cons a x') =
          (Fin.cons c z' : Fin (m + 1) → Bool) then
        uniformCoupling μ (Fin.cons a x', Fin.cons b u') else 0) =
      if (if (0 : Fin (m + 1)) ∈ I then b else a) = c then
        bitCoupling (headMarginal μ true) a b *
          (if (tailFinset I).piecewise u' x' = z' then
            uniformCoupling (condTail μ a) (x', u') else 0)
      else 0 := by
    simp only [piecewise_cons, cons_eq_cons_iff, uniformCoupling_succ, Fin.cons_zero, Fin.tail_cons]
    by_cases h1 : (if (0 : Fin (m + 1)) ∈ I then b else a) = c <;>
      by_cases h2 : (tailFinset I).piecewise u' x' = z' <;> simp [h1, h2]
  simp_rw [hterm]
  by_cases hc : (if (0 : Fin (m + 1)) ∈ I then b else a) = c
  · simp only [hc, ite_true, ← Finset.mul_sum, Fintype.sum_prod_type]
  · simp only [hc, ite_false, Finset.sum_const_zero]

/-- Recursive formula for `hybridLaw` when `0 ∉ I`: `Z_0 = X_0`. -/
private theorem hybridLaw_cons_notMem {m : ℕ} {μ : (Fin (m + 1) → Bool) → ℝ}
    (hμ₁ : ∑ x, μ x = 1) {I : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∉ I)
    (c : Bool) (z' : Fin m → Bool) :
    hybridLaw μ I (Fin.cons c z') =
      headMarginal μ c * hybridLaw (condTail μ c) (tailFinset I) z' := by
  rw [hybridLaw_cons]
  have hinner (a : Bool) :
      (∑ b : Bool, if (if (0 : Fin (m + 1)) ∈ I then b else a) = c then
        bitCoupling (headMarginal μ true) a b * hybridLaw (condTail μ a) (tailFinset I) z'
      else 0) =
      if a = c then headMarginal μ a * hybridLaw (condTail μ a) (tailFinset I) z' else 0 := by
    simp only [ite_eq_right h0]
    by_cases hac : a = c
    · simp only [hac, ite_true, ← Finset.sum_mul, sum_bitCoupling_right_headMarginal hμ₁]
    · simp only [hac, ite_false, Finset.sum_const_zero]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ c, ite_eq_left (Finset.mem_univ c)]

/-- Recursive formula for `hybridLaw` when `0 ∈ I`: `Z_0 = U_0`. -/
private theorem hybridLaw_cons_mem {m : ℕ} (μ : (Fin (m + 1) → Bool) → ℝ)
    {I : Finset (Fin (m + 1))} (h0 : (0 : Fin (m + 1)) ∈ I)
    (c : Bool) (z' : Fin m → Bool) :
    hybridLaw μ I (Fin.cons c z') =
      ∑ a : Bool, bitCoupling (headMarginal μ true) a c *
        hybridLaw (condTail μ a) (tailFinset I) z' := by
  rw [hybridLaw_cons]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ite_eq_left h0, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Two-point convexity of `t ↦ t ^ 2` scaled to weights summing to `1 / 2`. -/
private theorem sq_sum_bool_le_half_sum_sq {w : Bool → ℝ} {v : Bool → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hwsum : ∑ a : Bool, w a = 1 / 2) :
    (∑ a : Bool, w a * v a) ^ 2 ≤ (1 / 2 : ℝ) * ∑ a : Bool, w a * v a ^ 2 := by
  simp only [Fintype.sum_bool] at hwsum ⊢
  nlinarith [mul_nonneg (mul_nonneg (hw0 true) (hw0 false)) (sq_nonneg (v true - v false))]

/-- **Collision probability bound from a pointwise mass bound**:
if `μ.pmf x ≤ M` for all `x`, then `PMF.collisionProbability (hybridLawDist μ I).toPMF ≤ M`
for every coordinate subset `I : Finset (Fin m)`. -/
theorem collisionProb_hybridLaw_le_of_mass_le :
    ∀ {m : ℕ} (μ : FinDist ℝ (Fin m → Bool)) (I : Finset (Fin m)) {M : ℝ},
      (∀ x, μ.pmf x ≤ M) → PMF.collisionProbability (hybridLawDist μ I).toPMF ≤ M
  | 0, μ, I, _, hM => by
    simp only [PMF.collisionProbability_eq_sum, FinDist.toPMF_apply_toReal, hybridLawDist_pmf,
      Fintype.sum_unique, hybridLaw_zero, one_pow]
    have h1 := μ.sum_eq_one
    rw [Fintype.sum_unique] at h1
    exact h1 ▸ hM _
  | m + 1, μ, I, M, hM => by
    simp only [PMF.collisionProbability_eq_sum, FinDist.toPMF_apply_toReal, hybridLawDist_pmf]
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp, Fintype.sum_prod_type]
    have hih (a : Bool) :
        headMarginal μ.pmf a *
          ∑ z' : Fin m → Bool, hybridLaw (condTail μ.pmf a) (tailFinset I) z' ^ 2 ≤ M := by
      rcases eq_or_lt_of_le (headMarginal_nonneg μ.nonneg a) with ha0 | hapos
      · rw [← ha0, zero_mul]
        exact (μ.nonneg (fun _ => false)).trans (hM _)
      · have htail : ∑ z' : Fin m → Bool, hybridLaw (condTail μ.pmf a) (tailFinset I) z' ^ 2 ≤
            M / headMarginal μ.pmf a := by
          have hrec := collisionProb_hybridLaw_le_of_mass_le (condTailDist μ a) (tailFinset I)
            (fun x' => by
              simp only [condTailDist_pmf, condTail, hapos.ne', ite_false]
              exact div_le_div_of_nonneg_right (hM (Fin.cons a x')) hapos.le)
          simp only [PMF.collisionProbability_eq_sum, FinDist.toPMF_apply_toReal,
            hybridLawDist_pmf] at hrec
          exact hrec
        exact (mul_le_mul_of_nonneg_left htail hapos.le).trans_eq (mul_div_cancel₀ _ hapos.ne')
    by_cases h0 : (0 : Fin (m + 1)) ∈ I
    · have hpt (c : Bool) (z' : Fin m → Bool) :
          hybridLaw μ.pmf I (Fin.cons c z') ^ 2 ≤
            (1 / 2 : ℝ) * ∑ a : Bool, bitCoupling (headMarginal μ.pmf true) a c *
              hybridLaw (condTail μ.pmf a) (tailFinset I) z' ^ 2 := by
        rw [hybridLaw_cons_mem μ.pmf h0 c z']
        exact sq_sum_bool_le_half_sum_sq
          (fun a => bitCoupling_nonneg (headMarginal_nonneg μ.nonneg true)
            (headMarginal_le_one μ.nonneg μ.sum_eq_one true) a c)
          (sum_bitCoupling_left (headMarginal μ.pmf true) c)
      calc ∑ c : Bool, ∑ z' : Fin m → Bool, hybridLaw μ.pmf I (Fin.cons c z') ^ 2
          ≤ (1 / 2 : ℝ) * ∑ c : Bool, ∑ z' : Fin m → Bool, ∑ a : Bool,
              bitCoupling (headMarginal μ.pmf true) a c *
                hybridLaw (condTail μ.pmf a) (tailFinset I) z' ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun c _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun z' _ => hpt c z'
        _ = (1 / 2 : ℝ) * ∑ a : Bool, headMarginal μ.pmf a *
              ∑ z' : Fin m → Bool, hybridLaw (condTail μ.pmf a) (tailFinset I) z' ^ 2 := by
            congr 1
            trans ∑ z' : Fin m → Bool, ∑ a : Bool,
                headMarginal μ.pmf a * hybridLaw (condTail μ.pmf a) (tailFinset I) z' ^ 2
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun z' _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_mul, sum_bitCoupling_right_headMarginal μ.sum_eq_one a]
            · rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
        _ ≤ (1 / 2 : ℝ) * ∑ _a : Bool, M :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hih a) (by norm_num)
        _ = M := by
            rw [Fintype.sum_bool]
            ring
    · calc ∑ c : Bool, ∑ z' : Fin m → Bool, hybridLaw μ.pmf I (Fin.cons c z') ^ 2
          = ∑ c : Bool, headMarginal μ.pmf c * (headMarginal μ.pmf c *
              ∑ z' : Fin m → Bool, hybridLaw (condTail μ.pmf c) (tailFinset I) z' ^ 2) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            simp only [hybridLaw_cons_notMem μ.sum_eq_one h0, mul_pow, ← Finset.mul_sum]
            ring
        _ ≤ ∑ c : Bool, headMarginal μ.pmf c * M :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hih c)
              (headMarginal_nonneg μ.nonneg c)
        _ = M := by
            rw [← Finset.sum_mul, Fintype.sum_bool, headMarginal_true_add_false, μ.sum_eq_one,
              one_mul]

/-- **Collision probability bound for the hybrid spliced law**:
for every coordinate set `I : Finset (Fin m)`, the spliced distribution `hybridLawDist μ I` of
`I.piecewise U X` under `uniformCouplingDist μ` satisfies
`PMF.collisionProbability (hybridLawDist μ I).toPMF ≤ 2 ^ (-PMF.minEntropy μ.toPMF)`. -/
theorem collisionProb_hybridLaw_le {m : ℕ} (μ : FinDist ℝ (Fin m → Bool))
    (I : Finset (Fin m)) :
    PMF.collisionProbability (hybridLawDist μ I).toPMF ≤
      (2 : ℝ) ^ (-PMF.minEntropy μ.toPMF) :=
  collisionProb_hybridLaw_le_of_mass_le μ I fun x => by
    simpa only [FinDist.toPMF_apply_toReal] using
      PMF.toReal_apply_le_rpow_neg_minEntropy μ.toPMF x

/-- Conditional probability `Pr[X_{Iᶜ} = y | U_I = u]` under `uniformCoupling μ`. Since `U_I` is
uniform with point mass `2⁻¹ ^ |I|`, this equals
`2 ^ |I| * hybridLaw μ I ((Equiv.piEquivPiSubtypeProd (· ∈ I) _).symm (u, y))`. -/
@[expose] noncomputable def condProb {m : ℕ} (μ : (Fin m → Bool) → ℝ)
    (I : Finset (Fin m)) (u : {i : Fin m // i ∈ I} → Bool)
    (y : {i : Fin m // i ∉ I} → Bool) : ℝ :=
  (2 : ℝ) ^ I.card *
    hybridLaw μ I ((Equiv.piEquivPiSubtypeProd (· ∈ I) fun _ => Bool).symm (u, y))

/-- `condProb` is nonnegative for any probability distribution `μ`. -/
theorem condProb_nonneg {m : ℕ} (μ : FinDist ℝ (Fin m → Bool)) (I : Finset (Fin m))
    (u : {i : Fin m // i ∈ I} → Bool) (y : {i : Fin m // i ∉ I} → Bool) :
    0 ≤ condProb μ.pmf I u y :=
  mul_nonneg (by positivity) (hybridLaw_nonneg μ I _)

/-- The marginal weight `∑_{p : restrict I p.2 = u} uniformCoupling μ p` unconditionally equals
`2⁻¹ ^ I.card` for every weight function `μ`. -/
theorem sum_uniformCoupling_restrict_eq {m : ℕ} (μ : (Fin m → Bool) → ℝ)
    (I : Finset (Fin m)) (u : {i : Fin m // i ∈ I} → Bool) :
    (∑ p : (Fin m → Bool) × (Fin m → Bool),
      if restrict I p.2 = u then uniformCoupling μ p else 0) = (2 : ℝ)⁻¹ ^ I.card := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner (v : Fin m → Bool) :
      ∑ x : Fin m → Bool, (if restrict I v = u then uniformCoupling μ (x, v) else 0) =
        if restrict I v = u then (2 : ℝ)⁻¹ ^ m else 0 := by
    split_ifs
    · exact sum_uniformCoupling_left μ v
    · exact Finset.sum_const_zero
  simp_rw [hinner]
  set e := Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => Bool)
  have hsplit :
      (∑ v : Fin m → Bool, if restrict I v = u then (2 : ℝ)⁻¹ ^ m else 0) =
      ∑ w : {i : Fin m // i ∈ I} → Bool, ∑ _y : {i : Fin m // i ∉ I} → Bool,
        if w = u then (2 : ℝ)⁻¹ ^ m else 0 := by
    rw [← Fintype.sum_prod_type
      (f := fun p : ({i : Fin m // i ∈ I} → Bool) × ({i : Fin m // i ∉ I} → Bool) =>
        if p.1 = u then (2 : ℝ)⁻¹ ^ m else 0)]
    refine (Fintype.sum_equiv e.symm _ _ fun p => ?_).symm
    have hr : restrict I (e.symm p) = p.1 := funext fun ⟨i, hi⟩ => by
      simp only [e, restrict, Equiv.piEquivPiSubtypeProd_symm_apply, hi, dite_true]
    rw [hr]
  rw [hsplit, Finset.sum_comm]
  simp_rw [Finset.sum_ite_eq' Finset.univ u, ite_eq_left (Finset.mem_univ u)]
  have hcard : Fintype.card ({i : Fin m // i ∉ I} → Bool) = 2 ^ (m - I.card) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_subtype,
      Fintype.card_fin, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hle : I.card ≤ m := by simpa only [Fintype.card_fin] using Finset.card_le_univ I
  rw [inv_pow, inv_pow, mul_inv_eq_iff_eq_mul₀ (by positivity),
    eq_inv_mul_iff_mul_eq₀ (by positivity), ← pow_add, Nat.add_sub_of_le hle]

/-- `condProb μ I u y` unconditionally equals the exact ratio
`(∑_{U_I = u ∧ X_{Iᶜ} = y} uniformCoupling μ) / (∑_{U_I = u} uniformCoupling μ)`. -/
theorem condProb_eq_div {m : ℕ} (μ : (Fin m → Bool) → ℝ) (I : Finset (Fin m))
    (u : {i : Fin m // i ∈ I} → Bool) (y : {i : Fin m // i ∉ I} → Bool) :
    condProb μ I u y =
      (∑ p : (Fin m → Bool) × (Fin m → Bool),
        if restrict I p.2 = u ∧ restrictCompl I p.1 = y then uniformCoupling μ p else 0) /
      (∑ p : (Fin m → Bool) × (Fin m → Bool),
        if restrict I p.2 = u then uniformCoupling μ p else 0) := by
  rw [sum_uniformCoupling_restrict_eq μ I u, inv_pow, div_inv_eq_mul, mul_comm, condProb,
    hybridLaw]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  set e := Equiv.piEquivPiSubtypeProd (· ∈ I) (fun _ => Bool)
  have heq : I.piecewise p.2 p.1 = e.symm (u, y) ↔
      restrict I p.2 = u ∧ restrictCompl I p.1 = y := by
    rw [← piSubtypeProd_symm_restrict I p.2 p.1]
    exact (e.symm.injective.eq_iff (a := (restrict I p.2, restrictCompl I p.1)) (b := (u, y))).trans
      Prod.ext_iff
  exact if_congr heq rfl rfl

/-- For every fixed `u` and every weight function `μ`, `condProb μ I u` sums unconditionally to
`1`. -/
theorem sum_condProb_eq_one {m : ℕ} (μ : (Fin m → Bool) → ℝ) (I : Finset (Fin m))
    (u : {i : Fin m // i ∈ I} → Bool) :
    ∑ y : {i : Fin m // i ∉ I} → Bool, condProb μ I u y = 1 := by
  simp_rw [condProb_eq_div μ I u]
  rw [← Finset.sum_div, sum_uniformCoupling_restrict_eq μ I u]
  have hnum :
      ∑ y : {i : Fin m // i ∉ I} → Bool, ∑ p : (Fin m → Bool) × (Fin m → Bool),
        (if restrict I p.2 = u ∧ restrictCompl I p.1 = y then uniformCoupling μ p else 0) =
      (2 : ℝ)⁻¹ ^ I.card := by
    rw [Finset.sum_comm, ← sum_uniformCoupling_restrict_eq μ I u]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hu : restrict I p.2 = u
    · simp only [hu, true_and, ite_true, Finset.sum_ite_eq, Finset.mem_univ]
    · simp only [hu, false_and, ite_false, Finset.sum_const_zero]
  rw [hnum, div_self (by positivity)]

/-- Conditional distribution of `X_{Iᶜ}` given `U_I = u` packaged as a `FinDist`. -/
@[expose] noncomputable def condProbDist {m : ℕ} (μ : FinDist ℝ (Fin m → Bool))
    (I : Finset (Fin m)) (u : {i : Fin m // i ∈ I} → Bool) :
    FinDist ℝ ({i : Fin m // i ∉ I} → Bool) where
  pmf := condProb μ.pmf I u
  nonneg := condProb_nonneg μ I u
  sum_eq_one := sum_condProb_eq_one μ.pmf I u

/-- Pointwise mass of `condProbDist μ I u`. -/
@[simp, scoped grind =]
theorem condProbDist_pmf {m : ℕ} (μ : FinDist ℝ (Fin m → Bool)) (I : Finset (Fin m))
    (u : {i : Fin m // i ∈ I} → Bool) (y : {i : Fin m // i ∉ I} → Bool) :
    (condProbDist μ I u).pmf y = condProb μ.pmf I u y := rfl

/-- Expectation identity relating `condProb` to `PMF.collisionProbability`:
`E[2 ^ (m - |I|) * condProb μ.pmf I U_I X_{Iᶜ}]` equals
`2 ^ m * PMF.collisionProbability (hybridLawDist μ I).toPMF`. -/
private theorem expect_two_pow_mul_condProb_eq {m : ℕ} (μ : FinDist ℝ (Fin m → Bool))
    (I : Finset (Fin m)) :
    (uniformCouplingDist μ).expect (fun p =>
        (2 : ℝ) ^ (m - I.card) * condProb μ.pmf I (restrict I p.2) (restrictCompl I p.1)) =
      (2 : ℝ) ^ m * PMF.collisionProbability (hybridLawDist μ I).toPMF := by
  have hle : I.card ≤ m := by simpa only [Fintype.card_fin] using Finset.card_le_univ I
  have hterm (p : (Fin m → Bool) × (Fin m → Bool)) :
      uniformCoupling μ.pmf p *
        ((2 : ℝ) ^ (m - I.card) * condProb μ.pmf I (restrict I p.2) (restrictCompl I p.1)) =
      (2 : ℝ) ^ m * (uniformCoupling μ.pmf p * hybridLaw μ.pmf I (I.piecewise p.2 p.1)) := by
    rw [condProb, piSubtypeProd_symm_restrict, ← mul_assoc ((2 : ℝ) ^ (m - I.card)),
      ← pow_add, Nat.sub_add_cancel hle]
    ring
  simp only [FinDist.expect, uniformCouplingDist_pmf, hterm, ← Finset.mul_sum,
    PMF.collisionProbability_eq_sum, FinDist.toPMF_apply_toReal, hybridLawDist_pmf]
  congr 1
  calc ∑ p : (Fin m → Bool) × (Fin m → Bool),
          uniformCoupling μ.pmf p * hybridLaw μ.pmf I (I.piecewise p.2 p.1)
      = ∑ p : (Fin m → Bool) × (Fin m → Bool), ∑ z : Fin m → Bool,
          (if I.piecewise p.2 p.1 = z then uniformCoupling μ.pmf p else 0) *
            hybridLaw μ.pmf I z := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = ∑ z : Fin m → Bool, hybridLaw μ.pmf I z ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [← Finset.sum_mul, ← hybridLaw, sq]

/-- **Conditional min-entropy tail bound under sequential uniform coupling**:
if `(m : ℝ) - PMF.minEntropy μ.toPMF ≤ D`, then for every coordinate subset `I : Finset (Fin m)`
and `s : ℝ`,
`Pr_{(X, U)}[condProb μ.pmf I (restrict I U) (restrictCompl I X) > 2 ^ (-(m - |I|) + D + s)]`
is at most `2 ^ (-s)`. -/
theorem prob_condProb_gt_le {m : ℕ} (μ : FinDist ℝ (Fin m → Bool)) {D s : ℝ}
    (hD : (m : ℝ) - PMF.minEntropy μ.toPMF ≤ D) (I : Finset (Fin m)) :
    (uniformCouplingDist μ).prob (fun p =>
        condProb μ.pmf I (restrict I p.2) (restrictCompl I p.1) >
          (2 : ℝ) ^ (-((m - I.card : ℕ) : ℝ) + D + s)) ≤ (2 : ℝ) ^ (-s) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2m_max : (2 : ℝ) ^ m * (2 : ℝ) ^ (-PMF.minEntropy μ.toPMF) ≤ (2 : ℝ) ^ D := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h2pos]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  let g : (Fin m → Bool) × (Fin m → Bool) → ℝ :=
    fun p => (2 : ℝ) ^ (m - I.card) * condProb μ.pmf I (restrict I p.2) (restrictCompl I p.1)
  have hexp : (uniformCouplingDist μ).expect g ≤ (2 : ℝ) ^ D := by
    rw [expect_two_pow_mul_condProb_eq μ I]
    exact (mul_le_mul_of_nonneg_left (collisionProb_hybridLaw_le μ I) (by positivity)).trans h2m_max
  have hpow : (2 : ℝ) ^ (m - I.card) * (2 : ℝ) ^ (-((m - I.card : ℕ) : ℝ) + D + s) =
      (2 : ℝ) ^ (D + s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add h2pos]
    congr 1
    ring
  have hmono :
      (uniformCouplingDist μ).prob (fun p =>
          condProb μ.pmf I (restrict I p.2) (restrictCompl I p.1) >
            (2 : ℝ) ^ (-((m - I.card : ℕ) : ℝ) + D + s)) ≤
      (uniformCouplingDist μ).prob (fun p => (2 : ℝ) ^ (D + s) ≤ g p) :=
    (uniformCouplingDist μ).prob_mono fun p hp => by
      have := mul_le_mul_of_nonneg_left hp.le (show (0 : ℝ) ≤ (2 : ℝ) ^ (m - I.card) by positivity)
      linarith [hpow]
  have hmarkov := (uniformCouplingDist μ).markov (g := g)
    (fun p => mul_nonneg (by positivity) (condProb_nonneg μ I _ _)) ((2 : ℝ) ^ (D + s))
  have h1 : (2 : ℝ) ^ D * ((2 : ℝ) ^ s * (uniformCouplingDist μ).prob (fun p =>
        condProb μ.pmf I (restrict I p.2) (restrictCompl I p.1) >
          (2 : ℝ) ^ (-((m - I.card : ℕ) : ℝ) + D + s))) ≤ (2 : ℝ) ^ D * 1 := by
    rw [← mul_assoc, ← Real.rpow_add h2pos, mul_one]
    exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans (hmarkov.trans hexp)
  have hle := le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos h2pos D)
  rw [Real.rpow_neg h2pos.le, inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos h2pos s)]
  simpa only [mul_comm] using hle

/-! ### Random subset expected Hamming distance -/

/-- Restricted Hamming distance on `supportEquiv M` expressed as a coordinate sum. -/
private theorem hammingDist_restrict_supportEquiv {m : ℕ} (M x u : Fin m → Bool) :
    (hammingDist (restrict (supportEquiv M) x) (restrict (supportEquiv M) u) : ℝ) =
      ∑ i : Fin m, (if x i ≠ u i then (1 : ℝ) else 0) * (if M i then (1 : ℝ) else 0) := by
  have hnat : hammingDist (restrict (supportEquiv M) x) (restrict (supportEquiv M) u) =
      #{i : Fin m | x i ≠ u i ∧ M i = true} := by
    unfold hammingDist
    refine Finset.card_bij (fun i _ => i.val) (fun i hi => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun i hi => ?_)
    · rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hi.2, (mem_supportEquiv M i.val).mp i.property⟩
    · rw [Finset.mem_filter] at hi
      exact ⟨⟨i, (mem_supportEquiv M i).mpr hi.2.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.2.1⟩, rfl⟩
  rw [hnat, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hxu : x i ≠ u i <;> cases M i <;> simp [hxu]

/-- For fixed strings `x, u : Fin m → Bool` and a random coordinate mask `M ∼ Ber(ρ)^m`,
`E_M[dist(x_{supportEquiv M}, u_{supportEquiv M})] = ρ * dist(x, u)`. -/
private theorem bernoulliAverage_hammingDist_restrict {m : ℕ} (ρ : ℝ) (x u : Fin m → Bool) :
    bernoulliAverage ρ (fun M : Fin m → Bool =>
        (hammingDist (restrict (supportEquiv M) x) (restrict (supportEquiv M) u) : ℝ)) =
      ρ * (hammingDist x u : ℝ) := by
  simp_rw [hammingDist_restrict_supportEquiv, bernoulliAverage_sum,
    bernoulliAverage_const_mul, bernoulliAverage_coordinate]
  rw [← Finset.sum_mul, mul_comm, hammingDist, Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]

/-- **Random subset expected Hamming distance identity**:
`E_{M ∼ Ber(ρ)^m} E_{(X, U)}[dist(X_{supportEquiv M}, U_{supportEquiv M})]` equals
`ρ * expectedHammingDist μ`. -/
theorem bernoulliAverage_expectedHammingDist_restrict {m : ℕ} (ρ : ℝ)
    (μ : (Fin m → Bool) → ℝ) :
    bernoulliAverage ρ (fun M : Fin m → Bool =>
        ∑ p : (Fin m → Bool) × (Fin m → Bool),
          uniformCoupling μ p *
            (hammingDist (restrict (supportEquiv M) p.1)
              (restrict (supportEquiv M) p.2) : ℝ)) =
      ρ * expectedHammingDist μ := by
  rw [bernoulliAverage_sum]
  simp_rw [bernoulliAverage_const_mul, bernoulliAverage_hammingDist_restrict]
  rw [expectedHammingDist, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- **Random subset expected Hamming distance bound**:
for `0 ≤ ρ` and `(m : ℝ) - PMF.minEntropy μ.toPMF ≤ D`,
`E_{M ∼ Ber(ρ)^m} E_{(X, U)}[dist(X_{supportEquiv M}, U_{supportEquiv M})] ≤ ρ * √(m * D)`. -/
theorem bernoulliAverage_expectedHammingDist_restrict_le {m : ℕ} (μ : FinDist ℝ (Fin m → Bool))
    {ρ D : ℝ} (hρ : 0 ≤ ρ) (hD : (m : ℝ) - PMF.minEntropy μ.toPMF ≤ D) :
    bernoulliAverage ρ (fun M : Fin m → Bool =>
        (uniformCouplingDist μ).expect fun p =>
          (hammingDist (restrict (supportEquiv M) p.1)
            (restrict (supportEquiv M) p.2) : ℝ)) ≤
      ρ * Real.sqrt ((m : ℝ) * D) := by
  change bernoulliAverage ρ (fun M : Fin m → Bool =>
      ∑ p : (Fin m → Bool) × (Fin m → Bool),
        uniformCoupling μ.pmf p *
          (hammingDist (restrict (supportEquiv M) p.1)
            (restrict (supportEquiv M) p.2) : ℝ)) ≤ _
  rw [bernoulliAverage_expectedHammingDist_restrict]
  exact mul_le_mul_of_nonneg_left (expectedHammingDist_le_sqrt μ hD) hρ

/-! ### Inline non-vacuity and boundary witnesses -/

section Witnesses

open scoped Cslib.Probability.UniformCoupling

private theorem sum_fin2_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ x : Fin 2 → Bool, f x =
      f ![true, true] + f ![true, false] + f ![false, true] + f ![false, false] := by
  rw [← (Fin.consEquiv (fun _ : Fin 2 => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  have h1 (a : Bool) :
      ∑ y : Fin 1 → Bool, f ((Fin.consEquiv (fun _ : Fin 2 => Bool)) (a, y)) =
        f ![a, true] + f ![a, false] := by
    rw [← (Fin.consEquiv (fun _ : Fin 1 => Bool)).sum_comp, Fintype.sum_prod_type,
      Fintype.sum_bool, Fintype.sum_unique, Fintype.sum_unique]
    refine congrArg₂ (· + ·) (congrArg f ?_) (congrArg f ?_)
    · funext i
      fin_cases i
      · rfl
      · rfl
    · funext i
      fin_cases i
      · rfl
      · rfl
  rw [h1 true, h1 false]
  ring

private noncomputable def mu2 : FinDist ℝ (Fin 2 → Bool) where
  pmf x := if x 0 then (if x 1 then 1 / 2 else 1 / 4) else (if x 1 then 1 / 8 else 1 / 8)
  nonneg x := by
    split_ifs <;> norm_num
  sum_eq_one := by
    rw [sum_fin2_bool]
    norm_num

private noncomputable def mu3 : FinDist ℝ (Fin 3 → Bool) where
  pmf x := if x 0 then 1 / 4 else 0
  nonneg x := by
    split_ifs <;> norm_num
  sum_eq_one := by
    rw [← (Fin.consEquiv (fun _ : Fin 3 => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Bool.false_eq_true, ite_true, ite_false,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num

/-- Non-vacuity witness on `mu2 : FinDist ℝ (Fin 2 → Bool)` (`H_∞ ≥ 1`, deficit `≤ 1`) exercising
coupling marginals, expected Hamming distance, collision probability, conditional tail bound on
`{0}`, and random-subset Hamming distance. -/
private example :
    (uniformCouplingDist mu2).map Prod.fst = mu2 ∧
    (uniformCouplingDist mu2).map Prod.snd = FinDist.uniform ℝ (Fin 2 → Bool) ∧
    expectedHammingDist mu2.pmf ≤ Real.sqrt 2 ∧
    PMF.collisionProbability (hybridLawDist mu2 ({0} : Finset (Fin 2))).toPMF ≤ 1 / 2 ∧
    (uniformCouplingDist mu2).prob (fun p =>
      condProb mu2.pmf ({0} : Finset (Fin 2)) (restrict {0} p.2) (restrictCompl {0} p.1) >
        (2 : ℝ) ^ (-((2 - ({0} : Finset (Fin 2)).card : ℕ) : ℝ) + 1 + 1)) ≤ (2 : ℝ) ^ (-(1 : ℝ)) ∧
    bernoulliAverage (1 / 2 : ℝ) (fun M : Fin 2 → Bool =>
        (uniformCouplingDist mu2).expect fun p =>
          (hammingDist (restrict (supportEquiv M) p.1) (restrict (supportEquiv M) p.2) : ℝ)) ≤
      (1 / 2 : ℝ) * Real.sqrt 2 := by
  have hmass (x : Fin 2 → Bool) : mu2.pmf x ≤ 1 / 2 := by
    change (if x 0 then (if x 1 then (1 / 2 : ℝ) else 1 / 4) else _) ≤ _
    split_ifs <;> norm_num
  have hmin : (1 : ℝ) ≤ PMF.minEntropy mu2.toPMF :=
    (PMF.le_minEntropy_iff mu2.toPMF).mpr fun x => by
      rw [FinDist.toPMF_apply_toReal, Real.rpow_neg_one]
      simpa only [one_div] using hmass x
  have hD : ((2 : ℕ) : ℝ) - PMF.minEntropy mu2.toPMF ≤ 1 := by
    push_cast
    linarith
  refine ⟨map_fst_uniformCouplingDist mu2, map_snd_uniformCouplingDist mu2, ?_,
    collisionProb_hybridLaw_le_of_mass_le mu2 {0} hmass,
    prob_condProb_gt_le mu2 (D := 1) (s := 1) hD {0}, ?_⟩
  · simpa only [Nat.cast_ofNat, mul_one] using expectedHammingDist_le_sqrt mu2 (D := 1) hD
  · simpa only [Nat.cast_ofNat, mul_one] using
      bernoulliAverage_expectedHammingDist_restrict_le mu2 (ρ := (1 / 2 : ℝ)) (D := 1)
        (by norm_num) hD

/-- Non-vacuity witness on `mu3 : FinDist ℝ (Fin 3 → Bool)` (`H_∞ ≥ 2`, deficit `≤ 1`) exercising
the zero-mass `condTail` fallback (`headMarginal mu3.pmf false = 0`) and nontrivial `< 1`
conditional tail thresholds (`I = ∅, s = 1` giving threshold `1 / 2 < 1`, and proper subset
`I = {0}, s = 1 / 2` giving threshold `2 ^ (-1 / 2) < 1`). -/
private example :
    headMarginal mu3.pmf false = 0 ∧
    (2 : ℝ) ^ (-((3 - (∅ : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + 1) = 1 / 2 ∧
    (uniformCouplingDist mu3).prob (fun p =>
      condProb mu3.pmf (∅ : Finset (Fin 3)) (restrict ∅ p.2) (restrictCompl ∅ p.1) >
        (2 : ℝ) ^ (-((3 - (∅ : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + 1)) ≤ (2 : ℝ) ^ (-(1 : ℝ)) ∧
    (2 : ℝ) ^ (-((3 - ({0} : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + (1 / 2 : ℝ)) < 1 ∧
    (uniformCouplingDist mu3).prob (fun p =>
      condProb mu3.pmf ({0} : Finset (Fin 3)) (restrict {0} p.2) (restrictCompl {0} p.1) >
        (2 : ℝ) ^ (-((3 - ({0} : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + (1 / 2 : ℝ))) ≤
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hmin : (2 : ℝ) ≤ PMF.minEntropy mu3.toPMF :=
    (PMF.le_minEntropy_iff mu3.toPMF).mpr fun x => by
      rw [FinDist.toPMF_apply_toReal,
        show (2 : ℝ) ^ (-(2 : ℝ)) = 1 / 4 by rw [Real.rpow_neg zero_le_two]; norm_num]
      change (if x 0 then (1 / 4 : ℝ) else 0) ≤ 1 / 4
      split_ifs <;> norm_num
  have hD : ((3 : ℕ) : ℝ) - PMF.minEntropy mu3.toPMF ≤ 1 := by
    push_cast
    linarith
  have hthr1 : (2 : ℝ) ^ (-((3 - (∅ : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + 1) = 1 / 2 := by
    rw [show -((3 - (∅ : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + 1 = (-1 : ℝ) by norm_num,
      Real.rpow_neg_one]
    norm_num
  have hthr2 : (2 : ℝ) ^ (-((3 - ({0} : Finset (Fin 3)).card : ℕ) : ℝ) + 1 + (1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨by simp [headMarginal, mu3], hthr1,
    prob_condProb_gt_le mu3 (D := 1) (s := 1) hD ∅, hthr2,
    prob_condProb_gt_le mu3 (D := 1) (s := 1 / 2) hD {0}⟩

/-- Boundary witness at `m = 0` and on a non-probability weight function `fun _ => -1`, confirming
that `sum_uniformCoupling_left`, `sum_uniformCoupling`, and `sum_condProb_eq_one` hold
unconditionally and exercising `simp`/`scoped grind` normal forms. -/
private example (μ₀ : (Fin 0 → Bool) → ℝ) (q : (Fin 0 → Bool) × (Fin 0 → Bool))
    (u : Fin 2 → Bool) (u₀ : {i : Fin 2 // i ∈ ({0} : Finset (Fin 2))} → Bool) :
    uniformCoupling μ₀ q = 1 ∧
    expectedHammingDist μ₀ = 0 ∧
    (∑ x : Fin 2 → Bool, uniformCoupling (fun _ => (-1 : ℝ)) (x, u)) = 1 / 4 ∧
    (∑ p : (Fin 2 → Bool) × (Fin 2 → Bool), uniformCoupling (fun _ => (-1 : ℝ)) p) = 1 ∧
    (∑ y : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))} → Bool,
      condProb (fun _ => (-1 : ℝ)) {0} u₀ y) = 1 := by
  refine ⟨by grind, by simp, ?_, sum_uniformCoupling _, sum_condProb_eq_one _ {0} u₀⟩
  rw [sum_uniformCoupling_left]
  norm_num

end Witnesses

end Cslib.Probability.UniformCoupling
