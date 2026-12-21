/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.FiberSignedMeasure.GramFiber
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.Algebra.Polynomial.BinomialBasis
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Totient
import CslibFrontier.Foundations.Data.Polynomial.FiniteDifference
import CslibFrontier.Foundations.Data.Rat.ClearDenom
import CslibFrontier.Foundations.NumberTheory.PrimeCounting
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.NatDegree
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Level-set signed measures, finite differences, and the Correlation Lemma

Formalizes Steps 3 and 4 and the prime-modulus reduction (Sections 3.1 and 4.3–4.5, Equations
(5)–(8) and (35)–(37), Lemmas 5, 18, and 19, and Proposition 16, pp. 12–13 & 22–26) of Ball,
Podolskii, and Prior [BallPodolskiiPrior2026].

Starting from the invertible subset-sum fiber measures `σ_r` of
`CslibFrontier.Foundations.Algebra.Polynomial.FiberSignedMeasure.GramFiber`, doubling the
dimension to `s = 2 * b` with paired weights `θ = (ω_1, …, ω_b, -M, …, -M)` turns the congruence
`ω · X ≡ r (mod M)` into the exact integer equation `z(X, Y) = c_0 - 2 * r` on the support of
`levelMeasure` (`ν_r`), where `Y` ranges uniformly over strings of Hamming weight
`carryCount ω r X = (ω · X - r) / M` (Equation (36), reusing `Cslib.BitString.fstBits`,
`Cslib.BitString.sndBits`, `Fin.append`, and `Cslib.BitString.weight`). Using the falling-factorial
binomial basis `Polynomial.binomPoly` (`BinomialBasis.lean`), the expectation of any
`Q ∈ lowDegree ℚ (Fin (2 * b)) d` against `ν_r` is a polynomial `h_Q(r)` of degree at most `d`
(**Lemma 18**, Equation (37)).

Taking the `D`-th finite difference across `ν_0, …, ν_D` (`rationalCorrelationMeasure`, `μ_D`) and
applying `Cslib.ForMathlib.Polynomial.sum_finiteDiff_eval_eq_factorial_mul_coeff`
(`FiniteDifference.lean`) proves **Proposition 16** (a)–(c), including exact `Rat.den` divisibility
by `2 ^ D * D! * b! * ∏_{r=0}^D |det G_r|`. Combining the prime-counting lower bound
`Cslib.ForMathlib.NumberTheory.card_primesLE_two_pow_ge` (`PrimeCounting.lean`, **Lemma 19**) with
Equation (30) and `Nat.card_primeFactors_le_log` (`Totient.lean`) produces a good prime
`p ∈ (4 * n, 2 ^ n]` avoiding all determinant prime factors, whose reduction yields **Lemma 5
(Correlation Lemma)** over `ZMod p` (Equations (7)–(8)).

## Main definitions

* `Cslib.Polynomial.FiberSignedMeasure.signLinearForm`: the sign linear form
  `z(q) = ∑ ℓ, θ ℓ * (-1) ^ (q ℓ).toNat` (Equation (6)).
* `Cslib.Polynomial.FiberSignedMeasure.carryWeights`: paired weights `(ω_1, …, ω_b, -M, …, -M)`.
* `Cslib.Polynomial.FiberSignedMeasure.dotNat`, `levelOffset`, `carryCount`: subset-sum integer
  inner product, offset `c_0 = ∑ ω_i - b * M`, and exact carry quotient `(ω · X - r) / M`.
* `Cslib.Polynomial.FiberSignedMeasure.levelMeasure`: the level-set signed measure `ν_r` on
  `Fin (2 * b) → Bool`.
* `Cslib.Polynomial.FiberSignedMeasure.rationalCorrelationMeasure`: the `D`-th finite-difference
  rational signed measure `μ_D` (Section 4.4).
* `Cslib.Polynomial.FiberSignedMeasure.psmThreshold`, `IsAdmissible`, `admissibleDeg`: threshold
  `t* = 128 * (⌈log₂ n⌉ + 2)`, admissible even lengths `s`, and degree `d(s) = ⌊s / 128⌋`.

## Main results

* `Cslib.Polynomial.FiberSignedMeasure.signLinearForm_append`: **Equation (35)** identity.
* `Cslib.Polynomial.FiberSignedMeasure.signLinearForm_eq_of_levelMeasure_ne_zero`: **Equation (36)**
  constancy `z(q) = c_0 - 2 * r` on `supp ν_r`.
* `Cslib.Polynomial.FiberSignedMeasure.exists_poly_sum_levelMeasure_mul`: **Lemma 18**
  (Equation (37)).
* `Cslib.Polynomial.FiberSignedMeasure.proposition_16`: **Proposition 16** (a)–(c) and
  Equation (30).
* `Cslib.Polynomial.FiberSignedMeasure.admissible_param_bounds`: **Equation (5)**.
* `Cslib.Polynomial.FiberSignedMeasure.exists_prime_and_correlation_measures`: **Lemma 5
  (Correlation Lemma)** (Equations (7)–(8)).

## References

* [M. Ball, V. Podolskii, M. Prior, *Quasipolynomial-size Private Simultaneous Messages, Improved
  PIR and LDC*][BallPodolskiiPrior2026], Sections 3.1 and 4.3–4.5, Equations (5)–(8) and (35)–(37),
  Lemmas 5, 18, and 19, and Proposition 16 (pp. 12–13 & 22–26).
-/

@[expose] public section

open scoped Polynomial

namespace Cslib.Polynomial.FiberSignedMeasure

open Finset Cslib.BitString

/-! ### Sign linear forms, carry weights, and level-set measures (Equations (6), (35)–(36)) -/

section CarryLevel

/-- The sign linear form `z(q) = ∑ ℓ, θ ℓ * (-1) ^ (q ℓ).toNat` (Equation (6), p. 12). -/
def signLinearForm {R : Type*} [CommRing R] {s : ℕ} (θ : Fin s → ℤ) (q : Fin s → Bool) : R :=
  ∑ ℓ : Fin s, (θ ℓ : R) * (-1 : R) ^ (q ℓ).toNat

/-- Ring homomorphisms commute with `signLinearForm`. -/
theorem map_signLinearForm {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {s : ℕ}
    (θ : Fin s → ℤ) (q : Fin s → Bool) :
    f (signLinearForm (R := R) θ q) = signLinearForm (R := S) θ q := by
  unfold signLinearForm
  rw [map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [map_mul, map_intCast, map_pow, map_neg, map_one]

/-- Paired integer weights `θ = (ω_1, …, ω_b, -M, …, -M)` (Section 4.3, p. 25). -/
def carryWeights {b M : ℕ} (ω : Fin b → Fin M) : Fin (2 * b) → ℤ :=
  Fin.append (fun i : Fin b => (ω i : ℤ)) (fun _ : Fin b => -(M : ℤ)) ∘ Fin.cast (two_mul b)

/-- Natural-number subset-sum inner product `ω · X = ∑ i, if X i then ω i else 0`. -/
def dotNat {b M : ℕ} (ω : Fin b → Fin M) (X : Fin b → Bool) : ℕ :=
  ∑ i : Fin b, if X i then (ω i : ℕ) else 0

/-- Constant offset `c_0 = ∑ i, ω_i - b * M` of Equation (35) (p. 25). -/
def levelOffset {b M : ℕ} (ω : Fin b → Fin M) : ℤ :=
  (∑ i : Fin b, (ω i : ℤ)) - (b : ℤ) * (M : ℤ)

/-- Exact integer carry count `t_r(X) = (ω · X - r) / M` (Section 4.3, p. 25). -/
def carryCount {b M : ℕ} (ω : Fin b → Fin M) (r : Fin M) (X : Fin b → Bool) : ℕ :=
  (dotNat ω X - r.val) / M

/-- Splitting equivalence `(Fin (2 * b) → Bool) ≃ (Fin b → Bool) × (Fin b → Bool)` via
`Fin.appendEquiv`. -/
private def splitHalvesEquiv (b : ℕ) :
    (Fin (2 * b) → Bool) ≃ (Fin b → Bool) × (Fin b → Bool) :=
  (Equiv.arrowCongr (finCongr (two_mul b)) (Equiv.refl Bool)).trans (Fin.appendEquiv b b).symm

private theorem splitHalvesEquiv_symm_apply {b : ℕ} (X Y : Fin b → Bool) :
    (splitHalvesEquiv b).symm (X, Y) = Fin.append X Y ∘ Fin.cast (two_mul b) := rfl

private theorem fstBits_append_cast {b : ℕ} (X Y : Fin b → Bool) :
    fstBits ((Fin.append X Y ∘ Fin.cast (two_mul b)) ∘ Fin.cast (two_mul b).symm) = X := by
  simp [Function.comp_def]

private theorem sndBits_append_cast {b : ℕ} (X Y : Fin b → Bool) :
    sndBits ((Fin.append X Y ∘ Fin.cast (two_mul b)) ∘ Fin.cast (two_mul b).symm) = Y := by
  simp [Function.comp_def]

private theorem append_fstBits_sndBits_cast {b : ℕ} (q : Fin (2 * b) → Bool) :
    Fin.append (fstBits (q ∘ Fin.cast (two_mul b).symm))
      (sndBits (q ∘ Fin.cast (two_mul b).symm)) ∘ Fin.cast (two_mul b) = q := by
  funext ℓ
  have h := congrFun (append_fstBits_sndBits (q ∘ Fin.cast (two_mul b).symm))
    (Fin.cast (two_mul b) ℓ)
  simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_refl, id_eq] using h

/-- **Equation (35)**: `z(X, Y) = c_0 - 2 * (ω · X - M * |Y|)` over any commutative ring `R`. -/
theorem signLinearForm_append (R : Type*) [CommRing R] {b M : ℕ} (ω : Fin b → Fin M)
    (X Y : Fin b → Bool) :
    signLinearForm (R := R) (carryWeights ω) (Fin.append X Y ∘ Fin.cast (two_mul b)) =
      (levelOffset ω : R) - 2 * ((dotNat ω X : R) - (M : R) * (weight Y : R)) := by
  unfold signLinearForm carryWeights
  rw [← Equiv.sum_comp (finCongr (two_mul b).symm)]
  simp only [Function.comp_apply, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq]
  rw [Fin.sum_univ_add]
  have hL :
      ∑ i : Fin b,
          ((Fin.append (fun j : Fin b => (ω j : ℤ)) (fun _ : Fin b => -(M : ℤ))
              (Fin.castAdd b i) : ℤ) : R) *
            (-1 : R) ^ (Fin.append X Y (Fin.castAdd b i)).toNat =
        (∑ i : Fin b, ((ω i : ℕ) : R)) - 2 * (dotNat ω X : R) := by
    have hterm : ∀ i : Fin b,
        ((Fin.append (fun j : Fin b => (ω j : ℤ)) (fun _ : Fin b => -(M : ℤ))
            (Fin.castAdd b i) : ℤ) : R) *
          (-1 : R) ^ (Fin.append X Y (Fin.castAdd b i)).toNat =
        ((ω i : ℕ) : R) - 2 * (if X i then ((ω i : ℕ) : R) else 0) := fun i => by
      simp only [Fin.append_left, neg_one_pow_toNat_eq_one_sub_two_mul_bitVal, bitVal,
        Int.cast_natCast]
      cases X i
      · simp
      · simp only [ite_true, mul_one]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, dotNat, Nat.cast_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => by cases X i <;> simp
  have hR :
      ∑ i : Fin b,
          ((Fin.append (fun j : Fin b => (ω j : ℤ)) (fun _ : Fin b => -(M : ℤ))
              (Fin.natAdd b i) : ℤ) : R) *
            (-1 : R) ^ (Fin.append X Y (Fin.natAdd b i)).toNat =
        -((b : R) * (M : R)) + 2 * (M : R) * (weight Y : R) := by
    have hterm : ∀ i : Fin b,
        ((Fin.append (fun j : Fin b => (ω j : ℤ)) (fun _ : Fin b => -(M : ℤ))
            (Fin.natAdd b i) : ℤ) : R) *
          (-1 : R) ^ (Fin.append X Y (Fin.natAdd b i)).toNat =
        -(M : R) + 2 * (M : R) * (if Y i = true then (1 : R) else 0) := fun i => by
      simp only [Fin.append_right, Int.cast_neg, Int.cast_natCast,
        neg_one_pow_toNat_eq_one_sub_two_mul_bitVal, bitVal]
      cases Y i
      · simp
      · simp only [ite_true, mul_one]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_boole, weight]
    ring
  rw [hL, hR]
  unfold levelOffset
  push_cast
  ring

/-- `dotNat ω X` reduces modulo `M` to `dotMod M (fun i => ((ω i : ℕ) : ZMod M)) X`. -/
private theorem natCast_dotNat_eq_dotMod {b M : ℕ} (ω : Fin b → Fin M) (X : Fin b → Bool) :
    (dotNat ω X : ZMod M) = dotMod M (fun i => ((ω i : ℕ) : ZMod M)) X := by
  unfold dotNat dotMod
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => by cases X i <;> simp

/-- Exact integer quotient equation on a fiber: if `X ∈ fiber M (fun i => (ω i : ZMod M)) r`, then
`M * carryCount ω r X + r.val = dotNat ω X` and `carryCount ω r X ≤ b`. -/
private theorem mul_carryCount_add_eq {b M : ℕ} (ω : Fin b → Fin M) (r : Fin M) {X : Fin b → Bool}
    (hX : X ∈ fiber M (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M)) :
    M * carryCount ω r X + r.val = dotNat ω X ∧ carryCount ω r X ≤ b := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (by intro h0; exact Fin.elim0 (h0 ▸ r))
  have hmod : dotNat ω X % M = r.val := by
    have hcast : (dotNat ω X : ZMod M) = (r.val : ZMod M) := by
      rw [natCast_dotNat_eq_dotMod, mem_fiber.mp hX]
    have hmod' : dotNat ω X % M = r.val % M := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    rwa [Nat.mod_eq_of_lt r.isLt] at hmod'
  have hrle : r.val ≤ dotNat ω X := hmod ▸ Nat.mod_le _ _
  have hdvd : M ∣ (dotNat ω X - r.val) := by
    refine ⟨dotNat ω X / M, ?_⟩
    have hdiv := Nat.div_add_mod (dotNat ω X) M
    omega
  have heq : M * carryCount ω r X + r.val = dotNat ω X := by
    unfold carryCount
    rw [Nat.mul_div_cancel' hdvd, Nat.sub_add_cancel hrle]
  have hupper : dotNat ω X ≤ b * M := by
    calc dotNat ω X = ∑ i : Fin b, if X i then (ω i : ℕ) else 0 := rfl
      _ ≤ ∑ _i : Fin b, M := Finset.sum_le_sum fun i _ => by
          split_ifs
          · exact (ω i).isLt.le
          · exact Nat.zero_le M
      _ = b * M := by simp
  exact ⟨heq, by nlinarith⟩

/-- The level-set signed measure `ν_r` on `Fin (2 * b) → Bool` (Section 4.3, p. 25). -/
noncomputable def levelMeasure {b d M : ℕ} (ω : Fin b → Fin M) (r : Fin M)
    (q : Fin (2 * b) → Bool) : ℚ :=
  let X := fstBits (q ∘ Fin.cast (two_mul b).symm)
  let Y := sndBits (q ∘ Fin.cast (two_mul b).symm)
  if X ∈ fiber M (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) ∧
      weight Y = carryCount ω r X then
    fiberSignedMeasure (d := d) (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) X /
      ((b.choose (carryCount ω r X) : ℕ) : ℚ)
  else 0

/-- **Equation (36)**: on the support of `levelMeasure ω r`, `z(q) = c_0 - 2 * r`. -/
theorem signLinearForm_eq_of_levelMeasure_ne_zero {b d M : ℕ} (ω : Fin b → Fin M) (r : Fin M)
    {q : Fin (2 * b) → Bool} (hq : levelMeasure (d := d) ω r q ≠ 0) :
    signLinearForm (R := ℚ) (carryWeights ω) q = (levelOffset ω : ℚ) - 2 * (r.val : ℚ) := by
  let X := fstBits (q ∘ Fin.cast (two_mul b).symm)
  let Y := sndBits (q ∘ Fin.cast (two_mul b).symm)
  have hcond : X ∈ fiber M (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) ∧
      weight Y = carryCount ω r X := by
    by_contra hnot
    exact hq (by simp only [levelMeasure, X, Y, hnot, ite_false])
  obtain ⟨heq, _⟩ := mul_carryCount_add_eq ω r hcond.1
  have hsub : (dotNat ω X : ℚ) - (M : ℚ) * (weight Y : ℚ) = (r.val : ℚ) := by
    rw [hcond.2]
    have hqeq : (M : ℚ) * (carryCount ω r X : ℚ) + (r.val : ℚ) = (dotNat ω X : ℚ) := by
      exact_mod_cast heq
    linarith
  rw [← append_fstBits_sndBits_cast q, signLinearForm_append, hsub]

/-- On every point `q`, multiplying `levelMeasure ω r q` by `z(q) ^ e` replaces `z(q)` by the
constant `c_0 - 2 * r`. -/
private theorem levelMeasure_mul_signLinearForm_pow {b d M : ℕ} (ω : Fin b → Fin M) (r : Fin M)
    (q : Fin (2 * b) → Bool) (e : ℕ) :
    levelMeasure (d := d) ω r q * signLinearForm (R := ℚ) (carryWeights ω) q ^ e =
      levelMeasure (d := d) ω r q * ((levelOffset ω : ℚ) - 2 * (r.val : ℚ)) ^ e := by
  by_cases hq : levelMeasure (d := d) ω r q = 0
  · simp [hq]
  · rw [signLinearForm_eq_of_levelMeasure_ne_zero ω r hq]

/-- Counting bitstrings of Hamming weight `t` whose support contains a fixed set `B`. -/
private theorem card_weight_filter_monomial {b t : ℕ} (B : Finset (Fin b)) :
    ∑ Y : Fin b → Bool, (if weight Y = t then monomial ℚ B Y else 0) =
      if #B ≤ t then (((b - #B).choose (t - #B) : ℕ) : ℚ) else 0 := by
  have hsum :
      ∑ Y : Fin b → Bool, (if weight Y = t then monomial ℚ B Y else 0) =
      (#(Finset.univ.filter fun Y : Fin b → Bool =>
        weight Y = t ∧ ∀ i ∈ B, Y i = true) : ℚ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [monomial_apply]
    split_ifs <;> simp_all
  rw [hsum]
  have hbij :
      #(Finset.univ.filter fun Y : Fin b → Bool =>
        weight Y = t ∧ ∀ i ∈ B, Y i = true) =
      #((Finset.univ : Finset (Fin b)).powersetCard t |>.filter fun A => B ⊆ A) := by
    refine Finset.card_bij (fun Y _ => Finset.univ.filter fun i : Fin b => Y i = true) ?_ ?_ ?_
    · intro Y hY
      obtain ⟨hw, hB⟩ := (Finset.mem_filter.mp hY).2
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, hw⟩,
        fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB i hi⟩⟩
    · intro Y₁ _ Y₂ _ heq
      funext i
      have hiff : Y₁ i = true ↔ Y₂ i = true := by
        simpa using Finset.ext_iff.mp heq i
      cases h1 : Y₁ i <;> cases h2 : Y₂ i <;> simp_all
    · intro A hA
      obtain ⟨hAp, hBA⟩ := Finset.mem_filter.mp hA
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hAp
      refine ⟨fun i => decide (i ∈ A), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
      · unfold weight
        convert hcard using 2
        ext i
        simp
      · intro i hi
        simp [hBA hi]
      · ext i
        simp
  rw [hbij]
  by_cases hBt : #B ≤ t
  · simp only [hBt, ite_true]
    rw [Finset.card_powersetCard_filter_subset (Finset.subset_univ B) hBt]
    simp
  · simp only [hBt, ite_false]
    have hempty : ((Finset.univ : Finset (Fin b)).powersetCard t |>.filter fun A => B ⊆ A) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A hA hBA
      have hle : #B ≤ #A := Finset.card_le_card hBA
      rw [(Finset.mem_powersetCard.mp hA).2] at hle
      exact hBt hle
    rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- Binomial ratio identity used in Equation (37): for `#B ≤ b` and `t ≤ b`,
`(∑ Y, if |Y| = t then Y^B else 0) / C(b, t) = C(t, #B) / C(b, #B)`. -/
private theorem sum_weight_monomial_div_choose {b t : ℕ} (ht : t ≤ b)
    (B : Finset (Fin b)) :
    (∑ Y : Fin b → Bool, (if weight Y = t then monomial ℚ B Y else 0)) /
        ((b.choose t : ℕ) : ℚ) =
      ((t.choose #B : ℕ) : ℚ) / ((b.choose #B : ℕ) : ℚ) := by
  rw [card_weight_filter_monomial]
  have hBb : #B ≤ b := (Finset.card_le_univ B).trans_eq (Fintype.card_fin b)
  have hbt_pos : ((b.choose t : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos ht).ne'
  have hbk_pos : ((b.choose #B : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hBb).ne'
  by_cases hBt : #B ≤ t
  · simp only [hBt, ite_true]
    rw [div_eq_div_iff hbt_pos hbk_pos]
    have hnat : (b - #B).choose (t - #B) * b.choose #B = t.choose #B * b.choose t := by
      rw [mul_comm, mul_comm (t.choose #B)]
      exact (Nat.choose_mul (n := b) hBt).symm
    exact_mod_cast hnat
  · simp only [hBt, ite_false, Nat.choose_eq_zero_of_lt (not_le.mp hBt),
      Nat.cast_zero, zero_div]

/-- Total mass of `levelMeasure ω r` is `1` whenever `G_r` is invertible. -/
private theorem sum_levelMeasure {b d M : ℕ} (ω : Fin b → Fin M) (r : Fin M)
    (hdet : (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) (d := d)).det ≠
      0) :
    ∑ q : Fin (2 * b) → Bool, levelMeasure (d := d) ω r q = 1 := by
  rw [← Equiv.sum_comp (splitHalvesEquiv b).symm, Fintype.sum_prod_type]
  have hinner : ∀ X : Fin b → Bool,
      ∑ Y : Fin b → Bool,
          levelMeasure (d := d) ω r ((splitHalvesEquiv b).symm (X, Y)) =
        fiberSignedMeasure (d := d) (fun i => ((ω i : ℕ) : ZMod M))
          (r.val : ZMod M) X := fun X => by
    by_cases hX : X ∈ fiber M (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M)
    · obtain ⟨_, htle⟩ := mul_carryCount_add_eq ω r hX
      have hterm : ∀ Y : Fin b → Bool,
          levelMeasure (d := d) ω r ((splitHalvesEquiv b).symm (X, Y)) =
            fiberSignedMeasure (d := d) (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) X *
              ((if weight Y = carryCount ω r X then monomial ℚ ∅ Y else 0) /
                ((b.choose (carryCount ω r X) : ℕ) : ℚ)) := fun Y => by
        simp only [splitHalvesEquiv_symm_apply, levelMeasure, fstBits_append_cast,
          sndBits_append_cast, hX, true_and, monomial_empty, Pi.one_apply]
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_div]
      rw [sum_weight_monomial_div_choose htle ∅]
      simp
    · rw [fiberSignedMeasure_eq_zero_of_notMem _ _ hX]
      exact Finset.sum_eq_zero fun Y _ => by
        simp only [splitHalvesEquiv_symm_apply, levelMeasure, fstBits_append_cast,
          hX, false_and, ite_false]
  simpa only [hinner] using
    sum_fiberSignedMeasure (d := d) (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) hdet

/-! ### Lemma 18: Polynomial dependence on `r` via `Polynomial.binomPoly` -/

/-- Splitting a subset `S ⊆ Fin (2 * b)` into left and right subsets of `Fin b`. -/
private theorem split_subset_halves {b : ℕ} (S : Finset (Fin (2 * b))) :
    ∃ A B : Finset (Fin b), #A + #B = #S ∧
      ∀ X Y : Fin b → Bool,
        monomial ℚ S (Fin.append X Y ∘ Fin.cast (two_mul b)) =
          monomial ℚ A X * monomial ℚ B Y := by
  let e : Fin b ⊕ Fin b ≃ Fin (2 * b) := finSumFinEquiv.trans (finCongr (two_mul b).symm)
  let T : Finset (Fin b ⊕ Fin b) := S.map e.symm.toEmbedding
  refine ⟨T.toLeft, T.toRight, by rw [Finset.card_toLeft_add_card_toRight, Finset.card_map],
    fun X Y => ?_⟩
  have hjoin : ∀ x, (Fin.append X Y ∘ Fin.cast (two_mul b)) (e x) = Sum.elim X Y x
    | Sum.inl i => by simp [e, finSumFinEquiv_apply_left, Fin.append_left]
    | Sum.inr j => by
        simp only [e, Function.comp_apply, Equiv.trans_apply, finCongr_apply, Fin.cast_cast,
          Fin.cast_refl, id_eq, finSumFinEquiv_apply_right, Sum.elim_inr, Fin.append_right]
  have hiff : (∀ ℓ ∈ S, (Fin.append X Y ∘ Fin.cast (two_mul b)) ℓ = true) ↔
      (∀ i ∈ T.toLeft, X i = true) ∧ (∀ j ∈ T.toRight, Y j = true) := by
    rw [e.symm.forall_congr_left]
    simp only [Equiv.symm_symm, T, Finset.mem_toLeft, Finset.mem_toRight, Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.symm_apply_eq, exists_eq_right, hjoin, Sum.forall,
      Sum.elim_inl, Sum.elim_inr]
  simp only [monomial_apply, hiff]
  split_ifs <;> simp_all

/-- `X ↦ (dotNat ω X : ℚ)` has degree at most `1` on the Boolean cube. -/
private theorem dotNat_mem_lowDegree {b M : ℕ} (ω : Fin b → Fin M) :
    (fun X : Fin b → Bool => (dotNat ω X : ℚ)) ∈ lowDegree ℚ (Fin b) 1 := by
  have heq : (fun X : Fin b → Bool => (dotNat ω X : ℚ)) =
      ∑ i : Fin b, ((ω i : ℕ) : ℚ) • (fun X : Fin b → Bool => bitVal ℚ (X i)) := by
    funext X
    simp only [dotNat, Nat.cast_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, bitVal]
    refine Finset.sum_congr rfl fun i _ => by cases X i <;> simp
  rw [heq]
  exact sum_mem_lowDegree Finset.univ fun i _ =>
    Submodule.smul_mem _ _ (bitVal_mem_lowDegree (R := ℚ) i)

/-- Averaging `monomial ℚ S` against `ν_r` over the carry half `Y` expresses the sum in terms of
`Polynomial.binomPoly ℚ (#B)` evaluated at `(dotNat ω X - r) / M`. -/
private theorem sum_levelMeasure_mul_monomial_eq_binomPoly {b d M : ℕ} (ω : Fin b → Fin M)
    (r : Fin M) {S : Finset (Fin (2 * b))} {A B : Finset (Fin b)}
    (hmon_split : ∀ X Y : Fin b → Bool,
      monomial ℚ S (Fin.append X Y ∘ Fin.cast (two_mul b)) = monomial ℚ A X * monomial ℚ B Y) :
    ∑ q : Fin (2 * b) → Bool, levelMeasure (d := d) ω r q * monomial ℚ S q =
      (((b.choose #B : ℕ) : ℚ)⁻¹) *
        ∑ X : Fin b → Bool,
          fiberSignedMeasure (d := d) (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) X *
            (monomial ℚ A X *
              (Polynomial.binomPoly ℚ #B).eval (((dotNat ω X : ℚ) - (r.val : ℚ)) / (M : ℚ))) := by
  have hMne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by intro h0; exact Fin.elim0 (h0 ▸ r))
  rw [← Equiv.sum_comp (splitHalvesEquiv b).symm, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases hX : X ∈ fiber M (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M)
  · obtain ⟨hce, htle⟩ := mul_carryCount_add_eq ω r hX
    have ht_eval : ((carryCount ω r X : ℕ) : ℚ) = ((dotNat ω X : ℚ) - (r.val : ℚ)) / (M : ℚ) := by
      have hceQ : (M : ℚ) * (carryCount ω r X : ℚ) + (r.val : ℚ) = (dotNat ω X : ℚ) := by
        exact_mod_cast hce
      rw [eq_div_iff hMne]; linarith
    have hterm : ∀ Y : Fin b → Bool,
        levelMeasure (d := d) ω r ((splitHalvesEquiv b).symm (X, Y)) *
            monomial ℚ S ((splitHalvesEquiv b).symm (X, Y)) =
          fiberSignedMeasure (d := d) (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) X *
            monomial ℚ A X * ((if weight Y = carryCount ω r X then monomial ℚ B Y else 0) /
              ((b.choose (carryCount ω r X) : ℕ) : ℚ)) := fun Y => by
      rw [splitHalvesEquiv_symm_apply, hmon_split]
      simp only [levelMeasure, fstBits_append_cast, sndBits_append_cast, hX, true_and]
      split_ifs <;> ring
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_div]
    rw [sum_weight_monomial_div_choose htle B,
      ← Polynomial.eval_binomPoly_natCast_of_charZero, ht_eval]
    ring
  · rw [fiberSignedMeasure_eq_zero_of_notMem _ _ hX, zero_mul, mul_zero]
    exact Finset.sum_eq_zero fun Y _ => by
      simp [splitHalvesEquiv_symm_apply, levelMeasure, fstBits_append_cast, hX]

/-- Binomial expansion of `(Polynomial.binomPoly ℚ k).eval ((u - v) / M)` in powers of `v` and
`u`. -/
private theorem binomPoly_eval_sub_div_eq_double_sum (k : ℕ) (M u v : ℚ) :
    (Polynomial.binomPoly ℚ k).eval ((u - v) / M) =
      ∑ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (j + 1),
        ((Polynomial.binomPoly ℚ k).coeff j * (M⁻¹ ^ j) * ((j.choose l : ℕ) : ℚ) * (-1 : ℚ) ^ l *
          v ^ l) * u ^ (j - l) := by
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (Polynomial.natDegree_binomPoly_le ℚ k)
    (Nat.lt_succ_self k))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpow : ((u - v) / M) ^ j = M⁻¹ ^ j * ((-v) + u) ^ j := by
    rw [div_eq_inv_mul, mul_pow]
    ring_nf
  rw [hpow, add_pow, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [neg_eq_neg_one_mul, mul_pow]
  ring

/-- Monomial case of **Lemma 18** (Equation (37), p. 25): for any subset `S ⊆ Fin (2 * b)` of size
at most `d`, `∑ q, ν_r(q) * monomial ℚ S q` is a polynomial in `r` of degree at most `d`. -/
private theorem exists_poly_sum_levelMeasure_mul_monomial {b d M : ℕ} (ω : Fin b → Fin M)
    (hinv : ∀ r : Fin M,
      (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) (d := d)).det ≠ 0)
    (S : Finset (Fin (2 * b))) (hS : #S ≤ d) :
    ∃ hS_poly : ℚ[X], hS_poly.natDegree ≤ d ∧
      ∀ r : Fin M, ∑ q : Fin (2 * b) → Bool, levelMeasure (d := d) ω r q * monomial ℚ S q =
        hS_poly.eval (r.val : ℚ) := by
  obtain ⟨A, B, hAB_card, hmon_split⟩ := split_subset_halves S
  let p : ℚ[X] := Polynomial.binomPoly ℚ #B
  let avg : ℕ → ℕ → ℚ := fun j l =>
    (2 : ℚ) ^ (-(b : ℤ)) * ∑ X : Fin b → Bool, monomial ℚ A X * (dotNat ω X : ℚ) ^ (j - l)
  let hPoly : ℚ[X] := Polynomial.C (((b.choose #B : ℕ) : ℚ)⁻¹) *
    ∑ j ∈ Finset.range (#B + 1), ∑ l ∈ Finset.range (j + 1),
      Polynomial.C (p.coeff j * ((M : ℚ)⁻¹ ^ j) * ((j.choose l : ℕ) : ℚ) *
        (-1 : ℚ) ^ l * avg j l) * Polynomial.X ^ l
  refine ⟨hPoly, by dsimp only [hPoly]; nat_degree, fun r => ?_⟩
  rw [sum_levelMeasure_mul_monomial_eq_binomPoly ω r hmon_split]
  change _ = (Polynomial.evalRingHom (r.val : ℚ)) hPoly
  simp only [hPoly, map_mul, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  simp_rw [binomPoly_eval_sub_div_eq_double_sum #B (M : ℚ) _ (r.val : ℚ), Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hjle : j ≤ #B := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hf_low : (fun X : Fin b → Bool => monomial ℚ A X * (dotNat ω X : ℚ) ^ (j - l)) ∈
      lowDegree ℚ (Fin b) d :=
    lowDegree_mono (by omega : #A + (j - l) ≤ d) <|
      mul_mem_lowDegree (monomial_mem_lowDegree le_rfl)
        (show (fun X : Fin b → Bool => (dotNat ω X : ℚ)) ^ (j - l) ∈ lowDegree ℚ (Fin b) (j - l) by
          simpa only [Nat.mul_one] using pow_mem_lowDegree (dotNat_mem_lowDegree ω) (j - l))
  let c : ℚ := p.coeff j * ((M : ℚ)⁻¹ ^ j) * ((j.choose l : ℕ) : ℚ) * (-1 : ℚ) ^ l *
    (r.val : ℚ) ^ l
  have havg := sum_fiberSignedMeasure_mul_eq_avg (fun i => ((ω i : ℕ) : ZMod M))
    (r.val : ZMod M) (hinv r) hf_low
  have hpull : ∑ X, fiberSignedMeasure (d := d) (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) X *
      (monomial ℚ A X * (c * (dotNat ω X : ℚ) ^ (j - l))) =
      c * ∑ X, fiberSignedMeasure (d := d) (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) X *
        (monomial ℚ A X * (dotNat ω X : ℚ) ^ (j - l)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ => by ring
  rw [hpull, havg]
  dsimp only [c, avg]
  ring

/-- **Lemma 18**: for every `Q ∈ Cslib.BitString.lowDegree ℚ (Fin (2 * b)) d`, there is a
polynomial `h_Q ∈ ℚ[X]` of degree at most `d` such that `∑ q, ν_r(q) * Q(q) = h_Q(r)` for all
`r : Fin M`. -/
theorem exists_poly_sum_levelMeasure_mul {b d M : ℕ} (ω : Fin b → Fin M)
    (hinv : ∀ r : Fin M,
      (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) (d := d)).det ≠ 0)
    {Q : (Fin (2 * b) → Bool) → ℚ} (hQ : Q ∈ lowDegree ℚ (Fin (2 * b)) d) :
    ∃ hPoly : ℚ[X], hPoly.natDegree ≤ d ∧
      ∀ r : Fin M, ∑ q : Fin (2 * b) → Bool, levelMeasure (d := d) ω r q * Q q =
        hPoly.eval (r.val : ℚ) := by
  refine Submodule.span_induction (p := fun Q _ =>
      ∃ hPoly : ℚ[X], hPoly.natDegree ≤ d ∧
        ∀ r : Fin M, ∑ q : Fin (2 * b) → Bool, levelMeasure (d := d) ω r q * Q q =
          hPoly.eval (r.val : ℚ)) ?_ ?_ ?_ ?_ hQ
  · rintro _ ⟨S, hS, rfl⟩
    exact exists_poly_sum_levelMeasure_mul_monomial ω hinv S hS
  · exact ⟨0, by simp, fun r => by simp⟩
  · rintro Q₁ Q₂ _ _ ⟨h₁, hd₁, he₁⟩ ⟨h₂, hd₂, he₂⟩
    refine ⟨h₁ + h₂, (Polynomial.natDegree_add_le _ _).trans (max_le hd₁ hd₂), fun r => ?_⟩
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Polynomial.eval_add, he₁ r, he₂ r]
  · rintro c Q₁ _ ⟨h₁, hd₁, he₁⟩
    refine ⟨Polynomial.C c * h₁, (Polynomial.natDegree_C_mul_le _ _).trans hd₁, fun r => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, ← he₁ r]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring

/-! ### Step 4: Finite-difference correlation measure and Proposition 16 -/

/-- The `D`-th finite-difference rational signed measure `μ_D` of Section 4.4 (p. 25). -/
noncomputable def rationalCorrelationMeasure {b d M : ℕ} (ω : Fin b → Fin M) (D : ℕ)
    (hDM : D < M) (q : Fin (2 * b) → Bool) : ℚ :=
  ((-2 : ℚ) ^ D * (D.factorial : ℚ))⁻¹ *
    ∑ r : Fin (D + 1),
      (-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) *
        levelMeasure (d := d) ω ⟨r.val, lt_of_lt_of_le r.isLt hDM⟩ q

/-- Helper: degree and top coefficient of `(C c - C 2 * X) ^ D`. -/
private theorem affine_pow_natDegree_and_coeff (c : ℚ) (D : ℕ) :
    ((Polynomial.C c - Polynomial.C 2 * Polynomial.X) ^ D).natDegree ≤ D ∧
      ((Polynomial.C c - Polynomial.C 2 * Polynomial.X) ^ D).coeff D = (-2 : ℚ) ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    have hdeg : ((Polynomial.C c - Polynomial.C 2 * Polynomial.X) ^ (D + 1)).natDegree ≤ D + 1 := by
      nat_degree
    refine ⟨hdeg, ?_⟩
    rw [pow_succ, mul_sub, Polynomial.coeff_sub]
    have h1 : (((Polynomial.C c - Polynomial.C 2 * Polynomial.X) ^ D) * Polynomial.C c).coeff
        (D + 1) = 0 := by
      rw [Polynomial.coeff_mul_C]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le ih.1), zero_mul]
    have h2 : (((Polynomial.C c - Polynomial.C 2 * Polynomial.X) ^ D) *
        (Polynomial.C 2 * Polynomial.X)).coeff (D + 1) = 2 * (-2 : ℚ) ^ D := by
      rw [← mul_assoc, mul_comm _ (Polynomial.C 2), mul_assoc, Polynomial.coeff_C_mul,
        Polynomial.coeff_mul_X, ih.2]
    rw [h1, h2, pow_succ]
    ring

/-- **Proposition 16 (a)**: `∑ q, μ_D(q) * z(q) ^ D = 1`. -/
theorem sum_rationalCorrelationMeasure_mul_pow {b d M : ℕ} (ω : Fin b → Fin M)
    (hinv : ∀ r : Fin M,
      (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) (d := d)).det ≠ 0)
    (D : ℕ) (hDM : D < M) :
    ∑ q : Fin (2 * b) → Bool,
      rationalCorrelationMeasure (d := d) ω D hDM q *
        signLinearForm (R := ℚ) (carryWeights ω) q ^ D = 1 := by
  unfold rationalCorrelationMeasure
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ r : Fin (D + 1),
      ∑ q : Fin (2 * b) → Bool,
        (-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) *
          (levelMeasure (d := d) ω ⟨r.val, lt_of_lt_of_le r.isLt hDM⟩ q *
            signLinearForm (R := ℚ) (carryWeights ω) q ^ D) =
      (-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) *
        ((Polynomial.C (levelOffset ω : ℚ) - Polynomial.C 2 * Polynomial.X) ^ D).eval
          (r.val : ℚ) := fun r => by
    simp_rw [levelMeasure_mul_signLinearForm_pow, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_levelMeasure ω ⟨r.val, lt_of_lt_of_le r.isLt hDM⟩ (hinv _), one_mul]
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  have hsum_eq :
      ∑ r : Fin (D + 1), ∑ q : Fin (2 * b) → Bool,
        (-1 : ℚ) ^ (D - r.val) * (((D.choose r.val : ℕ) : ℚ) *
          levelMeasure (d := d) ω ⟨r.val, lt_of_lt_of_le r.isLt hDM⟩ q) *
          signLinearForm (R := ℚ) (carryWeights ω) q ^ D =
      ∑ r : Fin (D + 1),
        (-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) *
          ((Polynomial.C (levelOffset ω : ℚ) - Polynomial.C 2 * Polynomial.X) ^ D).eval
            (r.val : ℚ) :=
    Finset.sum_congr rfl fun r _ => by simpa only [mul_assoc] using hinner r
  have hrange :
      ∑ r : Fin (D + 1),
        (-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) *
          ((Polynomial.C (levelOffset ω : ℚ) - Polynomial.C 2 * Polynomial.X) ^ D).eval
            (r.val : ℚ) =
      ∑ r ∈ Finset.range (D + 1),
        (-1 : ℚ) ^ (D - r) * ((D.choose r : ℕ) : ℚ) *
          ((Polynomial.C (levelOffset ω : ℚ) - Polynomial.C 2 * Polynomial.X) ^ D).eval
            (0 + (r : ℚ)) := by
    simp only [zero_add]
    exact Fin.sum_univ_eq_sum_range (fun r : ℕ =>
      (-1 : ℚ) ^ (D - r) * ((D.choose r : ℕ) : ℚ) *
        ((Polynomial.C (levelOffset ω : ℚ) - Polynomial.C 2 * Polynomial.X) ^ D).eval (r : ℚ))
      (D + 1)
  rw [hsum_eq, hrange]
  obtain ⟨hdeg, hcoeff⟩ := affine_pow_natDegree_and_coeff (levelOffset ω : ℚ) D
  rw [Cslib.ForMathlib.Polynomial.sum_finiteDiff_eval_eq_factorial_mul_coeff _ hdeg 0, hcoeff]
  have hne : (-2 : ℚ) ^ D * (D.factorial : ℚ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero D (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero D))
  rw [mul_comm (D.factorial : ℚ), inv_mul_cancel₀ hne]

/-- **Proposition 16 (b)**: for every `Q ∈ Cslib.BitString.lowDegree ℚ (Fin (2 * b)) d` and every
`e` with `e + d + 1 ≤ D`, `∑ q, μ_D(q) * Q(q) * z(q) ^ e = 0`. -/
theorem sum_rationalCorrelationMeasure_mul_lowDegree {b d M : ℕ} (ω : Fin b → Fin M)
    (hinv : ∀ r : Fin M,
      (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) (d := d)).det ≠ 0)
    (D : ℕ) (hDM : D < M) {Q : (Fin (2 * b) → Bool) → ℚ}
    (hQ : Q ∈ lowDegree ℚ (Fin (2 * b)) d) {e : ℕ} (he : e + d + 1 ≤ D) :
    ∑ q : Fin (2 * b) → Bool,
      rationalCorrelationMeasure (d := d) ω D hDM q * Q q *
        signLinearForm (R := ℚ) (carryWeights ω) q ^ e = 0 := by
  obtain ⟨hPoly, hPoly_deg, hPoly_eval⟩ := exists_poly_sum_levelMeasure_mul ω hinv hQ
  unfold rationalCorrelationMeasure
  have hrew : ∀ q : Fin (2 * b) → Bool,
      ((-2 : ℚ) ^ D * (D.factorial : ℚ))⁻¹ *
          (∑ r : Fin (D + 1), (-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) *
            levelMeasure (d := d) ω ⟨r.val, lt_of_lt_of_le r.isLt hDM⟩ q) *
          Q q * signLinearForm (R := ℚ) (carryWeights ω) q ^ e =
      ((-2 : ℚ) ^ D * (D.factorial : ℚ))⁻¹ *
          ∑ r : Fin (D + 1), (-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) *
            ((levelMeasure (d := d) ω ⟨r.val, lt_of_lt_of_le r.isLt hDM⟩ q *
              signLinearForm (R := ℚ) (carryWeights ω) q ^ e) * Q q) := fun q => by
    rw [mul_assoc, mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  simp_rw [hrew, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  let g : ℚ[X] := (Polynomial.C (levelOffset ω : ℚ) - Polynomial.C 2 * Polynomial.X) ^ e * hPoly
  have hinner : ∀ r : Fin (D + 1),
      ∑ q : Fin (2 * b) → Bool,
        (-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) *
          ((levelMeasure (d := d) ω ⟨r.val, lt_of_lt_of_le r.isLt hDM⟩ q *
            signLinearForm (R := ℚ) (carryWeights ω) q ^ e) * Q q) =
      (-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) * g.eval (r.val : ℚ) := fun r => by
    have hqstep : ∀ q : Fin (2 * b) → Bool,
        (-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) *
          ((levelMeasure (d := d) ω ⟨r.val, lt_of_lt_of_le r.isLt hDM⟩ q *
            signLinearForm (R := ℚ) (carryWeights ω) q ^ e) * Q q) =
        (-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) *
          ((levelOffset ω : ℚ) - 2 * (r.val : ℚ)) ^ e *
            (levelMeasure (d := d) ω ⟨r.val, lt_of_lt_of_le r.isLt hDM⟩ q * Q q) := fun q => by
      rw [levelMeasure_mul_signLinearForm_pow]
      ring
    simp_rw [hqstep, ← Finset.mul_sum, hPoly_eval ⟨r.val, lt_of_lt_of_le r.isLt hDM⟩]
    simp [g, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_X, mul_assoc]
  simp_rw [hinner]
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ =>
    (-1 : ℚ) ^ (D - r) * ((D.choose r : ℕ) : ℚ) * g.eval (r : ℚ)) (D + 1)]
  have hg_lt : g.natDegree < D := by
    have h1 := (affine_pow_natDegree_and_coeff (levelOffset ω : ℚ) e).1
    exact (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 hPoly_deg)).trans_lt (by omega)
  have hfd := Cslib.ForMathlib.Polynomial.sum_finiteDiff_eval_eq_factorial_mul_coeff g hg_lt.le 0
  simp only [zero_add] at hfd
  rw [hfd, Polynomial.coeff_eq_zero_of_natDegree_lt hg_lt, mul_zero, mul_zero]

/-- Denominator bound `2 ^ D * D! * b! * ∏_{r=0}^D |det G_r|` of Proposition 16 (c). -/
def corrMeasureDenomBound {b d M : ℕ} (ω : Fin b → Fin M) (D : ℕ) : ℕ :=
  2 ^ D * D.factorial * b.factorial *
    ∏ r : Fin (D + 1),
      (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) (d := d)).det.natAbs

/-- **Proposition 16 (c)** (fraction and exact `Rat.den` divisibility forms): for every `q`,
the denominator of `μ_D(q)` divides `2 ^ D * D! * b! * ∏_{r=0}^D |det G_r|`. -/
theorem rationalCorrelationMeasure_den_dvd {b d M : ℕ} (ω : Fin b → Fin M)
    (hinv : ∀ r : Fin M,
      (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod M)) (r.val : ZMod M) (d := d)).det ≠ 0)
    (D : ℕ) (hDM : D < M) (q : Fin (2 * b) → Bool) :
    (∃ k : ℤ, rationalCorrelationMeasure (d := d) ω D hDM q =
      (k : ℚ) / (corrMeasureDenomBound (d := d) ω D : ℚ)) ∧
    (rationalCorrelationMeasure (d := d) ω D hDM q).den ∣
      corrMeasureDenomBound (d := d) ω D := by
  let ωZ : Fin b → ZMod M := fun i => ((ω i : ℕ) : ZMod M)
  let P : ℕ := ∏ r : Fin (D + 1),
    (fiberGramMatrix ℤ ωZ (r.val : ZMod M) (d := d)).det.natAbs
  have hPne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ =>
    Int.natAbs_ne_zero.mpr (hinv ⟨r.val, lt_of_lt_of_le r.isLt hDM⟩)
  have hdenom_ne : corrMeasureDenomBound (d := d) ω D ≠ 0 := by
    unfold corrMeasureDenomBound
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero D (by decide))
      (Nat.factorial_ne_zero D)) (Nat.factorial_ne_zero b)) hPne
  have hterm_den : ∀ r ∈ (Finset.univ : Finset (Fin (D + 1))),
      ((-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) *
        levelMeasure (d := d) ω ⟨r.val, lt_of_lt_of_le r.isLt hDM⟩ q).den ∣ b.factorial * P := by
    intro r _
    let r' : Fin M := ⟨r.val, lt_of_lt_of_le r.isLt hDM⟩
    let X := fstBits (q ∘ Fin.cast (two_mul b).symm)
    let Y := sndBits (q ∘ Fin.cast (two_mul b).symm)
    by_cases hcond : X ∈ fiber M ωZ (r'.val : ZMod M) ∧ weight Y = carryCount ω r' X
    · obtain ⟨_, htle⟩ := mul_carryCount_add_eq ω r' hcond.1
      obtain ⟨kX, hkX⟩ := exists_int_fiberSignedMeasure_eq_div_det (d := d) ωZ (r'.val : ZMod M) X
      set detZ := (fiberGramMatrix ℤ ωZ (r'.val : ZMod M) (d := d)).det
      set cN := b.choose (carryCount ω r' X)
      have heq : (-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) *
            levelMeasure (d := d) ω r' q =
          Rat.divInt ((-1 : ℤ) ^ (D - r.val) * (D.choose r.val : ℤ) * kX) (detZ * (cN : ℤ)) := by
        simp only [levelMeasure, ωZ, X, Y, hcond, and_self, ite_true, hkX, Rat.divInt_eq_div, cN]
        push_cast
        ring
      have hdvd1 : ((-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) *
          levelMeasure (d := d) ω r' q).den ∣ cN * detZ.natAbs := by
        rw [heq]
        have h := Int.natAbs_dvd_natAbs.mpr
          (Rat.den_dvd ((-1 : ℤ) ^ (D - r.val) * (D.choose r.val : ℤ) * kX) (detZ * (cN : ℤ)))
        simpa [Int.natAbs_mul, mul_comm] using h
      have hchoose_dvd : cN ∣ b.factorial :=
        ⟨(carryCount ω r' X).factorial * (b - carryCount ω r' X).factorial,
          by linarith [Nat.choose_mul_factorial_mul_factorial htle]⟩
      have hdet_dvd : detZ.natAbs ∣ P := Finset.dvd_prod_of_mem (fun r0 : Fin (D + 1) =>
        (fiberGramMatrix ℤ ωZ (r0.val : ZMod M) (d := d)).det.natAbs) (Finset.mem_univ r)
      exact hdvd1.trans (mul_dvd_mul hchoose_dvd hdet_dvd)
    · change ((-1 : ℚ) ^ (D - r.val) * ((D.choose r.val : ℕ) : ℚ) *
        levelMeasure (d := d) ω r' q).den ∣ b.factorial * P
      simp only [levelMeasure, ωZ, X, Y, hcond, ite_false, mul_zero]
      simp
  have hsum_den := Cslib.ForMathlib.Rat.sum_den_dvd Finset.univ _ (b.factorial * P) hterm_den
  have hpref_den : (((-2 : ℚ) ^ D * (D.factorial : ℚ))⁻¹).den ∣ 2 ^ D * D.factorial := by
    have heq : ((-2 : ℚ) ^ D * (D.factorial : ℚ))⁻¹ =
        Rat.divInt ((-1 : ℤ) ^ D) ((2 ^ D * D.factorial : ℕ) : ℤ) := by
      have h2 : (-2 : ℚ) ^ D = (-1 : ℚ) ^ D * (2 : ℚ) ^ D := by rw [← mul_pow]; norm_num
      have h1 : ((-1 : ℚ) ^ D)⁻¹ = (-1 : ℚ) ^ D :=
        (eq_inv_of_mul_eq_one_left (by rw [← pow_add, ← two_mul, pow_mul]; norm_num)).symm
      rw [Rat.divInt_eq_div, h2, mul_assoc, mul_inv, h1, div_eq_mul_inv]
      push_cast
      ring
    rw [heq]
    exact Int.ofNat_dvd.mp (Rat.den_dvd _ _)
  have hdvd : (rationalCorrelationMeasure (d := d) ω D hDM q).den ∣
      corrMeasureDenomBound (d := d) ω D := by
    unfold rationalCorrelationMeasure corrMeasureDenomBound
    exact (Rat.mul_den_dvd _ _).trans (by
      simpa only [mul_assoc] using mul_dvd_mul hpref_den hsum_den)
  have hclear := Rat.clearDenom_entry hdvd
  have hNne : (corrMeasureDenomBound (d := d) ω D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hdenom_ne
  refine ⟨⟨(rationalCorrelationMeasure (d := d) ω D hDM q).num *
    ((corrMeasureDenomBound (d := d) ω D / (rationalCorrelationMeasure (d := d) ω D hDM q).den :
      ℕ) : ℤ), ?_⟩, hdvd⟩
  rw [eq_div_iff hNne, mul_comm]
  exact hclear

/-- **Proposition 16** (bundled statement, Section 4, p. 22): for every `b ≥ 64`, `d = b / 64`,
`M = 2 ^ (d + 1)`, there exist weights `ω : Fin b → Fin M` and nonzero integers `∆_r = det G_r`
satisfying Equation (30) such that for every `D < M`, the rational signed measure `μ_D` satisfies
(a), (b), and (c).
(Invertible-fiber weights already exist for `1 ≤ b` where `fiberDeg b = 0`; the `64 ≤ b` threshold
is retained to match the paper's `fiberDeg b ≥ 1` regime of Proposition 16.) -/
theorem proposition_16 {b : ℕ} (hb : 64 ≤ b) :
    ∃ ω : Fin b → Fin (fiberMod b),
      (∀ r : ZMod (fiberMod b),
        (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod (fiberMod b))) r
          (d := fiberDeg b)).det ≠ 0) ∧
      (∑ r : ZMod (fiberMod b),
        Real.logb 2 |((fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod (fiberMod b))) r
          (d := fiberDeg b)).det : ℝ)| ≤ (2 : ℝ) ^ b) ∧
      ∀ (D : ℕ) (hDM : D < fiberMod b),
        (∑ q : Fin (2 * b) → Bool,
          rationalCorrelationMeasure (d := fiberDeg b) ω D hDM q *
            signLinearForm (R := ℚ) (carryWeights ω) q ^ D = 1) ∧
        (∀ Q ∈ lowDegree ℚ (Fin (2 * b)) (fiberDeg b), ∀ e : ℕ, e + fiberDeg b + 1 ≤ D →
          ∑ q : Fin (2 * b) → Bool,
            rationalCorrelationMeasure (d := fiberDeg b) ω D hDM q * Q q *
              signLinearForm (R := ℚ) (carryWeights ω) q ^ e = 0) ∧
        (∀ q : Fin (2 * b) → Bool,
          (rationalCorrelationMeasure (d := fiberDeg b) ω D hDM q).den ∣
            corrMeasureDenomBound (d := fiberDeg b) ω D) := by
  obtain ⟨ω, hinv⟩ := exists_weights_fiberGramMatrix_det_ne_zero hb
  have hinvFin : ∀ r : Fin (fiberMod b),
      (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod (fiberMod b)))
        (r.val : ZMod (fiberMod b)) (d := fiberDeg b)).det ≠ 0 :=
    fun r => hinv (r.val : ZMod (fiberMod b))
  refine ⟨ω, hinv,
    sum_logb_abs_det_fiberGramMatrix_le (fun i => ((ω i : ℕ) : ZMod (fiberMod b))) hinv,
    fun D hDM => ?_⟩
  exact ⟨sum_rationalCorrelationMeasure_mul_pow ω hinvFin D hDM,
    fun Q hQ e he => sum_rationalCorrelationMeasure_mul_lowDegree ω hinvFin D hDM hQ he,
    fun q => (rationalCorrelationMeasure_den_dvd ω hinvFin D hDM q).2⟩

end CarryLevel

/-! ### Section 4.5: The Correlation Lemma (Lemma 5) -/

section CorrelationLemma

/-- The length threshold `t* = 128 * (⌈log₂ n⌉ + 2)` of Section 3.1 (p. 12). -/
def psmThreshold (n : ℕ) : ℕ :=
  128 * (Nat.clog 2 n + 2)

/-- An integer `s` is admissible for `n` when `s` is even and `t* ≤ s ≤ n` (Section 3.1, p. 12). -/
def IsAdmissible (n s : ℕ) : Prop :=
  Even s ∧ psmThreshold n ≤ s ∧ s ≤ n

/-- The degree parameter `d(s) = ⌊s / 128⌋` of Section 3.1 (p. 12). -/
def admissibleDeg (s : ℕ) : ℕ :=
  s / 128

/-- `psmThreshold n = 128 * (Nat.clog 2 n + 2)`. -/
@[scoped grind =] theorem psmThreshold_eq (n : ℕ) :
    psmThreshold n = 128 * (Nat.clog 2 n + 2) := rfl

/-- `admissibleDeg s = s / 128`. -/
@[scoped grind =] theorem admissibleDeg_eq (s : ℕ) : admissibleDeg s = s / 128 := rfl

/-- `admissibleDeg s = fiberDeg (s / 2)`. -/
@[scoped grind =] theorem admissibleDeg_eq_fiberDeg (s : ℕ) :
    admissibleDeg s = fiberDeg (s / 2) := by
  rw [admissibleDeg_eq, fiberDeg_eq, Nat.div_div_eq_div_mul]

/-- **Equation (5)** (Section 3.1, p. 12): for every admissible `s`,
`3 * n + 2 * d(s) < 4 * n ≤ 2 ^ (d(s) + 1)`. -/
theorem admissible_param_bounds {n s : ℕ} (hs : IsAdmissible n s) :
    3 * n + 2 * admissibleDeg s < 4 * n ∧ 4 * n ≤ 2 ^ (admissibleDeg s + 1) := by
  rcases hs with ⟨_, hlow, hhigh⟩
  rw [admissibleDeg_eq]
  rw [psmThreshold] at hlow
  refine ⟨by omega, ?_⟩
  have hn_le : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  calc 4 * n = 2 ^ 2 * n := by ring
    _ ≤ 2 ^ 2 * 2 ^ Nat.clog 2 n := Nat.mul_le_mul_left _ hn_le
    _ = 2 ^ (Nat.clog 2 n + 2) := by rw [← pow_add]; congr 1; omega
    _ ≤ 2 ^ (s / 128 + 1) := Nat.pow_le_pow_right (by decide) (by omega)

/-- Elementary growth bound for `n ≥ 16`: `2 * n * (4 * n + 2 ^ (n / 2 + 1)) ≤ 2 ^ n`. -/
private theorem prime_slack_bound {n : ℕ} (hn : 16 ≤ n) :
    2 * n * (4 * n + 2 ^ (n / 2 + 1)) ≤ 2 ^ n := by
  have hlin : ∀ k : ℕ, 6 ≤ k → 4 * k + 8 ≤ 2 ^ k := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k _ ih => rw [pow_succ]; omega
  set k := n - n / 2 - 2
  have h2n : 2 * n ≤ 2 ^ k := (by omega : 2 * n ≤ 4 * k + 8).trans (hlin k (by omega))
  have h4n : 4 * n ≤ 2 ^ (n / 2 + 1) := by
    have := h2n.trans (Nat.pow_le_pow_right (by decide) (by omega : k ≤ n / 2))
    rw [pow_succ]; omega
  calc 2 * n * (4 * n + 2 ^ (n / 2 + 1))
      ≤ 2 ^ k * (2 ^ (n / 2 + 1) + 2 ^ (n / 2 + 1)) :=
        Nat.mul_le_mul h2n (Nat.add_le_add_right h4n _)
    _ = 2 ^ (k + (n / 2 + 2)) := by rw [← two_mul, ← pow_succ', ← pow_add]
    _ = 2 ^ n := by congr 1; omega

/-- Clearing a common denominator `N` coprime to prime `p` transfers rational sum identities
`∑ q, x q * f q = c` to `ZMod p`. -/
private theorem sum_clearDenom_mod_prime {ι : Type*} [Fintype ι] {p N : ℕ} [Fact p.Prime]
    (hpN : ¬ p ∣ N) {x : ι → ℚ} (hden : ∀ q, (x q).den ∣ N) (f : ι → ℤ) (c : ℤ)
    (hsum : ∑ q : ι, x q * (f q : ℚ) = (c : ℚ)) :
    ∑ q : ι, ((N : ZMod p)⁻¹ * (((x q).num * ((N / (x q).den : ℕ) : ℤ) : ℤ) : ZMod p)) *
        (f q : ZMod p) = (c : ZMod p) := by
  have hQ : (∑ q : ι, ((x q).num * ((N / (x q).den : ℕ) : ℤ) : ℚ) * (f q : ℚ)) =
      (N : ℚ) * (c : ℚ) := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by rw [← mul_assoc, Rat.clearDenom_entry (hden q)]; simp
  have hZ : (∑ q : ι, (x q).num * ((N / (x q).den : ℕ) : ℤ) * f q) = (N : ℤ) * c := by
    exact_mod_cast hQ
  have hM : (∑ q : ι, (((x q).num * ((N / (x q).den : ℕ) : ℤ) : ℤ) : ZMod p) * (f q : ZMod p)) =
      (N : ZMod p) * (c : ZMod p) := by
    simpa [map_sum] using congrArg (Int.castRingHom (ZMod p)) hZ
  have hNne : (N : ZMod p) ≠ 0 := fun h => hpN ((ZMod.natCast_eq_zero_iff N p).mp h)
  calc ∑ q : ι, ((N : ZMod p)⁻¹ * (((x q).num * ((N / (x q).den : ℕ) : ℤ) : ℤ) : ZMod p)) *
          (f q : ZMod p)
      = (N : ZMod p)⁻¹ * ∑ q : ι,
          (((x q).num * ((N / (x q).den : ℕ) : ℤ) : ℤ) : ZMod p) * (f q : ZMod p) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = (N : ZMod p)⁻¹ * ((N : ZMod p) * (c : ZMod p)) := by rw [hM]
    _ = (c : ZMod p) := by rw [← mul_assoc, inv_mul_cancel₀ hNne, one_mul]

/-- A prime `p > max (2, D, b)` not dividing `∏_r |det G_r|` does not divide
`corrMeasureDenomBound`. -/
private theorem prime_not_dvd_corrMeasureDenomBound {b p D : ℕ} [Fact p.Prime]
    (ω : Fin b → Fin (fiberMod b)) (hD_lt_M : D < fiberMod b) (hp_gt_D : D < p)
    (hp_gt_b : b < p) (hp_odd : 2 < p)
    (hp_good : ¬ p ∣ ∏ r : ZMod (fiberMod b),
      (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod (fiberMod b))) r
        (d := fiberDeg b)).det.natAbs) :
    ¬ p ∣ corrMeasureDenomBound (d := fiberDeg b) ω D := by
  have hp : p.Prime := Fact.out
  simp only [corrMeasureDenomBound, hp.dvd_mul, not_or]
  refine ⟨⟨⟨fun h => absurd (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h)) (by omega),
    fun h => absurd (hp.dvd_factorial.mp h) (by omega)⟩,
    fun h => absurd (hp.dvd_factorial.mp h) (by omega)⟩, fun hprod => hp_good (hprod.trans ?_)⟩
  have hinj : Set.InjOn (fun r : Fin (D + 1) => (r.val : ZMod (fiberMod b)))
      (Finset.univ : Finset (Fin (D + 1))) :=
    fun r₁ _ r₂ _ h => Fin.ext <| by
      simpa only [Nat.mod_eq_of_lt (lt_of_lt_of_le r₁.isLt hD_lt_M),
        Nat.mod_eq_of_lt (lt_of_lt_of_le r₂.isLt hD_lt_M)] using
          (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
  rw [← Finset.prod_image (f := fun r : ZMod (fiberMod b) =>
    (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod (fiberMod b))) r
      (d := fiberDeg b)).det.natAbs) hinj]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)

private theorem signLinearForm_pow_intCast (R : Type*) [CommRing R] {s : ℕ} (θ : Fin s → ℤ)
    (q : Fin s → Bool) (k : ℕ) :
    ((signLinearForm (R := ℤ) θ q ^ k : ℤ) : R) = signLinearForm (R := R) θ q ^ k := by
  rw [Int.cast_pow, ← Int.coe_castRingHom, map_signLinearForm]

/-- Reduction of a single rational correlation measure from `ℚ` to `ZMod p` for a good prime `p`. -/
private theorem reduce_correlation_measure_mod_prime {b s p m : ℕ} [Fact p.Prime]
    (hs : 2 * b = s) (ω : Fin b → Fin (fiberMod b))
    (hinv : ∀ r : ZMod (fiberMod b),
      (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod (fiberMod b))) r
        (d := fiberDeg b)).det ≠ 0)
    (hD_lt_M : m + 2 * fiberDeg b < fiberMod b)
    (hp_gt_D : m + 2 * fiberDeg b < p) (hp_gt_b : b < p) (hp_odd : 2 < p)
    (hp_good : ¬ p ∣ ∏ r : ZMod (fiberMod b),
      (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod (fiberMod b))) r
        (d := fiberDeg b)).det.natAbs) :
    ∃ μ : (Fin s → Bool) → ZMod p,
      (∑ q : Fin s → Bool,
        μ q * signLinearForm (R := ZMod p) (fun ℓ => carryWeights ω (Fin.cast hs.symm ℓ)) q ^
          (m + 2 * fiberDeg b) = 1) ∧
      ∀ Q ∈ lowDegree (ZMod p) (Fin s) (fiberDeg b),
        ∀ e : ℕ, e + fiberDeg b + 1 ≤ m + 2 * fiberDeg b →
          ∑ q : Fin s → Bool,
            μ q * Q q *
              signLinearForm (R := ZMod p) (fun ℓ => carryWeights ω (Fin.cast hs.symm ℓ)) q ^ e =
            0 := by
  subst hs
  set D := m + 2 * fiberDeg b
  set N := corrMeasureDenomBound (d := fiberDeg b) ω D
  have hinvFin : ∀ r : Fin (fiberMod b), _ := fun r => hinv (r.val : ZMod (fiberMod b))
  have hpN := prime_not_dvd_corrMeasureDenomBound ω hD_lt_M hp_gt_D hp_gt_b hp_odd hp_good
  let x := rationalCorrelationMeasure (d := fiberDeg b) ω D hD_lt_M
  have hden : ∀ q, (x q).den ∣ N :=
    fun q => (rationalCorrelationMeasure_den_dvd ω hinvFin D hD_lt_M q).2
  let μ : (Fin (2 * b) → Bool) → ZMod p :=
    fun q => (N : ZMod p)⁻¹ * (((x q).num * ((N / (x q).den : ℕ) : ℤ) : ℤ) : ZMod p)
  refine ⟨μ, ?_, fun Q hQ e he => ?_⟩
  · simpa [μ, signLinearForm_pow_intCast (ZMod p)] using
      sum_clearDenom_mod_prime hpN hden
        (fun q => signLinearForm (R := ℤ) (carryWeights ω) q ^ D) 1
        (by simpa [x, signLinearForm_pow_intCast ℚ] using
          sum_rationalCorrelationMeasure_mul_pow ω hinvFin D hD_lt_M)
  · refine Submodule.span_induction (p := fun Q _ =>
        ∑ q : Fin (2 * b) → Bool,
          μ q * Q q * signLinearForm (R := ZMod p) (carryWeights ω) q ^ e = 0)
      ?_ (by simp) ?_ ?_ hQ
    · rintro _ ⟨A, hA, rfl⟩
      have hmon : ∀ (R : Type) [CommRing R] (q : Fin (2 * b) → Bool),
          ((monomial ℤ A q : ℤ) : R) = monomial R A q := fun R _ q => by
        simp only [monomial_apply]; split_ifs <;> simp
      have hq := sum_rationalCorrelationMeasure_mul_lowDegree ω hinvFin D hD_lt_M
        (monomial_mem_lowDegree (R := ℚ) hA) he
      simpa [μ, hmon (ZMod p), signLinearForm_pow_intCast (ZMod p), mul_assoc] using
        sum_clearDenom_mod_prime hpN hden
          (fun q => monomial ℤ A q * signLinearForm (R := ℤ) (carryWeights ω) q ^ e) 0
          (by simpa [x, hmon ℚ, signLinearForm_pow_intCast ℚ, mul_assoc] using hq)
    · intro Q₁ Q₂ _ _ h₁ h₂
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, h₁, h₂, add_zero]
    · intro c Q₁ _ h₁
      have hscale : ∀ q, μ q * (c • Q₁) q * signLinearForm (R := ZMod p) (carryWeights ω) q ^ e =
          c * (μ q * Q₁ q * signLinearForm (R := ZMod p) (carryWeights ω) q ^ e) := fun q => by
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp only [hscale, ← Finset.mul_sum, h₁, mul_zero]

/-- Counting pigeonhole step of Section 4.5 (p. 26): if `n ≥ 16` and `#badPrimes < 2 ^ (n / 2 + 1)`,
then there exists a prime `p ≤ 2 ^ n` with `4 * n < p` avoiding `badPrimes`. -/
private theorem exists_good_prime_not_mem_badPrimes {n : ℕ} (hn : 16 ≤ n)
    {badPrimes : Finset ℕ} (hbad : #badPrimes < 2 ^ (n / 2 + 1)) :
    ∃ p ∈ Nat.primesLE (2 ^ n), 4 * n < p ∧ p ∉ badPrimes := by
  let smallPrimes : Finset ℕ := (Nat.primesLE (2 ^ n)).filter fun p => p ≤ 4 * n
  have hsmall_card : #smallPrimes ≤ 4 * n := (Finset.card_le_card fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Finset.mem_filter.mp hp).2,
      (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2⟩).trans (Nat.card_primesLE_le (4 * n))
  by_contra hall
  push Not at hall
  have hsub : Nat.primesLE (2 ^ n) ⊆ smallPrimes ∪ badPrimes := fun p hp =>
    Finset.mem_union.mpr <| if hle : p ≤ 4 * n then Or.inl (Finset.mem_filter.mpr ⟨hp, hle⟩)
      else Or.inr (hall p hp (not_le.mp hle))
  have hcard_le : #(Nat.primesLE (2 ^ n)) < 4 * n + 2 ^ (n / 2 + 1) := by
    finset_card [Nat.primesLE (2 ^ n), smallPrimes, badPrimes]
  have hlt := Nat.mul_lt_mul_of_pos_left hcard_le (by omega : 0 < 2 * n)
  linarith [Cslib.ForMathlib.NumberTheory.card_primesLE_two_pow_ge (by omega : 1 ≤ n),
    prime_slack_bound hn]

/-- **Lemma 5 (Correlation Lemma, Section 3.1 p. 13 & Section 4.5 p. 26)**: for every `n ≥ 16`,
there exist a prime `p` with `4 * n < p ≤ 2 ^ n` and, for every admissible `s`, integer weights
`θ : Fin s → ℤ` such that for every `m ≤ 3 * n` there is a measure `μ : (Fin s → Bool) → ZMod p`
satisfying Equations (7) and (8) with `d = admissibleDeg s` and `D = m + 2 * d`.
(Existence of a prime `4 * n < p ≤ 2 ^ n` already holds from `5 ≤ n`, while `IsAdmissible n s` is
first inhabited at `n = 1664`; the `16 ≤ n` threshold matches the elementary prime-slack inequality
`2 * n * (4 * n + 2 ^ (n / 2 + 1)) ≤ 2 ^ n` used in the pigeonhole argument.) -/
theorem exists_prime_and_correlation_measures {n : ℕ} (hn : 16 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * n < p ∧ p ≤ 2 ^ n ∧
      ∀ s : ℕ, IsAdmissible n s →
        ∃ θ : Fin s → ℤ, ∀ m : ℕ, m ≤ 3 * n →
          ∃ μ : (Fin s → Bool) → ZMod p,
            (∑ q : Fin s → Bool,
              μ q * signLinearForm (R := ZMod p) θ q ^ (m + 2 * admissibleDeg s) = 1) ∧
            ∀ Q ∈ lowDegree (ZMod p) (Fin s) (admissibleDeg s),
              ∀ e : ℕ, e + admissibleDeg s + 1 ≤ m + 2 * admissibleDeg s →
                ∑ q : Fin s → Bool,
                  μ q * Q q * signLinearForm (R := ZMod p) θ q ^ e = 0 := by
  classical
  let admSet : Finset ℕ := (Finset.range (n + 1)).filter (IsAdmissible n)
  have hω_exists : ∀ s : ℕ, ∃ ω : Fin (s / 2) → Fin (fiberMod (s / 2)),
      IsAdmissible n s → ∀ r : ZMod (fiberMod (s / 2)),
        (fiberGramMatrix ℤ (fun i => ((ω i : ℕ) : ZMod (fiberMod (s / 2)))) r
          (d := fiberDeg (s / 2))).det ≠ 0 := fun s =>
    if hs : IsAdmissible n s then
      let ⟨ω, hω⟩ := exists_weights_fiberGramMatrix_det_ne_zero (by have := hs.2.1; grind)
      ⟨ω, fun _ => hω⟩
    else ⟨fun _ => ⟨0, NeZero.pos _⟩, fun h => (hs h).elim⟩
  choose ωFam hωFam using hω_exists
  let detProd : ℕ → ℕ := fun s => ∏ r : ZMod (fiberMod (s / 2)),
    (fiberGramMatrix ℤ (fun i => ((ωFam s i : ℕ) : ZMod (fiberMod (s / 2)))) r
      (d := fiberDeg (s / 2))).det.natAbs
  let badPrimes : Finset ℕ := admSet.biUnion fun s => (detProd s).primeFactors
  have hbad_card : #badPrimes < 2 ^ (n / 2 + 1) := by
    have h2 : ∑ s ∈ admSet, #((detProd s).primeFactors) ≤ ∑ s ∈ admSet, 2 ^ (s / 2) :=
      Finset.sum_le_sum fun s _ => (Nat.card_primeFactors_le_log (detProd s)).trans <|
        (Nat.log_mono_right (prod_natAbs_det_fiberGramMatrix_le _)).trans_eq
          (Nat.log_pow (by decide) _)
    have h3 : ∑ s ∈ admSet, 2 ^ (s / 2) ≤ ∑ b ∈ Finset.range (n / 2 + 1), 2 ^ b := by
      rw [← Finset.sum_image (g := fun s => s / 2) fun s₁ hs₁ s₂ hs₂ heq => by
        rcases (Finset.mem_filter.mp hs₁).2.1 with ⟨k₁, rfl⟩
        rcases (Finset.mem_filter.mp hs₂).2.1 with ⟨k₂, rfl⟩
        dsimp only at heq; omega]
      refine Finset.sum_le_sum_of_subset fun b hb => ?_
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_filter.mp hs).2.2.2))
    have hgeom : ∑ b ∈ Finset.range (n / 2 + 1), 2 ^ b < 2 ^ (n / 2 + 1) := by
      rw [Nat.geomSum_eq (by decide) (n / 2 + 1)]; simp
    exact ((Finset.card_biUnion_le.trans h2).trans h3).trans_lt hgeom
  obtain ⟨p, hp_mem, hp_gt, hp_not_bad⟩ := exists_good_prime_not_mem_badPrimes hn hbad_card
  obtain ⟨hp_le, hp_prime⟩ := Nat.mem_primesLE.mp hp_mem
  have : Fact p.Prime := ⟨hp_prime⟩
  refine ⟨p, hp_prime, hp_gt, hp_le, fun s hs => ?_⟩
  have hs_even : 2 * (s / 2) = s := by rcases hs.1 with ⟨k, rfl⟩; omega
  have hp_good : ¬ p ∣ detProd s := fun hdvd => hp_not_bad <| Finset.mem_biUnion.mpr
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hs.2.2), hs⟩,
      Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd,
        (Finset.prod_pos fun r _ => Int.natAbs_pos.mpr (hωFam s hs r)).ne'⟩⟩
  refine ⟨fun ℓ => carryWeights (ωFam s) (Fin.cast hs_even.symm ℓ), fun m hm => ?_⟩
  obtain ⟨hD_lt_4n, h4n_le_M⟩ := admissible_param_bounds hs
  have hD_lt_M : m + 2 * fiberDeg (s / 2) < fiberMod (s / 2) := by
    rw [fiberMod, ← admissibleDeg_eq_fiberDeg]; omega
  simpa only [← admissibleDeg_eq_fiberDeg] using
    reduce_correlation_measure_mod_prime hs_even (ωFam s) (hωFam s hs) hD_lt_M
      (by grind : m + 2 * fiberDeg (s / 2) < p) (by have := hs.2.2; omega) (by omega) hp_good

end CorrelationLemma

section Witnesses

-- Non-vacuous witnesses for Lemma 19, Proposition 16 (b = 64, D = 2 and D = 3),
-- Lemma 5 (non-vacuous at n = 1664, s = 1664 and boundary at n = 16), and all `scoped grind` tags.
private example :
    2 ^ 1 ≤ 2 * 1 * #(Nat.primesLE (2 ^ 1)) ∧
      2 ^ 2 ≤ 2 * 2 * #(Nat.primesLE (2 ^ 2)) ∧
      2 ^ 4 ≤ 2 * 4 * #(Nat.primesLE (2 ^ 4)) ∧
      2 ^ 16 ≤ 2 * 16 * #(Nat.primesLE (2 ^ 16)) ∧
      (2 : ℝ) ^ 16 / (2 * (16 : ℝ)) ≤ (#(Nat.primesLE (2 ^ 16)) : ℝ) :=
  ⟨Cslib.ForMathlib.NumberTheory.card_primesLE_two_pow_ge (by decide),
    Cslib.ForMathlib.NumberTheory.card_primesLE_two_pow_ge (by decide),
    Cslib.ForMathlib.NumberTheory.card_primesLE_two_pow_ge (by decide),
    Cslib.ForMathlib.NumberTheory.card_primesLE_two_pow_ge (by decide),
    Cslib.ForMathlib.NumberTheory.card_primesLE_two_pow_ge_real (by decide)⟩

private example :
    ∃ ω : Fin 64 → Fin (fiberMod 64),
      (∑ q : Fin (2 * 64) → Bool,
        rationalCorrelationMeasure (d := fiberDeg 64) ω 2 (by decide) q *
          signLinearForm (R := ℚ) (carryWeights ω) q ^ 2 = 1) ∧
      (∑ q : Fin (2 * 64) → Bool,
        rationalCorrelationMeasure (d := fiberDeg 64) ω 3 (by decide) q *
          signLinearForm (R := ℚ) (carryWeights ω) q ^ 3 = 1) ∧
      (∑ q : Fin (2 * 64) → Bool,
        rationalCorrelationMeasure (d := fiberDeg 64) ω 3 (by decide) q *
          (1 : ℚ) * signLinearForm (R := ℚ) (carryWeights ω) q ^ 1 = 0) ∧
      (∀ q : Fin (2 * 64) → Bool,
        (rationalCorrelationMeasure (d := fiberDeg 64) ω 3 (by decide) q).den ∣
          corrMeasureDenomBound (d := fiberDeg 64) ω 3) := by
  obtain ⟨ω, _, _, hprop⟩ := proposition_16 (b := 64) le_rfl
  obtain ⟨ha2, _, _⟩ := hprop 2 (by decide)
  obtain ⟨ha3, hb3, hc3⟩ := hprop 3 (by decide)
  have hone : (fun _ : Fin (2 * 64) → Bool => (1 : ℚ)) ∈
      lowDegree ℚ (Fin (2 * 64)) (fiberDeg 64) := by
    have h1 : (1 : (Fin (2 * 64) → Bool) → ℚ) ∈ lowDegree ℚ (Fin (2 * 64)) (fiberDeg 64) := by
      simpa [monomial_empty] using monomial_mem_lowDegree (R := ℚ)
        (S := (∅ : Finset (Fin (2 * 64)))) (D := fiberDeg 64) (by simp)
    exact h1
  exact ⟨ω, ha2, ha3, hb3 _ hone 1 (by decide), hc3⟩

private example :
    IsAdmissible 1664 1664 ∧
      ∃ p : ℕ, Nat.Prime p ∧ 4 * 1664 < p ∧ p ≤ 2 ^ 1664 ∧
        ∃ θ : Fin 1664 → ℤ, ∃ μ : (Fin 1664 → Bool) → ZMod p,
          (∑ q : Fin 1664 → Bool, μ q * signLinearForm (R := ZMod p) θ q ^ 27 = 1) ∧
          (∑ q : Fin 1664 → Bool,
            μ q * (1 : ZMod p) * signLinearForm (R := ZMod p) θ q ^ 13 = 0) := by
  have hclog : Nat.clog 2 1664 = 11 := by
    apply le_antisymm
    · exact Nat.clog_le_of_le_pow (by decide)
    · exact Nat.lt_of_not_ge fun h =>
        absurd ((Nat.le_pow_clog (by decide) 1664).trans (Nat.pow_le_pow_right (by decide) h))
          (by decide)
  have hadm : IsAdmissible 1664 1664 := by
    refine ⟨⟨832, rfl⟩, ?_, le_rfl⟩
    rw [psmThreshold_eq, hclog]
  obtain ⟨p, hp, hgt, hle, hfam⟩ := exists_prime_and_correlation_measures (n := 1664) (by decide)
  obtain ⟨θ, hθ⟩ := hfam 1664 hadm
  obtain ⟨μ, h7, h8⟩ := hθ 1 (by decide)
  have hd : admissibleDeg 1664 = 13 := rfl
  have hone : (fun _ : Fin 1664 → Bool => (1 : ZMod p)) ∈
      lowDegree (ZMod p) (Fin 1664) (admissibleDeg 1664) := by
    have h1 : (1 : (Fin 1664 → Bool) → ZMod p) ∈
        lowDegree (ZMod p) (Fin 1664) (admissibleDeg 1664) := by
      simpa [monomial_empty] using monomial_mem_lowDegree (R := ZMod p)
        (S := (∅ : Finset (Fin 1664))) (D := admissibleDeg 1664) (by simp)
    exact h1
  exact ⟨hadm, p, hp, hgt, hle, θ, μ, by simpa [hd] using h7,
    by simpa [hd] using h8 _ hone 13 (by omega)⟩

private example :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * 16 < p ∧ p ≤ 2 ^ 16 := by
  obtain ⟨p, hp, hgt, hle, _⟩ := exists_prime_and_correlation_measures (n := 16) le_rfl
  exact ⟨p, hp, hgt, hle⟩

private example (n s : ℕ) :
    psmThreshold n = 128 * (Nat.clog 2 n + 2) ∧
      admissibleDeg s = s / 128 ∧
      admissibleDeg s = fiberDeg (s / 2) := by
  grind

end Witnesses

end Cslib.Polynomial.FiberSignedMeasure
