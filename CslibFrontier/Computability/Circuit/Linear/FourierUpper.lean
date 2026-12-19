/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.AffineComplexity
public import CslibFrontier.Computability.Circuit.Linear.FourierBlock
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import CslibFrontier.Foundations.Data.ZMod.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Upper bounds and unconditional linear lower bounds for batched finite abelian Fourier transforms

This module establishes concrete and asymptotic upper bounds on `Cslib.Circuits.linearComplexity`
for finite abelian Fourier transforms and batches of `Cslib.Circuits.FourierBlock`, together with
the unconditional linear rank lower bound `J * n ≤ linearComplexity (batchMatrix B)`.

## Main results

* `Cslib.Circuits.linearComplexity_inverseFourierMatrix`,
  `Cslib.Circuits.FourierBlock.linearComplexity_matrix`: forward and normalized inverse transforms
  have identical `linearComplexity`.
* `Cslib.Circuits.linearComplexity_dftMatrix_mul_le`,
  `Cslib.Circuits.linearComplexity_dftMatrix_two_pow_le`,
  `Cslib.Circuits.linearComplexity_dftMatrix_three_pow_le`: Cooley–Tukey recursion and exact
  radix-2 (`≤ k * 2^k`) and radix-3 (`≤ 2 * k * 3^k`) bounds.
* `Cslib.Circuits.linearComplexity_batchMatrix_le_of_primeFactors_le`: `M`-smooth orders over
  every splitting field satisfy `linearComplexity (batchMatrix B) ≤ M * (J * n) * log₂ n`.
* `Cslib.Circuits.linearComplexity_batchMatrix_le_of_isAlgClosed`: via Rader's reduction to a
  circulant matrix and smooth-power padded convolution (radix-2 if `char ≠ 2`, radix-3 if
  `char = 2`), every batch over an algebraically closed field satisfies
  `linearComplexity (batchMatrix B) ≤ 75 * (J * n) * log₂ n`.
* `Cslib.Circuits.batchFourier_card_le`: unconditionally over every splitting field,
  `J * n ≤ linearComplexity (batchMatrix B)`.

## References

* [OpenAI, *The Logarithmic Exponent of Finite Fourier Transforms*][OpenAI2026FiniteFourier],
  Theorem 1.1
-/

public section

namespace Cslib.Circuits

open scoped Matrix Kronecker

section SymmetryAndElementary

/-- Forward and normalized inverse Fourier matrices have the same `linearComplexity` on any
admissible finite abelian group. -/
theorem linearComplexity_inverseFourierMatrix {G K : Type*} [AddCommGroup G] [Fintype G] [Field K]
    (h : Admissible G K) :
    linearComplexity (inverseFourierMatrix G K) = linearComplexity (fourierMatrix G K) := by
  obtain ⟨e, he⟩ := exists_symmetric_characterEquiv h
  let eRow : Character G K ≃ G := e.symm.trans (Equiv.neg G)
  let eCol : G ≃ Character G K := e
  let M : Matrix G (Character G K) K := Matrix.reindex eRow eCol (fourierMatrix G K)
  have hM (g : G) (χ : Character G K) : M g χ = (χ (Multiplicative.ofAdd (-g)) : K) := by
    change fourierMatrix G K (e (-g)) (e.symm χ) = _
    rw [he (-g) (e.symm χ), e.apply_symm_apply]
    rfl
  have hinv : inverseFourierMatrix G K =
      Matrix.of fun g χ => (Fintype.card G : K)⁻¹ * (1 * M g χ) := by
    ext g χ
    simp only [inverseFourierMatrix, Matrix.of_apply, one_mul, hM]
  have hfwd : M = Matrix.of fun g χ =>
      (Fintype.card G : K) * (1 * inverseFourierMatrix G K g χ) := by
    ext g χ
    simp only [inverseFourierMatrix, Matrix.of_apply, one_mul, hM, mul_inv_cancel_left₀ h.1]
  have hle1 :
      linearComplexity (inverseFourierMatrix G K) ≤ linearComplexity (fourierMatrix G K) := by
    rw [hinv]
    exact (linearComplexity_diagonal_le M _ _).trans_eq (linearComplexity_reindex _ _ _)
  have hle2 :
      linearComplexity (fourierMatrix G K) ≤ linearComplexity (inverseFourierMatrix G K) := by
    rw [← linearComplexity_reindex (fourierMatrix G K) eRow eCol]
    change linearComplexity M ≤ _
    rw [hfwd]
    exact linearComplexity_diagonal_le _ _ _
  exact le_antisymm hle1 hle2

/-- The normalized inverse DFT matrix has the same `linearComplexity` as the forward DFT matrix. -/
@[simp]
theorem linearComplexity_inverseDftMatrix {K : Type*} [Field K] {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) :
    linearComplexity (inverseDftMatrix hζ) = linearComplexity (dftMatrix n ζ) := by
  rw [inverseDftMatrix, linearComplexity_reindex,
    linearComplexity_inverseFourierMatrix (admissible_zmod hζ),
    ← reindex_fourierMatrix_zmod hζ, linearComplexity_reindex]

/-- Every Fourier block matrix has the same `linearComplexity` as `fourierMatrix B.G K`. -/
@[simp]
theorem FourierBlock.linearComplexity_matrix {K : Type*} [Field K] {n : ℕ}
    (B : FourierBlock K n) :
    linearComplexity B.matrix = linearComplexity (fourierMatrix B.G K) := by
  unfold FourierBlock.matrix
  split_ifs
  · rw [linearComplexity_reindex, linearComplexity_inverseFourierMatrix B.admissible]
  · rw [linearComplexity_reindex]

end SymmetryAndElementary

section CooleyTukey

/-- Cooley–Tukey complexity recursion for `dftMatrix (a * b) ω` when `ω ^ (a * b) = 1`. -/
theorem linearComplexity_dftMatrix_mul_le {K : Type*} [Semiring K] {a b : ℕ}
    {ω : K} (hω : ω ^ (a * b) = 1) :
    linearComplexity (dftMatrix (a * b) ω) ≤
      a * linearComplexity (dftMatrix b (ω ^ a)) + b * linearComplexity (dftMatrix a (ω ^ b)) := by
  let eOut : Fin a × Fin b ≃ Fin (a * b) :=
    (Equiv.prodComm (Fin a) (Fin b)).trans (finProdFinEquiv.trans (finCongr (Nat.mul_comm b a)))
  let eIn : Fin a × Fin b ≃ Fin (a * b) := finProdFinEquiv
  have hfac := dftMatrix_mul_factorization hω
  rw [← linearComplexity_reindex (dftMatrix (a * b) ω) eOut.symm eIn.symm, hfac]
  let L := Matrix.reindex (Equiv.prodComm (Fin b) (Fin a)) (Equiv.prodComm (Fin b) (Fin a))
    (Matrix.blockDiagonal fun _ : Fin a => dftMatrix b (ω ^ a))
  let D := Matrix.diagonal (fun p : Fin a × Fin b => ω ^ (p.fst.val * p.snd.val))
  let R := Matrix.blockDiagonal fun _ : Fin b => dftMatrix a (ω ^ b)
  have hL : linearComplexity L ≤ a * linearComplexity (dftMatrix b (ω ^ a)) := by
    rw [show linearComplexity L = _ from linearComplexity_reindex ..]
    simpa using linearComplexity_blockDiagonal_le (Fin a) (dftMatrix b (ω ^ a))
  have hD : linearComplexity D = 0 := linearComplexity_diagonal _
  have hR : linearComplexity R ≤ b * linearComplexity (dftMatrix a (ω ^ b)) := by
    simpa using linearComplexity_blockDiagonal_le (Fin b) (dftMatrix a (ω ^ b))
  calc
    linearComplexity (L * D * R) ≤ linearComplexity (L * D) + linearComplexity R :=
      linearComplexity_mul_le _ _
    _ ≤ linearComplexity L + linearComplexity D + linearComplexity R :=
      Nat.add_le_add_right (linearComplexity_mul_le L D) _
    _ ≤ a * linearComplexity (dftMatrix b (ω ^ a)) +
          b * linearComplexity (dftMatrix a (ω ^ b)) := by
      rw [hD, add_zero]
      exact Nat.add_le_add hL hR

/-- General radix-`b` FFT upper bound: if every `b`-th root of unity satisfies
`linearComplexity (dftMatrix b ζ) ≤ c * b`, then
`linearComplexity (dftMatrix (b ^ k) ω) ≤ c * k * b ^ k` whenever `ω ^ (b ^ k) = 1`. -/
theorem linearComplexity_dftMatrix_pow_le {K : Type*} [Semiring K]
    {b c : ℕ} (hbase : ∀ ζ : K, ζ ^ b = 1 → linearComplexity (dftMatrix b ζ) ≤ c * b) :
    ∀ (k : ℕ) {ω : K}, ω ^ (b ^ k) = 1 →
      linearComplexity (dftMatrix (b ^ k) ω) ≤ c * k * b ^ k
  | 0, ω, _ => by
    rw [pow_zero, mul_zero, zero_mul]
    simpa using linearComplexity_le_card_mul_pred (dftMatrix 1 ω)
  | k + 1, ω, hω => by
    have hpow : b ^ (k + 1) = b * b ^ k := by ring
    have hω' : ω ^ (b * b ^ k) = 1 := by rwa [← hpow]
    have hre : Matrix.reindex (finCongr hpow) (finCongr hpow) (dftMatrix (b ^ (k + 1)) ω) =
        dftMatrix (b * b ^ k) ω := by
      ext i j; simp [dftMatrix, Matrix.reindex_apply]
    rw [← linearComplexity_reindex (dftMatrix (b ^ (k + 1)) ω) (finCongr hpow) (finCongr hpow), hre]
    have hstep := linearComplexity_dftMatrix_mul_le hω'
    have hih := linearComplexity_dftMatrix_pow_le hbase k (ω := ω ^ b)
      (by rw [← pow_mul]; exact hω')
    have hb_step := hbase (ω ^ (b ^ k)) (by rw [← pow_mul, mul_comm]; exact hω')
    calc
      linearComplexity (dftMatrix (b * b ^ k) ω) ≤
          b * linearComplexity (dftMatrix (b ^ k) (ω ^ b)) +
            b ^ k * linearComplexity (dftMatrix b (ω ^ (b ^ k))) := hstep
      _ ≤ b * (c * k * b ^ k) + b ^ k * (c * b) :=
        Nat.add_le_add (Nat.mul_le_mul_left b hih) (Nat.mul_le_mul_left (b ^ k) hb_step)
      _ = c * (k + 1) * b ^ (k + 1) := by ring

/-- Radix-2 FFT upper bound: `linearComplexity (dftMatrix (2 ^ k) ω) ≤ k * 2 ^ k` whenever
`ω ^ (2 ^ k) = 1`. -/
theorem linearComplexity_dftMatrix_two_pow_le {K : Type*} [Semiring K]
    (k : ℕ) {ω : K} (hω : ω ^ (2 ^ k) = 1) :
    linearComplexity (dftMatrix (2 ^ k) ω) ≤ k * 2 ^ k := by
  simpa using linearComplexity_dftMatrix_pow_le (b := 2) (c := 1)
    (fun ζ _ => by simpa using linearComplexity_le_card_mul_pred (dftMatrix 2 ζ)) k hω

/-- Radix-3 FFT upper bound: `linearComplexity (dftMatrix (3 ^ k) ω) ≤ 2 * k * 3 ^ k` whenever
`ω ^ (3 ^ k) = 1`. -/
theorem linearComplexity_dftMatrix_three_pow_le {K : Type*} [Semiring K]
    (k : ℕ) {ω : K} (hω : ω ^ (3 ^ k) = 1) :
    linearComplexity (dftMatrix (3 ^ k) ω) ≤ 2 * k * 3 ^ k :=
  linearComplexity_dftMatrix_pow_le (b := 3) (c := 2)
    (fun ζ _ => by simpa using linearComplexity_le_card_mul_pred (dftMatrix 3 ζ)) k hω

/-- Real-valued radix-3 FFT upper bound matching the logarithmic scale `2 * 3^k * log₂(3^k)`. -/
theorem linearComplexity_dftMatrix_three_pow_real_le {K : Type*} [Semiring K]
    (k : ℕ) {ω : K} (hω : ω ^ (3 ^ k) = 1) :
    (linearComplexity (dftMatrix (3 ^ k) ω) : ℝ) ≤
      2 * ((3 ^ k : ℕ) : ℝ) * Real.logb 2 ((3 ^ k : ℕ) : ℝ) := by
  have hnat : (linearComplexity (dftMatrix (3 ^ k) ω) : ℝ) ≤ 2 * (k : ℝ) * ((3 ^ k : ℕ) : ℝ) := by
    exact_mod_cast linearComplexity_dftMatrix_three_pow_le k hω
  have hlog3 : (1 : ℝ) ≤ Real.logb 2 3 := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
  have hlog : (k : ℝ) ≤ Real.logb 2 ((3 ^ k : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  calc
    (linearComplexity (dftMatrix (3 ^ k) ω) : ℝ) ≤ 2 * (k : ℝ) * ((3 ^ k : ℕ) : ℝ) := hnat
    _ = 2 * ((3 ^ k : ℕ) : ℝ) * (k : ℝ) := by ring
    _ ≤ 2 * ((3 ^ k : ℕ) : ℝ) * Real.logb 2 ((3 ^ k : ℕ) : ℝ) := by
      gcongr

end CooleyTukey

section PrimeFactorLifting

private theorem linearComplexity_fourierMatrix_prod_le {G H K : Type*}
    [AddCommGroup G] [Fintype G] [AddCommGroup H] [Fintype H] [Field K]
    (hH : Admissible H K) :
    linearComplexity (fourierMatrix (G × H) K) ≤
      Fintype.card H * linearComplexity (fourierMatrix G K) +
        Fintype.card G * linearComplexity (fourierMatrix H K) := by
  rw [← linearComplexity_reindex (fourierMatrix (G × H) K)
    (characterProdEquiv (G := G) (H := H) (K := K)) (Equiv.refl (G × H)),
    fourierMatrix_prod_reindex]
  have h := linearComplexity_kronecker_le (fourierMatrix G K) (fourierMatrix H K)
  rwa [card_character H K hH] at h

private theorem real_logb_two_mul_nat {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Real.logb 2 ((a * b : ℕ) : ℝ) = Real.logb 2 (a : ℝ) + Real.logb 2 (b : ℝ) := by
  rw [Nat.cast_mul, Real.logb_mul (Nat.cast_ne_zero.mpr ha) (Nat.cast_ne_zero.mpr hb)]

/-- Lifting a prime-order DFT bound `≤ C * p * log₂ p` to all cyclic orders `n ≥ 1`. -/
theorem linearComplexity_dftMatrix_le_of_prime_bound {K : Type*} [CommSemiring K] {C : ℝ} :
    ∀ (n : ℕ), 1 ≤ n → ∀ {ζ : K}, IsPrimitiveRoot ζ n →
      (∀ p : ℕ, p.Prime → p ∣ n → ∀ ω : K, IsPrimitiveRoot ω p →
        (linearComplexity (dftMatrix p ω) : ℝ) ≤ C * (p : ℝ) * Real.logb 2 p) →
      (linearComplexity (dftMatrix n ζ) : ℝ) ≤ C * (n : ℝ) * Real.logb 2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn ζ hζ hprimes
    by_cases hn1 : n = 1
    · subst hn1
      have h0 : linearComplexity (dftMatrix 1 ζ) = 0 :=
        Nat.eq_zero_of_le_zero (by simpa using linearComplexity_le_card_mul_pred (dftMatrix 1 ζ))
      simp [h0]
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      let m := n / p
      have hpm : p * m = n := Nat.mul_div_cancel' hpdvd
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hpdvd) hp.pos
      have hm_lt : m < n := Nat.div_lt_self (by omega) hp.one_lt
      have hre : Matrix.reindex (finCongr hpm.symm) (finCongr hpm.symm) (dftMatrix n ζ) =
          dftMatrix (p * m) ζ := by
        ext i j; simp [dftMatrix, Matrix.reindex_apply]
      have hct : linearComplexity (dftMatrix n ζ) ≤
          p * linearComplexity (dftMatrix m (ζ ^ p)) +
            m * linearComplexity (dftMatrix p (ζ ^ m)) := by
        rw [← linearComplexity_reindex (dftMatrix n ζ) (finCongr hpm.symm) (finCongr hpm.symm), hre]
        exact linearComplexity_dftMatrix_mul_le (by rw [hpm]; exact hζ.pow_eq_one)
      have hζm : IsPrimitiveRoot (ζ ^ p) m := by
        simpa [m] using hζ.pow_of_dvd hp.ne_zero hpdvd
      have hζp : IsPrimitiveRoot (ζ ^ m) p := by
        have hmdvd : m ∣ n := ⟨p, hpm.symm.trans (Nat.mul_comm p m)⟩
        have hdiv : n / m = p := by rw [← hpm, Nat.mul_div_cancel _ hm_pos]
        simpa [hdiv] using hζ.pow_of_dvd hm_pos.ne' hmdvd
      have ihm : (linearComplexity (dftMatrix m (ζ ^ p)) : ℝ) ≤ C * (m : ℝ) * Real.logb 2 m :=
        ih m hm_lt hm_pos hζm fun q hq hqm =>
          hprimes q hq (hqm.trans ⟨p, hpm.symm.trans (Nat.mul_comm p m)⟩)
      have ihp : (linearComplexity (dftMatrix p (ζ ^ m)) : ℝ) ≤ C * (p : ℝ) * Real.logb 2 p :=
        hprimes p hp hpdvd (ζ ^ m) hζp
      have hctR : (linearComplexity (dftMatrix n ζ) : ℝ) ≤
          (p : ℝ) * (linearComplexity (dftMatrix m (ζ ^ p)) : ℝ) +
            (m : ℝ) * (linearComplexity (dftMatrix p (ζ ^ m)) : ℝ) := by
        exact_mod_cast hct
      calc
        (linearComplexity (dftMatrix n ζ) : ℝ) ≤
            (p : ℝ) * (C * (m : ℝ) * Real.logb 2 m) +
              (m : ℝ) * (C * (p : ℝ) * Real.logb 2 p) :=
          hctR.trans (by gcongr)
        _ = C * ((p * m : ℕ) : ℝ) * (Real.logb 2 (p : ℝ) + Real.logb 2 (m : ℝ)) := by
          push_cast; ring
        _ = C * (n : ℝ) * Real.logb 2 n := by
          rw [← real_logb_two_mul_nat hp.ne_zero hm_pos.ne', hpm]

private def piFinSuccAddEquiv {k : ℕ} (d : Fin (k + 1) → ℕ) :
    (∀ i : Fin (k + 1), ZMod (d i)) ≃+ ZMod (d 0) × (∀ i : Fin k, ZMod (d i.succ)) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cases p.fst p.snd
  left_inv _ := funext fun i => Fin.cases rfl (fun _ => rfl) i
  right_inv _ := Prod.ext rfl rfl
  map_add' _ _ := rfl

private theorem linearComplexity_fourierMatrix_pi_zmod_le {K : Type*} [Field K] {C : ℝ} :
    ∀ {k : ℕ} (d : Fin k → ℕ) [∀ i, NeZero (d i)],
      Admissible (∀ i : Fin k, ZMod (d i)) K →
      (∀ i, 2 ≤ d i) →
      (∀ i, ∃ ω : K, IsPrimitiveRoot ω (d i)) →
      (∀ i p, p.Prime → p ∣ d i → ∀ ω : K, IsPrimitiveRoot ω p →
        (linearComplexity (dftMatrix p ω) : ℝ) ≤ C * (p : ℝ) * Real.logb 2 p) →
      (linearComplexity (fourierMatrix (∀ i : Fin k, ZMod (d i)) K) : ℝ) ≤
        C * (Fintype.card (∀ i : Fin k, ZMod (d i)) : ℝ) *
          Real.logb 2 (Fintype.card (∀ i : Fin k, ZMod (d i)) : ℝ)
  | 0, d, _, _, _, _, _ => by
    have hcard : Fintype.card (∀ i : Fin 0, ZMod (d i)) = 1 := by simp
    have hle : linearComplexity (fourierMatrix (∀ i : Fin 0, ZMod (d i)) K) = 0 := by
      apply Nat.eq_zero_of_le_zero
      have h := linearComplexity_le_card_mul_pred (fourierMatrix (∀ i : Fin 0, ZMod (d i)) K)
      rw [hcard] at h
      simpa using h
    simp [hle]
  | k + 1, d, _, hadm, hd, hω, hprimes => by
    let eSplit := piFinSuccAddEquiv d
    obtain ⟨_, hadmTail⟩ := admissible_of_prod (admissible_of_addEquiv eSplit hadm)
    have hre := fourierMatrix_addEquiv_reindex (K := K) eSplit
    have hcomp : linearComplexity (fourierMatrix (∀ i : Fin (k + 1), ZMod (d i)) K) ≤
        Fintype.card (∀ i : Fin k, ZMod (d i.succ)) *
          linearComplexity (fourierMatrix (ZMod (d 0)) K) +
        Fintype.card (ZMod (d 0)) *
          linearComplexity (fourierMatrix (∀ i : Fin k, ZMod (d i.succ)) K) := by
      rw [← hre, linearComplexity_reindex]
      exact linearComplexity_fourierMatrix_prod_le hadmTail
    obtain ⟨ω₀, hω₀⟩ := hω 0
    have h0_eq : linearComplexity (fourierMatrix (ZMod (d 0)) K) =
        linearComplexity (dftMatrix (d 0) ω₀) := by
      rw [← reindex_fourierMatrix_zmod hω₀, linearComplexity_reindex]
    have h0 : (linearComplexity (fourierMatrix (ZMod (d 0)) K) : ℝ) ≤
        C * (Fintype.card (ZMod (d 0)) : ℝ) * Real.logb 2 (Fintype.card (ZMod (d 0)) : ℝ) := by
      rw [h0_eq, ZMod.card]
      exact linearComplexity_dftMatrix_le_of_prime_bound (d 0) (by have := hd 0; omega) hω₀
        (hprimes 0)
    have htail := linearComplexity_fourierMatrix_pi_zmod_le (C := C) (fun i : Fin k => d i.succ)
      hadmTail (fun i => hd i.succ) (fun i => hω i.succ) (fun i => hprimes i.succ)
    have hcard_eq : Fintype.card (∀ i : Fin (k + 1), ZMod (d i)) =
        Fintype.card (ZMod (d 0)) * Fintype.card (∀ i : Fin k, ZMod (d i.succ)) := by
      rw [Fintype.card_congr eSplit.toEquiv, Fintype.card_prod]
    have hc1 : Fintype.card (ZMod (d 0)) ≠ 0 := by rw [ZMod.card]; exact NeZero.ne _
    have hc2 : Fintype.card (∀ i : Fin k, ZMod (d i.succ)) ≠ 0 := Fintype.card_ne_zero
    have hcompR : (linearComplexity (fourierMatrix (∀ i : Fin (k + 1), ZMod (d i)) K) : ℝ) ≤
        (Fintype.card (∀ i : Fin k, ZMod (d i.succ)) : ℝ) *
          (linearComplexity (fourierMatrix (ZMod (d 0)) K) : ℝ) +
        (Fintype.card (ZMod (d 0)) : ℝ) *
          (linearComplexity (fourierMatrix (∀ i : Fin k, ZMod (d i.succ)) K) : ℝ) := by
      exact_mod_cast hcomp
    calc
      (linearComplexity (fourierMatrix (∀ i : Fin (k + 1), ZMod (d i)) K) : ℝ) ≤
          (Fintype.card (∀ i : Fin k, ZMod (d i.succ)) : ℝ) *
            (C * (Fintype.card (ZMod (d 0)) : ℝ) * Real.logb 2 (Fintype.card (ZMod (d 0)) : ℝ)) +
          (Fintype.card (ZMod (d 0)) : ℝ) *
            (C * (Fintype.card (∀ i : Fin k, ZMod (d i.succ)) : ℝ) *
              Real.logb 2 (Fintype.card (∀ i : Fin k, ZMod (d i.succ)) : ℝ)) :=
        hcompR.trans (by gcongr)
      _ = C * ((Fintype.card (ZMod (d 0)) *
              Fintype.card (∀ i : Fin k, ZMod (d i.succ)) : ℕ) : ℝ) *
            (Real.logb 2 (Fintype.card (ZMod (d 0)) : ℝ) +
              Real.logb 2 (Fintype.card (∀ i : Fin k, ZMod (d i.succ)) : ℝ)) := by
        push_cast; ring
      _ = C * (Fintype.card (∀ i : Fin (k + 1), ZMod (d i)) : ℝ) *
            Real.logb 2 (Fintype.card (∀ i : Fin (k + 1), ZMod (d i)) : ℝ) := by
        rw [← real_logb_two_mul_nat hc1 hc2, ← hcard_eq]

/-- Lifting a prime-order DFT bound `≤ C * p * log₂ p` to every admissible finite abelian group. -/
theorem linearComplexity_fourierMatrix_le_of_prime_bound {G K : Type*}
    [AddCommGroup G] [Fintype G] [Field K] (h : Admissible G K) {C : ℝ}
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → ∀ ω : K, IsPrimitiveRoot ω p →
      (linearComplexity (dftMatrix p ω) : ℝ) ≤ C * (p : ℝ) * Real.logb 2 p) :
    (linearComplexity (fourierMatrix G K) : ℝ) ≤
      C * (Fintype.card G : ℝ) * Real.logb 2 (Fintype.card G : ℝ) := by
  classical
  obtain ⟨k, d, hd, hω, ⟨eG⟩⟩ := exists_equiv_pi_zmod_admissible h
  have : ∀ i : Fin k, NeZero (d i) := fun i => ⟨by have := hd i; omega⟩
  have hcard : Fintype.card G = Fintype.card (∀ i : Fin k, ZMod (d i)) :=
    Fintype.card_congr eG.toEquiv
  have hre := fourierMatrix_addEquiv_reindex (K := K) eG
  rw [← hre, linearComplexity_reindex, hcard]
  refine linearComplexity_fourierMatrix_pi_zmod_le d (admissible_of_addEquiv eG h) hd hω
    fun i p hp hpd => ?_
  have hdvd : d i ∣ Fintype.card G := by
    rw [hcard, Fintype.card_pi]
    have hmem : i ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i
    simpa [ZMod.card] using
      Finset.dvd_prod_of_mem (fun j : Fin k => Fintype.card (ZMod (d j))) hmem
  exact hprimes p hp (hpd.trans hdvd)

/-- Lifting a prime-order DFT bound `≤ C * p * log₂ p` to any batch of order-`n` Fourier blocks. -/
theorem linearComplexity_batchMatrix_le_of_prime_bound {K : Type*} [Field K] {J n : ℕ}
    (B : Fin J → FourierBlock K n) {C : ℝ}
    (hprimes : ∀ p : ℕ, p.Prime → p ∣ n → ∀ ω : K, IsPrimitiveRoot ω p →
      (linearComplexity (dftMatrix p ω) : ℝ) ≤ C * (p : ℝ) * Real.logb 2 p) :
    (linearComplexity (batchMatrix B) : ℝ) ≤ C * ((J : ℝ) * (n : ℝ)) * Real.logb 2 n := by
  have hsum : (linearComplexity (batchMatrix B) : ℝ) ≤
      ∑ j : Fin J, (linearComplexity ((B j).matrix) : ℝ) := by
    exact_mod_cast linearComplexity_blockDiagonal_sum_le (fun j => (B j).matrix)
  refine hsum.trans ?_
  calc
    ∑ j : Fin J, (linearComplexity ((B j).matrix) : ℝ) ≤
        ∑ _j : Fin J, C * (n : ℝ) * Real.logb 2 n := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [FourierBlock.linearComplexity_matrix]
      have hcard := (B j).card_group
      simpa [hcard] using linearComplexity_fourierMatrix_le_of_prime_bound (B j).admissible
        (by simpa [hcard] using hprimes)
    _ = C * ((J : ℝ) * (n : ℝ)) * Real.logb 2 n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Unconditional smooth-order upper bound over every splitting field: if every prime factor of
`n` is at most `M`, then `linearComplexity (batchMatrix B) ≤ M * (J * n) * log₂ n`. -/
theorem linearComplexity_batchMatrix_le_of_primeFactors_le {K : Type*} [Field K] {J n M : ℕ}
    (B : Fin J → FourierBlock K n) (hsmooth : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ M) :
    (linearComplexity (batchMatrix B) : ℝ) ≤ (M : ℝ) * ((J : ℝ) * (n : ℝ)) * Real.logb 2 n := by
  refine linearComplexity_batchMatrix_le_of_prime_bound B fun p hp hpn ω _ => ?_
  have hle : linearComplexity (dftMatrix p ω) ≤ p * (p - 1) := by
    simpa using linearComplexity_le_card_mul_pred (dftMatrix p ω)
  have hpM : p - 1 ≤ M := Nat.le_trans (Nat.sub_le p 1) (hsmooth p hp hpn)
  have hlog : (1 : ℝ) ≤ Real.logb 2 (p : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp.two_le)
  have hnat : (linearComplexity (dftMatrix p ω) : ℝ) ≤ (M : ℝ) * (p : ℝ) := by
    have : linearComplexity (dftMatrix p ω) ≤ M * p :=
      hle.trans ((Nat.mul_le_mul_left p hpM).trans_eq (Nat.mul_comm p M))
    exact_mod_cast this
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (Nat.cast_nonneg (α := ℝ) p)]

end PrimeFactorLifting

section RaderAndAlgClosed

private theorem fin_sub_val {m : ℕ} (i j : Fin m) :
    (i - j).val = if j.val ≤ i.val then i.val - j.val else m + i.val - j.val := by
  rw [Fin.sub_def]
  dsimp only
  split_ifs with h
  · have heq : m - j.val + i.val = (i.val - j.val) + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hlt : m - j.val + i.val < m := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

/-- Padding a size-`m` circulant into a size-`L` circulant (`2 * m ≤ L`) and diagonalizing via a
primitive `L`-th root bounds
`linearComplexity (Matrix.circulant v) ≤ 2 * linearComplexity (dftMatrix L ω)`. -/
theorem linearComplexity_circulant_le_two_mul_dft {K : Type*} [Field K] {m L : ℕ}
    [NeZero L] (hmL : 2 * m ≤ L) {ω : K} (hω : IsPrimitiveRoot ω L) (v : Fin m → K) :
    linearComplexity (Matrix.circulant v) ≤ 2 * linearComplexity (dftMatrix L ω) := by
  have hmL' : m ≤ L := by omega
  let w : Fin L → K := fun x =>
    if h1 : x.val < m then v ⟨x.val, h1⟩
    else if h2 : L - m < x.val then v ⟨x.val + m - L, by omega⟩
    else 0
  have hsub : Matrix.circulant v =
      (Matrix.circulant w).submatrix (Fin.castLE hmL') (Fin.castLEEmb hmL') := by
    ext i j
    simp only [Matrix.circulant_apply, Matrix.submatrix_apply, Fin.castLEEmb_apply]
    have hval := fin_sub_val (Fin.castLE hmL' i) (Fin.castLE hmL' j)
    have hvalm := fin_sub_val i j
    simp only [Fin.val_castLE] at hval
    by_cases hji : j.val ≤ i.val
    · rw [ite_eq_left hji] at hval hvalm
      have h1 : (Fin.castLE hmL' i - Fin.castLE hmL' j).val < m := by omega
      simp only [w, h1, ↓reduceDIte]
      exact congrArg v (Fin.ext (by dsimp only; omega))
    · rw [ite_eq_right hji] at hval hvalm
      have h1 : ¬ (Fin.castLE hmL' i - Fin.castLE hmL' j).val < m := by omega
      have h2 : L - m < (Fin.castLE hmL' i - Fin.castLE hmL' j).val := by omega
      simp only [w, h1, h2, ↓reduceDIte]
      exact congrArg v (Fin.ext (by dsimp only; omega))
  rw [hsub]
  refine (linearComplexity_submatrix_le (Matrix.circulant w) _ _).trans ?_
  rw [circulant_eq_inverseDft_mul_diagonal_mul_dft hω w]
  calc
    linearComplexity
        (inverseDftMatrix hω * Matrix.diagonal (dftMatrix L ω *ᵥ w) * dftMatrix L ω) ≤
        linearComplexity (inverseDftMatrix hω * Matrix.diagonal (dftMatrix L ω *ᵥ w)) +
          linearComplexity (dftMatrix L ω) := linearComplexity_mul_le _ _
    _ ≤ linearComplexity (inverseDftMatrix hω) +
          linearComplexity (Matrix.diagonal (dftMatrix L ω *ᵥ w)) +
          linearComplexity (dftMatrix L ω) :=
      Nat.add_le_add_right (linearComplexity_mul_le _ _) _
    _ = 2 * linearComplexity (dftMatrix L ω) := by
      rw [linearComplexity_inverseDftMatrix, linearComplexity_diagonal, add_zero, two_mul]

private theorem exists_generator_equiv_units_zmod {p : ℕ} (hp : p.Prime) :
    ∃ (g : (ZMod p)ˣ) (eU : Fin (p - 1) ≃ (ZMod p)ˣ),
      orderOf g = p - 1 ∧ ∀ k, eU k = g ^ k.val := by
  have : Fact p.Prime := ⟨hp⟩
  have hcardU : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [← hcardU, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hg]
  have hpow_inj : Function.Injective (fun k : Fin (p - 1) => g ^ k.val) := by
    intro a b hab
    apply Fin.ext
    wlog hle : a.val ≤ b.val generalizing a b
    · exact (this hab.symm (le_of_not_ge hle)).symm
    have hdiff : g ^ (b.val - a.val) = 1 := mul_left_cancel <| by
      rw [← pow_add, Nat.add_sub_of_le hle, show g ^ b.val = g ^ a.val from hab.symm, mul_one]
    have hdvd : orderOf g ∣ b.val - a.val := orderOf_dvd_iff_pow_eq_one.mpr hdiff
    rw [hord] at hdvd
    have hz : b.val - a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    omega
  exact ⟨g, Equiv.ofBijective (fun k : Fin (p - 1) => g ^ k.val)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hpow_inj, by rw [Fintype.card_fin, hcardU]⟩),
    hord, fun _ => rfl⟩

/-- Rader's reduction: for every prime `p` and `p`-th root of unity `ζ` (`ζ ^ p = 1`), there is a
vector `v : Fin (p - 1) → K` such that
`linearComplexity (dftMatrix p ζ) ≤ linearComplexity (Matrix.circulant v) + 3 * p`. -/
theorem exists_circulant_rader_le {K : Type*} [Semiring K] {p : ℕ} (hp : p.Prime)
    {ζ : K} (hζ : ζ ^ p = 1) :
    ∃ v : Fin (p - 1) → K,
      linearComplexity (dftMatrix p ζ) ≤ linearComplexity (Matrix.circulant v) + 3 * p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p - 1) := ⟨(Nat.sub_pos_of_lt hp.one_lt).ne'⟩
  obtain ⟨g, eU, hord, heU⟩ := exists_generator_equiv_units_zmod hp
  let eUinv : Fin (p - 1) ≃ (ZMod p)ˣ := eU.trans (Equiv.inv (ZMod p)ˣ)
  let toFin : (ZMod p)ˣ → Fin p := fun u => (ZMod.finEquiv p).symm (u : ZMod p)
  have htoFin_ne (u : (ZMod p)ˣ) : toFin u ≠ 0 := fun hz => by
    have := congrArg (ZMod.finEquiv p) hz; simp [toFin] at this
  let mkEquiv (e : Fin (p - 1) ≃ (ZMod p)ˣ) : Fin 1 ⊕ Fin (p - 1) ≃ Fin p :=
    Equiv.ofBijective (Sum.elim (fun _ => (0 : Fin p)) (fun k => toFin (e k)))
      ((Fintype.bijective_iff_injective_and_card _).2 ⟨by
        rintro (a | a) (b | b) hab
        · exact congrArg Sum.inl (Subsingleton.elim a b)
        · exact absurd hab.symm (htoFin_ne (e b))
        · exact absurd hab (htoFin_ne (e a))
        · exact congrArg Sum.inr
            (e.injective (Units.ext ((ZMod.finEquiv p).symm.injective hab))), by
        have := hp.one_lt; simp only [Fintype.card_sum, Fintype.card_fin]; omega⟩)
  let eRow := mkEquiv eU
  let eCol := mkEquiv eUinv
  let v : Fin (p - 1) → K := fun d => ζ ^ (toFin (g ^ d.val)).val
  let M₁ : Matrix (Fin p) (Fin p) K := Matrix.reindex eRow eCol
    (Matrix.fromBlocks (0 : Matrix (Fin 1) (Fin 1) K) 0 0 (Matrix.circulant v))
  let R : Matrix (Fin p) (Fin p) K := Matrix.of fun j _ => if j = 0 then (1 : K) else 0
  let C : Matrix (Fin p) (Fin p) K := Matrix.of fun j a => if j ≠ 0 ∧ a = 0 then 1 else 0
  have hsplit : dftMatrix p ζ = R + (C + M₁) := by
    ext j a
    obtain ⟨rj, rfl⟩ := eRow.surjective j
    obtain ⟨ca, rfl⟩ := eCol.surjective a
    simp only [dftMatrix, Matrix.of_apply, Matrix.add_apply, R, C, M₁, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply]
    cases rj with
    | inl r0 =>
      rw [show eRow (Sum.inl r0) = 0 from rfl]; cases ca <;> simp
    | inr k =>
      have hr_ne : eRow (Sum.inr k) ≠ 0 := htoFin_ne (eU k)
      cases ca with
      | inl c0 => rw [show eCol (Sum.inl c0) = 0 from rfl]; simp [hr_ne]
      | inr l =>
        have hc_ne : eCol (Sum.inr l) ≠ 0 := htoFin_ne (eUinv l)
        simp only [hr_ne, hc_ne, ↓reduceIte, ne_eq, not_false_eq_true, and_false, zero_add,
          Matrix.fromBlocks_apply₂₂, Matrix.circulant_apply, v]
        refine pow_eq_pow_of_modEq ((ZMod.natCast_eq_natCast_iff _ _ p).mp ?_) hζ
        have hcast (x : Fin p) : (x.val : ZMod p) = ZMod.finEquiv p x :=
          (ZMod.finEquiv_eq_natCast x).symm
        rw [Nat.cast_mul, hcast, hcast, hcast]
        simp only [eRow, eCol, mkEquiv, Equiv.ofBijective_apply, Sum.elim_inr, toFin,
          RingEquiv.apply_symm_apply, ← Units.val_mul, eUinv, Equiv.trans_apply, Equiv.inv_apply,
          heU]
        congr 1
        have hgm : g ^ (p - 1) = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
        have hkl : (k - l).val + l.val ≡ k.val [MOD p - 1] := by
          rw [fin_sub_val]; split_ifs with h
          · rw [Nat.sub_add_cancel h]
          · rw [show p - 1 + k.val - l.val + l.val = (p - 1) + k.val by omega]; simp [Nat.ModEq]
        have hmul : g ^ (k - l).val * g ^ l.val = g ^ k.val := by
          rw [← pow_add, pow_eq_pow_of_modEq hkl hgm]
        rw [← hmul, mul_inv_cancel_right]
  have hR : linearComplexity R ≤ p - 1 := by
    simpa [R, Fintype.card_fin] using linearComplexity_rankOne_le
      (fun j : Fin p => if j = 0 then (1 : K) else 0) (fun _ : Fin p => (1 : K))
  have hC : linearComplexity C = 0 :=
    linearComplexity_eq_zero_of_single_col C 0 fun j a ha => by simp [C, ha]
  have hM₁ : linearComplexity M₁ ≤ linearComplexity (Matrix.circulant v) := by
    rw [show linearComplexity M₁ = _ from linearComplexity_reindex ..]
    exact (linearComplexity_fromBlocks_zero _ _).trans (by simp)
  refine ⟨v, ?_⟩
  rw [hsplit]
  have h1 := linearComplexity_add_le R (C + M₁)
  have h2 := linearComplexity_add_le C M₁
  simp only [Fintype.card_fin] at h1 h2
  omega

private theorem linearComplexity_dftMatrix_prime_of_radix {K : Type*} [Field K] [IsAlgClosed K]
    {p b c : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hb : 2 ≤ b) (hbK : (b : K) ≠ 0)
    (hfft : ∀ (k : ℕ) {ω : K}, ω ^ (b ^ k) = 1 →
      linearComplexity (dftMatrix (b ^ k) ω) ≤ c * k * b ^ k)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (linearComplexity (dftMatrix p ζ) : ℝ) ≤ (12 * c * b + 3 : ℕ) * (p : ℝ) * Real.logb 2 p := by
  let m := p - 1
  have : NeZero m := ⟨by omega⟩
  obtain ⟨v, hrader⟩ := exists_circulant_rader_le hp hζ.pow_eq_one
  let k := Nat.clog b (2 * m)
  have hk_pos : 1 ≤ k := Nat.clog_pos (by omega) (by omega)
  have hleL : 2 * m ≤ b ^ k := Nat.le_pow_clog (by omega) _
  have hLlt : b ^ (k - 1) < 2 * m := Nat.lt_of_not_ge fun h => by
    have := (Nat.clog_le_iff_le_pow (by omega)).mpr h; omega
  have hL_bound : b ^ k < 2 * b * p := by
    have h1 : b ^ k = b * b ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hk_pos, pow_succ']
    have h2 : b * b ^ (k - 1) < b * (2 * p) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    linarith
  have hcharbk : ((b ^ k : ℕ) : K) ≠ 0 := by rw [Nat.cast_pow]; exact pow_ne_zero k hbK
  have hbk_pos : 0 < b ^ k := Nat.pow_pos (by omega)
  have : NeZero ((b ^ k : ℕ) : K) := ⟨hcharbk⟩
  have : IsSepClosed K := IsSepClosed.of_isAlgClosed K
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K (b ^ k)
  have : NeZero (b ^ k) := ⟨hbk_pos.ne'⟩
  have hcirc := linearComplexity_circulant_le_two_mul_dft hleL hω v
  have hfft' := hfft k hω.pow_eq_one
  have htot : linearComplexity (dftMatrix p ζ) ≤ 2 * c * k * b ^ k + 3 * p := by
    calc
      linearComplexity (dftMatrix p ζ) ≤ linearComplexity (Matrix.circulant v) + 3 * p := hrader
      _ ≤ 2 * (c * k * b ^ k) + 3 * p := by omega
      _ = 2 * c * k * b ^ k + 3 * p := by ring
  have hlogp1 : (1 : ℝ) ≤ Real.logb 2 (p : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp.two_le)
  have hlogb1 : (1 : ℝ) ≤ Real.logb 2 (b : ℝ) := by
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hb)
  have hkR : (k : ℝ) ≤ 3 * Real.logb 2 (p : ℝ) := by
    have hlt2p : ((b ^ (k - 1) : ℕ) : ℝ) < ((2 * p : ℕ) : ℝ) := by
      exact_mod_cast (by omega : b ^ (k - 1) < 2 * p)
    have hloglt := Real.logb_lt_logb (b := 2) (by norm_num)
      (by exact_mod_cast Nat.pow_pos (a := b) (n := k - 1) (by omega)) hlt2p
    rw [Nat.cast_pow, Real.logb_pow, real_logb_two_mul_nat (by decide) hp.ne_zero,
      Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)] at hloglt
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk_pos
    rw [hkm1] at hloglt
    nlinarith [Nat.cast_nonneg (α := ℝ) (k - 1)]
  have hbkR : ((b ^ k : ℕ) : ℝ) ≤ 2 * (b : ℝ) * (p : ℝ) := by exact_mod_cast hL_bound.le
  have htotR : (linearComplexity (dftMatrix p ζ) : ℝ) ≤
      2 * (c : ℝ) * (k : ℝ) * ((b ^ k : ℕ) : ℝ) + 3 * (p : ℝ) := by exact_mod_cast htot
  have hmain : 2 * (c : ℝ) * (k : ℝ) * ((b ^ k : ℕ) : ℝ) ≤
      12 * (c : ℝ) * (b : ℝ) * (p : ℝ) * Real.logb 2 (p : ℝ) := by
    have h1 : 2 * (c : ℝ) * (k : ℝ) * ((b ^ k : ℕ) : ℝ) ≤
        2 * (c : ℝ) * (3 * Real.logb 2 (p : ℝ)) * (2 * (b : ℝ) * (p : ℝ)) := by gcongr
    linarith
  have hcast : ((12 * c * b + 3 : ℕ) : ℝ) = 12 * (c : ℝ) * (b : ℝ) + 3 := by
    simp [Nat.cast_add, Nat.cast_mul]
  rw [hcast]
  have h3p : 3 * (p : ℝ) ≤ 3 * (p : ℝ) * Real.logb 2 (p : ℝ) := by
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith
  linarith

private theorem linearComplexity_dftMatrix_prime_le_isAlgClosed {K : Type*} [Field K]
    [IsAlgClosed K] {p : ℕ} (hp : p.Prime) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    (linearComplexity (dftMatrix p ζ) : ℝ) ≤ 75 * (p : ℝ) * Real.logb 2 p := by
  by_cases hp2 : p = 2
  · subst hp2
    have h2R : (linearComplexity (dftMatrix 2 ζ) : ℝ) ≤ 2 := by
      exact_mod_cast (by simpa using linearComplexity_le_card_mul_pred (dftMatrix 2 ζ))
    rw [Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num)]
    linarith
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  by_cases hchar2 : (2 : K) = 0
  · have h3ne : (3 : K) ≠ 0 := by
      have : (3 : K) = (2 : K) + 1 := by norm_num
      rw [this, hchar2, zero_add]; exact one_ne_zero
    have h := linearComplexity_dftMatrix_prime_of_radix hp hp3 (b := 3) (c := 2) (by decide)
      (by simpa using h3ne) (fun k _ hω => linearComplexity_dftMatrix_three_pow_le k hω) hζ
    norm_num at h
    exact h
  · have h := linearComplexity_dftMatrix_prime_of_radix hp hp3 (b := 2) (c := 1) (by decide)
      (by simpa using hchar2)
      (fun k _ hω => by simpa using linearComplexity_dftMatrix_two_pow_le k hω) hζ
    norm_num at h
    have hnonneg : (0 : ℝ) ≤ (p : ℝ) * Real.logb 2 (p : ℝ) :=
      mul_nonneg (Nat.cast_nonneg p)
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast hp.one_lt.le))
    nlinarith

/-- Unconditional upper bound for arbitrary batched finite abelian Fourier transforms over any
algebraically closed field `K` (of any characteristic). -/
theorem linearComplexity_batchMatrix_le_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K]
    {J n : ℕ} (B : Fin J → FourierBlock K n) :
    (linearComplexity (batchMatrix B) : ℝ) ≤
      75 * ((J : ℝ) * (n : ℝ)) * Real.logb 2 n :=
  linearComplexity_batchMatrix_le_of_prime_bound B
    fun _ hp _ _ hω => linearComplexity_dftMatrix_prime_le_isAlgClosed hp hω

end RaderAndAlgClosed

section UnconditionalLower

/-- Unconditional linear lower bound over every splitting field: any batch of `J` order-`n`
Fourier transforms (`n ≥ 2`) requires at least `J * n` fan-in-two linear gates. -/
theorem batchFourier_card_le {K : Type*} [Field K] {J n : ℕ}
    (B : Fin J → FourierBlock K n) (hn : 2 ≤ n) :
    J * n ≤ linearComplexity (batchMatrix B) := by
  have h2 : ∀ o : Fin n × Fin J, ∃ i₁ i₂ : Fin n × Fin J,
      i₁ ≠ i₂ ∧ batchMatrix B o i₁ ≠ 0 ∧ batchMatrix B o i₂ ≠ 0 := by
    rintro ⟨a, j⟩
    refine ⟨(⟨0, by omega⟩, j), (⟨1, by omega⟩, j), ?_, ?_, ?_⟩
    · intro h
      have := congrArg (fun p : Fin n × Fin J => p.fst.val) h
      simp at this
    · simpa [batchMatrix, Matrix.blockDiagonal_apply] using (B j).entry_ne_zero a ⟨0, by omega⟩
    · simpa [batchMatrix, Matrix.blockDiagonal_apply] using (B j).entry_ne_zero a ⟨1, by omega⟩
  have h := card_le_linearComplexity_of_det_ne_zero (batchMatrix B) (batchMatrix_det_ne_zero B) h2
  simpa [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using h

/-- For bounded orders `2 ≤ n ≤ N`, the unconditional linear lower bound already yields the
`Ω_N(J n √(log₂ n))` form over every splitting field. -/
theorem batchFourier_bounded_orders_lower {K : Type*} [Field K] {J n N : ℕ}
    (B : Fin J → FourierBlock K n) (hn : 2 ≤ n) (hN : n ≤ N) :
    (1 / Real.sqrt (Real.logb 2 N)) * ((J : ℝ) * (n : ℝ)) * Real.sqrt (Real.logb 2 n) ≤
      (linearComplexity (batchMatrix B) : ℝ) := by
  have hlogN_pos : 0 < Real.logb 2 (N : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < N))
  have hsqrt_pos : 0 < Real.sqrt (Real.logb 2 (N : ℝ)) := Real.sqrt_pos.mpr hlogN_pos
  have hlog_le : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (N : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < n))
      (by exact_mod_cast hN)
  have hratio : Real.sqrt (Real.logb 2 (n : ℝ)) / Real.sqrt (Real.logb 2 (N : ℝ)) ≤ 1 :=
    (div_le_one hsqrt_pos).mpr (Real.sqrt_le_sqrt hlog_le)
  have hcard : ((J : ℝ) * (n : ℝ)) ≤ (linearComplexity (batchMatrix B) : ℝ) := by
    exact_mod_cast batchFourier_card_le B hn
  have hmul : (1 / Real.sqrt (Real.logb 2 (N : ℝ))) * ((J : ℝ) * (n : ℝ)) *
      Real.sqrt (Real.logb 2 (n : ℝ)) =
      ((J : ℝ) * (n : ℝ)) *
        (Real.sqrt (Real.logb 2 (n : ℝ)) / Real.sqrt (Real.logb 2 (N : ℝ))) := by
    ring
  rw [hmul]
  calc
    ((J : ℝ) * (n : ℝ)) * (Real.sqrt (Real.logb 2 (n : ℝ)) / Real.sqrt (Real.logb 2 (N : ℝ))) ≤
        ((J : ℝ) * (n : ℝ)) * 1 := by
      gcongr
    _ ≤ (linearComplexity (batchMatrix B) : ℝ) := by linarith

end UnconditionalLower

-- Concrete non-vacuity witness: `dftMatrix 2 (-1 : ℚ)` has exact `linearComplexity = 2` and an
-- acyclic 2-state realization.
private example : linearComplexity (dftMatrix 2 (-1 : ℚ)) = 2 ∧
    Nonempty (AcyclicStateSpace (dftMatrix 2 (-1 : ℚ)) 2) := by
  have hζ : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by norm_num)
  let B : Fin 1 → FourierBlock ℚ 2 := fun _ =>
    { G := ZMod 2
      admissible := admissible_zmod hζ
      points := (ZMod.finEquiv 2).toEquiv
      frequencies := cyclicCharacterEquiv hζ
      inverse := false }
  have hMat : linearComplexity (batchMatrix B) = linearComplexity (dftMatrix 2 (-1 : ℚ)) := by
    have hre : Matrix.reindex (Equiv.prodUnique (Fin 2) (Fin 1)) (Equiv.prodUnique (Fin 2) (Fin 1))
        (batchMatrix B) = dftMatrix 2 (-1 : ℚ) := by
      ext i j
      simpa [batchMatrix, Matrix.reindex_apply, Matrix.blockDiagonal_apply,
        FourierBlock.matrix, B] using congrFun (congrFun (reindex_fourierMatrix_zmod hζ) i) j
    rw [← hre, linearComplexity_reindex]
  have hlo : 2 ≤ linearComplexity (dftMatrix 2 (-1 : ℚ)) := by
    simpa [hMat] using batchFourier_card_le B le_rfl
  have hhi : linearComplexity (dftMatrix 2 (-1 : ℚ)) ≤ 2 := by
    simpa using linearComplexity_dftMatrix_two_pow_le 1 (ω := (-1 : ℚ)) (by norm_num)
  have heq : linearComplexity (dftMatrix 2 (-1 : ℚ)) = 2 := le_antisymm hhi hlo
  refine ⟨heq, ?_⟩
  exact (congrArg (fun r => Nonempty (AcyclicStateSpace (dftMatrix 2 (-1 : ℚ)) r)) heq).mp
    (exists_acyclicStateSpace_of_linearComplexity (dftMatrix 2 (-1 : ℚ)))

end Cslib.Circuits
