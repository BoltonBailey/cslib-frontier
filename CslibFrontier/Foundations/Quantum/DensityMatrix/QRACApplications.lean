/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Holevo
public import CslibFrontier.Foundations.Quantum.DensityMatrix.SubsetQRAC
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Foundations.Quantum.DensityMatrix.PartialTracePairing
import CslibFrontier.Probability.PMF.RealExpect
import CslibFrontier.Probability.PMF.ToReal

/-!
# Applications of Nayak's QRAC bound: separations, entanglement, and Kraus-automaton INDEX bounds

This module builds directly on Nayak's Holevo/entropy lower bound for binary quantum random access
codes (`Cslib.Quantum.entropy_sub_sum_binEntropy_le_holevoInformation` in
`CslibFrontier/Foundations/Quantum/DensityMatrix/SubsetQRAC.lean`) and Holevo's bound
for entanglement-assisted Kraus channels (`Cslib.Quantum.holevoInformation_kraus_onFirst_le` in
`CslibFrontier/Foundations/Quantum/DensityMatrix/Holevo.lean`) to formalize applications after
[Nayak][Nayak1999] and [Ambainis, Nayak, Ta-Shma, and Vazirani][AmbainisNayakTaShmaVazirani2002]:

1. **Worst-case Nayak QRAC lower bounds**: `(1 - h₂(p)) · |ι| ≤ χ(ρ)` and
   `2 ^ ((1 - h₂(p)) · |ι|) ≤ |P|` for worst-case (or per-coordinate average) success probability
   `p ∈ [1 / 2, 1]`.
2. **Classical `(2, 1)` upper bound**: any randomized or shared-randomness classical `(2, 1)`
   1-bit random access code succeeds with average probability at most `3 / 4`, and any
   private-coin classical 1-bit protocol over `|ι| ≥ 2` bits achieves worst-case success
   probability at most `3 / 4`.
3. **Explicit `2 ↦ 1` and `3 ↦ 1` QRAC separations**: single-qubit Bloch-sphere encodings achieving
   success probabilities `cos²(π / 8) = (2 + √2) / 4 > 3 / 4` (`2 ↦ 1`) and
   `(1 + 1 / √3) / 2 > 3 / 4` (`3 ↦ 1`), strictly beating the classical `3 / 4` ceiling.
4. **Entanglement-assisted QRAC bound**: sharing pre-existing entanglement and sending an
   `m`-qubit (`|P| = 2 ^ m`) register increases the capacity bound from `log₂ |P|` to
   `2 log₂ |P| = 2m`.
5. **INDEX-language dimension bound for Kraus-channel 1-way automata (QRAC corollary)**: via dual
   Kraus pullbacks of POVMs (`Cslib.Quantum.krausPullbackPOVM`), any Kraus-channel 1-way quantum
   automaton (`Cslib.Quantum.OneWayQFA`) deciding the indexing language
   `L_n = {w # i : w ∈ {0, 1}ⁿ, i ∈ Fin n, wᵢ = 1}` over the `n`-dependent alphabet
   `Bool ⊕ Option (Fin n)` with bounded error `1 - p` (`p ≥ 1 / 2`)—or any measure-once unitary
   automaton (`OneWayQFA.ofUnitary`) solving the promise problem on `indexWord w i`—requires
   Hilbert-space dimension at least `2 ^ ((1 - h₂(p)) · n)`. This is the one-way quantum
   communication bound for INDEX as a corollary of `nayak_qrac_dim_ge` (a classical DFA already
   needs `2 ^ n` states for `L_n`, and every DFA embeds into `OneWayQFA`); it is **not** the
   ANTV/Nayak QFA-vs-DFA succinctness theorem for `{w0 : |w0| ≤ n}` over `{0, 1}` in the
   Kondacs–Watrous measure-many model, which is outside the scope of this module.

## References

* [A. Nayak, *Optimal Lower Bounds for Quantum Automata and Random Access Codes*][Nayak1999]
* [A. Ambainis, A. Nayak, A. Ta-Shma, and U. Vazirani, *Dense Quantum Coding and Quantum Finite
  Automata*][AmbainisNayakTaShmaVazirani2002]
-/

public section

namespace Cslib.Quantum

open Matrix Finset Complex
open Cslib.BitString
open scoped Matrix ComplexConjugate Kronecker ComplexOrder

/-! ### Section 1: Worst-case Nayak QRAC lower bounds -/

private theorem log_two_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)

/-- Monotonicity of `1 - h₂(q)` on `[1 / 2, 1]`: higher success probability yields a smaller binary
entropy term and hence a larger information lower bound. -/
theorem one_sub_binEntropy_div_log_two_le_of_le {p q : ℝ}
    (hp : 1 / 2 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    1 - Real.binEntropy p / Real.log 2 ≤ 1 - Real.binEntropy q / Real.log 2 := by
  have hp_mem : p ∈ Set.Icc (2⁻¹ : ℝ) 1 := ⟨by linarith, hpq.trans hq⟩
  have hq_mem : q ∈ Set.Icc (2⁻¹ : ℝ) 1 := ⟨by linarith, hq⟩
  have hanti : Real.binEntropy q ≤ Real.binEntropy p :=
    Real.binEntropy_strictAntiOn.antitoneOn hp_mem hq_mem hpq
  exact sub_le_sub_left (div_le_div_of_nonneg_right hanti log_two_pos.le) 1

/-- The capacity factor `1 - h₂(p)` is strictly positive whenever `p > 1 / 2` (in particular for
every success probability `p ∈ (1 / 2, 1]`; outside `[0, 1]` this uses Mathlib's `Real.binEntropy`
convention, matching `Real.binEntropy_lt_log_two`). -/
theorem one_sub_binEntropy_div_log_two_pos {p : ℝ} (hp : 1 / 2 < p) :
    0 < 1 - Real.binEntropy p / Real.log 2 := by
  have hlt : Real.binEntropy p < Real.log 2 :=
    Real.binEntropy_lt_log_two.mpr (by linarith)
  rw [sub_pos, div_lt_one log_two_pos]
  exact hlt

private theorem nayak_qrac_sum_le_holevoInformation {ι P : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype P] [DecidableEq P]
    {ρ : (ι → Bool) → Matrix P P ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : ι → POVM Bool P) :
    ∑ i : ι,
        (1 - Real.binEntropy
          (qracProb (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) ρ M i) / Real.log 2) ≤
      holevoInformation (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) ρ := by
  have h := entropy_sub_sum_binEntropy_le_holevoInformation
    (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) hρ M
  have hent : Cslib.Probability.PMF.entropy
      (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) = (Fintype.card ι : ℝ) := by
    rw [Cslib.Probability.PMF.entropy_uniform, Fintype.card_fun, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  rw [hent] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact h

private theorem card_mul_one_sub_binEntropy_le_sum {ι P : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype P] [DecidableEq P]
    {ρ : (ι → Bool) → Matrix P P ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : ι → POVM Bool P)
    {p : ℝ} (hp : 1 / 2 ≤ p)
    (hsucc : ∀ i : ι, p ≤ qracProb (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) ρ M i) :
    (Fintype.card ι : ℝ) * (1 - Real.binEntropy p / Real.log 2) ≤
      ∑ i : ι,
        (1 - Real.binEntropy
          (qracProb (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) ρ M i) / Real.log 2) := by
  calc (Fintype.card ι : ℝ) * (1 - Real.binEntropy p / Real.log 2)
    _ = ∑ _i : ι, (1 - Real.binEntropy p / Real.log 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ i : ι,
          (1 - Real.binEntropy
            (qracProb (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) ρ M i) / Real.log 2) :=
        Finset.sum_le_sum fun i _ =>
          one_sub_binEntropy_div_log_two_le_of_le hp (hsucc i)
            (qracProb_le_one (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) hρ M i)

/-- **Worst-case Nayak bound (Holevo form)**: if each bit `i : ι` is recovered with average
probability at least `p ≥ 1 / 2`, then `(1 - h₂(p)) · |ι| ≤ χ(ρ)`. -/
theorem nayak_qrac_worstCase_le_holevoInformation {ι P : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype P] [DecidableEq P]
    {ρ : (ι → Bool) → Matrix P P ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : ι → POVM Bool P)
    {p : ℝ} (hp : 1 / 2 ≤ p)
    (hsucc : ∀ i : ι, p ≤ qracProb (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) ρ M i) :
    (Fintype.card ι : ℝ) * (1 - Real.binEntropy p / Real.log 2) ≤
      holevoInformation (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) ρ :=
  (card_mul_one_sub_binEntropy_le_sum hρ M hp hsucc).trans
    (nayak_qrac_sum_le_holevoInformation hρ M)

/-- **Worst-case Nayak bound (dimension-logarithm form)**: if each bit `i : ι` has average
success probability at least `p ≥ 1 / 2`, then `(1 - h₂(p)) · |ι| ≤ log₂ |P|`. -/
theorem nayak_qrac_worstCase_le_logb_card {ι P : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype P] [DecidableEq P]
    {ρ : (ι → Bool) → Matrix P P ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : ι → POVM Bool P)
    {p : ℝ} (hp : 1 / 2 ≤ p)
    (hsucc : ∀ i : ι, p ≤ qracProb (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) ρ M i) :
    (Fintype.card ι : ℝ) * (1 - Real.binEntropy p / Real.log 2) ≤
      Real.logb 2 (Fintype.card P) :=
  (nayak_qrac_worstCase_le_holevoInformation hρ M hp hsucc).trans
    (holevoInformation_le_logb_card _ hρ)

/-- Pointwise worst-case guarantee `∀ x i, p ≤ (M i).densityProb (ρ x) (x i)` implies the average
coordinate success probability under any prior `μ` is at least `p`. -/
theorem le_qracProb_of_forall {ι P : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype P] [DecidableEq P]
    (μ : PMF (ι → Bool)) {ρ : (ι → Bool) → Matrix P P ℂ} (M : ι → POVM Bool P) {p : ℝ}
    (hpt : ∀ x : ι → Bool, ∀ i : ι, p ≤ (M i).densityProb (ρ x) (x i)) (i : ι) :
    p ≤ qracProb μ ρ M i :=
  Cslib.Probability.PMF.le_sum_toReal_mul_of_support μ fun x _ => hpt x i

/-- **Exponentiated Nayak dimension lower bound**: a pointwise worst-case QRAC for `|ι|` bits with
success probability `p ≥ 1 / 2` requires Hilbert-space dimension at least
`2 ^ ((1 - h₂(p)) · |ι|)`. -/
theorem nayak_qrac_dim_ge {ι P : Type*} [Fintype ι] [Fintype P] [DecidableEq P]
    {ρ : (ι → Bool) → Matrix P P ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) (M : ι → POVM Bool P)
    {p : ℝ} (hp : 1 / 2 ≤ p)
    (hpt : ∀ x : ι → Bool, ∀ i : ι, p ≤ (M i).densityProb (ρ x) (x i)) :
    (2 : ℝ) ^ ((1 - Real.binEntropy p / Real.log 2) * Fintype.card ι) ≤
      (Fintype.card P : ℝ) := by
  classical
  have hlog : (Fintype.card ι : ℝ) * (1 - Real.binEntropy p / Real.log 2) ≤
      Real.logb 2 (Fintype.card P) :=
    nayak_qrac_worstCase_le_logb_card hρ M hp
      (le_qracProb_of_forall (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) M hpt)
  have : Nonempty P := nonempty_of_isDensityMatrix (hρ fun _ => false)
  have hcardP : (0 : ℝ) < Fintype.card P := Nat.cast_pos.mpr Fintype.card_pos
  rw [mul_comm]
  exact (Real.le_logb_iff_rpow_le (by norm_num) hcardP).mp hlog

/-! ### Section 2: Classical `(2, 1)` 1-bit random access code upper bound -/

/-- Success probability of a classical randomized 1-bit random access code `(E, D)` on input
`x : ι → Bool` and requested coordinate `i : ι`: Alice encodes `x` into a single random bit via
`E x : PMF Bool` and Bob decodes bit `i` via `D i m : PMF Bool`. -/
@[expose] noncomputable def classicalRACBitProb {ι : Type*}
    (E : (ι → Bool) → PMF Bool) (D : ι → Bool → PMF Bool)
    (x : ι → Bool) (i : ι) : ℝ :=
  ∑ m : Bool, (E x m).toReal * (D i m (x i)).toReal

/-- Uniform average success probability over `x : ι → Bool` and `i : ι` of a classical randomized
1-bit random access code `(E, D)`. -/
@[expose] noncomputable def classicalRACAvgProb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : (ι → Bool) → PMF Bool) (D : ι → Bool → PMF Bool) : ℝ :=
  ((Fintype.card ι : ℝ) * Fintype.card (ι → Bool))⁻¹ *
    ∑ x : ι → Bool, ∑ i : ι, classicalRACBitProb E D x i

/-- Uniform average success probability of a classical 1-bit RAC protocol `(μ, E, D)` using
arbitrary shared randomness `r : R` distributed as `μ : PMF R`. -/
@[expose] noncomputable def classicalRACSharedAvgProb {ι R : Type*} [Fintype ι] [DecidableEq ι]
    (μ : PMF R) (E : R → (ι → Bool) → PMF Bool) (D : R → ι → Bool → PMF Bool) : ℝ :=
  ∑' r : R, (μ r).toReal * classicalRACAvgProb (E r) (D r)

private theorem classicalRACBitProb_nonneg {ι : Type*}
    (E : (ι → Bool) → PMF Bool) (D : ι → Bool → PMF Bool) (x : ι → Bool) (i : ι) :
    0 ≤ classicalRACBitProb E D x i :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem pmf_bool_add (p : PMF Bool) : (p false).toReal + (p true).toReal = 1 := by
  have hs := Cslib.Probability.PMF.sum_toReal p
  rwa [Fintype.sum_bool, add_comm] at hs

private theorem classicalRACBitProb_le_one {ι : Type*}
    (E : (ι → Bool) → PMF Bool) (D : ι → Bool → PMF Bool) (x : ι → Bool) (i : ι) :
    classicalRACBitProb E D x i ≤ 1 :=
  Cslib.Probability.PMF.sum_toReal_mul_le_of_support (E x) fun _ _ =>
    Cslib.Probability.PMF.toReal_apply_le_one _ _

private def twoBits (a b : Bool) (i : Fin 2) : Bool :=
  if i = 0 then a else b

private def piFinTwoBoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p := twoBits p.1 p.2
  left_inv x := by
    ext i
    fin_cases i <;> rfl
  right_inv p := rfl

private theorem sum_pi_fin_two (f : (Fin 2 → Bool) → ℝ) :
    ∑ x : Fin 2 → Bool, f x =
      f (twoBits false false) + f (twoBits false true) +
        f (twoBits true false) + f (twoBits true true) := by
  have hprod : ∑ x : Fin 2 → Bool, f x = ∑ p : Bool × Bool, f (twoBits p.1 p.2) :=
    Fintype.sum_equiv piFinTwoBoolEquiv f (fun p => f (twoBits p.1 p.2)) fun x => by
      congr 1
      ext i
      fin_cases i <;> rfl
  rw [hprod, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  ring

private theorem max_sum_four_le (u₀ u₁ v₀ v₁ : ℝ)
    (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) (hu₁ : u₁ ∈ Set.Icc (0 : ℝ) 1)
    (hv₀ : v₀ ∈ Set.Icc (0 : ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0 : ℝ) 1) :
    max (u₀ + v₀) (u₁ + v₁) + max (u₀ + (1 - v₀)) (u₁ + (1 - v₁)) +
        max ((1 - u₀) + v₀) ((1 - u₁) + v₁) +
        max ((1 - u₀) + (1 - v₀)) ((1 - u₁) + (1 - v₁)) ≤
      6 := by
  have hmax (a b : ℝ) : 2 * max a b = a + b + |a - b| := by
    rcases le_total a b with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  set du := u₀ - u₁
  set dv := v₀ - v₁
  have hδ : |du + dv| + |du - dv| ≤ 2 := by
    have hdu : -1 ≤ du ∧ du ≤ 1 := ⟨by linarith [hu₀.1, hu₁.2], by linarith [hu₀.2, hu₁.1]⟩
    have hdv : -1 ≤ dv ∧ dv ≤ 1 := ⟨by linarith [hv₀.1, hv₁.2], by linarith [hv₀.2, hv₁.1]⟩
    rcases abs_cases (du + dv) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      rcases abs_cases (du - dv) with ⟨h2, _⟩ | ⟨h2, _⟩ <;> linarith
  have h1 : |(u₀ + v₀) - (u₁ + v₁)| = |du + dv| := congrArg abs (by ring)
  have h2 : |(u₀ + (1 - v₀)) - (u₁ + (1 - v₁))| = |du - dv| := congrArg abs (by ring)
  have h3 : |((1 - u₀) + v₀) - ((1 - u₁) + v₁)| = |du - dv| :=
    (abs_neg _).symm.trans (congrArg abs (by ring))
  have h4 : |((1 - u₀) + (1 - v₀)) - ((1 - u₁) + (1 - v₁))| = |du + dv| :=
    (abs_neg _).symm.trans (congrArg abs (by ring))
  linarith [hmax (u₀ + v₀) (u₁ + v₁), hmax (u₀ + (1 - v₀)) (u₁ + (1 - v₁)),
    hmax ((1 - u₀) + v₀) ((1 - u₁) + v₁), hmax ((1 - u₀) + (1 - v₀)) ((1 - u₁) + (1 - v₁))]

/-- **Classical `(2, 1)` 1-bit RAC ceiling**: no randomized classical encoding `E` and decoding `D`
sending 1 bit achieves average success probability exceeding `3 / 4`. -/
theorem classicalRAC2AvgProb_le (E : (Fin 2 → Bool) → PMF Bool) (D : Fin 2 → Bool → PMF Bool) :
    classicalRACAvgProb E D ≤ 3 / 4 := by
  let A (x : Fin 2 → Bool) : ℝ := (D 0 false (x 0)).toReal + (D 1 false (x 1)).toReal
  let B (x : Fin 2 → Bool) : ℝ := (D 0 true (x 0)).toReal + (D 1 true (x 1)).toReal
  have hpoint (x : Fin 2 → Bool) :
      ∑ i : Fin 2, classicalRACBitProb E D x i ≤ max (A x) (B x) := by
    have hsum : ∑ i : Fin 2, classicalRACBitProb E D x i =
        ∑ m : Bool, (E x m).toReal * (if m then B x else A x) := by
      simp only [Fin.sum_univ_two, classicalRACBitProb, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true, A, B]
      ring
    exact hsum ▸ Cslib.Probability.PMF.sum_toReal_mul_le_of_support (E x) fun m _ => by
      cases m <;> simp
  let u₀ : ℝ := (D 0 false false).toReal
  let u₁ : ℝ := (D 0 true false).toReal
  let v₀ : ℝ := (D 1 false false).toReal
  let v₁ : ℝ := (D 1 true false).toReal
  have hIcc (p : PMF Bool) : (p false).toReal ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toReal_apply_le_one p false⟩
  have htr : ∀ (i : Fin 2) (m : Bool), (D i m true).toReal = 1 - (D i m false).toReal := fun i m =>
    eq_sub_of_add_eq' (pmf_bool_add (D i m))
  have hmaxSum : ∑ x : Fin 2 → Bool, max (A x) (B x) ≤ 6 := by
    rw [sum_pi_fin_two (fun x => max (A x) (B x))]
    simp only [A, B, twoBits]
    have h0t : (D 0 false true).toReal = 1 - u₀ := htr 0 false
    have h1t : (D 0 true true).toReal = 1 - u₁ := htr 0 true
    have h2t : (D 1 false true).toReal = 1 - v₀ := htr 1 false
    have h3t : (D 1 true true).toReal = 1 - v₁ := htr 1 true
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    change max (u₀ + v₀) (u₁ + v₁) +
        max (u₀ + (D 1 false true).toReal) (u₁ + (D 1 true true).toReal) +
        max ((D 0 false true).toReal + v₀) ((D 0 true true).toReal + v₁) +
        max ((D 0 false true).toReal + (D 1 false true).toReal)
          ((D 0 true true).toReal + (D 1 true true).toReal) ≤ 6
    rw [h0t, h1t, h2t, h3t]
    exact max_sum_four_le u₀ u₁ v₀ v₁ (hIcc (D 0 false)) (hIcc (D 0 true))
      (hIcc (D 1 false)) (hIcc (D 1 true))
  have htotal : ∑ x : Fin 2 → Bool, ∑ i : Fin 2, classicalRACBitProb E D x i ≤ 6 :=
    (Finset.sum_le_sum fun x _ => hpoint x).trans hmaxSum
  rw [classicalRACAvgProb]
  have hcard : (Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2 → Bool) = 8 := by norm_num
  rw [hcard]
  linarith

/-- **Classical `(2, 1)` 1-bit RAC ceiling with shared randomness**: no shared-randomness mixture of
1-bit classical RACs achieves average success probability exceeding `3 / 4`. -/
theorem classicalRAC2SharedAvgProb_le {R : Type*} (μ : PMF R)
    (E : R → (Fin 2 → Bool) → PMF Bool) (D : R → Fin 2 → Bool → PMF Bool) :
    classicalRACSharedAvgProb μ E D ≤ 3 / 4 := by
  have havg_bound (r : R) : 0 ≤ classicalRACAvgProb (E r) (D r) ∧
      classicalRACAvgProb (E r) (D r) ≤ 1 := by
    have hcard : (Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2 → Bool) = 8 := by norm_num
    rw [classicalRACAvgProb, hcard]
    constructor
    · exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
          classicalRACBitProb_nonneg (E r) (D r) x i)
    · have hs : ∑ x : Fin 2 → Bool, ∑ i : Fin 2, classicalRACBitProb (E r) (D r) x i ≤ 8 := by
        calc ∑ x : Fin 2 → Bool, ∑ i : Fin 2, classicalRACBitProb (E r) (D r) x i
          _ ≤ ∑ _x : Fin 2 → Bool, ∑ _i : Fin 2, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ =>
                Finset.sum_le_sum fun i _ => classicalRACBitProb_le_one (E r) (D r) x i
          _ = 8 := by norm_num
      linarith
  have hsum_lhs : Summable fun r : R => (μ r).toReal * classicalRACAvgProb (E r) (D r) :=
    Summable.of_nonneg_of_le
      (fun r => mul_nonneg ENNReal.toReal_nonneg (havg_bound r).1)
      (fun r => by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (havg_bound r).2 ENNReal.toReal_nonneg)
      (Cslib.Probability.PMF.summable_toReal μ)
  exact Cslib.Probability.PMF.tsum_toReal_mul_le_of_support μ hsum_lhs fun r _ =>
    classicalRAC2AvgProb_le (E r) (D r)

/-- **Worst-case private-coin classical `(n, 1)` 1-bit RAC ceiling for `n ≥ 2`**: any private-coin
classical randomized 1-bit RAC over `|ι| ≥ 2` bits has worst-case success probability at most
`3 / 4` (proved by restricting to two coordinates; non-tight, as the private-coin worst-case
ceiling is `1 / 2`). -/
theorem classicalRAC_worstCase_le {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) (E : (ι → Bool) → PMF Bool) (D : ι → Bool → PMF Bool) {p : ℝ}
    (hpt : ∀ x : ι → Bool, ∀ i : ι, p ≤ classicalRACBitProb E D x i) :
    p ≤ 3 / 4 := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
  let emb (y : Fin 2 → Bool) : ι → Bool :=
    fun k => if k = i₀ then y 0 else if k = i₁ then y 1 else false
  let dec : Fin 2 → Bool → PMF Bool
    | 0 => D i₀
    | 1 => D i₁
  let enc (y : Fin 2 → Bool) : PMF Bool := E (emb y)
  have hsub (y : Fin 2 → Bool) (j : Fin 2) : p ≤ classicalRACBitProb enc dec y j := by
    fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simpa only [classicalRACBitProb, enc, dec, emb, ↓reduceIte] using hpt (emb y) i₀
    · simpa only [classicalRACBitProb, enc, dec, emb, hne.symm, ↓reduceIte] using hpt (emb y) i₁
  have havg : p ≤ classicalRACAvgProb enc dec := by
    have hsum : ∑ y : Fin 2 → Bool, ∑ j : Fin 2, p ≤
        ∑ y : Fin 2 → Bool, ∑ j : Fin 2, classicalRACBitProb enc dec y j :=
      Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun j _ => hsub y j
    have hconst : ∑ _y : Fin 2 → Bool, ∑ _j : Fin 2, p = 8 * p := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool]
      ring
    rw [hconst] at hsum
    have h8 : (Fintype.card (Fin 2) : ℝ) * Fintype.card (Fin 2 → Bool) = 8 := by norm_num
    rw [classicalRACAvgProb, h8]
    linarith
  exact havg.trans (classicalRAC2AvgProb_le enc dec)

/-! ### Section 3: Explicit `2 ↦ 1` and `3 ↦ 1` single-qubit QRACs and separations -/

/-- Single-qubit Hermitian observable `a · X + b · Y + c · Z` on `Bool`. -/
@[expose] noncomputable def blochOp (a b c : ℝ) : Matrix Bool Bool ℂ :=
  (a : ℂ) • pauliX + (b : ℂ) • pauliY + (c : ℂ) • pauliZ

/-- Single-qubit Bloch operator `2⁻¹ • (1 + a · X + b · Y + c · Z)`, which is a density matrix
whenever `a ^ 2 + b ^ 2 + c ^ 2 = 1`. -/
@[expose] noncomputable def blochState (a b c : ℝ) : Matrix Bool Bool ℂ :=
  (2⁻¹ : ℂ) • (1 + blochOp a b c)

theorem blochOp_isHermitian (a b c : ℝ) : (blochOp a b c).IsHermitian := by
  simp only [blochOp, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, pauliX_isHermitian.eq, pauliY_isHermitian.eq,
    pauliZ_isHermitian.eq]

private theorem trace_blochOp (a b c : ℝ) : (blochOp a b c).trace = 0 := by
  simp [blochOp, Matrix.trace]

private theorem trace_blochOp_mul_blochOp (u v w a b c : ℝ) :
    (blochOp u v w * blochOp a b c).trace = (2 * (u * a + v * b + w * c) : ℂ) := by
  have hXY : (pauliX * pauliY).trace = 0 := by simp [Matrix.trace, Matrix.mul_apply]
  have hXZ : (pauliX * pauliZ).trace = 0 := by simp [Matrix.trace, Matrix.mul_apply]
  have hYZ : (pauliY * pauliZ).trace = 0 := by simp [Matrix.trace, Matrix.mul_apply]
  have hYX : (pauliY * pauliX).trace = 0 := by rw [trace_mul_comm, hXY]
  have hZX : (pauliZ * pauliX).trace = 0 := by rw [trace_mul_comm, hXZ]
  have hZY : (pauliZ * pauliY).trace = 0 := by rw [trace_mul_comm, hYZ]
  simp only [blochOp, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    trace_add, trace_smul, smul_eq_mul, pauliX_mul_self, pauliY_mul_self, pauliZ_mul_self,
    hXY, hXZ, hYZ, hYX, hZX, hZY, trace_one, Fintype.card_bool, Nat.cast_ofNat]
  ring

theorem blochOp_mul_self {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    blochOp a b c * blochOp a b c = 1 := by
  have hc : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have hXZ : pauliX * pauliZ = -(pauliZ * pauliX) := by rw [pauliZ_mul_pauliX, neg_neg]
  have hYX : pauliY * pauliX = -(pauliX * pauliY) := by rw [pauliX_mul_pauliY, neg_neg]
  have hYZ : pauliY * pauliZ = -(pauliZ * pauliY) := by rw [pauliZ_mul_pauliY, neg_neg]
  simp only [blochOp, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
    smul_smul, pauliX_mul_self, pauliY_mul_self, pauliZ_mul_self, hXZ, hYX, hYZ, smul_neg,
    mul_comm (b : ℂ) a, mul_comm (c : ℂ) a, mul_comm (c : ℂ) b]
  conv_rhs => rw [← one_smul ℂ (1 : Matrix Bool Bool ℂ), ← hc]
  simp only [pow_two, add_smul]
  abel

/-- Any unit Bloch vector `(a, b, c)` defines a valid single-qubit density matrix. -/
theorem isDensityMatrix_blochState {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    IsDensityMatrix (blochState a b c) := by
  refine ⟨?_, ?_⟩
  · have hpos := (POVM.ofObservable (blochOp a b c) (blochOp_isHermitian a b c)
      (blochOp_mul_self h)).posSemidef false
    simpa only [POVM.ofObservable_effect, Bool.cond_false, blochState] using hpos
  · simp only [blochState, trace_smul, trace_add, trace_one, trace_blochOp, Fintype.card_bool,
      Nat.cast_ofNat, smul_eq_mul, add_zero]
    norm_num

/-- Born probability for measuring a Bloch-axis `±1` observable `(u, v, w)` on a Bloch state
`(a, b, c)`: `P(d) = (1 + signVal d · (u a + v b + w c)) / 2`. -/
theorem densityProb_blochObservable_blochState {u v w a b c : ℝ}
    (huvw : u ^ 2 + v ^ 2 + w ^ 2 = 1) (d : Bool) :
    (POVM.ofObservable (blochOp u v w) (blochOp_isHermitian u v w)
        (blochOp_mul_self huvw)).densityProb (blochState a b c) d =
      (1 + signVal d * (u * a + v * b + w * c)) / 2 := by
  have heff : (POVM.ofObservable (blochOp u v w) (blochOp_isHermitian u v w)
        (blochOp_mul_self huvw)).effect d =
      (2⁻¹ : ℂ) • (1 + (signVal d : ℂ) • blochOp u v w) := by
    cases d <;> simp [POVM.ofObservable_effect, sub_eq_add_neg]
  have htr : ((2⁻¹ : ℂ) • (1 + (signVal d : ℂ) • blochOp u v w) * blochState a b c).trace =
      (((1 + signVal d * (u * a + v * b + w * c)) / 2 : ℝ) : ℂ) := by
    simp only [blochState, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, trace_smul, trace_add, trace_blochOp,
      trace_blochOp_mul_blochOp, trace_one, Fintype.card_bool, Nat.cast_ofNat, smul_eq_mul]
    push_cast
    ring
  rw [POVM.densityProb, heff, htr, Complex.ofReal_re]

/-- The explicit `2 ↦ 1` single-qubit QRAC encoding states on the `X–Z` Bloch square. -/
@[expose] noncomputable def qrac2States (x : Fin 2 → Bool) : Matrix Bool Bool ℂ :=
  blochState (signVal (x 0) / Real.sqrt 2) 0 (signVal (x 1) / Real.sqrt 2)

/-- The `X` and `Z` projective measurement observables decoding bits `0` and `1` in the `2 ↦ 1`
QRAC. -/
@[expose] noncomputable def qrac2POVMs : Fin 2 → POVM Bool Bool
  | 0 => POVM.ofObservable pauliX pauliX_isHermitian pauliX_mul_self
  | 1 => POVM.ofObservable pauliZ pauliZ_isHermitian pauliZ_mul_self

theorem isDensityMatrix_qrac2States (x : Fin 2 → Bool) : IsDensityMatrix (qrac2States x) := by
  refine isDensityMatrix_blochState ?_
  have hs0 : signVal (x 0) ^ 2 = 1 := by rw [sq, signVal_mul_self]
  have hs1 : signVal (x 1) ^ 2 = 1 := by rw [sq, signVal_mul_self]
  rw [div_pow, div_pow, hs0, hs1, Real.sq_sqrt (by norm_num)]
  norm_num

private theorem pauliX_eq_blochOp : pauliX = blochOp 1 0 0 := by
  simp [blochOp]

private theorem pauliY_eq_blochOp : pauliY = blochOp 0 1 0 := by
  simp [blochOp]

private theorem pauliZ_eq_blochOp : pauliZ = blochOp 0 0 1 := by
  simp [blochOp]

private theorem one_add_inv_sqrt_two_div_two :
    (1 + 1 / Real.sqrt 2) / 2 = (2 + Real.sqrt 2) / 4 := by
  have hsne : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    rw [div_eq_iff hsne, Real.mul_self_sqrt (by norm_num)]
  rw [div_eq_div_iff (by norm_num) (by norm_num)]
  calc (1 + 1 / Real.sqrt 2) * 4 = 4 + 2 * (2 / Real.sqrt 2) := by ring
    _ = (2 + Real.sqrt 2) * 2 := by rw [h2]; ring

private theorem densityProb_ofObservable_bloch {O : Matrix Bool Bool ℂ}
    (hH : O.IsHermitian) (hsq : O * O = 1) {u v w a b c : ℝ}
    (hO : O = blochOp u v w) (hunit : u ^ 2 + v ^ 2 + w ^ 2 = 1) (o : Bool) :
    (POVM.ofObservable O hH hsq).densityProb (blochState a b c) o =
      (1 + signVal o * (u * a + v * b + w * c)) / 2 := by
  subst hO
  exact densityProb_blochObservable_blochState hunit o

private theorem densityProb_pauli_blochState (a b c : ℝ) (o : Bool) :
    (POVM.ofObservable pauliX pauliX_isHermitian pauliX_mul_self).densityProb
        (blochState a b c) o = (1 + signVal o * a) / 2 ∧
    (POVM.ofObservable pauliY pauliY_isHermitian pauliY_mul_self).densityProb
        (blochState a b c) o = (1 + signVal o * b) / 2 ∧
    (POVM.ofObservable pauliZ pauliZ_isHermitian pauliZ_mul_self).densityProb
        (blochState a b c) o = (1 + signVal o * c) / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using densityProb_ofObservable_bloch (a := a) (b := b) (c := c)
      pauliX_isHermitian pauliX_mul_self pauliX_eq_blochOp (by norm_num) o
  · simpa using densityProb_ofObservable_bloch (a := a) (b := b) (c := c)
      pauliY_isHermitian pauliY_mul_self pauliY_eq_blochOp (by norm_num) o
  · simpa using densityProb_ofObservable_bloch (a := a) (b := b) (c := c)
      pauliZ_isHermitian pauliZ_mul_self pauliZ_eq_blochOp (by norm_num) o

/-- Each input `x : Fin 2 → Bool` and index `i : Fin 2` is decoded in the `2 ↦ 1` QRAC with exact
probability `(2 + √2) / 4`. -/
theorem qrac2_densityProb_eq (x : Fin 2 → Bool) (i : Fin 2) :
    (qrac2POVMs i).densityProb (qrac2States x) (x i) = (2 + Real.sqrt 2) / 4 := by
  have hterm (b : Bool) :
      (1 + signVal b * (signVal b / Real.sqrt 2)) / 2 = (2 + Real.sqrt 2) / 4 := by
    rw [← mul_div_assoc, signVal_mul_self]
    exact one_add_inv_sqrt_two_div_two
  fin_cases i
  · exact ((densityProb_pauli_blochState _ _ _ (x 0)).1).trans (hterm (x 0))
  · exact ((densityProb_pauli_blochState _ _ _ (x 1)).2.2).trans (hterm (x 1))

/-- Exact `2 ↦ 1` QRAC success probability `(2 + √2) / 4`. -/
theorem qrac2_successProb_eq (i : Fin 2) :
    qracProb (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool)) qrac2States qrac2POVMs i =
      (2 + Real.sqrt 2) / 4 := by
  simp only [qracProb, qrac2_densityProb_eq, Cslib.Probability.PMF.sum_toReal_mul_const]

/-- Trigonometric form `cos²(π / 8)` of the `2 ↦ 1` QRAC success probability. -/
theorem qrac2_successProb_eq_cos_sq (i : Fin 2) :
    qracProb (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → Bool)) qrac2States qrac2POVMs i =
      Real.cos (Real.pi / 8) ^ 2 := by
  rw [qrac2_successProb_eq, Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by positivity)]
  norm_num

/-- **Quantum-vs-classical separation (`2 ↦ 1`)**: the single-qubit `2 ↦ 1` QRAC succeeds on every
input and index with probability `(2 + √2) / 4 > 3 / 4`, strictly beating every classical
randomized and shared-randomness `(2, 1)` 1-bit RAC. -/
theorem qrac2_strictly_beats_classical :
    ∀ {R : Type*} (μ : PMF R) (E : R → (Fin 2 → Bool) → PMF Bool) (D : R → Fin 2 → Bool → PMF Bool)
      (x : Fin 2 → Bool) (i : Fin 2),
      classicalRACSharedAvgProb μ E D < (qrac2POVMs i).densityProb (qrac2States x) (x i) := by
  intro R μ E D x i
  have hcl := classicalRAC2SharedAvgProb_le μ E D
  have hq := qrac2_densityProb_eq x i
  have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  linarith

/-- The explicit `3 ↦ 1` single-qubit QRAC encoding states on the Bloch cube
`(±1, ±1, ±1) / √3`. -/
@[expose] noncomputable def qrac3States (x : Fin 3 → Bool) : Matrix Bool Bool ℂ :=
  blochState (signVal (x 0) / Real.sqrt 3) (signVal (x 1) / Real.sqrt 3)
    (signVal (x 2) / Real.sqrt 3)

/-- The `X`, `Y`, `Z` projective measurements decoding bits `0`, `1`, `2` in the `3 ↦ 1` QRAC. -/
@[expose] noncomputable def qrac3POVMs : Fin 3 → POVM Bool Bool
  | 0 => POVM.ofObservable pauliX pauliX_isHermitian pauliX_mul_self
  | 1 => POVM.ofObservable pauliY pauliY_isHermitian pauliY_mul_self
  | 2 => POVM.ofObservable pauliZ pauliZ_isHermitian pauliZ_mul_self

theorem isDensityMatrix_qrac3States (x : Fin 3 → Bool) : IsDensityMatrix (qrac3States x) := by
  refine isDensityMatrix_blochState ?_
  have hs0 : signVal (x 0) ^ 2 = 1 := by rw [sq, signVal_mul_self]
  have hs1 : signVal (x 1) ^ 2 = 1 := by rw [sq, signVal_mul_self]
  have hs2 : signVal (x 2) ^ 2 = 1 := by rw [sq, signVal_mul_self]
  rw [div_pow, div_pow, div_pow, hs0, hs1, hs2, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Each input `x : Fin 3 → Bool` and index `i : Fin 3` is decoded in the `3 ↦ 1` QRAC with exact
probability `(1 + 1 / √3) / 2`. -/
theorem qrac3_densityProb_eq (x : Fin 3 → Bool) (i : Fin 3) :
    (qrac3POVMs i).densityProb (qrac3States x) (x i) = (1 + 1 / Real.sqrt 3) / 2 := by
  have hterm (b : Bool) : (1 + signVal b * (signVal b / Real.sqrt 3)) / 2 =
      (1 + 1 / Real.sqrt 3) / 2 := by
    rw [← mul_div_assoc, signVal_mul_self]
  fin_cases i
  · exact ((densityProb_pauli_blochState _ _ _ (x 0)).1).trans (hterm (x 0))
  · exact ((densityProb_pauli_blochState _ _ _ (x 1)).2.1).trans (hterm (x 1))
  · exact ((densityProb_pauli_blochState _ _ _ (x 2)).2.2).trans (hterm (x 2))

/-- Exact `3 ↦ 1` QRAC success probability `(1 + 1 / √3) / 2`. -/
theorem qrac3_successProb_eq (i : Fin 3) :
    qracProb (Cslib.Probability.PMF.uniformOfFintype (Fin 3 → Bool)) qrac3States qrac3POVMs i =
      (1 + 1 / Real.sqrt 3) / 2 := by
  simp only [qracProb, qrac3_densityProb_eq, Cslib.Probability.PMF.sum_toReal_mul_const]

/-- **Quantum-vs-classical separation (`3 ↦ 1`, private-coin worst-case)**: the single-qubit
`3 ↦ 1` QRAC achieves worst-case success probability `(1 + 1 / √3) / 2 > 3 / 4`, strictly beating
every private-coin classical randomized worst-case `(3, 1)` 1-bit RAC. -/
theorem qrac3_strictly_beats_classical
    (E : (Fin 3 → Bool) → PMF Bool) (D : Fin 3 → Bool → PMF Bool) {p : ℝ}
    (hpt : ∀ x : Fin 3 → Bool, ∀ i : Fin 3, p ≤ classicalRACBitProb E D x i)
    (x : Fin 3 → Bool) (i : Fin 3) :
    p < (qrac3POVMs i).densityProb (qrac3States x) (x i) := by
  have hcl : p ≤ 3 / 4 := classicalRAC_worstCase_le (by norm_num) E D hpt
  have hq := qrac3_densityProb_eq x i
  have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hinv : 1 / 2 < 1 / Real.sqrt 3 := one_div_lt_one_div_of_lt hsqrt_pos hsqrt_lt
  linarith

/-! ### Section 4: Entanglement-assisted `2m`-qubit QRAC bound -/

/-- **Entanglement-assisted Nayak bound (Holevo + no-signalling)**: if Alice and Bob share an
initial entangled state `σ` on `ι₀ × κ` and Alice applies a local Kraus encoding `K x` sending a
system `P` (`2^m`-dimensional for `m` qubits) to Bob, then any decoding POVMs `M` satisfy
`∑ i, (1 - h₂(pᵢ)) ≤ 2 log₂ |P|`. -/
theorem entanglementAssisted_nayak_qrac_sum_le_logb_card
    {ι P : Type*} [Fintype ι] [DecidableEq ι] [Fintype P] [DecidableEq P]
    {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [Fintype κ] [DecidableEq κ]
    {β : Type*} (s : Finset β) (K : (ι → Bool) → β → Matrix P ι₀ ℂ)
    (hK : ∀ x, ∑ j ∈ s, (K x j)ᴴ * K x j = 1)
    {σ : Matrix (ι₀ × κ) (ι₀ × κ) ℂ} (hσ : IsDensityMatrix σ)
    (M : ι → POVM Bool (P × κ)) :
    ∑ i : ι,
        (1 - Real.binEntropy
          (qracProb (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) (fun x => ∑ j ∈ s,
            (K x j ⊗ₖ (1 : Matrix κ κ ℂ)) * σ * (K x j ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) M i) /
          Real.log 2) ≤
      2 * Real.logb 2 (Fintype.card P) := by
  let τ (x : ι → Bool) : Matrix (P × κ) (P × κ) ℂ :=
    ∑ j ∈ s, (K x j ⊗ₖ (1 : Matrix κ κ ℂ)) * σ * (K x j ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ
  have hτ (x : ι → Bool) : IsDensityMatrix (τ x) := isDensityMatrix_kraus_onFirst s (K x) (hK x) hσ
  exact (nayak_qrac_sum_le_holevoInformation hτ M).trans
    (holevoInformation_kraus_onFirst_le s K hK
      (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) hσ)

/-- **`2m`-qubit entanglement-assisted QRAC bound**: for an `m`-qubit communicated register
`Fin m → Bool`, `∑ i, (1 - h₂(pᵢ)) ≤ 2 m`. -/
theorem entanglementAssisted_nayak_qrac_qubits_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [Fintype κ] [DecidableEq κ]
    {β : Type*} (s : Finset β) (K : (ι → Bool) → β → Matrix (Fin m → Bool) ι₀ ℂ)
    (hK : ∀ x, ∑ j ∈ s, (K x j)ᴴ * K x j = 1)
    {σ : Matrix (ι₀ × κ) (ι₀ × κ) ℂ} (hσ : IsDensityMatrix σ)
    (M : ι → POVM Bool ((Fin m → Bool) × κ)) :
    ∑ i : ι,
        (1 - Real.binEntropy
          (qracProb (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) (fun x => ∑ j ∈ s,
            (K x j ⊗ₖ (1 : Matrix κ κ ℂ)) * σ * (K x j ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) M i) /
          Real.log 2) ≤
      2 * (m : ℝ) := by
  have hlog : Real.logb 2 (Fintype.card (Fin m → Bool)) = (m : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [Real.logb, Real.log_pow, mul_div_cancel_right₀ _ log_two_pos.ne']
  have hbase := entanglementAssisted_nayak_qrac_sum_le_logb_card s K hK hσ M
  rwa [hlog] at hbase

/-- **Worst-case `2m`-qubit entanglement-assisted QRAC bound**: if an `m`-qubit
entanglement-assisted QRAC recovers every bit with probability at least `p ≥ 1 / 2`, then
`(1 - h₂(p)) · |ι| ≤ 2 m`. -/
theorem entanglementAssisted_qrac_qubits_worstCase_le
    {ι : Type*} [Fintype ι] {m : ℕ}
    {ι₀ κ : Type*} [Fintype ι₀] [DecidableEq ι₀] [Fintype κ] [DecidableEq κ]
    {β : Type*} (s : Finset β) (K : (ι → Bool) → β → Matrix (Fin m → Bool) ι₀ ℂ)
    (hK : ∀ x, ∑ j ∈ s, (K x j)ᴴ * K x j = 1)
    {σ : Matrix (ι₀ × κ) (ι₀ × κ) ℂ} (hσ : IsDensityMatrix σ)
    (M : ι → POVM Bool ((Fin m → Bool) × κ))
    {p : ℝ} (hp : 1 / 2 ≤ p)
    (hpt : ∀ x : ι → Bool, ∀ i : ι,
      p ≤ (M i).densityProb (∑ j ∈ s,
        (K x j ⊗ₖ (1 : Matrix κ κ ℂ)) * σ * (K x j ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) (x i)) :
    (Fintype.card ι : ℝ) * (1 - Real.binEntropy p / Real.log 2) ≤ 2 * (m : ℝ) := by
  classical
  let τ (x : ι → Bool) : Matrix ((Fin m → Bool) × κ) ((Fin m → Bool) × κ) ℂ :=
    ∑ j ∈ s, (K x j ⊗ₖ (1 : Matrix κ κ ℂ)) * σ * (K x j ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ
  have hτ (x : ι → Bool) : IsDensityMatrix (τ x) := isDensityMatrix_kraus_onFirst s (K x) (hK x) hσ
  have hsucc (i : ι) : p ≤ qracProb (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) τ M i :=
    le_qracProb_of_forall (Cslib.Probability.PMF.uniformOfFintype (ι → Bool)) M hpt i
  exact (card_mul_one_sub_binEntropy_le_sum hτ M hp hsucc).trans
    (entanglementAssisted_nayak_qrac_qubits_le s K hK hσ M)

/-! ### Section 5: INDEX-language dimension bound for Kraus-channel automata (after [Nayak1999]) -/

/-- Apply a Kraus operator family `s, K` to a matrix `ρ : Matrix P P ℂ`:
`Φ(ρ) = ∑ j ∈ s, K j * ρ * (K j)ᴴ`. -/
@[expose] noncomputable def krausApply {β P P' : Type*} [Fintype P]
    (s : Finset β) (K : β → Matrix P' P ℂ) (ρ : Matrix P P ℂ) : Matrix P' P' ℂ :=
  ∑ j ∈ s, K j * ρ * (K j)ᴴ

/-- A trace-preserving Kraus channel sends density matrices to density matrices. -/
theorem isDensityMatrix_krausApply {β P P' : Type*} [Fintype P] [DecidableEq P] [Fintype P']
    (s : Finset β) (K : β → Matrix P' P ℂ) (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1)
    {ρ : Matrix P P ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (krausApply s K ρ) :=
  hρ.kraus s K hK

/-- Heisenberg-picture (dual) pullback of a POVM `M` through a trace-preserving Kraus channel `K`:
`(krausPullbackPOVM s K hK M).effect a = ∑ j ∈ s, (K j)ᴴ * M.effect a * K j`. -/
@[expose] noncomputable def krausPullbackPOVM {A β P P' : Type*} [Fintype A]
    [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
    (s : Finset β) (K : β → Matrix P' P ℂ) (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1)
    (M : POVM A P') : POVM A P where
  effect a := ∑ j ∈ s, (K j)ᴴ * M.effect a * K j
  posSemidef a := posSemidef_sum s fun j _ => (M.posSemidef a).conjTranspose_mul_mul_same (K j)
  sum_effect := by
    rw [Finset.sum_comm]
    calc ∑ j ∈ s, ∑ a : A, (K j)ᴴ * M.effect a * K j
      _ = ∑ j ∈ s, (K j)ᴴ * (∑ a : A, M.effect a) * K j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.mul_sum, Matrix.sum_mul]
      _ = ∑ j ∈ s, (K j)ᴴ * K j := by simp only [M.sum_effect, Matrix.mul_one]
      _ = 1 := hK

/-- Born probabilities of the dual pullback POVM equal Born probabilities after applying the
forward Kraus channel. -/
theorem densityProb_krausPullbackPOVM {A β P P' : Type*} [Fintype A]
    [Fintype P] [DecidableEq P] [Fintype P'] [DecidableEq P']
    (s : Finset β) (K : β → Matrix P' P ℂ) (hK : ∑ j ∈ s, (K j)ᴴ * K j = 1)
    (M : POVM A P') (ρ : Matrix P P ℂ) (a : A) :
    (krausPullbackPOVM s K hK M).densityProb ρ a = M.densityProb (krausApply s K ρ) a := by
  simp only [POVM.densityProb, krausPullbackPOVM, krausApply, Finset.sum_mul, Finset.mul_sum,
    trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ((K j)ᴴ * M.effect a * K j * ρ).trace
    _ = ((K j)ᴴ * (M.effect a * K j * ρ)).trace := by simp only [Matrix.mul_assoc]
    _ = (M.effect a * K j * ρ * (K j)ᴴ).trace := trace_mul_comm _ _
    _ = (M.effect a * (K j * ρ * (K j)ᴴ)).trace := by simp only [Matrix.mul_assoc]

/-- General Kraus-channel (CPTP-transition) 1-way quantum automaton over alphabet `Alph` with finite
basis `P` (Hilbert-space dimension `|P|`), evolving under an arbitrary trace-preserving Kraus
channel `step a` per input symbol and measured once at the end by a binary accepting POVM `accept`.
Because `step a` may be non-unital, every classical DFA embeds into `OneWayQFA` via Kraus operators
`|δ a q⟩⟨q|`; this model is strictly more general than Kondacs–Watrous measure-many unitary QFAs
and Moore–Crutchfield measure-once unitary QFAs (`OneWayQFA.ofUnitary`), and the ANTV/Nayak
exponential QFA-vs-DFA separation for `{w0 : |w0| ≤ n}` does not hold in this model. -/
structure OneWayQFA (Alph β P : Type*) [Fintype P] [DecidableEq P] where
  /-- Finite index set of Kraus operators at each step. -/
  krausIndex : Finset β
  /-- Initial density matrix in `ℂ^P`. -/
  initial : Matrix P P ℂ
  /-- Proof that `initial` is a valid density matrix. -/
  isDensityMatrix_initial : IsDensityMatrix initial
  /-- Symbol-indexed Kraus family `Alph → β → Matrix P P ℂ`. -/
  step : Alph → β → Matrix P P ℂ
  /-- Trace-preservation completeness `∑ j ∈ krausIndex, K_jᴴ K_j = 1` for every symbol. -/
  step_complete : ∀ a : Alph, ∑ j ∈ krausIndex, (step a j)ᴴ * step a j = 1
  /-- Final binary accepting POVM (`true` = accept, `false` = reject). -/
  accept : POVM Bool P

/-- Construct a measure-once unitary `OneWayQFA` from a pure initial state `ψ` and unitary
transition operators `U a`. -/
@[expose] noncomputable def OneWayQFA.ofUnitary {Alph P : Type*} [Fintype P] [DecidableEq P]
    {ψ : EuclideanSpace ℂ P} (hψ : ‖ψ‖ = 1) (U : Alph → Matrix P P ℂ)
    (hU : ∀ a : Alph, U a ∈ unitaryGroup P ℂ) (accept : POVM Bool P) :
    OneWayQFA Alph Unit P where
  krausIndex := {()}
  initial := pureState ψ
  isDensityMatrix_initial := isDensityMatrix_pureState hψ
  step a _ := U a
  step_complete a := by
    rw [Finset.sum_singleton]
    simpa only [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (hU a)
  accept := accept

/-- Run a Kraus-channel `OneWayQFA` on a word `u : List Alph` starting from a state `ρ`. -/
@[expose] noncomputable def OneWayQFA.runFrom {Alph β P : Type*} [Fintype P] [DecidableEq P]
    (qfa : OneWayQFA Alph β P) (ρ : Matrix P P ℂ) (u : List Alph) : Matrix P P ℂ :=
  u.foldl (fun σ a => krausApply qfa.krausIndex (qfa.step a) σ) ρ

/-- Final state of a Kraus-channel `OneWayQFA` on input word `u : List Alph`. -/
@[expose] noncomputable def OneWayQFA.run {Alph β P : Type*} [Fintype P] [DecidableEq P]
    (qfa : OneWayQFA Alph β P) (u : List Alph) : Matrix P P ℂ :=
  qfa.runFrom qfa.initial u

/-- Acceptance probability of a Kraus-channel `OneWayQFA` on input word `u : List Alph`. -/
@[expose] noncomputable def OneWayQFA.acceptProb {Alph β P : Type*} [Fintype P] [DecidableEq P]
    (qfa : OneWayQFA Alph β P) (u : List Alph) : ℝ :=
  qfa.accept.densityProb (qfa.run u) true

/-- Pull back a POVM through the suffix execution `runFrom · u`. -/
@[expose] noncomputable def OneWayQFA.suffixPOVM {Alph β P A : Type*} [Fintype P] [DecidableEq P]
    [Fintype A] (qfa : OneWayQFA Alph β P) (M : POVM A P) : List Alph → POVM A P
  | [] => M
  | a :: u =>
      krausPullbackPOVM qfa.krausIndex (qfa.step a) (qfa.step_complete a) (qfa.suffixPOVM M u)

theorem OneWayQFA.isDensityMatrix_runFrom {Alph β P : Type*} [Fintype P] [DecidableEq P]
    (qfa : OneWayQFA Alph β P) {ρ : Matrix P P ℂ} (hρ : IsDensityMatrix ρ) (u : List Alph) :
    IsDensityMatrix (qfa.runFrom ρ u) := by
  induction u generalizing ρ with
  | nil => exact hρ
  | cons a u ih =>
      exact ih (isDensityMatrix_krausApply qfa.krausIndex (qfa.step a) (qfa.step_complete a) hρ)

theorem OneWayQFA.isDensityMatrix_run {Alph β P : Type*} [Fintype P] [DecidableEq P]
    (qfa : OneWayQFA Alph β P) (u : List Alph) : IsDensityMatrix (qfa.run u) :=
  qfa.isDensityMatrix_runFrom qfa.isDensityMatrix_initial u

theorem OneWayQFA.densityProb_suffixPOVM {Alph β P A : Type*} [Fintype P] [DecidableEq P]
    [Fintype A] (qfa : OneWayQFA Alph β P) (M : POVM A P) (u : List Alph) (ρ : Matrix P P ℂ)
    (a : A) :
    (qfa.suffixPOVM M u).densityProb ρ a = M.densityProb (qfa.runFrom ρ u) a := by
  induction u generalizing ρ with
  | nil => rfl
  | cons c u ih =>
      simp only [OneWayQFA.suffixPOVM, OneWayQFA.runFrom, List.foldl_cons]
      rw [densityProb_krausPullbackPOVM, ih]
      rfl

/-- Encoded INDEX input `w # i` over the `n`-dependent alphabet `Bool ⊕ Option (Fin n)`, where
`Sum.inl b` is a bit of `w`, `Sum.inr none` is the separator `#`, and `Sum.inr (some i)` is the
query index `i`. -/
@[expose] def indexWord {n : ℕ} (w : Fin n → Bool) (i : Fin n) : List (Bool ⊕ Option (Fin n)) :=
  (List.ofFn w).map Sum.inl ++ [Sum.inr none, Sum.inr (some i)]

/-- The indexing language `L_n = { w # i : w ∈ {0, 1}ⁿ, i ∈ Fin n, wᵢ = true }` over the
`n`-dependent alphabet `Bool ⊕ Option (Fin n)`. Any classical DFA already needs at least `2 ^ n`
states for `indexLanguage n` (all `2 ^ n` prefixes `w` are distinguished by `# i`), unlike the
fixed-alphabet regular language `{ w0 : |w0| ≤ n }` over `{0, 1}` of `[Nayak1999]` and
`[AmbainisNayakTaShmaVazirani2002]`. -/
@[expose] def indexLanguage (n : ℕ) : List (Bool ⊕ Option (Fin n)) → Prop :=
  fun u => ∃ w : Fin n → Bool, ∃ i : Fin n, u = indexWord w i ∧ w i = true

private theorem indexWord_inj {n : ℕ} {w₁ w₂ : Fin n → Bool} {i₁ i₂ : Fin n}
    (h : indexWord w₁ i₁ = indexWord w₂ i₂) : w₁ = w₂ ∧ i₁ = i₂ := by
  have hlen : ((List.ofFn w₁).map (Sum.inl : Bool → Bool ⊕ Option (Fin n))).length =
      ((List.ofFn w₂).map (Sum.inl : Bool → Bool ⊕ Option (Fin n))).length := by
    simp only [List.length_map, List.length_ofFn]
  obtain ⟨hpre, hsuf⟩ := List.append_inj h hlen
  have hw : w₁ = w₂ := by
    have hmap : List.ofFn w₁ = List.ofFn w₂ := List.map_injective_iff.mpr Sum.inl_injective hpre
    ext k
    have hk := congrArg (fun xs : List Bool => xs[k.val]?) hmap
    simpa only [List.getElem?_ofFn, k.isLt, ↓reduceDIte, Option.some.injEq] using hk
  have hi : i₁ = i₂ := by
    have hs := List.cons.inj (List.cons.inj hsuf).2
    exact Option.some.inj (Sum.inr.inj hs.1)
  exact ⟨hw, hi⟩

/-- Promise form of the INDEX-language dimension bound for Kraus-channel 1-way automata (a
corollary of Nayak's QRAC bound `nayak_qrac_dim_ge`, after [Nayak1999]): any Kraus-channel
`OneWayQFA` accepting `indexWord w i` with probability `≥ p` when `w i = true` and `≤ 1 - p` when
`w i = false` (`p ≥ 1 / 2`) has basis dimension at least `2 ^ ((1 - h₂(p)) · n)`. This is the
one-way quantum communication bound for INDEX, **not** the ANTV/Nayak QFA-vs-DFA succinctness
theorem for `{ w0 : |w0| ≤ n }` over `{0, 1}` in the Kondacs–Watrous model (which is outside the
scope of this module). -/
theorem krausAutomaton_indexWord_dim_ge {n : ℕ} {β P : Type*} [Fintype P] [DecidableEq P]
    (qfa : OneWayQFA (Bool ⊕ Option (Fin n)) β P) {p : ℝ} (hp : 1 / 2 ≤ p)
    (hAcc : ∀ w : Fin n → Bool, ∀ i : Fin n, w i = true → p ≤ qfa.acceptProb (indexWord w i))
    (hRej : ∀ w : Fin n → Bool, ∀ i : Fin n,
      w i = false → qfa.acceptProb (indexWord w i) ≤ 1 - p) :
    (2 : ℝ) ^ ((1 - Real.binEntropy p / Real.log 2) * n) ≤ (Fintype.card P : ℝ) := by
  let ρ (w : Fin n → Bool) : Matrix P P ℂ := qfa.run ((List.ofFn w).map Sum.inl)
  let M (i : Fin n) : POVM Bool P := qfa.suffixPOVM qfa.accept [Sum.inr none, Sum.inr (some i)]
  have hρ (w : Fin n → Bool) : IsDensityMatrix (ρ w) := qfa.isDensityMatrix_run _
  have hpt (w : Fin n → Bool) (i : Fin n) : p ≤ (M i).densityProb (ρ w) (w i) := by
    have hrun : qfa.runFrom (ρ w) [Sum.inr none, Sum.inr (some i)] = qfa.run (indexWord w i) := by
      simp only [ρ, OneWayQFA.run, OneWayQFA.runFrom, indexWord, List.foldl_append]
    have hprobTrue : (M i).densityProb (ρ w) true = qfa.acceptProb (indexWord w i) := by
      simp only [M, OneWayQFA.densityProb_suffixPOVM, hrun, OneWayQFA.acceptProb]
    have hsum : (M i).densityProb (ρ w) false + (M i).densityProb (ρ w) true = 1 := by
      have hs := (M i).sum_densityProb (ρ w)
      rw [Fintype.sum_bool, add_comm] at hs
      simpa only [ρ, (hρ w).trace_eq_one, Complex.one_re] using hs
    cases hwi : w i
    · have := hRej w i hwi
      linarith
    · rw [hprobTrue]
      exact hAcc w i hwi
  simpa only [Fintype.card_fin] using nayak_qrac_dim_ge hρ M hp hpt

/-- INDEX-language dimension bound for Kraus-channel 1-way automata (a corollary of Nayak's QRAC
bound `nayak_qrac_dim_ge`, after [Nayak1999]): any Kraus-channel `OneWayQFA` deciding
`indexLanguage n` over `Bool ⊕ Option (Fin n)` with success probability at least `p ≥ 1 / 2`
requires Hilbert-space dimension at least `2 ^ ((1 - h₂(p)) · n)`. A classical DFA also requires
at least `2 ^ n` states for `indexLanguage n`, and every DFA embeds into `OneWayQFA`; this is the
one-way quantum communication bound for INDEX, **not** the ANTV/Nayak QFA-vs-DFA succinctness
theorem for `{ w0 : |w0| ≤ n }` over `{0, 1}` in the Kondacs–Watrous model (which is outside the
scope of this module). -/
theorem krausAutomaton_indexLanguage_dim_ge {n : ℕ} {β P : Type*} [Fintype P] [DecidableEq P]
    (qfa : OneWayQFA (Bool ⊕ Option (Fin n)) β P) {p : ℝ} (hp : 1 / 2 ≤ p)
    (hDec : ∀ u : List (Bool ⊕ Option (Fin n)),
      (indexLanguage n u → p ≤ qfa.acceptProb u) ∧
        (¬ indexLanguage n u → qfa.acceptProb u ≤ 1 - p)) :
    (2 : ℝ) ^ ((1 - Real.binEntropy p / Real.log 2) * n) ≤ (Fintype.card P : ℝ) := by
  refine krausAutomaton_indexWord_dim_ge qfa hp ?_ ?_
  · intro w i hwi
    exact (hDec (indexWord w i)).1 ⟨w, i, rfl, hwi⟩
  · intro w i hwi
    refine (hDec (indexWord w i)).2 ?_
    rintro ⟨w', i', heq, hw'i'⟩
    obtain ⟨rfl, rfl⟩ := indexWord_inj heq
    rw [hwi] at hw'i'
    exact Bool.false_ne_true hw'i'

/-- Promise-form measure-once unitary 1-way QFA specialization of `krausAutomaton_indexWord_dim_ge`
(a corollary of Nayak's QRAC bound, after [Nayak1999]): any measure-once unitary automaton
accepting `indexWord w i` with probability `≥ p` when `w i = true` and `≤ 1 - p` when
`w i = false` (`p ≥ 1 / 2`) requires at least `2 ^ ((1 - h₂(p)) · n)` basis states. Stated in
promise form on `indexWord w i` rather than total recognition of `indexLanguage n`, because a
measure-once unitary automaton cannot recognize a non-empty finite language with bounded error
`p > 1 / 2`. -/
theorem unitaryQFA_indexWord_dim_ge {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    {ψ : EuclideanSpace ℂ P} (hψ : ‖ψ‖ = 1) (U : (Bool ⊕ Option (Fin n)) → Matrix P P ℂ)
    (hU : ∀ a, U a ∈ unitaryGroup P ℂ) (accept : POVM Bool P) {p : ℝ} (hp : 1 / 2 ≤ p)
    (hAcc : ∀ w : Fin n → Bool, ∀ i : Fin n,
      w i = true → p ≤ (OneWayQFA.ofUnitary hψ U hU accept).acceptProb (indexWord w i))
    (hRej : ∀ w : Fin n → Bool, ∀ i : Fin n,
      w i = false → (OneWayQFA.ofUnitary hψ U hU accept).acceptProb (indexWord w i) ≤ 1 - p) :
    (2 : ℝ) ^ ((1 - Real.binEntropy p / Real.log 2) * n) ≤ (Fintype.card P : ℝ) :=
  krausAutomaton_indexWord_dim_ge (OneWayQFA.ofUnitary hψ U hU accept) hp hAcc hRej

end Cslib.Quantum
