/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Crypto.Computational.LWR
public import CslibFrontier.Crypto.Computational.LWR.Concrete
public import CslibFrontier.Crypto.Computational.LWR.PRF
public import CslibFrontier.Crypto.Computational.LWR.Reduction
public import CslibFrontier.Crypto.Computational.LWR.RoundingBorder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Concrete Witnesses and Non-Vacuity Tests for LWR, Reduction, and LWR PRFs

External-module witnesses and failing-instance refutations for
`CslibFrontier.Crypto.Computational.LWR`:

1. **Concrete parameter & arithmetic witness (`q = 16, p = 4, B = 1`)** (`witness_lwr_q16_p4_B1`):
   verifies `4 ∣ 16`, exact uniformity (`dist = 0`), border cardinality `8 ≤ 2 * 1 * 4`, and
   explicit almost key-homomorphic error vectors attaining both nonzero outcomes `-1` and `+1` in
   `{-1, 0, 1} ⊆ ZMod 4`.
2. **Schedule satisfiability and theorem instantiation** (`lwr_reduction_params_satisfiable`,
   `lwr_ggm_params_satisfiable`, `lwr_romPRF_params_satisfiable`):
   - `lwr_reduction_params_satisfiable`: verifies every non-hardness hypothesis of
     `decisionModuleLWR_of_decisionModuleLWE` and instantiates it on an overdetermined,
     bit-expanding, subexponential modulus-to-noise, growing-noise schedule
     (`m κ = 3 * (κ + 1) ^ 3`, `d κ = (κ + 1) ^ 2`, `n κ = 2`, `q κ = 2 ^ (κ + 4)`, `p κ = 3`,
     `B κ = κ + 1`), exercising `n > 1` and the non-divisible `¬ (p κ ∣ q κ)` branch.
   - `lwr_ggm_params_satisfiable`: verifies the growing subexponential modulus schedule
     `q κ = 2 ^ (Nat.sqrt κ + 4)` (`m = id`, `wp = fun _ => 2`), checks syntactic `encLWRMatrix`
     computability and length doubling on `A₀ = fun _ _ _ => 1` (a syntactic side-condition check
     only, since `FixedMatrixBinaryLWR` is unconditionally false on `A₀`; see
     `not_fixedMatrixBinaryLWR_allOnes`), and instantiates
     `lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR` across any caller-supplied
     polynomial-time matrix family `A`.
   - `lwr_romPRF_params_satisfiable`: verifies `ComputableInPolyTime inLen encUnary encUnary` at
     `inLen κ = κ + 1` on `d κ = (κ + 1) ^ 2`, `q κ = 2 ^ (κ + 4)`, `p κ = 4`, instantiating
     `lwrRomWordPRF_secure_of_decisionModuleLWRWith` both directly and chained through
     `decisionModuleLWR_of_decisionModuleLWE` at `B κ = κ + 1` (exercising the `p κ ∣ q κ` branch).
3. **Failing-instance non-vacuity refutations**:
   - `not_decisionModuleLWRWith_zeroDim` & `not_decisionModuleLWR_zeroDim`: delegate to
     `ModuleLWR.not_decisionModuleLWRWith_of_zeroSample` at rank `d = 0`
     (`m = 1`, `n = 1`, `q = 2`, `p = 2`).
   - `not_fixedMatrixBinaryLWR_zero`: delegates to `not_fixedMatrixBinaryLWR_of_zeroMatrix` at zero
     matrix `A = 0` (`m = 1`, `q = 2`, `wp = 1`).
   - `not_fixedMatrixBinaryLWR_allOnes`: refutes `FixedMatrixBinaryLWR` on the rank-`1` all-ones
     matrix `A = fun _ _ _ => 1` (`m = id`, `wp = fun _ => 2`, any modulus schedule `q`) with
     constant distinguishing advantage `3 / 4` for all `κ ≥ 2`.
4. **Concrete bounds, finite-control transfers, and sharpness witnesses**:
   verifies a concrete rounding-slack `< 1` regime (`q = 16, p = 4, B = 1`), finite-control
   `ModuleLWE → ModuleLWR` transfers and asymptotic recovery on the overdetermined growing-noise
   schedule, parameterized LWR-GGM-PRF finite-control transfers and concrete hybrid bounds over
   arbitrary polynomial-time matrix families `A` at `q κ = 2 ^ (Nat.sqrt κ + 4)`, LWR-ROM-PRF
   concrete bounds at `d κ = (κ + 1) ^ 2` and `B κ = κ + 1`, `1`-query ROM-PRF refutations, and
   boundary tests at varying `m κ = κ` (including `m 0 = 0`).
-/

public section

namespace CslibFrontierTests.Crypto.LWR

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open scoped Cslib.Probability.PMF Matrix NNReal ENNReal

/-! ### Concrete Arithmetic & Rounding Witness -/

/-- **Concrete non-vacuity witness** at `q = 16, p = 4, B = 1`: `4 ∣ 16`, exact uniformity
(`dist = 0`), border cardinality `8 ≤ 2 * 1 * 4`, and concrete almost key-homomorphic pairs
attaining nonzero errors `-1` and `+1` in `{-1, 0, 1} ⊆ ZMod 4`. -/
theorem witness_lwr_q16_p4_B1 :
    letI := Classical.decPred (IsRoundingBorder 16 4 1)
    4 ∣ 16 ∧
    dist ((PMF.uniformOfFintype (ZMod 16)).map (ZMod.modulusSwitch 4))
      (PMF.uniformOfFintype (ZMod 4)) = 0 ∧
    (Finset.univ.filter (IsRoundingBorder 16 4 1)).card = 8 ∧
    (Finset.univ.filter (IsRoundingBorder 16 4 1)).card ≤ 2 * 1 * 4 ∧
    (let a : Fin 2 → ZMod 16 := ![1, 1]
     let s₁ : Fin 2 → ZMod 16 := ![1, 0]
     let s₂ : Fin 2 → ZMod 16 := ![0, 1]
     let err : ZMod 4 := ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
       ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂))
     err ∈ ({(-1 : ZMod 4), 0, 1} : Set (ZMod 4)) ∧ err = -1 ∧ err ≠ 0) ∧
    (let a : Fin 2 → ZMod 16 := ![1, 1]
     let s₁ : Fin 2 → ZMod 16 := ![2, 0]
     let s₂ : Fin 2 → ZMod 16 := ![0, 15]
     let err : ZMod 4 := ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
       ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂))
     err ∈ ({(-1 : ZMod 4), 0, 1} : Set (ZMod 4)) ∧ err = 1 ∧ err ≠ 0) := by
  classical
  have hdvd : 4 ∣ 16 := by decide
  have hcard : (Finset.univ.filter (IsRoundingBorder 16 4 1)).card = 8 := by
    rw [show (Finset.univ : Finset (ZMod 16)).filter (IsRoundingBorder 16 4 1) =
        (Finset.univ : Finset (ZMod 16)).filter fun x =>
          lwrIsBorderBool 16 4 1 x.val = true from by
      ext x
      simp [lwrIsBorderBool_eq_true_iff (by omega : 0 < 4) (by omega : 4 ≤ 16)]]
    decide
  have hsw (k : ℤ) : ZMod.modulusSwitch 4 (k : ZMod 16) = (lwrRoundInt 16 4 k : ZMod 4) := by
    rw [ZMod.modulusSwitch_intCast (by decide), ZMod.round_scale_eq_div (by decide)]
    rfl
  let a : Fin 2 → ZMod 16 := ![1, 1]
  have hpair (s₁ s₂ : Fin 2 → ZMod 16) (k₁ k₂ k₃ : ℤ) (e : ZMod 4)
      (h1 : a ⬝ᵥ s₁ = k₁) (h2 : a ⬝ᵥ s₂ = k₂) (h3 : a ⬝ᵥ (s₁ + s₂) = k₃)
      (he : (lwrRoundInt 16 4 k₁ : ZMod 4) + (lwrRoundInt 16 4 k₂ : ZMod 4) -
        (lwrRoundInt 16 4 k₃ : ZMod 4) = e) (hne : e ≠ 0) :
      let err : ZMod 4 := ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
        ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂))
      err ∈ ({(-1 : ZMod 4), 0, 1} : Set (ZMod 4)) ∧ err = e ∧ err ≠ 0 := by
    have herr : ZMod.modulusSwitch 4 (a ⬝ᵥ s₁) + ZMod.modulusSwitch 4 (a ⬝ᵥ s₂) -
        ZMod.modulusSwitch 4 (a ⬝ᵥ (s₁ + s₂)) = e := by
      rw [h1, h2, h3, hsw, hsw, hsw, he]
    exact ⟨lwr_almostKeyHomomorphic (by decide) s₁ s₂ a, herr, by rwa [herr]⟩
  exact ⟨hdvd, dist_modulusSwitch_uniform_eq_zero hdvd, hcard, by omega,
    hpair ![1, 0] ![0, 1] 1 1 2 (-1)
      (by decide) (by decide) (by decide) (by decide) (by decide),
    hpair ![2, 0] ![0, 15] 2 15 1 1
      (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-! ### Schedule Satisfiability and Theorem Instantiation -/

/-- All non-hardness side conditions of `decisionModuleLWR_of_decisionModuleLWE` are jointly
satisfiable on the overdetermined, bit-expanding, subexponential modulus-to-noise, growing-noise
schedule `m κ = 3 * (κ + 1) ^ 3`, `d κ = (κ + 1) ^ 2`, `n κ = 2`, `q κ = 2 ^ (κ + 4)`, `p κ = 3`,
`B κ = κ + 1` (i.i.d. uniform coefficients in `[-B κ, B κ]`, giving `q κ / B κ = 2 ^ Θ(√(d κ))`
and exercising both `n > 1` and the `¬ (p κ ∣ q κ)` branch of `hunif`), implying
`DecisionModuleLWR m d n q p` from `DecisionModuleLWE m d n q noise`. -/
theorem lwr_reduction_params_satisfiable :
    let m : ℕ → ℕ := fun κ => 3 * (κ + 1) ^ 3
    let d : ℕ → ℕ := fun κ => (κ + 1) ^ 2
    let n : ℕ → ℕ := fun _ => 2
    let q : ℕ → ℕ := fun κ => 2 ^ (κ + 4)
    let p : ℕ → ℕ := fun _ => 3
    let B : ℕ → ℕ := fun κ => κ + 1
    let noise : (κ : ℕ) → PMF (Fin (n κ) → ZMod (q κ)) :=
      fun κ => (PMF.uniformOfFintype (Fin (n κ) → Fin (2 * B κ + 1))).map fun f j =>
        (((f j).val : ℤ) - (B κ : ℤ) : ZMod (q κ))
    haveI : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
    (∀ κ, 2 * d κ < m κ) ∧
    (∀ κ, p κ ≤ q κ) ∧
    (∀ κ, ¬ p κ ∣ q κ) ∧
    (∀ κ, ∀ e ∈ (noise κ).support, ∀ j, |(e j).valMinAbs| ≤ B κ) ∧
    ComputableInPolyTime q encUnary encNat ∧
    ComputableInPolyTime p encUnary encNat ∧
    ComputableInPolyTime B encUnary encNat ∧
    Negligible (fun κ => ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ) ∧
    Negligible (fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) ∧
    (DecisionModuleLWE m d n q noise → DecisionModuleLWR m d n q p) := by
  intro m d n q p B noise
  have hdm : ∀ κ, 2 * d κ < m κ := fun κ =>
    calc 2 * (κ + 1) ^ 2 < 3 * (κ + 1) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ ≤ 3 * (κ + 1) ^ 3 :=
          Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by omega) (by decide))
  have hpq : ∀ κ, p κ ≤ q κ := fun κ => by
    have : 2 ^ 4 ≤ 2 ^ (κ + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [p, q]
    omega
  have hndvd : ∀ κ, ¬ p κ ∣ q κ := fun _ h =>
    absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_three h) (by decide)
  have hbound : ∀ κ, ∀ e ∈ (noise κ).support, ∀ j, |(e j).valMinAbs| ≤ B κ := by
    intro κ e he j
    simp only [noise, PMF.mem_support_map_iff] at he
    rcases he with ⟨f, _, rfl⟩
    have : NeZero (q κ) := ⟨by positivity⟩
    have hfj : ((f j).val : ℤ) < 2 * (B κ : ℤ) + 1 := by exact_mod_cast (f j).isLt
    dsimp only
    rw [← Int.cast_sub]
    refine (ZMod.abs_valMinAbs_intCast_le (q := q κ) (((f j).val : ℤ) - (B κ : ℤ))).trans ?_
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hq : ComputableInPolyTime q encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp (.unary_add' .id' (.const 4))
  have hp : ComputableInPolyTime p encUnary encNat := .const 3
  have hB : ComputableInPolyTime B encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (.unary_add' .id' (.const 1))
  have hborder : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ := by
    refine negligible_of_le
      (PolynomiallyBounded.negligible_div_two_pow
        (by growth_poly : PolynomiallyBounded fun κ => 18 * (κ + 1) ^ 4)) fun κ => ?_
    dsimp only [m, n, B, p, q]
    have hpowle : (2 : ℝ≥0) ^ κ ≤ 2 ^ (κ + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (((3 * (κ + 1) ^ 3 * 2 : ℕ) : ℝ≥0) * (((κ + 1) * 3 : ℕ) : ℝ≥0)) /
          ((2 ^ (κ + 4) : ℕ) : ℝ≥0)
        = ((18 * (κ + 1) ^ 4 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (κ + 4) := by
          push_cast
          ring
      _ ≤ ((18 * (κ + 1) ^ 4 : ℕ) : ℝ≥0) / 2 ^ κ :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpowle
  have hunif : Negligible fun κ =>
      ((m κ * n κ : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ) := by
    refine negligible_of_le
      (PolynomiallyBounded.negligible_div_two_pow
        (by growth_poly : PolynomiallyBounded fun κ => 18 * (κ + 1) ^ 3)) fun κ => ?_
    simp only [hndvd κ, ↓reduceIte]
    dsimp only [m, n, p, q]
    have hpowle : (2 : ℝ≥0) ^ κ ≤ 2 ^ (κ + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc ((3 * (κ + 1) ^ 3 * 2 : ℕ) : ℝ≥0) * ((3 : ℝ≥0) / ((2 ^ (κ + 4) : ℕ) : ℝ≥0))
        = ((18 * (κ + 1) ^ 3 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (κ + 4) := by
          push_cast
          ring
      _ ≤ ((18 * (κ + 1) ^ 3 : ℕ) : ℝ≥0) / 2 ^ κ :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpowle
  exact ⟨hdm, hpq, hndvd, hbound, hq, hp, hB, hborder, hunif, fun hlwe =>
    decisionModuleLWR_of_decisionModuleLWE hlwe hpq hbound hq hp hB hborder hunif⟩

/-- Schedule satisfiability and parameterized GGM instantiation for
`lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR` at `m κ = κ`, `wp κ = 2`, and growing
subexponential modulus `q κ = 2 ^ (Nat.sqrt κ + 4)`:
- `A₀ = fun _ _ _ => 1` serves **strictly** as a syntactic `encLWRMatrix` computability and
  length-doubling witness (`FixedMatrixBinaryLWR` is unconditionally false on `A₀`; see
  `not_fixedMatrixBinaryLWR_allOnes`).
- The conditional `FixedMatrixBinaryLWR → PseudorandomFunction` implication is quantified over any
  caller-supplied matrix family `A` whose `encLWRMatrix` encoding is polynomial-time computable. -/
theorem lwr_ggm_params_satisfiable :
    let m : ℕ → ℕ := id
    let wp : ℕ → ℕ := fun _ => 2
    let q : ℕ → ℕ := fun κ => 2 ^ (Nat.sqrt κ + 4)
    let A₀ : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)) := fun _ _ _ => 1
    haveI : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
    (∀ κ, m κ * wp κ = 2 * κ) ∧
    ComputableInPolyTime q encUnary encNat ∧
    ComputableInPolyTime wp encUnary encUnary ∧
    ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A₀ κ i j).val)
      encUnary encLWRMatrix ∧
    ComputableInPolyTime (lwrPRG m q wp A₀) encBits encBits ∧
    (∀ seed : List Bool, (lwrPRG m q wp A₀ seed).length = 2 * seed.length) ∧
    (∀ A : (κ : ℕ) → Matrix (Fin (m κ)) (Fin κ) (ZMod (q κ)),
      ComputableInPolyTime
        (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
        encUnary encLWRMatrix →
      ComputableInPolyTime (lwrPRG m q wp A) encBits encBits ∧
      (∀ seed : List Bool, (lwrPRG m q wp A seed).length = 2 * seed.length) ∧
      (FixedMatrixBinaryLWR m q wp A →
        PseudorandomFunction (GGM.eval (lwrPRG m q wp A)))) := by
  intro m wp q A₀
  have : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
  have hmwp : ∀ κ, m κ * wp κ = 2 * κ := fun κ => by dsimp [m, wp]; ring
  have hq : ComputableInPolyTime q encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp (.unary_add' .unary_sqrt (.const 4))
  have hwp : ComputableInPolyTime wp encUnary encUnary := .const 2
  have hA₀ : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (m κ) => List.ofFn fun j : Fin κ => (A₀ κ i j).val)
      encUnary encLWRMatrix := by
    have hval : (fun κ : ℕ => List.ofFn fun i : Fin (m κ) =>
          List.ofFn fun j : Fin κ => (A₀ κ i j).val) =
        fun κ : ℕ => List.replicate κ (List.replicate κ 1) := by
      funext κ
      have h1 : (1 : ZMod (q κ)).val = 1 :=
        ZMod.val_one'' (by
          have : 2 ^ 4 ≤ 2 ^ (Nat.sqrt κ + 4) := Nat.pow_le_pow_right (by decide) (by omega)
          dsimp [q]
          omega)
      simp [m, A₀, h1, List.ofFn_const]
    have hinner : ComputableInPolyTime (fun κ => List.replicate κ 1) encUnary (encList encNat) :=
      ComputableInPolyTime.replicate .id' (.const 1)
    exact (ComputableInPolyTime.replicate .id' hinner).of_enc_eq fun κ =>
      congrArg encLWRMatrix (congrFun hval κ)
  exact ⟨hmwp, hq, hwp, hA₀, computableInPolyTime_lwrPRG A₀ hq hwp hA₀, length_lwrPRG A₀ hmwp,
    fun A hA => ⟨computableInPolyTime_lwrPRG A hq hwp hA, length_lwrPRG A hmwp,
      lwrGGM_pseudorandomFunction_of_fixedMatrixBinaryLWR A hq hwp hmwp hA⟩⟩

/-- The non-hardness input-length side condition `ComputableInPolyTime inLen encUnary encUnary`
of `lwrRomWordPRF_secure_of_decisionModuleLWRWith` holds at `inLen κ = κ + 1` on the
subexponential modulus-to-noise schedule `d κ = (κ + 1) ^ 2`, `q κ = 2 ^ (κ + 4)`, `p κ = 4`,
instantiating the asymptotic ROM PRF security theorem both directly from `DecisionModuleLWRWith`
and chained from `DecisionModuleLWE` with growing uniform `[-B κ, B κ]` noise (`B κ = κ + 1`,
exercising the divisible `p κ ∣ q κ` branch of `decisionModuleLWR_of_decisionModuleLWE`). -/
theorem lwr_romPRF_params_satisfiable :
    let d : ℕ → ℕ := fun κ => (κ + 1) ^ 2
    let q : ℕ → ℕ := fun κ => 2 ^ (κ + 4)
    let p : ℕ → ℕ := fun _ => 4
    let B : ℕ → ℕ := fun κ => κ + 1
    let inLen : ℕ → ℕ := fun κ => κ + 1
    let secretLaw : (κ : ℕ) → PMF (Fin (d κ) → ZMod (q κ)) :=
      fun κ => PMF.uniformOfFintype (Fin (d κ) → ZMod (q κ))
    let noise : (κ : ℕ) → PMF (Fin 1 → ZMod (q κ)) :=
      fun κ => (PMF.uniformOfFintype (Fin (2 * B κ + 1))).map fun i _ =>
        ((i.val : ℤ) - (B κ : ℤ) : ZMod (q κ))
    haveI : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
    ComputableInPolyTime inLen encUnary encUnary ∧
    ((∀ {m : ℕ → ℕ}, PolynomiallyBounded m →
        DecisionModuleLWRWith m d (fun _ => 1) q p
          (fun κ => (secretLaw κ).map fun s j _ => s j)) →
      Game.Indistinguishable
        (lwrRomWordRealGame d q p inLen secretLaw)
        (lwrRomWordIdealGame d q p inLen)
        (IsOraclePPT encBool)) ∧
    ((∀ {m : ℕ → ℕ}, PolynomiallyBounded m →
        DecisionModuleLWE m d (fun _ => 1) q noise) →
      Game.Indistinguishable
        (lwrRomWordRealGame d q p inLen secretLaw)
        (lwrRomWordIdealGame d q p inLen)
        (IsOraclePPT encBool)) := by
  intro d q p B inLen secretLaw noise
  have : ∀ κ, NeZero (q κ) := fun κ => ⟨by positivity⟩
  have hinLen : ComputableInPolyTime inLen encUnary encUnary :=
    ComputableInPolyTime.unary_add' .id' (.const 1)
  refine ⟨hinLen, fun hlwr => lwrRomWordPRF_secure_of_decisionModuleLWRWith hlwr hinLen,
    fun hlwe => lwrRomWordPRF_secure_of_decisionModuleLWRWith (fun {m} hm => ?_) hinLen⟩
  have hsecEq : (fun κ => (secretLaw κ).map fun s (j : Fin (d κ)) (_ : Fin 1) => s j) =
      fun κ => PMF.uniformOfFintype (Fin (d κ) → Fin 1 → ZMod (q κ)) := by
    funext κ
    exact PMF.uniformOfFintype_map_equiv
      (Equiv.piCongrRight fun _ => (Equiv.funUnique (Fin 1) (ZMod (q κ))).symm)
  rw [hsecEq]
  have hpq : ∀ κ, p κ ≤ q κ := fun κ => by
    have : 2 ^ 4 ≤ 2 ^ (κ + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [p, q]
    omega
  have hbound : ∀ κ, ∀ e ∈ (noise κ).support, ∀ j, |(e j).valMinAbs| ≤ B κ := by
    intro κ e he j
    simp only [noise, PMF.mem_support_map_iff] at he
    rcases he with ⟨i, _, rfl⟩
    have hi : (i.val : ℤ) < 2 * (B κ : ℤ) + 1 := by exact_mod_cast i.isLt
    dsimp only
    rw [← Int.cast_sub]
    refine (ZMod.abs_valMinAbs_intCast_le (q := q κ) ((i.val : ℤ) - (B κ : ℤ))).trans ?_
    exact abs_le.mpr ⟨by omega, by omega⟩
  have hq : ComputableInPolyTime q encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp (.unary_add' .id' (.const 4))
  have hB : ComputableInPolyTime B encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (.unary_add' .id' (.const 1))
  have hborder : Negligible fun κ =>
      ((m κ * 1 : ℕ) : ℝ≥0) * ((B κ * p κ : ℕ) : ℝ≥0) / q κ := by
    refine negligible_of_le
      (PolynomiallyBounded.negligible_div_two_pow
        (hm.mul (by growth_poly : PolynomiallyBounded fun κ => 4 * (κ + 1)))) fun κ => ?_
    dsimp only [B, p, q]
    have hpowle : (2 : ℝ≥0) ^ κ ≤ 2 ^ (κ + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc (((m κ * 1 : ℕ) : ℝ≥0) * (((κ + 1) * 4 : ℕ) : ℝ≥0)) / ((2 ^ (κ + 4) : ℕ) : ℝ≥0)
        = ((m κ * (4 * (κ + 1)) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ (κ + 4) := by
          push_cast
          ring
      _ ≤ ((m κ * (4 * (κ + 1)) : ℕ) : ℝ≥0) / 2 ^ κ :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hpowle
  have hunif : Negligible fun κ =>
      ((m κ * 1 : ℕ) : ℝ≥0) * (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ) := by
    have h0 : (fun κ => ((m κ * 1 : ℕ) : ℝ≥0) *
        (if p κ ∣ q κ then 0 else (p κ : ℝ≥0) / q κ)) = 0 := by
      funext κ
      have hdvd : p κ ∣ q κ := by
        dsimp [p, q]
        rw [show κ + 4 = 2 + (κ + 2) by omega, pow_add]
        exact dvd_mul_right 4 _
      simp [hdvd]
    rw [h0]
    exact negligible_zero
  exact decisionModuleLWR_of_decisionModuleLWE (hlwe hm) hpq hbound hq (.const 4) hB hborder hunif

/-! ### Failing-Instance Non-Vacuity Refutations -/

/-- **Non-vacuity refutation of `DecisionModuleLWRWith`**: at rank `d = 0` (`m = 1, n = 1,
q = 2, p = 2`), `ModuleLWR.firstCoordZeroDistinguisher` achieves constant advantage `1 / 2`. -/
theorem not_decisionModuleLWRWith_zeroDim
    (secret : (κ : ℕ) → PMF (Fin 0 → Fin 1 → ZMod 2)) :
    ¬ DecisionModuleLWRWith (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 2)
        secret :=
  ModuleLWR.not_decisionModuleLWRWith_of_zeroSample secret
    (Filter.Frequently.of_forall fun _ => ⟨Nat.zero_lt_one, Nat.zero_lt_one, le_rfl, Or.inl rfl⟩)

/-- **Non-vacuity refutation of `DecisionModuleLWR`**: uniform-secret rank `d = 0` fails
`DecisionModuleLWR`. -/
theorem not_decisionModuleLWR_zeroDim :
    ¬ DecisionModuleLWR (fun _ => 1) (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 2) :=
  not_decisionModuleLWRWith_zeroDim _

/-- **Non-vacuity refutation of `FixedMatrixBinaryLWR`**: for the zero matrix `A = 0` (`m = 1`,
`q = 2`, `wp = 1`), `FixedMatrixBinaryLWR` fails via `not_fixedMatrixBinaryLWR_of_zeroMatrix`. -/
theorem not_fixedMatrixBinaryLWR_zero :
    ¬ FixedMatrixBinaryLWR (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 0) :=
  not_fixedMatrixBinaryLWR_of_zeroMatrix (fun _ => 1) (fun _ => 2) (fun _ => 1) (fun _ => 0)
    (Filter.Frequently.of_forall fun _ => ⟨Nat.zero_lt_one, le_rfl, rfl⟩)

private def firstTwoEqPRGDistinguisher : Crypto.Distinguisher :=
  fun _ w =>
    let ns := (Decoder.list Decoder.nat).decode w
    pure (decide (ns.getD 0 0 = ns.getD 1 1))

/-- **Non-vacuity refutation of `FixedMatrixBinaryLWR` on the constant all-`1` matrix**: for any
modulus schedule `q` (`m = id`, `wp = fun _ => 2`), every row of `A = fun _ _ _ => 1` is identical,
so all output coordinates agree on every seed and comparing the first two coordinates achieves
exact advantage `3 / 4` for all `κ ≥ 2` (refuting both `q = fun _ => 16` and growing `q`). -/
theorem not_fixedMatrixBinaryLWR_allOnes (q : ℕ → ℕ) :
    ¬ FixedMatrixBinaryLWR id q (fun _ => 2) (fun _ _ _ => 1) := by
  have hPPT : IsPPT encBool firstTwoEqPRGDistinguisher := by
    have _ := (Decoder.list Decoder.nat).computableInPolyTime
    have _ : ComputableInPolyTime (fun ns : List ℕ => ns.getD 0 0) (encList encNat) encNat :=
      ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.of_eq fun _ => rfl) (.const 0) 0
    have _ : ComputableInPolyTime (fun ns : List ℕ => ns.getD 1 1) (encList encNat) encNat :=
      ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.of_eq fun _ => rfl) (.const 1) 1
    exact (by polytime : ComputableInPolyTime
      (fun p : ℕ × List Bool => decide (((Decoder.list Decoder.nat).decode p.2).getD 0 0 =
        ((Decoder.list Decoder.nat).decode p.2).getD 1 1))
      (encProd encUnary encBits) encBool).isPPTOn
  intro hsec
  refine not_negligible_of_frequently_ge (c := (3 / 4 : ℝ≥0)) (by norm_num) ?_
    (hsec firstTwoEqPRGDistinguisher hPPT)
  refine (Filter.eventually_atTop.mpr ⟨2, fun κ hκ => ?_⟩).frequently
  have h0 : 0 < κ := by omega
  have h1 : 1 < κ := by omega
  let real := distinguishingGame
    ((lwrPRGOutputDist id q (fun _ => 2) (fun _ _ _ => 1) κ).map fun v =>
      encList encNat (List.ofFn fun i => (v i).val)) (firstTwoEqPRGDistinguisher κ)
  let ideal := distinguishingGame
    ((PMF.uniformOfFintype (Fin (id κ) → ZMod (2 ^ 2))).map fun v =>
      encList encNat (List.ofFn fun i => (v i).val)) (firstTwoEqPRGDistinguisher κ)
  have hreal : real = PMF.pure true := by
    simp only [real, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map,
      lwrPRGOutputDist]
    drop_uniform with s
    simp [firstTwoEqPRGDistinguisher, Decoder.decode_enc, List.getD_eq_getElem?_getD, h0, h1,
      ProbComp.eval_pure]
  have hproj : ((PMF.uniformOfFintype (Fin κ → ZMod 4)).map fun v => v ⟨0, h0⟩ - v ⟨1, h1⟩) =
      PMF.uniformOfFintype (ZMod 4) :=
    PMF.uniformOfFintype_map_of_shift fun c => ⟨Equiv.addRight (Pi.single ⟨0, h0⟩ c), fun _ => by
      simp [sub_add_eq_add_sub]⟩
  have hidealTrue : ideal true = (4 : ℝ≥0∞)⁻¹ := by
    simp only [ideal, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_map]
    dsimp only [Function.comp_def]
    have hsimp : (PMF.uniformOfFintype (Fin (id κ) → ZMod (2 ^ 2))).bind
          (fun v => ProbComp.eval (firstTwoEqPRGDistinguisher κ
            (encList encNat (List.ofFn fun i => (v i).val)))) =
        ((PMF.uniformOfFintype (Fin κ → ZMod 4)).map fun v => v ⟨0, h0⟩ - v ⟨1, h1⟩).bind
          fun z => PMF.pure (decide (z = 0)) := by
      change (PMF.uniformOfFintype (Fin κ → ZMod 4)).bind _ = _
      rw [PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun v => ?_)
      simp [firstTwoEqPRGDistinguisher, Decoder.decode_enc, List.getD_eq_getElem?_getD, h0, h1,
        ProbComp.eval_pure, (ZMod.val_injective (n := 4)).eq_iff, sub_eq_zero]
    rw [hsimp, hproj, PMF.bind_apply, tsum_eq_single (0 : ZMod 4) fun z hz => by simp [hz]]
    simp [PMF.uniformOfFintype_apply, ZMod.card]
  have hidealFalse : ideal false = 1 - (4 : ℝ≥0∞)⁻¹ :=
    ENNReal.eq_sub_of_add_eq (by norm_num)
      (by simpa only [tsum_bool, hidealTrue] using ideal.tsum_coe)
  have hfail : Game.failProbability ideal = 3 / 4 := by
    rw [Game.failProbability, hidealFalse, ENNReal.toNNReal_sub (by norm_num),
      ENNReal.toNNReal_inv, ENNReal.toNNReal_ofNat]
    exact tsub_eq_of_eq_add (by norm_num)
  exact (show Game.advantage real ideal = 3 / 4 by
    rw [hreal, Game.advantage_pure_true_left, hfail]).ge

/-! ### Concrete LWR Bounds, Finite-Control Transfers, and Sharpness -/

section LWRConcrete

example : (1 / 8 : ℝ≥0) + (1 / 8 : ℝ≥0) + ModuleLWR.roundingSlack 1 1 16 4 1 < 1 := by
  simp [ModuleLWR.roundingSlack]
  norm_num

-- Finite-control Module-LWE → DecisionModuleLWR transfer on the overdetermined, growing-noise,
-- subexponential modulus-to-noise schedule (`n = 2`, `p = 3`, `¬ (p ∣ q)`):
example
    {εLWE : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hLWE : Game.IndistinguishableWithin
      (fun (D : ModuleLWE.Distinguisher (fun κ => 3 * (κ + 1) ^ 3) (fun κ => (κ + 1) ^ 2)
        (fun _ => 2) (fun κ => 2 ^ (κ + 4))) κ =>
        ModuleLWE.realGame (PMF.uniformOfFintype _)
          (PMF.pi fun _ =>
            (PMF.uniformOfFintype (Fin 2 → Fin (2 * (κ + 1) + 1))).map fun f j =>
              (((f j).val : ℤ) - ((κ + 1 : ℕ) : ℤ) : ZMod (2 ^ (κ + 4)))) (D κ))
      (fun D κ => ModuleLWE.randomGame (D κ))
      (WithinModuleLWEControl (fun κ => 3 * (κ + 1) ^ 3) (fun κ => (κ + 1) ^ 2) (fun _ => 2)
        (fun κ => 2 ^ (κ + 4)))
      εLWE)
    (hneg : ∀ prof : ControlTime.ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => εLWE κ prof) :
    DecisionModuleLWR (fun κ => 3 * (κ + 1) ^ 3) (fun κ => (κ + 1) ^ 2) (fun _ => 2)
      (fun κ => 2 ^ (κ + 4)) (fun _ => 3) := by
  have : ∀ κ, NeZero (2 ^ (κ + 4)) := fun κ => ⟨by positivity⟩
  obtain ⟨_, hpq, _, hbound, hq, hp, hB, hborder, hunif, _⟩ := lwr_reduction_params_satisfiable
  have ⟨_, _, _, _, _, _, _, _, hconc⟩ :=
    decisionModuleLWRWith_controlWithin_of_moduleLWEWith hLWE hpq
      (fun κ _ he i j => hbound κ _ ((PMF.mem_support_pi_iff _ _).mp he i) j) hq hp hB
  let _ := hconc
  exact decisionModuleLWRWith_of_moduleLWEWith_controlWithin hLWE hneg hpq
    (fun κ _ he i j => hbound κ _ ((PMF.mem_support_pi_iff _ _).mp he i) j)
    hq hp hB hborder hunif

-- Finite-control LWR-PRG bit-packing transfer and GGM PRF lift parameterized over an arbitrary
-- polynomial-time deterministic matrix family `A` at growing subexponential modulus
-- `q κ = 2 ^ (Nat.sqrt κ + 4)` (avoiding provably false `A = 1`, refuted by
-- `not_fixedMatrixBinaryLWR_allOnes`):
example
    (A : (κ : ℕ) → Matrix (Fin (id κ)) (Fin κ) (ZMod (2 ^ (Nat.sqrt κ + 4))))
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (id κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary encLWRMatrix)
    {ε : ℕ → ControlTime.ControlProfile → ℝ≥0}
    (hprg : Game.IndistinguishableWithin
      (fun D κ => distinguishingGame
        ((lwrPRGOutputDist id (fun κ => 2 ^ (Nat.sqrt κ + 4)) (fun _ => 2) A κ).map
          fun v => encList encNat (List.ofFn fun i => (v i).val))
        (D κ))
      (fun D κ => distinguishingGame
        ((PMF.uniformOfFintype (Fin (id κ) → ZMod (2 ^ 2))).map
          fun v => encList encNat (List.ofFn fun i => (v i).val))
        (D κ))
      WithinDistinguisherControl ε)
    (hneg : ∀ prof : ControlTime.ControlProfile, PolynomiallyBounded prof.profile →
      Negligible fun κ => ε κ prof) :
    ComputationallyIndistinguishable
        (generatorEnsemble (lwrPRG id (fun κ => 2 ^ (Nat.sqrt κ + 4)) (fun _ => 2) A))
        (fun κ => BitString.uniformList (2 * κ)) ∧
      PseudorandomFunction
        (GGM.eval (lwrPRG id (fun κ => 2 ^ (Nat.sqrt κ + 4)) (fun _ => 2) A)) := by
  have : ∀ κ, NeZero (2 ^ (Nat.sqrt κ + 4)) := fun κ => ⟨by positivity⟩
  obtain ⟨hmwp, _, hwp, _, _, _, hinst⟩ := lwr_ggm_params_satisfiable
  obtain ⟨_, _, hprf⟩ := hinst A hA
  obtain ⟨_, _, _, _, _, _, hpack⟩ :=
    lwrPRG_controlWithin_of_fixedMatrixControlWithin (m := id)
      (q := fun κ => 2 ^ (Nat.sqrt κ + 4)) (wp := fun _ => 2) A hwp hmwp hprg
  have hgen : ComputationallyIndistinguishable
      (generatorEnsemble (lwrPRG id (fun κ => 2 ^ (Nat.sqrt κ + 4)) (fun _ => 2) A))
      (fun κ => BitString.uniformList (2 * κ)) :=
    indistinguishable_of_controlWithin hpack fun prof hprof =>
      hneg _ (ControlTime.polynomiallyBounded_prepareSteps hprof)
  exact ⟨hgen, hprf (indistinguishable_of_controlWithin hprg hneg)⟩

-- Unconditional 1-query GGM hybrid advantage identity/bound and `IsPPT` preservation for any
-- polynomial-time matrix family `A` at growing modulus `q κ = 2 ^ (Nat.sqrt κ + 4)`:
example
    (A : (κ : ℕ) → Matrix (Fin (id κ)) (Fin κ) (ZMod (2 ^ (Nat.sqrt κ + 4))))
    (hA : ComputableInPolyTime
      (fun κ => List.ofFn fun i : Fin (id κ) => List.ofFn fun j : Fin κ => (A κ i j).val)
      encUnary encLWRMatrix)
    (adversary : OracleDistinguisher) (hadversary : IsOraclePPT encBool adversary) (κ : ℕ)
    (hqueries : (adversary κ []).IsQueryBounded 1) :
    Game.advantage (ProbComp.eval
        (prfRealGame id
          (GGM.eval (lwrPRG id (fun κ => 2 ^ (Nat.sqrt κ + 4)) (fun _ => 2) A)) adversary κ))
        (ProbComp.eval (prfIdealGame id id adversary κ)) =
      dyadicSize κ * dyadicSize 1 *
        Game.advantage
          (distinguishingGame
            ((lwrPRGOutputDist id (fun κ => 2 ^ (Nat.sqrt κ + 4)) (fun _ => 2) A κ).map
              fun v => encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMDistinguisher id (fun κ => 2 ^ (Nat.sqrt κ + 4)) (fun _ => 2) A
              adversary (fun _ => 1) κ))
          (distinguishingGame
            ((PMF.uniformOfFintype (Fin (id κ) → ZMod (2 ^ 2))).map
              fun v => encList encNat (List.ofFn fun i => (v i).val))
            (lwrGGMDistinguisher id (fun κ => 2 ^ (Nat.sqrt κ + 4)) (fun _ => 2) A
              adversary (fun _ => 1) κ)) ∧
      Game.advantage (ProbComp.eval
          (prfRealGame id
            (GGM.eval (lwrPRG id (fun κ => 2 ^ (Nat.sqrt κ + 4)) (fun _ => 2) A)) adversary κ))
          (ProbComp.eval (prfIdealGame id id adversary κ)) ≤
        ∑ depth ∈ Finset.range κ, ∑ split ∈ Finset.range 1,
          Game.advantage
            (distinguishingGame
              ((lwrPRGOutputDist id (fun κ => 2 ^ (Nat.sqrt κ + 4)) (fun _ => 2) A κ).map
                fun v => encList encNat (List.ofFn fun i => (v i).val))
              (lwrGGMSpliceDistinguisher id (fun κ => 2 ^ (Nat.sqrt κ + 4)) (fun _ => 2) A
                adversary depth split 1 κ))
            (distinguishingGame
              ((PMF.uniformOfFintype (Fin (id κ) → ZMod (2 ^ 2))).map
                fun v => encList encNat (List.ofFn fun i => (v i).val))
              (lwrGGMSpliceDistinguisher id (fun κ => 2 ^ (Nat.sqrt κ + 4)) (fun _ => 2) A
                adversary depth split 1 κ)) ∧
      IsPPT encBool
        (lwrGGMDistinguisher id (fun κ => 2 ^ (Nat.sqrt κ + 4)) (fun _ => 2) A
          adversary (fun _ => 1)) ∧
      IsPPT encBool
        (lwrGGMSpliceDistinguisher id (fun κ => 2 ^ (Nat.sqrt κ + 4)) (fun _ => 2) A
          adversary 0 0 1) := by
  have : ∀ κ, NeZero (2 ^ (Nat.sqrt κ + 4)) := fun κ => ⟨by positivity⟩
  obtain ⟨hmwp, hq, hwp, _, _, _, _⟩ := lwr_ggm_params_satisfiable
  exact ⟨lwrGGM_advantage_eq A κ (hmwp κ) adversary (fun _ => 1) hqueries,
    lwrGGM_advantage_le_doubleHybrid A κ (hmwp κ) adversary 1 hqueries,
    isPPT_lwrGGMDistinguisher A hq hwp hA hadversary (ComputableInPolyTime.const 1),
    isPPT_lwrGGMSpliceDistinguisher A hq hwp hA hadversary 0 0 1⟩

-- Concrete ROM-PRF advantage bound on the non-LLL-broken, growing-noise schedule
-- `d κ = (κ + 1) ^ 2`, `q κ = 2 ^ (κ + 4)`, `p = 4`, `B κ = κ + 1`:
example
    (secretLaw : (κ : ℕ) → PMF (Fin ((κ + 1) ^ 2) → ZMod (2 ^ (κ + 4))))
    {κ qQueries : ℕ} (errorLaw : PMF (Fin qQueries → Fin 1 → ZMod (2 ^ (κ + 4))))
    (hB : ∀ e ∈ errorLaw.support, ModuleSIS.inInfNormBound (κ + 1) e)
    {A : LWRRomAdversary} (hA : (A κ []).IsQueryBounded qQueries) :
    Game.advantage
        (lwrRomWordRealGame (fun κ => (κ + 1) ^ 2) (fun κ => 2 ^ (κ + 4)) (fun _ => 4)
          (fun κ => κ + 1) secretLaw A κ)
        (lwrRomWordIdealGame (fun κ => (κ + 1) ^ 2) (fun κ => 2 ^ (κ + 4)) (fun _ => 4)
          (fun κ => κ + 1) A κ) ≤
      ModuleLWE.advantage ((secretLaw κ).map fun s j _ => s j) errorLaw
          (ModuleLWR.roundedDistinguisher 4
            (lwrRomWordDistinguisher (fun _ => qQueries) (fun κ => (κ + 1) ^ 2)
              (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1) A κ)) +
        ModuleLWE.advantage ((secretLaw κ).map fun s j _ => s j) errorLaw
          (ModuleLWR.borderDistinguisher 4 (κ + 1)) +
        ModuleLWR.roundingSlack qQueries 1 (2 ^ (κ + 4)) 4 (κ + 1) := by
  have : ∀ κ, NeZero (2 ^ (κ + 4)) := fun κ => ⟨by positivity⟩
  have hpq : 4 ≤ 2 ^ (κ + 4) := by
    have : 2 ^ 4 ≤ 2 ^ (κ + 4) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact lwrRomWordPRF_advantage_le_moduleLWE (fun _ => qQueries) (fun κ => (κ + 1) ^ 2)
    (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1) (fun κ => κ + 1) secretLaw κ errorLaw hpq
    hB A hA

example :
    haveI : ∀ κ, NeZero (2 ^ (κ + 4)) := fun κ => ⟨by positivity⟩
    ¬ Game.IndistinguishableWithin
      (lwrRomWordRealGame (fun _ => 0) (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1)
        fun _ => PMF.uniformOfFintype _)
      (lwrRomWordIdealGame (fun _ => 0) (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1))
      (fun κ (_ : Unit) A => (A κ []).IsQueryBounded 1)
      (fun _ _ => 1 / 2) := by
  have : ∀ κ, NeZero (2 ^ (κ + 4)) := fun κ => ⟨by positivity⟩
  exact not_lwrRomWordPRF_indistinguishableWithin_of_zeroSample (fun _ => 0)
    (fun κ => 2 ^ (κ + 4)) (fun _ => 4) (fun κ => κ + 1) _ (κ := 0) (r := ())
    (isQueryBounded_lwrRomFirstZeroDistinguisher (fun κ => κ + 1) 0 [])
    (Or.inl rfl) (lt_tsub_iff_left.mpr (by norm_num))

example :
    ¬ Game.Indistinguishable
      (lwrRomWordRealGame (fun _ => 0) (fun _ => 2) (fun _ => 2) (fun κ => κ + 1)
        fun _ => PMF.uniformOfFintype _)
      (lwrRomWordIdealGame (fun _ => 0) (fun _ => 2) (fun _ => 2) (fun κ => κ + 1))
      (IsOraclePPT encBool) := by
  obtain ⟨hinLen, _, _⟩ := lwr_romPRF_params_satisfiable
  exact not_lwrRomWordPRF_of_zeroSample (fun _ => 0) (fun _ => 2) (fun _ => 2) (fun κ => κ + 1)
    _ hinLen (Filter.Frequently.of_forall fun _ => ⟨le_rfl, Or.inl rfl⟩)

-- Non-uniform-dimension (`m 0 = 0`, `0 < m κ` for `κ ≥ 1`) finite-control and asymptotic breaks,
-- varying-modulus (`q κ = κ + 3, wp κ = 2`) zero-matrix control refutation, and constant-`16`
-- all-ones matrix refutation:
example :
    (ModuleLWR.firstCoordZeroDistinguisher id (fun _ => 0) (fun _ => 1) (fun _ => 2)
      (fun _ => 2)).IsPPT ∧
      ¬ Game.IndistinguishableWithin
        (fun (D : ModuleLWR.Distinguisher id (fun _ => 0) (fun _ => 1) (fun _ => 2)
          (fun _ => 2)) n => ModuleLWR.realGame 2 (PMF.uniformOfFintype _) (D n))
        (fun D n => ModuleLWR.randomGame 2 (D n))
        (ModuleLWR.WithinControl id (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 2))
        (fun _ _ => 1 / 3) ∧
      ¬ DecisionModuleLWRWith id (fun _ => 0) (fun _ => 1) (fun _ => 2) (fun _ => 2)
        (fun _ => PMF.uniformOfFintype _) ∧
      ¬ Game.IndistinguishableWithin
        (fun D n => distinguishingGame
          ((lwrPRGOutputDist (fun κ => κ + 1) (fun κ => κ + 3) (fun _ => 2) (fun _ => 0) n).map
            fun v => encList encNat (List.ofFn fun i => (v i).val))
          (D n))
        (fun D n => distinguishingGame
          ((PMF.uniformOfFintype (Fin (n + 1) → ZMod (2 ^ 2))).map
            fun v => encList encNat (List.ofFn fun i => (v i).val))
          (D n))
        WithinDistinguisherControl (fun _ _ => 1 / 2) ∧
      ¬ FixedMatrixBinaryLWR id (fun _ => 16) (fun _ => 2) (fun _ _ _ => 1) := by
  refine ⟨ModuleLWR.isPPT_firstCoordZeroDistinguisher,
    ModuleLWR.not_controlWithin_of_zeroSample (m := id) (d := fun _ => 0) (n := fun _ => 1)
      (q := fun _ => 2) (p := fun _ => 2) (fun _ => PMF.uniformOfFintype _)
      (κ := 1) Nat.zero_lt_one Nat.zero_lt_one (Or.inl rfl)
      (fun _ _ => lt_tsub_iff_left.mpr (by norm_num)),
    ModuleLWR.not_decisionModuleLWRWith_of_zeroSample _
      ((Filter.eventually_atTop.mpr ⟨1, fun _ hκ =>
        ⟨hκ, Nat.zero_lt_one, le_rfl, Or.inl rfl⟩⟩).frequently),
    not_fixedMatrixBinaryLWR_controlWithin_of_zeroMatrix (fun κ => κ + 1) (fun κ => κ + 3)
      (fun _ => 2) (fun _ => 0) (κ := 0) Nat.zero_lt_one rfl
      (fun _ _ => lt_tsub_iff_left.mpr (by norm_num)),
    not_fixedMatrixBinaryLWR_allOnes (fun _ => 16)⟩

end LWRConcrete

end CslibFrontierTests.Crypto.LWR
