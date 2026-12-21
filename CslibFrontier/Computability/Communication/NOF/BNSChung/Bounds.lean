/-
Copyright (c) 2026 Karn Seth, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NOF.BNSChung.Criterion
public import CslibFrontier.Computability.Communication.NOF.GeneralizedInnerProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.ExpectPi
import CslibFrontier.Probability.PMF.UniformBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Communication lower bounds from the sharp `(k - 1)`-cube BNS–Chung criterion

Derives public-coin and deterministic communication-complexity lower bounds from
`NOF.anchorCubeExpectationPMF` and `NOF.anchorCubeExpectation`, together with the sharper
`4 ^ (k - 1)` BNS bounds for the generalized inner product `NOF.gip` [Raz2000], [Jukna2012].

## Main results

* `Cslib.Communication.NOF.anchorCubeExpectation_sq_le_cubeExpectation`: strict refinement of
  `NOF.cubeExpectation`.
* `Cslib.Communication.NOF.discrepancy_pi_pow_pred_le`,
  `Cslib.Communication.NOF.discrepancy_uniformOfFintype_pow_pred_le`: sharp `(k - 1)`-cube
  BNS–Chung discrepancy criterion (arbitrary product measure and uniform specialization).
* `Cslib.Communication.NOF.pow_le_pow_mul_anchorCubeExpectation`,
  `Cslib.Communication.NOF.PublicCoin.pow_two_mul_le_anchorCubeExpectationPMF`,
  `Cslib.Communication.NOF.PublicCoin.pow_two_mul_le_anchorCubeExpectation`,
  `Cslib.Communication.NOF.Protocol.one_le_two_pow_mul_anchorCubeExpectationPMF`,
  `Cslib.Communication.NOF.Protocol.one_le_two_pow_mul_anchorCubeExpectation`,
  `Cslib.Communication.NOF.PublicCoin.log_bound_of_anchorCubeExpectation_le`,
  `Cslib.Communication.NOF.Protocol.log_bound_of_anchorCubeExpectation_le`: randomized and
  deterministic communication-complexity lower bounds sharpening [Raz, §3, Theorem 3.1][Raz2000].
* `Cslib.Communication.NOF.anchorCubeExpectation_gip`,
  `Cslib.Communication.NOF.discrepancy_gip_pow_pred_le`,
  `Cslib.Communication.NOF.Protocol.le_four_pow_pred_mul_of_ecomplexityFun_gip_le`,
  `Cslib.Communication.NOF.PublicCoin.lt_four_pow_pred_mul_of_ecomplexityFun_gip_le`: sharper
  `4 ^ (k - 1)` BNS lower bounds for `NOF.gip`.

## References

* [R. Raz, *The BNS–Chung criterion for multi-party communication complexity*, Computational
  Complexity 9(2), pp. 113–122][Raz2000]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Communication.NOF

open Finset Function BitString Probability
open Cslib.ForMathlib.Fintype (prod_expect)
open scoped BigOperators

universe u v

/-! ### Communication-complexity lower bounds from `anchorCubeExpectation` -/

section CommunicationBounds

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]

/-- **Strict refinement of `NOF.cubeExpectation`**: by Cauchy–Schwarz on the inner expectation
over player `i₀`'s input, `anchorCubeExpectation i₀ f ^ 2 ≤ cubeExpectation f`. -/
theorem anchorCubeExpectation_sq_le_cubeExpectation [∀ i, Nonempty (X i)] (i₀ : ι)
    (f : (∀ i, X i) → Bool) :
    anchorCubeExpectation i₀ f ^ 2 ≤ cubeExpectation f := by
  set T : Finset ι := univ.erase i₀
  have hi₀T : i₀ ∉ T := notMem_erase i₀ univ
  have hTins : insert i₀ T = univ := insert_erase (mem_univ i₀)
  let Z : (∀ i, X i) → (∀ i, X i) → ℝ := fun a b =>
    𝔼 c : X i₀, ∏ S ∈ T.powerset, signVal (f (update (S.piecewise b a) i₀ c))
  calc anchorCubeExpectation i₀ f ^ 2
      = (𝔼 a, 𝔼 b, |Z a b|) ^ 2 := rfl
    _ ≤ 𝔼 a, (𝔼 b, |Z a b|) ^ 2 := sq_expect_le_expect_sq _ _
    _ ≤ 𝔼 a, 𝔼 b, |Z a b| ^ 2 := Finset.expect_le_expect fun a _ => sq_expect_le_expect_sq _ _
    _ = 𝔼 a, 𝔼 b, Z a b ^ 2 :=
        Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => sq_abs _
    _ = 𝔼 c : X i₀, 𝔼 d : X i₀, 𝔼 a, 𝔼 b, ∏ S ∈ T.powerset,
          (signVal (f (update (S.piecewise b a) i₀ c)) *
            signVal (f (update (S.piecewise b a) i₀ d))) := by
        calc 𝔼 a, 𝔼 b, Z a b ^ 2
            = 𝔼 a, 𝔼 b, 𝔼 c : X i₀, 𝔼 d : X i₀, ∏ S ∈ T.powerset,
                (signVal (f (update (S.piecewise b a) i₀ c)) *
                  signVal (f (update (S.piecewise b a) i₀ d))) := by
              refine Finset.expect_congr rfl fun a _ => Finset.expect_congr rfl fun b _ => ?_
              dsimp only [Z]
              rw [sq, Fintype.expect_mul_expect]
              refine Finset.expect_congr rfl fun c _ => Finset.expect_congr rfl fun d _ => ?_
              rw [prod_mul_distrib]
          _ = 𝔼 a, 𝔼 c : X i₀, 𝔼 b, 𝔼 d : X i₀, ∏ S ∈ T.powerset,
                (signVal (f (update (S.piecewise b a) i₀ c)) *
                  signVal (f (update (S.piecewise b a) i₀ d))) :=
              Finset.expect_congr rfl fun a _ => Finset.expect_comm _ _ _
          _ = 𝔼 c : X i₀, 𝔼 a, 𝔼 b, 𝔼 d : X i₀, ∏ S ∈ T.powerset,
                (signVal (f (update (S.piecewise b a) i₀ c)) *
                  signVal (f (update (S.piecewise b a) i₀ d))) := Finset.expect_comm _ _ _
          _ = 𝔼 c : X i₀, 𝔼 a, 𝔼 d : X i₀, 𝔼 b, ∏ S ∈ T.powerset,
                (signVal (f (update (S.piecewise b a) i₀ c)) *
                  signVal (f (update (S.piecewise b a) i₀ d))) :=
              Finset.expect_congr rfl fun c _ =>
                Finset.expect_congr rfl fun a _ => Finset.expect_comm _ _ _
          _ = _ := Finset.expect_congr rfl fun c _ => Finset.expect_comm _ _ _
    _ = cubeExpectation f := by
        have hsum := sum_pi_cube_resample (fun i => PMF.uniformOfFintype (X i)) hi₀T
          (fun x => signVal (f x))
        simp only [PMF.pi_uniformOfFintype, Probability.PMF.sum_uniformOfFintype_toReal_mul, hTins,
          powerset_univ] at hsum
        exact hsum

/-- **The sharp `(k - 1)`-cube BNS–Chung discrepancy criterion for arbitrary product distributions**
(strictly strengthening the uniform `2 ^ k`-exponent bound of [Raz2000], §3, Theorem 3.2 and
[Jukna2012], §5.5, Theorem 5.12): for any anchor player `i₀ : ι` and any product distribution
`PMF.pi ν`, `disc_{π ν}(f) ^ (2 ^ (k - 1)) ≤ anchorCubeExpectationPMF i₀ ν f`. -/
theorem discrepancy_pi_pow_pred_le (i₀ : ι) (ν : ∀ i, PMF (X i)) (f : (∀ i, X i) → Bool) :
    discrepancy (PMF.pi ν) f ^ (2 ^ (Fintype.card ι - 1)) ≤
      anchorCubeExpectationPMF i₀ ν f := by
  obtain ⟨φ, hφ⟩ := ViewProtocol.exists_abs_sum_eq_discrepancy view (PMF.pi ν) f
  rw [discrepancy, ← hφ]
  have hsum : ∑ x with x ∈ cylinderIntersection φ, (PMF.pi ν x).toReal * signVal (f x) =
      ∑ x, (PMF.pi ν x).toReal *
        (signVal (f x) * ∏ i, if φ i (view i x) = true then (1 : ℝ) else 0) := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ cylinderIntersection φ
    · rw [ite_eq_left hx,
        prod_eq_one fun i _ => ite_eq_left (ViewProtocol.mem_viewCylinder.mp hx i), mul_one]
    · rw [ite_eq_right hx]
      obtain ⟨i, hi⟩ := not_forall.mp (ViewProtocol.mem_viewCylinder.not.mp hx)
      rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), mul_zero, mul_zero]
  rw [hsum]
  exact abs_sum_pi_mul_prod_pow_pred_le i₀ ν (fun x => signVal (f x))
    (fun i x => if φ i (view i x) = true then (1 : ℝ) else 0)
    (fun i x e => by rw [view_update_self])
    (fun i x => by split_ifs <;> simp)

/-- **The sharp `(k - 1)`-cube BNS–Chung discrepancy criterion under the uniform distribution**
(refining the uniform `2 ^ k`-exponent criterion of [Raz2000], §3, Theorem 3.2 and
[Jukna2012], §5.5, Theorem 5.12): for any anchor player `i₀ : ι`,
`disc(f) ^ (2 ^ (k - 1)) ≤ anchorCubeExpectation i₀ f`. -/
theorem discrepancy_uniformOfFintype_pow_pred_le [∀ i, Nonempty (X i)] (i₀ : ι)
    (f : (∀ i, X i) → Bool) :
    discrepancy (PMF.uniformOfFintype (∀ i, X i)) f ^ (2 ^ (Fintype.card ι - 1)) ≤
      anchorCubeExpectation i₀ f := by
  rw [← PMF.pi_uniformOfFintype, ← anchorCubeExpectationPMF_uniformOfFintype]
  exact discrepancy_pi_pow_pred_le i₀ (fun i => PMF.uniformOfFintype (X i)) f

private theorem pow_le_pow_mul_anchorCubeExpectationPMF (i₀ : ι) (ν : ∀ i, PMF (X i))
    {f : (∀ i, X i) → Bool} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A ≤ B * discrepancy (PMF.pi ν) f) :
    A ^ (2 ^ (Fintype.card ι - 1)) ≤
      B ^ (2 ^ (Fintype.card ι - 1)) * anchorCubeExpectationPMF i₀ ν f :=
  calc A ^ (2 ^ (Fintype.card ι - 1))
      ≤ (B * discrepancy (PMF.pi ν) f) ^ (2 ^ (Fintype.card ι - 1)) :=
        pow_le_pow_left₀ hA h _
    _ = B ^ (2 ^ (Fintype.card ι - 1)) *
          discrepancy (PMF.pi ν) f ^ (2 ^ (Fintype.card ι - 1)) := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (discrepancy_pi_pow_pred_le i₀ ν f) (pow_nonneg hB _)

/-- **Sharp `(k - 1)`-cube anchor bridge from uniform NOF discrepancy**: if
`A ≤ B * disc_unif(f)` (`0 ≤ A`, `0 ≤ B`), then
`A ^ (2 ^ (k - 1)) ≤ B ^ (2 ^ (k - 1)) * anchorCubeExpectation i₀ f`. -/
theorem pow_le_pow_mul_anchorCubeExpectation [∀ i, Nonempty (X i)] (i₀ : ι)
    {f : (∀ i, X i) → Bool} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : A ≤ B * discrepancy (PMF.uniformOfFintype (∀ i, X i)) f) :
    A ^ (2 ^ (Fintype.card ι - 1)) ≤
      B ^ (2 ^ (Fintype.card ι - 1)) * anchorCubeExpectation i₀ f := by
  rw [← anchorCubeExpectationPMF_uniformOfFintype]
  rw [← PMF.pi_uniformOfFintype] at h
  exact pow_le_pow_mul_anchorCubeExpectationPMF i₀ (fun i => PMF.uniformOfFintype (X i)) hA hB h

private theorem pow_le_two_pow_mul_anchorCubeExpectationPMF (i₀ : ι) (ν : ∀ i, PMF (X i))
    {f : (∀ i, X i) → Bool} {c : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (h : A ≤ 2 ^ c * discrepancy (PMF.pi ν) f) :
    A ^ (2 ^ (Fintype.card ι - 1)) ≤
      2 ^ (c * 2 ^ (Fintype.card ι - 1)) * anchorCubeExpectationPMF i₀ ν f := by
  simpa only [pow_mul] using
    pow_le_pow_mul_anchorCubeExpectationPMF i₀ ν hA (by positivity) h

/-- **Public-coin communication trade-off from `anchorCubeExpectationPMF`**: if a public-coin
protocol sends at most `c` bits and achieves worst-case error at most `1 / 2 - γ` (`γ ≥ 0`), then
`(2 γ) ^ (2 ^ (k - 1)) ≤ 2 ^ (c * 2 ^ (k - 1)) * anchorCubeExpectationPMF i₀ ν f`. -/
theorem PublicCoin.pow_two_mul_le_anchorCubeExpectationPMF (i₀ : ι) (ν : ∀ i, PMF (X i))
    {f : (∀ i, X i) → Bool} {c : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (h : PublicCoin.ecomplexityFun (1 / 2 - γ) f ≤ c) :
    (2 * γ) ^ (2 ^ (Fintype.card ι - 1)) ≤
      2 ^ (c * 2 ^ (Fintype.card ι - 1)) * anchorCubeExpectationPMF i₀ ν f :=
  pow_le_two_pow_mul_anchorCubeExpectationPMF i₀ ν (by positivity)
    (ViewProtocol.PublicCoin.two_mul_le_two_pow_mul_discrepancy h (PMF.pi ν))

/-- Uniform-distribution specialization of `PublicCoin.pow_two_mul_le_anchorCubeExpectationPMF`. -/
theorem PublicCoin.pow_two_mul_le_anchorCubeExpectation [∀ i, Nonempty (X i)] (i₀ : ι)
    {f : (∀ i, X i) → Bool} {c : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    (h : PublicCoin.ecomplexityFun (1 / 2 - γ) f ≤ c) :
    (2 * γ) ^ (2 ^ (Fintype.card ι - 1)) ≤
      2 ^ (c * 2 ^ (Fintype.card ι - 1)) * anchorCubeExpectation i₀ f := by
  rw [← anchorCubeExpectationPMF_uniformOfFintype]
  exact PublicCoin.pow_two_mul_le_anchorCubeExpectationPMF i₀
    (fun i => PMF.uniformOfFintype (X i)) hγ h

/-- **Deterministic communication trade-off from `anchorCubeExpectationPMF`**: an exact protocol
sending at most `c` bits satisfies
`1 ≤ 2 ^ (c * 2 ^ (k - 1)) * anchorCubeExpectationPMF i₀ ν f`. -/
theorem Protocol.one_le_two_pow_mul_anchorCubeExpectationPMF (i₀ : ι) (ν : ∀ i, PMF (X i))
    {f : (∀ i, X i) → Bool} {c : ℕ} (h : Protocol.ecomplexityFun f ≤ c) :
    1 ≤ 2 ^ (c * 2 ^ (Fintype.card ι - 1)) * anchorCubeExpectationPMF i₀ ν f := by
  simpa only [one_pow] using pow_le_two_pow_mul_anchorCubeExpectationPMF i₀ ν zero_le_one
    (ViewProtocol.one_le_two_pow_mul_discrepancy_of_ecomplexityFun_le h (PMF.pi ν))

/-- Uniform-distribution specialization of
`Protocol.one_le_two_pow_mul_anchorCubeExpectationPMF`. -/
theorem Protocol.one_le_two_pow_mul_anchorCubeExpectation [∀ i, Nonempty (X i)] (i₀ : ι)
    {f : (∀ i, X i) → Bool} {c : ℕ} (h : Protocol.ecomplexityFun f ≤ c) :
    1 ≤ 2 ^ (c * 2 ^ (Fintype.card ι - 1)) * anchorCubeExpectation i₀ f := by
  rw [← anchorCubeExpectationPMF_uniformOfFintype]
  exact Protocol.one_le_two_pow_mul_anchorCubeExpectationPMF i₀
    (fun i => PMF.uniformOfFintype (X i)) h

/-- **Logarithmic randomized communication lower bound from `anchorCubeExpectation`** (sharpening
[Raz2000], §3, Theorem 3.1 from `2 ^ k` to `2 ^ (k - 1)` with explicit constants under the uniform
distribution): if `anchorCubeExpectation i₀ f ≤ B` (`B > 0`), any public-coin protocol with
worst-case per-input error at most `1 / 2 - γ` (`γ > 0`) uses at least
`log (1 / B) / (log 2 * 2 ^ (k - 1)) - log (1 / (2 γ)) / log 2` bits. -/
theorem PublicCoin.log_bound_of_anchorCubeExpectation_le [∀ i, Nonempty (X i)] (i₀ : ι)
    {f : (∀ i, X i) → Bool} {c : ℕ} {γ B : ℝ} (hγ : 0 < γ) (hB : 0 < B)
    (hE : anchorCubeExpectation i₀ f ≤ B) (h : PublicCoin.ecomplexityFun (1 / 2 - γ) f ≤ c) :
    Real.log (1 / B) / (Real.log 2 * 2 ^ (Fintype.card ι - 1)) -
      Real.log (1 / (2 * γ)) / Real.log 2 ≤ c := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp := (PublicCoin.pow_two_mul_le_anchorCubeExpectation i₀ hγ.le h).trans
    (mul_le_mul_of_nonneg_left hE (by positivity))
  have hlog := Real.log_le_log (by positivity) hp
  rw [Real.log_pow, Real.log_mul (by positivity) hB.ne', Real.log_pow] at hlog
  push_cast at hlog
  have hinvB : Real.log (1 / B) = -Real.log B := by rw [one_div, Real.log_inv]
  have hinvγ : Real.log (1 / (2 * γ)) = -Real.log (2 * γ) := by rw [one_div, Real.log_inv]
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
  have hmul :
      ((c : ℝ) + Real.log (1 / (2 * γ)) / Real.log 2) *
          (Real.log 2 * (2 : ℝ) ^ (Fintype.card ι - 1)) =
        (c : ℝ) * (2 : ℝ) ^ (Fintype.card ι - 1) * Real.log 2 +
          (2 : ℝ) ^ (Fintype.card ι - 1) * Real.log (1 / (2 * γ)) := by
    rw [add_mul, ← mul_assoc (Real.log (1 / (2 * γ)) / Real.log 2) (Real.log 2),
      div_mul_cancel₀ _ hlog2.ne', mul_comm (Real.log 2), ← mul_assoc,
      mul_comm (Real.log (1 / (2 * γ)))]
  rw [hmul, hinvB, hinvγ]
  linarith

/-- **Logarithmic deterministic communication lower bound from `anchorCubeExpectation`** (sharpening
[Raz2000], §3, Theorem 3.1 and [Jukna2012], §5.5, Theorem 5.12 from `2 ^ k` to `2 ^ (k - 1)` under
the uniform distribution): if `anchorCubeExpectation i₀ f ≤ B` (`B > 0`), any exact deterministic
protocol computing `f` uses at least `log (1 / B) / (log 2 * 2 ^ (k - 1))` bits. -/
theorem Protocol.log_bound_of_anchorCubeExpectation_le [∀ i, Nonempty (X i)] (i₀ : ι)
    {f : (∀ i, X i) → Bool} {c : ℕ} {B : ℝ} (hB : 0 < B)
    (hE : anchorCubeExpectation i₀ f ≤ B) (h : Protocol.ecomplexityFun f ≤ c) :
    Real.log (1 / B) / (Real.log 2 * 2 ^ (Fintype.card ι - 1)) ≤ c := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hp := (Protocol.one_le_two_pow_mul_anchorCubeExpectation i₀ h).trans
    (mul_le_mul_of_nonneg_left hE (by positivity))
  have hlog := Real.log_le_log zero_lt_one hp
  rw [Real.log_one, Real.log_mul (by positivity) hB.ne', Real.log_pow] at hlog
  push_cast at hlog
  rw [div_le_iff₀ (by positivity), one_div, Real.log_inv]
  linarith

end CommunicationBounds

/-! ### Sharper `4 ^ (k - 1)` BNS lower bound for `NOF.gip` -/

section SharperGIP

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sharp `(k - 1)`-cube expectation of the generalized inner product**: leaving player `i₀`
un-doubled yields `(1 - 1 / 2 ^ (k - 1)) ^ n`, improving the `2 ^ k`-cube bound
`(1 - 2 / 2 ^ k) ^ n` by halving the exponent to `2 ^ (k - 1)`. -/
theorem anchorCubeExpectation_gip (i₀ : ι) (n : ℕ) :
    anchorCubeExpectation (X := fun _ : ι => BitString n) i₀ gip =
      (1 - 1 / 2 ^ (Fintype.card ι - 1)) ^ n := by
  set T : Finset ι := univ.erase i₀
  have hTcard : #T = Fintype.card ι - 1 := by
    rw [card_erase_of_mem (mem_univ i₀), card_univ]
  have hcorner (a b : ι → BitString n) (c : BitString n) :
      ∏ S ∈ T.powerset, signVal (gip (update (S.piecewise b a) i₀ c)) =
        ∏ r : Fin n, signVal (c r * ∏ i ∈ T, (b i r + a i r)) := by
    rw [← signVal_sum, ← signVal_sum]
    congr 1
    simp only [gip]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun r _ => ?_
    have hpull : ∀ S ∈ T.powerset,
        (∏ i, update (S.piecewise b a) i₀ c i r) =
          c r * ∏ i ∈ T, S.piecewise b a i r := fun S _ => by
      rw [← mul_prod_erase univ _ (mem_univ i₀), update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]
    rw [sum_congr rfl hpull, ← mul_sum, sum_powerset_prod_piecewise_apply]
  have hinner (a b : ι → BitString n) :
      (𝔼 c : BitString n, ∏ S ∈ T.powerset, signVal (gip (update (S.piecewise b a) i₀ c))) =
        ∏ r : Fin n, if (∏ i ∈ T, (b i r + a i r)) = false then (1 : ℝ) else 0 := by
    simp_rw [hcorner a b]
    rw [← prod_expect (fun (r : Fin n) (cr : Bool) =>
      signVal (cr * ∏ i ∈ T, (b i r + a i r)))]
    refine prod_congr rfl fun r _ => ?_
    rw [Fintype.expect_bool]
    cases ∏ i ∈ T, (b i r + a i r)
    · rw [show false * false = false by decide, show true * false = false by decide]; simp [signVal]
    · rw [show false * true = false by decide, show true * true = true by decide]; simp [signVal]
  have habs (a b : ι → BitString n) :
      |∏ r : Fin n, if (∏ i ∈ T, (b i r + a i r)) = false then (1 : ℝ) else 0| =
        ∏ r : Fin n, if (∏ i ∈ T, (b i r + a i r)) = false then (1 : ℝ) else 0 :=
    abs_of_nonneg (prod_nonneg fun r _ => by split_ifs <;> norm_num)
  rw [anchorCubeExpectation]
  simp only [show univ.erase i₀ = T from rfl, hinner, habs]
  have hshift (a : ι → BitString n) :
      (𝔼 b : ι → BitString n,
          ∏ r : Fin n, if (∏ i ∈ T, (b i r + a i r)) = false then (1 : ℝ) else 0) =
        𝔼 d : ι → BitString n,
          ∏ r : Fin n, if (∏ i ∈ T, d i r) = false then (1 : ℝ) else 0 :=
    Fintype.expect_equiv (Equiv.addRight a)
      (fun b => ∏ r : Fin n, if (∏ i ∈ T, (b i r + a i r)) = false then (1 : ℝ) else 0)
      (fun d => ∏ r : Fin n, if (∏ i ∈ T, d i r) = false then (1 : ℝ) else 0)
      fun _ => rfl
  simp only [hshift, Fintype.expect_const]
  rw [expect_prod_coord_eq_pow n fun v => if (∏ i ∈ T, v i) = false then (1 : ℝ) else 0]
  congr 1
  have hind (v : ι → Bool) :
      (if (∏ i ∈ T, v i) = false then (1 : ℝ) else 0) = 1 - bitVal ℝ (∏ i ∈ T, v i) := by
    cases ∏ i ∈ T, v i <;> simp
  simp_rw [hind]
  rw [Finset.expect_sub_distrib, Fintype.expect_const, expect_bitVal_prod T, hTcard,
    one_div, inv_pow, ← one_div]

/-- **Sharp `(k - 1)`-cube discrepancy bound for the generalized inner product**:
`disc(GIP) ^ (2 ^ (k - 1)) ≤ (1 - 1 / 2 ^ (k - 1)) ^ n` for every `k ≥ 1` and `n : ℕ`. -/
theorem discrepancy_gip_pow_pred_le [Nonempty ι] (n : ℕ) :
    discrepancy (PMF.uniformOfFintype (ι → BitString n)) gip ^ (2 ^ (Fintype.card ι - 1)) ≤
      (1 - 1 / 2 ^ (Fintype.card ι - 1)) ^ n := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [← anchorCubeExpectation_gip i₀ n]
  exact discrepancy_uniformOfFintype_pow_pred_le (X := fun _ : ι => BitString n) i₀ gip

private theorem le_four_pow_pred_of_pow_le {m n c : ℕ} {A t : ℝ} (hA : 0 < A)
    (hAt : A⁻¹ ≤ Real.exp t)
    (h : A ^ (2 ^ m) ≤ 2 ^ (c * 2 ^ m) * (1 - 1 / 2 ^ m) ^ n) :
    (n : ℝ) ≤ 4 ^ m * (c + t) := by
  have hsq : A ^ (2 ^ (m + 1)) ≤
      2 ^ (c * 2 ^ (m + 1)) * (1 - 2 / 2 ^ (m + 1)) ^ (2 * n) := by
    have hfrac : (1 : ℝ) / 2 ^ m = 2 / 2 ^ (m + 1) := by
      rw [pow_succ', ← div_div, div_self (by norm_num : (2 : ℝ) ≠ 0)]
    calc A ^ (2 ^ (m + 1)) = (A ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
      _ ≤ (2 ^ (c * 2 ^ m) * (1 - 1 / 2 ^ m) ^ n) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg hA.le _) h 2
      _ = 2 ^ (c * 2 ^ (m + 1)) * (1 - 2 / 2 ^ (m + 1)) ^ (2 * n) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← hfrac, mul_comm n 2, pow_succ, mul_assoc]
  have hle := two_mul_le_of_pow_le (Nat.succ_ne_zero m) hA hAt hsq
  push_cast at hle
  rw [pow_succ'] at hle
  linarith

omit [DecidableEq ι] in
/-- **Sharper deterministic BNS bound for `NOF.gip`**: a deterministic `k`-player NOF protocol
computing `GIP` on `n`-bit inputs uses at least `n / 4 ^ (k - 1)` bits (`n ≤ 4 ^ (k - 1) * c`),
improving `NOF.Protocol.two_mul_le_four_pow_mul_of_ecomplexityFun_gip_le` by a factor of `2`. -/
theorem Protocol.le_four_pow_pred_mul_of_ecomplexityFun_gip_le [Nonempty ι] {n c : ℕ}
    (h : Protocol.ecomplexityFun (gip : (ι → BitString n) → Bool) ≤ c) :
    n ≤ 4 ^ (Fintype.card ι - 1) * c := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 := Protocol.one_le_two_pow_mul_anchorCubeExpectation i₀ h
  rw [anchorCubeExpectation_gip] at h1
  have hle := le_four_pow_pred_of_pow_le zero_lt_one (by rw [inv_one, Real.exp_zero])
    (by simpa only [one_pow] using h1)
  rw [add_zero] at hle
  exact_mod_cast hle

omit [DecidableEq ι] in
/-- **Sharper randomized BNS bound for `NOF.gip`**: a public-coin `k`-player NOF protocol
computing `GIP` on `n`-bit inputs with error at most `1 / 3` satisfies `n < 4 ^ (k - 1) * (c + 2)`,
improving `NOF.PublicCoin.two_mul_lt_four_pow_mul_of_ecomplexityFun_gip_le` by a factor of `2`. -/
theorem PublicCoin.lt_four_pow_pred_mul_of_ecomplexityFun_gip_le [Nonempty ι] {n c : ℕ}
    (h : PublicCoin.ecomplexityFun (1 / 3) (gip : (ι → BitString n) → Bool) ≤ c) :
    n < 4 ^ (Fintype.card ι - 1) * (c + 2) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hp := PublicCoin.pow_two_mul_le_anchorCubeExpectation i₀ (γ := 1 / 6) (by norm_num)
    (by rwa [show (1 : ℝ) / 2 - 1 / 6 = 1 / 3 by norm_num])
  rw [anchorCubeExpectation_gip] at hp
  have h3 : (2 * (1 / 6 : ℝ))⁻¹ ≤ Real.exp (3 / 2) := by
    rw [show (2 * (1 / 6 : ℝ))⁻¹ = 3 by norm_num, show (3 / 2 : ℝ) = 3 / 4 + 3 / 4 by norm_num,
      Real.exp_add]
    nlinarith [Real.add_one_le_exp (3 / 4 : ℝ)]
  have hle := le_four_pow_pred_of_pow_le (by norm_num) h3 hp
  have hk : (0 : ℝ) < 4 ^ (Fintype.card ι - 1) := by positivity
  exact_mod_cast (by nlinarith : (n : ℝ) < 4 ^ (Fintype.card ι - 1) * (c + 2))

end SharperGIP

end Cslib.Communication.NOF
