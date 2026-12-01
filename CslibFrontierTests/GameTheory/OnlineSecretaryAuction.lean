/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Mechanism.Online.SecretaryAuction
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Adaptive limited-supply secretary auction (`Auction 3`) tests and witnesses

Checked public-surface witnesses for `Cslib.GameTheory.OnlineMechanism.SecretaryAuction`:

* **Example 16.20** ([Parkes2007], p. 426): `naiveSecretary_not_isDSIC` (`⌊6 / e⌋ = 2`).
* **Example 16.22** ([Parkes2007], p. 427): 6-agent `Auction 3` (`k = 2`) check verifying the
  concrete Transition win (agent `0` wins at period `3` for payment `2` under `ex1622Profile`),
  the concrete Accepting win (agent `3` wins at period `6` for payment `6` under
  `ex1622EarlyDepProfile`), and that a late-departure misreport `(1, 2, 6) ↦ (1, 7, 6)` cannot
  profit agent `0`, with payments matching online critical values.
* **Theorem 16.21 & Theorem 16.23 / Binomial non-vacuity**: concrete checked instantiations of
  `secretaryMechanism_isDSICNoEarlyArrival`, `expectedWelfare_floor_ge` (`N = 3`),
  `expectedRevenue_floor_ge` at `N = 6` (`auction3Cutoff 6 = 2`, strictly positive `(1 / 15) * 5`
  bound), `binomialExpectedWelfare_ge`, and `binomialExpectedRevenue_ge`.
-/

namespace CslibFrontierTests.GameTheory.OnlineSecretaryAuction

open Cslib.GameTheory.OnlineMechanism

/-- Concrete 6-agent Example 16.20 / 16.22 profile. -/
private def ex1622Profile : Fin 6 → AgentType (Fin 10) :=
  ![⟨1, 7, 6, by decide, by norm_num⟩,
    ⟨3, 7, 2, by decide, by norm_num⟩,
    ⟨4, 8, 4, by decide, by norm_num⟩,
    ⟨6, 7, 8, by decide, by norm_num⟩,
    ⟨8, 9, 1, by decide, by norm_num⟩,
    ⟨9, 9, 1, by decide, by norm_num⟩]

/-- Modified Example 16.22 profile where agent `0` departs early at `t = 2`. -/
private def ex1622EarlyDepProfile : Fin 6 → AgentType (Fin 10) :=
  Function.update ex1622Profile 0 ⟨1, 2, 6, by decide, by norm_num⟩

/-- Example 16.20 and Theorem 16.21 public-surface non-vacuity checks. -/
public theorem auction3_example1620_and_truthfulness :
    ⌊(6 : ℝ) / Real.exp 1⌋₊ = 2 ∧
    ¬ (naiveSecretaryMechanism (ι := Fin 6) (T := 10) 2).IsDSIC ∧
    (secretaryMechanism (ι := Fin 6) (T := 10) 2).IsDSICNoEarlyArrival ∧
    (secretaryPolicy (ι := Fin 6) (T := 10) 2).IsCausal ∧
    (secretaryPolicy (ι := Fin 6) (T := 10) 2).IsMonotone :=
  ⟨naiveSecretary_not_isDSIC.1, naiveSecretary_not_isDSIC.2,
    secretaryMechanism_isDSICNoEarlyArrival 2,
    secretaryPolicy_isCausal 2,
    secretaryPolicy_isMonotone 2⟩

/-- Non-vacuous instantiations of Theorem 16.23 (`expectedWelfare_floor_ge` at `N = 3` and
strictly positive `expectedRevenue_floor_ge` at `N = 6`, where `auction3Cutoff 6 = 2` yields
`((2 * 1) / (6 * 5)) * 5 = 1 / 3`) and `N = 2` instantiations of the `4`- and `8`-competitive
`Binomial(N, 1/2)` bounds (`binomialExpectedWelfare_ge`, `binomialExpectedRevenue_ge`). -/
example :
    let a3 : Fin 3 → Fin 3 := id
    let d3 : Fin 3 → Fin 3 := fun _ => 2
    let v3 : Fin 3 → ℝ := ![1, 4, 10]
    let had3 : ∀ i : Fin 3, a3 i ≤ d3 i := fun i => Fin.le_last i
    let hv3 : ∀ j : Fin 3, 0 ≤ v3 j := fun j => by fin_cases j <;> simp [v3]
    let a6 : Fin 6 → Fin 6 := id
    let d6 : Fin 6 → Fin 6 := fun _ => 5
    let v6 : Fin 6 → ℝ := ![1, 2, 3, 4, 5, 10]
    let had6 : ∀ i : Fin 6, a6 i ≤ d6 i := fun i => Fin.le_last i
    let hv6 : ∀ j : Fin 6, 0 ≤ v6 j := fun j => by fin_cases j <;> simp [v6]
    (Real.exp (-1) - 1 / 3) * 10 ≤
      expectedWelfare (auction3Cutoff 3) a3 d3 had3 v3 hv3 ∧
    (1 / 15 : ℝ) * 5 ≤
      expectedRevenue (auction3Cutoff 6) a6 d6 had6 v6 hv6 ∧
    let a2 : Fin 2 → Fin 2 := id
    let d2 : Fin 2 → Fin 2 := id
    let v2 : Fin 2 → ℝ := ![3, 8]
    let had2 : ∀ i : Fin 2, a2 i ≤ d2 i := fun _ => le_rfl
    let hv2 : ∀ j : Fin 2, 0 ≤ v2 j := fun j => by fin_cases j <;> simp [v2]
    (1 / 4 : ℝ) * 8 ≤ binomialExpectedWelfare a2 d2 had2 v2 hv2 ∧
    (1 / 8 : ℝ) * 3 ≤ binomialExpectedRevenue a2 d2 had2 v2 hv2 := by
  have hmono3 : StrictMono (![1, 4, 10] : Fin 3 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; norm_num
  have hmono6 : StrictMono (![1, 2, 3, 4, 5, 10] : Fin 6 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num
  have hmono2 : StrictMono (![3, 8] : Fin 2 → ℝ) := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using expectedWelfare_floor_ge (N := 3) (T := 3) (by decide)
      strictMono_id (fun i => Fin.le_last i) hmono3 (fun j => by fin_cases j <;> simp)
  · have hcut6 : auction3Cutoff 6 = 2 := naiveSecretary_not_isDSIC.1
    have hrev6 := expectedRevenue_floor_ge (N := 6) (T := 6) (by decide)
      strictMono_id (fun i => Fin.le_last i) hmono6 (fun j => by fin_cases j <;> simp)
    have hcoeff :
        (((auction3Cutoff 6 * (auction3Cutoff 6 - 1) : ℕ) : ℝ) / ((6 : ℝ) * ((6 - 1 : ℕ) : ℝ))) *
          (![1, 2, 3, 4, 5, 10] : Fin 6 → ℝ) ⟨6 - 2, by decide⟩ = (1 / 15 : ℝ) * 5 := by
      rw [hcut6]
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact hcoeff ▸ hrev6
  · simpa using binomialExpectedWelfare_ge (N := 2) (T := 2) (by decide)
      strictMono_id (fun _ => le_rfl) hmono2 (fun j => by fin_cases j <;> simp)
  · simpa using binomialExpectedRevenue_ge (N := 2) (T := 2) (by decide)
      strictMono_id (fun _ => le_rfl) hmono2 (fun j => by fin_cases j <;> simp)

/-- Example 16.22 ([Parkes2007], p. 427): concrete Transition outcome (`ex1622Profile` allocates to
agent `0` at period `3` for payment `2`), concrete Accepting outcome (`ex1622EarlyDepProfile`
allocates to agent `3` at period `6` for payment `6`), and late-departure truthfulness check. -/
example :
    (secretaryPolicy 2).alloc ex1622Profile 0 = some 3 ∧
    (secretaryMechanism 2).payment ex1622Profile 0 = 2 ∧
    (∀ i : Fin 6, i ≠ 0 → (secretaryPolicy 2).alloc ex1622Profile i = none ∧
      (secretaryMechanism 2).payment ex1622Profile i = 0) ∧
    (secretaryPolicy 2).alloc ex1622EarlyDepProfile 3 = some 6 ∧
    (secretaryMechanism 2).payment ex1622EarlyDepProfile 3 = 6 ∧
    (∀ i : Fin 6, i ≠ 3 → (secretaryPolicy 2).alloc ex1622EarlyDepProfile i = none ∧
      (secretaryMechanism 2).payment ex1622EarlyDepProfile i = 0) ∧
    (secretaryMechanism 2).utility 0 (ex1622EarlyDepProfile 0) ex1622Profile ≤
      (secretaryMechanism 2).utility 0 (ex1622EarlyDepProfile 0) ex1622EarlyDepProfile ∧
    0 ≤ (secretaryMechanism 2).utility 0 (ex1622Profile 0) ex1622Profile ∧
    (secretaryMechanism 2).payment ex1622Profile 0 =
      (secretaryPolicy 2).criticalPayment ex1622Profile 0 := by
  have htrans := secretaryMechanism_transition_outcome (k := 2) (by decide)
    (θ := ex1622Profile) (τ := 3) (wStar := 0) (q := 2)
    (by decide)
    (by decide)
    (by decide)
    (fun j hj hne => by fin_cases j <;> simp_all [ex1622Profile]; norm_num)
    (by decide)
    (by norm_num)
    (fun j hj hne => by fin_cases j <;> simp_all [ex1622Profile])
    (Or.inl ⟨1, by decide, by decide, rfl⟩)
  have hacc := secretaryMechanism_accepting_outcome (k := 2) (by decide)
    (θ := ex1622EarlyDepProfile) (τ := 3) (wStar := 0) (w := 3)
    (by decide)
    (by decide)
    (by decide)
    (fun j hj hne => by
      fin_cases j <;> simp_all [ex1622EarlyDepProfile, ex1622Profile]; norm_num)
    (by decide)
    (by decide)
    (by norm_num [ex1622EarlyDepProfile, ex1622Profile])
    (fun j hja hjv hne => by
      fin_cases j <;> simp_all [ex1622EarlyDepProfile, ex1622Profile]; norm_num at hjv)
  have hupd :
      Function.update ex1622Profile 0 (ex1622EarlyDepProfile 0) = ex1622EarlyDepProfile := by
    ext j; fin_cases j <;> rfl
  refine ⟨htrans.1, htrans.2.1, htrans.2.2, hacc.1, hacc.2.1, hacc.2.2, ?_,
    secretaryMechanism_isIR 2 0 ex1622Profile,
    secretaryMechanism_payment_eq_criticalPayment 2 ex1622Profile 0⟩
  have h := secretaryMechanism_isDSICNoEarlyArrival (ι := Fin 6) (T := 10) 2 0 ex1622Profile
    (ex1622EarlyDepProfile 0)
    (by simp [AgentType.NoEarlyArrival, ex1622Profile, ex1622EarlyDepProfile])
  rwa [hupd] at h

end CslibFrontierTests.GameTheory.OnlineSecretaryAuction
