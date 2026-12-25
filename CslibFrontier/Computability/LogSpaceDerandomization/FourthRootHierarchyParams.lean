/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyParams
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Lipschitz
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.PolynomialSwitch
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.RationalRamp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete hierarchy parameters with Lipschitz fourth roots

This module supplies an actual regular witness extending
`Cslib.LogSpaceDerandomization.HierarchyParams`. Its correction ramp is rational, its five bounded
cutoffs are polynomial switches, and all required fourth roots and complementary fourth roots are
globally Lipschitz. The strict threshold ladder is `0 < θ < θ₂ < 1/(32q)`, `0 < δ₀ < δ₁ < θ/100`,
and `0 < η < η₂ < δ₀/3`, with copy thresholds `1/(8q)` and `1/(4q)`.

The construction fixes `θ = 1/(128q)` and width `a = 1/(384q)`, giving
`θ₂ = θ + 3a = 1/(64q)` for the rational ramp. It then chooses a positive iteration count from
the factorial tail, the number of copies, and the detector ranks, in that order. Thus the
existence theorem proves the new conditions; they are not extra premises on an unspecified stage.
The underlying `HierarchyParams` can be passed directly to all existing stage theorems.

This is the fourth-moment adaptation in cslib-frontier issue #1721 of the core hierarchy
conditions in [OpenAI2026LogSpace, Sections 4.1--4.4]. The pinned preprint uses eighth roots.
The witness does not establish eighth-root regularity, every later atom/access-score margin,
the recursive estimator, or rational-machine resource bounds. When `q` is rational, the displayed
scalar functions use only rational arithmetic and min/max; selecting the iteration count and
integer ranks here is an existence argument.

## Main definitions

* `Cslib.LogSpaceDerandomization.FourthRootHierarchyParams`: reduced algebraic-stage data together
  with the strict core threshold ladder, monotone cutoffs, and fourth-root regularity.
* `Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.concrete`: concrete parameters for
  `q > 0` and `cπ > 0`, with their correction ramp, detector cutoff and row gate
  (`Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.concrete_Q`,
  `Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.concrete_ϕ`,
  `Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.concrete_ρ`,
  `Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.concrete_θ`,
  `Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.concrete_θ₂`).
* `Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.concreteParams`: those with the constants
  of the hierarchy.

## Main results

* `Cslib.LogSpaceDerandomization.FourthRootHierarchyParams.nonempty`: a concrete regular witness
  exists for `q > 0` and `cπ > 0`.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Sections 4.1--4.4 and Remark 4.6 (23 September 2026, revision `7ef5c0cc`, not peer reviewed).
-/

public section

namespace Cslib.LogSpaceDerandomization
open Matrix

open Cslib

/-- Concrete regularity requirements for the fourth-moment hierarchy, extending the existing
algebraic-stage interface. The core threshold ladder is included, but later access-score margins
are not asserted by this structure. -/
structure FourthRootHierarchyParams (q cπ Cπ Cpair Cvar : ℝ)
    extends HierarchyParams q cπ Cπ Cpair Cvar where
  /-- Upper support threshold of the row gate. -/
  η₂ : ℝ
  θ_lt_θ₂ : θ < θ₂
  θ₂_lt : θ₂ < 1 / (32 * q)
  k_pos : 0 < k
  tail_small : Real.exp (1 / θ) * (L / θ) ^ k / k.factorial ≤ 1 / (32 * q)
  copies_strict : q * ((k : ℝ) + 1) < m + 1
  τ₀_eq : τ₀ = 1 / (8 * q)
  τ₁_eq : τ₁ = 1 / (4 * q)
  δ₀_lt_δ₁ : δ₀ < δ₁
  δ₁_lt : δ₁ < θ / 100
  η_lt_η₂ : η < η₂
  η₂_lt : η₂ < δ₀ / 3
  χ_mono : Monotone χ
  ϕ_mono : Monotone ϕ
  ρ_nonneg : ∀ t, 0 ≤ ρ t
  ρ_antitone : Antitone ρ
  ρ_zero : ∀ t, η₂ ≤ t → ρ t = 0
  κ_mono : Monotone κ
  κ_one_ge : ∀ t, 1 / 2 ≤ t → κ t = 1
  Q_root : ∃ K, LipschitzWith K fun t => Q t ^ (4⁻¹ : ℝ)
  cutoff_roots : ∀ F ∈ [χ, ϕ, ρ, γ, κ],
    (∃ K, LipschitzWith K fun t => F t ^ (4⁻¹ : ℝ)) ∧
      (∃ K, LipschitzWith K fun t => (1 - F t) ^ (4⁻¹ : ℝ))

namespace FourthRootHierarchyParams

attribute [positivity_lemma] ρ_nonneg

variable {q cπ Cπ Cpair Cvar : ℝ}

/-- **The number of iterations exceeds `L / θ`**: with at most `L / θ` iterations the factorial
tail is above one. -/
theorem div_θ_lt_k (HP : FourthRootHierarchyParams q cπ Cπ Cpair Cvar) (hq : 1 ≤ 32 * q) :
    HP.L / HP.θ < HP.k := by
  by_contra! h
  have hθ := HP.θ_pos
  have hfac : (HP.k.factorial : ℝ) ≤ (HP.L / HP.θ) ^ HP.k :=
    calc (HP.k.factorial : ℝ) ≤ ((HP.k ^ HP.k : ℕ) : ℝ) := by
          exact_mod_cast Nat.factorial_le_pow HP.k
      _ = (HP.k : ℝ) ^ HP.k := Nat.cast_pow _ _
      _ ≤ (HP.L / HP.θ) ^ HP.k := pow_le_pow_left₀ (Nat.cast_nonneg _) h _
  have hone : 1 ≤ (HP.L / HP.θ) ^ HP.k / HP.k.factorial :=
    (one_le_div (by positivity)).2 hfac
  have hexp : 1 < Real.exp (1 / HP.θ) := Real.one_lt_exp_iff.2 (by positivity)
  have htail := HP.tail_small
  rw [mul_div_assoc] at htail
  have hsmall : 1 / (32 * q) ≤ 1 := (div_le_one (by linarith)).2 hq
  nlinarith

/-- A positive number of iterations with a small factorial tail. -/
private theorem exists_iterations (hq : 0 < q) : ∃ k : ℕ, 0 < k ∧
    Real.exp (128 * q) * (128 * q) ^ k / k.factorial ≤ 1 / (32 * q) := by
  obtain ⟨k, hk⟩ := exists_factorial_bound_le (1 / (128 * q)) 1
    (δ := min (1 / (32 * q)) (Real.exp (128 * q) / 2)) (by positivity)
  rw [one_div_one_div] at hk
  refine ⟨k, Nat.pos_of_ne_zero fun hzero => ?_, hk.trans (min_le_left _ _)⟩
  exact not_le_of_gt (half_lt_self (Real.exp_pos (128 * q)))
    (by simpa [hzero] using hk.trans (min_le_right _ _))

/-- **Concrete hierarchy parameters** with a rational ramp, polynomial cutoffs, the strict core
threshold ladder, and global fourth-root regularity. -/
noncomputable def concrete (hq : 0 < q) (hcπ : 0 < cπ) :
    FourthRootHierarchyParams q cπ Cπ Cpair Cvar :=
  let θ : ℝ := 1 / (128 * q)
  let a : ℝ := 1 / (384 * q)
  let θ₂ : ℝ := θ + 3 * a
  have hθ : 0 < θ := by positivity
  have ha : 0 < a := by positivity
  have hθ₂ : θ₂ = 1 / (64 * q) := by simp only [θ₂, θ, a, one_div, mul_inv]; ring
  have hθ₂small : θ₂ < 1 / (32 * q) :=
    hθ₂ ▸ one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hτ : 1 / (8 * q) < 1 / (4 * q) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hτ₁ : 1 / (4 * q) ≤ 1 / q := one_div_le_one_div_of_le hq (by linarith)
  let δ₀ : ℝ := θ / 400
  let δ₁ : ℝ := θ / 200
  let η : ℝ := δ₀ / 1000
  let η₂ : ℝ := δ₀ / 500
  have hδ₀ : 0 < δ₀ := by positivity
  have hδ : δ₀ < δ₁ := by dsimp [δ₀, δ₁]; linarith
  have hη : 0 < η := by positivity
  have hη₂ : η < η₂ := by dsimp [η, η₂]; linarith
  let k : ℕ := (exists_iterations hq).choose
  have hkpos : 0 < k := (exists_iterations hq).choose_spec.1
  have htail : Real.exp (1 / θ) * (1 / θ) ^ k / k.factorial ≤ 1 / (32 * q) := by
    rw [one_div_one_div]
    exact (exists_iterations hq).choose_spec.2
  let m : ℕ := ⌈q⌉₊ * (k + 1)
  have hcopies : q * ((k : ℝ) + 1) < (m : ℝ) + 1 := by
    push_cast [m]; nlinarith [Nat.le_ceil q, (Nat.cast_nonneg (α := ℝ) k)]
  let J : ℕ := ⌈(2 * Cπ * m * k * (k + 1)) / δ₀⌉₊ + 1
  let K : ℕ := ⌈160 * (1 + Cpair * k / η)⌉₊
  let R : ℝ := (4 * J + 40 * |Cvar|) / cπ
  have hR : 4 * (J : ℝ) + 40 * |Cvar| ≤ cπ * R := (mul_div_cancel₀ _ hcπ.ne').ge
  have hγ : (1 / 2 : ℝ) < 4 / 5 := by norm_num
  have hκ : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  { Q := rationalRamp4 θ a
    θ := θ
    θ₂ := θ₂
    L := 1
    k := k
    m := m
    τ₀ := 1 / (8 * q)
    τ₁ := 1 / (4 * q)
    χ := polynomialSwitch4 (1 / (8 * q)) (1 / (4 * q))
    δ₀ := δ₀
    δ₁ := δ₁
    ϕ := polynomialSwitch4 δ₀ δ₁
    η := η
    ρ := fun t => 1 - polynomialSwitch4 η η₂ t
    γ := fun t => 1 - polynomialSwitch4 (1 / 2) (4 / 5) t
    κ := polynomialSwitch4 (1 / 4) (1 / 2)
    J := J
    K := K
    R := R
    Q_nonneg := rationalRamp4_nonneg ha.le θ
    Q_le := rationalRamp4_le ha θ
    le_Q := le_rationalRamp4 ha θ
    Q_mono := monotone_rationalRamp4 ha θ
    Q_lipschitz := fun s t hst => by
      have h := (lipschitzWith_rationalRamp4 ha θ).dist_le_mul t s
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)] at h
      exact (le_abs_self _).trans h
    θ_pos := hθ
    L_nonneg := zero_le_one
    truncation := by
      calc θ₂ + Real.exp (1 / θ) * (1 / θ) ^ k / k.factorial ≤ θ₂ + 1 / (32 * q) := by
            linarith
        _ = (3 / 64) / q := by rw [hθ₂]; field_simp; ring
        _ ≤ (1 / 8) / q := div_le_div_of_nonneg_right (by norm_num) hq.le
        _ = 1 / (8 * q) := by ring
    χ_nonneg := polynomialSwitch4_nonneg _ _
    χ_le_one := polynomialSwitch4_le_one _ _
    χ_zero := fun _ h => polynomialSwitch4_of_le hτ h
    χ_one := fun _ h => polynomialSwitch4_of_ge hτ h
    τ₁_le := hτ₁
    copies := (div_le_div_iff₀ (by positivity) hq).mpr (by linarith)
    δ₀_pos := hδ₀
    ϕ_nonneg := polynomialSwitch4_nonneg _ _
    ϕ_le_one := polynomialSwitch4_le_one _ _
    ϕ_zero := fun _ h => polynomialSwitch4_of_le hδ h
    ϕ_one := fun _ h => polynomialSwitch4_of_ge hδ h
    η_pos := hη
    ρ_le_one := fun t => sub_le_self _ (polynomialSwitch4_nonneg _ _ t)
    ρ_one := fun t h => by rw [polynomialSwitch4_of_le hη₂ h, sub_zero]
    γ_nonneg := fun t => sub_nonneg.mpr (polynomialSwitch4_le_one _ _ t)
    γ_le_one := fun t => sub_le_self _ (polynomialSwitch4_nonneg _ _ t)
    γ_antitone := fun _ _ h => sub_le_sub_left (monotone_polynomialSwitch4 hγ.le h) 1
    γ_one := fun t h => by rw [polynomialSwitch4_of_le hγ h, sub_zero]
    γ_zero := fun t h => by rw [polynomialSwitch4_of_ge hγ h, sub_self]
    κ_nonneg := polynomialSwitch4_nonneg _ _
    κ_le_one := polynomialSwitch4_le_one _ _
    κ_zero := fun _ h => polynomialSwitch4_of_le hκ h
    κ_one := fun _ h => polynomialSwitch4_of_ge hκ h.le
    J_pos := Nat.succ_pos _
    rank := by
      linarith [(div_le_iff₀ hδ₀).mp
        ((Nat.le_ceil (2 * Cπ * m * k * (k + 1) / δ₀)).trans (Nat.cast_le.mpr (Nat.le_succ _)))]
    gate := Nat.le_ceil _
    R_rank := by linarith [abs_nonneg Cvar]
    R_var := by linarith [le_abs_self Cvar]
    η₂ := η₂
    θ_lt_θ₂ := by dsimp [θ₂]; linarith
    θ₂_lt := hθ₂small
    k_pos := hkpos
    tail_small := htail
    copies_strict := hcopies
    τ₀_eq := rfl
    τ₁_eq := rfl
    δ₀_lt_δ₁ := hδ
    δ₁_lt := by dsimp [δ₁]; linarith
    η_lt_η₂ := hη₂
    η₂_lt := by dsimp [η₂]; linarith
    χ_mono := monotone_polynomialSwitch4 hτ.le
    ϕ_mono := monotone_polynomialSwitch4 hδ.le
    ρ_nonneg := fun t => sub_nonneg.mpr (polynomialSwitch4_le_one _ _ t)
    ρ_antitone := fun _ _ h => sub_le_sub_left (monotone_polynomialSwitch4 hη₂.le h) 1
    ρ_zero := fun t h => by rw [polynomialSwitch4_of_ge hη₂ h, sub_self]
    κ_mono := monotone_polynomialSwitch4 hκ.le
    κ_one_ge := fun _ h => polynomialSwitch4_of_ge hκ h
    Q_root := ⟨_, lipschitzWith_rationalRamp4_root ha θ⟩
    cutoff_roots := by
      have hsw (a b : ℝ) := And.intro (exists_lipschitzWith_polynomialSwitch4_root a b)
        (exists_lipschitzWith_one_sub_polynomialSwitch4_root a b)
      simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        sub_sub_cancel] using ⟨hsw _ _, hsw _ _, (hsw η η₂).symm, (hsw (1 / 2) (4 / 5)).symm,
          hsw _ _⟩ }

/-- A concrete hierarchy witness exists. -/
theorem nonempty (hq : 0 < q) (hcπ : 0 < cπ) :
    Nonempty (FourthRootHierarchyParams q cπ Cπ Cpair Cvar) := ⟨concrete hq hcπ⟩

section Concrete

variable (hq : 0 < q) (hcπ : 0 < cπ)

theorem concrete_Q : (concrete (Cπ := Cπ) (Cpair := Cpair) (Cvar := Cvar) hq hcπ).Q =
    rationalRamp4 (1 / (128 * q)) (1 / (384 * q)) := by rfl

theorem concrete_ϕ : (concrete (Cπ := Cπ) (Cpair := Cpair) (Cvar := Cvar) hq hcπ).ϕ =
    polynomialSwitch4 (1 / (128 * q) / 400) (1 / (128 * q) / 200) := by rfl

theorem concrete_ρ : (concrete (Cπ := Cπ) (Cpair := Cpair) (Cvar := Cvar) hq hcπ).ρ =
    fun t => 1 - polynomialSwitch4 (1 / (128 * q) / 400 / 1000) (1 / (128 * q) / 400 / 500) t := by
  rfl

/-- The preparation threshold of the concrete parameters. -/
theorem concrete_θ : (concrete (Cπ := Cπ) (Cpair := Cpair) (Cvar := Cvar) hq hcπ).θ =
    1 / (128 * q) := by rfl

/-- The second preparation threshold of the concrete parameters. -/
theorem concrete_θ₂ : (concrete (Cπ := Cπ) (Cpair := Cpair) (Cvar := Cvar) hq hcπ).θ₂ =
    1 / (64 * q) := by
  change 1 / (128 * q) + 3 * (1 / (384 * q)) = _
  field_simp
  ring

/-- The tail scale of the concrete parameters. -/
theorem concrete_L : (concrete (Cπ := Cπ) (Cpair := Cpair) (Cvar := Cvar) hq hcπ).L = 1 := by
  rfl

/-- The copy split of the concrete parameters. -/
theorem concrete_χ : (concrete (Cπ := Cπ) (Cpair := Cpair) (Cvar := Cvar) hq hcπ).χ =
    polynomialSwitch4 (1 / (8 * q)) (1 / (4 * q)) := by rfl

/-- The terminal multiplier of the concrete parameters. -/
theorem concrete_γ : (concrete (Cπ := Cπ) (Cpair := Cpair) (Cvar := Cvar) hq hcπ).γ =
    fun t => 1 - polynomialSwitch4 (1 / 2) (4 / 5) t := by rfl

/-- The copy cutoff of the concrete parameters. -/
theorem concrete_κ : (concrete (Cπ := Cπ) (Cpair := Cpair) (Cvar := Cvar) hq hcπ).κ =
    polynomialSwitch4 (1 / 4) (1 / 2) := by rfl

end Concrete

/-- Concrete parameters with rational thresholds, for the constants of the hierarchy. -/
@[expose] noncomputable def concreteParams : FourthRootHierarchyParams 16 1 16 32 8 :=
  concrete (by norm_num) one_pos

/-- The preparation threshold of `concreteParams`. -/
theorem concreteParams_θ : concreteParams.θ = 1 / 2048 := by
  rw [concreteParams, concrete_θ]
  norm_num

end FourthRootHierarchyParams

end Cslib.LogSpaceDerandomization
