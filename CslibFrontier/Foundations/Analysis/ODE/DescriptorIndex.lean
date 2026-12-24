/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `LinearLyapunov.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.DescriptorPerturbation

/-!
# Index at most one, and stability from every differential state

A descriptor system `T : E ż = F z + G u + b` has index at most one if its algebraic equations can
be solved for the algebraic unknowns. `DescriptorSystem.IndexOneDecoupling` is the data of such a
solution. Two notions here do without that data.

* `Cslib.ForMathlib.DescriptorSystem.HasIndexLEOne`: a vector `ζ` with `E ζ = 0` whose image `F ζ`
  lies in the range of `E` is `0`.
* `Cslib.ForMathlib.DescriptorSystem.IsStableFromEveryState`: `T` has an equilibrium, every solution
  with zero input converges to it exponentially, and every value `E ζ` is the value of `E z` at the
  start of some solution `z`. In a circuit `E z` consists of the charges and fluxes, so the last
  condition says that every initial state of the capacitors and inductors that the node potentials
  and branch currents can express starts a trajectory.

**Stability from every differential state implies index at most one**
(`IsStableFromEveryState.hasIndexLEOne`). If the index is higher, some equation constrains the
values of `E z`, so not every one of them starts a solution. The proof integrates a solution twice:
with `N = F⁻¹ E`, if `e` is a solution, so are `N e` and `N² e`, with the derivatives `e` and `N e`.
If `ζ` violates the index condition, `N² e` starts at `0` for a suitable `e`, so it vanishes, and
`ζ = N e (0)` is its derivative.

With a decoupling, the notion agrees with `IsStableWith`, which reads the differential state by the
rows `Q₁'` of the decoupling (`isStableWith_iff_isStableFromEveryState`).

## Main results

* `Cslib.ForMathlib.DescriptorSystem.hasIndexLEOne_of_decoupling`: a system with an
  `IndexOneDecoupling` has index at most one.
* `Cslib.ForMathlib.DescriptorSystem.IsStableFromEveryState.hasIndexLEOne`.
* `Cslib.ForMathlib.DescriptorSystem.isStableWith_iff_isStableFromEveryState`.
-/

public section

open Set Matrix
open _root_.DescriptorSystem _root_.DescriptorSystem.IndexOneDecoupling

namespace Cslib.ForMathlib.DescriptorSystem

variable {ι m q κ ρ : Type*} [Fintype ι] [Fintype m] [Fintype q]
  {S : _root_.DescriptorSystem ι m} {T : _root_.DescriptorSystem ι q} {M α : ℝ}

/-- **Index at most one**, for the pencil `(E, F)`: a vector of the kernel of `E` whose image under
`F` lies in the range of `E` is `0`. -/
@[expose] def HasIndexLEOne (T : _root_.DescriptorSystem ι q) : Prop :=
  ∀ ζ η, T.E *ᵥ ζ = 0 → T.F *ᵥ ζ = T.E *ᵥ η → ζ = 0

/-- **Stability from every differential state.** The system `T` has an equilibrium `z₀`; for every
`ζ` some solution `z` with zero input on `[0, ∞)` has `E (z 0) = E ζ`; and every such solution
satisfies `‖z t - z₀‖ ≤ M exp (-α t) ‖z 0 - z₀‖` in the Euclidean norm. -/
@[expose] def IsStableFromEveryState (T : _root_.DescriptorSystem ι q) (M α : ℝ) : Prop :=
  ∃ z₀, T.IsEquilibrium z₀ ∧
    (∀ ζ, ∃ z, T.IsSolutionOn 0 z (Ici 0) ∧ T.E *ᵥ z 0 = T.E *ᵥ ζ) ∧
    ∀ z, T.IsSolutionOn 0 z (Ici 0) → ∀ t ≥ 0,
      ‖WithLp.toLp 2 (z t - z₀)‖ ≤ M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (z 0 - z₀)‖

/-- A greater `M` and a lesser rate are constants too. -/
theorem IsStableFromEveryState.mono {M' α' : ℝ} (h : IsStableFromEveryState T M α) (hM : M ≤ M')
    (hα : α' ≤ α) : IsStableFromEveryState T M' α' := by
  obtain ⟨z₀, h₁, h₂, h₃⟩ := h
  exact ⟨z₀, h₁, h₂, fun z hz => le_mul_exp_mul_of_le
    (f := fun t => ‖WithLp.toLp 2 (z t - z₀)‖) (norm_nonneg _) (h₃ z hz) hM hα⟩

/-- `IsStableFromEveryState.hasIndexLEOne` for a decay with a positive rate. -/
private theorem IsStableFromEveryState.hasIndexLEOne_of_pos (h : IsStableFromEveryState T M α)
    (hα : 0 < α) : HasIndexLEOne T := by
  classical
  obtain ⟨z₀, hz₀, hex, hdec⟩ := h
  have hdec' : ∀ e, T.deviation.IsSolutionOn 0 e (Ici 0) → ∀ t ≥ 0, ‖WithLp.toLp 2 (e t)‖ ≤
      M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (e 0)‖ := fun e he t ht => by
    simpa using hdec (fun t => e t + z₀)
      (hz₀.isSolutionOn_iff.2 (by simpa only [add_sub_cancel_right] using he)) t ht
  have hF : IsUnit T.F.det := isUnit_iff_ne_zero.2 (det_F_ne_zero hα hdec')
  intro ζ η hE hFE
  obtain ⟨z, hz, h0⟩ := hex (η + z₀)
  obtain ⟨hy, -⟩ := isSolutionOn_inv_mulVec hF (hz₀.isSolutionOn_iff.1 hz)
  obtain ⟨hu, hu'⟩ := isSolutionOn_inv_mulVec hF hy
  have hy0 : T.F⁻¹ *ᵥ (T.E *ᵥ (z 0 - z₀)) = ζ := by
    rw [mulVec_sub, h0, mulVec_add, add_sub_cancel_right, ← hFE, mulVec_mulVec,
      nonsing_inv_mul _ hF, one_mulVec]
  have hzero : ∀ t ∈ Ici (0 : ℝ), T.F⁻¹ *ᵥ (T.E *ᵥ (T.F⁻¹ *ᵥ (T.E *ᵥ (z t - z₀)))) = 0 :=
    fun t ht => by
      have := hdec' _ hu t ht
      simp only [hy0, hE, mulVec_zero, WithLp.toLp_zero, norm_zero, mul_zero] at this
      simpa using this
  rw [← hy0]
  exact (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (hu' 0 self_mem_Ici)
    ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ι → ℝ)).congr_of_mem hzero self_mem_Ici)

/-- Multiplying the solutions by `exp (c t)` adds `c E` to `F`. -/
private theorem hasDerivWithinAt_exp_smul {E F : Matrix ι ι ℝ} {e : ℝ → ι → ℝ} {s : Set ℝ} {t : ℝ}
    (c : ℝ) (he : HasDerivWithinAt (fun t => E *ᵥ e t) (F *ᵥ e t) s t) :
    HasDerivWithinAt (fun t => E *ᵥ (Real.exp (c * t) • e t))
      ((F + c • E) *ᵥ (Real.exp (c * t) • e t)) s t := by
  have h1 := (((hasDerivAt_id t).const_mul c).exp.hasDerivWithinAt (s := s)).smul he
  simp only [mulVec_smul, add_mulVec, smul_mulVec]
  refine h1.congr_deriv ?_
  simp only [id_eq, mul_one, smul_add, smul_smul]

/-- **Stability from every differential state implies index at most one.** The rate `α` need not be
positive: the solutions multiplied by `exp (-l t)` solve the system with `F - l E` in place of `F`,
which has the same index. -/
theorem IsStableFromEveryState.hasIndexLEOne (h : IsStableFromEveryState T M α) :
    HasIndexLEOne T := by
  obtain ⟨z₀, hz₀, hex, hdec⟩ := h
  set l := |α| + 1
  have hS : IsStableFromEveryState { T with F := T.F - l • T.E, b := 0 } M (α + l) := by
    refine ⟨0, by simp [IsEquilibrium], fun ζ => ?_, fun e he t ht => ?_⟩
    · obtain ⟨z, hz, h0⟩ := hex (ζ + z₀)
      refine ⟨fun t => Real.exp (-l * t) • (z t - z₀), fun t ht => ?_, by
        simp [mulVec_sub, h0, mulVec_add]⟩
      have := hasDerivWithinAt_exp_smul (E := T.E) (F := T.F) (-l) (e := fun t => z t - z₀) (by
        simpa [_root_.DescriptorSystem.deviation] using hz₀.isSolutionOn_iff.1 hz t ht)
      simpa [sub_eq_add_neg] using this
    · have hs : T.deviation.IsSolutionOn 0 (fun t => Real.exp (l * t) • e t) (Ici 0) :=
        fun t ht => by
          have := hasDerivWithinAt_exp_smul (E := T.E) (F := T.F - l • T.E) l
            (by simpa using he t ht)
          simpa only [_root_.DescriptorSystem.deviation, sub_add_cancel, Pi.zero_apply, mulVec_zero,
            add_zero] using this
      have h1 := hdec (fun t => Real.exp (l * t) • e t + z₀)
        (hz₀.isSolutionOn_iff.2 (by simpa only [add_sub_cancel_right] using hs)) t ht
      simp only [add_sub_cancel_right, mul_zero, Real.exp_zero, one_smul, sub_zero,
        WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h1 ⊢
      rw [show -((α + l) * t) = -(α * t) - l * t by ring, Real.exp_sub, mul_div_assoc',
        div_mul_eq_mul_div, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact h1
  intro ζ η hE hFE
  refine hS.hasIndexLEOne_of_pos (by linarith [neg_abs_le α]) ζ η hE ?_
  simp [sub_mulVec, smul_mulVec, hE, hFE]

variable [Fintype κ] [Fintype ρ] [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]

omit [Fintype m] in
/-- A system with an index-one decoupling has index at most one. -/
theorem hasIndexLEOne_of_decoupling (D : S.IndexOneDecoupling κ ρ) : HasIndexLEOne S := by
  intro ζ η hE hF
  have h1 : D.Q₁' *ᵥ ζ = 0 := by rw [← D.P₁_mul_E, ← mulVec_mulVec, hE, mulVec_zero]
  have h2 : D.Q₂' *ᵥ ζ = 0 := by
    rw [← D.P₂_mul_F, ← mulVec_mulVec, hF, mulVec_mulVec, D.P₂_mul_E, zero_mulVec]
  rw [← one_mulVec ζ, ← D.Q_inv, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h1, h2, mulVec_zero,
    mulVec_zero, add_zero]

omit [Fintype m] in
/-- **The two notions of differential state agree.** Let `D` decouple a system `S`, and let `T.E`
have the kernel of `S.E`. Then stability of `T` with the differential state read by `D.Q₁'` is
stability from every value of `T.E`. -/
theorem isStableWith_iff_isStableFromEveryState (D : S.IndexOneDecoupling κ ρ)
    (hker : ∀ ζ, T.E *ᵥ ζ = 0 ↔ S.E *ᵥ ζ = 0) :
    IsStableWith T D.Q₁' M α ↔ IsStableFromEveryState T M α := by
  have hQ : ∀ ζ, T.E *ᵥ ζ = 0 ↔ D.Q₁' *ᵥ ζ = 0 := fun ζ => by
    rw [hker]
    constructor <;> intro h
    · rw [← D.P₁_mul_E, ← mulVec_mulVec, h, mulVec_zero]
    · rw [D.E_eq_mul_Q₁_mul_Q₁', ← mulVec_mulVec, h, mulVec_zero]
  refine exists_congr fun z₀ => and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun h ζ => ?_, fun h x₀ => ?_⟩
  · obtain ⟨z, hz, h0⟩ := h (D.Q₁' *ᵥ (ζ - z₀))
    refine ⟨z, hz, ?_⟩
    rw [← sub_eq_zero, ← mulVec_sub, hQ, ← sub_sub_sub_cancel_right _ _ z₀,
      mulVec_sub, h0, sub_self]
  · obtain ⟨z, hz, h0⟩ := h (D.Q₁ *ᵥ x₀ + z₀)
    refine ⟨z, hz, ?_⟩
    rw [← sub_eq_zero, ← mulVec_sub, hQ, ← sub_sub, sub_right_comm, mulVec_sub, mulVec_mulVec,
      D.Q₁'_Q₁, one_mulVec, sub_eq_zero] at h0
    exact h0

end Cslib.ForMathlib.DescriptorSystem
