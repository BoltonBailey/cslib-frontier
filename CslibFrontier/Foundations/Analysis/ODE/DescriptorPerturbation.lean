/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `LinearLyapunov.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Descriptor
public import CslibFrontier.Foundations.Analysis.ODE.Hurwitz
public import CslibFrontier.Foundations.Analysis.ODE.ParameterDependentLyapunov

/-!
# Descriptor systems with constant, unknown gains

The parametric form of `CslibFrontier.Foundations.Analysis.ODE.Descriptor`: a descriptor system
`S : E ż = F z + G w + b` whose input matrix `G` has one column per unknown gain `h k`, and a
matrix `H` with one row per gain. The system `T` with gains `h` is
(`Cslib.ForMathlib.DescriptorSystem.IsPerturbation`)

  `T.E = E - G diag (h, rate channels) H`,  `T.F = F + G diag (h, other channels) H`,

so `T` is `S` with the input `w k = h k * d/dt (H z) k` in the rate channels and
`w k = h k * (H z) k` in the others. In the equations of a circuit, a resistance changes one entry
of `F` and a capacitance or an inductance changes one row of `E`, each of which has this form with
`h` the difference of two values.

Only `S` is reduced: an index-one decoupling `D` of `S` gives the state equation
`ẋ = A x + B w`, `H z = C x + D w` (`DescriptorSystem.IndexOneDecoupling.realization`), and with
the gains in place of `w` a `Cslib.ForMathlib.ParametricLoop`
(`Cslib.ForMathlib.DescriptorSystem.loop`). The solutions of `T` are those of the loop, in both
directions, for each `h` at which the algebraic loop is solvable
(`IsPerturbation.isSolutionOn_iff`). No decoupling of `T` is needed, and none is assumed to exist.
Only `T.E z` is differentiable along a solution `z` of `T`; that the differential coordinates `x`
are differentiable too, so that the rate channels make sense, follows from the solvability of the
loop.

If the loop satisfies `ParametricLoop.IsLyapunov` on a box, then at every gain vector of the box `T`
has an equilibrium, every differential state starts a solution, and every solution converges to the
equilibrium with constants that do not depend on the gains (`exists_stable_of_isLyapunov`). The
equilibrium depends on the gains; it exists because `T.F` is injective, since a vector of its kernel
would be a constant solution that does not decay.

Conversely, if `T` is stable in this sense at the gains `h`, the algebraic loop is solvable at `h`
and the closed loop is Hurwitz (`IsStableWith.exists_isHurwitz_closedLoop`). That every
differential state starts a solution is needed: without it a singular loop can restrict the states.

## Main definitions

* `Cslib.ForMathlib.DescriptorSystem.IsPerturbation`, `Cslib.ForMathlib.DescriptorSystem.loop`.
* `Cslib.ForMathlib.DescriptorSystem.IsStableWith`: stability of an equilibrium with given
  constants.

## Main results

* `Cslib.ForMathlib.DescriptorSystem.IsPerturbation.isSolutionOn_iff`: the solutions of the
  perturbed system are those of the loop.
* `Cslib.ForMathlib.DescriptorSystem.exists_stable_of_isLyapunov`: an equilibrium, a solution from
  every differential state and uniform exponential convergence, for every gain vector of the box.
* `Cslib.ForMathlib.DescriptorSystem.IsStableWith.exists_isHurwitz_closedLoop`: the converse at one
  gain vector.
-/

public section

open Set Matrix
open _root_.DescriptorSystem _root_.DescriptorSystem.IndexOneDecoupling

namespace Cslib.ForMathlib.DescriptorSystem

variable {ι m q κ ρ : Type*} [Fintype ι] [Fintype m] [Fintype q] [DecidableEq m]

/-- **`T` is `S` with the gains `h` closed around it**: `h k` multiplies the derivative of
`(H z) k` if `rate k` holds, and `(H z) k` otherwise, and enters through column `k` of `S.G`. The
constant terms are not related. -/
structure IsPerturbation (S : _root_.DescriptorSystem ι m) (H : Matrix m ι ℝ) (rate : m → Bool)
    (h : m → ℝ) (T : _root_.DescriptorSystem ι q) : Prop where
  /-- The rate channels change `E`. -/
  E : T.E = S.E - S.G * diagonal (fun k => if rate k then h k else 0) * H
  /-- The other channels change `F`. -/
  F : T.F = S.F + S.G * diagonal (fun k => if rate k then 0 else h k) * H

/-- **Stability with given constants.** The system `T` has an equilibrium `z₀` such that every value
of `Q (z 0 - z₀)` is taken by a solution with zero input on `[0, ∞)`, and every such solution
satisfies `‖z t - z₀‖ ≤ M exp (-α t) ‖z 0 - z₀‖` in the Euclidean norm. For the differential
coordinates `Q` the second part says that the equations are solvable from every differential state,
so the third is not vacuous. -/
@[expose] def IsStableWith {κ : Type*} (T : _root_.DescriptorSystem ι q) (Q : Matrix κ ι ℝ)
    (M α : ℝ) : Prop :=
  ∃ z₀, T.IsEquilibrium z₀ ∧
    (∀ x₀ : κ → ℝ, ∃ z, T.IsSolutionOn 0 z (Ici 0) ∧ Q *ᵥ (z 0 - z₀) = x₀) ∧
    ∀ z, T.IsSolutionOn 0 z (Ici 0) → ∀ t ≥ 0,
      ‖WithLp.toLp 2 (z t - z₀)‖ ≤ M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (z 0 - z₀)‖

variable [Fintype κ] [Fintype ρ] [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]
  {S : _root_.DescriptorSystem ι m} (D : S.IndexOneDecoupling κ ρ)

/-- The loop of the reduced system: the realization of the decoupling `D` for the outputs `H`, with
the kinds of the channels. -/
@[expose] def loop (H : Matrix m ι ℝ) (rate : m → Bool) : ParametricLoop κ m :=
  { D.realization H with rate }

variable {D} {H : Matrix m ι ℝ} {rate : m → Bool} {h : m → ℝ} {T : _root_.DescriptorSystem ι q}

omit [DecidableEq m] in
private theorem mulVec_reconstruct (x : κ → ℝ) (w : m → ℝ) :
    H *ᵥ D.deviation.reconstruct x w = (loop D H rate).C *ᵥ x + (loop D H rate).D *ᵥ w := by
  simp only [loop, realization, reconstruct, IndexOneDecoupling.deviation,
    _root_.DescriptorSystem.deviation, add_zero,
    sub_eq_add_neg, mulVec_add, mulVec_neg, mulVec_mulVec, neg_mulVec, Matrix.mul_assoc]

/-- The gains applied to the signals of the loop, in matrix form. -/
private theorem diagonal_mulVec_signal (x : κ → ℝ) (w : m → ℝ) :
    diagonal h *ᵥ ((loop D H rate).signal.C *ᵥ x + (loop D H rate).signal.D *ᵥ w) =
      diagonal (fun k => if rate k then h k else 0) *ᵥ ((loop D H rate).C *ᵥ
          ((loop D H rate).A *ᵥ x + (loop D H rate).B *ᵥ w)) +
        diagonal (fun k => if rate k then 0 else h k) *ᵥ
          ((loop D H rate).C *ᵥ x + (loop D H rate).D *ᵥ w) := by
  ext k
  rw [mulVec_diagonal, ParametricLoop.signal_apply, show (loop D H rate).rate k = rate k from rfl]
  simp only [Pi.add_apply, mulVec_diagonal]
  cases rate k <;> simp

/-- The outputs of the rate channels do not depend on the inputs. -/
private theorem diagonal_mulVec_D (hD : ∀ k, rate k = true → (loop D H rate).D k = 0)
    (w : m → ℝ) :
    diagonal (fun k => if rate k then h k else 0) *ᵥ ((loop D H rate).D *ᵥ w) = 0 := by
  ext k
  rw [mulVec_diagonal]
  by_cases hk : rate k = true
  · simp [mulVec, hD k hk]
  · simp [hk]

omit [Fintype q] in
/-- Along a solution of `T` without its constant term, the outputs of the rate channels are those of
the reduced system: the algebraic coordinates do not enter them. -/
private theorem IsPerturbation.diagonal_mulVec_output (hT : IsPerturbation S H rate h T)
    (hD : ∀ k, rate k = true → (loop D H rate).D k = 0) {z : ℝ → ι → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s)
    (hz : ∀ t ∈ s, HasDerivWithinAt (fun t => T.E *ᵥ z t) (T.F *ᵥ z t) s t) {t : ℝ} (ht : t ∈ s) :
    diagonal (fun k => if rate k then h k else 0) *ᵥ (H *ᵥ z t) =
      diagonal (fun k => if rate k then h k else 0) *ᵥ ((loop D H rate).C *ᵥ (D.Q₁' *ᵥ z t)) := by
  set Δ := diagonal fun k => if rate k then h k else 0
  have hC' : (loop D H rate).C = H * D.Q₁ := rfl
  have hΔD : Δ * (H * D.Q₂ * D.P₂ * S.G) = 0 := by
    refine Matrix.ext_of_mulVec_single fun k => ?_
    have := diagonal_mulVec_D (h := h) hD (Pi.single k 1)
    rw [show (loop D H rate).D = -(H * D.Q₂ * D.P₂ * S.G) from rfl, neg_mulVec, mulVec_neg,
      neg_eq_zero, mulVec_mulVec] at this
    rw [this, zero_mulVec]
  set N := Δ * (H * D.Q₂ * D.P₂) with hN
  have hNG : N * S.G = 0 := by rw [hN, Matrix.mul_assoc, hΔD]
  have hNE : N * T.E = 0 := by
    rw [hT.E, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hNG, hN]
    simp only [Matrix.mul_assoc, D.P₂_mul_E, Matrix.mul_zero, Matrix.zero_mul, sub_zero]
  have hNF : N * T.F = Δ * (H * (D.Q₂ * D.Q₂')) := by
    rw [hT.F, Matrix.mul_add, ← Matrix.mul_assoc N, ← Matrix.mul_assoc N, hNG, hN]
    simp only [Matrix.mul_assoc, D.P₂_mul_F, Matrix.zero_mul, add_zero]
  have h1 := Matrix.hasDerivWithinAt_mulVec N (hz t ht)
  simp only [mulVec_mulVec, hNE, zero_mulVec, hNF] at h1
  have h2 := (hs t ht).eq_deriv _ h1 (hasDerivWithinAt_const t s 0)
  have h3 : Δ * H = Δ * ((loop D H rate).C * D.Q₁') + Δ * (H * (D.Q₂ * D.Q₂')) := by
    rw [hC', Matrix.mul_assoc, ← Matrix.mul_add, ← Matrix.mul_add, D.Q_inv, Matrix.mul_one]
  rw [mulVec_mulVec, h3, add_mulVec, h2, add_zero, ← mulVec_mulVec, ← mulVec_mulVec]

omit [Fintype q] in
/-- **The differential coordinates are differentiable** along a solution of `T` without its constant
term: `D.Q₁' z` is a linear function of the differentiable curve `T.E z`, because the algebraic loop
is solvable. -/
private theorem IsPerturbation.exists_hasDerivWithinAt (hT : IsPerturbation S H rate h T)
    (hD : ∀ k, rate k = true → (loop D H rate).D k = 0)
    (hu : IsUnit (1 - diagonal h * (loop D H rate).signal.D)) {z : ℝ → ι → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s)
    (hz : ∀ t ∈ s, HasDerivWithinAt (fun t => T.E *ᵥ z t) (T.F *ᵥ z t) s t) :
    ∃ x' : ℝ → κ → ℝ, ∀ t ∈ s, HasDerivWithinAt (fun t => D.Q₁' *ᵥ z t) (x' t) s t := by
  set Δ := diagonal fun k => if rate k then h k else 0 with hΔ
  set C := (loop D H rate).C with hC
  -- `T.E z` is an injective linear function of the differential coordinates
  set Φ := S.E * D.Q₁ - S.G * (Δ * C) with hΦ
  have hE : ∀ t ∈ s, T.E *ᵥ z t = Φ *ᵥ (D.Q₁' *ᵥ z t) := fun t ht => by
    rw [hT.E, sub_mulVec, hΦ, sub_mulVec, Matrix.mul_assoc, ← mulVec_mulVec _ S.G,
      ← mulVec_mulVec _ Δ, hT.diagonal_mulVec_output hD hs hz ht,
      mulVec_mulVec _ (S.E * D.Q₁), ← D.E_eq_mul_Q₁_mul_Q₁', ← mulVec_mulVec _ S.G,
      ← mulVec_mulVec _ Δ]
  have hinj : LinearMap.ker Φ.mulVecLin = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun y hy => ?_
    rw [mulVecLin_apply, hΦ, sub_mulVec, sub_eq_zero, ← mulVec_mulVec _ S.G] at hy
    set v := (Δ * C) *ᵥ y with hv
    have h1 : y = (loop D H rate).B *ᵥ v := by
      have := congrArg (D.P₁ *ᵥ ·) hy
      simp only [mulVec_mulVec, ← Matrix.mul_assoc, D.E₁₁, one_mulVec] at this
      exact this
    have h2 : (D.P₂ * S.G) *ᵥ v = 0 := by
      have := congrArg (D.P₂ *ᵥ ·) hy
      simpa only [mulVec_mulVec, ← Matrix.mul_assoc, D.E₂₁, zero_mulVec] using this.symm
    have h3 : v = diagonal h *ᵥ ((loop D H rate).signal.D *ᵥ v) := by
      have := diagonal_mulVec_signal (D := D) (H := H) (rate := rate) (h := h) 0 v
      simp only [mulVec_zero, zero_add] at this
      rw [this, ← h1, show (loop D H rate).D = -(H * D.Q₂ * D.P₂ * S.G) from rfl, neg_mulVec,
        Matrix.mul_assoc _ D.P₂, ← mulVec_mulVec, h2, mulVec_zero, neg_zero, mulVec_zero, add_zero,
        ← hC, ← hΔ, mulVec_mulVec]
    have h4 : v = 0 := by
      refine Matrix.mulVec_injective_of_det_ne_zero
        ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero ?_
      rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← h3, sub_self, mulVec_zero]
    rw [h1, h4, mulVec_zero]
  obtain ⟨g, hg⟩ := Φ.mulVecLin.exists_leftInverse_of_injective hinj
  refine ⟨fun t => g (T.F *ᵥ z t), fun t ht => ?_⟩
  have hx : ∀ t ∈ s, D.Q₁' *ᵥ z t = g (T.E *ᵥ z t) := fun t ht => by
    rw [hE t ht]
    exact (LinearMap.congr_fun hg _).symm
  exact ((LinearMap.toContinuousLinearMap g).hasFDerivAt.comp_hasDerivWithinAt t
    (hz t ht)).congr_of_mem hx ht

/-- The solutions of the perturbed system with differentiable differential coordinates are those of
the loop, whether or not the algebraic loop is solvable. -/
private theorem IsPerturbation.isSolutionOn_and_iff (hT : IsPerturbation S H rate h T)
    (hD : ∀ k, rate k = true → (loop D H rate).D k = 0) {z : ℝ → ι → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) :
    (T.deviation.IsSolutionOn 0 z s ∧
        ∃ x' : ℝ → κ → ℝ, ∀ t ∈ s, HasDerivWithinAt (fun t => D.Q₁' *ᵥ z t) (x' t) s t) ↔
      ∃ w, (loop D H rate).IsSolutionOn h w (fun t => D.Q₁' *ᵥ z t) s ∧
        ∀ t ∈ s, z t = D.deviation.reconstruct (D.Q₁' *ᵥ z t) (w t) := by
  set Δ := diagonal fun k => if rate k then h k else 0 with hΔ
  set Γ := diagonal fun k => if rate k then 0 else h k with hΓ
  -- with a differentiable state, `T` is `S` with the input `Δ C x' + Γ H z`
  have key : ∀ x' : ℝ → κ → ℝ, (∀ t ∈ s, Δ *ᵥ (H *ᵥ z t) =
      Δ *ᵥ ((loop D H rate).C *ᵥ (D.Q₁' *ᵥ z t))) →
      (∀ t ∈ s, HasDerivWithinAt (fun t => D.Q₁' *ᵥ z t) (x' t) s t) →
      (T.deviation.IsSolutionOn 0 z s ↔ S.deviation.IsSolutionOn
        (fun t => Δ *ᵥ ((loop D H rate).C *ᵥ x' t) + Γ *ᵥ (H *ᵥ z t)) z s) := by
    intro x' hout hx'
    have hE : ∀ t ∈ s, T.E *ᵥ z t =
        S.E *ᵥ z t - (S.G * (Δ * (loop D H rate).C)) *ᵥ (D.Q₁' *ᵥ z t) := fun t ht => by
      rw [hT.E, sub_mulVec, Matrix.mul_assoc, ← mulVec_mulVec _ S.G, ← mulVec_mulVec _ Δ, hout t ht,
        mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    have hF : ∀ t, T.F *ᵥ z t = S.F *ᵥ z t + S.G *ᵥ (Δ *ᵥ ((loop D H rate).C *ᵥ x' t) +
        Γ *ᵥ (H *ᵥ z t)) - (S.G * (Δ * (loop D H rate).C)) *ᵥ x' t := fun t => by
      simp only [hT.F, add_mulVec, mulVec_add, mulVec_mulVec, Matrix.mul_assoc, hΓ]
      abel
    refine forall₂_congr fun t ht => ?_
    have hd := Matrix.hasDerivWithinAt_mulVec (S.G * (Δ * (loop D H rate).C)) (hx' t ht)
    simp only [_root_.DescriptorSystem.deviation, Pi.zero_apply, mulVec_zero, add_zero, hF]
    exact ⟨fun h => ((h.add hd).congr_of_mem (fun t ht => by simp [hE t ht]) ht).congr_deriv
      (by abel), fun h => (h.sub hd).congr_of_mem (fun t ht => by simp [hE t ht]) ht⟩
  have hloop : ∀ w : ℝ → m → ℝ, S.deviation.IsSolutionOn w z s ↔
      (∀ t ∈ s, z t = D.deviation.reconstruct (D.Q₁' *ᵥ z t) (w t)) ∧
        (loop D H rate).toLTISystem.IsSolutionOn w (fun t => D.Q₁' *ᵥ z t) s := fun w => by
    rw [IndexOneDecoupling.isSolutionOn_iff (D := D.deviation) hs]
    simp [LTISystem.IsSolutionOn, loop, realization, IndexOneDecoupling.c, IndexOneDecoupling.A,
      IndexOneDecoupling.B, IndexOneDecoupling.deviation, _root_.DescriptorSystem.deviation]
  constructor
  · rintro ⟨hz, x', hx'⟩
    have hout := fun t ht => hT.diagonal_mulVec_output hD hs (t := t) (z := z)
      (fun t ht => by simpa [_root_.DescriptorSystem.deviation] using hz t ht) ht
    obtain ⟨hrec, hx⟩ := (hloop _).1 ((key x' hout hx').1 hz)
    refine ⟨_, ⟨hx, fun t ht => ?_⟩, hrec⟩
    rw [diagonal_mulVec_signal, ← (hs t ht).eq_deriv _ (hx' t ht) (hx t ht), ← mulVec_reconstruct,
      ← hrec t ht]
  · rintro ⟨w, ⟨hx, hw⟩, hrec⟩
    have hH : ∀ t ∈ s, H *ᵥ z t = (loop D H rate).C *ᵥ (D.Q₁' *ᵥ z t) +
        (loop D H rate).D *ᵥ w t := fun t ht => by
      rw [← mulVec_reconstruct, ← hrec t ht]
    refine ⟨(key _ (fun t ht => ?_) hx).2 ?_, _, hx⟩
    · rw [hH t ht, mulVec_add, hΔ, diagonal_mulVec_D hD, add_zero]
    · refine fun t ht => ((hloop w).2 ⟨hrec, hx⟩ t ht).congr_deriv ?_
      have hwt : w t = Δ *ᵥ ((loop D H rate).C *ᵥ ((loop D H rate).A *ᵥ (D.Q₁' *ᵥ z t) +
          (loop D H rate).B *ᵥ w t)) + Γ *ᵥ (H *ᵥ z t) := by
        rw [hH t ht, ← diagonal_mulVec_signal]
        exact hw t ht
      dsimp only
      rw [← hwt]

/-- **The solutions of the perturbed system are those of the loop.** Let the outputs of the rate
channels not depend on the inputs, and let the algebraic loop be solvable at the gains `h`. On a
time set with unique derivatives, `z` solves `T` with zero input and without its constant term
exactly when, for some inputs `w`, the differential coordinates `D.Q₁' z` solve the loop with the
gains `h` and `z` is reconstructed from them and `w`. -/
theorem IsPerturbation.isSolutionOn_iff (hT : IsPerturbation S H rate h T)
    (hD : ∀ k, rate k = true → (loop D H rate).D k = 0)
    (hu : IsUnit (1 - diagonal h * (loop D H rate).signal.D)) {z : ℝ → ι → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) :
    T.deviation.IsSolutionOn 0 z s ↔
      ∃ w, (loop D H rate).IsSolutionOn h w (fun t => D.Q₁' *ᵥ z t) s ∧
        ∀ t ∈ s, z t = D.deviation.reconstruct (D.Q₁' *ᵥ z t) (w t) := by
  rw [← hT.isSolutionOn_and_iff hD hs, iff_self_and]
  exact fun hz => hT.exists_hasDerivWithinAt hD hu hs fun t ht => by
    simpa [_root_.DescriptorSystem.deviation] using hz t ht

/-- A solution of the closed loop, with the inputs that it determines, is a solution of `T` without
its constant term. -/
private theorem IsPerturbation.isSolutionOn_reconstruct (hT : IsPerturbation S H rate h T)
    (hD : ∀ k, rate k = true → (loop D H rate).D k = 0)
    (hu : IsUnit (1 - diagonal h * (loop D H rate).signal.D)) {x : ℝ → κ → ℝ} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s)
    (hx : ∀ t ∈ s, HasDerivWithinAt x (((loop D H rate).closedLoop h hu).A *ᵥ x t) s t) :
    T.deviation.IsSolutionOn 0 (fun t => D.deviation.reconstruct (x t)
      ((1 - diagonal h * (loop D H rate).signal.D)⁻¹ *ᵥ
        (diagonal h *ᵥ ((loop D H rate).signal.C *ᵥ x t)))) s := by
  have hQ : ∀ x w, D.Q₁' *ᵥ D.deviation.reconstruct x w = x :=
    Q₁'_mulVec_reconstruct (D := D.deviation)
  refine (hT.isSolutionOn_iff hD hu hs).2 ⟨_, ?_, fun t _ => by rw [hQ]⟩
  simpa only [hQ] using (ParametricLoop.isSolutionOn_iff hu).2 ⟨hx, fun _ _ => rfl⟩

omit [Fintype m] [DecidableEq m] [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ] in
/-- If all solutions without the constant term decay, `T.F` is injective: a vector of its kernel is
a constant solution. -/
private theorem det_F_ne_zero {M α : ℝ} (hα : 0 < α) (hdec : ∀ e, T.deviation.IsSolutionOn 0 e
      (Ici 0) → ∀ t ≥ 0, ‖WithLp.toLp 2 (e t)‖ ≤
        M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (e 0)‖) : T.F.det ≠ 0 := fun h0 => by
  obtain ⟨v, hv, hFv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have hle := nonpos_of_forall_le_exp hα (hdec (fun _ => v)
    (IsEquilibrium.isSolutionOn (S := T.deviation) (z₀ := v)
      (by simp [IsEquilibrium, _root_.DescriptorSystem.deviation, hFv]) _))
  exact hv (by simpa using hle)

/-- **Stability of the whole family.** If the reduced loop satisfies the certificate conditions on
the box `[a, b]`, there are `M` and `α > 0` such that for every `h` in the box and every perturbed
system `T` with these gains

1. `T` has an equilibrium `z₀`;
2. every differential state `x₀`, relative to `z₀`, starts a solution of `T` on `[0, ∞)`;
3. every solution on `[0, ∞)` with zero input satisfies
   `‖z t - z₀‖ ≤ M exp (-α t) ‖z 0 - z₀‖` in the Euclidean norm of all unknowns. -/
theorem exists_stable_of_isLyapunov {a b : m → ℝ} {P : Matrix κ κ ℝ} {l τ : m → ℝ}
    (hL : (loop D H rate).IsLyapunov a b P l τ)
    (hD : ∀ k, rate k = true → (loop D H rate).D k = 0) :
    ∃ M α : ℝ, 0 < α ∧ ∀ h ∈ Icc a b, ∀ T : _root_.DescriptorSystem ι q,
      IsPerturbation S H rate h T → IsStableWith T D.Q₁' M α := by
  obtain ⟨M₀, α, hα, hdec⟩ := hL.exists_norm_le_exp
  obtain ⟨K₁, hK₁, hQ₁⟩ := D.Q₁.exists_pos_forall_div_le_norm
  obtain ⟨K₂, hK₂, hQ₂⟩ := D.Q₁'.exists_pos_forall_div_le_norm
  obtain ⟨K₃, hK₃, hN⟩ := (D.Q₂ * (D.P₂ * S.G)).exists_pos_forall_div_le_norm
  set M := (K₁ + K₃ * |M₀|) * |M₀| * K₂ with hM
  -- solutions of the deviation system decay
  have key : ∀ h ∈ Icc a b, ∀ T : _root_.DescriptorSystem ι q,
      IsPerturbation S H rate h T →
      ∀ e, T.deviation.IsSolutionOn 0 e (Ici 0) → ∀ t ≥ 0,
        ‖WithLp.toLp 2 (e t)‖ ≤ M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (e 0)‖ := by
    intro h hh T hT e he t ht
    obtain ⟨w, hw, hrec⟩ := (hT.isSolutionOn_iff hD (hL.isUnit hh) (uniqueDiffOn_Ici 0)).1 he
    obtain ⟨h₁, h₂⟩ := hdec h hh w _ hw t ht
    set x := fun t => D.Q₁' *ᵥ e t
    have hx₀ : ‖WithLp.toLp 2 (x 0)‖ ≤ ‖WithLp.toLp 2 (e 0)‖ * K₂ :=
      (div_le_iff₀ hK₂).1 (hQ₂ _ _ le_rfl)
    have het : e t = D.Q₁ *ᵥ x t - (D.Q₂ * (D.P₂ * S.G)) *ᵥ w t := by
      rw [hrec t ht]
      simp [reconstruct, IndexOneDecoupling.deviation, _root_.DescriptorSystem.deviation, x]
    calc ‖WithLp.toLp 2 (e t)‖
        ≤ ‖WithLp.toLp 2 (D.Q₁ *ᵥ x t)‖ + ‖WithLp.toLp 2 ((D.Q₂ * (D.P₂ * S.G)) *ᵥ w t)‖ := by
          rw [het, WithLp.toLp_sub]
          exact norm_sub_le _ _
      _ ≤ ‖WithLp.toLp 2 (x t)‖ * K₁ + ‖WithLp.toLp 2 (w t)‖ * K₃ :=
          add_le_add ((div_le_iff₀ hK₁).1 (hQ₁ _ _ le_rfl)) ((div_le_iff₀ hK₃).1 (hN _ _ le_rfl))
      _ ≤ ‖WithLp.toLp 2 (x t)‖ * K₁ + (|M₀| * ‖WithLp.toLp 2 (x t)‖) * K₃ := by
          gcongr
          exact h₂.trans (mul_le_mul_of_nonneg_right (le_abs_self M₀) (norm_nonneg _))
      _ = (K₁ + K₃ * |M₀|) * ‖WithLp.toLp 2 (x t)‖ := by ring
      _ ≤ (K₁ + K₃ * |M₀|) *
          (|M₀| * Real.exp (-(α * t)) * (‖WithLp.toLp 2 (e 0)‖ * K₂)) := by
          refine mul_le_mul_of_nonneg_left (h₁.trans ?_) (by positivity)
          gcongr
          exact le_abs_self M₀
      _ = M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (e 0)‖ := by rw [hM]; ring
  refine ⟨M, α, hα, fun h hh T hT => ?_⟩
  have hdet := det_F_ne_zero hα (key h hh T hT)
  have hz₀ : T.IsEquilibrium (-(T.F⁻¹ *ᵥ T.b)) := by
    rw [IsEquilibrium, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      one_mulVec, neg_add_cancel]
  refine ⟨_, hz₀, fun x₀ => ?_, fun z hz t ht => ?_⟩
  · have hz := hT.isSolutionOn_reconstruct hD (hL.isUnit hh) (uniqueDiffOn_Ici 0)
      (hasDerivWithinAt_exp_smul_mulVec ((loop D H rate).closedLoop h (hL.isUnit hh)).A x₀)
    refine ⟨fun t => _ + -(T.F⁻¹ *ᵥ T.b), hz₀.isSolutionOn_iff.2
      (by simpa only [add_sub_cancel_right] using hz), ?_⟩
    simp only [add_sub_cancel_right, zero_smul, NormedSpace.exp_zero, one_mulVec]
    exact Q₁'_mulVec_reconstruct (D := D.deviation) _ _
  · exact key h hh T hT _ (hz₀.isSolutionOn_iff.1 hz) t ht

omit [Fintype m] [DecidableEq m] [Fintype κ] [Fintype ρ] [DecidableEq κ] [DecidableEq ρ] in
/-- **Integration of a solution.** If `T.F` is invertible and `e` solves `T` without its constant
term, so does `F⁻¹ E e`, and its derivative is `e`. A solution itself need not be differentiable:
only `T.E e` is. -/
private theorem isSolutionOn_inv_mulVec (hF : IsUnit T.F.det) {e : ℝ → ι → ℝ} {s : Set ℝ}
    (he : T.deviation.IsSolutionOn 0 e s) :
    T.deviation.IsSolutionOn 0 (fun t => T.F⁻¹ *ᵥ (T.E *ᵥ e t)) s ∧
      ∀ t ∈ s, HasDerivWithinAt (fun t => T.F⁻¹ *ᵥ (T.E *ᵥ e t)) (e t) s t := by
  have h1 : ∀ t ∈ s, HasDerivWithinAt (fun t => T.F⁻¹ *ᵥ (T.E *ᵥ e t)) (e t) s t := fun t ht => by
    have : HasDerivWithinAt (fun t => T.E *ᵥ e t) (T.F *ᵥ e t) s t := by
      simpa [_root_.DescriptorSystem.deviation] using he t ht
    simpa only [mulVec_mulVec _ T.F⁻¹ T.F, nonsing_inv_mul _ hF, one_mulVec] using
      Matrix.hasDerivWithinAt_mulVec T.F⁻¹ this
  refine ⟨fun t ht => (Matrix.hasDerivWithinAt_mulVec T.E (h1 t ht)).congr_deriv ?_, h1⟩
  simp only [_root_.DescriptorSystem.deviation, mulVec_mulVec _ T.F, mul_nonsing_inv _ hF,
    one_mulVec, Pi.zero_apply, mulVec_zero, add_zero]

/-- The algebraic loop is solvable if the solutions of `T` decay and start at every differential
state. -/
private theorem IsPerturbation.isUnit_of_decay (hT : IsPerturbation S H rate h T)
    (hD : ∀ k, rate k = true → (loop D H rate).D k = 0) {M α : ℝ} (hα : 0 < α)
    (hex : ∀ x₀ : κ → ℝ, ∃ e, T.deviation.IsSolutionOn 0 e (Ici 0) ∧ D.Q₁' *ᵥ e 0 = x₀)
    (hdec : ∀ e, T.deviation.IsSolutionOn 0 e (Ici 0) → ∀ t ≥ 0, ‖WithLp.toLp 2 (e t)‖ ≤
      M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (e 0)‖) :
    IsUnit (1 - diagonal h * (loop D H rate).signal.D) := by
  have hF : IsUnit T.F.det := isUnit_iff_ne_zero.2 (det_F_ne_zero hα hdec)
  -- the loop equations have a solution for every state
  have hK : ∀ x₀, ∃ w, w = diagonal h *ᵥ ((loop D H rate).signal.C *ᵥ x₀ +
      (loop D H rate).signal.D *ᵥ w) := by
    intro x₀
    by_contra hne
    obtain ⟨φ, hφ, hker⟩ := (LinearMap.range (1 - diagonal h *
      (loop D H rate).signal.D).mulVecLin).exists_le_ker_of_notMem
        (v := diagonal h *ᵥ ((loop D H rate).signal.C *ᵥ x₀))
        (by simpa only [LinearMap.mem_range, mulVecLin_apply,
          ← ParametricLoop.eq_diagonal_mulVec_iff] using hne)
    obtain ⟨e, he, hx₀⟩ := hex x₀
    set y : ℝ → ι → ℝ := fun t => T.F⁻¹ *ᵥ (T.E *ᵥ e t)
    obtain ⟨hyS, hy'⟩ := isSolutionOn_inv_mulVec hF he
    have hx' := fun t ht => Matrix.hasDerivWithinAt_mulVec D.Q₁' (hy' t ht)
    obtain ⟨w, ⟨-, hw⟩, -⟩ := (hT.isSolutionOn_and_iff hD (uniqueDiffOn_Ici 0)).1 ⟨hyS, _, hx'⟩
    have hzero : ∀ t ∈ Ici (0 : ℝ),
        φ (diagonal h *ᵥ ((loop D H rate).signal.C *ᵥ (D.Q₁' *ᵥ y t))) = 0 := fun t ht => by
      rw [← ParametricLoop.eq_diagonal_mulVec_iff.1 (hw t ht)]
      exact hker ⟨w t, rfl⟩
    have h1 := (LinearMap.toContinuousLinearMap φ).hasFDerivAt.comp_hasDerivWithinAt (0 : ℝ)
      (Matrix.hasDerivWithinAt_mulVec (diagonal h) (Matrix.hasDerivWithinAt_mulVec
        (loop D H rate).signal.C        (hx' 0 self_mem_Ici)))
    have h2 := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ h1
      ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : ℝ)).congr_of_mem hzero self_mem_Ici)
    rw [hx₀] at h2
    exact hφ h2
  -- otherwise there is a solution that does not decay
  by_contra hu
  obtain ⟨l, hl, x, w, hxw, hsol⟩ := ParametricLoop.exists_isSolutionOn_exp hu hK
  set ζ := D.deviation.reconstruct x w with hζ
  have hQζ : D.Q₁' *ᵥ ζ = x := Q₁'_mulVec_reconstruct (D := D.deviation) _ _
  have hS : T.deviation.IsSolutionOn 0 (fun t => Real.exp (l * t) • ζ) (Ici 0) := by
    refine ((hT.isSolutionOn_and_iff hD (uniqueDiffOn_Ici 0)).2 ⟨fun t => Real.exp (l * t) • w, by
      simpa only [mulVec_smul, hQζ] using hsol _, fun t _ => ?_⟩).1
    rw [mulVec_smul, hQζ, hζ]
    simp [mulVec_smul, reconstruct, IndexOneDecoupling.deviation,
      _root_.DescriptorSystem.deviation, smul_sub]
  have hζ0 : ζ = 0 := by
    have hle : ‖WithLp.toLp 2 ζ‖ ≤ 0 := nonpos_of_forall_le_exp hα fun t ht => by
      refine le_trans ?_ (hdec _ hS t ht)
      rw [WithLp.toLp_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (mul_nonneg hl ht))
    simpa using hle
  have hx0 : x = 0 := by rw [← hQζ, hζ0, mulVec_zero]
  -- `ζ = 0` leaves no signal, so `w = 0`
  obtain ⟨hx', hw⟩ := hsol (Ici 0)
  have hw0 := hw 0 self_mem_Ici
  have hB := (uniqueDiffOn_Ici (0 : ℝ) 0 self_mem_Ici).eq_deriv _ (hx' 0 self_mem_Ici)
    (by simpa [hx0] using hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : κ → ℝ))
  simp only [mul_zero, Real.exp_zero, one_smul] at hw0 hB
  rw [diagonal_mulVec_signal, hB, ← mulVec_reconstruct, ← hζ, hζ0] at hw0
  exact hxw.elim (· hx0) (· (by simpa using hw0))

/-- **A stable perturbed system has a stable reduced loop**, the converse of the pointwise statement
of `exists_stable_of_isLyapunov`: if the equilibrium of `T` is stable and every differential state
starts a solution, the algebraic loop is solvable at the gains `h` and the closed loop is
Hurwitz. -/
theorem IsStableWith.exists_isHurwitz_closedLoop {M α : ℝ} (hst : IsStableWith T D.Q₁' M α)
    (hα : 0 < α) (hT : IsPerturbation S H rate h T)
    (hD : ∀ k, rate k = true → (loop D H rate).D k = 0) :
    ∃ hu, Matrix.IsHurwitz ((loop D H rate).closedLoop h hu).A := by
  obtain ⟨z₀, hz₀, hex, hdec⟩ := hst
  have hdec' : ∀ e, T.deviation.IsSolutionOn 0 e (Ici 0) → ∀ t ≥ 0, ‖WithLp.toLp 2 (e t)‖ ≤
      M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (e 0)‖ := fun e he t ht => by
    simpa using hdec (fun t => e t + z₀)
      (hz₀.isSolutionOn_iff.2 (by simpa only [add_sub_cancel_right] using he)) t ht
  have hu := hT.isUnit_of_decay hD hα (fun x₀ => (hex x₀).elim fun z hz =>
    ⟨_, hz₀.isSolutionOn_iff.1 hz.1, hz.2⟩) hdec'
  -- a solution of the closed loop is the state of a solution of `T`, which it bounds linearly
  set R := D.Q₁ - D.Q₂ * D.P₂ * S.G * (1 - diagonal h * (loop D H rate).signal.D)⁻¹ * diagonal h *
    (loop D H rate).signal.C with hR
  obtain ⟨K₁, hK₁, hQ⟩ := D.Q₁'.exists_pos_forall_div_le_norm
  obtain ⟨K₂, hK₂, hR'⟩ := R.exists_pos_forall_div_le_norm
  refine ⟨hu, Matrix.isHurwitz_of_isExponentiallyStable ⟨|M| * K₂ * K₁, α, hα, fun x hx t ht => ?_⟩⟩
  have hsol := hT.isSolutionOn_reconstruct hD hu (uniqueDiffOn_Ici 0)
    (Matrix.isTrajectoryOn_toEuclideanCLM_iff.1 hx)
  have hrec : ∀ t, D.deviation.reconstruct (x t).ofLp ((1 - diagonal h *
      (loop D H rate).signal.D)⁻¹ *ᵥ (diagonal h *ᵥ ((loop D H rate).signal.C *ᵥ (x t).ofLp))) =
        R *ᵥ (x t).ofLp := fun t => by
    simp [hR, reconstruct, IndexOneDecoupling.deviation, _root_.DescriptorSystem.deviation,
      sub_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  have hQR : D.Q₁' *ᵥ (R *ᵥ (x t).ofLp) = (x t).ofLp := by
    rw [← hrec]
    exact Q₁'_mulVec_reconstruct (D := D.deviation) _ _
  have h1 := (div_le_iff₀ hK₁).1 (hQ (R *ᵥ (x t).ofLp) _ le_rfl)
  have h2 := (div_le_iff₀ hK₂).1 (hR' (x 0).ofLp _ le_rfl)
  have h3 := hdec' _ hsol t ht
  simp only [hrec] at h3
  rw [hQR] at h1
  calc ‖x t‖ ≤ ‖WithLp.toLp 2 (R *ᵥ (x t).ofLp)‖ * K₁ := h1
    _ ≤ |M| * Real.exp (-(α * t)) * (‖x 0‖ * K₂) * K₁ := by
      gcongr
      refine h3.trans ?_
      gcongr
      exact le_abs_self M
    _ = |M| * K₂ * K₁ * Real.exp (-(α * t)) * ‖x 0‖ := by ring

end Cslib.ForMathlib.DescriptorSystem
