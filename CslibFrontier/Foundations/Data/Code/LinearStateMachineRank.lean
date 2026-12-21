/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TrellisLinear
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import CslibFrontier.Foundations.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.LaurentSeries
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange

/-!
# Rank criteria for linear state machines

The two response matrices, over formal power series and over rational functions,
agree in the Laurent series field. An original finite-state argument converts any nonzero
input with zero output into two different finite paths with the same endpoints
and labels, by delaying the input between repeated states.

## Main results

* `LinearStateMachine.lossless_iff_rank` characterizes losslessness of the tagged encoder
  by full row rank over rational functions. The power series version is
  `LinearStateMachine.lossless_iff_linearIndependent`.
* `LinearStateMachine.deterministic_iff_rank` tests the constant term over the base field.

## References

* [Roth2006], §14.1.2, p. 456, §14.4, Proposition 14.3, p. 476 and Theorem 14.7(i)–(ii),
  p. 500.
-/

public section

open Matrix PowerSeries
open scoped RatFunc LaurentSeries

namespace Cslib.Code.LinearStateMachine

variable {F : Type*} {k n m : ℕ} (G : LinearStateMachine F k n m)

section

variable [Semiring F]

/-- Outgoing edges at each state have distinct labels. -/
@[expose] def Deterministic : Prop :=
  ∀ s : Fin m → F, Function.Injective (G.encoder.label s)

end

variable [Field F]

/-- The response matrix of (14.22) over the rational function field. -/
@[expose] noncomputable def rationalResponse : Matrix (Fin k) (Fin n) (RatFunc F) :=
  (RatFunc.X : RatFunc F) • G.B.map RatFunc.C *
    (1 - (RatFunc.X : RatFunc F) • G.P.map RatFunc.C)⁻¹ * G.Q.map RatFunc.C + G.D.map RatFunc.C

private theorem response_agree :
    G.response.map (algebraMap (PowerSeries F) (LaurentSeries F)) =
      G.rationalResponse.map (algebraMap (RatFunc F) (LaurentSeries F)) := by
  let f := algebraMap (PowerSeries F) (LaurentSeries F)
  let g := algebraMap (RatFunc F) (LaurentSeries F)
  have hC : f ∘ C = g ∘ RatFunc.C := by
    funext a
    simpa only [Polynomial.coe_C, RatFunc.coePolynomial_eq_algebraMap, RatFunc.algebraMap_C] using!
      RatFunc.coe_coe (Polynomial.C a)
  have hX : f X = g RatFunc.X := PowerSeries.coe_X.trans RatFunc.coe_X.symm
  have he {i j : ℕ} (A : Matrix (Fin i) (Fin j) F) :
      ((X : PowerSeries F) • A.map C).map f =
        ((RatFunc.X : RatFunc F) • A.map RatFunc.C).map g := by
    ext a b
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, hX]
    rw [show f (C (A a b)) = g (RatFunc.C (A a b)) from congrFun hC _]
  have hp : (1 - (X : PowerSeries F) • G.P.map C).map f =
      (1 - (RatFunc.X : RatFunc F) • G.P.map RatFunc.C).map g := by
    rw [Matrix.map_sub _ (map_sub f), Matrix.map_sub _ (map_sub g),
      Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_one _ (map_zero g) (map_one g), he]
  have hinv : (1 - (X : PowerSeries F) • G.P.map C)⁻¹.map f =
      (1 - (RatFunc.X : RatFunc F) • G.P.map RatFunc.C)⁻¹.map g := by
    rw [ForMathlib.Matrix.map_nonsing_inv, ← hp]
    refine (inv_eq_right_inv ?_).symm
    rw [← Matrix.map_mul, mul_nonsing_inv _ G.isUnit_det,
      Matrix.map_one _ (map_zero f) (map_one f)]
  change G.response.map f = G.rationalResponse.map g
  rw [response, rationalResponse, Matrix.map_add _ (map_add f), Matrix.map_add _ (map_add g)]
  simp only [Matrix.map_mul, hinv, he,
    Matrix.map_map, hC]

private theorem rank_iff {K : Type*} [Field K] (A : Matrix (Fin k) (Fin n) K) :
    LinearIndependent K A.row ↔ A.rank = k := by
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, finrank_span_range_row,
    Fintype.card_fin, eq_comm]

/-- [Roth2006], Theorem 14.7(ii), p. 500. The constant coefficient of the response
has full row rank exactly for deterministic machines. Neither irreducibility nor
a polynomial response is needed. -/
theorem deterministic_iff_rank :
    G.Deterministic ↔ (G.response.map constantCoeff).rank = k := by
  have hd : G.response.map constantCoeff = G.D := by
    rw [response, Matrix.map_add _ (map_add constantCoeff), Matrix.map_mul, Matrix.map_mul]
    have h : ((X : PowerSeries F) • G.B.map C).map constantCoeff = 0 := by
      ext
      simp
    rw [h, Matrix.zero_mul, Matrix.zero_mul, zero_add]
    ext
    simp
  rw [hd, ← rank_iff, ← vecMul_injective_iff]
  exact ⟨fun h _ _ e => h 0 (congrArg (0 ᵥ* G.Q + ·) e), fun h _ _ _ e => h (add_left_cancel e)⟩

private theorem zero_of_delay [Finite F] (h : G.encoder.Lossless) {u : ℕ → Fin k → F}
    (hz : ∀ t, G.output 0 u t = 0) (t : ℕ) : u t = 0 := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun i : ℕ => G.state 0 u (i + t + 1))
    obtain ⟨a, b, hab, hab', he⟩ : ∃ a b : ℕ, t < a ∧ a < b ∧ G.state 0 u a = G.state 0 u b := by
      rcases hne.lt_or_gt with hij | hij
      · exact ⟨_, _, by omega, by omega, he⟩
      · exact ⟨_, _, by omega, by omega, he.symm⟩
    let d := b - a
    let v := fun i => if i < d then 0 else u (i - d)
    have hs (i : ℕ) : G.state 0 v i = G.state 0 u (i - d) := by
      induction i with
      | zero => simp [state]
      | succ i hi =>
        rw [state, hi]
        by_cases hi' : i < d
        · simp [v, hi', show i - d = 0 by omega, show i + 1 - d = 0 by omega, state]
        · rw [show i + 1 - d = i - d + 1 by omega, state, show v i = u (i - d) from
            ite_eq_right hi']
    have hw (i : ℕ) : G.output 0 v i = 0 := by
      rw [output, hs]
      by_cases hi : i < d
      · simp [v, hi, show i - d = 0 by omega, state]
      rw [show v i = u (i - d) from ite_eq_right hi]
      exact hz _
    have e := G.encoder_lossless_iff.mp h 0 v u b (by rw [hs, show b - d = a by omega, he])
      (fun i _ => (hw i).trans (hz i).symm) t (by omega)
    rw [← e]
    by_cases ht : t < d
    · exact ite_eq_left ht
    exact (ite_eq_right ht).trans (ih _ (by omega))

private theorem lossless_of_injective
    (h : Function.Injective (fun v => v ᵥ* G.response)) : G.encoder.Lossless := by
  apply G.encoder_lossless_iff.mpr
  intro s u v l hs ho t ht
  let w := fun i => if i < l then u i else v i
  have before (i : ℕ) (hi : i ≤ l) : G.state s w i = G.state s u i :=
    G.state_congr fun _ ht => ite_eq_left (ht.trans_le hi)
  have after (i : ℕ) (hi : l ≤ i) : G.state s w i = G.state s v i := by
    induction i, hi using Nat.le_induction with
    | base => exact (before l le_rfl).trans hs
    | succ i hi ih => rw [state, state, ih, show w i = v i from ite_eq_right hi.not_gt]
  have out : G.output s w = G.output s v := by
    funext i
    rcases lt_or_ge i l with hi | hi
    · rw [← ho i hi, output, output, before i hi.le, show w i = u i from ite_eq_left hi]
    rw [output, output, after i hi, show w i = v i from ite_eq_right hi.not_gt]
  have he := congrArg series out
  rw [series_output, series_output] at he
  exact (show u t = w t from (ite_eq_left ht).symm).trans
    (congrFun (series_injective (h (add_right_cancel he))) t)

/-- The rows are independent over formal power series exactly when the machine
is lossless. See [Roth2006], p. 477 for the forward implication from losslessness. -/
theorem lossless_iff_linearIndependent [Finite F] :
    G.encoder.Lossless ↔ LinearIndependent (PowerSeries F) G.response.row := by
  rw [← vecMul_injective_iff]
  refine ⟨?_, G.lossless_of_injective⟩
  intro h x y he
  obtain ⟨u, hu⟩ := series_surjective (x - y)
  have hz : series (G.output 0 u) = 0 := by
    rw [G.series_output_zero, hu, sub_vecMul]
    exact sub_eq_zero.mpr he
  have ho (t : ℕ) : G.output 0 u t = 0 := by
    funext i
    rw [← coeff_series (G.output 0 u) t i, hz]
    simp
  apply sub_eq_zero.mp
  rw [← hu]
  funext i
  apply PowerSeries.ext
  intro t
  rw [coeff_series, G.zero_of_delay h ho]
  simp

/-- [Roth2006], Proposition 14.3, p. 476 and Theorem 14.7(i), p. 500.
Losslessness of finite paths with arbitrary common start and end states is equivalent
to full row rank of the response over the rational function field. -/
theorem lossless_iff_rank [Finite F] :
    G.encoder.Lossless ↔ G.rationalResponse.rank = k := by
  rw [G.lossless_iff_linearIndependent, ← rank_iff,
    ← linearIndependent_algebraMap_comp_iff (S := LaurentSeries F) (v := G.response.row),
    ← linearIndependent_algebraMap_comp_iff (S := LaurentSeries F) (v := G.rationalResponse.row)]
  exact iff_of_eq (congrArg (fun A => LinearIndependent (LaurentSeries F) (Matrix.row A))
    G.response_agree)

-- An input delayed by one step can be recovered thanks to the terminal state,
-- although all edges out of a fixed state have the same label.
private example [Finite F] :
    let delay : LinearStateMachine F 1 1 1 := ⟨0, 1, 1, 0⟩
    delay.encoder.Lossless ∧ ¬ delay.Deterministic := by
  intro delay
  constructor
  · rw [delay.lossless_iff_rank]
    have hx : (RatFunc.X : RatFunc F) ∈ nonZeroDivisors (RatFunc F) :=
      mem_nonZeroDivisors_of_ne_zero RatFunc.X_ne_zero
    simp [delay, rationalResponse, Matrix.map_one _ (map_zero RatFunc.C) (map_one RatFunc.C),
      rank_smul_of_mem_nonZeroDivisors _ hx]
  · intro h
    have e := h 0 (show 0 ᵥ* delay.Q + (0 : Fin 1 → F) ᵥ* delay.D =
        0 ᵥ* delay.Q + (1 : Fin 1 → F) ᵥ* delay.D by simp [delay])
    exact zero_ne_one (congrFun e 0)

-- A one-state machine which erases its input admits distinct parallel edges.
private example [Finite F] :
    ¬ (LinearStateMachine.mk 0 0 0 0 : LinearStateMachine F 1 1 0).encoder.Lossless := by
  rw [lossless_iff_rank]
  simp [rationalResponse]

end Cslib.Code.LinearStateMachine
