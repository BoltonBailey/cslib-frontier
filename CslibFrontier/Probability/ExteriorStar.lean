/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.FlagInsertion
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.Atom
public import CslibFrontier.Foundations.Analysis.SpecialFunctions.Softplus
public import Mathlib.LinearAlgebra.Vandermonde
import CslibFrontier.Probability.NearStar
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierDilate
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierRank
import CslibFrontier.Foundations.Analysis.Convex.RightDerivIntegral
import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierSubmodFamily

/-!
# The Vandermonde star deficit of a supplier value

For #8623 we prove a step of [OpenAI2026HamiltonianPermanent, Theorem 8.1] (Section 10.3)
for an additive supplier value `λ`. Place `N = 2b` columns at sites `y_i` with biases `|θ_i| ≤ M`,
and let `C(t)` be the `b × N` Vandermonde matrix with columns `(1, t_i, …, t_i^{b-1})`. Assume
three facts about `λ` that the paper establishes for the exterior value: the atom of each column,
that is, a single column on a line, has dimension the logistic tail `σ(θ_i - s)`; the centered
indicators of the column atoms are centered against every point of the flag completion up to `ε`
at the dyadic thresholds (Equation (10.3)); and the rooted values of a Vandermonde matrix with
distinct parameters tend to the unrooted value as the root bias tends to `−∞`. Then for
`N ≤ 2^L` some such matrix has star deficit
`Σ_i A(1, θ_i) - λ(C; y, θ) ≤ 2 M (3 + (L + 2) (√(5N) + ε N)² / (2N)) + (N + b) e^{-M}`,
where `A(1, θ) = log (1 + e^θ)`.

Integrating the right derivative on a finite interval gives the two losses in the recovery
formula (10.1). At the upper endpoint `T`, the root alone supplies the full space at price
`T b`. The excess over this price is nonnegative, so discarding it gives an upper bound for
the deficit. The low-bias limit and the integral of the logistic tail
(`Real.tendsto_intervalIntegral_sigmoid_sub`) then suffice to pass to the limit.
The random-insertion step `Cslib.SubspaceExpr.exists_vandermonde_rankLoss_le_of_tails` bounds
both losses. It works in the dimension calculus of `λ`, which
`Cslib.SubspaceExpr.AdditiveSupplierValue.dim_addImg_atom`,
`Cslib.SubspaceExpr.AdditiveSupplierValue.dim_atom` and
`Cslib.SubspaceExpr.AdditiveSupplierValue.dim_top` evaluate on column images of atoms, on atoms
and on the whole space. Its antitonicity hypothesis holds because raising all biases gains at most
the sum of the single-column gains (`Cslib.SubspaceExpr.SupplierValue.rank_sub_le_sum_single`).

## Main results

* `Cslib.SubspaceExpr.AdditiveSupplierValue.exists_vandermonde_deficit_le_of_centering` bounds
  the star deficit of one Vandermonde matrix.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Theorem 8.1 and
  Sections 10.1 and 10.3][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Set Filter Topology Module MeasureTheory
open Cslib.ForMathlib.ConvexOn (integral_sub_rightDeriv)
open scoped BigOperators

namespace Cslib.SubspaceExpr

universe u

namespace AdditiveSupplierValue

open SupplierValue

section

variable {K : Type u} [Field K] {Y : Type*} [TopologicalSpace Y] {C : SiteCone Y}
  (V : AdditiveSupplierValue.{u, 0} K C)

/-- A nonzero vector spanning a line has the rank of its label on the line `K`. -/
private theorem rank_span_singleton {E : Type u} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {v : E} (hv : v ≠ 0) (j : Y × ℝ) :
    V.rank (fun _ : Unit => K ∙ v) (fun _ => j) =
      V.rank (fun _ : Unit => (⊤ : Submodule K (Unit → K))) (fun _ => j) := by
  rw [V.rank_restrict _ _ (K ∙ v) fun _ => le_rfl]
  simp only [Submodule.comap_subtype_self]
  have h1 : finrank K (K ∙ v) = finrank K (Unit → K) := by
    rw [finrank_span_singleton hv, Module.finrank_fintype_fun_eq_card, Fintype.card_unit]
  rw [← V.rank_map (fun _ : Unit => (⊤ : Submodule K (K ∙ v))) (fun _ => j)
    (LinearEquiv.ofFinrankEq (K ∙ v) (Unit → K) h1)]
  simp [Submodule.map_top, LinearEquiv.range]

end

variable {K Y : Type} [Field K] [TopologicalSpace Y] {C : SiteCone Y}
  (V : AdditiveSupplierValue K C)
variable {N b : ℕ} (y : Fin N → Y) (θ : Fin N → ℝ)

private theorem vandRank_atom (t : Fin N → K) (s : ℝ) :
    vandRank V.toDimCalculus b (fun i s => PPExpr.atom (y i, θ i - s)) t s =
      V.rank (colSub (Matrix.rectVandermonde t 1 b).transpose) (lower (fun i => (y i, θ i)) s) := by
  rw [vandRank, V.dim_addImg_atom]
  congr 2
  ext r i
  simp [Matrix.rectVandermonde_apply, powVec]

private theorem dim_atom_eq_rank_col (hb : 0 < b) (t : Fin N → K) (i : Fin N) (s : ℝ) :
    V.toDimCalculus.dim (PPExpr.atom (y i, θ i - s)) =
      V.rank (fun _ : Unit => colSub (Matrix.rectVandermonde t 1 b).transpose i)
        (fun _ => lower (fun i => (y i, θ i)) s i) := by
  rw [dim_atom, colSub, V.rank_span_singleton]
  · rfl
  · intro h
    simpa [Matrix.rectVandermonde_apply] using congrFun h ⟨0, hb⟩

/-- The rank loss and the missing dimension of the columns are antitone in `|s|`. -/
private theorem antitoneOn_rankLoss (hb : 0 < b) (t : Fin N → K) :
    AntitoneOn (fun s => ∑ i, V.toDimCalculus.dim (PPExpr.atom (y i, θ i - s)) -
        vandRank V.toDimCalculus b (fun i s => PPExpr.atom (y i, θ i - s)) t s) (Ici 0) ∧
      AntitoneOn (fun u => (b : ℝ) -
        vandRank V.toDimCalculus b (fun i s => PPExpr.atom (y i, θ i - s)) t (-u)) (Ici 0) := by
  refine ⟨fun x _ x' _ hxx' => ?_, fun x _ x' _ hxx' => ?_⟩
  · simp only [vandRank_atom, V.dim_atom_eq_rank_col y θ hb t]
    have := V.rank_sub_le_sum_single (colSub (Matrix.rectVandermonde t 1 b).transpose)
      (lower (fun i => (y i, θ i)) x') (lower (fun i => (y i, θ i)) x)
      fun i => ⟨rfl, by simp only [lower]; linarith⟩
    rw [Finset.sum_sub_distrib] at this
    linarith
  · simp only [vandRank_atom]
    apply sub_le_sub_left
    exact V.rank_mono_bias _ _ _ fun i => ⟨rfl, by simp only [lower]; linarith⟩

/-- **The Vandermonde star deficit, given the centering estimate**: a step toward
[OpenAI2026HamiltonianPermanent, Theorem 8.1] (Section 10.3) for #8623. Assume that
the atom of each column has dimension the logistic tail (`hline`), that the centered indicators
of the column atoms are centered against the flag completion up to `ε` at the dyadic thresholds
(`hcenter`, Equation (10.3)), and that the rooted values of Vandermonde columns with distinct
parameters tend to the unrooted value at low root bias (`hrecov`). With biases `|θ_i| ≤ M`,
`N = 2b > 0` columns and `N ≤ 2^L`, some Vandermonde matrix with pairwise distinct parameters
has star deficit `Σ_i A(1, θ_i) - λ(C; y, θ)` at most
`2 M (3 + (L + 2) (√(5N) + ε N)² / (2N)) + (N + b) e^{-M}`. -/
theorem exists_vandermonde_deficit_le_of_centering [Infinite K] (hNb : N = 2 * b) (hb : 0 < b)
    {M ε : ℝ} {L : ℕ} (hNL : (N : ℝ) ≤ 2 ^ L) (hθ : ∀ i, |θ i| ≤ M)
    (hline : ∀ i s, V.toDimCalculus.dim (PPExpr.atom (y i, θ i - s)) = Real.sigmoid (θ i - s))
    (hcenter : ∀ j : ℕ, 1 ≤ j → j ≤ L → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      ∀ Q : FlagCompletion V.toDimCalculus,
        𝔼 i, (FlagCompletion.insertionSpace V.toDimCalculus).pair Q
          (Flag.centeredInd (fun i => PPExpr.atom (y i, θ i - σ * (M / 2 ^ j))) V.toDimCalculus
            (1 / 2 - σ / 2 ^ (j + 1)) i ()) ≤
          ε * dist Q (FlagCompletion.insertionSpace V.toDimCalculus).base)
    (hrecov : ∀ t : Fin N → K, Function.Injective t →
      Tendsto (V.rootVal (colSub (Matrix.rectVandermonde t 1 b).transpose) (fun i => (y i, θ i)))
        atBot (𝓝 (V.val (colSub (Matrix.rectVandermonde t 1 b).transpose) fun i => (y i, θ i)))) :
    ∃ t : Fin N → K, Function.Injective t ∧
      ∑ i, Real.softplus (θ i) -
          V.val (colSub (Matrix.rectVandermonde t 1 b).transpose) (fun i => (y i, θ i)) ≤
        2 * (M * (1 + 2 * 1 + (L + 2) * ((√(5 * (N : ℝ)) + ε * N) ^ 2 / (2 * (N : ℝ))))) +
          (N + b) * Real.exp (-M) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hθ ⟨0, by omega⟩)
  obtain ⟨t, ht, hbound⟩ := exists_vandermonde_rankLoss_le_of_tails V.toDimCalculus V.dim_top hNb
    hb hM hNL _ (V.antitoneOn_rankLoss y θ hb) hcenter
    (fun i s hs => by
      rw [hline]
      refine (Real.sigmoid_le_exp _).trans (Real.exp_le_exp.mpr ?_)
      linarith [(abs_le.mp (hθ i)).2])
    (fun i s hs => by
      rw [hline]
      refine (Real.one_sub_sigmoid_le_exp_neg _).trans (Real.exp_le_exp.mpr ?_)
      linarith [(abs_le.mp (hθ i)).1])
  refine ⟨t, ht, ?_⟩
  set A := colSub (Matrix.rectVandermonde t 1 b).transpose
  have hrec := (hrecov t ht).comp tendsto_neg_atTop_atBot
  have hbud : Tendsto (fun T => ∑ i, ∫ s in (0 : ℝ)..T, Real.sigmoid (θ i - s)) atTop
      (𝓝 (∑ i, Real.softplus (θ i))) :=
    tendsto_finsetSum _ fun i _ => Real.tendsto_intervalIntegral_sigmoid_sub (θ i)
  have hranti : Antitone fun s => V.rank A (lower (fun i => (y i, θ i)) s) :=
    fun s s' hss' => V.rank_mono_bias A _ _ fun i => ⟨rfl, by simp only [lower]; linarith⟩
  refine le_of_tendsto (hbud.sub hrec) ?_
  filter_upwards [eventually_ge_atTop (2 * M)] with T hT
  have h := hbound T hT
  simp only [hline, V.vandRank_atom] at h
  have hsumint : IntervalIntegrable (fun s => ∑ i, Real.sigmoid (θ i - s)) volume 0 T := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_comp_neg (f := fun s => (b : ℝ) -
      V.rank A (lower (fun i => (y i, θ i)) s)), neg_zero,
    intervalIntegral.integral_sub hsumint hranti.intervalIntegrable,
    intervalIntegral.integral_finsetSum
      (fun _ _ => Continuous.intervalIntegrable (by fun_prop) _ _)] at h
  have hroot : T * finrank K (Fin b → K) ≤ V.rootVal A (fun i => (y i, θ i)) T := by
    rw [rootVal, ← V.val_root T]
    refine V.val_mono _ _ _ _ iSup_const fun ℓ => ?_
    rw [labSum_sumElim]
    exact le_sup_right
  have hint := integral_sub_rightDeriv (V.convexOn_rootVal A (fun i => (y i, θ i)))
    (finrank K (Fin b → K)) (a := -T) (b := T)
  simp only [V.rank_lower, Module.finrank_fin_fun, sub_sub_cancel] at h
  rw [Module.finrank_fin_fun] at hint hroot
  simp only [Function.comp_apply]
  linarith only [h, hint, hroot]

end AdditiveSupplierValue

end Cslib.SubspaceExpr
