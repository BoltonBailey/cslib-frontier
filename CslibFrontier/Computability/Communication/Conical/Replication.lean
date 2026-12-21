/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Conical.Tensor
public import CslibFrontier.Foundations.Analysis.Convex.ExtendedFormulation
public import CslibFrontier.Foundations.BooleanAnalysis.Degree
import CslibFrontier.Computability.Communication.Conical.BalancedIndex
import CslibFrontier.Computability.Communication.Conical.Density
import CslibFrontier.Computability.Communication.Conical.Local
import CslibFrontier.Computability.Communication.Conical.SheraliAdams
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Common linear programs for replicated scores

Copy each Boolean variable into a table with one entry per address. For every address
word a separate affine objective evaluates the score on the selected entries of the
same table. All objectives use one relaxation, with a feasible point for every table.

## Main results

* `replication_lower_bound` turns a gap for local probabilities into a lower bound on
  the number of inequalities in this common linear program. Auxiliary variables and
  equations are free. The extra factorization coordinate represents constant slack.
-/

public section

namespace Cslib.Communication.Conical

open Matrix Finset
open Cslib.ForMathlib.IsExtendedFormulation (exists_nonneg_dotProduct_eq)
open Cslib.ForMathlib.Matrix (slackMatrix slackMatrix_apply)
open scoped BigOperators

-- The assignment points need not generate the whole feasible set. Thus the affine
-- Farkas certificate can require a nonnegative constant, indexed here by `none`.
private theorem factor_valid_slacks {ι μ ν : Type*} [Fintype ι] [Nonempty ν] {s : ℕ}
    {P : Set (ι → ℝ)} {A : Matrix μ ι ℝ} {b : μ → ℝ} {V : ν → ι → ℝ}
    (hEF : HasExtendedFormulation P s) (hV : ∀ j, V j ∈ P)
    (hA : ∀ i z, z ∈ P → A i ⬝ᵥ z ≤ b i) :
    (slackMatrix A b V).HasNonnegFactorization (Option (Fin s)) := by
  obtain ⟨_, _, E, F, g, E', F', g', h⟩ := hEF
  choose y hy using fun j => (h _).mp (hV j)
  obtain ⟨j₀⟩ := ‹Nonempty ν›
  choose w hw hw' using fun i =>
    exists_nonneg_dotProduct_eq h ⟨V j₀, hV j₀⟩ (A i) (b i) (hA i)
  choose d hd hrow using hw'
  refine ⟨of fun i k => k.elim (b i - d i) (w i),
    of fun k j => k.elim 1 (g - (E *ᵥ V j + F *ᵥ y j)), ?_, ?_, ?_⟩
  · rintro i (_ | k)
    · exact sub_nonneg.mpr (hd i)
    · exact hw i k
  · rintro (_ | k) j
    · exact zero_le_one
    · exact sub_nonneg.mpr ((hy j).1 k)
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fintype.sum_option, slackMatrix_apply]
    change (b i - d i) * 1 + w i ⬝ᵥ (g - (E *ᵥ V j + F *ᵥ y j)) = _
    rw [hrow i _ _ (hy j).2, mul_one, sub_add_sub_cancel]

/-- A common relaxation for all address choices must be large if the base score has
a Sherali–Adams gap. Each objective reads one copy of each bit. The dual functional
is only required to be nonnegative on conjunctions of width strictly below `d`.
One may take `q = 10002` independently of `n`. -/
theorem replication_lower_bound
    {q : ℕ} (heven : Even q) (hsize : 10002 ≤ q)
    {n d s : ℕ} {c δ : ℝ} {I : (Fin n → Bool) → ℝ}
    (hnonneg : ∀ z, 0 ≤ I z) (hdeg : BitString.totalDegree I < d) (hc : c ≤ 1)
    (Λ : ((Fin n → Bool) → ℝ) →ₗ[ℝ] ℝ) (hΛ : Λ 1 = 1)
    (hpos : ∀ τ, width τ < d → 0 ≤ Λ (subcube τ))
    (hδ : 0 ≤ δ) (hgap : c + δ ≤ Λ I)
    {ι : Type*} [Fintype ι] {P : Set (ι → ℝ)} {V : (Fin n → Fin q → Bool) → ι → ℝ}
    {A : Matrix (Fin n → Fin q) ι ℝ} {t : (Fin n → Fin q) → ℝ}
    (hEF : HasExtendedFormulation P s) (hpoint : ∀ y, V y ∈ P)
    (hobj : ∀ x y, A x ⬝ᵥ V y + t x = I (fun i => y i (x i)))
    (hvalid : ∀ x z, z ∈ P → A x ⬝ᵥ z + t x ≤ c) :
    4 ^ d * δ ^ 2 ≤ (s : ℝ) + 1 := by
  have hq : (10002 : ℝ) ≤ q := by exact_mod_cast hsize
  have hG : Mixing (balancedIndex q) 10 :=
    mixing_balancedIndex heven (by norm_num) (by linarith)
  have : Nonempty (Fin q) := ⟨⟨0, lt_of_lt_of_le (by decide : 0 < 10002) hsize⟩⟩
  have := balancedIndex_nonempty q
  have h : HasSplit (balancedIndex q) 2 := by
    simpa only [show (10 : ℝ) / 5 = 2 by norm_num] using hG.hasSplit le_rfl
  let f : (Fin n → Bool) → ℝ := c • (1 : (Fin n → Bool) → ℝ) - I
  have hf : BitString.totalDegree f < d := by
    refine lt_of_le_of_lt (BitString.totalDegree_le_of_mem_lowDegree ?_) hdeg
    exact Submodule.sub_mem _ (Submodule.smul_mem _ c (BitString.one_mem_lowDegree _))
      (BitString.mem_lowDegree_totalDegree I)
  have hΛf : Λ f ≤ -δ := by
    rw [show f = c • (1 : (Fin n → Bool) → ℝ) - I from rfl, map_sub, map_smul, hΛ,
      smul_eq_mul, mul_one]
    linarith
  have hsq : (𝔼 z, f z ^ 2) ≤ 1 := by
    refine expect_le univ_nonempty fun z _ => ?_
    obtain ⟨x₀⟩ := ‹Nonempty (Fin q)›
    have hI : I z ≤ c := by
      simpa only [hobj] using hvalid (fun _ => x₀) _ (hpoint (fun i _ => z i))
    rw [sq_le_one_iff_abs_le_one]
    simp only [f, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      abs_of_nonneg (sub_nonneg.mpr hI)]
    exact (sub_le_self _ (hnonneg z)).trans hc
  let rhs (x : Fin n → Fin q) := c - t x
  obtain ⟨U, W, hU, hW, hUW⟩ := factor_valid_slacks (A := A) (b := rhs) hEF hpoint
    (fun x z hz => le_sub_iff_add_le.mpr (hvalid x z hz))
  let table (y : Fin n → Set.powersetCard (Fin q) (q / 2)) (i : Fin n) (j : Fin q) :=
    balancedIndex q j (y i)
  have hfac (x : Fin n → Fin q) (y : Fin n → Set.powersetCard (Fin q) (q / 2)) :
      f (fun i => balancedIndex q (x i) (y i)) = ∑ j, U x j * W j (table y) := by
    rw [← Matrix.mul_apply, hUW, slackMatrix_apply]
    simp only [f, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      rhs, sub_sub, add_comm (t x), hobj, table]
  have hcost := h.sherali_adams (by norm_num) hG.mass hf Λ hΛ hpos hδ hΛf
    (u := fun j x => U x j) (v := fun j y => W j (table y))
    (fun j x => hU x j) (fun j y => hW j (table y)) hfac
  rw [pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num] at hcost
  simp only [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hcost
  exact hcost.trans (mul_le_of_le_one_right (by positivity) hsq)

end Cslib.Communication.Conical
