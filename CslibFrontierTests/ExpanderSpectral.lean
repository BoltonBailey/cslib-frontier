/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Combinatorics.Expander.ElementaryMove
import CslibFrontier.Foundations.Combinatorics.Expander.MatchingPaths
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import CslibFrontier.Foundations.Combinatorics.Expander.NeighborDeletion
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.NormNum
import CslibFrontier.Foundations.Combinatorics.Expander.PathInterpolation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Combinatorics.Expander.Chernoff
import CslibFrontier.Foundations.Combinatorics.Expander.LowerBound
import CslibFrontier.Foundations.Combinatorics.Expander.Hitting
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing
import CslibFrontier.Foundations.Combinatorics.Expander.HittingProduct
import CslibFrontier.Foundations.Combinatorics.Expander.Connected
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap
import CslibFrontier.Foundations.Combinatorics.Expander.AffineFamily
import CslibFrontier.Computability.PCP.Preprocess

/-!
# Expander spectral, mixing, hitting, and Chernoff tests

Consolidated concrete spectral, matching-pencil, neighbor-deletion,
path-interpolation, hitting, pointwise-mixing, and Chernoff non-vacuity tests.
-/

set_option linter.privateModule false

/-! ## Elementary moves on the nonzero vectors of `(ZMod P) ^ H` -/
namespace Section_ElementaryMove
namespace CslibFrontierTests.ElementaryMove

open Cslib Cslib.RotationMap Finset
open scoped BigOperators

-- `F ↦ F + F 2 • e 0` on `(ZMod 5) ^ 3`.
example : elementaryMove (P := 5) 0 2 ![1, 2, 3] = ![4, 2, 3] := by decide
-- It wraps around.
example : elementaryMove (P := 5) 1 0 ![4, 3, 0] = ![4, 2, 0] := by decide

/-- **A client**: for every prime `P`, a function on `(ZMod P) ^ 3` invariant under the elementary
moves takes one value on all nonzero vectors. -/
example (P : ℕ) [Fact P.Prime] (g : (Fin 3 → ZMod P) → ℝ)
    (hg : ∀ a b F, a ≠ b → g (elementaryMove a b F) = g F) (F F' : Fin 3 → ZMod P)
    (hF : F ≠ 0) (hF' : F' ≠ 0) : g F = g F' := by
  obtain ⟨m, hm⟩ := exists_expect_sq_sub_le_elementaryMove le_rfl g
  have hzero : ∑ a, ∑ b ∈ univ.erase a, 𝔼 F, (g (elementaryMove a b F) - g F) ^ 2 = 0 :=
    sum_eq_zero fun a _ ↦ sum_eq_zero fun b hb ↦ by
      simp [hg a b _ (mem_erase.1 hb).1.symm]
  rw [hzero, mul_zero] at hm
  have h0 := (Fintype.expect_eq_zero_iff_of_nonneg fun G ↦ by
    split_ifs
    · exact le_rfl
    · exact sq_nonneg (g G - m)).1 (le_antisymm hm (expect_nonneg fun G _ ↦ by
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _))
  have e (G : Fin 3 → ZMod P) (hG : G ≠ 0) : g G = m := by
    have := congrFun h0 G
    simp only [hG, ite_false, Pi.zero_apply] at this
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  rw [e F hF, e F' hF']

end CslibFrontierTests.ElementaryMove
end Section_ElementaryMove

/-! ## Matching-pencil certificates on a four-vertex core -/
namespace Section_ExpanderMatchingPencil
namespace CslibFrontierTests.ExpanderMatchingPencil

open Matrix Cslib.MatchingPencil

private def coreL : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 0, -1, -1; 0, 2, -1, -1; -1, -1, 3, -1; -1, -1, -1, 3]

private def coreW : Fin 4 → ℝ := ![1, 1, 0, 0]

private def pairing : Equiv.Perm (Fin 4) := Equiv.swap 0 1

private theorem coreL_symm : coreL.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [coreL]

private theorem coreL_one : coreL *ᵥ (1 : Fin 4 → ℝ) = 0 := by
  ext i
  fin_cases i <;> norm_num [coreL, mulVec, dotProduct, Fin.sum_univ_succ]

private theorem coreL_gap (x : Fin 4 → ℝ) (hx : (1 : Fin 4 → ℝ) ⬝ᵥ x = 0) :
    2 * (x ⬝ᵥ x) ≤ x ⬝ᵥ coreL *ᵥ x := by
  have hx3 : x 3 = -x 0 - x 1 - x 2 := by
    norm_num [dotProduct, Fin.sum_univ_succ] at hx
    linarith
  norm_num [coreL, dotProduct, mulVec, Fin.sum_univ_succ]
  rw [hx3]
  nlinarith [sq_nonneg (x 2 - (-x 0 - x 1 - x 2)), sq_nonneg (x 0 + x 1)]

private theorem weight_bounds (v : Fin 4) : 0 ≤ coreW v ∧ coreW v ≤ 1 := by
  fin_cases v <;> norm_num [coreW]

private theorem pairing_involutive : Function.Involutive pairing := by
  intro v
  simp [pairing]

private theorem pairing_weight (v : Fin 4) : coreW (pairing v) = coreW v := by
  fin_cases v <;> norm_num [coreW, pairing, Equiv.swap_apply_def]

-- The positive branch has one negative direction and is positive on the mean-zero hyperplane.
example : Function.Injective (pencil coreL coreW pairing (1 / 16) 0 (-1) (1 / 64)).mulVec := by
  apply laplacianPencil_injective coreL_symm coreL_one coreW pairing pairing_involutive
    (fun v => (weight_bounds v).1) (fun v => (weight_bounds v).2) pairing_weight
    (by norm_num [coreW, Fin.sum_univ_succ]) coreL_gap
  all_goals norm_num

private def coreQ : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 0, 1, 1; 0, 2, 1, 1; 1, 1, 3, 1; 1, 1, 1, 3]

-- The two core matrices come from the same degree matrix, as required for a signless branch.
private theorem coreQ_eq : coreQ = (2 : ℝ) • coreDegree coreW - coreL := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [coreQ, coreDegree, coreW, coreL, diagonal]

private theorem coreQ_gap (x : Fin 4 → ℝ) :
    (1 / 2) * (x ⬝ᵥ x) ≤ x ⬝ᵥ coreQ *ᵥ x := by
  norm_num [coreQ, dotProduct, mulVec, Fin.sum_univ_succ]
  nlinarith [sq_nonneg (3 * (x 0 + x 1) + 4 * (x 2 + x 3)),
    sq_nonneg (x 2 + x 3), sq_nonneg (x 0 - x 1), sq_nonneg (x 2 - x 3)]

-- Both parities of a path are accepted by the same signless gap certificate.
example (s : ℝ) (hs : |s| ≤ 1) :
    Function.Injective (pencil coreQ coreW pairing (1 / 16) 0 s (1 / 64)).mulVec := by
  apply signlessPencil_injective coreQ coreW pairing (fun v => (weight_bounds v).1)
    (fun v => (weight_bounds v).2) pairing_weight coreQ_gap
  · norm_num
  · norm_num
  · exact hs
  · norm_num
  · norm_num

private theorem lengthTen_budget :
    2 * (Real.pi / 2) / (10 * Real.sin (Real.pi / 2)) +
        3 * (Real.pi / 2) ^ 2 / (2 * 10 ^ 2) < min (2 : ℝ) (1 / 2) := by
  have hpi2 : Real.pi ^ 2 < 16 := by
    nlinarith [Real.pi_pos, Real.pi_lt_four,
      mul_pos Real.pi_pos (sub_pos.mpr Real.pi_lt_four)]
  norm_num [Real.sin_pi_div_two]
  nlinarith [Real.pi_lt_four]

-- The allowed angle interval is nonempty; these parameters describe actual sine recurrences.
example : 0 < Real.pi / 20 ∧ 10 * (Real.pi / 20) ≤ Real.pi / 2 := by
  constructor
  · positivity
  · linarith

-- No mode exists near either spectral endpoint for this concrete core and length-ten paths.
example {θ r : ℝ} (hθ : 0 < θ) (hθmax : θ ≤ Real.pi / 20)
    (hr : r = Real.cos θ ∨ r = -Real.cos θ) (f : Fin 4 → ℝ) (x : Fin 4 → ℕ → ℝ)
    (hrec : ∀ v, Cslib.ExpanderPath.Recurrence 10 r (x v))
    (hstart : ∀ v, x v 0 = f v) (hend : ∀ v, x v 10 = f (pairing v))
    (hcore : ∀ v, ((coreDegree coreW - coreL) *ᵥ f) v + coreW v * x v 1 =
      3 * r * f v) :
    f = 0 ∧ ∀ v j, j ≤ 10 → x v j = 0 := by
  apply Cslib.matchingPath_mode_eq_zero_of_uniform_budget coreL_symm coreL_one coreW pairing
    pairing_involutive (fun v => (weight_bounds v).1) (fun v => (weight_bounds v).2)
    pairing_weight (by norm_num [coreW, Fin.sum_univ_succ]) (by decide) hθ
    (τ := Real.pi / 2) (by norm_num; linarith)
    (by linarith [Real.pi_pos]) coreL_gap _ lengthTen_budget hr f x hrec hstart hend hcore
  intro z
  rw [← coreQ_eq]
  exact coreQ_gap z

-- The exact negative endpoint is checked through affine interpolation, without a sine division.
example (f : Fin 4 → ℝ) (x : Fin 4 → ℕ → ℝ)
    (hrec : ∀ v, Cslib.ExpanderPath.Recurrence 10 (-1) (x v))
    (hstart : ∀ v, x v 0 = f v) (hend : ∀ v, x v 10 = f (pairing v))
    (hcore : ∀ v, ((coreDegree coreW - coreL) *ᵥ f) v + coreW v * x v 1 = -3 * f v) :
    f = 0 ∧ ∀ v j, j ≤ 10 → x v j = 0 := by
  apply Cslib.matchingPath_neg_one_mode_eq_zero coreL coreW pairing
    (fun v => (weight_bounds v).1) (fun v => (weight_bounds v).2) pairing_weight
    (ν := 1 / 2) (by decide) _ (by norm_num) f x hrec hstart hend hcore
  intro z
  rw [← coreQ_eq]
  exact coreQ_gap z

end CslibFrontierTests.ExpanderMatchingPencil
end Section_ExpanderMatchingPencil

/-! ## A regular deletion from the complete graph on four vertices -/
namespace Section_ExpanderNeighborDeletion
namespace CslibFrontierTests.ExpanderNeighborDeletion

open Finset

private def fourCycle : SimpleGraph (Fin 4) where
  Adj v w := (v : ℕ) % 2 ≠ (w : ℕ) % 2
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := h rfl

private local instance : DecidableRel fourCycle.Adj := fun v w ↦
  inferInstanceAs (Decidable ((v : ℕ) % 2 ≠ (w : ℕ) % 2))

private theorem complete_four_regular :
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
  change ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3
  decide +kernel

private theorem fourCycle_regular : fourCycle.IsRegularOfDegree 2 := by
  change ∀ v : Fin 4, fourCycle.degree v = 2
  decide +kernel

private theorem complete_four_neighbor_bound :
    ∀ S : Finset (Fin 4), S.card ≤ 2 →
      2 * S.card ≤ (S.biUnion (fun v ↦ (⊤ : SimpleGraph (Fin 4)).neighborFinset v)).card := by
  decide +kernel

private theorem complete_four_expansion (S : Finset (Fin 4)) (hS : S.card ≤ 2) :
    (1 - (1 / 3 : ℝ)) * 3 * S.card ≤
      ((S.biUnion (fun v ↦ (⊤ : SimpleGraph (Fin 4)).neighborFinset v)).card : ℝ) := by
  have h : (2 : ℝ) * S.card ≤
      ((S.biUnion (fun v ↦ (⊤ : SimpleGraph (Fin 4)).neighborFinset v)).card : ℝ) := by
    exact_mod_cast complete_four_neighbor_bound S hS
  norm_num at h ⊢
  exact h

/-- The transfer theorem applies to concrete graphs and keeps the two-vertex cutoff. -/
example (S : Finset (Fin 4)) (hS : S.card ≤ 2) :
    (1 - (1 / 2 : ℝ)) * 2 * S.card ≤
      ((S.biUnion (fun v ↦ fourCycle.neighborFinset v)).card : ℝ) := by
  have h := Cslib.ForMathlib.SimpleGraph.lossless_bound_of_le_of_isRegularOfDegree
    (G := (⊤ : SimpleGraph (Fin 4))) (H := fourCycle) (K := 2) (ε := (1 / 3 : ℝ))
    le_top complete_four_regular fourCycle_regular (by decide) complete_four_expansion S hS
  norm_num at h ⊢
  exact h

-- The subgraph is strict: the deleted edge joins the same-parity vertices 0 and 2.
example : (⊤ : SimpleGraph (Fin 4)).Adj 0 2 ∧ ¬fourCycle.Adj 0 2 := by decide +kernel

-- This pair reaches the two-vertex cutoff and has exactly the guaranteed two neighbors.
example : (({0, 2} : Finset (Fin 4)).biUnion (fun v ↦ fourCycle.neighborFinset v)).card = 2 := by
  decide +kernel

end CslibFrontierTests.ExpanderNeighborDeletion
end Section_ExpanderNeighborDeletion

/-! ## Clients of path elimination -/
namespace Section_ExpanderPathInterpolation
namespace CslibFrontierTests.ExpanderPathInterpolation

open Cslib.ExpanderPath

-- At total angle π/2, the endpoint correction has coefficient exactly one half.
example (x : ℕ → ℝ) (a b : ℝ) (hx : Recurrence 3 (Real.cos (Real.pi / 6)) x)
    (hzero : x 0 = a) (hlength : x 3 = b) :
    x 1 = (Real.sqrt 3 / 2) * a + b / 2 := by
  have hangle : (3 : ℝ) * (Real.pi / 6) = Real.pi / 2 := by ring
  have hSin : Real.sin ((3 : ℝ) * (Real.pi / 6)) ≠ 0 := by
    rw [hangle, Real.sin_pi_div_two]
    norm_num
  have h := hx.first_eq hSin
  rw [hzero, hlength] at h
  norm_num only [Nat.cast_ofNat, hangle, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.sin_pi_div_six, Real.cos_pi_div_six] at h
  linarith

-- The parameter-one endpoint has an affine, rather than a sine-quotient, formula.
example (x : ℕ → ℝ) (a b : ℝ) (hx : Recurrence 4 1 x)
    (hzero : x 0 = a) (hlength : x 4 = b) :
    x 1 = (3 * a + b) / 4 ∧ x 2 = (a + b) / 2 := by
  constructor
  · have h := hx.first_eq_of_one (by decide)
    rw [hzero, hlength] at h
    norm_num at h
    linarith
  · have h := hx.eq_affine (by decide) 2 (by decide)
    rw [hzero, hlength] at h
    norm_num at h
    linarith

-- A length-ten path with θ = 1/10 has a concrete symbolic perturbation budget.
example :
    2 * (Real.sin (1 / 10) / Real.sin 1) + 3 * (1 - Real.cos (1 / 10)) ≤
      1 / (5 * Real.sin 1) + 3 / 200 := by
  have h := perturbationBudget_le (L := 10) (θ := 1 / 10) (τ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by linarith [Real.two_le_pi])
  norm_num at h
  convert h using 1
  ring

-- At a Dirichlet resonance, zero endpoints do not force the interior value to vanish.
example : ∃ x : ℕ → ℝ,
    Recurrence 2 (Real.cos (Real.pi / 2)) x ∧ x 0 = 0 ∧ x 2 = 0 ∧ x 1 ≠ 0 ∧
      Real.sin ((2 : ℝ) * (Real.pi / 2)) = 0 := by
  refine ⟨fun j => if j = 1 then 1 else 0, ?_, by norm_num, by norm_num,
    by norm_num, ?_⟩
  · intro j hj
    have hjzero : j = 0 := by omega
    subst j
    norm_num [Real.cos_pi_div_two]
  · have hangle : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
    rw [hangle, Real.sin_pi]

end CslibFrontierTests.ExpanderPathInterpolation
end Section_ExpanderPathInterpolation

namespace Section_ExpanderChernoff
open Cslib Finset Real
open scoped BigOperators

variable {V D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [Nonempty D]
  (G : RotationMap V D)

-- Arora–Barak Theorem 7.41 with the corrected sign, for `k = t + 1` walk vertices and
-- `λ = λ(G)`.
example (B : Finset V) {δ : ℝ} (hδ : 0 < δ) (t : ℕ) :
    (dens {p : V × (Fin t → D) | δ < |(G.visitCount B p : ℝ) / (t + 1) - dens B|} : ℝ) <
      2 * exp (-(1 - G.spectralExpansion) * δ ^ 2 * (t + 1) / 60) :=
  G.dens_filter_abs_visitCount_div_sub_gt_lt B le_rfl hδ t

-- Non-vacuity: on the complete graph with loops (`λ = 0`), deviations of `1 / 2` over `288`
-- vertices have probability at most `2 e⁻²`, which is less than one.
example (B : Finset (Fin 5)) :
    (dens {p : Fin 5 × (Fin 287 → Fin 5) |
      1 / 2 < |((RotationMap.complete (Fin 5)).visitCount B p : ℝ) / (287 + 1) - dens B|} : ℝ) <
      1 := by
  have h := (RotationMap.complete (Fin 5)).dens_filter_abs_visitCount_div_sub_dens_gt_le B
    (δ := 1 / 2) (by norm_num) 287
  rw [RotationMap.spectralExpansion_complete] at h
  refine h.trans_lt ?_
  have he : 3 ≤ exp 2 := by linarith [add_one_le_exp 2]
  have : exp (-(1 - 0) * (1 / 2) ^ 2 * ((287 : ℕ) + 1 : ℝ) / 36) = (exp 2)⁻¹ := by
    rw [← exp_neg]; norm_num
  rw [this]
  have : 0 < exp 2 := exp_pos 2
  rw [← div_eq_mul_inv, div_lt_one this]
  linarith

-- The general form: a bounded function with mean zero.
example {g : V → ℝ} (hg : 𝔼 v, g v = 0) (hg₁ : ∀ v, |g v| ≤ 1) {δ : ℝ} (hδ : 0 < δ) (t : ℕ) :
    (dens {p : V × (Fin t → D) | δ * (t + 1) ≤ |∑ i ∈ range (t + 1), g (G.walkAt p i)|} : ℝ) ≤
      2 * exp (-(1 - G.spectralExpansion) * δ ^ 2 * (t + 1) / 36) :=
  G.dens_filter_le_abs_sum_walkAt_le hg hg₁ hδ t
end Section_ExpanderChernoff

/-! ## Expander-walk hitting tests -/
namespace Section_ExpanderHitting
namespace CslibFrontierTests.ExpanderHitting

open Cslib Finset
open scoped BigOperators

private def completeTwo : RotationMap (Fin 2) (Fin 2) where
  rot := Prod.swap
  rot_involutive := Prod.swap_swap

private theorem spectralExpansion_completeTwo : completeTwo.spectralExpansion = 0 := by
  apply le_antisymm ?_ completeTwo.spectralExpansion_nonneg
  apply RotationMap.spectralExpansion_le le_rfl
  intro f hf
  simp [RotationMap.walk_apply, RotationMap.neighbor, completeTwo, hf]

-- The density hypotheses are discharged for arbitrary, possibly varying singleton targets.
example (b : ℕ → Fin 2) (t : ℕ) :
    (dens {p : Fin 2 × (Fin t → Fin 2) |
      ∀ i ≤ t, completeTwo.walkAt p i = b i} : ℝ) ≤ (1 / 2 : ℝ) ^ (t + 1) := by
  have h := completeTwo.dens_filter_forall_walkAt_mem_le
    (B := fun i => {b i}) (μ := 1 / 2) (by intro i; norm_num [nnratCast_dens]) t
  simpa [spectralExpansion_completeTwo, pow_succ'] using h

-- An actual walk event meets the bound: its four seeds have one successful pair.
example : (dens {p : Fin 2 × (Fin 1 → Fin 2) |
    ∀ i : Fin 2, completeTwo.walkAt p i = 0} : ℝ) = 1 / 4 := by
  have hcard : #{p : Fin 2 × (Fin 1 → Fin 2) |
      ∀ i : Fin 2, completeTwo.walkAt p i = 0} = 1 := by decide
  rw [nnratCast_dens, hcard]
  norm_num

example (t : ℕ) :
    (dens {p : Fin 2 × (Fin t → Fin 2) |
      ∀ i ≤ t, completeTwo.walkAt p i ≠ 0} : ℝ) ≤ (1 / 2 : ℝ) ^ (t + 1) := by
  have h := completeTwo.dens_filter_forall_walkAt_notMem_le ({0} : Finset (Fin 2)) t
  norm_num [spectralExpansion_completeTwo, nnratCast_dens, pow_succ'] at h ⊢
  exact h

example (t : ℕ) :
    (dens {p : Fin 2 × (Fin t → Fin 2) |
      ∀ i ≤ t, completeTwo.walkAt p i ∈ (univ : Finset (Fin 2))} : ℝ) ≤ 1 := by
  have h := completeTwo.dens_filter_forall_walkAt_mem_le_pow
    (B := fun _ => univ) (μ := 1) (fun _ => by simp) le_rfl t
  convert h using 1
  norm_num

private def emptyVertices : RotationMap (Fin 0) Unit where
  rot := id
  rot_involutive := fun _ => rfl

example (t : ℕ) :
    (dens {p : Fin 0 × (Fin t → Unit) |
      ∀ i ≤ t, emptyVertices.walkAt p i ∈ (∅ : Finset (Fin 0))} : ℝ) ≤ 0 := by
  have h := emptyVertices.dens_filter_forall_walkAt_mem_le
    (B := fun _ => ∅) (μ := 0) (fun _ => by simp) t
  convert h using 1
  norm_num

-- Centering in the mixing bound does not need an inhabitant of the vertex type.
example (t : ℕ) (f g : Fin 0 → ℝ) :
    (𝔼 v, f v * (emptyVertices.walk ^ t) g v - (𝔼 v, f v) * 𝔼 v, g v) ^ 2 ≤ 0 := by
  convert emptyVertices.sq_expect_mul_walk_pow_sub_le t f g using 1
  simp

-- A nonconstant score has zero centered correlation after a positive complete-graph walk.
example (t : ℕ) :
    let f : Fin 2 → ℝ := fun v => if v = 0 then 1 else 0
    (𝔼 v, f v * (completeTwo.walk ^ (t + 1)) f v - (𝔼 v, f v) * 𝔼 v, f v) ^ 2 ≤ 0 := by
  dsimp only
  simpa [spectralExpansion_completeTwo] using completeTwo.sq_expect_mul_walk_pow_sub_le
    (t + 1) (fun v => if v = 0 then 1 else 0) (fun v => if v = 0 then 1 else 0)

end CslibFrontierTests.ExpanderHitting
end Section_ExpanderHitting

namespace Section_ExpanderHittingProduct
open Cslib Finset
open scoped BigOperators

private def completeTwo : RotationMap (Fin 2) (Fin 2) where
  rot := Prod.swap
  rot_involutive := Prod.swap_swap

private theorem expansion_zero : completeTwo.spectralExpansion = 0 := by
  apply le_antisymm ?_ completeTwo.spectralExpansion_nonneg
  apply RotationMap.spectralExpansion_le le_rfl
  intro f hf
  simp [RotationMap.walk_apply, RotationMap.neighbor, completeTwo, hf]

-- One vertex (zero edges): the initial density factor must remain.
open Classical in
example : (dens {p : Fin 2 × (Fin 0 → Fin 2) |
    ∀ i ≤ 0, completeTwo.walkAt p i ∈ ({0} : Finset (Fin 2))} : ℝ) ^ 2 ≤ 1 / 2 := by
  simpa [nnratCast_dens] using
    completeTwo.sq_dens_filter_forall_walkAt_mem_le_product (fun _ => {0}) 0

-- Unequal densities: singleton, full set, singleton.
open Classical in
example : let B : ℕ → Finset (Fin 2) := fun i => if i = 1 then univ else {0}
    (dens {p : Fin 2 × (Fin 2 → Fin 2) |
      ∀ i ≤ 2, completeTwo.walkAt p i ∈ B i} : ℝ) ^ 2 ≤ 1 / 4 := by
  dsimp only
  have h := completeTwo.sq_dens_filter_forall_walkAt_mem_le_product
    (fun i => if i = 1 then univ else {0}) 2
  norm_num [expansion_zero, prod_range_succ, nnratCast_dens] at h ⊢
  convert h using 1
  apply congrArg (fun n : ℕ => ((n : ℝ) / 8) ^ 2)
  apply congrArg Finset.card
  ext p
  simp

open Classical in
example : (dens {p : Fin 2 × (Fin 2 → Fin 2) |
    ∀ i : Fin 3, completeTwo.walkAt p i ∈
      (if i.val = 1 then univ else {0})} : ℝ) = 1 / 4 := by
  have hc : #{p : Fin 2 × (Fin 2 → Fin 2) |
      ∀ i : Fin 3, completeTwo.walkAt p i ∈
        (if i.val = 1 then univ else {0})} = 2 := by decide
  rw [nnratCast_dens, hc]
  norm_num

open Classical in
example (t : ℕ) : (dens {p : Fin 2 × (Fin t → Fin 2) |
    ∀ i ≤ t, completeTwo.walkAt p i ∈ (∅ : Finset (Fin 2))} : ℝ) ≤ 0 := by
  simpa using completeTwo.dens_filter_forall_walkAt_mem_le_product (fun _ => ∅) t

open Classical in
example (t : ℕ) : (dens {p : Fin 2 × (Fin t → Fin 2) |
    ∀ i ≤ t, completeTwo.walkAt p i ∈ (univ : Finset (Fin 2))} : ℝ) ≤ 1 := by
  have h := completeTwo.dens_filter_forall_walkAt_mem_le_sqrt_pow
    univ t (η := 0) expansion_zero.le
  norm_num [expansion_zero] at h ⊢

private def singletonGraph : RotationMap Unit Unit where
  rot := id
  rot_involutive := fun _ => rfl

-- An inhabited one-vertex graph exercises the native model without a nontriviality hypothesis.
open Classical in
example : (𝔼 v, (if v ∈ (univ : Finset Unit) then singletonGraph.walk (fun _ => 1) v else 0) ^ 2) ≤
    (1 + singletonGraph.spectralExpansion ^ 2) := by
  simpa using singletonGraph.expect_mask_walk_sq_le univ (fun _ => 1)

-- Explicit source-parameter transport, with the real half-length exponent.
open Classical in
example (t : ℕ) : (dens {p : Fin 2 × (Fin t → Fin 2) |
    ∀ i ≤ t, completeTwo.walkAt p i ∈ ({0} : Finset (Fin 2))} : ℝ) ≤
      (1 / 2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) / 2) := by
  simpa [nnratCast_dens] using
    completeTwo.dens_filter_forall_walkAt_mem_le_rpow_of_spectralExpansion_le
      {0} t 0 2 (by simp [expansion_zero])
end Section_ExpanderHittingProduct

/-! ## Spectral gap from one self-loop, and pointwise mixing (Arora–Barak draft, 7.28 and 7.30) -/
namespace Section_ExpanderPointwiseMixing
namespace CslibFrontierTests.ExpanderPointwiseMixing

open Cslib Cslib.RotationMap Finset

/-- The edge between the two vertices of `Bool`, with a self-loop at each vertex. -/
def edgeWithLoops : RotationMap Bool (Unit ⊕ Unit) :=
  (ofInvolutive (!·) fun b ↦ Bool.not_not b).addLoops Unit

theorem edgeWithLoops_loop (v : Bool) : ∃ i, edgeWithLoops.neighbor v i = v :=
  ⟨.inr (), rfl⟩

theorem edgeWithLoops_preconnected : edgeWithLoops.toSimpleGraph.Preconnected := by
  have h : edgeWithLoops.toSimpleGraph.Adj false true := ⟨by decide, .inl (), rfl⟩
  intro u v
  cases u <;> cases v
  exacts [.refl _, h.reachable, h.symm.reachable, .refl _]

-- Lemma 7.28 for the looped edge: `λ ≤ 1 - 1 / (8 · 2 · 2³)`.
example : edgeWithLoops.spectralExpansion ≤ 1 - 1 / (8 * 2 * 2 ^ 3) := by
  have h := edgeWithLoops.spectralExpansion_le_one_sub_of_preconnected_of_loop edgeWithLoops_loop
    edgeWithLoops_preconnected
  simpa using h

-- Corollary 7.30 for the looped edge, with `T = 160 ≥ 10 · 2 · 2³ · log 2`.
example : Fintype.card (Unit ⊕ Unit) ^ 160 < 2 * Fintype.card Bool *
    #{k : Fin 160 → Unit ⊕ Unit | (edgeWithLoops.pow 160).neighbor false k = true} :=
  edgeWithLoops.card_pow_lt_two_mul_card_mul_card_filter_neighbor_pow_eq edgeWithLoops_loop
    (edgeWithLoops_preconnected false true) (by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_bool]
      push_cast
      nlinarith)

-- Corollary 7.30 on three isolated looped vertices, with `T = 540 ≥ 10 · 1 · 3³ · log 3`.
example : Fintype.card Unit ^ 540 < 2 * Fintype.card (Fin 3) *
    #{k : Fin 540 → Unit | ((loops (Fin 3) Unit).pow 540).neighbor 0 k = 0} :=
  (loops (Fin 3) Unit).card_pow_lt_two_mul_card_mul_card_filter_neighbor_pow_eq
    (fun _ ↦ ⟨(), rfl⟩) (.refl 0) (by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      simp only [Fintype.card_unit, Fintype.card_fin]
      push_cast
      nlinarith)

end CslibFrontierTests.ExpanderPointwiseMixing
end Section_ExpanderPointwiseMixing

/-! ## Indexed arithmetic expander families -/
namespace Section_ExpanderFamily
namespace CslibFrontierTests.ExpanderFamily

open Cslib Turing.MultiTapeTM

-- The occupied branch moves to another vertex and returns the original dart in the reverse call.
example : (RotationMap.arithmeticExpander 3).rot (2, .inl (0, ((1, 2), (3, 4)))) =
    (0, .inl (74433099665838173, ((1, 2), (0, 0)))) := by decide

example : (RotationMap.arithmeticExpander 3).rot
    (0, .inl (74433099665838173, ((1, 2), (0, 0)))) =
      (2, .inl (0, ((1, 2), (3, 4)))) := by decide

-- Laziness and the unused-slot fallback are different self-loop branches.
example : (RotationMap.arithmeticExpander 3).rot (0, .inr (0, ((1, 2), (3, 4)))) =
    (0, .inr (0, ((1, 2), (3, 4)))) := by decide

private def unusedSlot : Fin (257 ^ 8) := ⟨257 ^ 8 - 1, by decide⟩

example : (RotationMap.arithmeticExpander 3).rot (2, .inl (unusedSlot, ((1, 2), (3, 4)))) =
    (2, .inl (unusedSlot, ((1, 2), (3, 4)))) := by decide

example : (RotationMap.arithmeticExpander 1).rot (0, .inl (0, ((1, 2), (3, 4)))) =
    (0, .inl (0, ((1, 2), (3, 4)))) := by decide

example : (RotationMap.arithmeticExpander 0).spectralExpansion = 0 :=
  RotationMap.spectralExpansion_eq_zero_of_subsingleton _

-- Pairing indices is executable in both directions, including levels above the base.
example : (IteratedProd.equivFin (Equiv.refl (Fin 3)) (Equiv.refl (Fin 2)) 2)
    (((2 : Fin 3), 0), 1) = 9 := by decide

example : (RotationMap.ZigzagTowerVertex.equivFin (Equiv.refl (Fin 2)) 2)
    (((1 : Fin 2), 0), 1) = 5 := by decide

example : (RotationMap.ZigzagTowerVertex.equivFin (Equiv.refl (Fin 2)) 2).symm 5 =
    (((1 : Fin 2), 0), 1) := by
  apply (RotationMap.ZigzagTowerVertex.equivFin (Equiv.refl (Fin 2)) 2).injective
  rw [Equiv.apply_symm_apply]
  decide

example : Nat.clog 2 9 - 1 = 3 := by decide
example : 9 ≤ 2 ^ (Nat.clog 2 9 - 1 + 1) ∧ 2 ^ (Nat.clog 2 9 - 1 + 1) ≤ 2 * 9 :=
  RotationMap.zigzagTower_size_bounds (by decide) (by decide)

-- This selects the second tower graph and executes the full round trip, without enumeration.
example : let p : Fin (257 ^ 8 + 1) × RotationMap.AffinePlaneFamilyLabel (ZMod 257) 257 :=
      (257 ^ 8, .inl (0, ((1, 2), (3, 4))))
    (RotationMap.arithmeticExpander (257 ^ 8 + 1)).rot
      ((RotationMap.arithmeticExpander (257 ^ 8 + 1)).rot p) = p := by decide

example {V : Type*} [Fintype V] :
    (RotationMap.arithmeticExpanderFamily.graph V).spectralExpansion < 1 := by
  linarith [RotationMap.arithmeticExpanderFamily.spectralExpansion_graph_le V]

-- The mathematical PCP preprocessing accepts the arithmetic expander family and substitutes its
-- concrete degree `2 * 257 ^ 12`.
example {V E α : Type*} [Fintype E] [DecidableEq V] (G : PCP.ConstraintGraph V E α) :
    (G.preprocess RotationMap.arithmeticExpanderFamily).graph.spectralExpansion ≤
      1 - (1 - (1 - 3 / (10 * (257 : ℝ) ^ 8))) *
        ((2 * 257 ^ 12 : ℕ) : ℝ) / (2 * ((2 * 257 ^ 12 : ℕ) : ℝ) + 2) := by
  have hcard := RotationMap.card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm
  simpa only [hcard] using G.spectralExpansion_preprocess_le RotationMap.arithmeticExpanderFamily

example {V E α : Type*} [Fintype E] [DecidableEq V] [Nonempty α]
    (G : PCP.ConstraintGraph V E α) :
    (G.preprocess RotationMap.arithmeticExpanderFamily).toConstraintGraph.Satisfiable ↔
      G.Satisfiable :=
  G.satisfiable_preprocess_iff RotationMap.arithmeticExpanderFamily (by norm_num)

-- A reindexing certificate requires the rotation and both directions of the representation map.
example {V W D : Type} (G : RotationMap V D) (e : V ≃ W)
    (ev : V ↪ List Bool) (ew : W ↪ List Bool) (ed : D ↪ List Bool)
    (hf : ComputableInPolyTime e ev ew)
    (hb : ComputableInPolyTime e.symm ew ev)
    (hg : ComputableInPolyTime G.rot (encProd ev ed) (encProd ev ed)) :
    ComputableInPolyTime
      (fun p : (W × D) × Bool =>
        let next := (G.reindex e).rot p.1
        (next, !p.2))
      (encProd (encProd ew ed) encBool) (encProd (encProd ew ed) encBool) := by
  fail_if_success (clear hf; fun_prop)
  fail_if_success (clear hb; fun_prop)
  fail_if_success (clear hg; fun_prop)
  fun_prop

-- A concrete equivalence on an unbounded type uses structural encodings in either order.
example (G : RotationMap (Bool × List Bool) Bool)
    (hg : ComputableInPolyTime G.rot
      (encProd (encProd encBool encBits) encBool)
      (encProd (encProd encBool encBits) encBool)) :
    ComputableInPolyTime (G.reindex (Equiv.prodComm Bool (List Bool))).rot
      (encProd (encProd encBits encBool) encBool)
      (encProd (encProd encBits encBool) encBool) := by
  simp only [Equiv.prodComm, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  fun_prop [Prod.swap]

end CslibFrontierTests.ExpanderFamily
end Section_ExpanderFamily
