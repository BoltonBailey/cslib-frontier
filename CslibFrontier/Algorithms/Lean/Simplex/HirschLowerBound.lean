/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Simplex.Dantzig
public import CslibFrontier.Algorithms.Lean.Simplex.LinearProgram
public import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Asymptotics
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Main
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Universal superpolynomial lower bound for simplex pivoting rules

This module connects the unconditional disproof of the polynomial Hirsch conjecture
(`CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Main`, [OpenAI2026Hirsch, Theorem 1.1])
directly to the simplex dictionary infrastructure of `CslibFrontier.Algorithms.Lean.Simplex`,
establishing a **universal superpolynomial pivot lower bound for every simplex pivoting rule**.

## Construction

1. **Feasible pivot chains and sound pivoting rules** (`Dictionary.FeasiblePivot`,
   `Dictionary.PivotChain`, `SoundPivotRule`): captures both arbitrary (possibly history-dependent,
   randomized, or non-monotone) sequences of feasible dictionary pivots and memoryless pivoting
   rules `step : Dictionary ι K → Step ι` run via `Dictionary.runWith`, including any entering rule
   paired with `Dictionary.blandLeaving` (`SoundPivotRule.of_blandLeaving`), and in particular both
   `Dictionary.blandStep` (`SoundPivotRule.bland`) and `Dictionary.dantzigStep`
   (`SoundPivotRule.dantzig`).
2. **Basis-size invariance** (`card_basis_eq_of_equivalent_slack`): every dictionary equivalent to
   `slackDictionary A b c` has exactly `m` basic variables and `d` nonbasic variables.
3. **Regular polytope to standard-form rational LP reduction** (`StandardLP`, `PolytopeLP`):
   given any regular `Cslib.Polyhedra.RationalHPolytope` `poly` of dimension `d` with `n` facets
   and any base vertex `v₀ : poly.V`, the invertible rational affine transformation mapping the
   `d` active inequalities at `v₀` to the coordinate hyperplanes `y ≥ 0` transforms `poly` into an
   exact standard-form rational linear program `0 ≤ x`, `A *ᵥ x ≤ b` over `ℚ` with `d` variables,
   `m = n - d` inequality constraints (`d + m = n`), and strictly positive right-hand side `0 < b`
   (so `slackDictionary A b c` is nondegenerately feasible and represents `v₀`). Every feasible
   dictionary equivalent to `slackDictionary A b c` maps to a vertex of `poly`, and each feasible
   pivot moves along at most one edge of `faceGraph poly.body 1` (`dist_le_of_pivotChain`).
4. **Universal superpolynomial pivot lower bound** (`universal_simplex_pivot_lower_bound`):
   combining `PolytopeLP` and rational objective approximation with
   `Cslib.Polyhedra.Hirsch.main_regular` (with `moves = fun _ => 1`) produces a single family of
   bounded standard-form rational LPs `lp n` (`dim + ineqs = n`, `dim = n^{o(1)}`, `0 < b`, with
   compact real feasible polytope `IsCompact (lp n).realFeasibleSet` and coordinatewise-bounded
   rational primal and dictionary feasible regions `BddAbove (lp n).feasibleSet` and
   `BddAbove (lp n).dict.feasibleSet`) on which:
   * every feasible pivot chain from `slackDictionary` to any optimal dictionary has superpolynomial
     length;
   * every sound pivoting rule `step` run via `Dictionary.runWith` requires superpolynomially many
     pivots (running out of fuel on every polynomial fuel budget), with explicit specializations to
     Bland's rule (`bland_superpolynomial_lower_bound`) and Dantzig's rule
     (`dantzig_superpolynomial_lower_bound`);
   * for every fixed `0 < α < 1`, every feasible pivot chain between two dictionaries `D₀, D₁` with
     `D₀` equivalent to `(lp n).dict` whose objective values differ by at least `n ^ (-α)` of the
     LP's objective range has superpolynomial length.

## Main definitions

* `Cslib.Algorithms.Lean.Simplex.Dictionary.FeasiblePivot`,
  `Cslib.Algorithms.Lean.Simplex.Dictionary.PivotChain`: single feasible pivots and multi-step
  feasible pivot chains.
* `Cslib.Algorithms.Lean.Simplex.SoundPivotRule`: soundness specification for an arbitrary simplex
  pivoting rule `Dictionary ι K → Step ι`.
* `Cslib.Algorithms.Lean.Simplex.StandardLP`: a standard-form rational LP `max c ⬝ᵥ x` subject to
  `0 ≤ x`, `A *ᵥ x ≤ b` with `0 ≤ b`.
* `Cslib.Algorithms.Lean.Simplex.PolytopeLP`: the exact affine equivalence between a regular
  `RationalHPolytope` and a standard-form rational LP anchored at a chosen vertex.

## Main results

* `Cslib.Algorithms.Lean.Simplex.Dictionary.PivotChain.feasible_left`,
  `Cslib.Algorithms.Lean.Simplex.Dictionary.PivotChain.feasible_right`: feasibility of endpoints
  along feasible pivot chains.
* `Cslib.Algorithms.Lean.Simplex.SoundPivotRule.runWith_lower_bound_of_pivotChain`: lifts any
  optimal pivot-chain length lower bound on a bounded feasible dictionary to a fuel lower bound and
  out-of-fuel guarantee for every sound pivoting rule.
* `Cslib.Algorithms.Lean.Simplex.card_basis_eq_of_equivalent_slack`: basis-size invariance.
* `Cslib.Algorithms.Lean.Simplex.PolytopeLP.exists_of_regular`: exact rational affine reduction
  from any regular `RationalHPolytope` and vertex to `PolytopeLP`.
* `Cslib.Algorithms.Lean.Simplex.PolytopeLP.dist_le_of_pivotChain`: `k` feasible pivots traverse
  edge distance at most `k` in `faceGraph poly.body 1`.
* `Cslib.Algorithms.Lean.Simplex.PolytopeLP.isCompact_realFeasibleSet`,
  `Cslib.Algorithms.Lean.Simplex.PolytopeLP.bddAbove_feasibleSet`,
  `Cslib.Algorithms.Lean.Simplex.PolytopeLP.bddAbove_dict_feasibleSet`: compactness and
  coordinatewise boundedness of the real, rational primal, and dictionary feasible regions.
* `Cslib.Algorithms.Lean.Simplex.PolytopeLP.objRange_bounds_of_approx`,
  `Cslib.Algorithms.Lean.Simplex.PolytopeLP.gap_of_optimal_dict`,
  `Cslib.Algorithms.Lean.Simplex.PolytopeLP.gap_of_dict_pair`: objective-range and vertex-gap
  transfer under uniform rational objective approximation.
* `Cslib.Algorithms.Lean.Simplex.universal_simplex_pivot_lower_bound`: universal superpolynomial
  lower bound for every feasible pivot chain and every sound simplex pivoting rule.
* `Cslib.Algorithms.Lean.Simplex.bland_superpolynomial_lower_bound`,
  `Cslib.Algorithms.Lean.Simplex.dantzig_superpolynomial_lower_bound`: explicit specializations to
  Bland's and Dantzig's rules on the same LP family.

## References

* [OpenAI2026Hirsch]
* [V. Chvátal, *Linear Programming*][Chvatal1983]
* [R. G. Bland, *New finite pivoting rules for the simplex method*][Bland1977]
-/

public section

namespace Cslib.Algorithms.Lean.Simplex

open Finset Filter Matrix Module Set
open Cslib.Polyhedra

/-! ### Feasible pivots, pivot chains, and sound pivoting rules -/

section PivotRules

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [LinearOrder K]

/-- One valid feasible simplex pivot: `D'` is obtained from a feasible dictionary `D` by swapping a
basic variable `r ∈ D.basis` for a nonbasic variable `s ∉ D.basis` while preserving equivalence and
feasibility. Monotonicity of the objective is not assumed. -/
@[expose] def Dictionary.FeasiblePivot (D D' : Dictionary ι K) : Prop :=
  D.Feasible ∧ D'.Feasible ∧
    ∃ r ∈ D.basis, ∃ s ∉ D.basis, D' = D.pivot r s ∧ D.Equivalent D'

/-- A sequence of `k` valid feasible simplex pivots from `D` to `D'`. -/
@[expose] def Dictionary.PivotChain (D D' : Dictionary ι K) (k : ℕ) : Prop :=
  ∃ E : Fin (k + 1) → Dictionary ι K, E 0 = D ∧ E (Fin.last k) = D' ∧
    ∀ t : Fin k, (E t.castSucc).FeasiblePivot (E t.succ)

/-- A zero-step pivot chain from a dictionary to itself. -/
theorem Dictionary.PivotChain.refl (D : Dictionary ι K) : D.PivotChain D 0 :=
  ⟨fun _ => D, rfl, rfl, fun t => Fin.elim0 t⟩

/-- Prepending one feasible pivot extends a pivot chain by one step. -/
theorem Dictionary.PivotChain.cons {D D₁ D₂ : Dictionary ι K} {k : ℕ}
    (hstep : D.FeasiblePivot D₁) (hrest : D₁.PivotChain D₂ k) : D.PivotChain D₂ (k + 1) := by
  obtain ⟨E, h0, hlast, hE⟩ := hrest
  refine ⟨Fin.cons (α := fun _ => Dictionary ι K) D E, rfl, ?_, fun t => ?_⟩
  · change Fin.cons (α := fun _ => Dictionary ι K) D E (Fin.last k).succ = D₂
    simpa only [Fin.cons_succ] using hlast
  · cases t using Fin.cases with
    | zero =>
      simpa only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_one, h0]
        using hstep
    | succ i =>
      simpa only [Fin.castSucc_succ, Fin.cons_succ] using hE i

/-- A single feasible pivot yields an equivalent dictionary. -/
theorem Dictionary.FeasiblePivot.equivalent {D D' : Dictionary ι K} (h : D.FeasiblePivot D') :
    D.Equivalent D' := by
  obtain ⟨-, -, -, -, -, -, -, heq⟩ := h
  exact heq

/-- Every dictionary reached by a feasible pivot chain is equivalent to the starting dictionary. -/
theorem Dictionary.PivotChain.equivalent {D D' : Dictionary ι K} {k : ℕ}
    (h : D.PivotChain D' k) : D.Equivalent D' := by
  obtain ⟨E, rfl, rfl, hE⟩ := h
  have aux : ∀ i : Fin (k + 1), (E 0).Equivalent (E i) := fun i => by
    induction i using Fin.induction with
    | zero => exact .refl _
    | succ j ih => exact ih.trans (hE j).equivalent
  exact aux (Fin.last k)

/-- The starting dictionary of any nonempty feasible pivot chain is feasible. -/
theorem Dictionary.PivotChain.feasible_left {D D' : Dictionary ι K} {k : ℕ}
    (hk : k ≠ 0) (h : D.PivotChain D' k) : D.Feasible := by
  obtain ⟨E, rfl, -, hE⟩ := h
  cases k with
  | zero => exact absurd rfl hk
  | succ m => exact (hE 0).1

/-- Every dictionary reached by a feasible pivot chain from a feasible dictionary is feasible. -/
theorem Dictionary.PivotChain.feasible_right {D D' : Dictionary ι K} {k : ℕ}
    (hD : D.Feasible) (h : D.PivotChain D' k) : D'.Feasible := by
  obtain ⟨E, rfl, rfl, hE⟩ := h
  cases k with
  | zero => exact hD
  | succ m => exact (hE (Fin.last m)).2.1

/-- A single feasible pivot changes the nonbasic variable set by at most one element: the old and
new nonbasic sets share at least `#D.basisᶜ - 1` variables. -/
theorem Dictionary.FeasiblePivot.card_compl_le_inter_add_one {D D' : Dictionary ι K}
    (h : D.FeasiblePivot D') : #D.basisᶜ ≤ #(D.basisᶜ ∩ D'.basisᶜ) + 1 := by
  obtain ⟨-, -, r, hr, s, hs, rfl, -⟩ := h
  have hsub : D.basisᶜ.erase s ⊆ D.basisᶜ ∩ (D.pivot r s).basisᶜ := by
    intro j hj
    obtain ⟨hjs, hjnb⟩ := Finset.mem_erase.mp hj
    have hnb : j ∉ D.basis := Finset.mem_compl.mp hjnb
    refine Finset.mem_inter.mpr ⟨hjnb, Finset.mem_compl.mpr ?_⟩
    rw [Dictionary.mem_pivot_basis]
    rintro (rfl | ⟨hmem, -⟩)
    · exact hjs rfl
    · exact hnb hmem
  exact (Finset.card_erase_add_one (Finset.mem_compl.mpr hs)).symm.le.trans
    (Nat.add_le_add_right (Finset.card_le_card hsub) 1)

/-- A simplex pivoting rule `step : Dictionary ι K → Step ι` is **sound** when:
* stopping with `.optimal` certifies nonpositive reduced costs;
* stopping with `.unbounded s` certifies an unbounded entering variable `s`;
* pivoting from a feasible dictionary swaps a basic `r` and nonbasic `s` into an equivalent
  feasible dictionary.

Objective monotonicity is not required, so non-monotone pivoting rules are included. -/
structure SoundPivotRule (step : Dictionary ι K → Step ι) : Prop where
  /-- Stopping with `.optimal` guarantees nonpositive reduced costs. -/
  optimal : ∀ D : Dictionary ι K, step D = .optimal → ∀ j ∉ D.basis, D.objCoeff j ≤ 0
  /-- Stopping with `.unbounded s` certifies an unbounded entering variable `s`. -/
  unbounded : ∀ (D : Dictionary ι K) (s : ι), step D = .unbounded s →
    s ∉ D.basis ∧ 0 < D.objCoeff s ∧ ∀ i ∈ D.basis, 0 ≤ D.coeff i s
  /-- Pivoting from a feasible dictionary produces an equivalent feasible pivot. -/
  pivot : ∀ (D : Dictionary ι K) (r s : ι), D.Feasible → step D = .pivot r s →
    r ∈ D.basis ∧ s ∉ D.basis ∧ D.Equivalent (D.pivot r s) ∧ (D.pivot r s).Feasible

end PivotRules

section LinearOrderIdx

variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K]

/-- Any entering rule `enter` paired with Bland's minimum-ratio leaving rule
(`Dictionary.blandLeaving`) defines a `SoundPivotRule`, provided `enter = none` certifies
nonpositive reduced costs and `enter = some s` picks a nonbasic variable `s` with positive reduced
cost. -/
theorem SoundPivotRule.of_blandLeaving {step : Dictionary ι K → Step ι}
    (enter : Dictionary ι K → Option ι)
    (hopt : ∀ D, step D = .optimal → enter D = none)
    (hunb : ∀ D s, step D = .unbounded s → enter D = some s ∧ D.blandLeaving s = none)
    (hpiv : ∀ D r s, step D = .pivot r s → enter D = some s ∧ D.blandLeaving s = some r)
    (hnone : ∀ D, enter D = none → ∀ j ∉ D.basis, D.objCoeff j ≤ 0)
    (hsome : ∀ D s, enter D = some s → s ∉ D.basis ∧ 0 < D.objCoeff s) :
    SoundPivotRule step where
  optimal D h := hnone D (hopt D h)
  unbounded D s h := by
    obtain ⟨hs, hr⟩ := hunb D s h
    obtain ⟨hnb, hc⟩ := hsome D s hs
    exact ⟨hnb, hc, D.blandLeaving_eq_none_iff.mp hr⟩
  pivot D r s hD h := by
    obtain ⟨hs, hr⟩ := hpiv D r s h
    obtain ⟨hnb, -⟩ := hsome D s hs
    obtain ⟨hb, har, hmin, -⟩ := D.blandLeaving_eq_some_iff.mp hr
    exact ⟨hb, hnb, D.equivalent_pivot hb hnb har.ne, D.feasible_pivot hD hb hnb har hmin⟩

/-- Bland's smallest-subscript rule (`Dictionary.blandStep`) is a sound pivoting rule. -/
theorem SoundPivotRule.bland : SoundPivotRule (Dictionary.blandStep (ι := ι) (K := K)) :=
  SoundPivotRule.of_blandLeaving Dictionary.blandEntering
    (fun D => D.blandStep_eq_optimal_iff.mp)
    (fun D _ => D.blandStep_eq_unbounded_iff.mp)
    (fun D _ _ => D.blandStep_eq_pivot_iff.mp)
    (fun D => D.blandEntering_eq_none_iff.mp)
    (fun D _ h => let ⟨h1, h2, _⟩ := D.blandEntering_eq_some_iff.mp h; ⟨h1, h2⟩)

/-- Dantzig's largest-coefficient rule (`Dictionary.dantzigStep`) is a sound pivoting rule. -/
theorem SoundPivotRule.dantzig : SoundPivotRule (Dictionary.dantzigStep (ι := ι) (K := K)) :=
  SoundPivotRule.of_blandLeaving Dictionary.dantzigEntering
    (fun D => D.dantzigStep_eq_optimal_iff.mp)
    (fun D _ => D.dantzigStep_eq_unbounded_iff.mp)
    (fun D _ _ => D.dantzigStep_eq_pivot_iff.mp)
    (fun D => D.dantzigEntering_eq_none_iff.mp)
    (fun D _ h => let ⟨h1, h2, _⟩ := D.dantzigEntering_eq_some_iff.mp h; ⟨h1, h2⟩)

omit [IsStrictOrderedRing K] in
/-- If a sound pivoting rule stops at `.optimal D'` within `fuel` pivots from a feasible dictionary
`D`, then `D'` is reached by a feasible pivot chain of length `k ≤ fuel` and has nonpositive
reduced costs. -/
theorem SoundPivotRule.exists_pivotChain_of_runWith_eq_optimal
    {step : Dictionary ι K → Step ι} (hstep : SoundPivotRule step)
    {D D' : Dictionary ι K} {fuel : ℕ} (hD : D.Feasible)
    (h : D.runWith step fuel = .optimal D') :
    ∃ k ≤ fuel, D.PivotChain D' k ∧ D.Equivalent D' ∧ D'.Feasible ∧
      ∀ j ∉ D'.basis, D'.objCoeff j ≤ 0 := by
  induction fuel generalizing D with
  | zero =>
    unfold Dictionary.runWith at h
    cases hs : step D with
    | optimal =>
      simp only [hs] at h
      cases h
      exact ⟨0, le_rfl, .refl _, .refl _, hD, hstep.optimal _ hs⟩
    | unbounded s => simp only [hs] at h; cases h
    | pivot r s => simp only [hs] at h; cases h
  | succ fuel ih =>
    unfold Dictionary.runWith at h
    cases hs : step D with
    | optimal =>
      simp only [hs] at h
      cases h
      exact ⟨0, Nat.zero_le _, .refl _, .refl _, hD, hstep.optimal _ hs⟩
    | unbounded s => simp only [hs] at h; cases h
    | pivot r s =>
      simp only [hs] at h
      obtain ⟨hr, hnb, heq, hfeas⟩ := hstep.pivot _ r s hD hs
      obtain ⟨k, hk, hchain, heq', hfeas', hopt⟩ := ih hfeas h
      exact ⟨k + 1, Nat.succ_le_succ hk,
        hchain.cons ⟨hD, hfeas, r, hr, s, hnb, rfl, heq⟩, heq.trans heq', hfeas', hopt⟩

/-- A sound pivoting rule started from a feasible dictionary with bounded objective never returns
`.unbounded`. -/
theorem SoundPivotRule.runWith_ne_unbounded
    {step : Dictionary ι K → Step ι} (hstep : SoundPivotRule step)
    {D D' : Dictionary ι K} {s : ι} {fuel : ℕ} (hD : D.Feasible)
    (hbdd : BddAbove (D.value '' D.feasibleSet)) :
    D.runWith step fuel ≠ .unbounded D' s := by
  intro h
  obtain ⟨heq, hfeas, hs, hc, hcol⟩ :=
    D.runWith_eq_unbounded (fun E _ hu => hstep.unbounded E _ hu)
      (fun E _ _ hE hp => by
        obtain ⟨-, -, he, hf⟩ := hstep.pivot E _ _ hE hp
        exact ⟨he, hf⟩) hD h
  exact D'.not_bddAbove_value hfeas hs hc hcol (D.image_value_feasibleSet_eq heq ▸ hbdd)

/-- If every feasible pivot chain from a feasible dictionary `D` (with bounded objective) to an
optimal dictionary has length at least `bound`, then every sound pivoting rule `step` takes at
least `bound` fuel to reach `.optimal` and runs out of fuel whenever `fuel < bound`. -/
theorem SoundPivotRule.runWith_lower_bound_of_pivotChain
    {step : Dictionary ι K → Step ι} (hstep : SoundPivotRule step)
    {D : Dictionary ι K} (hD : D.Feasible) (hbdd : BddAbove (D.value '' D.feasibleSet))
    {bound : ℝ}
    (hchain : ∀ (k : ℕ) (D' : Dictionary ι K), D.PivotChain D' k →
      (∀ j ∉ D'.basis, D'.objCoeff j ≤ 0) → bound ≤ k)
    (fuel : ℕ) :
    (∀ D', D.runWith step fuel = .optimal D' → bound ≤ fuel) ∧
    ((fuel : ℝ) < bound → ∃ D_out, D.runWith step fuel = .outOfFuel D_out) := by
  have hoptLB D' (hrun : D.runWith step fuel = .optimal D') : bound ≤ fuel := by
    obtain ⟨k, hk, hch, -, -, hopt⟩ := hstep.exists_pivotChain_of_runWith_eq_optimal hD hrun
    exact (hchain k D' hch hopt).trans (Nat.cast_le.mpr hk)
  refine ⟨hoptLB, fun hlt => ?_⟩
  cases hres : D.runWith step fuel with
  | optimal D' => exact absurd (hoptLB D' hres) (not_le.mpr hlt)
  | unbounded D' s => exact absurd hres (hstep.runWith_ne_unbounded hD hbdd)
  | outOfFuel D_out => exact ⟨D_out, rfl⟩

end LinearOrderIdx

/-! ### Basis-size invariance for equivalent slack dictionaries -/

section BasisCard

variable {K : Type*} [Field K]

private def kerEquivPrimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    (Fin n → K) ≃ₗ[K] LinearMap.ker (slackMatrix A).mulVecLin where
  toFun y := ⟨Fin.append y (-(A *ᵥ y)), by
    rw [LinearMap.mem_ker]
    ext i
    simp only [Matrix.mulVecLin_apply, slackMatrix_mulVec, Fin.append_left, Fin.append_right,
      Pi.neg_apply, Pi.zero_apply]
    exact add_neg_cancel _⟩
  map_add' y₁ y₂ := by
    apply Subtype.ext; ext i
    induction i using Fin.addCases with
    | left j => simp
    | right i =>
      simp only [Submodule.coe_add, Fin.append_right, Pi.neg_apply, Pi.add_apply, mulVec_add]
      ring
  map_smul' a y := by
    apply Subtype.ext; ext i
    induction i using Fin.addCases with
    | left j => simp
    | right i => simp [mulVec_smul]
  invFun z := fun j => z.val (Fin.castAdd m j)
  left_inv y := by ext j; simp
  right_inv z := by
    apply Subtype.ext; ext i
    induction i using Fin.addCases with
    | left j => simp
    | right i =>
      have hz := congrFun (LinearMap.mem_ker.mp z.property) i
      simp only [Matrix.mulVecLin_apply, slackMatrix_mulVec, Pi.zero_apply] at hz
      simp only [Fin.append_right, Pi.neg_apply]
      change -(∑ j, A i j * z.val (Fin.castAdd m j)) = z.val (Fin.natAdd n i)
      exact (eq_neg_of_add_eq_zero_right hz).symm

private def liftNonbasic {m n : ℕ} (D : Dictionary (Fin (n + m)) K)
    (u : {j : Fin (n + m) // j ∈ D.basisᶜ} → K) (i : Fin (n + m)) : K :=
  if hi : i ∈ D.basis then ∑ j : {j // j ∈ D.basisᶜ}, D.coeff i j.val * u j
  else u ⟨i, Finset.mem_compl.mpr hi⟩

private theorem liftNonbasic_mem_ker {m n : ℕ} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {c : Fin n → K} {D : Dictionary (Fin (n + m)) K}
    (hrep : D.Represents (slackMatrix A) b (Fin.append c 0))
    (u : {j : Fin (n + m) // j ∈ D.basisᶜ} → K) :
    liftNonbasic D u ∈ LinearMap.ker (slackMatrix A).mulVecLin := by
  rw [LinearMap.mem_ker]
  have hsol : D.IsSolution (D.basicSolution + liftNonbasic D u) := by
    intro i hi
    rw [Pi.add_apply, D.basicSolution_of_mem hi, show liftNonbasic D u i =
      ∑ j : {j // j ∈ D.basisᶜ}, D.coeff i j.val * u j by
        simp only [liftNonbasic, dite_eq_left hi]]
    congr 1
    rw [← Finset.sum_attach (s := D.basisᶜ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val ∉ D.basis := Finset.mem_compl.mp j.property
    rw [Pi.add_apply, D.basicSolution_of_notMem hj, zero_add]
    simp only [liftNonbasic, dite_eq_right hj]
  have h1 : slackMatrix A *ᵥ (D.basicSolution + liftNonbasic D u) = b :=
    (hrep.isSolution_iff _).mp hsol
  rw [mulVec_add, hrep.mulVec_basicSolution] at h1
  exact add_left_cancel (h1.trans (add_zero b).symm)

private theorem liftNonbasic_right_inv {m n : ℕ} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {c : Fin n → K} {D : Dictionary (Fin (n + m)) K}
    (hrep : D.Represents (slackMatrix A) b (Fin.append c 0))
    (z : LinearMap.ker (slackMatrix A).mulVecLin) :
    liftNonbasic D (fun j => z.val j.val) = z.val := by
  ext i
  by_cases hi : i ∈ D.basis
  · have hzker : slackMatrix A *ᵥ z.val = 0 := LinearMap.mem_ker.mp z.property
    have hsol : D.IsSolution (D.basicSolution + z.val) := by
      rw [hrep.isSolution_iff, mulVec_add, hrep.mulVec_basicSolution, hzker, add_zero]
    have hi' := hsol i hi
    rw [Pi.add_apply, D.basicSolution_of_mem hi] at hi'
    have hz : z.val i = ∑ j ∈ D.basisᶜ, D.coeff i j * (D.basicSolution + z.val) j :=
      add_left_cancel hi'
    rw [show liftNonbasic D (fun j => z.val j.val) i =
      ∑ j : {j // j ∈ D.basisᶜ}, D.coeff i j.val * z.val j.val by
        simp only [liftNonbasic, dite_eq_left hi], hz, ← Finset.sum_attach (s := D.basisᶜ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, D.basicSolution_of_notMem (Finset.mem_compl.mp j.property), zero_add]
  · simp only [liftNonbasic, dite_eq_right hi]

private def kerEquivNonbasic {m n : ℕ} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {c : Fin n → K} {D : Dictionary (Fin (n + m)) K}
    (heq : (slackDictionary A b c).Equivalent D) :
    ({j : Fin (n + m) // j ∈ D.basisᶜ} → K) ≃ₗ[K] LinearMap.ker (slackMatrix A).mulVecLin :=
  have hrep := (slackDictionary_represents A b c).of_equivalent heq
  { toFun := fun u => ⟨liftNonbasic D u, liftNonbasic_mem_ker hrep u⟩
    map_add' := fun u₁ u₂ => Subtype.ext <| funext fun i => by
      by_cases hi : i ∈ D.basis
      · simp only [liftNonbasic, dite_eq_left hi, Submodule.coe_add, Pi.add_apply, mul_add,
          Finset.sum_add_distrib]
      · simp only [liftNonbasic, dite_eq_right hi, Submodule.coe_add, Pi.add_apply]
    map_smul' := fun a u => Subtype.ext <| funext fun i => by
      by_cases hi : i ∈ D.basis
      · simp only [liftNonbasic, dite_eq_left hi, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp only [liftNonbasic, dite_eq_right hi, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
    invFun := fun z j => z.val j.val
    left_inv := fun u => funext fun j => by
      simp only [liftNonbasic, dite_eq_right (Finset.mem_compl.mp j.property)]
    right_inv := fun z => Subtype.ext (liftNonbasic_right_inv hrep z) }

/-- Every dictionary equivalent to `slackDictionary A b c` has exactly `m` basic variables and `n`
nonbasic variables. -/
theorem card_basis_eq_of_equivalent_slack {m n : ℕ} {A : Matrix (Fin m) (Fin n) K} {b : Fin m → K}
    {c : Fin n → K} {D : Dictionary (Fin (n + m)) K}
    (heq : (slackDictionary A b c).Equivalent D) :
    #D.basis = m ∧ #D.basisᶜ = n := by
  have e : ({j : Fin (n + m) // j ∈ D.basisᶜ} → K) ≃ₗ[K] (Fin n → K) :=
    (kerEquivNonbasic heq).trans (kerEquivPrimal A).symm
  have hfr : n + m - #D.basis = n := by
    have h := LinearEquiv.finrank_eq e
    simpa [Module.finrank_pi_fintype, Fintype.card_coe] using h
  have htot : #D.basis + #D.basisᶜ = n + m := by
    have h := Finset.card_add_card_compl D.basis
    rwa [Fintype.card_fin] at h
  exact ⟨by omega, by omega⟩

end BasisCard

/-! ### Standard-form rational linear programs -/

/-- A standard-form rational linear program `max c ⬝ᵥ x` subject to `0 ≤ x`, `A *ᵥ x ≤ b` in `dim`
variables and `ineqs` inequality constraints (total variables plus slacks `dim + ineqs`), with
`0 ≤ b` so that `slackDictionary A b c` is initially feasible. -/
structure StandardLP where
  /-- Number of primal decision variables (`d`). -/
  dim : ℕ
  /-- Number of linear inequality constraints (`m`). -/
  ineqs : ℕ
  /-- Constraint matrix `A : Matrix (Fin ineqs) (Fin dim) ℚ`. -/
  A : Matrix (Fin ineqs) (Fin dim) ℚ
  /-- Right-hand side vector `b : Fin ineqs → ℚ`. -/
  b : Fin ineqs → ℚ
  /-- Objective vector `c : Fin dim → ℚ`. -/
  c : Fin dim → ℚ
  /-- Nonnegativity of `b`, making `slackDictionary A b c` feasible. -/
  rhs_nonneg : 0 ≤ b

namespace StandardLP

/-- The initial slack dictionary `slackDictionary lp.A lp.b lp.c`. -/
@[expose] def dict (lp : StandardLP) : Dictionary (Fin (lp.dim + lp.ineqs)) ℚ :=
  slackDictionary lp.A lp.b lp.c

/-- The rational primal feasible region `{x : Fin lp.dim → ℚ | 0 ≤ x ∧ lp.A *ᵥ x ≤ lp.b}`. -/
@[expose] def feasibleSet (lp : StandardLP) : Set (Fin lp.dim → ℚ) :=
  {x | 0 ≤ x ∧ lp.A *ᵥ x ≤ lp.b}

/-- The real primal feasible region
`{y : Fin lp.dim → ℝ | 0 ≤ y ∧ lp.A.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤ (Rat.cast : ℚ → ℝ) ∘ lp.b}`. -/
@[expose] def realFeasibleSet (lp : StandardLP) : Set (Fin lp.dim → ℝ) :=
  {y | 0 ≤ y ∧ lp.A.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤ (Rat.cast : ℚ → ℝ) ∘ lp.b}

/-- The objective range `sup - inf` of `lp.c ⬝ᵥ x` (cast to `ℝ`) over `lp.feasibleSet`. -/
@[expose] noncomputable def objRange (lp : StandardLP) : ℝ :=
  sSup ((fun x : Fin lp.dim → ℚ => ((lp.c ⬝ᵥ x : ℚ) : ℝ)) '' lp.feasibleSet) -
    sInf ((fun x : Fin lp.dim → ℚ => ((lp.c ⬝ᵥ x : ℚ) : ℝ)) '' lp.feasibleSet)

/-- `lp.dict` is feasible. -/
@[simp]
theorem dict_feasible (lp : StandardLP) : lp.dict.Feasible :=
  (feasible_slackDictionary_iff lp.A lp.b lp.c).mpr lp.rhs_nonneg

/-- `lp.dict` represents the equational form `[A | 1] *ᵥ z = b`, `z ≥ 0`. -/
theorem dict_represents (lp : StandardLP) :
    lp.dict.Represents (slackMatrix lp.A) lp.b (Fin.append lp.c 0) :=
  slackDictionary_represents lp.A lp.b lp.c

/-- The origin `0` lies in `lp.feasibleSet`. -/
@[simp]
theorem zero_mem_feasibleSet (lp : StandardLP) : (0 : Fin lp.dim → ℚ) ∈ lp.feasibleSet :=
  ⟨le_rfl, by simpa using lp.rhs_nonneg⟩

/-- Every point `z ∈ lp.dict.feasibleSet` is `withSlack lp.A lp.b x` for a primal feasible
point `x ∈ lp.feasibleSet`. -/
theorem exists_primal_of_mem_dict_feasibleSet (lp : StandardLP)
    {z : Fin (lp.dim + lp.ineqs) → ℚ} (hz : z ∈ lp.dict.feasibleSet) :
    ∃ x ∈ lp.feasibleSet, z = withSlack lp.A lp.b x := by
  have hsol : (slackDictionary lp.A lp.b lp.c).IsSolution z :=
    ((Dictionary.mem_feasibleSet _).mp hz).1
  have hzx := eq_withSlack_of_isSolution lp.A lp.b lp.c hsol
  exact ⟨fun j => z (Fin.castAdd lp.ineqs j),
    (withSlack_mem_feasibleSet_iff lp.A lp.b lp.c _).mp (hzx ▸ hz), hzx⟩

/-- If the rational primal feasible region `lp.feasibleSet` is bounded above (so every feasible
point lies in a box `[0, u]`), then the full primal-plus-slack dictionary feasible region
`lp.dict.feasibleSet` is also bounded above in every coordinate. -/
theorem bddAbove_dict_feasibleSet (lp : StandardLP) (hb : BddAbove lp.feasibleSet) :
    BddAbove lp.dict.feasibleSet := by
  obtain ⟨u, hu⟩ := hb
  refine ⟨Fin.append u (fun i => lp.b i + ∑ j : Fin lp.dim, |lp.A i j| * u j), fun z hz => ?_⟩
  obtain ⟨x, hx, rfl⟩ := lp.exists_primal_of_mem_dict_feasibleSet hz
  have hxu : x ≤ u := hu hx
  intro k
  induction k using Fin.addCases with
  | left j =>
    rw [withSlack_castAdd, Fin.append_left]
    exact hxu j
  | right i =>
    rw [withSlack_natAdd, Fin.append_right]
    simp only [Matrix.mulVec, dotProduct]
    have hsum : -(∑ j : Fin lp.dim, lp.A i j * x j) ≤ ∑ j : Fin lp.dim, |lp.A i j| * u j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have hx0 : 0 ≤ x j := hx.1 j
      calc
        -(lp.A i j * x j) = -lp.A i j * x j := by ring
        _ ≤ |lp.A i j| * x j := mul_le_mul_of_nonneg_right (neg_le_abs _) hx0
        _ ≤ |lp.A i j| * u j := mul_le_mul_of_nonneg_left (hxu j) (abs_nonneg _)
    linarith

/-- A bounded rational primal feasible region implies a bounded objective image on
`lp.dict.feasibleSet`. -/
theorem bddAbove_dict_value (lp : StandardLP) (hb : BddAbove lp.feasibleSet) :
    BddAbove (lp.dict.value '' lp.dict.feasibleSet) := by
  obtain ⟨u, hu⟩ := hb
  refine ⟨∑ j : Fin lp.dim, |lp.c j| * u j, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, rfl⟩ := lp.exists_primal_of_mem_dict_feasibleSet hz
  have hxu : x ≤ u := hu hx
  change (slackDictionary lp.A lp.b lp.c).value (withSlack lp.A lp.b x) ≤ _
  rw [value_withSlack, dotProduct]
  refine Finset.sum_le_sum fun j _ => ?_
  calc
    lp.c j * x j ≤ |lp.c j| * x j := mul_le_mul_of_nonneg_right (le_abs_self _) (hx.1 j)
    _ ≤ |lp.c j| * u j := mul_le_mul_of_nonneg_left (hxu j) (abs_nonneg _)

end StandardLP

/-! ### Exact affine reduction from regular rational H-polytopes to standard-form LPs -/

noncomputable section PolytopeReduction

private def finEquivOfNcard {α : Type*} {s : Set α} [Finite s] {n : ℕ}
    (h : s.ncard = n) : Fin n ≃ s :=
  letI : Fintype s := Fintype.ofFinite s
  (Fintype.equivFinOfCardEq
    (by rwa [Set.ncard_eq_toFinset_card', Set.toFinset_card] at h)).symm

private theorem exists_active_linearEquiv (poly : RationalHPolytope) (reg : poly.sys.IsRegular)
    (v : poly.V) :
    ∃ (actRow : Fin poly.dimension ≃ poly.sys.active v.val)
      (eL : poly.Space ≃ₗ[ℝ] (Fin poly.dimension → ℝ)),
      ∀ x j, eL x j = poly.sys.normal (actRow j).val x := by
  classical
  have hdim : poly.dimension = finrank ℝ poly.Space := reg.dim_body poly.nonempty
  have hcard : (poly.sys.active v.val).ncard = poly.dimension :=
    hdim ▸ (reg.vertex_card v.property.1).mp v.property
  let actRow : Fin poly.dimension ≃ poly.sys.active v.val := finEquivOfNcard hcard
  let L : poly.Space →ₗ[ℝ] (Fin poly.dimension → ℝ) :=
    LinearMap.pi fun j => poly.sys.normal (actRow j).val
  have hsurj : Function.Surjective L := by
    intro y
    obtain ⟨x, hx⟩ := reg v.val v.property.1
      (fun r => if hr : r ∈ poly.sys.active v.val then y (actRow.symm ⟨r, hr⟩) else 0)
    refine ⟨x, funext fun j => ?_⟩
    have hj := hx (actRow j).val (actRow j).property
    simpa [L, dite_eq_left (actRow j).property] using hj
  have hfr : finrank ℝ poly.Space = finrank ℝ (Fin poly.dimension → ℝ) := by
    rw [Module.finrank_fin_fun, ← hdim]
  have hinj : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mpr hsurj
  exact ⟨actRow, LinearEquiv.ofBijective L ⟨hinj, hsurj⟩, fun _ _ => rfl⟩

private theorem ratMatrix_mulVec_equivFun {m : ℕ} {poly : RationalHPolytope}
    (bFin : Basis (Fin poly.dimension) ℝ poly.Space)
    (qNormal : poly.Row → Fin poly.dimension → ℚ)
    (hqN : ∀ row k, (qNormal row k : ℝ) = poly.sys.normal row (bFin k))
    (rows : Fin m → poly.Row) (x : poly.Space) (i : Fin m) :
    ((Matrix.of fun j k => qNormal (rows j) k).map (Rat.cast : ℚ → ℝ) *ᵥ bFin.equivFun x) i =
      poly.sys.normal (rows i) x := by
  conv_rhs => rw [← bFin.sum_equivFun x]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, map_sum, map_smul,
    smul_eq_mul, hqN]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem ratMatrix_det_ne_zero {d : ℕ} {Space : Type*} [AddCommGroup Space] [Module ℝ Space]
    (bFin : Basis (Fin d) ℝ Space) (eL : Space ≃ₗ[ℝ] (Fin d → ℝ)) (M : Matrix (Fin d) (Fin d) ℚ)
    (hMmul : ∀ x : Space, M.map (Rat.cast : ℚ → ℝ) *ᵥ bFin.equivFun x = eL x) :
    M.det ≠ 0 := by
  let N_real : Matrix (Fin d) (Fin d) ℝ :=
    LinearMap.toMatrix' (bFin.equivFun.toLinearMap.comp eL.symm.toLinearMap)
  have hMN : M.map (Rat.cast : ℚ → ℝ) * N_real = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro y
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hN : N_real *ᵥ y = bFin.equivFun (eL.symm y) := by simp [N_real]
    rw [hN, hMmul, eL.apply_symm_apply]
  intro h0
  have h1 := congrArg Matrix.det hMN
  have hmap : (M.map (Rat.cast : ℚ → ℝ)).det = ((M.det : ℚ) : ℝ) :=
    (RingHom.map_det (Rat.castHom ℝ) M).symm
  rw [Matrix.det_mul, hmap, h0, Rat.cast_zero, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

private theorem rat_nonsing_inv_mul_cast {d : ℕ} {M : Matrix (Fin d) (Fin d) ℚ}
    (hdet : M.det ≠ 0) :
    M⁻¹.map (Rat.cast : ℚ → ℝ) * M.map (Rat.cast : ℚ → ℝ) = 1 := by
  have hmul : (M⁻¹ * M).map (Rat.castHom ℝ) =
      M⁻¹.map (Rat.castHom ℝ) * M.map (Rat.castHom ℝ) := Matrix.map_mul
  have hone : (1 : Matrix (Fin d) (Fin d) ℚ).map (Rat.castHom ℝ) = 1 :=
    Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _)
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), hone] at hmul
  exact hmul.symm

private theorem exists_activeRatMatrix {poly : RationalHPolytope} {v : poly.V}
    (bFin : Basis (Fin poly.dimension) ℝ poly.Space)
    (qNormal : poly.Row → Fin poly.dimension → ℚ)
    (hqN : ∀ row k, (qNormal row k : ℝ) = poly.sys.normal row (bFin k))
    (actRow : Fin poly.dimension ≃ poly.sys.active v.val)
    (eL : poly.Space ≃ₗ[ℝ] (Fin poly.dimension → ℝ))
    (heL : ∀ x j, eL x j = poly.sys.normal (actRow j).val x) :
    ∃ M : Matrix (Fin poly.dimension) (Fin poly.dimension) ℚ,
      (∀ x : poly.Space, (M.map (Rat.cast : ℚ → ℝ)) *ᵥ bFin.equivFun x = eL x) ∧ M.det ≠ 0 := by
  let M : Matrix (Fin poly.dimension) (Fin poly.dimension) ℚ :=
    Matrix.of fun j k => qNormal (actRow j).val k
  have hMmul : ∀ x : poly.Space, (M.map (Rat.cast : ℚ → ℝ)) *ᵥ bFin.equivFun x = eL x :=
    fun x => funext fun j =>
      (ratMatrix_mulVec_equivFun bFin qNormal hqN (fun j => (actRow j).val) x j).trans
        (heL x j).symm
  exact ⟨M, hMmul, ratMatrix_det_ne_zero bFin eL M hMmul⟩

private theorem exists_rat_basisCoord_of_vertex (poly : RationalHPolytope)
    (reg : poly.sys.IsRegular) (bFin : Basis (Fin poly.dimension) ℝ poly.Space)
    (qNormal : poly.Row → Fin poly.dimension → ℚ)
    (hqN : ∀ row k, (qNormal row k : ℝ) = poly.sys.normal row (bFin k))
    (qRhs : poly.Row → ℚ) (hqR : ∀ row, (qRhs row : ℝ) = poly.sys.rhs row) (v : poly.V) :
    ∃ q : Fin poly.dimension → ℚ, ∀ k, (q k : ℝ) = bFin.equivFun v.val k := by
  obtain ⟨actRow, eL, heL⟩ := exists_active_linearEquiv poly reg v
  obtain ⟨M, hMmul, hdetQ⟩ := exists_activeRatMatrix bFin qNormal hqN actRow eL heL
  let r : Fin poly.dimension → ℚ := fun j => qRhs (actRow j).val
  refine ⟨M⁻¹ *ᵥ r, fun k => ?_⟩
  have hMr : (M.map (Rat.cast : ℚ → ℝ)) *ᵥ bFin.equivFun v.val = fun j => (r j : ℝ) := by
    rw [hMmul]
    ext j
    rw [heL v.val j]
    exact ((actRow j).property).trans (hqR _).symm
  have hcast : (fun k => ((M⁻¹ *ᵥ r) k : ℝ)) =
      (M⁻¹.map (Rat.cast : ℚ → ℝ)) *ᵥ (fun j => (r j : ℝ)) := by
    ext j; simp [Matrix.mulVec, dotProduct]
  have heq : (fun k => ((M⁻¹ *ᵥ r) k : ℝ)) = bFin.equivFun v.val := by
    rw [hcast, ← hMr, Matrix.mulVec_mulVec, rat_nonsing_inv_mul_cast hdetQ, Matrix.one_mulVec]
  exact congrFun heq k

/-- An exact affine identification of a regular `RationalHPolytope` `poly` anchored at a vertex `v₀`
with a standard-form rational inequality system `0 ≤ x ∧ A *ᵥ x ≤ b` (`0 < b`) of dimension
`d = poly.dimension` and `m = poly.facetCount - poly.dimension` (`d + m = poly.facetCount`). -/
structure PolytopeLP (poly : RationalHPolytope) (reg : poly.sys.IsRegular) (v₀ : poly.V) where
  /-- Number of inequality constraints `m = poly.facetCount - poly.dimension`. -/
  ineqs : ℕ
  /-- Exact facet count identity `poly.dimension + ineqs = poly.facetCount`. -/
  dim_add_ineqs : poly.dimension + ineqs = poly.facetCount
  /-- Rational constraint matrix `A : Matrix (Fin ineqs) (Fin poly.dimension) ℚ`. -/
  A : Matrix (Fin ineqs) (Fin poly.dimension) ℚ
  /-- Strictly positive rational right-hand side `b : Fin ineqs → ℚ`. -/
  b : Fin ineqs → ℚ
  /-- Strict positivity `0 < b i`, ensuring nondegenerate initial feasibility at `0`. -/
  b_pos : ∀ i, 0 < b i
  /-- Linear equivalence sending the `d` active normals at `v₀` to the coordinate projections. -/
  eL : poly.Space ≃ₗ[ℝ] (Fin poly.dimension → ℝ)
  /-- Bijection between LP variables `Fin (d + m)` (primal then slack) and `poly.sys.used`. -/
  rowOfVar : Fin (poly.dimension + ineqs) ≃ poly.sys.used
  /-- Membership in `poly.body` matches `0 ≤ y ∧ A *ᵥ y ≤ b` under `y ↦ v₀ + eL.symm y`. -/
  mem_body_iff : ∀ y : Fin poly.dimension → ℝ,
    v₀.val + eL.symm y ∈ poly.body ↔
      0 ≤ y ∧ A.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤ (Rat.cast : ℚ → ℝ) ∘ b
  /-- Primal variable `j` vanishing matches activity of its corresponding row at
  `v₀ + eL.symm y`. -/
  active_castAdd_iff : ∀ (y : Fin poly.dimension → ℝ) (j : Fin poly.dimension),
    (rowOfVar (Fin.castAdd ineqs j)).val ∈ poly.sys.active (v₀.val + eL.symm y) ↔ y j = 0
  /-- Slack variable `i` vanishing matches activity of its corresponding row at
  `v₀ + eL.symm y`. -/
  active_natAdd_iff : ∀ (y : Fin poly.dimension → ℝ) (i : Fin ineqs),
    (rowOfVar (Fin.natAdd poly.dimension i)).val ∈ poly.sys.active (v₀.val + eL.symm y) ↔
      (A.map (Rat.cast : ℚ → ℝ) *ᵥ y) i = (b i : ℝ)
  /-- Every vertex of `poly` corresponds to a rational feasible point of `0 ≤ x ∧ A *ᵥ x ≤ b`. -/
  exists_rat_coord : ∀ v : poly.V, ∃ x : Fin poly.dimension → ℚ,
    0 ≤ x ∧ A *ᵥ x ≤ b ∧ v₀.val + eL.symm ((Rat.cast : ℚ → ℝ) ∘ x) = v.val

namespace PolytopeLP

variable {poly : RationalHPolytope} {reg : poly.sys.IsRegular} {v₀ : poly.V}
  (P : PolytopeLP poly reg v₀)

/-- Map coordinates `y : Fin poly.dimension → ℝ` into `poly.Space`. -/
@[expose] def toSpace (y : Fin poly.dimension → ℝ) : poly.Space := v₀.val + P.eL.symm y

/-- Map a point `x : poly.Space` into LP coordinates `Fin poly.dimension → ℝ`. -/
@[expose] def ofSpace (x : poly.Space) : Fin poly.dimension → ℝ := P.eL (x - v₀.val)

@[simp, scoped grind =]
theorem toSpace_zero : P.toSpace 0 = v₀.val := by simp [toSpace]

@[simp, scoped grind =]
theorem ofSpace_toSpace (y : Fin poly.dimension → ℝ) : P.ofSpace (P.toSpace y) = y := by
  simp [toSpace, ofSpace]

@[simp, scoped grind =]
theorem toSpace_ofSpace (x : poly.Space) : P.toSpace (P.ofSpace x) = x := by
  simp [toSpace, ofSpace]

/-- The `StandardLP` obtained from `P` with rational objective `c : Fin poly.dimension → ℚ`. -/
@[expose] def toStandardLP (c : Fin poly.dimension → ℚ) : StandardLP where
  dim := poly.dimension
  ineqs := P.ineqs
  A := P.A
  b := P.b
  c := c
  rhs_nonneg := fun i => (P.b_pos i).le

@[simp, scoped grind =]
theorem toStandardLP_dim (c : Fin poly.dimension → ℚ) :
    (P.toStandardLP c).dim = poly.dimension := rfl

@[simp, scoped grind =]
theorem toStandardLP_ineqs (c : Fin poly.dimension → ℚ) :
    (P.toStandardLP c).ineqs = P.ineqs := rfl

/-- Primal point `x : Fin poly.dimension → ℚ` read from a dictionary `D`. -/
@[expose] def primalOf (D : Dictionary (Fin (poly.dimension + P.ineqs)) ℚ) :
    Fin poly.dimension → ℚ :=
  fun j => D.basicSolution (Fin.castAdd P.ineqs j)

/-- A rational point is feasible for `P.toStandardLP c` iff its image under `toSpace` lies in
`poly.body`. -/
theorem mem_feasibleSet_iff (c : Fin poly.dimension → ℚ) (x : Fin poly.dimension → ℚ) :
    x ∈ (P.toStandardLP c).feasibleSet ↔ P.toSpace ((Rat.cast : ℚ → ℝ) ∘ x) ∈ poly.body := by
  rw [toSpace, P.mem_body_iff]
  have hmul : P.A.map (Rat.cast : ℚ → ℝ) *ᵥ ((Rat.cast : ℚ → ℝ) ∘ x) =
      (Rat.cast : ℚ → ℝ) ∘ (P.A *ᵥ x) := by
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [hmul]
  constructor
  · rintro ⟨h0, hA⟩
    exact ⟨fun j => Rat.cast_nonneg.mpr (h0 j), fun i => Rat.cast_le.mpr (hA i)⟩
  · rintro ⟨h0, hA⟩
    exact ⟨fun j => Rat.cast_nonneg.mp (h0 j), fun i => Rat.cast_le.mp (hA i)⟩

/-- Every nonbasic variable `k ∈ D.basisᶜ` of a feasible dictionary `D` equivalent to
`(P.toStandardLP c).dict` activates the corresponding row `P.rowOfVar k` at
`P.toSpace (Rat.cast ∘ P.primalOf D)`. -/
theorem rowOfVar_mem_active_of_notMem_basis {c : Fin poly.dimension → ℚ}
    {D : Dictionary (Fin (poly.dimension + P.ineqs)) ℚ}
    (heq : (P.toStandardLP c).dict.Equivalent D) {k : Fin (poly.dimension + P.ineqs)}
    (hk : k ∉ D.basis) :
    (P.rowOfVar k).val ∈ poly.sys.active (P.toSpace ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D)) := by
  have hsol : (slackDictionary P.A P.b c).IsSolution D.basicSolution :=
    (heq.isSolution_iff _).mpr D.isSolution_basicSolution
  have hz0 : D.basicSolution k = 0 := D.basicSolution_of_notMem hk
  induction k using Fin.addCases with
  | left j =>
    rw [toSpace, P.active_castAdd_iff]
    simp [primalOf, hz0]
  | right i =>
    rw [toSpace, P.active_natAdd_iff]
    have hrow := (isSolution_slackDictionary_iff P.A P.b c).mp hsol i
    rw [hz0] at hrow
    have hEqQ : (P.A *ᵥ P.primalOf D) i = P.b i := by
      have : P.b i - (P.A *ᵥ P.primalOf D) i = 0 := hrow.symm
      exact (sub_eq_zero.mp this).symm
    have hmul : (P.A.map (Rat.cast : ℚ → ℝ) *ᵥ ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D)) i =
        (((P.A *ᵥ P.primalOf D) i : ℚ) : ℝ) := by
      simp [Matrix.mulVec, dotProduct]
    rw [hmul, hEqQ]

/-- The image of a feasible dictionary `D` equivalent to `(P.toStandardLP c).dict` is a vertex of
`poly`. -/
theorem toSpace_primalOf_mem_extremePoints {c : Fin poly.dimension → ℚ}
    {D : Dictionary (Fin (poly.dimension + P.ineqs)) ℚ}
    (heq : (P.toStandardLP c).dict.Equivalent D) (hfeas : D.Feasible) :
    P.toSpace ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D) ∈ poly.body.extremePoints ℝ := by
  have hmemLP : P.primalOf D ∈ (P.toStandardLP c).feasibleSet := by
    have hspec := basicSolution_spec_of_equivalent P.A P.b c heq hfeas
    exact ⟨hspec.1, hspec.2.1⟩
  have hbody : P.toSpace ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D) ∈ poly.body :=
    (P.mem_feasibleSet_iff c _).mp hmemLP
  let nb : Finset (Fin (poly.dimension + P.ineqs)) := D.basisᶜ
  have hsub : (fun k => (P.rowOfVar k).val) '' (nb : Set _) ⊆
      poly.sys.active (P.toSpace ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D)) := by
    rintro _ ⟨k, hk, rfl⟩
    exact P.rowOfVar_mem_active_of_notMem_basis heq (Finset.mem_compl.mp hk)
  have hinj : Function.Injective (fun k => (P.rowOfVar k).val) :=
    Subtype.val_injective.comp P.rowOfVar.injective
  have hnb : #nb = poly.dimension := (card_basis_eq_of_equivalent_slack heq).2
  have hcardImg : ((fun k => (P.rowOfVar k).val) '' (nb : Set _)).ncard = #nb := by
    rw [hinj.injOn.ncard_image, Set.ncard_coe_finset]
  have hle0 : #nb ≤ (poly.sys.active (P.toSpace ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D))).ncard :=
    hcardImg ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  have hdim : poly.dimension = finrank ℝ poly.Space := reg.dim_body poly.nonempty
  have hloc := reg.dim_locus hbody Subset.rfl
  exact (reg.vertex_card hbody).mpr (by omega)

/-- The vertex of `poly` represented by a feasible dictionary `D` equivalent to
`(P.toStandardLP c).dict`. -/
@[expose] def vertexOf {c : Fin poly.dimension → ℚ}
    (D : Dictionary (Fin (poly.dimension + P.ineqs)) ℚ)
    (heq : (P.toStandardLP c).dict.Equivalent D) (hfeas : D.Feasible) : poly.V :=
  ⟨P.toSpace ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D),
    P.toSpace_primalOf_mem_extremePoints heq hfeas⟩

/-- The initial slack dictionary represents the base vertex `v₀`. -/
@[simp]
theorem vertexOf_dict (c : Fin poly.dimension → ℚ) :
    P.vertexOf (P.toStandardLP c).dict (.refl _) (P.toStandardLP c).dict_feasible = v₀ := by
  apply Subtype.ext
  have h0 : P.primalOf (P.toStandardLP c).dict = 0 := by
    ext j
    change (slackDictionary P.A P.b c).basicSolution (Fin.castAdd P.ineqs j) = 0
    exact (slackDictionary P.A P.b c).basicSolution_of_notMem
      (castAdd_notMem_slackDictionary_basis P.A P.b c j)
  change P.toSpace ((Rat.cast : ℚ → ℝ) ∘ P.primalOf (P.toStandardLP c).dict) = v₀.val
  rw [h0]
  have hcomp : ((Rat.cast : ℚ → ℝ) ∘ (0 : Fin poly.dimension → ℚ)) = 0 := by
    ext j; simp
  rw [hcomp, P.toSpace_zero]

/-- One feasible pivot moves by edge distance at most `1` in `faceGraph poly.body 1`. -/
theorem dist_le_one_of_feasiblePivot {c : Fin poly.dimension → ℚ}
    {D D' : Dictionary (Fin (poly.dimension + P.ineqs)) ℚ}
    (heq : (P.toStandardLP c).dict.Equivalent D) (hpiv : D.FeasiblePivot D') :
    poly.dist 1 (P.vertexOf D heq hpiv.1)
      (P.vertexOf D' (heq.trans hpiv.equivalent) hpiv.2.1) ≤ 1 := by
  let heq' := heq.trans hpiv.equivalent
  let u := P.vertexOf D heq hpiv.1
  let v := P.vertexOf D' heq' hpiv.2.1
  change poly.dist 1 u v ≤ 1
  by_cases huv : u = v
  · rw [huv, RationalHPolytope.dist, SimpleGraph.dist_self]
    exact Nat.zero_le 1
  refine (SimpleGraph.dist_eq_one_iff_adj.mpr ((poly.adj_iff reg).mpr ⟨huv, ?_⟩)).le
  let common : Finset (Fin (poly.dimension + P.ineqs)) := D.basisᶜ ∩ D'.basisᶜ
  have hsub : (fun k => (P.rowOfVar k).val) '' (common : Set _) ⊆
      poly.sys.active u.val ∩ poly.sys.active v.val := by
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨hk1, hk2⟩ := Finset.mem_inter.mp hk
    exact ⟨P.rowOfVar_mem_active_of_notMem_basis heq (Finset.mem_compl.mp hk1),
      P.rowOfVar_mem_active_of_notMem_basis heq' (Finset.mem_compl.mp hk2)⟩
  have hinj : Function.Injective (fun k => (P.rowOfVar k).val) :=
    Subtype.val_injective.comp P.rowOfVar.injective
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [hinj.injOn.ncard_image, Set.ncard_coe_finset] at hle
  dsimp [common] at hle
  have hcard := hpiv.card_compl_le_inter_add_one
  have hnb : #D.basisᶜ = poly.dimension := (card_basis_eq_of_equivalent_slack heq).2
  have hdim : poly.dimension = finrank ℝ poly.Space := reg.dim_body poly.nonempty
  omega

/-- Any `k`-step feasible pivot chain from `D` to `D'` has length at least the edge distance
between their represented vertices in `faceGraph poly.body 1`. -/
theorem dist_le_of_pivotChain {c : Fin poly.dimension → ℚ}
    {D D' : Dictionary (Fin (poly.dimension + P.ineqs)) ℚ} {k : ℕ}
    (heq : (P.toStandardLP c).dict.Equivalent D) (hfeas : D.Feasible)
    (hchain : D.PivotChain D' k) :
    poly.dist 1 (P.vertexOf D heq hfeas)
      (P.vertexOf D' (heq.trans hchain.equivalent) (hchain.feasible_right hfeas)) ≤ k := by
  obtain ⟨E, rfl, rfl, hE⟩ := hchain
  have hEqAt : ∀ i : Fin (k + 1), (P.toStandardLP c).dict.Equivalent (E i) := fun i => by
    induction i using Fin.induction with
    | zero => exact heq
    | succ j ih => exact ih.trans (hE j).equivalent
  have hFeasAt : ∀ i : Fin (k + 1), (E i).Feasible := fun i => by
    cases i using Fin.cases with
    | zero => exact hfeas
    | succ j => exact (hE j).2.1
  have hdist : ∀ i : Fin (k + 1),
      poly.dist 1 (P.vertexOf (E 0) (hEqAt 0) (hFeasAt 0))
        (P.vertexOf (E i) (hEqAt i) (hFeasAt i)) ≤ i.val := fun i => by
    induction i using Fin.induction with
    | zero => simp
    | succ j ih =>
      have htri := (poly.connected reg le_rfl).dist_triangle
        (u := P.vertexOf (E 0) (hEqAt 0) (hFeasAt 0))
        (v := P.vertexOf (E j.castSucc) (hEqAt j.castSucc) (hFeasAt j.castSucc))
        (w := P.vertexOf (E j.succ) (hEqAt j.succ) (hFeasAt j.succ))
      have hstep := P.dist_le_one_of_feasiblePivot (hEqAt j.castSucc) (hE j)
      exact htri.trans (Nat.add_le_add ih hstep)
  simpa using hdist (Fin.last k)

private theorem continuous_ofSpace : Continuous P.ofSpace :=
  P.eL.toLinearMap.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)

/-- The real feasible region of `P.toStandardLP c` is the affine image `P.ofSpace '' poly.body`. -/
theorem realFeasibleSet_eq_image (c : Fin poly.dimension → ℚ) :
    (P.toStandardLP c).realFeasibleSet = P.ofSpace '' poly.body := by
  refine Set.ext fun (y : Fin poly.dimension → ℝ) => ?_
  change (0 ≤ y ∧ P.A.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤ (Rat.cast : ℚ → ℝ) ∘ P.b) ↔ _
  rw [← P.mem_body_iff y]
  constructor
  · intro hy
    exact ⟨P.toSpace y, hy, P.ofSpace_toSpace y⟩
  · rintro ⟨x, hx, rfl⟩
    rwa [← toSpace, P.toSpace_ofSpace]

/-- The real feasible region of `P.toStandardLP c` is compact, via the affine correspondence with
the compact polytope `poly.body`. -/
theorem isCompact_realFeasibleSet (c : Fin poly.dimension → ℚ) :
    IsCompact (P.toStandardLP c).realFeasibleSet :=
  (P.realFeasibleSet_eq_image c).symm ▸ poly.compact.image P.continuous_ofSpace

/-- The rational primal feasible region of `P.toStandardLP c` is coordinatewise bounded above. -/
theorem bddAbove_feasibleSet (c : Fin poly.dimension → ℚ) :
    BddAbove (P.toStandardLP c).feasibleSet := by
  obtain ⟨R, -, hR⟩ := (P.isCompact_realFeasibleSet c).isBounded.exists_pos_norm_le
  obtain ⟨Q, hQ⟩ := exists_nat_gt R
  refine ⟨fun _ => (Q : ℚ), fun x hx j => ?_⟩
  have hy : ((Rat.cast : ℚ → ℝ) ∘ x) ∈ (P.toStandardLP c).realFeasibleSet := by
    rw [P.realFeasibleSet_eq_image c]
    exact ⟨P.toSpace ((Rat.cast : ℚ → ℝ) ∘ x), (P.mem_feasibleSet_iff c x).mp hx,
      P.ofSpace_toSpace _⟩
  have hj : |(x j : ℝ)| ≤ R :=
    (Real.norm_eq_abs (x j : ℝ) ▸ norm_le_pi_norm ((Rat.cast : ℚ → ℝ) ∘ x) j).trans (hR _ hy)
  exact Rat.cast_le.mp (((le_abs_self _).trans (hj.trans hQ.le)).trans_eq (Rat.cast_natCast Q).symm)

/-- The full primal-plus-slack dictionary feasible region of `P.toStandardLP c` is coordinatewise
bounded above. -/
theorem bddAbove_dict_feasibleSet (c : Fin poly.dimension → ℚ) :
    BddAbove (P.toStandardLP c).dict.feasibleSet :=
  (P.toStandardLP c).bddAbove_dict_feasibleSet (P.bddAbove_feasibleSet c)

/-- The objective of `P.toStandardLP c` is bounded above on its feasible set. -/
theorem bddAbove_dict_value (c : Fin poly.dimension → ℚ) :
    BddAbove ((P.toStandardLP c).dict.value '' (P.toStandardLP c).dict.feasibleSet) :=
  (P.toStandardLP c).bddAbove_dict_value (P.bddAbove_feasibleSet c)

/-- Rational objective approximation: for any `obj : poly.Objective` and tolerance `δ > 0`, there
is a rational objective `c : Fin poly.dimension → ℚ` whose value on `P.toSpace y` agrees with
`obj.lin (P.toSpace y) - obj.lin v₀.val` within `δ` across the entire body `poly.body`. -/
theorem exists_rat_objective (obj : poly.Objective) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : Fin poly.dimension → ℚ, ∀ y : Fin poly.dimension → ℝ, P.toSpace y ∈ poly.body →
      |∑ j : Fin poly.dimension, (c j : ℝ) * y j - (obj.lin (P.toSpace y) - obj.lin v₀.val)| ≤
        δ := by
  obtain ⟨R, hRpos, hR⟩ := (poly.compact.image P.continuous_ofSpace).isBounded.exists_pos_norm_le
  let u : Fin poly.dimension → ℝ := fun j => obj.lin (P.eL.symm (Pi.single j 1))
  let eps : ℝ := δ / ((poly.dimension + 1 : ℝ) * R)
  have heps : 0 < eps := by positivity
  have hcEx : ∀ j : Fin poly.dimension, ∃ q : ℚ, |(q : ℝ) - u j| ≤ eps := fun j => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show u j - eps < u j + eps by linarith)
    exact ⟨q, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  choose c hc using hcEx
  refine ⟨c, fun y hy => ?_⟩
  have hlin : obj.lin (P.toSpace y) - obj.lin v₀.val = ∑ j : Fin poly.dimension, u j * y j := by
    rw [toSpace, map_add, add_sub_cancel_left]
    conv_lhs => rw [show y = ∑ j : Fin poly.dimension, y j • Pi.single j (1 : ℝ) by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [map_sum, map_smul, smul_eq_mul, u]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hlin, ← Finset.sum_sub_distrib]
  have hyBound : ∀ j : Fin poly.dimension, |y j| ≤ R := fun j =>
    (Real.norm_eq_abs (y j) ▸ norm_le_pi_norm y j).trans
      (hR y ⟨P.toSpace y, hy, P.ofSpace_toSpace y⟩)
  calc
    |∑ j : Fin poly.dimension, ((c j : ℝ) * y j - u j * y j)| ≤
        ∑ j : Fin poly.dimension, |(c j : ℝ) * y j - u j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin poly.dimension, |(c j : ℝ) - u j| * |y j| := by
        refine Finset.sum_congr rfl fun j _ => by rw [← sub_mul, abs_mul]
    _ ≤ ∑ _ : Fin poly.dimension, eps * R :=
        Finset.sum_le_sum fun j _ => mul_le_mul (hc j) (hyBound j) (abs_nonneg _) heps.le
    _ = (poly.dimension : ℝ) * (eps * R) := by simp
    _ ≤ (poly.dimension + 1 : ℝ) * (eps * R) := by gcongr; linarith
    _ = δ := by dsimp [eps]; field_simp

private theorem exists_of_slacks {poly : RationalHPolytope} {reg : poly.sys.IsRegular}
    {v₀ : poly.V} {ineqs : ℕ} (hsub : poly.sys.active v₀.val ⊆ poly.sys.used)
    (hdimAdd : poly.dimension + ineqs = poly.facetCount)
    (actRow : Fin poly.dimension ≃ poly.sys.active v₀.val)
    (remRow : Fin ineqs ≃ ↑(poly.sys.used \ poly.sys.active v₀.val))
    (eL : poly.Space ≃ₗ[ℝ] (Fin poly.dimension → ℝ))
    (A : Matrix (Fin ineqs) (Fin poly.dimension) ℚ) (b : Fin ineqs → ℚ)
    (hActSlack : ∀ (y : Fin poly.dimension → ℝ) (j : Fin poly.dimension),
      poly.sys.normal (actRow j).val (v₀.val + eL.symm y) - poly.sys.rhs (actRow j).val = y j)
    (hRemSlack : ∀ (y : Fin poly.dimension → ℝ) (i : Fin ineqs),
      poly.sys.normal (remRow i).val (v₀.val + eL.symm y) - poly.sys.rhs (remRow i).val =
        (b i : ℝ) - (A.map (Rat.cast : ℚ → ℝ) *ᵥ y) i)
    (hRatCoord : ∀ v : poly.V, ∃ x : Fin poly.dimension → ℚ,
      v₀.val + eL.symm ((Rat.cast : ℚ → ℝ) ∘ x) = v.val) :
    Nonempty (PolytopeLP poly reg v₀) := by
  classical
  have hbPos : ∀ i : Fin ineqs, 0 < b i := fun i => by
    have h0 := hRemSlack 0 i
    simp only [map_zero, add_zero, Matrix.mulVec_zero, Pi.zero_apply, sub_zero] at h0
    exact Rat.cast_pos.mp (h0 ▸ sub_pos.mpr
      (lt_of_le_of_ne (v₀.property.1 (remRow i).val) (Ne.symm (remRow i).property.2)))
  have hmem : ∀ y : Fin poly.dimension → ℝ, v₀.val + eL.symm y ∈ poly.body ↔
      0 ≤ y ∧ A.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤ (Rat.cast : ℚ → ℝ) ∘ b := fun y =>
    ⟨fun hy => ⟨fun j => hActSlack y j ▸ sub_nonneg.mpr (hy (actRow j).val),
      fun i => sub_nonneg.mp (hRemSlack y i ▸ sub_nonneg.mpr (hy (remRow i).val))⟩,
     fun ⟨hy0, hyA⟩ =>
      InequalitySystem.deletion poly.sys.used Subset.rfl poly.nonempty fun r hr => by
      by_cases hact : r ∈ poly.sys.active v₀.val
      · let j := actRow.symm ⟨r, hact⟩
        simpa [j, sub_nonneg] using (hy0 j : 0 ≤ y j).trans_eq (hActSlack y j).symm
      · let i := remRow.symm ⟨r, hr, hact⟩
        simpa [i, sub_nonneg] using (sub_nonneg.mpr (hyA i)).trans_eq (hRemSlack y i).symm⟩
  let rowOfVar :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr actRow remRow)).trans
      ((Equiv.Set.union disjoint_sdiff_self_right).symm.trans
        (Equiv.subtypeEquivRight (Set.ext_iff.mp (Set.union_sdiff_cancel hsub))))
  refine ⟨{
    ineqs := ineqs, dim_add_ineqs := hdimAdd, A := A, b := b, b_pos := hbPos, eL := eL,
    rowOfVar := rowOfVar, mem_body_iff := hmem,
    active_castAdd_iff := fun y j => by
      rw [show (rowOfVar (Fin.castAdd ineqs j)).val = (actRow j).val by
        simp [rowOfVar, Equiv.Set.union, Equiv.Set.union'], InequalitySystem.active,
        Set.mem_ofPred_eq, ← sub_eq_zero, hActSlack],
    active_natAdd_iff := fun y i => by
      rw [show (rowOfVar (Fin.natAdd poly.dimension i)).val = (remRow i).val by
        simp [rowOfVar, Equiv.Set.union, Equiv.Set.union'], InequalitySystem.active,
        Set.mem_ofPred_eq, ← sub_eq_zero, hRemSlack, sub_eq_zero, eq_comm],
    exists_rat_coord := fun v => by
      obtain ⟨x, hvEq⟩ := hRatCoord v
      obtain ⟨h0, hA⟩ := (hmem _).mp (hvEq.symm ▸ v.property.1)
      exact ⟨x, fun j => (Rat.cast_nonneg (K := ℝ)).mp (h0 j), fun i =>
        (Rat.cast_le (K := ℝ)).mp (by simpa [Matrix.mulVec, dotProduct] using hA i), hvEq⟩ }⟩

/-- Construct `PolytopeLP poly reg v₀` for any regular `RationalHPolytope` and vertex `v₀`. -/
theorem exists_of_regular (poly : RationalHPolytope) (reg : poly.sys.IsRegular)
    (v₀ : poly.V) : Nonempty (PolytopeLP poly reg v₀) := by
  classical
  have hdim : poly.dimension = finrank ℝ poly.Space := reg.dim_body poly.nonempty
  have hfac : poly.facetCount = poly.sys.used.ncard := reg.ncard_facets
  have hsub : poly.sys.active v₀.val ⊆ poly.sys.used := fun r hr => ⟨v₀.val, v₀.property.1, hr⟩
  have hactCard : (poly.sys.active v₀.val).ncard = poly.dimension :=
    hdim ▸ (reg.vertex_card v₀.property.1).mp v₀.property
  have hleDim : poly.dimension ≤ poly.facetCount :=
    hfac ▸ hactCard ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
  let ineqs := poly.facetCount - poly.dimension
  obtain ⟨actRow, eL, heL⟩ := exists_active_linearEquiv poly reg v₀
  let remRow : Fin ineqs ≃ ↑(poly.sys.used \ poly.sys.active v₀.val) :=
    finEquivOfNcard (by rw [Set.ncard_sdiff hsub (Set.toFinite _), ← hfac, hactCard])
  let : Fintype poly.Coord := @Fintype.ofFinite _ (Module.Finite.finite_basis poly.basis)
  let coordEquiv : Fin poly.dimension ≃ poly.Coord :=
    (Fintype.equivFinOfCardEq (by rw [hdim, Module.finrank_eq_card_basis poly.basis])).symm
  let bFin : Basis (Fin poly.dimension) ℝ poly.Space := poly.basis.reindex coordEquiv.symm
  choose qNormal hqN using fun row k => poly.rationalNormal row (coordEquiv k)
  choose qRhs hqR using poly.rationalRhs
  have hqN' : ∀ row k, (qNormal row k : ℝ) = poly.sys.normal row (bFin k) := fun row k => by
    simpa [bFin, Basis.reindex_apply] using (hqN row k).symm
  obtain ⟨M, hMmul, hdetQ⟩ := exists_activeRatMatrix bFin qNormal hqN' actRow eL heL
  have hreprSymm (y : Fin poly.dimension → ℝ) :
      bFin.equivFun (eL.symm y) = M⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ y := by
    simpa [Matrix.mulVec_mulVec, rat_nonsing_inv_mul_cast hdetQ] using
      congrArg (M⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ ·) (hMmul (eL.symm y))
  obtain ⟨q₀, hq₀⟩ :=
    exists_rat_basisCoord_of_vertex poly reg bFin qNormal hqN' qRhs (fun r => (hqR r).symm) v₀
  let N : Matrix (Fin ineqs) (Fin poly.dimension) ℚ :=
    Matrix.of fun i k => qNormal (remRow i).val k
  have hNmul x i := ratMatrix_mulVec_equivFun bFin qNormal hqN' (fun i => (remRow i).val) x i
  let A : Matrix (Fin ineqs) (Fin poly.dimension) ℚ := -(N * M⁻¹)
  let b : Fin ineqs → ℚ := N *ᵥ q₀ - fun i => qRhs (remRow i).val
  refine exists_of_slacks hsub (Nat.add_sub_of_le hleDim) actRow remRow eL A b ?_ ?_ ?_
  · intro y j
    rw [map_add, (actRow j).property, ← heL (eL.symm y) j, eL.apply_symm_apply, add_sub_cancel_left]
  · intro y i
    have hbCast : (b i : ℝ) =
        poly.sys.normal (remRow i).val v₀.val - poly.sys.rhs (remRow i).val := by
      simpa [b, N, Matrix.mulVec, dotProduct, hq₀, hqR] using
        congrArg (· - poly.sys.rhs (remRow i).val) (hNmul v₀.val i)
    rw [map_add, hbCast, show A.map (Rat.cast : ℚ → ℝ) =
        -(N.map (Rat.cast : ℚ → ℝ) * M⁻¹.map (Rat.cast : ℚ → ℝ)) by
        simpa [A, Matrix.map_neg] using Matrix.map_mul (L := N) (M := M⁻¹) (f := Rat.castHom ℝ),
      Matrix.neg_mulVec, Pi.neg_apply, ← Matrix.mulVec_mulVec, ← hreprSymm y, hNmul]
    ring
  · intro v
    obtain ⟨qv, hqv⟩ :=
      exists_rat_basisCoord_of_vertex poly reg bFin qNormal hqN' qRhs (fun r => (hqR r).symm) v
    refine ⟨M *ᵥ (qv - q₀), ?_⟩
    rw [show ((Rat.cast : ℚ → ℝ) ∘ (M *ᵥ (qv - q₀))) = eL (v.val - v₀.val) from
      funext fun j => by simp [← hMmul (v.val - v₀.val), Matrix.mulVec, dotProduct, hqv, hq₀],
      eL.symm_apply_apply, add_sub_cancel]

/-- Two-sided objective-range bound when a rational objective `c` approximates `obj.lin` within
`δ` across `poly.body`. -/
theorem objRange_bounds_of_approx {poly : RationalHPolytope} {reg : poly.sys.IsRegular}
    {obj : poly.Objective} (P : PolytopeLP poly reg obj.low) {c : Fin poly.dimension → ℚ}
    {δ : ℝ} (happrox : ∀ y : Fin poly.dimension → ℝ, P.toSpace y ∈ poly.body →
      |∑ j : Fin poly.dimension, (c j : ℝ) * y j - (obj.lin (P.toSpace y) - obj.lin obj.low.val)| ≤
        δ) :
    let lp := P.toStandardLP c
    let R := obj.lin obj.high.val - obj.lin obj.low.val
    R - 2 * δ ≤ lp.objRange ∧ lp.objRange ≤ R + 2 * δ := by
  intro lp R
  let S : Set ℝ := (fun x : Fin poly.dimension → ℚ => ((c ⬝ᵥ x : ℚ) : ℝ)) '' lp.feasibleSet
  have hS_ne : S.Nonempty := ⟨0, 0, lp.zero_mem_feasibleSet, by simp⟩
  have hS_bounds : ∀ v ∈ S, -δ ≤ v ∧ v ≤ R + δ := by
    rintro _ ⟨x, hx, rfl⟩
    have hbody : P.toSpace ((Rat.cast : ℚ → ℝ) ∘ x) ∈ poly.body :=
      (P.mem_feasibleSet_iff c x).mp hx
    have ha := abs_le.mp (happrox ((Rat.cast : ℚ → ℝ) ∘ x) hbody)
    have hbd := obj.bounds _ hbody
    have hdot : ∑ j : Fin poly.dimension, (c j : ℝ) * (((Rat.cast : ℚ → ℝ) ∘ x) j) =
        ((c ⬝ᵥ x : ℚ) : ℝ) := by simp [dotProduct]
    rw [hdot] at ha
    exact ⟨by linarith, by linarith⟩
  have hBddA : BddAbove S := ⟨R + δ, fun v hv => (hS_bounds v hv).2⟩
  have hBddB : BddBelow S := ⟨-δ, fun v hv => (hS_bounds v hv).1⟩
  obtain ⟨xHi, hxHi0, hxHiA, hxHiEq⟩ := P.exists_rat_coord obj.high
  have hHiMem : ((c ⬝ᵥ xHi : ℚ) : ℝ) ∈ S := ⟨xHi, ⟨hxHi0, hxHiA⟩, rfl⟩
  have hHiBody : P.toSpace ((Rat.cast : ℚ → ℝ) ∘ xHi) ∈ poly.body := by
    rw [PolytopeLP.toSpace, hxHiEq]; exact obj.high.property.1
  have hHiApprox := abs_le.mp (happrox ((Rat.cast : ℚ → ℝ) ∘ xHi) hHiBody)
  have hdotHi : ∑ j : Fin poly.dimension, (c j : ℝ) * (((Rat.cast : ℚ → ℝ) ∘ xHi) j) =
      ((c ⬝ᵥ xHi : ℚ) : ℝ) := by simp [dotProduct]
  rw [hdotHi, PolytopeLP.toSpace, hxHiEq] at hHiApprox
  have hZeroMem : (0 : ℝ) ∈ S := ⟨0, lp.zero_mem_feasibleSet, by simp⟩
  have hSupGe : R - δ ≤ sSup S := (by linarith : R - δ ≤ ((c ⬝ᵥ xHi : ℚ) : ℝ)).trans
    (le_csSup hBddA hHiMem)
  have hSupLe : sSup S ≤ R + δ := csSup_le hS_ne fun v hv => (hS_bounds v hv).2
  have hInfLe : sInf S ≤ 0 := csInf_le hBddB hZeroMem
  have hInfGe : -δ ≤ sInf S := le_csInf hS_ne fun v hv => (hS_bounds v hv).1
  change R - 2 * δ ≤ sSup S - sInf S ∧ sSup S - sInf S ≤ R + 2 * δ
  exact ⟨by linarith, by linarith⟩

/-- Any optimal dictionary of a `δ`-approximate standard-form LP (`δ ≤ R / 4`) represents a vertex
at normalized objective gap at least `1 / 2` from `obj.low`. -/
theorem gap_of_optimal_dict {poly : RationalHPolytope} {reg : poly.sys.IsRegular}
    {obj : poly.Objective} (P : PolytopeLP poly reg obj.low) {c : Fin poly.dimension → ℚ}
    {δ : ℝ} (hδ : δ ≤ (obj.lin obj.high.val - obj.lin obj.low.val) / 4)
    (happrox : ∀ y : Fin poly.dimension → ℝ, P.toSpace y ∈ poly.body →
      |∑ j : Fin poly.dimension, (c j : ℝ) * y j - (obj.lin (P.toSpace y) - obj.lin obj.low.val)| ≤
        δ)
    {D' : Dictionary (Fin (poly.dimension + P.ineqs)) ℚ}
    (heq : (P.toStandardLP c).dict.Equivalent D') (hfeas : D'.Feasible)
    (hopt : ∀ j ∉ D'.basis, D'.objCoeff j ≤ 0) :
    (1 / 2 : ℝ) ≤ obj.gap (P.vertexOf D' heq hfeas) obj.low := by
  have hRpos : 0 < obj.lin obj.high.val - obj.lin obj.low.val := sub_pos.mpr obj.positive
  obtain ⟨xHi, hxHi0, hxHiA, hxHiEq⟩ := P.exists_rat_coord obj.high
  have hHiSol : withSlack P.A P.b xHi ∈ (P.toStandardLP c).dict.feasibleSet :=
    (withSlack_mem_feasibleSet_iff P.A P.b c xHi).mpr ⟨hxHi0, hxHiA⟩
  have hValGe : c ⬝ᵥ xHi ≤ c ⬝ᵥ P.primalOf D' := by
    have hHiVal : c ⬝ᵥ xHi ∈ D'.value '' D'.feasibleSet :=
      (P.toStandardLP c).dict.image_value_feasibleSet_eq heq ▸
        ⟨withSlack P.A P.b xHi, hHiSol, value_withSlack P.A P.b c xHi⟩
    have hle : c ⬝ᵥ xHi ≤ D'.objConst := (D'.isGreatest_value hfeas hopt).2 hHiVal
    rwa [← (basicSolution_spec_of_equivalent P.A P.b c heq hfeas).2.2] at hle
  have hHiBody : P.toSpace ((Rat.cast : ℚ → ℝ) ∘ xHi) ∈ poly.body := by
    rw [PolytopeLP.toSpace, hxHiEq]; exact obj.high.property.1
  have hApproxHi := abs_le.mp (happrox ((Rat.cast : ℚ → ℝ) ∘ xHi) hHiBody)
  have hApproxOpt := abs_le.mp
    (happrox ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D') (P.vertexOf D' heq hfeas).property.1)
  have hdotHi : ∑ j : Fin poly.dimension, (c j : ℝ) * (((Rat.cast : ℚ → ℝ) ∘ xHi) j) =
      ((c ⬝ᵥ xHi : ℚ) : ℝ) := by simp [dotProduct]
  have hdotOpt : ∑ j : Fin poly.dimension, (c j : ℝ) * (((Rat.cast : ℚ → ℝ) ∘ P.primalOf D') j) =
      ((c ⬝ᵥ P.primalOf D' : ℚ) : ℝ) := by simp [dotProduct]
  rw [hdotHi, PolytopeLP.toSpace, hxHiEq] at hApproxHi
  rw [hdotOpt] at hApproxOpt
  have hValGeR : ((c ⬝ᵥ xHi : ℚ) : ℝ) ≤ ((c ⬝ᵥ P.primalOf D' : ℚ) : ℝ) :=
    Rat.cast_le.mpr hValGe
  have hlinGe : (obj.lin obj.high.val - obj.lin obj.low.val) / 2 ≤
      obj.lin (P.vertexOf D' heq hfeas).val - obj.lin obj.low.val := by
    change _ ≤ obj.lin (P.toSpace ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D')) - obj.lin obj.low.val
    linarith
  rw [RationalHPolytope.Objective.gap, le_div_iff₀ hRpos]
  exact (by linarith : (1 / 2 : ℝ) * (obj.lin obj.high.val - obj.lin obj.low.val) ≤
    obj.lin (P.vertexOf D' heq hfeas).val - obj.lin obj.low.val).trans (le_abs_self _)

/-- Objective-difference transfer between two feasible dictionaries of a `δ`-approximate
standard-form LP. -/
theorem gap_of_dict_pair {poly : RationalHPolytope} {reg : poly.sys.IsRegular}
    {obj : poly.Objective} (P : PolytopeLP poly reg obj.low) {c : Fin poly.dimension → ℚ}
    {δ : ℝ} (happrox : ∀ y : Fin poly.dimension → ℝ, P.toSpace y ∈ poly.body →
      |∑ j : Fin poly.dimension, (c j : ℝ) * y j - (obj.lin (P.toSpace y) - obj.lin obj.low.val)| ≤
        δ)
    {D₀ D₁ : Dictionary (Fin (poly.dimension + P.ineqs)) ℚ}
    (heq₀ : (P.toStandardLP c).dict.Equivalent D₀) (hfeas₀ : D₀.Feasible)
    (heq₁ : (P.toStandardLP c).dict.Equivalent D₁) (hfeas₁ : D₁.Feasible) :
    |(((D₁.objConst - D₀.objConst : ℚ) : ℝ))| - 2 * δ ≤
      |obj.lin (P.vertexOf D₁ heq₁ hfeas₁).val - obj.lin (P.vertexOf D₀ heq₀ hfeas₀).val| := by
  have hspec₀ := basicSolution_spec_of_equivalent P.A P.b c heq₀ hfeas₀
  have hspec₁ := basicSolution_spec_of_equivalent P.A P.b c heq₁ hfeas₁
  have hA₀ := abs_le.mp
    (happrox ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D₀) (P.vertexOf D₀ heq₀ hfeas₀).property.1)
  have hA₁ := abs_le.mp
    (happrox ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D₁) (P.vertexOf D₁ heq₁ hfeas₁).property.1)
  have hdot₀ : ∑ j : Fin poly.dimension, (c j : ℝ) * (((Rat.cast : ℚ → ℝ) ∘ P.primalOf D₀) j) =
      ((D₀.objConst : ℚ) : ℝ) := by
    rw [← hspec₀.2.2]; simp [PolytopeLP.primalOf, dotProduct]
  have hdot₁ : ∑ j : Fin poly.dimension, (c j : ℝ) * (((Rat.cast : ℚ → ℝ) ∘ P.primalOf D₁) j) =
      ((D₁.objConst : ℚ) : ℝ) := by
    rw [← hspec₁.2.2]; simp [PolytopeLP.primalOf, dotProduct]
  rw [hdot₀] at hA₀; rw [hdot₁] at hA₁; rw [Rat.cast_sub]
  change |((D₁.objConst : ℚ) : ℝ) - ((D₀.objConst : ℚ) : ℝ)| - 2 * δ ≤
    |obj.lin (P.toSpace ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D₁)) -
      obj.lin (P.toSpace ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D₀))|
  rcases le_or_gt ((D₀.objConst : ℚ) : ℝ) ((D₁.objConst : ℚ) : ℝ) with hle | hgt
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (show ((D₁.objConst : ℚ) : ℝ) - ((D₀.objConst : ℚ) : ℝ) - 2 * δ ≤
      obj.lin (P.toSpace ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D₁)) -
        obj.lin (P.toSpace ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D₀)) by linarith).trans
      (le_abs_self _)
  · rw [abs_of_neg (sub_neg.mpr hgt)]
    exact (show -(((D₁.objConst : ℚ) : ℝ) - ((D₀.objConst : ℚ) : ℝ)) - 2 * δ ≤
      -(obj.lin (P.toSpace ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D₁)) -
        obj.lin (P.toSpace ((Rat.cast : ℚ → ℝ) ∘ P.primalOf D₀))) by linarith).trans
      (neg_le_abs _)

private theorem gap_pivotChain_lower_bound {poly : RationalHPolytope} {reg : poly.sys.IsRegular}
    {obj : poly.Objective} (P : PolytopeLP poly reg obj.low) {c : Fin poly.dimension → ℚ}
    {n : ℕ} {alpha exponent : ℝ} (hnPos : 0 < n)
    (hδ4 : (obj.lin obj.high.val - obj.lin obj.low.val) / (4 * (n : ℝ)) ≤
      (obj.lin obj.high.val - obj.lin obj.low.val) / 4)
    (hba4 : (4 : ℝ) ≤ (n : ℝ) ^ ((alpha + 1) / 2 - alpha))
    (h1a4 : (4 : ℝ) ≤ (n : ℝ) ^ (1 - alpha))
    (hc : ∀ y, P.toSpace y ∈ poly.body →
      |∑ j, (c j : ℝ) * y j - (obj.lin (P.toSpace y) - obj.lin obj.low.val)| ≤
        (obj.lin obj.high.val - obj.lin obj.low.val) / (4 * (n : ℝ)))
    (hsep : ∀ first last : poly.V, (n : ℝ) ^ (-((alpha + 1) / 2)) ≤ obj.gap first last →
      (n : ℝ) ^ exponent ≤ poly.dist 1 first last)
    {k : ℕ} {D₀ D₁ : Dictionary (Fin ((P.toStandardLP c).dim + (P.toStandardLP c).ineqs)) ℚ}
    (heq₀ : (P.toStandardLP c).dict.Equivalent D₀) (hchain : D₀.PivotChain D₁ k)
    (hObjGap : (n : ℝ) ^ (-alpha) * (P.toStandardLP c).objRange ≤
      |(((D₁.objConst - D₀.objConst : ℚ) : ℝ))|) :
    (n : ℝ) ^ exponent ≤ k := by
  let R := obj.lin obj.high.val - obj.lin obj.low.val
  have hnPosR : (0 : ℝ) < n := by positivity
  have hRpos : 0 < R := sub_pos.mpr obj.positive
  have hgapR : (n : ℝ) ^ (-alpha) * (R / 2) ≤ |(((D₁.objConst - D₀.objConst : ℚ) : ℝ))| :=
    (mul_le_mul_of_nonneg_left
      (by linarith [(P.objRange_bounds_of_approx hc).1]) (by positivity)).trans hObjGap
  have hfeas₀ : D₀.Feasible := hchain.feasible_left fun hk => by
    subst hk
    obtain ⟨E, rfl, rfl, -⟩ := hchain
    simp only [Fin.last_zero, sub_self, Rat.cast_zero, abs_zero] at hgapR
    linarith [show 0 < (n : ℝ) ^ (-alpha) * (R / 2) by positivity]
  have hfeas₁ := hchain.feasible_right hfeas₀
  have h2δ : 2 * (R / (4 * (n : ℝ))) ≤ (n : ℝ) ^ (-alpha) * R / 4 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (4 : ℝ) ≤ (n : ℝ) ^ (-alpha) * n by
      rwa [← Real.rpow_add_one hnPosR.ne', neg_add_eq_sub]]
  have hbetaLe : (n : ℝ) ^ (-((alpha + 1) / 2)) ≤ (n : ℝ) ^ (-alpha) / 4 := by
    rw [le_div_iff₀ (by norm_num),
      show -alpha = -((alpha + 1) / 2) + ((alpha + 1) / 2 - alpha) by ring, Real.rpow_add hnPosR]
    exact mul_le_mul_of_nonneg_left hba4 (by positivity)
  have hPolyGap : (n : ℝ) ^ (-((alpha + 1) / 2)) ≤
      obj.gap (P.vertexOf D₁ (heq₀.trans hchain.equivalent) hfeas₁)
        (P.vertexOf D₀ heq₀ hfeas₀) := by
    rw [RationalHPolytope.Objective.gap, le_div_iff₀ hRpos]
    linarith [P.gap_of_dict_pair hc heq₀ hfeas₀ (heq₀.trans hchain.equivalent) hfeas₁,
      mul_le_mul_of_nonneg_right hbetaLe hRpos.le]
  exact (hsep _ _ hPolyGap).trans (Nat.cast_le.mpr
    (by simpa [RationalHPolytope.dist, SimpleGraph.dist_comm] using
      P.dist_le_of_pivotChain heq₀ hfeas₀ hchain))

end PolytopeLP

end PolytopeReduction

/-! ### Universal superpolynomial lower bound for every simplex pivoting rule -/

/-- **Universal superpolynomial lower bound for every simplex pivoting rule** (corollary of
[OpenAI2026Hirsch, Theorem 1.1] with `moves = 1`).

There is a single family `lp : ℕ → StandardLP` of bounded standard-form rational linear programs
`max c ⬝ᵥ x` subject to `0 ≤ x`, `A *ᵥ x ≤ b` over `ℚ` such that:

1. Eventually `lp n` has `dim + ineqs = n` (exact variable+constraint count `n`), strictly positive
   right-hand side `0 < (lp n).b`, compact real feasible polytope
   `IsCompact (lp n).realFeasibleSet`, coordinatewise-bounded rational primal and primal-plus-slack
   feasible regions `BddAbove (lp n).feasibleSet` and `BddAbove (lp n).dict.feasibleSet`, bounded
   feasible objective, and `0 < (lp n).objRange`.
2. The number of decision variables `(lp n).dim` is subpolynomial (`n^{o(1)}`).
3. **Universal pivot-chain lower bound:** for every real exponent `e`, eventually every valid
   feasible pivot chain from `(lp n).dict` to any optimal dictionary has length at least `n ^ e`.
4. **Universal sound pivot-rule lower bound:** for every real exponent `e`, eventually for EVERY
   sound pivoting rule `step` (`SoundPivotRule step`) and every `fuel : ℕ`:
   * if `(lp n).dict.runWith step fuel = .optimal D'`, then `n ^ e ≤ fuel`;
   * if `fuel < n ^ e`, then `(lp n).dict.runWith step fuel` runs out of fuel (`.outOfFuel _`).
5. **Universal `n ^ (-α)` objective-gap lower bound:** for every `0 < α < 1` and every `e : ℝ`,
   eventually every feasible pivot chain between any two dictionaries `D₀, D₁` with `D₀` equivalent
   to `(lp n).dict` whose objective values differ by at least `n ^ (-α) * (lp n).objRange` has
   length at least `n ^ e`. -/
theorem universal_simplex_pivot_lower_bound :
    ∃ lp : ℕ → StandardLP,
      (∀ᶠ n in atTop, (lp n).dim + (lp n).ineqs = n ∧ (∀ i, 0 < (lp n).b i) ∧
        IsCompact (lp n).realFeasibleSet ∧ BddAbove (lp n).feasibleSet ∧
        BddAbove (lp n).dict.feasibleSet ∧
        BddAbove ((lp n).dict.value '' (lp n).dict.feasibleSet) ∧ 0 < (lp n).objRange) ∧
      Hirsch.Subpolynomial (fun n => (lp n).dim) ∧
      (∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
        ∀ (k : ℕ) (D' : Dictionary (Fin ((lp n).dim + (lp n).ineqs)) ℚ),
          (lp n).dict.PivotChain D' k →
          (∀ j ∉ D'.basis, D'.objCoeff j ≤ 0) → (n : ℝ) ^ exponent ≤ k) ∧
      (∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
        ∀ (step : Dictionary (Fin ((lp n).dim + (lp n).ineqs)) ℚ → Step _)
          (_ : SoundPivotRule step) (fuel : ℕ),
          (∀ D', (lp n).dict.runWith step fuel = .optimal D' → (n : ℝ) ^ exponent ≤ fuel) ∧
          ((fuel : ℝ) < (n : ℝ) ^ exponent →
            ∃ D_out, (lp n).dict.runWith step fuel = .outOfFuel D_out)) ∧
      (∀ alpha : ℝ, 0 < alpha → alpha < 1 → ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop,
        ∀ (k : ℕ) (D₀ D₁ : Dictionary (Fin ((lp n).dim + (lp n).ineqs)) ℚ),
          (lp n).dict.Equivalent D₀ → D₀.PivotChain D₁ k →
          (n : ℝ) ^ (-alpha) * (lp n).objRange ≤ |(((D₁.objConst - D₀.objConst : ℚ) : ℝ))| →
          (n : ℝ) ^ exponent ≤ k) := by
  classical
  obtain ⟨F, hF, hdim, _, hgap⟩ :=
    Hirsch.main_regular (fun _ => 1) (fun _ => Nat.zero_lt_one) Hirsch.subpolynomial_one
  let Approx (n : ℕ) (l : StandardLP) : Prop :=
    ∃ (hreg : (F n).poly.sys.IsRegular) (P : PolytopeLP (F n).poly hreg (F n).obj.low)
      (c : Fin (F n).poly.dimension → ℚ), l = P.toStandardLP c ∧
      ∀ y, P.toSpace y ∈ (F n).poly.body →
        |∑ j, (c j : ℝ) * y j - ((F n).obj.lin (P.toSpace y) - (F n).obj.lin (F n).obj.low.val)|
          ≤ ((F n).obj.lin (F n).obj.high.val - (F n).obj.lin (F n).obj.low.val) / (4 * (n : ℝ))
  have hEx n : ∃ l : StandardLP, 1 ≤ n → (F n).poly.sys.IsRegular → Approx n l := by
    by_cases h : 1 ≤ n ∧ (F n).poly.sys.IsRegular
    · obtain ⟨P⟩ := PolytopeLP.exists_of_regular (F n).poly h.2 (F n).obj.low
      obtain ⟨c, hc⟩ := P.exists_rat_objective (F n).obj
        (div_pos (sub_pos.mpr (F n).obj.positive)
          (mul_pos (by norm_num : (0 : ℝ) < 4) (Nat.cast_pos.mpr h.1)))
      exact ⟨P.toStandardLP c, fun _ _ => ⟨h.2, P, c, rfl, hc⟩⟩
    · exact ⟨⟨0, 0, 0, 0, 0, le_rfl⟩, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose lp hlpSpec using hEx
  have hSpec : ∀ᶠ n in atTop, Approx n (lp n) ∧ (F n).poly.facetCount = n ∧ 1 ≤ n :=
    (hF.and (eventually_ge_atTop 1)).mono fun n ⟨⟨hreg, _, hfac⟩, hn1⟩ =>
      ⟨hlpSpec n hn1 hreg, hfac, hn1⟩
  have hδ4 n (hn : 1 ≤ n) :=
    div_le_div_of_nonneg_left (sub_pos.mpr (F n).obj.positive).le (by norm_num : (0 : ℝ) < 4)
      (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn] : (4 : ℝ) ≤ 4 * (n : ℝ))
  have hchainLB (exponent : ℝ) : ∀ᶠ n in atTop, ∀ (k : ℕ) (D' : Dictionary _ ℚ),
      (lp n).dict.PivotChain D' k → (∀ j ∉ D'.basis, D'.objCoeff j ≤ 0) →
      (n : ℝ) ^ exponent ≤ k := by
    filter_upwards [hSpec, hgap (1 / 2 : ℝ) (by norm_num) (by norm_num) exponent,
      eventually_ge_atTop 4] with n ⟨⟨_, P, c, hlp, hc⟩, _, hn1⟩ hsep hn4
    rw [hlp]
    intro k D' hch hopt
    have hpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
      exact inv_anti₀ (by positivity)
        (Real.le_sqrt_of_sq_le (by linarith [show (4 : ℝ) ≤ n by exact_mod_cast hn4]))
    exact (hsep _ (F n).obj.low (hpow.trans (P.gap_of_optimal_dict (hδ4 n hn1) hc hch.equivalent
      (hch.feasible_right (P.toStandardLP c).dict_feasible) hopt))).trans (Nat.cast_le.mpr
      (by simpa [P.vertexOf_dict, RationalHPolytope.dist, SimpleGraph.dist_comm] using
        P.dist_le_of_pivotChain (.refl _) (P.toStandardLP c).dict_feasible hch))
  refine ⟨lp, by
      filter_upwards [hSpec] with n ⟨⟨_, P, c, hlp, hc⟩, hfac, hn1⟩
      rw [hlp]
      exact ⟨P.dim_add_ineqs.trans hfac, P.b_pos, P.isCompact_realFeasibleSet c,
        P.bddAbove_feasibleSet c, P.bddAbove_dict_feasibleSet c, P.bddAbove_dict_value c, by
          linarith [(P.objRange_bounds_of_approx hc).1, hδ4 n hn1, sub_pos.mpr (F n).obj.positive]⟩,
    fun eps he =>
      ((hdim eps he).and hSpec).mono fun n ⟨hd, ⟨_, _, _, hlp, _⟩, _⟩ => by simpa [hlp] using hd,
    hchainLB, fun exponent => by
      filter_upwards [hSpec, hchainLB exponent] with n ⟨⟨_, P, c, hlp, _⟩, _, _⟩ hch step hstep fuel
      exact hstep.runWith_lower_bound_of_pivotChain (lp n).dict_feasible
        (hlp.symm ▸ P.bddAbove_dict_value c) hch fuel,
    fun alpha ha ha1 exponent => by
      filter_upwards [hSpec, hgap ((alpha + 1) / 2) (by linarith) (by linarith) exponent,
        Hirsch.eventually_power (show 0 < (alpha + 1) / 2 - alpha by linarith) 4,
        Hirsch.eventually_power (show 0 < 1 - alpha by linarith) 4]
        with n ⟨⟨_, P, c, hlp, hc⟩, _, hn1⟩ hsep hba4 h1a4
      rw [hlp]
      exact fun _ _ _ => P.gap_pivotChain_lower_bound hn1 (hδ4 n hn1) hba4 h1a4 hc hsep⟩

/-- Explicit specialization of `universal_simplex_pivot_lower_bound` to **Bland's rule**
(`Dictionary.run`): there is a single family of bounded rational LPs of size `d + m = n` with
compact real feasible polytope, coordinatewise-bounded primal and dictionary feasible regions, and
subpolynomial variable count on which Bland's rule requires superpolynomially many pivots. -/
theorem bland_superpolynomial_lower_bound :
    ∃ lp : ℕ → StandardLP,
      (∀ᶠ n in atTop, (lp n).dim + (lp n).ineqs = n ∧ (∀ i, 0 < (lp n).b i) ∧
        IsCompact (lp n).realFeasibleSet ∧ BddAbove (lp n).feasibleSet ∧
        BddAbove (lp n).dict.feasibleSet) ∧
      Hirsch.Subpolynomial (fun n => (lp n).dim) ∧
      ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop, ∀ fuel : ℕ,
        (∀ D', (lp n).dict.run fuel = .optimal D' → (n : ℝ) ^ exponent ≤ fuel) ∧
        ((fuel : ℝ) < (n : ℝ) ^ exponent → ∃ D_out, (lp n).dict.run fuel = .outOfFuel D_out) := by
  obtain ⟨lp, hprops, hdim, _, hrule, _⟩ := universal_simplex_pivot_lower_bound
  refine ⟨lp, ?_, hdim, fun exponent => ?_⟩
  · filter_upwards [hprops] with n ⟨hsize, hb, hcomp, hbddP, hbddD, _, _⟩
    exact ⟨hsize, hb, hcomp, hbddP, hbddD⟩
  · filter_upwards [hrule exponent] with n hn fuel
    exact hn Dictionary.blandStep SoundPivotRule.bland fuel

/-- Explicit specialization of `universal_simplex_pivot_lower_bound` to **Dantzig's rule**
(`Dictionary.dantzigRun`): there is a single family of bounded rational LPs of size `d + m = n`
with compact real feasible polytope, coordinatewise-bounded primal and dictionary feasible regions,
and subpolynomial variable count on which Dantzig's rule requires superpolynomially many pivots. -/
theorem dantzig_superpolynomial_lower_bound :
    ∃ lp : ℕ → StandardLP,
      (∀ᶠ n in atTop, (lp n).dim + (lp n).ineqs = n ∧ (∀ i, 0 < (lp n).b i) ∧
        IsCompact (lp n).realFeasibleSet ∧ BddAbove (lp n).feasibleSet ∧
        BddAbove (lp n).dict.feasibleSet) ∧
      Hirsch.Subpolynomial (fun n => (lp n).dim) ∧
      ∀ exponent : ℝ, ∀ᶠ n : ℕ in atTop, ∀ fuel : ℕ,
        (∀ D', (lp n).dict.dantzigRun fuel = .optimal D' → (n : ℝ) ^ exponent ≤ fuel) ∧
        ((fuel : ℝ) < (n : ℝ) ^ exponent →
          ∃ D_out, (lp n).dict.dantzigRun fuel = .outOfFuel D_out) := by
  obtain ⟨lp, hprops, hdim, _, hrule, _⟩ := universal_simplex_pivot_lower_bound
  refine ⟨lp, ?_, hdim, fun exponent => ?_⟩
  · filter_upwards [hprops] with n ⟨hsize, hb, hcomp, hbddP, hbddD, _, _⟩
    exact ⟨hsize, hb, hcomp, hbddP, hbddD⟩
  · filter_upwards [hrule exponent] with n hn fuel
    exact hn Dictionary.dantzigStep SoundPivotRule.dantzig fuel

end Cslib.Algorithms.Lean.Simplex
