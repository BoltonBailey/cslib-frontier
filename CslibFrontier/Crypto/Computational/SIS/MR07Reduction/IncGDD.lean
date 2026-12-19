/-
Copyright (c) 2026 Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mayank Rathee, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.LinearAlgebra.BareissElimination
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.Lattice.GIVP
public import CslibFrontier.Crypto.Computational.SIS.Basic
public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import CslibFrontier.Crypto.Computational.SIS.MR07Core
public import CslibFrontier.Crypto.Computational.SIS.MR07Reduction.Shorten
public import CslibFrontier.Crypto.Computational.SIS.MR07Samplers
public import CslibFrontier.Foundations.Data.Matrix.RowTable
public import CslibFrontier.Foundations.Probability.Gaussian.Int
public import CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter
public import CslibFrontier.Probability.StatisticalDistance.CloseTo

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Probability.Gaussian.MassBounds
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.UniformNat.Support
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.GetD

/-!
# Strict-PPT Amplified `IncGDD` Reduction from `ℓ₂`-SIS

This module implements and analyzes the finite-parameter strict probabilistic polynomial-time
(`IsPPTOn`) reduction from the Incremental Guaranteed Distance Decoding (`IncGDD`) problem to
`ℓ₂`-SIS, providing the finite-parameter algorithmic step toward `[MicciancioRegev2007]`
Theorem 5.9 (see tracking issue #6861 for the asymptotic worst-case hardness endpoints).

## Main definitions

* `Cslib.Crypto.SIS.MR07.MR07ParamPolyTime`: polynomial-time computability of the SIS parameter
  schedules `P.n, P.m, P.β` (unary) and `P.q` (binary).
* `Cslib.Crypto.SIS.MR07.IncGDDInput`, `IncGDDInput.enc`: structured input and framing encoding
  for the amplified `IncGDD` reduction.
* `Cslib.Crypto.SIS.MR07.singleIncGDDCall`: single strict-PPT call realizing
  `MR07Core.idealIncGDDStep` via `MR07Samplers.{sampleGridGaussian, sampleQuotientModS}`,
  `sampleModNat`, `ratSolve`, `Rat.floor`, and an `ℓ₂`-SIS solver `F`.
* `Cslib.Crypto.SIS.MR07.mr07IncGDDReduction`: `OracleComp.replicate` amplification wrapper
  selecting the closest candidate via denominator-cleared pure-integer squared distance.
* `Cslib.Crypto.SIS.MR07.mr07SingleCallErr`: explicit 5-term `CloseTo` discrepancy budget for one
  `singleIncGDDCall`.

## Main results

* `Cslib.Crypto.SIS.MR07.isPPTOn_singleIncGDDCall`,
  `Cslib.Crypto.SIS.MR07.isPPTOn_mr07IncGDDReduction`: unconditional strict-PPT certificates.
* `Cslib.Crypto.SIS.MR07.mem_support_singleIncGDDCall_mem_intLattice`,
  `Cslib.Crypto.SIS.MR07.mem_support_mr07IncGDDReduction_mem_intLattice`: unconditional lattice
  membership on 100% of the output support regardless of SIS solver behavior.
* `Cslib.Crypto.SIS.MR07.closeTo_eval_singleIncGDDCall_idealIncGDDStep`: full 4-stage `CloseTo`
  bridge from `singleIncGDDCall` to `MR07Core.idealIncGDDStep`.
* `Cslib.Crypto.SIS.MR07.mr07IncGDDReduction_succProb_ge`: finite-parameter amplified `IncGDD`
  failure bound `(1 - pSingle)^trials` toward `[MicciancioRegev2007]` Theorem 5.9.
-/

public section

namespace Cslib.Crypto.SIS.MR07

open Cslib Cslib.Crypto Cslib.Crypto.SIS Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Mathlib.Tactic.Matrix ProbabilityTheory ZLattice
open Turing.MultiTapeTM ComputableInPolyTime
open scoped IntTable RatTable LinearSystemInput LinearSolveResult
  GridSampleInput QuotientSampleInput BigOperators ENNReal NNReal RealInnerProductSpace
  _root_.Matrix

attribute [local irreducible] encRat encIntBin encNat IntTable.enc RatTable.enc
  GridSampleInput.enc QuotientSampleInput.enc

/-! ### 1. Parameter Family, Input Structure & Euclidean Conversion Helpers -/

/-- Efficiency predicate for a SIS parameter family `P` used by the MR07 strict-PPT reduction:
`n, m, β` computable in unary and `q` in binary (`encNat`). -/
structure MR07ParamPolyTime (P : SISParams) : Prop where
  /-- Dimension schedule `P.n` is polytime in unary. -/
  hn : ComputableInPolyTime P.n encUnary encUnary
  /-- Column-count schedule `P.m` is polytime in unary. -/
  hm : ComputableInPolyTime P.m encUnary encUnary
  /-- Norm-bound schedule `P.β` is polytime in unary. -/
  hβ : ComputableInPolyTime P.β encUnary encUnary
  /-- Modulus schedule `P.q` is polytime in binary (`encNat`). -/
  hq : ComputableInPolyTime P.q encUnary encNat

/-- Input to the strict-PPT amplified `IncGDD` reduction (finite step toward
`[MicciancioRegev2007]` Theorem 5.9). `basisB` and `basisS` are row-major `IntTable`s whose
columns are the lattice basis vectors (`MR07.intCol`). -/
structure IncGDDInput where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Row-major integer basis of the outer lattice `L(B)`. -/
  basisB : IntTable
  /-- Row-major integer basis of the sublattice `L(S) ⊆ L(B)`. -/
  basisS : IntTable
  /-- Rational target vector `t ∈ ℚ^n`. -/
  target : List ℚ
  /-- Exact rational squared radius `r² > 0`. -/
  rSq : ℚ
  /-- Unary number of independent `singleIncGDDCall` amplification trials. -/
  trials : ℕ
  /-- Unary tail-cutoff multiplier passed to `sampleGridGaussian`. -/
  tail : ℕ
  /-- Unary dyadic acceptance-coin precision passed to `sampleGridGaussian`. -/
  prec : ℕ
  /-- Unary rejection-trial cap passed to `sampleGridGaussian`. -/
  maxTrials : ℕ
  /-- Unary extra random bits for modular guess and quotient samplers. -/
  extraBits : ℕ
  deriving DecidableEq, Repr

namespace IncGDDInput

/-- Framing encoding of `IncGDDInput`. -/
enc_structure enc : IncGDDInput where
  secParam : encUnary,
  basisB : IntTable.enc,
  basisS : IntTable.enc,
  target : (encList encRat),
  rSq : encRat,
  trials : encUnary,
  tail : encUnary,
  prec : encUnary,
  maxTrials : encUnary,
  extraBits : encUnary

end IncGDDInput

attribute [local irreducible] IncGDDInput.enc
open scoped IncGDDInput

/-- Convert a list of integers to `EuclideanSpace ℝ (Fin n)` (zero-padded). -/
@[expose] noncomputable def listToEuclidean (n : ℕ) (v : List ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n => (v.getD i.val 0 : ℝ)

private theorem listToEuclidean_replicate_zero (n : ℕ) :
    listToEuclidean n (List.replicate n 0) = 0 := by
  ext r
  simp [listToEuclidean, List.getD_eq_getElem?_getD]

/-- Convert a list of rationals to `EuclideanSpace ℝ (Fin n)` (zero-padded). -/
@[expose] noncomputable def ratListToEuclidean (n : ℕ) (t : List ℚ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n => (t.getD i.val 0 : ℝ)

/-- Explicit 5-term `CloseTo` discrepancy budget for one `singleIncGDDCall` (two modular guesses
`j ∈ Fin m` and `idx ∈ Fin β`, `m` columns × `n` coordinates of `sampleGridGaussian`, and `m`
columns of `sampleQuotientModS`). -/
@[expose] noncomputable def mr07SingleCallErr (n m tail prec maxTrials extraBits : ℕ) (ε : ℝ) :
    ℝ :=
  2 * (2 : ℝ) ^ (-(extraBits : ℤ)) +
    (m : ℝ) * ((n : ℝ) *
      ((1 - 1 / (16 * (2 * (tail : ℝ) + 6))) ^ maxTrials
        + (8 * (tail : ℝ) + 24) / (2 : ℝ) ^ prec
        + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (tail : ℝ) ^ 2)))) +
    (m : ℝ) * ((n : ℝ) / (2 : ℝ) ^ extraBits)

/-! ### 2. Integer-Lattice Geometry & Dual-Mass Bridges (PR 2.3 ↔ PR 2.5) -/

/-- Any full-rank integer lattice `intLattice B` satisfies `ℤ^n ⊆ (intLattice B)*`, so
`gaussianMass (intLattice B)* (2 / s) 0 - 1 ≤ ε ≤ 1 / 2` forces `1 ≤ s`, and hence `1 ≤ q * s`
for every `q ≥ 1`. -/
private theorem one_le_q_mul_s_of_dualMass {n q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {s ε : ℝ} (hs : 0 < s) (hε : ε ≤ 1 / 2)
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule
      (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)) (2 / s) 0 - 1 ≤ ε) :
    1 ≤ (q : ℝ) * s := by
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
  have : DiscreteTopology D := ZLattice.discreteTopology_dualSubmodule (intLattice B)
  have : IsZLattice ℝ D := ZLattice.isZLattice_dualSubmodule (intLattice B)
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have he0_ne : e0 ≠ 0 := fun h => by simp [h] at he0_norm
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨e0, 0, he0_ne⟩⟩
  have he0_mem : e0 ∈ D := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    obtain ⟨k, rfl⟩ := (mem_intLattice_iff B y).mp hy
    refine Submodule.mem_one.mpr ⟨(B *ᵥ k) ⟨0, hn⟩, ?_⟩
    change ((B *ᵥ k) ⟨0, hn⟩ : ℝ) = ⟪e0, WithLp.toLp 2 fun i => ((B *ᵥ k) i : ℝ)⟫
    simp [e0, EuclideanSpace.inner_single_left]
  have hmin_pos : 0 < ZLattice.minimum D := ZLattice.minimum_pos (ZLattice.ne_bot D)
  have hmin_le : ZLattice.minimum D ≤ 1 :=
    (ZLattice.minimum_le_norm he0_mem he0_ne).trans_eq he0_norm
  have hη_le : ZLattice.smoothingParameter (intLattice B) (1 / 2) ≤ s / 2 :=
    ZLattice.smoothingParameter_le_of_dual_mass_le (intLattice B) (half_pos hs) <| by
      rw [one_div_div]
      exact hdual.trans hε
  have hη_ge := ZLattice.sqrt_log_div_minimum_dual_le_smoothingParameter
    (intLattice B) (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog : (1 / 4 : ℝ) ≤ Real.log (2 / (1 / 2)) / Real.pi := by
    rw [show (2 / (1 / 2) : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat,
      le_div_iff₀ Real.pi_pos]
    linarith [Real.log_two_gt_d9, Real.pi_lt_four]
  have hsqrt : (1 / 2 : ℝ) ≤ Real.sqrt (Real.log (2 / (1 / 2)) / Real.pi) := by
    simpa [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num] using Real.sqrt_le_sqrt hlog
  have h1_le_s : 1 ≤ s := by
    have hdiv : Real.sqrt (Real.log (2 / (1 / 2)) / Real.pi) ≤
        Real.sqrt (Real.log (2 / (1 / 2)) / Real.pi) / ZLattice.minimum D :=
      (le_div_iff₀ hmin_pos).mpr <| by
        nlinarith [Real.sqrt_nonneg (Real.log (2 / (1 / 2)) / Real.pi)]
    linarith
  nlinarith [show (1 : ℝ) ≤ q from by exact_mod_cast hq]

/-- Dual-mass bridge connecting `MR07Core`'s `2 / s` hypothesis on `(intLattice B)*` to
`MR07Samplers`'s `1 / (q * s)` hypothesis on `intLatticeReal*`. -/
private theorem gaussianMass_dual_intReal_le_of_intLattice_two_div
    {n q : ℕ} (hn : 1 ≤ n) (hq : 0 < q)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {s : ℝ} (hs : 0 < s) :
    ZLattice.gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) intLatticeReal)
        (1 / ((q : ℝ) * s)) 0 - 1 ≤
      ZLattice.gaussianMass
        (LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B))
        (2 / s) 0 - 1 := by
  let D1 := LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) intLatticeReal
  let Dg := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (gridLattice n q)
  let DL := LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin n))) (intLattice B)
  have : IsZLattice ℝ (gridLattice n q) := isZLattice_gridLattice hq
  have : IsZLattice ℝ (intLattice B) := isZLattice_intLattice hB
  have : DiscreteTopology Dg := ZLattice.discreteTopology_dualSubmodule (gridLattice n q)
  have : DiscreteTopology DL := ZLattice.discreteTopology_dualSubmodule (intLattice B)
  have h1s_pos : 0 < 1 / s := one_div_pos.mpr hs
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let i0 : Fin n := ⟨0, hn⟩
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hmem_Dg : ∀ w : D1, ((q : ℝ) * (w : ℝ)) • e0 ∈ Dg := by
    intro w x hx
    obtain ⟨k, hk⟩ := (mem_intLatticeReal_iff (w : ℝ)).mp
      (dualSubmodule_intLatticeReal ▸ w.property)
    obtain ⟨u, rfl⟩ := (mem_gridLattice_iff x).mp hx
    refine Submodule.mem_one.mpr ⟨k * u i0, ?_⟩
    change ((k * u i0 : ℤ) : ℝ) = ⟪((q : ℝ) * (w : ℝ)) • e0, _⟫
    simp only [real_inner_smul_left, real_inner_smul_right, e0, EuclideanSpace.inner_single_left,
      ← hk, Int.cast_mul, starRingEnd_apply, star_one]
    field_simp [hqR.ne']
  let f : D1 → Dg := fun w => ⟨((q : ℝ) * (w : ℝ)) • e0, hmem_Dg w⟩
  have hf_inj : Function.Injective f := fun w₁ w₂ h => by
    simpa [f, e0, hq.ne'] using congrArg (fun u : Dg => (u.val : EuclideanSpace ℝ (Fin n)) i0) h
  have hf_weight : ∀ w : D1,
      gaussianWeight (1 / ((q : ℝ) * s)) ((w : ℝ) - 0) =
        gaussianWeight (1 / s) ((f w : EuclideanSpace ℝ (Fin n)) - 0) := fun w => by
    simp only [sub_zero, gaussianWeight, f, norm_smul, Real.norm_eq_abs, he0_norm, mul_one,
      abs_mul, abs_of_pos hqR]
    congr 1
    field_simp [hqR.ne', hs.ne']
  have hsumDg := ZLattice.summable_gaussianWeight Dg (1 / s) h1s_pos 0
  have hsumD1 : Summable fun w : D1 => gaussianWeight (1 / ((q : ℝ) * s)) ((w : ℝ) - 0) := by
    simpa only [hf_weight, Function.comp_def] using hsumDg.comp_injective hf_inj
  have hle_grid : ZLattice.gaussianMass D1 (1 / ((q : ℝ) * s)) 0 ≤
      ZLattice.gaussianMass Dg (1 / s) 0 :=
    hsumD1.tsum_le_tsum_of_inj f hf_inj (fun _ _ => (gaussianWeight_pos _ _).le)
      (fun w => (hf_weight w).le) hsumDg
  have hgrid_le_L := gaussianMass_dual_gridLattice_le hB hq hs
  have h1s_le_2s : ZLattice.gaussianMass DL (1 / s) 0 ≤ ZLattice.gaussianMass DL (2 / s) 0 :=
    ZLattice.gaussianMass_le_of_le DL h1s_pos (div_le_div_of_nonneg_right (by norm_num) hs.le) 0
  linarith

/-! ### 3. Shared Linear-Algebra, SIS-Solver, and Combining Helpers -/

/-- Pack a row-major `List (List ℕ)` of residues into `P.Input` at security parameter `κ`. -/
private def makeSISInput (P : SISParams) (κ : ℕ) (rows : List (List ℕ)) : P.Input :=
  ⟨κ, Matrix.of fun i j => ((rows.getD i.val []).getD j.val 0 : ZMod (P.q κ))⟩

private theorem makeSISInput_polytime {P : SISParams} (hP : MR07ParamPolyTime P) :
    ComputableInPolyTime (fun p : ℕ × List (List ℕ) => makeSISInput P p.1 p.2)
      (encProd encUnary (encList (encList encNat))) P.encInput := by
  refine (by polytime : ComputableInPolyTime
      (fun p : ℕ × List (List ℕ) =>
        (p.1, (List.range (P.n p.1)).map fun i =>
          (List.range (P.m p.1)).map fun j => ((p.2.getD i []).getD j 0) % P.q p.1))
      (encProd encUnary (encList (encList encNat)))
      (encProd encUnary (encList (encList encNat)))).of_enc_eq fun p => ?_
  rw [SISParams.encInput_apply, SIS.encodeMatrix, encProd_apply]
  congr 2
  rw [List.map_range_eq_ofFn]
  exact congrArg List.ofFn <| funext fun i => by
    change (List.ofFn fun j : Fin (P.m p.1) =>
      (((p.2.getD i.val []).getD j.val 0 : ZMod (P.q p.1)).val)) = _
    simp only [ZMod.val_natCast]
    exact (List.map_range_eq_ofFn (P.m p.1)
      (fun j => ((p.2.getD i.val []).getD j 0) % P.q p.1)).symm

/-- Invoke a SIS solver `F` on a row-major residue matrix and return its output as `List ℤ`. -/
private noncomputable def callSISSolver (P : SISParams) (F : P.Solver) (κ : ℕ)
    (rows : List (List ℕ)) :
    ProbComp (List ℤ) :=
  List.ofFn <$> F κ (makeSISInput P κ rows).matrix

private theorem isPPTOn_callSISSolver {P : SISParams} (hP : MR07ParamPolyTime P)
    {F : P.Solver} (hF : F.IsPPT) :
    IsPPTOn (encProd encUnary (encList (encList encNat))) (encList encIntBin)
      (fun p => callSISSolver P F p.1 p.2) := by
  have hF_list : IsPPTOn P.encInput (encList encIntBin)
      (fun x => List.ofFn <$> F x.secParam x.matrix) :=
    hF.congr_enc id (fun _ => rfl) fun x => by
      simp only [id_eq, SIS.encodeVec, encBits_apply, ProbComp.eval_map, PMF.map_comp,
        Function.comp_def]
  exact (hF_list.preprocess (makeSISInput_polytime hP)).congr fun _ => rfl

/-- Exact single-column combiner realizing `MR07Core.combineColumn`: solves `S *ᵥ ξ = v + u / q`,
sets `k = ⌊ξ⌋`, `sk = S *ᵥ k`, and `a_r = ⌊q * (ξ_r - k_r)⌋ % q`. -/
private def combineColInt (dim q : ℕ) (S : IntTable) (v u : List ℤ) : List ℤ × List ℕ :=
  let rhs : List ℚ := (List.range dim).map fun r =>
    Rat.divInt ((q : ℤ) * v.getD r 0 + u.getD r 0) (q : ℤ)
  let sol : List ℚ :=
    (ratSolve ⟨S.map (Int.cast : ℤ → ℚ), rhs⟩).solution.getD (List.replicate dim 0)
  let k : List ℤ := (List.range dim).map fun r => (sol.getD r 0).floor
  let sk : List ℤ := intTableMulVec S k
  let a : List ℕ := (List.range dim).map fun r =>
    (((q : ℚ) * (sol.getD r 0 - (k.getD r 0 : ℚ))).floor).toNat % q
  (sk, a)

@[local fun_prop]
private theorem computableInPolyTime_combineColInt {α : Type} {enc : α ↪ List Bool}
    {dim q : α → ℕ} {S : α → IntTable} {v u : α → List ℤ}
    (hdim : ComputableInPolyTime dim enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hS : ComputableInPolyTime S enc IntTable.enc)
    (hv : ComputableInPolyTime v enc (encList encIntBin))
    (hu : ComputableInPolyTime u enc (encList encIntBin)) :
    ComputableInPolyTime (fun a => combineColInt (dim a) (q a) (S a) (v a) (u a))
      enc (encProd (encList encIntBin) (encList encNat)) := by
  have _ := computableInPolyTime_intTableToRatTable
  have _ := computableInPolyTime_intTableMulVec
  realize_ppt [combineColInt]

/-- Transpose the `m` column residue vectors produced by `combineColInt` into `n` matrix rows. -/
private def combineMatrixRowsInt (n m : ℕ) (cols : List (List ℤ × List ℕ)) : List (List ℕ) :=
  (List.range n).map fun r =>
    (List.range m).map fun c => (cols.getD c ([], [])).2.getD r 0

@[local fun_prop]
private theorem computableInPolyTime_combineMatrixRowsInt {α : Type} {enc : α ↪ List Bool}
    {n m : α → ℕ} {cols : α → List (List ℤ × List ℕ)}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hcols : ComputableInPolyTime cols enc
      (encList (encProd (encList encIntBin) (encList encNat)))) :
    ComputableInPolyTime (fun a => combineMatrixRowsInt (n a) (m a) (cols a))
      enc (encList (encList encNat)) := by
  polytime [combineMatrixRowsInt]

/-- Exact integer recombination realizing `combineOutput B S q V C z - ∑ z_i • Y_i` using
`Rat.floor (Rat.divInt _ q)` for exact integer division by `q`. -/
private def combineOutputInt (n m q : ℕ) (S : IntTable)
    (cols : List (List ℤ × List ℕ)) (vs ys : List (List ℤ)) (z : List ℤ) : List ℤ :=
  let azDivQ : List ℤ := (List.range n).map fun r =>
    (Rat.divInt (((List.range m).map fun c =>
      (((cols.getD c ([], [])).2.getD r 0 : ℕ) : ℤ) * z.getD c 0).sum) (q : ℤ)).floor
  let sAzDivQ : List ℤ := intTableMulVec S azDivQ
  (List.range n).map fun r =>
    (((List.range m).map fun c =>
      z.getD c 0 * ((cols.getD c ([], [])).1.getD r 0 -
        (vs.getD c []).getD r 0 - (ys.getD c []).getD r 0)).sum) + sAzDivQ.getD r 0

@[local fun_prop]
private theorem computableInPolyTime_combineOutputInt {α : Type} {enc : α ↪ List Bool}
    {n m q : α → ℕ} {S : α → IntTable} {cols : α → List (List ℤ × List ℕ)}
    {vs ys : α → List (List ℤ)} {z : α → List ℤ}
    (hn : ComputableInPolyTime n enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encNat)
    (hS : ComputableInPolyTime S enc IntTable.enc)
    (hcols : ComputableInPolyTime cols enc
      (encList (encProd (encList encIntBin) (encList encNat))))
    (hvs : ComputableInPolyTime vs enc (encList (encList encIntBin)))
    (hys : ComputableInPolyTime ys enc (encList (encList encIntBin)))
    (hz : ComputableInPolyTime z enc (encList encIntBin)) :
    ComputableInPolyTime
      (fun a => combineOutputInt (n a) (m a) (q a) (S a) (cols a) (vs a) (ys a) (z a))
      enc (encList encIntBin) := by
  have _ := computableInPolyTime_intTableMulVec
  polytime [combineOutputInt]

/-! ### 4. Single Strict-PPT `IncGDD` Call (`singleIncGDDCall`) -/

/-- Single strict-PPT `IncGDD` call realizing `MR07Core.idealIncGDDStep` via `MR07Samplers`'s
`sampleGridGaussian` and `sampleQuotientModS`, `sampleModNat`, `ratSolve`, and `F`. -/
noncomputable def singleIncGDDCall (P : SISParams) (F : P.Solver) (inp : IncGDDInput) :
    ProbComp (List ℤ) :=
  let κ := inp.secParam
  let n := P.n κ
  let m := P.m κ
  let q := P.q κ
  let β := P.β κ
  if n = 0 ∨ m = 0 ∨ β = 0 then
    pure (List.replicate n 0)
  else do
    let j ← sampleModNat (Nat.clog 2 m + inp.extraBits) m
    let sgn ← ProbComp.uniform Bool
    let idx ← sampleModNat (Nat.clog 2 β + inp.extraBits) β
    let α : ℤ := if sgn then (idx + 1 : ℤ) else -((idx + 1 : ℤ))
    let sSq : ℚ := inp.rSq * Rat.divInt 4 ((β * β * n : ℕ) : ℤ)
    let scaledTarget : List ℚ := inp.target.map fun x => Rat.divInt (-1) α * x
    let cys ← (List.range m).mapM fun i =>
      sampleGridGaussian
        ⟨n, q, inp.basisB, sSq,
          if i = j then scaledTarget else List.replicate n 0,
          inp.tail, inp.prec, inp.maxTrials⟩
    let vs ← (List.range m).mapM fun _ =>
      sampleQuotientModS ⟨n, inp.basisB, inp.basisS, inp.extraBits⟩
    let cols := (List.range m).map fun c =>
      combineColInt n q inp.basisS (vs.getD c []) (cys.getD c ([], [])).1
    let rows := combineMatrixRowsInt n m cols
    let z ← callSISSolver P F κ rows
    let ys := cys.map Prod.snd
    pure (combineOutputInt n m q inp.basisS cols vs ys z)

attribute [local fun_prop] isPPTOn_sampleModNat

private noncomputable def singleIncGDDCallMain (P : SISParams) (F : P.Solver) (inp : IncGDDInput) :
    ProbComp (List ℤ) := do
  let n := P.n inp.secParam
  let m := P.m inp.secParam
  let q := P.q inp.secParam
  let β := P.β inp.secParam
  let j ← sampleModNat (Nat.clog 2 m + inp.extraBits) m
  let sgn ← ProbComp.uniform Bool
  let idx ← sampleModNat (Nat.clog 2 β + inp.extraBits) β
  let cys ← (List.range m).mapM fun i =>
    sampleGridGaussian ⟨n, q, inp.basisB,
      inp.rSq * Rat.divInt 4 ((β * β * n : ℕ) : ℤ),
      if i = j then inp.target.map fun x =>
        Rat.divInt (-1) (if sgn then (idx + 1 : ℤ) else -((idx + 1 : ℤ))) * x
      else List.replicate n 0,
      inp.tail, inp.prec, inp.maxTrials⟩
  let vs ← (List.range m).mapM fun _ =>
    sampleQuotientModS ⟨n, inp.basisB, inp.basisS, inp.extraBits⟩
  let cols := (List.range m).map fun c =>
    combineColInt n q inp.basisS (vs.getD c []) (cys.getD c ([], [])).1
  let rows := combineMatrixRowsInt n m cols
  let z ← callSISSolver P F inp.secParam rows
  pure (combineOutputInt n m q inp.basisS cols vs (cys.map Prod.snd) z)

private theorem isPPTOn_singleIncGDDCallMain {P : SISParams} (hP : MR07ParamPolyTime P)
    {F : P.Solver} (hF : F.IsPPT) :
    IsPPTOn IncGDDInput.enc (encList encIntBin) (singleIncGDDCallMain P F) := by
  have _ := isPPTOn_callSISSolver hP hF
  have _ := isPPTOn_sampleGridGaussian
  have _ := isPPTOn_sampleQuotientModS
  let P1 := ((IncGDDInput × ℕ) × Bool) × ℕ
  let E1 := encProd (encProd (encProd IncGDDInput.enc encNat) encBool) encNat
  let ECys := encList (encProd (encList encIntBin) (encList encIntBin))
  let EVs := encList (encList encIntBin)
  let fTail (inp : IncGDDInput) (cys : List (List ℤ × List ℤ)) (vs : List (List ℤ)) := do
    let cols := (List.range (P.m inp.secParam)).map fun c =>
      combineColInt (P.n inp.secParam) (P.q inp.secParam) inp.basisS
        (vs.getD c []) (cys.getD c ([], [])).1
    let z ← callSISSolver P F inp.secParam
      (combineMatrixRowsInt (P.n inp.secParam) (P.m inp.secParam) cols)
    pure (combineOutputInt (P.n inp.secParam) (P.m inp.secParam) (P.q inp.secParam)
      inp.basisS cols vs (cys.map Prod.snd) z)
  let fVs (inp : IncGDDInput) := (List.range (P.m inp.secParam)).mapM fun _ =>
    sampleQuotientModS ⟨P.n inp.secParam, inp.basisB, inp.basisS, inp.extraBits⟩
  have hdraw : IsPPTOn IncGDDInput.enc E1 (fun inp => do
      let j ← sampleModNat (Nat.clog 2 (P.m inp.secParam) + inp.extraBits) (P.m inp.secParam)
      let sgn ← ProbComp.uniform Bool
      let idx ← sampleModNat (Nat.clog 2 (P.β inp.secParam) + inp.extraBits) (P.β inp.secParam)
      pure (((inp, j), sgn), idx)) := by realize_ppt [E1]
  have hcys : IsPPTOn E1 ECys (fun p => (List.range (P.m p.1.1.1.secParam)).mapM fun i =>
      sampleGridGaussian ⟨P.n p.1.1.1.secParam, P.q p.1.1.1.secParam, p.1.1.1.basisB,
        p.1.1.1.rSq * Rat.divInt 4 ((P.β p.1.1.1.secParam * P.β p.1.1.1.secParam *
          P.n p.1.1.1.secParam : ℕ) : ℤ),
        if i = p.1.1.2 then p.1.1.1.target.map fun x =>
          Rat.divInt (-1) (if p.1.2 then (p.2 + 1 : ℤ) else -((p.2 + 1 : ℤ))) * x
        else List.replicate (P.n p.1.1.1.secParam) 0,
        p.1.1.1.tail, p.1.1.1.prec, p.1.1.1.maxTrials⟩) := by
    refine IsPPTOn.mapMWith (element := encUnary) ?_ (by realize_ppt [E1])
    have _ : ComputableInPolyTime (fun p : P1 × ℕ => decide (p.2 = p.1.1.1.2))
        (encProd E1 encUnary) encBool :=
      ComputableInPolyTime.decide_eq'
        (ComputableInPolyTime.unary_to_binary.comp (by realize_ppt [E1])) (by realize_ppt [E1])
    realize_ppt [E1]
  have hvs : IsPPTOn IncGDDInput.enc EVs fVs :=
    IsPPTOn.mapMWith (element := encUnary) (by realize_ppt) (by realize_ppt)
  have htail : IsPPTOn (encProd (encProd IncGDDInput.enc ECys) EVs) (encList encIntBin)
      (fun ((inp, cys), vs) => fTail inp cys vs) := by realize_ppt [fTail, ECys, EVs]
  have hvsTail : IsPPTOn (encProd E1 ECys) (encList encIntBin)
      (fun p => fVs p.1.1.1.1 >>= fTail p.1.1.1.1 p.2) :=
    (hvs.preprocess (prepare := fun p : P1 × List (List ℤ × List ℤ) => p.1.1.1.1)
      (by realize_ppt [E1])).bind_with (htail.preprocess
      (prepare := fun q : (P1 × List (List ℤ × List ℤ)) × List (List ℤ) =>
        ((q.1.1.1.1.1, q.1.2), q.2)) (by realize_ppt [E1]))
  exact (hdraw.bind (hcys.bind_with
      (second := fun p cys => fVs p.1.1.1 >>= fTail p.1.1.1 cys) hvsTail)).congr fun inp => by
    simp only [singleIncGDDCallMain, fTail, fVs, pmf_norm]

/-- Unconditional strict-PPT certificate for `singleIncGDDCall`. -/
theorem isPPTOn_singleIncGDDCall {P : SISParams} (hP : MR07ParamPolyTime P)
    {F : P.Solver} (hF : F.IsPPT) :
    IsPPTOn IncGDDInput.enc (encList encIntBin) (singleIncGDDCall P F) := by
  exact (IsPPTOn.cond (by realize_ppt : ComputableInPolyTime (fun inp : IncGDDInput =>
      decide (P.n inp.secParam = 0 ∨ P.m inp.secParam = 0 ∨ P.β inp.secParam = 0))
      IncGDDInput.enc encBool)
    (by realize_ppt : IsPPTOn IncGDDInput.enc (encList encIntBin) fun inp =>
      pure (List.replicate (P.n inp.secParam) 0))
    (isPPTOn_singleIncGDDCallMain hP hF)).congr fun inp => by
    simp only [singleIncGDDCall, singleIncGDDCallMain, decide_eq_true_eq]

/-! ### 5. Exact Algebraic & Sampler-List Bridges -/

private theorem combineColInt_rhs_sol_spec {n q : ℕ} (hq : 0 < q)
    (B S : Matrix (Fin n) (Fin n) ℤ) (hS : S.det ≠ 0)
    (v_rep : SublatticeQuot B S) (c_rep : GridRep B q) (v u : List ℤ)
    (hv : ∀ r : Fin n, (v.getD r.val 0 : ℝ) = WithLp.ofLp v_rep.toVec r)
    (hu : ∀ r : Fin n, (u.getD r.val 0 : ℝ) / (q : ℝ) = WithLp.ofLp c_rep.toVec r) :
    let rhs : List ℚ := (List.range n).map fun r =>
      Rat.divInt ((q : ℤ) * v.getD r 0 + u.getD r 0) (q : ℤ)
    let sol : List ℚ :=
      (ratSolve ⟨(RowTable.ofMatrix S).map (Int.cast : ℤ → ℚ), rhs⟩).solution.getD
        (List.replicate n 0)
    ∀ j : Fin n, (sol.getD j.val 0 : ℝ) =
      ((S.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ WithLp.ofLp (v_rep.toVec + c_rep.toVec)) j := by
  intro rhs sol j
  rw [ratSolve_intTable_real_spec (RowTable.ofMatrix S) S rfl rfl
    (fun a b => RowTable.entry_ofMatrix_of_lt S a.isLt b.isLt) hS rhs (List.replicate n 0) j]
  congr 1
  funext r
  rw [List.getD_map_range _ _ r.isLt, Rat.divInt_eq_div]
  push_cast
  rw [PiLp.add_apply, ← hv r, ← hu r]
  field_simp [Nat.cast_ne_zero.mpr hq.ne']

private theorem floor_mul_sub_floor_toNat_mod {q : ℕ} (hq : 0 < q) (x : ℚ) (z : ℕ)
    (hz : (z : ℤ) = Int.floor ((q : ℝ) * ((x : ℝ) - (Int.floor x : ℝ)))) :
    (Int.floor ((q : ℚ) * (x - (Int.floor x : ℚ)))).toNat % q = z := by
  have hfrac0 : (0 : ℚ) ≤ x - (Int.floor x : ℚ) := sub_nonneg.mpr (Int.floor_le x)
  have hfrac1 : x - (Int.floor x : ℚ) < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)
  have hfl0 : 0 ≤ Int.floor ((q : ℚ) * (x - (Int.floor x : ℚ))) :=
    Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg q) hfrac0)
  have hfl1 : Int.floor ((q : ℚ) * (x - (Int.floor x : ℚ))) < (q : ℤ) :=
    Int.floor_lt.mpr (by
      have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
      exact_mod_cast (by nlinarith : (q : ℚ) * (x - (Int.floor x : ℚ)) < (q : ℚ)))
  have hq_prod : (q : ℝ) * ((x : ℝ) - (Int.floor x : ℝ)) =
      (((q : ℚ) * (x - (Int.floor x : ℚ)) : ℚ) : ℝ) := by
    push_cast
    rfl
  rw [hq_prod, Rat.floor_cast] at hz
  rw [Nat.mod_eq_of_lt (by omega)]
  exact Int.ofNat.inj ((Int.toNat_of_nonneg hfl0).trans hz.symm)

private theorem combineColInt_eq_combineColumn {n q : ℕ} (hq : 0 < q)
    (B S : Matrix (Fin n) (Fin n) ℤ) (hS : S.det ≠ 0)
    (v_rep : SublatticeQuot B S) (c_rep : GridRep B q) (v u : List ℤ)
    (hv : ∀ r : Fin n, (v.getD r.val 0 : ℝ) = WithLp.ofLp v_rep.toVec r)
    (hu : ∀ r : Fin n, (u.getD r.val 0 : ℝ) / (q : ℝ) = WithLp.ofLp c_rep.toVec r) :
    let res := combineColInt n q (RowTable.ofMatrix S) v u
    (∀ r : Fin n, (res.fst.getD r.val 0 : ℝ) - WithLp.ofLp v_rep.toVec r =
        WithLp.ofLp (c_rep.toVec - (combineColumn B S q v_rep c_rep).fst.toVec) r) ∧
    (∀ r : Fin n, res.snd.getD r.val 0 = ((combineColumn B S q v_rep c_rep).snd r).val) := by
  intro res
  let rhs : List ℚ := (List.range n).map fun r =>
    Rat.divInt ((q : ℤ) * v.getD r 0 + u.getD r 0) (q : ℤ)
  let sol : List ℚ :=
    (ratSolve ⟨(RowTable.ofMatrix S).map (Int.cast : ℤ → ℚ), rhs⟩).solution.getD
      (List.replicate n 0)
  have hsolR := combineColInt_rhs_sol_spec hq B S hS v_rep c_rep v u hv hu
  let k : List ℤ := (List.range n).map fun r => (sol.getD r 0).floor
  let sk : List ℤ := intTableMulVec (RowTable.ofMatrix S) k
  have hk_getD (j : Fin n) : k.getD j.val 0 = Int.floor (sol.getD j.val 0) :=
    List.getD_map_range _ 0 j.isLt
  have hsk_eq (r : Fin n) : (sk.getD r.val 0 : ℝ) =
      ((S.map (Int.cast : ℤ → ℝ)) *ᵥ fun j : Fin n =>
        (Int.floor (((S.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ
          WithLp.ofLp (v_rep.toVec + c_rep.toVec)) j) : ℝ)) r := by
    rw [intTableMulVec_getD (RowTable.ofMatrix S) S rfl rfl
      (fun a b => RowTable.entry_ofMatrix_of_lt S a.isLt b.isLt) k r]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hk_getD j, ← Rat.floor_cast (α := ℝ), hsolR j]
    rfl
  constructor
  · intro r
    rw [PiLp.sub_apply, combineColumn_fst_toVec hS hq]
    have hmod : WithLp.ofLp (modParallelepiped S (v_rep.toVec + c_rep.toVec)) r =
        WithLp.ofLp (v_rep.toVec + c_rep.toVec) r - (sk.getD r.val 0 : ℝ) := by
      change ((S.map (Int.cast : ℤ → ℝ)) *ᵥ
        (((S.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ WithLp.ofLp (v_rep.toVec + c_rep.toVec)) -
          fun j => (Int.floor (((S.map (Int.cast : ℤ → ℝ))⁻¹ *ᵥ
            WithLp.ofLp (v_rep.toVec + c_rep.toVec)) j) : ℝ))) r = _
      rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec, matR_mul_inv hS,
        Matrix.one_mulVec, ← hsk_eq r]
    change (sk.getD r.val 0 : ℝ) - _ = _
    rw [hmod, PiLp.add_apply]
    ring
  · intro r
    have hsnd := combineColumn_snd_val hS hq v_rep c_rep r
    rw [combineColumn_fst_toVec hS hq, congrFun (inv_mulVec_modParallelepiped hS _) r,
      Int.fract, ← hsolR r, Rat.floor_cast (α := ℝ)] at hsnd
    change (((List.range n).map fun i =>
      (((q : ℚ) * (sol.getD i 0 - (k.getD i 0 : ℚ))).floor).toNat % q).getD r.val 0) = _
    rw [List.getD_map_range _ 0 r.isLt, hk_getD r]
    exact floor_mul_sub_floor_toNat_mod hq (sol.getD r.val 0) _ hsnd

private theorem makeSISInput_combineMatrix_eq {P : SISParams} {κ : ℕ}
    (B S : Matrix (Fin (P.n κ)) (Fin (P.n κ)) ℤ) (hS : S.det ≠ 0)
    (V : Fin (P.m κ) → SublatticeQuot B S) (C : Fin (P.m κ) → GridRep B (P.q κ))
    (vs us : List (List ℤ))
    (hvs : ∀ (c : Fin (P.m κ)) (r : Fin (P.n κ)),
      ((vs.getD c.val []).getD r.val 0 : ℝ) = WithLp.ofLp (V c).toVec r)
    (hus : ∀ (c : Fin (P.m κ)) (r : Fin (P.n κ)),
      ((us.getD c.val []).getD r.val 0 : ℝ) / (P.q κ : ℝ) = WithLp.ofLp (C c).toVec r) :
    let cols := (List.range (P.m κ)).map fun c =>
      combineColInt (P.n κ) (P.q κ) (RowTable.ofMatrix S) (vs.getD c []) (us.getD c [])
    (makeSISInput P κ (combineMatrixRowsInt (P.n κ) (P.m κ) cols)).matrix =
      combineMatrix B S (P.q κ) V C := by
  intro cols
  ext r c
  have hr : r.val < P.n κ := r.isLt
  have hc : c.val < P.m κ := c.isLt
  change (((combineMatrixRowsInt (P.n κ) (P.m κ) cols).getD r.val []).getD c.val 0 :
    ZMod (P.q κ)) = _
  rw [combineMatrixRowsInt, List.getD_map_range _ _ hr, List.getD_map_range _ _ hc,
    List.getD_map_range _ _ hc,
    (combineColInt_eq_combineColumn (NeZero.pos (P.q κ)) B S hS (V c) (C c) _ _ (hvs c)
      (hus c)).2 r, ZMod.natCast_zmod_val]
  rfl

private theorem combineOutputInt_eq_combineOutput_sub {n m q : ℕ} (hq : 0 < q)
    (B S : Matrix (Fin n) (Fin n) ℤ) (hS : S.det ≠ 0)
    (V : Fin m → SublatticeQuot B S) (C : Fin m → GridRep B q) (Y : Fin m → intLattice B)
    (vs us ys : List (List ℤ))
    (hvs : ∀ (c : Fin m) (r : Fin n),
      ((vs.getD c.val []).getD r.val 0 : ℝ) = WithLp.ofLp (V c).toVec r)
    (hus : ∀ (c : Fin m) (r : Fin n),
      ((us.getD c.val []).getD r.val 0 : ℝ) / (q : ℝ) = WithLp.ofLp (C c).toVec r)
    (hys : ∀ (c : Fin m) (r : Fin n),
      ((ys.getD c.val []).getD r.val 0 : ℝ) = WithLp.ofLp (Y c : EuclideanSpace ℝ (Fin n)) r)
    (z : Fin m → ℤ) :
    let cols := (List.range m).map fun c =>
      combineColInt n q (RowTable.ofMatrix S) (vs.getD c []) (us.getD c [])
    let out := combineOutputInt n m q (RowTable.ofMatrix S) cols vs ys (List.ofFn z)
    listToEuclidean n out =
      combineOutput B S q V C z - ∑ c : Fin m, z c • (Y c : EuclideanSpace ℝ (Fin n)) := by
  intro cols out
  have hcol_spec (c : Fin m) :
      (∀ r : Fin n,
        ((cols.getD c.val ([], [])).1.getD r.val 0 : ℝ) - WithLp.ofLp (V c).toVec r =
          WithLp.ofLp ((C c).toVec - (combineColumn B S q (V c) (C c)).1.toVec) r) ∧
      (∀ r : Fin n,
        (cols.getD c.val ([], [])).2.getD r.val 0 =
          ((combineColumn B S q (V c) (C c)).2 r).val) := by
    rw [show cols.getD c.val ([], []) =
      combineColInt n q (RowTable.ofMatrix S) (vs.getD c.val []) (us.getD c.val []) from
      List.getD_map_range _ _ c.isLt]
    exact combineColInt_eq_combineColumn hq B S hS (V c) (C c) _ _ (hvs c) (hus c)
  set azDivQ : List ℤ := (List.range n).map fun r =>
    (Rat.divInt (((List.range m).map fun c =>
      (((cols.getD c ([], [])).2.getD r 0 : ℕ) : ℤ) * (List.ofFn z).getD c 0).sum) (q : ℤ)).floor
  have haz_eq (r : Fin n) :
      azDivQ.getD r.val 0 =
        (((fun i j => (((combineColumn B S q (V j) (C j)).2 i).val : ℤ) :
          Matrix (Fin n) (Fin m) ℤ) *ᵥ z) r) / (q : ℤ) := by
    rw [List.getD_map_range _ _ r.isLt]
    change Int.floor (Rat.divInt _ (q : ℤ)) = _
    rw [Rat.divInt_eq_div, Int.cast_natCast, Rat.floor_intCast_div_natCast, List.sum_map_range]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [List.getD_ofFn, (hcol_spec c).2 r]
  ext r
  change (out.getD r.val 0 : ℝ) = _
  rw [show out.getD r.val 0 = _ from List.getD_map_range _ _ r.isLt, Int.cast_add,
    List.sum_map_range, Int.cast_sum,
    intTableMulVec_getD (RowTable.ofMatrix S) S rfl rfl
      (fun a b => RowTable.entry_ofMatrix_of_lt S a.isLt b.isLt) azDivQ r,
    show (fun k : Fin n => azDivQ.getD k.val 0) = _ from funext haz_eq]
  simp only [combineOutput, PiLp.sub_apply, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, zsmul_eq_mul, ← Finset.sum_sub_distrib, add_sub_right_comm]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [List.getD_ofFn, Int.cast_mul, Int.cast_sub, Int.cast_sub, hvs c r, hys c r, (hcol_spec c).1 r,
    PiLp.sub_apply]
  ring

/-! #### Coordinatewise spec of `sublatticeQuotToList` -/

private theorem sublatticeQuotToList_spec {n : ℕ} {B S : Matrix (Fin n) (Fin n) ℤ}
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B)
    (qv : SublatticeQuot B S) (r : Fin n) :
    ((sublatticeQuotToList qv).getD r.val 0 : ℝ) = WithLp.ofLp qv.toVec r := by
  have hDpos : 0 < (S.det / B.det).natAbs := by
    rw [← quotientIndex_eq_natAbs_div_det (RowTable.ofMatrix B) (RowTable.ofMatrix S) B S
      (RowTable.wellFormed_ofMatrix B) (RowTable.wellFormed_ofMatrix S) rfl
      (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt) rfl
      (fun i j => RowTable.entry_ofMatrix_of_lt S i.isLt j.isLt) hB hSB]
    exact quotientIndex_pos (RowTable.ofMatrix B) (RowTable.ofMatrix S) B S
      (RowTable.wellFormed_ofMatrix B) (RowTable.wellFormed_ofMatrix S) rfl
      (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt) rfl
      (fun i j => RowTable.entry_ofMatrix_of_lt S i.isLt j.isLt) hB hS hSB
  have : NeZero (S.det / B.det).natAbs := ⟨hDpos.ne'⟩
  have hmem : qv ∈ ((PMF.uniformOfFintype (Fin n → ZMod (S.det / B.det).natAbs)).map
      (quotientHom B S hS hSB)).support := by
    rw [map_quotientHom_uniform_eq_uniform_sublatticeQuot B S hB hS hSB]
    simp
  obtain ⟨z, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hmem
  rw [← quotientReduceInt_eq_quotientHom (RowTable.ofMatrix B) (RowTable.ofMatrix S) B S
    rfl rfl (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt)
    rfl rfl (fun i j => RowTable.entry_ofMatrix_of_lt S i.isLt j.isLt) hS hSB z]
  obtain ⟨_, hv_vec⟩ :=
    quotientReduceInt_spec (RowTable.ofMatrix B) (RowTable.ofMatrix S) B S
      rfl rfl (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt)
      rfl rfl (fun i j => RowTable.entry_ofMatrix_of_lt S i.isLt j.isLt) hS
      (List.ofFn fun i : Fin n => (z i).val)
  have hx_eq : (fun j : Fin n => ((List.ofFn fun i : Fin n => (z i).val).getD j.val 0 : ℤ)) =
      fun j => ((z j).val : ℤ) := by
    funext j
    simp [List.getD_eq_getElem?_getD, j.isLt]
  rw [hx_eq, ← quotientHom_toVec B S hS hSB z] at hv_vec
  exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => v r) hv_vec

/-! ### 6. Unconditional Support, Exact Law Bridge & `CloseTo` Bound for `singleIncGDDCall` -/

private theorem closeTo_eval_sampleModNat_fin (extraBits M : ℕ) [NeZero M] :
    CloseTo
      ((ProbComp.eval (sampleModNat (Nat.clog 2 M + extraBits) M)).map
        fun k => (⟨k % M, Nat.mod_lt k (NeZero.pos M)⟩ : Fin M))
      (PMF.uniformOfFintype (Fin M))
      (ENNReal.ofReal ((2 : ℝ) ^ (-(extraBits : ℤ)))) := by
  cases M with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    have hc := closeTo_eval_sampleModNat_clog_add_zmod extraBits (m + 1)
    rw [show (Nat.cast : ℕ → ZMod (m + 1)) =
        fun k => (⟨k % (m + 1), Nat.mod_lt k (Nat.succ_pos m)⟩ : Fin (m + 1)) from
        funext fun k => Fin.ext (ZMod.val_natCast (m + 1) k),
      show (1 : ℝ≥0∞) / 2 ^ extraBits = ENNReal.ofReal ((2 : ℝ) ^ (-(extraBits : ℤ))) by
        rw [zpow_neg, zpow_natCast, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]] at hc
    exact hc

private theorem mem_support_mapM_range_getD {β : Type} {k : ℕ} {f : ℕ → ProbComp β}
    {xs : List β} (hxs : xs ∈ (ProbComp.eval ((List.range k).mapM f)).support) (d : β) :
    ∀ i : Fin k, xs.getD i.val d ∈ (ProbComp.eval (f i.val)).support := by
  rw [ProbComp.eval_mapM_range, PMF.mem_support_map_iff] at hxs
  obtain ⟨g, hg, rfl⟩ := hxs
  intro i
  simpa only [List.getD_ofFn] using (PMF.mem_support_piFin_iff _ _).mp hg i

/-- Unconditional lattice membership on 100% of the support of `singleIncGDDCall` (even when the
SIS solver `F` fails or returns arbitrary vectors). -/
theorem mem_support_singleIncGDDCall_mem_intLattice
    (P : SISParams) (F : P.Solver) (inp : IncGDDInput)
    (B S : Matrix (Fin (P.n inp.secParam)) (Fin (P.n inp.secParam)) ℤ)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B)
    (hB_eq : inp.basisB = RowTable.ofMatrix B) (hS_eq : inp.basisS = RowTable.ofMatrix S)
    {v : List ℤ} (hv : v ∈ (ProbComp.eval (singleIncGDDCall P F inp)).support) :
    v.length = P.n inp.secParam ∧ listToEuclidean (P.n inp.secParam) v ∈ intLattice B := by
  unfold singleIncGDDCall at hv
  dsimp only at hv
  split_ifs at hv with hzero
  · supp_cases hv
    exact ⟨by simp, listToEuclidean_replicate_zero _ ▸ (intLattice B).zero_mem⟩
  · supp_cases hv with ⟨j, _, sgn, idx, _, cys, hcys, vs, hvs, zL, hzL, rfl⟩
    supp_cases hzL [callSISSolver] with ⟨z, _, rfl⟩
    have hq : 0 < P.q inp.secParam := NeZero.pos (P.q inp.secParam)
    have hcy_ex (c : Fin (P.m inp.secParam)) :
        ∃ cy : GridRep B (P.q inp.secParam) × intLattice B,
          (∀ r : Fin (P.n inp.secParam),
            ((cys.getD c.val ([], [])).1.getD r.val 0 : ℝ) / (P.q inp.secParam : ℝ) =
              WithLp.ofLp cy.1.toVec r) ∧
          (∀ r : Fin (P.n inp.secParam),
            ((cys.getD c.val ([], [])).2.getD r.val 0 : ℝ) =
              WithLp.ofLp (cy.2 : EuclideanSpace ℝ (Fin (P.n inp.secParam))) r) := by
      have h := mem_support_mapM_range_getD hcys ([], []) c
      rw [hB_eq] at h
      obtain ⟨cy, hlist, _⟩ := mem_support_sampleGridGaussian_exists_gridRep _ B rfl rfl
        (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt) hB hq h
      exact ⟨cy, fun r => hlist ▸ gridPairToLists_fst_getD_div cy r,
        fun r => hlist ▸ gridPairToLists_snd_getD cy r⟩
    have hv_ex (c : Fin (P.m inp.secParam)) :
        ∃ vr : SublatticeQuot B S,
          ∀ r : Fin (P.n inp.secParam),
            ((vs.getD c.val []).getD r.val 0 : ℝ) = WithLp.ofLp vr.toVec r := by
      have h := mem_support_mapM_range_getD hvs [] c
      rw [hB_eq, hS_eq] at h
      obtain ⟨vr, hlist, _⟩ := mem_support_sampleQuotientModS_exists_sublatticeQuot _ B S
        rfl rfl (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt)
        rfl rfl (fun i j => RowTable.entry_ofMatrix_of_lt S i.isLt j.isLt) hS hSB h
      exact ⟨vr, fun r => hlist ▸ sublatticeQuotToList_spec hB hS hSB vr r⟩
    choose CY hCY_u hCY_y using hcy_ex
    choose V hV using hv_ex
    have hfst (c : ℕ) : (cys.map Prod.fst).getD c [] = (cys.getD c ([], [])).1 :=
      List.getD_map (l := cys) (n := c) (d := ([], [])) Prod.fst
    have hsnd (c : ℕ) : (cys.map Prod.snd).getD c [] = (cys.getD c ([], [])).2 :=
      List.getD_map (l := cys) (n := c) (d := ([], [])) Prod.snd
    simp only [← hfst] at hCY_u
    simp only [← hsnd] at hCY_y
    refine ⟨by simp [combineOutputInt], ?_⟩
    simp only [← hfst, hS_eq]
    rw [combineOutputInt_eq_combineOutput_sub hq B S hS V (fun c => (CY c).1) (fun c => (CY c).2)
      vs (cys.map Prod.fst) (cys.map Prod.snd) hV hCY_u hCY_y z]
    exact Submodule.sub_mem _
      (combineOutput_mem_intLattice B S hS hSB (P.q inp.secParam) hq V (fun c => (CY c).1) z)
      (Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ (z c) (CY c).2.property)

private theorem mr07_rej_base_nonneg (tail : ℕ) :
    0 ≤ 1 - 1 / (16 * (2 * (tail : ℝ) + 6)) := by
  have hden : (1 : ℝ) ≤ 16 * (2 * (tail : ℝ) + 6) := by
    linarith [Nat.cast_nonneg (α := ℝ) tail]
  linarith [div_le_one_of_le₀ hden (by positivity : (0 : ℝ) ≤ 16 * (2 * (tail : ℝ) + 6))]

/-- Nonnegativity of the single-call total-variation budget `mr07SingleCallErr`. -/
theorem mr07SingleCallErr_nonneg (n m tail prec maxTrials extraBits : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2) :
    0 ≤ mr07SingleCallErr n m tail prec maxTrials extraBits ε := by
  have hbase := mr07_rej_base_nonneg tail
  have h1me : 0 < 1 - ε := by linarith
  dsimp only [mr07SingleCallErr]
  positivity

private noncomputable def realCombineCont (P : SISParams) (F : P.Solver) (inp : IncGDDInput)
    (cys : List (List ℤ × List ℤ)) (vs : List (List ℤ)) :
    PMF (EuclideanSpace ℝ (Fin (P.n inp.secParam))) :=
  let κ := inp.secParam
  let n := P.n κ
  let m := P.m κ
  let q := P.q κ
  let cols := (List.range m).map fun c =>
    combineColInt n q inp.basisS (vs.getD c []) (cys.getD c ([], [])).1
  let rows := combineMatrixRowsInt n m cols
  (ProbComp.eval (callSISSolver P F κ rows)).map fun z =>
    listToEuclidean n (combineOutputInt n m q inp.basisS cols vs (cys.map Prod.snd) z)

private noncomputable def realInnerBody (P : SISParams) (F : P.Solver) (inp : IncGDDInput)
    (sSq : ℚ) (j : ℕ) (sgn : Bool) (idx : ℕ) :
    PMF (EuclideanSpace ℝ (Fin (P.n inp.secParam))) :=
  let κ := inp.secParam
  let n := P.n κ
  let m := P.m κ
  let q := P.q κ
  let α : ℤ := if sgn then (idx + 1 : ℤ) else -((idx + 1 : ℤ))
  let scaledTarget : List ℚ := inp.target.map fun x => Rat.divInt (-1) α * x
  (ProbComp.eval ((List.range m).mapM fun i =>
    sampleGridGaussian
      ⟨n, q, inp.basisB, sSq,
        if i = j then scaledTarget else List.replicate n 0,
        inp.tail, inp.prec, inp.maxTrials⟩)).bind fun cys =>
    (ProbComp.eval ((List.range m).mapM fun _ =>
      sampleQuotientModS ⟨n, inp.basisB, inp.basisS, inp.extraBits⟩)).bind
      (realCombineCont P F inp cys)

private noncomputable def singleCallGuessLaw (P : SISParams) (inp : IncGDDInput)
    (hm : 1 ≤ P.m inp.secParam) (hβ : 1 ≤ P.β inp.secParam) :
    PMF (Fin (P.m inp.secParam) × Bool × Fin (Nat.floor (P.β inp.secParam : ℝ))) :=
  let κ := inp.secParam
  let m := P.m κ
  let β := P.β κ
  (ProbComp.eval (sampleModNat (Nat.clog 2 m + inp.extraBits) m)).bind fun j =>
    (PMF.uniformOfFintype Bool).bind fun sgn =>
      (ProbComp.eval (sampleModNat (Nat.clog 2 β + inp.extraBits) β)).map fun idx =>
        (⟨j % m, Nat.mod_lt j hm⟩, sgn,
          ⟨idx % β, by rw [Nat.floor_natCast]; exact Nat.mod_lt idx hβ⟩)

private noncomputable def singleCallGridLaw (P : SISParams) (inp : IncGDDInput)
    (B : Matrix (Fin (P.n inp.secParam)) (Fin (P.n inp.secParam)) ℤ) :
    (Fin (P.m inp.secParam) × Bool × Fin (Nat.floor (P.β inp.secParam : ℝ))) →
    Fin (P.m inp.secParam) → PMF (GridRep B (P.q inp.secParam) × intLattice B) :=
  let κ := inp.secParam
  let n := P.n κ
  let q := P.q κ
  let β := P.β κ
  let sSq : ℚ := inp.rSq * Rat.divInt 4 ((β * β * n : ℕ) : ℤ)
  fun ⟨j, sgn, idx⟩ i =>
    let α : ℤ := if sgn then (idx.val + 1 : ℤ) else -((idx.val + 1 : ℤ))
    let scaledTarget := inp.target.map fun x => Rat.divInt (-1) α * x
    (ProbComp.eval (sampleGridGaussian
      ⟨n, q, inp.basisB, sSq, if i.val = j.val then scaledTarget else List.replicate n 0,
        inp.tail, inp.prec, inp.maxTrials⟩)).map (decodeGridPair B q)

private noncomputable def singleCallQuotLaw (P : SISParams) (inp : IncGDDInput)
    (B S : Matrix (Fin (P.n inp.secParam)) (Fin (P.n inp.secParam)) ℤ) :
    PMF (Fin (P.m inp.secParam) → SublatticeQuot B S) :=
  PMF.piFin fun _ : Fin (P.m inp.secParam) =>
    (ProbComp.eval (sampleQuotientModS
      ⟨P.n inp.secParam, inp.basisB, inp.basisS, inp.extraBits⟩)).map
        (decodeSublatticeQuot B S)

private lemma ratListToEuclidean_wordTarget (n m : ℕ) (t : List ℚ) (α : ℤ)
    (i j : Fin m) :
    ratListToEuclidean n
      (if i.val = j.val then t.map fun x => Rat.divInt (-1) α * x else List.replicate n 0) =
    if i = j then (-((α : ℝ)⁻¹)) • ratListToEuclidean n t else 0 := by
  by_cases hij : i = j
  · subst hij
    ext r
    simp only [↓reduceIte, ratListToEuclidean, PiLp.smul_apply, smul_eq_mul]
    rw [show (t.map fun x => Rat.divInt (-1) α * x).getD r.val 0 =
        Rat.divInt (-1) α * t.getD r.val 0 by
      simpa only [mul_zero] using
        List.getD_map (l := t) (n := r.val) (d := 0) (Rat.divInt (-1) α * ·),
      Rat.divInt_eq_div]
    push_cast
    ring
  · ext r
    simp [hij, show i.val ≠ j.val from fun h => hij (Fin.ext h), ratListToEuclidean,
      List.getD_eq_getElem?_getD]

private lemma realCombineCont_listOfFn_eq (P : SISParams) (F : P.Solver) (inp : IncGDDInput)
    (B S : Matrix (Fin (P.n inp.secParam)) (Fin (P.n inp.secParam)) ℤ)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B)
    (hS_eq : inp.basisS = RowTable.ofMatrix S)
    (CY : Fin (P.m inp.secParam) → GridRep B (P.q inp.secParam) × intLattice B)
    (V : Fin (P.m inp.secParam) → SublatticeQuot B S) :
    realCombineCont P F inp (List.ofFn fun i => gridPairToLists (CY i))
      (List.ofFn fun i => sublatticeQuotToList (V i)) =
    (ProbComp.eval (F inp.secParam
        (combineMatrix B S (P.q inp.secParam) V (fun i => (CY i).1)))).map fun z =>
      combineOutput B S (P.q inp.secParam) V (fun i => (CY i).1) z -
        ∑ i : Fin (P.m inp.secParam),
          z i • ((CY i).2 : EuclideanSpace ℝ (Fin (P.n inp.secParam))) := by
  set cys := List.ofFn fun i => gridPairToLists (CY i)
  set vs := List.ofFn fun i => sublatticeQuotToList (V i)
  let us := cys.map Prod.fst
  let ys := cys.map Prod.snd
  have hvs (c : Fin (P.m inp.secParam)) (r : Fin (P.n inp.secParam)) :
      ((vs.getD c.val []).getD r.val 0 : ℝ) = WithLp.ofLp (V c).toVec r := by
    rw [List.getD_ofFn]
    exact sublatticeQuotToList_spec hB hS hSB (V c) r
  have hus (c : Fin (P.m inp.secParam)) (r : Fin (P.n inp.secParam)) :
      ((us.getD c.val []).getD r.val 0 : ℝ) / (P.q inp.secParam : ℝ) =
        WithLp.ofLp (CY c).1.toVec r := by
    rw [show us.getD c.val [] = (cys.getD c.val ([], [])).1 from
      List.getD_map (l := cys) (n := c.val) (d := ([], [])) Prod.fst, List.getD_ofFn]
    exact gridPairToLists_fst_getD_div (CY c) r
  have hys (c : Fin (P.m inp.secParam)) (r : Fin (P.n inp.secParam)) :
      ((ys.getD c.val []).getD r.val 0 : ℝ) =
        WithLp.ofLp ((CY c).2 : EuclideanSpace ℝ (Fin (P.n inp.secParam))) r := by
    rw [show ys.getD c.val [] = (cys.getD c.val ([], [])).2 from
      List.getD_map (l := cys) (n := c.val) (d := ([], [])) Prod.snd, List.getD_ofFn]
    exact gridPairToLists_snd_getD (CY c) r
  have hfst (c : ℕ) : us.getD c [] = (cys.getD c ([], [])).1 :=
    List.getD_map (l := cys) (n := c) (d := ([], [])) Prod.fst
  dsimp only [realCombineCont]
  simp_rw [← hfst, hS_eq]
  simp only [callSISSolver, pmf_norm]
  rw [makeSISInput_combineMatrix_eq B S hS V (fun i => (CY i).1) vs us hvs hus]
  congr 1
  funext z
  exact combineOutputInt_eq_combineOutput_sub (NeZero.pos _) B S hS V (fun i => (CY i).1)
    (fun i => (CY i).2) vs us ys hvs hus hys z

private lemma eval_singleIncGDDCall_map_listToEuclidean (P : SISParams) (F : P.Solver)
    (inp : IncGDDInput) (hn : 1 ≤ P.n inp.secParam) (hm : 1 ≤ P.m inp.secParam)
    (hβ : 1 ≤ P.β inp.secParam) :
    let κ := inp.secParam
    let sSq := inp.rSq * Rat.divInt 4 ((P.β κ * P.β κ * P.n κ : ℕ) : ℤ)
    (ProbComp.eval (singleIncGDDCall P F inp)).map (listToEuclidean (P.n κ)) =
      (ProbComp.eval (sampleModNat (Nat.clog 2 (P.m κ) + inp.extraBits) (P.m κ))).bind fun j =>
        (PMF.uniformOfFintype Bool).bind fun sgn =>
          (ProbComp.eval (sampleModNat (Nat.clog 2 (P.β κ) + inp.extraBits) (P.β κ))).bind
            fun idx => realInnerBody P F inp sSq j sgn idx := by
  have hnz : ¬ (P.n inp.secParam = 0 ∨ P.m inp.secParam = 0 ∨ P.β inp.secParam = 0) := by omega
  simp only [singleIncGDDCall, ite_eq_right hnz, ProbComp.eval_uniform, pmf_norm, realInnerBody]
  rfl

/-- Exact law equality connecting `singleIncGDDCall` (pushed to `EuclideanSpace`) with
`MR07Core.idealIncGDDStep` instantiated with the decoded finite samplers
`(singleCallGuessLaw, singleCallGridLaw, singleCallQuotLaw)`. -/
private theorem eval_singleIncGDDCall_map_listToEuclidean_eq_idealIncGDDStep
    (P : SISParams) (F : P.Solver) (inp : IncGDDInput)
    (hn : 1 ≤ P.n inp.secParam) (hm : 1 ≤ P.m inp.secParam) (hβ : 1 ≤ P.β inp.secParam)
    (hrSq : 0 < inp.rSq)
    (B S : Matrix (Fin (P.n inp.secParam)) (Fin (P.n inp.secParam)) ℤ)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B)
    (hB_eq : inp.basisB = RowTable.ofMatrix B) (hS_eq : inp.basisS = RowTable.ofMatrix S) :
    (ProbComp.eval (singleIncGDDCall P F inp)).map (listToEuclidean (P.n inp.secParam)) =
      idealIncGDDStep B S hB (P.β inp.secParam : ℝ) (Real.sqrt (inp.rSq : ℝ))
        (by exact_mod_cast hβ) (Real.sqrt_pos.mpr (by exact_mod_cast hrSq))
        (ratListToEuclidean (P.n inp.secParam) inp.target) (F inp.secParam)
        (some (singleCallGuessLaw P inp hm hβ))
        (some (singleCallGridLaw P inp B))
        (some (singleCallQuotLaw P inp B S)) := by
  have hq : 0 < P.q inp.secParam := NeZero.pos _
  rw [eval_singleIncGDDCall_map_listToEuclidean P F inp hn hm hβ]
  simp only [idealIncGDDStep, singleCallGuessLaw, dite_eq_left (And.intro hn hm), pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun j hj =>
    PMF.bind_congr_on_support _ _ _ fun sgn _ =>
      PMF.bind_congr_on_support _ _ _ fun idx hidx => ?_
  have hj_mod : j % P.m inp.secParam = j := Nat.mod_eq_of_lt (lt_of_mem_support_sampleModNat hm hj)
  have hidx_mod : idx % P.β inp.secParam = idx :=
    Nat.mod_eq_of_lt (lt_of_mem_support_sampleModNat hβ hidx)
  have hpi_grid :
      (PMF.piFin fun i : Fin (P.m inp.secParam) => ProbComp.eval (sampleGridGaussian
        ⟨P.n inp.secParam, P.q inp.secParam, inp.basisB,
          inp.rSq * Rat.divInt 4 ((P.β inp.secParam * P.β inp.secParam * P.n inp.secParam : ℕ) : ℤ),
          if i.val = j then inp.target.map fun x =>
            Rat.divInt (-1) (if sgn then (idx + 1 : ℤ) else -((idx + 1 : ℤ))) * x
          else List.replicate (P.n inp.secParam) 0,
          inp.tail, inp.prec, inp.maxTrials⟩)) =
      (PMF.piFin fun i => singleCallGridLaw P inp B (⟨j % P.m inp.secParam, Nat.mod_lt j hm⟩, sgn,
        ⟨idx % P.β inp.secParam,
          (Nat.floor_natCast (R := ℝ) (P.β inp.secParam)).symm ▸ Nat.mod_lt idx hβ⟩) i).map
        (fun CY i => gridPairToLists (CY i)) := by
    rw [← PMF.piFin_map]
    refine congrArg PMF.piFin (funext fun i => ?_)
    simp only [singleCallGridLaw, hj_mod, hidx_mod, PMF.map_comp]
    conv_lhs => rw [← PMF.map_id (ProbComp.eval _)]
    refine PMF.map_congr_on_support _ _ _ fun p hp => ?_
    rw [hB_eq] at hp
    obtain ⟨gy, hlist, hdec⟩ := mem_support_sampleGridGaussian_exists_gridRep _ B rfl rfl
      (fun a b => RowTable.entry_ofMatrix_of_lt B a.isLt b.isLt) hB hq hp
    simpa only [Function.comp_apply, id, hdec] using hlist
  have hpi_quot :
      (PMF.piFin fun _ : Fin (P.m inp.secParam) =>
        ProbComp.eval (sampleQuotientModS
          ⟨P.n inp.secParam, inp.basisB, inp.basisS, inp.extraBits⟩)) =
      (singleCallQuotLaw P inp B S).map (fun V i => sublatticeQuotToList (V i)) := by
    rw [singleCallQuotLaw, ← PMF.piFin_map]
    refine congrArg PMF.piFin (funext fun _ => ?_)
    rw [PMF.map_comp]
    conv_lhs => rw [← PMF.map_id (ProbComp.eval _)]
    refine PMF.map_congr_on_support _ _ _ fun v hv => ?_
    rw [hB_eq, hS_eq] at hv
    obtain ⟨qv, hlist, hdec⟩ := mem_support_sampleQuotientModS_exists_sublatticeQuot _ B S rfl rfl
      (fun a b => RowTable.entry_ofMatrix_of_lt B a.isLt b.isLt) rfl rfl
      (fun a b => RowTable.entry_ofMatrix_of_lt S a.isLt b.isLt) hS hSB hv
    simpa only [Function.comp_apply, id, hdec] using hlist
  simp only [realInnerBody, ProbComp.eval_mapM_range, hpi_grid, hpi_quot, pmf_norm]
  congr 1
  funext CY
  congr 1
  funext V
  exact realCombineCont_listOfFn_eq P F inp B S hB hS hSB hS_eq CY V

private theorem closeTo_singleCallGuessLaw (P : SISParams) (inp : IncGDDInput)
    (hm : 1 ≤ P.m inp.secParam) (hβ : 1 ≤ P.β inp.secParam) :
    letI : Nonempty (Fin (P.m inp.secParam)) := ⟨⟨0, hm⟩⟩
    letI : Nonempty (Fin (Nat.floor (P.β inp.secParam : ℝ))) :=
      ⟨⟨0, Nat.floor_pos.mpr (by exact_mod_cast hβ)⟩⟩
    CloseTo (singleCallGuessLaw P inp hm hβ)
      (PMF.uniformOfFintype (Fin (P.m inp.secParam) × Bool ×
        Fin (Nat.floor (P.β inp.secParam : ℝ))))
      (ENNReal.ofReal ((2 : ℝ) ^ (-(inp.extraBits : ℤ))) +
        ENNReal.ofReal ((2 : ℝ) ^ (-(inp.extraBits : ℤ)))) := by
  let κ := inp.secParam
  have : NeZero (P.m κ) := ⟨Nat.pos_iff_ne_zero.mp hm⟩
  have : NeZero (P.β κ) := ⟨Nat.pos_iff_ne_zero.mp hβ⟩
  have : Nonempty (Fin (P.m κ)) := ⟨⟨0, hm⟩⟩
  have : Nonempty (Fin (Nat.floor (P.β κ : ℝ))) :=
    ⟨⟨0, Nat.floor_pos.mpr (by exact_mod_cast hβ)⟩⟩
  let eβ : Fin (P.β κ) ≃ Fin (Nat.floor (P.β κ : ℝ)) := finCongr (Nat.floor_natCast _).symm
  have h2 := (closeTo_eval_sampleModNat_fin inp.extraBits (P.β κ)).map eβ
  rw [PMF.map_comp, PMF.uniformOfFintype_map_equiv eβ] at h2
  have hbind := (closeTo_eval_sampleModNat_fin inp.extraBits (P.m κ)).bind fun j _ =>
    CloseTo.bind_right (PMF.uniformOfFintype Bool) fun sgn _ =>
      h2.map fun idx => (j, sgn, idx)
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod (Fin (P.m κ)),
    ← Cslib.Probability.PMF.uniformOfFintype_prod Bool]
  simpa only [singleCallGuessLaw, eβ, finCongr_apply, Fin.cast_mk, pmf_norm] using hbind

/-- Full 4-stage `CloseTo` bridge from concrete `singleIncGDDCall` to `MR07Core.idealIncGDDStep`,
discharging both `1 ≤ q * s` and the 1-D dual-mass bound automatically from `hdual`. -/
theorem closeTo_eval_singleIncGDDCall_idealIncGDDStep
    (P : SISParams) (F : P.Solver) (inp : IncGDDInput)
    (hn : 1 ≤ P.n inp.secParam) (hm : 1 ≤ P.m inp.secParam) (hβ : 1 ≤ P.β inp.secParam)
    (hrSq : 0 < inp.rSq) (htail : 1 ≤ inp.tail)
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec)
    (B S : Matrix (Fin (P.n inp.secParam)) (Fin (P.n inp.secParam)) ℤ)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B)
    (hB_eq : inp.basisB = RowTable.ofMatrix B) (hS_eq : inp.basisS = RowTable.ofMatrix S)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε_half : ε ≤ 1 / 2)
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule
        (innerₗ (EuclideanSpace ℝ (Fin (P.n inp.secParam)))) (intLattice B))
        (2 / (2 * Real.sqrt (inp.rSq : ℝ) /
          ((P.β inp.secParam : ℝ) * Real.sqrt (P.n inp.secParam)))) 0 - 1 ≤ ε) :
    let κ := inp.secParam
    let n := P.n κ
    let m := P.m κ
    let β := P.β κ
    let r : ℝ := Real.sqrt (inp.rSq : ℝ)
    have hβR : (1 : ℝ) ≤ (β : ℝ) := by exact_mod_cast hβ
    have hr : 0 < r := Real.sqrt_pos.mpr (by exact_mod_cast hrSq)
    CloseTo
      ((ProbComp.eval (singleIncGDDCall P F inp)).map (listToEuclidean n))
      (idealIncGDDStep B S hB (β : ℝ) r hβR hr (ratListToEuclidean n inp.target) (F κ))
      (ENNReal.ofReal (mr07SingleCallErr n m inp.tail inp.prec inp.maxTrials inp.extraBits ε)) := by
  intro κ n m β r hβR hr
  set q := P.q κ
  have hq : 0 < q := NeZero.pos q
  set sSq : ℚ := inp.rSq * Rat.divInt 4 ((β * β * n : ℕ) : ℤ)
  have hsSq_pos : 0 < sSq := mul_pos hrSq (by rw [Rat.divInt_eq_div]; positivity)
  set s : ℝ := 2 * r / ((β : ℝ) * Real.sqrt n)
  have hs_pos : 0 < s := by positivity
  have hs_eq : s = Real.sqrt (sSq : ℝ) := by
    refine ((Real.sqrt_eq_iff_eq_sq (by positivity) hs_pos.le).mpr ?_).symm
    simp only [sSq, s, r, Rat.divInt_eq_div, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast,
      div_pow, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ inp.rSq by exact_mod_cast hrSq.le),
      Real.sq_sqrt (Nat.cast_nonneg n)]
    push_cast
    ring
  have hqs1 := one_le_q_mul_s_of_dualMass hn hq B hB hs_pos hε_half hdual
  have hdual_int :=
    (gaussianMass_dual_intReal_le_of_intLattice_two_div hn hq B hB hs_pos).trans hdual
  have hbase := mr07_rej_base_nonneg inp.tail
  have h1me : 0 < 1 - ε := by linarith
  rw [eval_singleIncGDDCall_map_listToEuclidean_eq_idealIncGDDStep P F inp hn hm hβ hrSq
    B S hB hS hSB hB_eq hS_eq]
  refine (closeTo_idealIncGDDStep_of_samplers hn hm B S hB (β : ℝ) r hβR hr
    (ratListToEuclidean n inp.target) (F κ)
    (singleCallGuessLaw P inp hm hβ) (singleCallGridLaw P inp B) (singleCallQuotLaw P inp B S)
    (closeTo_singleCallGuessLaw P inp hm hβ)
    (fun j sgn idx i => by
      have h1 := closeTo_eval_sampleGridGaussian_idealGridSample
        ⟨n, q, RowTable.ofMatrix B, sSq,
          if i.val = j.val then inp.target.map fun x =>
            Rat.divInt (-1) (if sgn then (idx.val + 1 : ℤ) else -((idx.val + 1 : ℤ))) * x
          else List.replicate n 0,
          inp.tail, inp.prec, inp.maxTrials⟩
        B rfl rfl (fun a b => RowTable.entry_ofMatrix_of_lt B a.isLt b.isLt)
        hB hsSq_pos hq (hs_eq ▸ hqs1) htail hε0 hε_half (hs_eq ▸ hdual_int) hprec
      change CloseTo _
        (idealGridSample B hB q hq (Real.sqrt (sSq : ℝ)) _ (ratListToEuclidean n _)) _ at h1
      simpa only [singleCallGridLaw, hB_eq, ← hs_eq,
        ratListToEuclidean_wordTarget n m inp.target _ i j] using h1)
    (by
      simpa only [singleCallQuotLaw, hB_eq, hS_eq, (PMF.piFin_const _ m).trans
        (PMF.iid_uniformOfFintype m)] using
        CloseTo.piFin (k := m) fun _ => closeTo_eval_sampleQuotientModS_uniform
          ⟨n, RowTable.ofMatrix B, RowTable.ofMatrix S, inp.extraBits⟩ B S
          (RowTable.wellFormed_ofMatrix B) (RowTable.wellFormed_ofMatrix S)
          rfl rfl (fun a b => RowTable.entry_ofMatrix_of_lt B a.isLt b.isLt)
          rfl rfl (fun a b => RowTable.entry_ofMatrix_of_lt S a.isLt b.isLt) hB hS hSB)).mono
    (le_of_eq ?_)
  dsimp only [mr07SingleCallErr]
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
    two_mul ((2 : ℝ) ^ (-(inp.extraBits : ℤ))),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [add_assoc]
  rfl

/-! ### 7. Denominator-Cleared Minimizer & Amplified `mr07IncGDDReduction` -/

/-- Pure-integer scaled squared Euclidean distance `‖D • v - tNum‖²` (zero rational arithmetic
inside the candidate comparison loop). -/
private def scaledSqDist (n D : ℕ) (tNum v : List ℤ) : ℕ :=
  let diff := (List.range n).map fun i => (D : ℤ) * v.getD i 0 - tNum.getD i 0
  (ListMatrix.dotProduct n diff diff).natAbs

/-- Deterministic exact rational squared-distance minimizer over `cands : List (List ℤ)`,
defaulting to `List.replicate n 0` (which is `0 ∈ intLattice B`), reusing
`BareissElimination.{rowDenomProd, clearRow}`. -/
private def closestRatCand (n : ℕ) (t : List ℚ) (cands : List (List ℤ)) : List ℤ :=
  let D := rowDenomProd t
  let tNum := clearRow t
  cands.foldl
    (fun best v =>
      if scaledSqDist n D tNum v < scaledSqDist n D tNum best then v else best)
    (List.replicate n 0)

private theorem scaledSqDist_cast_eq (n : ℕ) (t : List ℚ) (v : List ℤ) :
    ((scaledSqDist n (rowDenomProd t) (clearRow t) v : ℕ) : ℝ) =
      ((rowDenomProd t : ℝ) ^ 2) * ‖listToEuclidean n v - ratListToEuclidean n t‖ ^ 2 := by
  set D := rowDenomProd t
  let diff := (List.range n).map fun i => (D : ℤ) * v.getD i 0 - (clearRow t).getD i 0
  have hdot : ListMatrix.dotProduct n diff diff =
      ∑ i : Fin n, diff.getD i.val 0 * diff.getD i.val 0 := by
    simp only [ListMatrix.dotProduct_eq, _root_.dotProduct, ofList_apply]
  have hnn : 0 ≤ ListMatrix.dotProduct n diff diff :=
    hdot ▸ Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  change (((ListMatrix.dotProduct n diff diff).natAbs : ℕ) : ℝ) = _
  rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnn, hdot, Int.cast_sum,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ht_clear : (((clearRow t).getD i.val 0 : ℤ) : ℝ) = (D : ℝ) * (t.getD i.val 0 : ℝ) := by
    by_cases hi : i.val < t.length
    · rw [List.getD_eq_getElem _ _ (by simp [clearRow, hi]), List.getD_eq_getElem _ _ hi]
      simpa only [clearRow, List.getElem_map, Rat.cast_intCast, Rat.cast_mul,
        Rat.cast_natCast] using
        congrArg (Rat.cast : ℚ → ℝ) (cast_clearRow_mem (List.getElem_mem hi))
    · rw [List.getD_eq_default _ _ (by simp only [clearRow, List.length_map]; omega),
        List.getD_eq_default _ _ (by omega)]
      simp
  rw [List.getD_map_range _ 0 i.isLt]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, ht_clear, PiLp.sub_apply,
    listToEuclidean, ratListToEuclidean, Real.norm_eq_abs, sq_abs]
  ring

private theorem closestRatCand_foldl_props (n D : ℕ) (tNum : List ℤ)
    (init : List ℤ) (cands : List (List ℤ)) :
    let step := fun best v =>
      if scaledSqDist n D tNum v < scaledSqDist n D tNum best then v else best
    let res := cands.foldl step init
    (res = init ∨ res ∈ cands) ∧
    scaledSqDist n D tNum res ≤ scaledSqDist n D tNum init ∧
    (∀ v ∈ cands, scaledSqDist n D tNum res ≤ scaledSqDist n D tNum v) := by
  induction cands generalizing init with
  | nil => simp
  | cons a rest ih =>
    intro step
    simp only [List.foldl_cons]
    obtain ⟨hmem, hle_next, hle_rest⟩ := ih (step init a)
    dsimp only [step] at hmem hle_next hle_rest ⊢
    split_ifs at hmem hle_next hle_rest ⊢ with h
    · refine ⟨hmem.elim
          (fun h1 => Or.inr <| by
            rw [h1]
            exact List.mem_cons_self)
          (fun h1 => Or.inr (List.mem_cons_of_mem a h1)), by omega, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hle_next
      · exact hle_rest v hv'
    · refine ⟨hmem.imp id (List.mem_cons_of_mem a), hle_next, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv'
      · omega
      · exact hle_rest v hv'

private theorem closestRatCand_mem_or_zero (n : ℕ) (t : List ℚ) (cands : List (List ℤ)) :
    closestRatCand n t cands = List.replicate n 0 ∨ closestRatCand n t cands ∈ cands :=
  (closestRatCand_foldl_props n (rowDenomProd t) (clearRow t) (List.replicate n 0) cands).1

private theorem closestRatCand_norm_le (n : ℕ) (t : List ℚ) {cands : List (List ℤ)}
    {v : List ℤ} (hv : v ∈ cands) :
    ‖listToEuclidean n (closestRatCand n t cands) - ratListToEuclidean n t‖ ≤
      ‖listToEuclidean n v - ratListToEuclidean n t‖ := by
  have hR : ((scaledSqDist n (rowDenomProd t) (clearRow t) (closestRatCand n t cands) : ℕ) : ℝ) ≤
      ((scaledSqDist n (rowDenomProd t) (clearRow t) v : ℕ) : ℝ) :=
    Nat.cast_le.mpr
      ((closestRatCand_foldl_props n (rowDenomProd t) (clearRow t) (List.replicate n 0) cands).2.2
        v hv)
  rw [scaledSqDist_cast_eq, scaledSqDist_cast_eq] at hR
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (le_of_mul_le_mul_left hR (sq_pos_of_pos (Nat.cast_pos.mpr (rowDenomProd_pos t))))

private theorem computableInPolyTime_scaledSqDist :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ × List ℤ) × List ℤ => scaledSqDist p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encProd (encProd encUnary (encProd encNat (encList encIntBin))) (encList encIntBin))
      encNat := by
  polytime [scaledSqDist]

private theorem computableInPolyTime_closestRatCand :
    ComputableInPolyTime
      (fun p : (ℕ × List ℚ) × List (List ℤ) => closestRatCand p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary (encList encRat)) (encList (encList encIntBin)))
      (encList encIntBin) := by
  let encIn := encProd (encProd encUnary (encList encRat)) (encList (encList encIntBin))
  let encPar := encProd encUnary (encProd encNat (encList encIntBin))
  let encVec := encList encIntBin
  let par : (ℕ × List ℚ) × List (List ℤ) → ℕ × ℕ × List ℤ :=
    fun p => (p.1.1, (rowDenomProd p.1.2, clearRow p.1.2))
  let init : (ℕ × List ℚ) × List (List ℤ) → List ℤ := fun p => List.replicate p.1.1 0
  let step : (ℕ × ℕ × List ℤ) → List ℤ → List ℤ → List ℤ :=
    fun par best v =>
      if scaledSqDist par.1 par.2.1 par.2.2 v < scaledSqDist par.1 par.2.1 par.2.2 best
      then v else best
  have _ := computableInPolyTime_scaledSqDist
  have hinit : ComputableInPolyTime init encIn encVec := by polytime [init, encIn, encVec]
  obtain ⟨cI, dI, hcI⟩ := hinit.polyBounded_length.exists_le
  let B : (ℕ × List ℚ) × List (List ℤ) → ℕ := fun p =>
    cI * ((encIn p).length + 1) ^ dI + (encIn p).length
  exact ComputableInPolyTime.foldlWith (encA := encVec) (encB := encVec)
    (encL := encList encVec) (encP := encPar)
    (par := par) (list := Prod.snd) (init := init) (step := step)
    (by realize_ppt [par]) (by realize_ppt) hinit
    (by realize_ppt [step]) (B := B) (by
      dsimp only [B]
      growth_poly)
    fun p i _ => by
      have hmem := (closestRatCand_foldl_props p.1.1 (rowDenomProd p.1.2)
        (clearRow p.1.2) (init p) (p.2.take i)).1
      rcases hmem with heq | hmem_take
      · rw [heq]
        exact (hcI p).trans (Nat.le_add_right _ _)
      · have hlen1 : (encVec ((p.2.take i).foldl (step (par p)) (init p))).length ≤
            (encList encVec p.2).length :=
          SizedListEncoding.length_elem_le p.2 _ (List.mem_of_mem_take hmem_take)
        have hlen2 : (encList encVec p.2).length ≤ (encIn p).length := by enc_len [encIn, encVec]
        exact (hlen1.trans hlen2).trans (Nat.le_add_left _ _)

/-- Amplified strict-PPT `IncGDD` reduction: runs `inp.trials` independent calls to
`singleIncGDDCall P F inp` via `OracleComp.replicate` and outputs the closest lattice vector to
`inp.target`. -/
noncomputable def mr07IncGDDReduction (P : SISParams) (F : P.Solver) (inp : IncGDDInput) :
    ProbComp (List ℤ) := do
  let cands ← OracleComp.replicate inp.trials (singleIncGDDCall P F inp)
  pure (closestRatCand (P.n inp.secParam) inp.target cands)

/-- Strict-PPT efficiency certificate for `mr07IncGDDReduction` (finite step toward
`[MicciancioRegev2007]` Theorem 5.9). -/
theorem isPPTOn_mr07IncGDDReduction {P : SISParams} (hP : MR07ParamPolyTime P)
    {F : P.Solver} (hF : F.IsPPT) :
    IsPPTOn IncGDDInput.enc (encList encIntBin) (mr07IncGDDReduction P F) := by
  have _ := isPPTOn_singleIncGDDCall hP hF
  have _ := computableInPolyTime_closestRatCand
  realize_ppt [mr07IncGDDReduction]

/-- Unconditional lattice membership on 100% of the support of `mr07IncGDDReduction`. -/
theorem mem_support_mr07IncGDDReduction_mem_intLattice
    (P : SISParams) (F : P.Solver) (inp : IncGDDInput)
    (B S : Matrix (Fin (P.n inp.secParam)) (Fin (P.n inp.secParam)) ℤ)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B)
    (hB_eq : inp.basisB = RowTable.ofMatrix B) (hS_eq : inp.basisS = RowTable.ofMatrix S)
    {v : List ℤ} (hv : v ∈ (ProbComp.eval (mr07IncGDDReduction P F inp)).support) :
    v.length = P.n inp.secParam ∧ listToEuclidean (P.n inp.secParam) v ∈ intLattice B := by
  supp_cases hv [mr07IncGDDReduction] with ⟨cands, hcands, rfl⟩
  rw [ProbComp.mem_support_replicate_iff] at hcands
  rcases closestRatCand_mem_or_zero (P.n inp.secParam) inp.target cands with heq | hmem
  · exact ⟨by simp [heq], heq ▸ listToEuclidean_replicate_zero _ ▸ (intLattice B).zero_mem⟩
  · exact mem_support_singleIncGDDCall_mem_intLattice P F inp B S hB hS hSB hB_eq hS_eq
      (hcands.2 _ hmem)

/-- Finite-parameter amplified `IncGDD` failure bound (step toward `[MicciancioRegev2007]`
Theorem 5.9, §5.2, pp. 22–24): combining `closeTo_eval_singleIncGDDCall_idealIncGDDStep`,
`MR07Core.incGDD_succProb_of_closeTo_idealIncGDDStep`, and independent amplification via
`OracleComp.replicate`. -/
theorem mr07IncGDDReduction_succProb_ge
    (P : SISParams) (F : P.Solver) (inp : IncGDDInput)
    (hn : 1 ≤ P.n inp.secParam) (hm : 1 ≤ P.m inp.secParam) (hβ : 1 ≤ P.β inp.secParam)
    (hrSq : 0 < inp.rSq) (htail : 1 ≤ inp.tail)
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec)
    (B S : Matrix (Fin (P.n inp.secParam)) (Fin (P.n inp.secParam)) ℤ)
    (hB : B.det ≠ 0) (hS : S.det ≠ 0) (hSB : intLattice S ≤ intLattice B)
    (hB_eq : inp.basisB = RowTable.ofMatrix B) (hS_eq : inp.basisS = RowTable.ofMatrix S)
    {g ε pSingle : ℝ} (hg : 0 < g) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 1 / (400 * max 1 (Real.sqrt (P.m inp.secParam))))
    (hq : g * (P.n inp.secParam : ℝ) * Real.sqrt (P.m inp.secParam) * (P.β inp.secParam : ℝ) ≤
      (P.q inp.secParam : ℝ))
    (hdual : gaussianMass (LinearMap.BilinForm.dualSubmodule
        (innerₗ (EuclideanSpace ℝ (Fin (P.n inp.secParam)))) (intLattice B))
        (2 / (2 * Real.sqrt (inp.rSq : ℝ) /
          ((P.β inp.secParam : ℝ) * Real.sqrt (P.n inp.secParam)))) 0 - 1 ≤ ε)
    (hp_le :
      pSingle ≤
        (1 / 3 : ℝ) *
          ((sisEll2Advantage (P.q inp.secParam) (P.β inp.secParam : ℝ) (F inp.secParam) : ℝ) /
              (2 * (P.β inp.secParam : ℝ) * (P.m inp.secParam : ℝ)) -
            (P.m inp.secParam : ℝ) * ε / (2 * (1 - ε))) -
        mr07SingleCallErr (P.n inp.secParam) (P.m inp.secParam)
          inp.tail inp.prec inp.maxTrials inp.extraBits ε) :
    let κ := inp.secParam
    let n := P.n κ
    let r : ℝ := Real.sqrt (inp.rSq : ℝ)
    let t := ratListToEuclidean n inp.target
    ((ProbComp.eval (mr07IncGDDReduction P F inp)).toOuterMeasure
      {v | ¬ (v.length = n ∧ IncGDD.IsSolution g (intLattice B) (intColCast B S hB) t r
        (listToEuclidean n v))}).toReal ≤
      (1 - pSingle) ^ inp.trials := by
  intro κ n r t
  set m := P.m κ
  set β := P.β κ
  have hε_half : ε ≤ 1 / 2 :=
    hε.trans <| by
      rw [div_le_iff₀ (by positivity)]
      linarith [le_max_left (1 : ℝ) (Real.sqrt m)]
  have hη0 := mr07SingleCallErr_nonneg n m inp.tail inp.prec inp.maxTrials inp.extraBits hε0 hε_half
  have hclose := closeTo_eval_singleIncGDDCall_idealIncGDDStep P F inp hn hm hβ hrSq htail hprec
    B S hB hS hSB hB_eq hS_eq hε0 hε_half hdual
  have hsucc := incGDD_succProb_of_closeTo_idealIncGDDStep hn hm B S hB hS hSB
    (by exact_mod_cast hβ) hg (Real.sqrt_pos.mpr (by exact_mod_cast hrSq))
    hε0 hε hη0 hq hdual t (F κ) _ hclose
  rw [Nat.floor_natCast, PMF.toOuterMeasure_map_apply] at hsucc
  let Good : Set (List ℤ) := {v | IncGDD.IsSolution g (intLattice B) (intColCast B S hB) t r
    (listToEuclidean n v)}
  have hsingle_fail :
      ((ProbComp.eval (singleIncGDDCall P F inp)).toOuterMeasure Goodᶜ).toReal ≤ 1 - pSingle := by
    rw [Cslib.Probability.PMF.toOuterMeasure_toReal_compl]
    exact sub_le_sub_left (hp_le.trans hsucc) 1
  let isBad : List ℤ → Bool := fun v => by classical exact decide (v ∈ Goodᶜ)
  have hisBad_eq : {v | isBad v = true} = Goodᶜ := Set.ext fun v => by simp [isBad]
  have hmap : ProbComp.eval (mr07IncGDDReduction P F inp) =
      (ProbComp.eval (OracleComp.replicate inp.trials (singleIncGDDCall P F inp))).map
        (closestRatCand n inp.target) := by
    simp only [mr07IncGDDReduction, pmf_norm]
    rfl
  have hmeas_le :
      ((ProbComp.eval (mr07IncGDDReduction P F inp)).toOuterMeasure
        {v | ¬ (v.length = n ∧ IncGDD.IsSolution g (intLattice B) (intColCast B S hB) t r
          (listToEuclidean n v))}).toReal ≤
      ((ProbComp.eval (OracleComp.replicate inp.trials (singleIncGDDCall P F inp))).toOuterMeasure
        {cands | ∀ c ∈ cands, isBad c = true}).toReal := by
    rw [hmap, PMF.toOuterMeasure_map_apply]
    refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono_on_support _
      fun cands hsupp hfail c hc => ?_
    simp only [isBad, Set.mem_compl_iff, decide_eq_true_eq]
    intro hgood
    have hbest := mem_support_mr07IncGDDReduction_mem_intLattice P F inp B S hB hS hSB hB_eq hS_eq
      <| by
        rw [hmap, PMF.mem_support_map_iff]
        exact ⟨cands, hsupp, rfl⟩
    exact hfail ⟨hbest.1, hbest.2, (closestRatCand_norm_le n inp.target hc).trans hgood.dist_le⟩
  rw [ProbComp.toOuterMeasure_replicate_forall, hisBad_eq, ENNReal.toReal_pow] at hmeas_le
  exact hmeas_le.trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hsingle_fail inp.trials)

end Cslib.Crypto.SIS.MR07
