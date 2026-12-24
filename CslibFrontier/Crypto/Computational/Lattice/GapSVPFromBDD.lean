/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Quantum.HybridQPT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import CslibFrontier.Computability.Probabilistic.PPT
public import CslibFrontier.Crypto.Computational.Lattice.BDD
public import CslibFrontier.Crypto.Computational.Lattice.GapSVPHard
public import CslibFrontier.Crypto.Computational.Lattice.ShortestVector
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Foundations.Data.Matrix.RowTable

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Computational.SIS.MR07Samplers
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Foundations.Probability.Gaussian.DiscreteShift
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.List.GetD

/-!
# Strict-PPT `GapSVP` to `BDD` Reduction (Finite-Parameter Step toward `#1213`)

This module defines the irrational-free structured multi-tape Turing-machine input `BDDInput` (the
`GapSVP` input `GapSVPInput` is in `CslibFrontier.Crypto.Computational.Lattice.GapSVPHard`) and
provides a finite-parameter strict probabilistic polynomial-time (`IsPPTOn`)
intermediate step toward `#1213` (not a registered asymptotic cited endpoint; cf.
`CslibFrontier/Crypto/Computational/SIS/MR07Reduction.lean`). It defines a `k`-trial fine-grid
Gaussian distance test (`Cslib.Crypto.gapSVPOfBDD`) mapping finite `GapSVP_γ` inputs to `BDD`
queries, with an unconditional strict-PPT (`IsPPTOn`) certificate, concrete per-instance
NO-instance completeness, and unconditional YES-instance soundness against arbitrary (possibly
adversarial) `BDD` algorithms. The analysis is carried out for arbitrary `PMF`-valued `BDD` solvers
(`Cslib.Crypto.gapSVPOfBDDPMF`, with a hybrid quantum-classical polynomial-time
`Cslib.Quantum.IsHybridQPTOn` certificate), and the `ProbComp` formulation `gapSVPOfBDD` is
recovered as an exact specialization via `Cslib.Crypto.eval_gapSVPOfBDD`.

## Scope and deviations

* **Finite-parameter step (not an asymptotic endpoint):** `gapSVPOfBDD_no_prob_ge` and
  `gapSVPOfBDD_yes_prob_ge` state concrete per-instance bounds for a fixed full-rank integer basis
  `B : Matrix (Fin n) (Fin n) ℤ`, rational squared threshold `dSq > 0`, and trial count `k : ℕ`,
  leaving the asymptotic `#1213` promise-problem reduction open.
* **Fine-grid discretization:** Rather than sampling continuous Gaussians over `ℝⁿ`, each trial
  samples from the discrete Gaussian on the fine grid `(1 / dSq.den) ℤⁿ` via
  `MR07.sampleGridGaussian` at width `s = 8 √dSq`, incurring an explicit per-trial `CloseTo`
  discrepancy of at most `1 / (64 * (k + 1))`.
* **Approximation-factor mapping:** NO-instance completeness assumes `γ ≥ 16 √n` and queries `A`
  on length-`n` rational target vectors at squared radius `64 n dSq` (`d' = 8 √n √dSq`), so
  `2 d' < λ₁(L(B))` whenever `GapSVP.IsNo γ (intLattice B) √dSq`; this maps `GapSVP_γ` to
  `BDD_{γ / (16 √n)}` (relative decoding radius `d' / λ₁(L(B)) < 8 √n / γ ≤ 1 / 2`).
* **Non-triviality regime:** At `k = 4`, YES-instance soundness gives `≥ 1 - (2 / 3) ^ 4 =
  65 / 81 ≥ 3 / 4` for all `n ≥ 1`, while the NO-instance lower bound
  `1 - k * (δ_BDD + (1 / 4) ^ n + 1 / (64 * (k + 1)))` is negative at `n = 1, k = 4`
  (`4 * (1 / 4 + 1 / 320) > 1`), becomes strictly positive for `n ≥ 2` at small `δ_BDD` (e.g.,
  `39 / 80` at `n = 2, k = 4, δ_BDD = 1 / 16`), and exceeds `2 / 3` for `n ≥ 4, k = 4,
  δ_BDD ≤ 1 / 16` (`231 / 320 > 2 / 3`).

## Construction

Given a `BDD` algorithm `A : BDDInput → ProbComp (List ℤ)`, a trial count `k : ℕ`, and a
`GapSVPInput` `(secParam, basisB, distSq)` with dimension `n = basisB.numRows`:

1. Set the fine grid modulus `M = distSq.den` (`M ≥ 1`), Gaussian squared width `s² = 64 · distSq`
   (`s = 8 √distSq`, ensuring `M · s ≥ 8` whenever `distSq > 0`), and explicit polytime unary
   sampler parameters so that each trial's grid-sampling `CloseTo` discrepancy is at most
   `1 / (64 * (k + 1))`.
2. In each independent trial:
   - Draw `(u, y) ← sampleGridGaussian ⟨n, M, basisB, 64 · distSq, 0, tail, prec, maxTrials⟩`,
     realizing `u / M = (-r) mod P(B)` and `y = r + u / M ∈ L(B)` for `r ~ D_{(1 / M) ℤⁿ, s, 0}`.
   - Query `x ← A ⟨secParam, basisB, u / M, 64 · n · distSq⟩` on a length-`n` target vector with
     radius `d' = 8 √n √distSq = s √n`.
   - Vote `false` (`NO`) if `x` matches `y` in its first `n` coordinates, and `true` (`YES`)
     otherwise.
3. Repeat `k` independent trials (`gapSVPOfBDD`) and output `false` (`NO`) iff all `k` trials vote
   `NO` (else `true` = `YES`).

## Main definitions

* `Cslib.Crypto.BDDInput`, `Cslib.Crypto.BDDInput.enc`: structured input and encoding for `BDD`.
* `Cslib.Crypto.gapSVPOfBDD`: finite-parameter `k`-trial fine-grid Gaussian distance test from
  `GapSVP_γ` inputs to `BDD` (step toward `#1213`).
* `Cslib.Crypto.gapSVPOfBDDPMF`: the same test for an arbitrary `PMF`-valued `BDD` solver.

## Main results

* `Cslib.Crypto.isPPTOn_gapSVPOfBDD`: unconditional strict-PPT certificate for `gapSVPOfBDD`
  from any strict-PPT `BDD` solver `A` and polytime unary trial schedule `k`.
* `Cslib.Crypto.eval_gapSVPOfBDD`, `Cslib.Crypto.isHybridQPTOn_gapSVPOfBDDPMF`: `ProbComp.eval`
  agrees with `gapSVPOfBDDPMF`, and `gapSVPOfBDDPMF` is hybrid-QPT for any `IsHybridQPTOn` solver.
* `Cslib.Crypto.gapSVPOfBDDPMF_no_prob_ge`, `Cslib.Crypto.gapSVPOfBDDPMF_yes_prob_ge`: the
  bounds below for arbitrary `PMF`-valued solvers.
* `Cslib.Crypto.gapSVPOfBDD_no_prob_ge`: finite-parameter NO-instance completeness step toward
  `#1213`: when `16 √n ≤ γ`, `GapSVP.IsNo γ (intLattice B) √dSq`, and `A` solves valid length-`n`,
  radius-`8 √n √dSq` `BDD` instances (mapping `GapSVP_γ` to `BDD_{γ / (16 √n)}`) with probability
  `≥ 1 - δ_BDD`, `gapSVPOfBDD` outputs `false` (`NO`) with probability at least
  `1 - k * (δ_BDD + (1 / 4) ^ n + 1 / (64 * (k + 1)))` (negative at `n = 1, k = 4`; non-trivial
  for `n ≥ 2` and `> 2 / 3` for `n ≥ 4, k = 4, δ_BDD ≤ 1 / 16`).
* `Cslib.Crypto.gapSVPOfBDD_yes_prob_ge`: finite-parameter unconditional YES-instance soundness
  step toward `#1213`: for *any* `A : BDDInput → ProbComp (List ℤ)` (without correctness or
  efficiency assumptions), whenever `1 ≤ n` and `GapSVP.IsYes (intLattice B) √dSq`, `gapSVPOfBDD`
  outputs `true` (`YES`) with probability at least `1 - (2 / 3) ^ k` (in particular,
  `≥ 65 / 81 ≥ 3 / 4` at `k = 4`).

## References

Cited only as general background on lattice problems and worst-case to average-case reductions
(exact section and lemma locators were not locally inspected against the primary PDFs, and this
fine-grid `GapSVP → BDD` distance test is not attributed to `[Regev2009]`):

* [C. Peikert, *A Decade of Lattice Cryptography*][Peikert2016]
* [O. Regev, *On Lattices, Learning with Errors, Random Linear Codes, and
  Cryptography*][Regev2009]
-/

public section

namespace Cslib.Crypto

open Cslib Cslib.Crypto.SIS.MR07 Cslib.LinearAlgebra Cslib.Probability Cslib.ProbComp
open Cslib.Quantum (IsHybridQPTOn)
open Module ProbabilityTheory Turing.MultiTapeTM ComputableInPolyTime ZLattice
open scoped GridSampleInput IntTable BigOperators ENNReal NNReal
  RealInnerProductSpace _root_.Matrix

/-! ### 1. Structured Turing-Machine Inputs for `BDD` and `GapSVP` -/

/-- Irrational-free structured input for bounded distance decoding (`BDD`): unary security
parameter, row-major integer basis matrix (`IntTable`), rational target vector, and exact rational
squared distance bound `distSq`. -/
structure BDDInput where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Row-major integer basis matrix whose columns generate the lattice `L(B)`. -/
  basisB : IntTable
  /-- Rational target vector `t ∈ ℚ^n`. -/
  target : List ℚ
  /-- Exact rational squared distance bound `d²`. -/
  distSq : ℚ
  deriving DecidableEq, Repr

namespace BDDInput

/-- Length-framed `enc_structure` bit-string layout for `BDDInput`: encodes the tuple
`(secParam, basisB, target, distSq)` using `encUnary`, `IntTable.enc`, `encList encRat`, and
`encRat` in order. -/
enc_structure enc : BDDInput where
  secParam : encUnary,
  basisB : IntTable.enc,
  target : (encList encRat),
  distSq : encRat

end BDDInput

open scoped BDDInput GapSVPInput

attribute [local irreducible] BDDInput.enc GapSVPInput.enc GridSampleInput.enc IntTable.enc
  encRat encIntBin encNat encUnary

/-! ### 2. Grid-Sampler Parameter Schedules & Quantitative Bounds -/

private def gapSVPTail (n k : ℕ) : ℕ :=
  Nat.clog 2 (48 * (n + 1) * (k + 1) + 1) + 2

private def gapSVPPrec (n k : ℕ) : ℕ :=
  let t := gapSVPTail n k
  Nat.clog 2 (48 * (n + 1) * (k + 1) * (8 * t + 24) + 1) + 4

private def gapSVPMaxTrials (n k : ℕ) : ℕ :=
  let t := gapSVPTail n k
  16 * (2 * t + 6) * t

private noncomputable def gapSVPGridErr (n k : ℕ) : ℝ :=
  let t := gapSVPTail n k
  let prec := gapSVPPrec n k
  let maxTrials := gapSVPMaxTrials n k
  let ε : ℝ := 1 / 400
  (n : ℝ) *
    ((1 - 1 / (16 * (2 * (t : ℝ) + 6))) ^ maxTrials
      + (8 * (t : ℝ) + 24) / (2 : ℝ) ^ prec
      + (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (t : ℝ) ^ 2)))

private theorem gapSVP_hprec_ok (n k : ℕ) :
    8 * (2 * gapSVPTail n k + 6) ≤ 2 ^ gapSVPPrec n k :=
  sampleGridGaussian_hprec_ok (W := 48 * (n + 1) * (k + 1)) (Nat.succ_le_of_lt (by positivity))

private theorem gapSVPGridErr_nonneg (n k : ℕ) : 0 ≤ gapSVPGridErr n k := by
  unfold gapSVPGridErr
  have hd : (1 : ℝ) ≤ 16 * (2 * (gapSVPTail n k : ℝ) + 6) := by
    linarith [Nat.cast_nonneg (α := ℝ) (gapSVPTail n k)]
  have hbase : 0 ≤ 1 - 1 / (16 * (2 * (gapSVPTail n k : ℝ) + 6)) := by
    have : 1 / (16 * (2 * (gapSVPTail n k : ℝ) + 6)) ≤ 1 := div_le_one_of_le₀ hd (by positivity)
    linarith
  positivity

private theorem gapSVPGridErr_le (n k : ℕ) :
    gapSVPGridErr n k ≤ 1 / (64 * ((k : ℝ) + 1)) := by
  have h3 := sampleGridGaussian_threeTermErr_le
    (W := 48 * (n + 1) * (k + 1)) (Nat.succ_le_of_lt (by positivity)) (ε := 1 / 400) le_rfl
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc
    gapSVPGridErr n k
        ≤ (n : ℝ) * (3 / (4 * ((48 * (n + 1) * (k + 1) : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
    _ ≤ ((n : ℝ) + 1) * (3 / (4 * (48 * ((n : ℝ) + 1) * ((k : ℝ) + 1)))) := by
          push_cast
          gcongr
          linarith
    _ = 1 / (64 * ((k : ℝ) + 1)) := by
          field_simp [hn1.ne', hk.ne']
          ring

private theorem gapSVP_grid_scale_ge_eight {dSq : ℚ} (hdSq : 0 < dSq) :
    (8 : ℝ) ≤ (dSq.den : ℝ) * Real.sqrt ((64 * dSq : ℚ) : ℝ) := by
  have hnum_pos : (0 : ℤ) < dSq.num := Rat.num_pos.mpr hdSq
  have hnum1 : (1 : ℝ) ≤ (dSq.num : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ dSq.num by omega)
  have hden1 : (1 : ℝ) ≤ (dSq.den : ℝ) := by exact_mod_cast dSq.den_pos
  have hden0 : (dSq.den : ℝ) ≠ 0 := by positivity
  have hcast : (dSq : ℝ) = (dSq.num : ℝ) / (dSq.den : ℝ) := Rat.cast_def dSq
  have hsq : (8 : ℝ) ^ 2 ≤ ((dSq.den : ℝ) * Real.sqrt ((64 * dSq : ℚ) : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by exact_mod_cast (show (0 : ℚ) ≤ 64 * dSq by positivity))]
    push_cast
    rw [hcast]
    have heq : (dSq.den : ℝ) ^ 2 * (64 * ((dSq.num : ℝ) / (dSq.den : ℝ))) =
        64 * (dSq.num : ℝ) * (dSq.den : ℝ) := by
      field_simp [hden0]
    rw [heq]
    nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

private theorem gapSVP_dualMass_intReal_le {dSq : ℚ} (hdSq : 0 < dSq) :
    ZLattice.gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) intLatticeReal)
        (1 / ((dSq.den : ℝ) * Real.sqrt ((64 * dSq : ℚ) : ℝ))) 0 - 1 ≤
      1 / 400 := by
  set s' : ℝ := (dSq.den : ℝ) * Real.sqrt ((64 * dSq : ℚ) : ℝ)
  have hs8 : (8 : ℝ) ≤ s' := gapSVP_grid_scale_ge_eight hdSq
  refine ZLattice.gaussianMass_dual_sub_one_le_of_gap intLatticeReal s' (by linarith) 1 one_pos
    (fun _ hw => ZLattice.one_le_norm_of_mem_dualSubmodule_intLatticeReal hw)
    (1 / 400) (by norm_num) ?_
  rw [Module.finrank_self, pow_one, one_pow, mul_one]
  have harg : -3 * Real.pi * s' ^ 2 / 4 ≤ -((10 : ℕ) : ℝ) := by
    cast_nlinarith [Real.pi_gt_three]
  have hexp : Real.exp (-3 * Real.pi * s' ^ 2 / 4) ≤ (1 / 2 : ℝ) ^ (10 : ℕ) :=
    (Real.exp_le_exp.mpr harg).trans (Real.exp_le_half_pow 10 le_rfl)
  linarith [show (2 : ℝ) * (1 / 2 : ℝ) ^ (10 : ℕ) ≤ (1 / 400 : ℝ) / (1 + 1 / 400) by norm_num]

/-! ### 3. Reduction Algorithm & Strict-PPT Certificate -/

private noncomputable def gapSVPOfBDDTrial (A : BDDInput → ProbComp (List ℤ)) (k : ℕ)
    (inp : GapSVPInput) : ProbComp Bool := do
  let n := inp.basisB.numRows
  let M := inp.distSq.den
  let tail := gapSVPTail n k
  let prec := gapSVPPrec n k
  let maxTrials := gapSVPMaxTrials n k
  let gsInp : GridSampleInput :=
    ⟨n, M, inp.basisB, 64 * inp.distSq, List.replicate n 0, tail, prec, maxTrials⟩
  let (u, y) ← sampleGridGaussian gsInp
  let target : List ℚ := (List.range n).map fun i => Rat.divInt (u.getD i 0) (M : ℤ)
  let dPrimeSq : ℚ := 64 * (n : ℚ) * inp.distSq
  let x ← A ⟨inp.secParam, inp.basisB, target, dPrimeSq⟩
  pure (!((List.range n).all fun i => decide (x.getD i 0 = y.getD i 0)))

/-- Finite-parameter step toward `#1213` (not a registered asymptotic endpoint): `k`-trial
fine-grid `(1 / dSq.den) ℤⁿ` Gaussian distance test mapping `GapSVP_γ` inputs to length-`n` `BDD`
queries at squared radius `64 n dSq`. Outputs `false` (`NO`) iff every trial votes `NO`, and
`true` (`YES`) if at least one trial votes `YES`. -/
noncomputable def gapSVPOfBDD (A : BDDInput → ProbComp (List ℤ)) (k : ℕ)
    (inp : GapSVPInput) : ProbComp Bool :=
  (fun c => decide (0 < c)) <$> OracleComp.countTrue k (gapSVPOfBDDTrial A k inp)

@[local fun_prop]
private theorem computableInPolyTime_gapSVPTail {α : Type} {encIn : α ↪ List Bool}
    {n k : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => gapSVPTail (n a) (k a)) encIn encUnary := by
  realize_ppt [gapSVPTail]

@[local fun_prop]
private theorem computableInPolyTime_gapSVPPrec {α : Type} {encIn : α ↪ List Bool}
    {n k : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => gapSVPPrec (n a) (k a)) encIn encUnary := by
  realize_ppt [gapSVPPrec]

@[local fun_prop]
private theorem computableInPolyTime_gapSVPMaxTrials {α : Type} {encIn : α ↪ List Bool}
    {n k : α → ℕ} (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun a => gapSVPMaxTrials (n a) (k a)) encIn encUnary := by
  realize_ppt [gapSVPMaxTrials]

/-- Finite-parameter step toward `#1213`: unconditional strict-PPT certificate for `gapSVPOfBDD`.
If `A` is `IsPPTOn BDDInput.enc (encList encIntBin)` and `k` is computable in polynomial time in
unary from `GapSVPInput.enc`, then `fun inp => gapSVPOfBDD A (k inp) inp` is
`IsPPTOn GapSVPInput.enc encBool`. -/
theorem isPPTOn_gapSVPOfBDD {A : BDDInput → ProbComp (List ℤ)}
    (hA : IsPPTOn BDDInput.enc (encList encIntBin) A)
    {k : GapSVPInput → ℕ} (hk : ComputableInPolyTime k GapSVPInput.enc encUnary) :
    IsPPTOn GapSVPInput.enc encBool (fun inp => gapSVPOfBDD A (k inp) inp) := by
  have _ := isPPTOn_sampleGridGaussian
  have htrial : IsPPTOn GapSVPInput.enc encBool (fun inp => gapSVPOfBDDTrial A (k inp) inp) := by
    realize_ppt [gapSVPOfBDDTrial]
  exact (htrial.countTrue hk).map (by realize_ppt)

private noncomputable def gapSVPOfBDDTrialPMF (A : BDDInput → PMF (List ℤ)) (k : ℕ)
    (inp : GapSVPInput) : PMF Bool :=
  let n := inp.basisB.numRows
  let M := inp.distSq.den
  let gsInp : GridSampleInput := ⟨n, M, inp.basisB, 64 * inp.distSq, List.replicate n 0,
    gapSVPTail n k, gapSVPPrec n k, gapSVPMaxTrials n k⟩
  (ProbComp.eval (sampleGridGaussian gsInp)).bind fun uy =>
    (A ⟨inp.secParam, inp.basisB, (List.range n).map fun i => Rat.divInt (uy.1.getD i 0) (M : ℤ),
      64 * (n : ℚ) * inp.distSq⟩).map fun x =>
        !((List.range n).all fun i => decide (x.getD i 0 = uy.2.getD i 0))

/-- `PMF` generalization of `gapSVPOfBDD` to an arbitrary `PMF`-valued `BDD` solver `A`: runs `k`
independent fine-grid trials and outputs `false` (`NO`) iff every trial votes `NO`. -/
noncomputable def gapSVPOfBDDPMF (A : BDDInput → PMF (List ℤ)) (k : ℕ)
    (inp : GapSVPInput) : PMF Bool :=
  (Cslib.Probability.PMF.iid (gapSVPOfBDDTrialPMF A k inp) k).map fun v =>
    decide (0 < (List.ofFn v).count true)

private theorem eval_gapSVPOfBDDTrial (A : BDDInput → ProbComp (List ℤ)) (k : ℕ)
    (inp : GapSVPInput) :
    ProbComp.eval (gapSVPOfBDDTrial A k inp) =
      gapSVPOfBDDTrialPMF (fun d => ProbComp.eval (A d)) k inp := by
  unfold gapSVPOfBDDTrial gapSVPOfBDDTrialPMF
  simp only [ProbComp.eval_bind, ProbComp.eval_pure]
  rfl

/-- Evaluating `gapSVPOfBDD` agrees with `gapSVPOfBDDPMF` on the evaluated solver law. -/
theorem eval_gapSVPOfBDD (A : BDDInput → ProbComp (List ℤ)) (k : ℕ) (inp : GapSVPInput) :
    ProbComp.eval (gapSVPOfBDD A k inp) =
      gapSVPOfBDDPMF (fun d => ProbComp.eval (A d)) k inp := by
  unfold gapSVPOfBDD OracleComp.countTrue
  rw [ProbComp.eval_map, ProbComp.eval_map, ProbComp.eval_replicate_iid, PMF.map_comp,
    PMF.map_comp, eval_gapSVPOfBDDTrial, gapSVPOfBDDPMF]
  rfl

/-- Running zero trials of `gapSVPOfBDDPMF` always returns `false` (`NO`). -/
@[simp] theorem gapSVPOfBDDPMF_zero (A : BDDInput → PMF (List ℤ)) (inp : GapSVPInput) :
    gapSVPOfBDDPMF A 0 inp = PMF.pure false := by
  rw [gapSVPOfBDDPMF, show (fun v : Fin 0 → Bool => decide (0 < (List.ofFn v).count true)) =
    Function.const _ false from funext fun _ => by simp, PMF.map_const]

/-- Hybrid-QPT certificate for `gapSVPOfBDDPMF` from any `IsHybridQPTOn` `BDD` solver `A` and
polytime unary trial schedule `k`. -/
theorem isHybridQPTOn_gapSVPOfBDDPMF {A : BDDInput → PMF (List ℤ)}
    (hA : IsHybridQPTOn BDDInput.enc (encList encIntBin) A)
    {k : GapSVPInput → ℕ} (hk : ComputableInPolyTime k GapSVPInput.enc encUnary) :
    IsHybridQPTOn GapSVPInput.enc encBool (fun inp => gapSVPOfBDDPMF A (k inp) inp) := by
  have hgs : IsHybridQPTOn GapSVPInput.enc (encProd (encList encIntBin) (encList encIntBin))
      fun inp : GapSVPInput => ProbComp.eval (sampleGridGaussian
        ⟨inp.basisB.numRows, inp.distSq.den, inp.basisB, 64 * inp.distSq,
          List.replicate inp.basisB.numRows 0, gapSVPTail inp.basisB.numRows (k inp),
          gapSVPPrec inp.basisB.numRows (k inp), gapSVPMaxTrials inp.basisB.numRows (k inp)⟩) :=
    isPPTOn_sampleGridGaussian.isHybridQPTOn.preprocess (by realize_ppt)
  have hquery : ComputableInPolyTime (fun p : GapSVPInput × (List ℤ × List ℤ) =>
      (⟨p.1.secParam, p.1.basisB, (List.range p.1.basisB.numRows).map fun i =>
        Rat.divInt (p.2.1.getD i 0) (p.1.distSq.den : ℤ),
        64 * (p.1.basisB.numRows : ℚ) * p.1.distSq⟩ : BDDInput))
      (encProd GapSVPInput.enc (encProd (encList encIntBin) (encList encIntBin)))
      BDDInput.enc := by
    have _ := rat_natCast
    realize_ppt
  have hvote : ComputableInPolyTime (fun q : (GapSVPInput × (List ℤ × List ℤ)) × List ℤ =>
      !((List.range q.1.1.basisB.numRows).all fun i => decide (q.2.getD i 0 = q.1.2.2.getD i 0)))
      (encProd (encProd GapSVPInput.enc (encProd (encList encIntBin) (encList encIntBin)))
        (encList encIntBin)) encBool := by
    realize_ppt
  have htrial : IsHybridQPTOn GapSVPInput.enc encBool
      fun inp => gapSVPOfBDDTrialPMF A (k inp) inp :=
    (hgs.bind_with ((hA.preprocess hquery).map_with hvote)).congr fun _ => rfl
  have hpost : ComputableInPolyTime (fun l : List Bool => decide (0 < l.count true))
      (encList encBool) encBool := by
    realize_ppt
  exact ((htrial.iid_ofFn hk).map hpost).congr fun inp => by
    rw [gapSVPOfBDDPMF, PMF.map_comp]
    rfl

/-! ### 4. Shared Ideal-Trial `CloseTo` Bridge & Repetition Law -/

private def gridTarget (n M : ℕ) (u : List ℤ) : List ℚ :=
  (List.range n).map fun i => Rat.divInt (u.getD i 0) (M : ℤ)

private def matchCoords (n : ℕ) (y : List ℤ) : Set (List ℤ) :=
  {x : List ℤ | ((List.range n).all fun i => decide (x.getD i 0 = y.getD i 0)) = true}

private noncomputable def trialCont (A : BDDInput → PMF (List ℤ))
    (κ n M : ℕ) (TB : IntTable) (dSq : ℚ) (uy : List ℤ × List ℤ) : PMF Bool :=
  (A ⟨κ, TB, gridTarget n M uy.1, 64 * (n : ℚ) * dSq⟩).map fun x =>
    !((List.range n).all fun i => decide (x.getD i 0 = uy.2.getD i 0))

private theorem trialCont_apply_false (A : BDDInput → PMF (List ℤ))
    (κ n M : ℕ) (TB : IntTable) (dSq : ℚ) (uy : List ℤ × List ℤ) :
    trialCont A κ n M TB dSq uy false =
      (A ⟨κ, TB, gridTarget n M uy.1, 64 * (n : ℚ) * dSq⟩).toOuterMeasure
        (matchCoords n uy.2) := by
  rw [trialCont, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext x
  simp [matchCoords]

private theorem trialCont_apply_true (A : BDDInput → PMF (List ℤ))
    (κ n M : ℕ) (TB : IntTable) (dSq : ℚ) (uy : List ℤ × List ℤ) :
    trialCont A κ n M TB dSq uy true =
      (A ⟨κ, TB, gridTarget n M uy.1, 64 * (n : ℚ) * dSq⟩).toOuterMeasure
        (matchCoords n uy.2)ᶜ := by
  rw [trialCont, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext x
  simp [matchCoords]

private theorem gridTarget_gridPairToLists_toVec {n M : ℕ} {B : Matrix (Fin n) (Fin n) ℤ}
    (gy : GridRep B M × intLattice B) :
    (WithLp.toLp 2 fun i : Fin n =>
      ((gridTarget n M (gridPairToLists gy).1).getD i.val 0 : ℝ)) = gy.1.toVec := by
  ext i
  change (((gridTarget n M (gridPairToLists gy).1).getD i.val 0 : ℚ) : ℝ) = gy.1.toVec i
  dsimp only [gridTarget]
  have hi : i.val < ((List.range n).map fun j =>
      Rat.divInt ((gridPairToLists gy).1.getD j 0) (M : ℤ)).length := by
    simp [i.isLt]
  rw [List.getD_eq_getElem _ _ hi, List.getElem_map, List.getElem_range, Rat.divInt_eq_div]
  push_cast
  exact gridPairToLists_fst_getD_div gy i

private theorem closeTo_eval_gapSVPOfBDDTrial_ideal
    (A : BDDInput → PMF (List ℤ)) {n : ℕ} (k κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {dSq : ℚ} (hdSq : 0 < dSq) :
    let s : ℝ := Real.sqrt ((64 * dSq : ℚ) : ℝ)
    have hs : 0 < s := Real.sqrt_pos.mpr (by exact_mod_cast (show (0 : ℚ) < 64 * dSq by positivity))
    CloseTo (gapSVPOfBDDTrialPMF A k ⟨κ, RowTable.ofMatrix B, dSq⟩)
      ((ZLattice.discreteGaussian (gridLattice n dSq.den) s hs 0).bind fun r =>
        trialCont A κ n dSq.den (RowTable.ofMatrix B) dSq
          (gridPairToLists (gridSplit B hB dSq.den dSq.den_pos r)))
      (ENNReal.ofReal (gapSVPGridErr n k)) := by
  intro s hs
  set M := dSq.den
  have hM : 0 < M := dSq.den_pos
  set gsInp : GridSampleInput :=
    ⟨n, M, RowTable.ofMatrix B, 64 * dSq, List.replicate n 0,
      gapSVPTail n k, gapSVPPrec n k, gapSVPMaxTrials n k⟩
  have htail1 : 1 ≤ gsInp.tail := by
    dsimp only [gsInp, gapSVPTail]
    omega
  have hgs_close := closeTo_eval_sampleGridGaussian_lists gsInp B rfl rfl
    (fun i j => RowTable.entry_ofMatrix_of_lt B i.isLt j.isLt) hB
    (show (0 : ℚ) < 64 * dSq by positivity) hM
    (le_trans (by norm_num) (gapSVP_grid_scale_ge_eight hdSq))
    htail1
    (by norm_num : (0 : ℝ) ≤ 1 / 400) (by norm_num : (1 / 400 : ℝ) ≤ 1 / 2)
    (gapSVP_dualMass_intReal_le hdSq) (gapSVP_hprec_ok n k)
  have htVec0 : (WithLp.toLp 2 fun i : Fin n => ((List.replicate n (0 : ℚ)).getD i.val 0 : ℝ)) =
      (0 : EuclideanSpace ℝ (Fin n)) := by
    ext i
    simp [List.getD_eq_getElem?_getD]
  have hclose_lists : CloseTo (ProbComp.eval (sampleGridGaussian gsInp))
      ((idealGridSample B hB M hM s hs 0).map gridPairToLists)
      (ENNReal.ofReal (gapSVPGridErr n k)) := by
    simpa only [gsInp, htVec0, gapSVPGridErr] using hgs_close
  have heval_trial : gapSVPOfBDDTrialPMF A k ⟨κ, RowTable.ofMatrix B, dSq⟩ =
      (ProbComp.eval (sampleGridGaussian gsInp)).bind
        (trialCont A κ n M (RowTable.ofMatrix B) dSq) := by
    unfold gapSVPOfBDDTrialPMF trialCont gridTarget
    simp only [RowTable.numRows_ofMatrix]
    rfl
  rw [heval_trial]
  have hbind := hclose_lists.bind_left (trialCont A κ n M (RowTable.ofMatrix B) dSq)
  rwa [map_gridPairToLists_idealGridSample_eq B hB M hM s hs 0, PMF.bind_map] at hbind

private theorem gapSVPOfBDDPMF_apply_false (A : BDDInput → PMF (List ℤ)) (k : ℕ)
    (inp : GapSVPInput) :
    gapSVPOfBDDPMF A k inp false = gapSVPOfBDDTrialPMF A k inp false ^ k := by
  have hset : (fun v : Fin k → Bool => decide (0 < (List.ofFn v).count true)) ⁻¹' {false} =
      {v | ∀ i, v i ∈ ({false} : Set Bool)} := by
    ext v
    simp
  rw [← PMF.toOuterMeasure_apply_singleton, gapSVPOfBDDPMF, PMF.toOuterMeasure_map_apply, hset,
    Cslib.Probability.PMF.toOuterMeasure_iid_forall, PMF.toOuterMeasure_apply_singleton]

/-! ### 5. NO-Instance Completeness & Unconditional YES-Instance Soundness -/

private theorem sqrt_64_mul_rat (dSq : ℚ) :
    Real.sqrt ((64 * dSq : ℚ) : ℝ) = 8 * Real.sqrt (dSq : ℝ) := by
  push_cast
  rw [Real.sqrt_mul (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem idealTrial_true_toReal_le_of_short
    (A : BDDInput → PMF (List ℤ)) {n : ℕ} (κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) {dSq : ℚ} {δ_BDD : ℝ}
    (h2d'_lt : 2 * (8 * Real.sqrt n * Real.sqrt (dSq : ℝ)) < ZLattice.minimum (intLattice B))
    (hA_succ : ∀ target : List ℚ, target.length = n →
      let tVec : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)
      let d' : ℝ := 8 * Real.sqrt n * Real.sqrt (dSq : ℝ)
      BDD.IsValidInstance (intLattice B) d' tVec →
      1 - δ_BDD ≤
        ((A ⟨κ, RowTable.ofMatrix B, target, 64 * (n : ℚ) * dSq⟩).toOuterMeasure
          {x : List ℤ | BDD.IsSolution (intLattice B) d' tVec
            (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ))}).toReal)
    (r : gridLattice n dSq.den)
    (hr : ‖(r : EuclideanSpace ℝ (Fin n))‖ ≤ 8 * Real.sqrt n * Real.sqrt (dSq : ℝ)) :
    (trialCont A κ n dSq.den (RowTable.ofMatrix B) dSq
        (gridPairToLists (gridSplit B hB dSq.den dSq.den_pos r)) true).toReal ≤
      δ_BDD := by
  set d' : ℝ := 8 * Real.sqrt n * Real.sqrt (dSq : ℝ)
  set gy := gridSplit B hB dSq.den dSq.den_pos r
  set target := gridTarget n dSq.den (gridPairToLists gy).1
  have ht_eq : (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)) = gy.1.toVec :=
    gridTarget_gridPairToLists_toVec gy
  have hy_sol : BDD.IsSolution (intLattice B) d' gy.1.toVec gy.2.val := by
    refine ⟨gy.2.property, ?_⟩
    have hdiff : gy.1.toVec - gy.2.val = -(r : EuclideanSpace ℝ (Fin n)) := by
      rw [gridSplit_snd_val]
      abel
    rw [hdiff, norm_neg]
    exact hr
  have hval : BDD.IsValidInstance (intLattice B) d'
      (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)) :=
    ht_eq ▸ ⟨gy.2.val, hy_sol.mem, hy_sol.dist_le⟩
  have hsucc := hA_succ target (by simp [target, gridTarget]) hval
  set ν := A ⟨κ, RowTable.ofMatrix B, target, 64 * (n : ℚ) * dSq⟩
  have hsub : {x : List ℤ | BDD.IsSolution (intLattice B) d'
      (WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ))
      (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ))} ⊆
      matchCoords n (gridPairToLists gy).2 := by
    intro x hx
    rw [Set.mem_ofPred_eq, ht_eq] at hx
    have hxeq := BDD.unique_of_lt_half_minimum h2d'_lt hx hy_sol
    simp only [matchCoords, Set.mem_ofPred_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq]
    intro i hi
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨i, hi⟩) hxeq
    rw [← gridPairToLists_snd_getD gy ⟨i, hi⟩] at hcoord
    exact Int.cast_injective hcoord
  have hmatch_ge := hsucc.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono ν hsub)
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl ν
    (matchCoords n (gridPairToLists gy).2)
  change (trialCont A κ n dSq.den (RowTable.ofMatrix B) dSq
    (gridPairToLists gy) true).toReal ≤ δ_BDD
  rw [trialCont_apply_true]
  change (ν.toOuterMeasure (matchCoords n (gridPairToLists gy).2)ᶜ).toReal ≤ δ_BDD
  linarith

/-- Finite-parameter step toward `#1213` (not a registered asymptotic endpoint): per-instance
NO-instance completeness for the fine-grid `(1 / dSq.den) ℤⁿ` distance test `gapSVPOfBDDPMF`
over an arbitrary `PMF`-valued `BDD` solver `A`.
Whenever `16 √n ≤ γ`, `GapSVP.IsNo γ (intLattice B) √dSq`, and `A` solves every valid length-`n`
`BDD` instance on `(intLattice B, 8 √n √dSq)` (mapping `GapSVP_γ` to `BDD_{γ / (16 √n)}`) with
probability at least `1 - δ_BDD`, `gapSVPOfBDDPMF A k ⟨κ, RowTable.ofMatrix B, dSq⟩` outputs `false`
(`NO`) with probability at least `1 - k * (δ_BDD + (1 / 4) ^ n + 1 / (64 * (k + 1)))`. At `k = 4`,
this bound is negative for `n = 1` and non-trivial for `n ≥ 2` (exceeding `2 / 3` for
`n ≥ 4, δ_BDD ≤ 1 / 16`). -/
theorem gapSVPOfBDDPMF_no_prob_ge
    (A : BDDInput → PMF (List ℤ)) {n : ℕ} (k κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {dSq : ℚ} (hdSq : 0 < dSq) {γ δ_BDD : ℝ}
    (hγ : 16 * Real.sqrt n ≤ γ)
    (hno : GapSVP.IsNo γ (intLattice B) (Real.sqrt (dSq : ℝ)))
    (hA_succ : ∀ target : List ℚ, target.length = n →
      let tVec : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)
      let d' : ℝ := 8 * Real.sqrt n * Real.sqrt (dSq : ℝ)
      BDD.IsValidInstance (intLattice B) d' tVec →
      1 - δ_BDD ≤
        ((A ⟨κ, RowTable.ofMatrix B, target, 64 * (n : ℚ) * dSq⟩).toOuterMeasure
          {x : List ℤ | BDD.IsSolution (intLattice B) d' tVec
            (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ))}).toReal) :
    1 - (k : ℝ) * (δ_BDD + (1 / 4 : ℝ) ^ n + 1 / (64 * ((k : ℝ) + 1))) ≤
      (gapSVPOfBDDPMF A k ⟨κ, RowTable.ofMatrix B, dSq⟩ false).toReal := by
  set d : ℝ := Real.sqrt (dSq : ℝ)
  set s : ℝ := Real.sqrt ((64 * dSq : ℚ) : ℝ)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by exact_mod_cast hdSq)
  have hs_eq : s = 8 * d := sqrt_64_mul_rat dSq
  have hs_pos : 0 < s := by linarith
  set d' : ℝ := 8 * Real.sqrt n * d
  have h2d'_lt : 2 * d' < ZLattice.minimum (intLattice B) :=
    (show 2 * d' ≤ γ * d by linarith [mul_le_mul_of_nonneg_right hγ hd_pos.le]).trans_lt hno
  set M := dSq.den
  have hM : 0 < M := dSq.den_pos
  set μ₀ := ZLattice.discreteGaussian (gridLattice n M) s hs_pos 0
  let idealCont : gridLattice n M → PMF Bool := fun r =>
    trialCont A κ n M (RowTable.ofMatrix B) dSq (gridPairToLists (gridSplit B hB M hM r))
  have hδ0 : 0 ≤ δ_BDD := by
    have h0 : ‖((0 : gridLattice n M) : EuclideanSpace ℝ (Fin n))‖ ≤ d' := by
      simp only [ZeroMemClass.coe_zero, norm_zero]
      positivity
    exact ENNReal.toReal_nonneg.trans
      (idealTrial_true_toReal_le_of_short A κ B hB h2d'_lt hA_succ 0 h0)
  have htail : μ₀.toOuterMeasure {r : gridLattice n M | d' < ‖(r : EuclideanSpace ℝ (Fin n))‖} ≤
      ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
    have : IsZLattice ℝ (gridLattice n M) := isZLattice_gridLattice hM
    have hlt := ZLattice.discreteGaussian_zero_norm_gt_sqrt_lt (gridLattice n M) s hs_pos
    have hd'_eq : s * Real.sqrt n = d' := by
      rw [hs_eq]
      ring
    rw [finrank_euclideanSpace_fin, hd'_eq] at hlt
    exact hlt.le
  have hideal_true : ((μ₀.bind idealCont) true).toReal ≤ δ_BDD + (1 / 4 : ℝ) ^ n := by
    have hbind := Cslib.Probability.PMF.toOuterMeasure_bind_failure_le μ₀ idealCont
      {r : gridLattice n M | ‖(r : EuclideanSpace ℝ (Fin n))‖ ≤ d'} {true} (ENNReal.ofReal δ_BDD)
      fun r _ hr => by
        rw [PMF.toOuterMeasure_apply_singleton]
        exact (ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) hδ0).mpr
          (idealTrial_true_toReal_le_of_short A κ B hB h2d'_lt hA_succ r hr)
    simp only [PMF.toOuterMeasure_apply_singleton, Set.compl_ofPred, not_le] at hbind
    have hle : (μ₀.bind idealCont) true ≤ ENNReal.ofReal (δ_BDD + (1 / 4 : ℝ) ^ n) := by
      rw [ENNReal.ofReal_add hδ0 (by positivity), add_comm]
      exact hbind.trans (add_le_add htail le_rfl)
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have hdiff := (closeTo_eval_gapSVPOfBDDTrial_ideal A k κ B hB hdSq).abs_toReal_sub_le
    (gapSVPGridErr_nonneg n k) {true}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hdiff
  set p : ℝ := δ_BDD + (1 / 4 : ℝ) ^ n + 1 / (64 * ((k : ℝ) + 1))
  have hreal_false : 1 - p ≤
      (gapSVPOfBDDTrialPMF A k ⟨κ, RowTable.ofMatrix B, dSq⟩ false).toReal := by
    linarith [Cslib.Probability.PMF.toReal_true_add_toReal_false
      (gapSVPOfBDDTrialPMF A k ⟨κ, RowTable.ofMatrix B, dSq⟩),
      (abs_le.mp hdiff).2, hideal_true, gapSVPGridErr_le n k]
  rw [gapSVPOfBDDPMF_apply_false, ENNReal.toReal_pow]
  rcases le_or_gt p 1 with hp1 | hp1
  · have hbern : 1 - (k : ℝ) * p ≤ (1 - p) ^ k := by
      simpa only [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -p) k
    exact hbern.trans (pow_le_pow_left₀ (by linarith) hreal_false k)
  · rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
      exact (show 1 - (k : ℝ) * p ≤ 0 by nlinarith).trans (pow_nonneg ENNReal.toReal_nonneg k)

/-- Finite-parameter step toward `#1213` (not a registered asymptotic endpoint): per-instance
NO-instance completeness for the fine-grid `(1 / dSq.den) ℤⁿ` distance test `gapSVPOfBDD`.
Whenever `16 √n ≤ γ`, `GapSVP.IsNo γ (intLattice B) √dSq`, and `A` solves every valid length-`n`
`BDD` instance on `(intLattice B, 8 √n √dSq)` (mapping `GapSVP_γ` to `BDD_{γ / (16 √n)}`) with
probability at least `1 - δ_BDD`, `gapSVPOfBDD A k ⟨κ, RowTable.ofMatrix B, dSq⟩` outputs `false`
(`NO`) with probability at least `1 - k * (δ_BDD + (1 / 4) ^ n + 1 / (64 * (k + 1)))`. At `k = 4`,
this bound is negative for `n = 1` and non-trivial for `n ≥ 2` (exceeding `2 / 3` for
`n ≥ 4, δ_BDD ≤ 1 / 16`). -/
theorem gapSVPOfBDD_no_prob_ge
    (A : BDDInput → ProbComp (List ℤ)) {n : ℕ} (k κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {dSq : ℚ} (hdSq : 0 < dSq) {γ δ_BDD : ℝ}
    (hγ : 16 * Real.sqrt n ≤ γ)
    (hno : GapSVP.IsNo γ (intLattice B) (Real.sqrt (dSq : ℝ)))
    (hA_succ : ∀ target : List ℚ, target.length = n →
      let tVec : EuclideanSpace ℝ (Fin n) :=
        WithLp.toLp 2 fun i : Fin n => (target.getD i.val 0 : ℝ)
      let d' : ℝ := 8 * Real.sqrt n * Real.sqrt (dSq : ℝ)
      BDD.IsValidInstance (intLattice B) d' tVec →
      1 - δ_BDD ≤
        ((ProbComp.eval (A ⟨κ, RowTable.ofMatrix B, target, 64 * (n : ℚ) * dSq⟩)).toOuterMeasure
          {x : List ℤ | BDD.IsSolution (intLattice B) d' tVec
            (WithLp.toLp 2 fun i : Fin n => (x.getD i.val 0 : ℝ))}).toReal) :
    1 - (k : ℝ) * (δ_BDD + (1 / 4 : ℝ) ^ n + 1 / (64 * ((k : ℝ) + 1))) ≤
      (ProbComp.eval (gapSVPOfBDD A k ⟨κ, RowTable.ofMatrix B, dSq⟩) false).toReal := by
  rw [eval_gapSVPOfBDD]
  exact gapSVPOfBDDPMF_no_prob_ge (fun d => ProbComp.eval (A d)) k κ B hB hdSq hγ hno
    hA_succ

private theorem shift_bound_le_quarter {s d vnorm : ℝ} (hs : s = 8 * d) (hd : 0 < d)
    (hv : vnorm ≤ d) (hv0 : 0 ≤ vnorm) :
    Real.sqrt (Real.exp (2 * Real.pi * vnorm ^ 2 / s ^ 2) - 1) / 2 ≤ 1 / 4 := by
  have harg : 2 * Real.pi * vnorm ^ 2 / s ^ 2 ≤ 1 / 8 := by
    rw [hs, mul_pow, div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_four]
  have hexp : Real.exp (1 / 8 : ℝ) ≤ 8 / 7 := by
    have h1 : (7 / 8 : ℝ) ≤ (Real.exp (1 / 8 : ℝ))⁻¹ := by
      rw [← Real.exp_neg]
      linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
    linarith [(le_inv_comm₀ (by norm_num) (Real.exp_pos _)).mp h1]
  have hsub : Real.exp (2 * Real.pi * vnorm ^ 2 / s ^ 2) - 1 ≤ (1 / 2 : ℝ) ^ 2 := by
    linarith [Real.exp_le_exp.mpr harg]
  have hsqrt := (Real.sqrt_le_sqrt hsub).trans_eq (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2))
  linarith

private theorem idealTrial_false_add_shift_le_one
    (A : BDDInput → PMF (List ℤ)) {n M : ℕ} (κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0) (hM : 0 < M) (dSq : ℚ)
    {v : EuclideanSpace ℝ (Fin n)} (hv_mem : v ∈ intLattice B) (hv_ne : v ≠ 0)
    (r : gridLattice n M) :
    let vL : gridLattice n M := ⟨v, intLattice_le_gridLattice hM B hv_mem⟩
    trialCont A κ n M (RowTable.ofMatrix B) dSq (gridPairToLists (gridSplit B hB M hM r)) false +
      trialCont A κ n M (RowTable.ofMatrix B) dSq
        (gridPairToLists (gridSplit B hB M hM (r + vL))) false ≤ 1 := by
  intro vL
  set gy₁ := gridSplit B hB M hM r
  set gy₂ := gridSplit B hB M hM (r + vL)
  have hc_eq : gy₂.1 = gy₁.1 := GridRep.ext_toVec hM <| by
    rw [gridSplit_fst_toVec, gridSplit_fst_toVec]
    change modParallelepiped B (-(r.val + v)) = modParallelepiped B (-r.val)
    rw [neg_add]
    exact modParallelepiped_add_mem hB (Submodule.neg_mem _ hv_mem)
  have hy_ne : (gy₂.2 : EuclideanSpace ℝ (Fin n)) ≠ (gy₁.2 : EuclideanSpace ℝ (Fin n)) := by
    intro heq
    have hsum : (gy₂.2 : EuclideanSpace ℝ (Fin n)) = (gy₁.2 : EuclideanSpace ℝ (Fin n)) + v := by
      rw [gridSplit_snd_val, gridSplit_snd_val, hc_eq]
      change (r.val + v) + gy₁.1.toVec = (r.val + gy₁.1.toVec) + v
      abel
    exact hv_ne (add_left_cancel ((add_zero _).trans (heq.symm.trans hsum))).symm
  have hfst_eq : (gridPairToLists gy₂).1 = (gridPairToLists gy₁).1 := by
    rw [gridPairToLists_fst, gridPairToLists_fst, hc_eq]
  have hdisj : Disjoint (matchCoords n (gridPairToLists gy₁).2)
      (matchCoords n (gridPairToLists gy₂).2) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    apply hy_ne
    ext i
    simp only [matchCoords, Set.mem_ofPred_eq, List.all_eq_true, List.mem_range,
      decide_eq_true_eq] at hx₁ hx₂
    rw [← gridPairToLists_snd_getD gy₂ i, ← gridPairToLists_snd_getD gy₁ i,
      ← hx₁ i.val i.isLt, ← hx₂ i.val i.isLt]
  rw [trialCont_apply_false, trialCont_apply_false, hfst_eq]
  set ν := A ⟨κ, RowTable.ofMatrix B, gridTarget n M (gridPairToLists gy₁).1,
    64 * (n : ℚ) * dSq⟩
  exact (add_le_add le_rfl (ν.toOuterMeasure.mono hdisj.subset_compl_left)).trans_eq
    (Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal ν _)

/-- Finite-parameter step toward `#1213` (not a registered asymptotic endpoint): unconditional
per-instance YES-instance soundness for the fine-grid `(1 / dSq.den) ℤⁿ` distance test
`gapSVPOfBDDPMF`. For *any* `BDD` law `A : BDDInput → PMF (List ℤ)` (with no correctness
or efficiency hypothesis), whenever `1 ≤ n`, `B.det ≠ 0`, `0 < dSq`, and
`GapSVP.IsYes (intLattice B) √dSq`, `gapSVPOfBDDPMF A k ⟨κ, RowTable.ofMatrix B, dSq⟩` outputs
`true` (`YES`) with probability at least `1 - (2 / 3) ^ k` (at least `65 / 81 ≥ 3 / 4` when
`k = 4`). -/
theorem gapSVPOfBDDPMF_yes_prob_ge
    (A : BDDInput → PMF (List ℤ)) {n : ℕ} (hn : 1 ≤ n) (k κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {dSq : ℚ} (hdSq : 0 < dSq)
    (hyes : GapSVP.IsYes (intLattice B) (Real.sqrt (dSq : ℝ))) :
    1 - (2 / 3 : ℝ) ^ k ≤
      (gapSVPOfBDDPMF A k ⟨κ, RowTable.ofMatrix B, dSq⟩ true).toReal := by
  have hL_ne : intLattice B ≠ ⊥ := (Submodule.ne_bot_iff _).mpr
    ⟨intCol B ⟨0, hn⟩, Submodule.subset_span ⟨⟨0, hn⟩, rfl⟩, fun h0 =>
      hB (Matrix.det_eq_zero_of_column_eq_zero ⟨0, hn⟩ fun i =>
        Int.cast_eq_zero.mp (congrArg (fun w : EuclideanSpace ℝ (Fin n) => w i) h0))⟩
  obtain ⟨v, hv_mem, hv_ne, hv_norm⟩ := (ZLattice.minimum_le_iff hL_ne).mp hyes
  set d : ℝ := Real.sqrt (dSq : ℝ)
  set s : ℝ := Real.sqrt ((64 * dSq : ℚ) : ℝ)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by exact_mod_cast hdSq)
  have hs_eq : s = 8 * d := sqrt_64_mul_rat dSq
  have hs_pos : 0 < s := by linarith
  set M := dSq.den
  have hM : 0 < M := dSq.den_pos
  let vL : gridLattice n M := ⟨v, intLattice_le_gridLattice hM B hv_mem⟩
  set μ₀ := ZLattice.discreteGaussian (gridLattice n M) s hs_pos 0
  set μᵥ := ZLattice.discreteGaussian (gridLattice n M) s hs_pos v
  let idealCont : gridLattice n M → PMF Bool := fun r =>
    trialCont A κ n M (RowTable.ofMatrix B) dSq (gridPairToLists (gridSplit B hB M hM r))
  have hsum_le_one :
      ((μ₀.bind idealCont) false).toReal + ((μᵥ.bind idealCont) false).toReal ≤ 1 := by
    have hmap_v : μᵥ = μ₀.map (fun r => r + vL) := by
      simpa only [μ₀, μᵥ, zero_add] using
        (ZLattice.map_add_discreteGaussian (gridLattice n M) s hs_pos 0 vL).symm
    have hbind_sum : (μ₀.bind idealCont) false + (μᵥ.bind idealCont) false ≤ 1 := by
      rw [hmap_v, PMF.bind_map, PMF.bind_apply, PMF.bind_apply, ← tsum_add]
      calc
        ∑' r : gridLattice n M, (μ₀ r * idealCont r false + μ₀ r * idealCont (r + vL) false)
            = ∑' r : gridLattice n M, μ₀ r * (idealCont r false + idealCont (r + vL) false) :=
              tsum_congr fun r => (mul_add _ _ _).symm
        _ ≤ ∑' r : gridLattice n M, μ₀ r * 1 :=
              tsum_le_tsum fun r => mul_le_mul_of_nonneg_left
                (idealTrial_false_add_shift_le_one A κ B hB hM dSq hv_mem hv_ne r) zero_le
        _ = 1 := by simp [μ₀.tsum_coe]
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa only [ENNReal.ofReal_one] using hbind_sum)
  have hshift0 : CloseTo μ₀ μᵥ
      (ENNReal.ofReal (Real.sqrt (Real.exp (2 * Real.pi * ‖v‖ ^ 2 / s ^ 2) - 1) / 2)) := by
    simpa only [μ₀, μᵥ, zero_add] using
      Cslib.ForMathlib.ZLattice.closeTo_discreteGaussian_shift (gridLattice n M) s hs_pos 0 vL
  have hshift_diff := ((hshift0.mono (ENNReal.ofReal_le_ofReal
    (shift_bound_le_quarter hs_eq hd_pos hv_norm (norm_nonneg v)))).bind_left
    idealCont).abs_toReal_sub_le (by norm_num : (0 : ℝ) ≤ 1 / 4) {false}
  have hgrid_diff := (closeTo_eval_gapSVPOfBDDTrial_ideal A k κ B hB hdSq).abs_toReal_sub_le
    (gapSVPGridErr_nonneg n k) {false}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hshift_diff
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hgrid_diff
  have hgrid_le : gapSVPGridErr n k ≤ 1 / 24 :=
    (gapSVPGridErr_le n k).trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have hreal_false :
      (gapSVPOfBDDTrialPMF A k ⟨κ, RowTable.ofMatrix B, dSq⟩ false).toReal ≤
        2 / 3 := by
    linarith [(abs_le.mp hshift_diff).2, hsum_le_one, (abs_le.mp hgrid_diff).2, hgrid_le]
  have hpow_le : (gapSVPOfBDDPMF A k ⟨κ, RowTable.ofMatrix B, dSq⟩ false).toReal ≤
      (2 / 3 : ℝ) ^ k := by
    rw [gapSVPOfBDDPMF_apply_false, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hreal_false k
  linarith [Cslib.Probability.PMF.toReal_true_add_toReal_false
    (gapSVPOfBDDPMF A k ⟨κ, RowTable.ofMatrix B, dSq⟩)]

/-- Finite-parameter step toward `#1213` (not a registered asymptotic endpoint): unconditional
per-instance YES-instance soundness for the fine-grid `(1 / dSq.den) ℤⁿ` distance test
`gapSVPOfBDD`. For *any* `BDD` algorithm `A : BDDInput → ProbComp (List ℤ)` (with no correctness
or efficiency hypothesis), whenever `1 ≤ n`, `B.det ≠ 0`, `0 < dSq`, and
`GapSVP.IsYes (intLattice B) √dSq`, `gapSVPOfBDD A k ⟨κ, RowTable.ofMatrix B, dSq⟩` outputs `true`
(`YES`) with probability at least `1 - (2 / 3) ^ k` (at least `65 / 81 ≥ 3 / 4` when `k = 4`). -/
theorem gapSVPOfBDD_yes_prob_ge
    (A : BDDInput → ProbComp (List ℤ)) {n : ℕ} (hn : 1 ≤ n) (k κ : ℕ)
    (B : Matrix (Fin n) (Fin n) ℤ) (hB : B.det ≠ 0)
    {dSq : ℚ} (hdSq : 0 < dSq)
    (hyes : GapSVP.IsYes (intLattice B) (Real.sqrt (dSq : ℝ))) :
    1 - (2 / 3 : ℝ) ^ k ≤
      (ProbComp.eval (gapSVPOfBDD A k ⟨κ, RowTable.ofMatrix B, dSq⟩) true).toReal := by
  rw [eval_gapSVPOfBDD]
  exact gapSVPOfBDDPMF_yes_prob_ge (fun d => ProbComp.eval (A d)) hn k κ B hB hdSq hyes

/-! ### Checked concrete `k = 4` soundness and non-triviality witnesses -/

private lemma minimum_intLattice_one :
    ZLattice.minimum (intLattice (1 : Matrix (Fin 4) (Fin 4) ℤ)) = 1 := by
  set L := intLattice (1 : Matrix (Fin 4) (Fin 4) ℤ)
  have hcol0_mem : intCol (1 : Matrix (Fin 4) (Fin 4) ℤ) 0 ∈ L :=
    Submodule.subset_span ⟨0, rfl⟩
  have hcol0_norm : ‖intCol (1 : Matrix (Fin 4) (Fin 4) ℤ) 0‖ = 1 := by
    have hsq : ‖intCol (1 : Matrix (Fin 4) (Fin 4) ℤ) 0‖ ^ 2 = 1 := by
      simp [intCol, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    nlinarith [norm_nonneg (intCol (1 : Matrix (Fin 4) (Fin 4) ℤ) 0)]
  have hcol0_ne : intCol (1 : Matrix (Fin 4) (Fin 4) ℤ) 0 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hcol0_norm
    norm_num at hcol0_norm
  have hL_ne : L ≠ ⊥ := (Submodule.ne_bot_iff L).mpr ⟨_, hcol0_mem, hcol0_ne⟩
  refine le_antisymm ?_ ((ZLattice.le_minimum_iff hL_ne).mpr fun v hv hv0 => ?_)
  · simpa only [hcol0_norm] using ZLattice.minimum_le_norm hcol0_mem hcol0_ne
  · obtain ⟨m, rfl⟩ := (mem_intLattice_iff (1 : Matrix (Fin 4) (Fin 4) ℤ) v).mp hv
    have hm_ne : ∃ i : Fin 4, m i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv0
      ext i
      simp [hall i]
    obtain ⟨i, hi⟩ := hm_ne
    have hmi : (1 : ℝ) ≤ (m i : ℝ) ^ 2 := by
      have habs : (1 : ℤ) ≤ |m i| := Int.one_le_abs hi
      have hsq : (1 : ℤ) ≤ m i ^ 2 := by nlinarith [sq_abs (m i)]
      exact_mod_cast hsq
    have hsum : (1 : ℝ) ≤ ∑ j : Fin 4, (m j : ℝ) ^ 2 :=
      hmi.trans (Finset.single_le_sum (f := fun j : Fin 4 => (m j : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have hnorm_sq : 1 ≤ ‖toVecℤ ((1 : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ m)‖ ^ 2 := by
      simpa only [Matrix.one_mulVec, norm_sq_toVecℤ] using hsum
    nlinarith [norm_nonneg (toVecℤ ((1 : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ m))]

private example (A : BDDInput → ProbComp (List ℤ)) :
    (3 / 4 : ℝ) ≤
      (ProbComp.eval
        (gapSVPOfBDD A 4 ⟨0, RowTable.ofMatrix (1 : Matrix (Fin 4) (Fin 4) ℤ), 1⟩)
        true).toReal := by
  have hyes : GapSVP.IsYes (intLattice (1 : Matrix (Fin 4) (Fin 4) ℤ))
      (Real.sqrt ((1 : ℚ) : ℝ)) := by
    unfold GapSVP.IsYes
    rw [minimum_intLattice_one]
    norm_num
  have h := gapSVPOfBDD_yes_prob_ge A (by omega) 4 0 (1 : Matrix (Fin 4) (Fin 4) ℤ)
    (by simp) (by norm_num : (0 : ℚ) < 1) hyes
  linarith [show (3 / 4 : ℝ) ≤ 1 - (2 / 3 : ℝ) ^ (4 : ℕ) by norm_num]

private example :
    (2 / 3 : ℝ) <
      (ProbComp.eval
        (gapSVPOfBDD (fun inp => pure (inp.target.map round)) 4
          ⟨0, RowTable.ofMatrix (1 : Matrix (Fin 4) (Fin 4) ℤ), 1 / 1600⟩)
        false).toReal := by
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_d : Real.sqrt ((1 / 1600 : ℚ) : ℝ) = 1 / 40 := by
    rw [show ((1 / 1600 : ℚ) : ℝ) = (1 / 40 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hno : GapSVP.IsNo 32 (intLattice (1 : Matrix (Fin 4) (Fin 4) ℤ))
      (Real.sqrt ((1 / 1600 : ℚ) : ℝ)) := by
    unfold GapSVP.IsNo
    rw [minimum_intLattice_one, hsqrt_d]
    norm_num
  have h := gapSVPOfBDD_no_prob_ge (fun inp => pure (inp.target.map round)) 4 0
    (1 : Matrix (Fin 4) (Fin 4) ℤ) (by simp) (by norm_num : (0 : ℚ) < 1 / 1600)
    (δ_BDD := 1 / 16) (by linarith [hsqrt4]) hno ?_
  · linarith [show (2 / 3 : ℝ) <
      1 - (4 : ℝ) * ((1 / 16 : ℝ) + (1 / 4 : ℝ) ^ (4 : ℕ) + 1 / (64 * ((4 : ℝ) + 1))) by norm_num]
  · intro target hlen tVec d' ⟨x, hx_mem, hdist⟩
    obtain ⟨m, rfl⟩ := (mem_intLattice_iff (1 : Matrix (Fin 4) (Fin 4) ℤ) x).mp hx_mem
    have hround_eq : (WithLp.toLp 2 fun i : Fin 4 => ((target.map round).getD i.val 0 : ℝ)) =
        toVecℤ ((1 : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ m) := by
      ext i
      have hi : i.val < target.length := by omega
      have hcoord : |((target[i.val] : ℚ) : ℝ) - (m i : ℝ)| ≤ d' := by
        have h1 : |tVec i - (toVecℤ ((1 : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ m)) i| ≤
            ‖tVec - toVecℤ ((1 : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ m)‖ := by
          simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
            PiLp.norm_apply_le (tVec - toVecℤ ((1 : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ m)) i
        simpa only [tVec, Matrix.one_mulVec, List.getD_eq_getElem _ _ hi] using h1.trans hdist
      have hd'_val : d' = 2 / 5 := by
        dsimp only [d']
        rw [hsqrt4, hsqrt_d]
        norm_num
      have hq_lt : |target[i.val] - (m i : ℚ)| < 1 / 2 := (Rat.cast_lt (K := ℝ)).mp <| by
        push_cast
        linarith
      have hr : round target[i.val] = m i := by
        rw [round_eq, Int.floor_eq_iff]
        have hab := abs_lt.mp hq_lt
        exact ⟨by linarith, by linarith⟩
      have him : i.val < (target.map round).length := by simp [hi]
      change (((target.map round).getD i.val 0 : ℤ) : ℝ) = ((1 *ᵥ m) i : ℝ)
      rw [List.getD_eq_getElem _ _ him, List.getElem_map, hr, Matrix.one_mulVec]
    have hsol : target.map round ∈
        {x : List ℤ | BDD.IsSolution (intLattice (1 : Matrix (Fin 4) (Fin 4) ℤ)) d' tVec
          (WithLp.toLp 2 fun i : Fin 4 => (x.getD i.val 0 : ℝ))} := by
      simpa only [Set.mem_ofPred_eq, hround_eq] using
        (⟨hx_mem, hdist⟩ : BDD.IsSolution _ d' tVec _)
    rw [ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply]
    simp only [hsol, ↓reduceIte, ENNReal.toReal_one]
    norm_num

private example {A : BDDInput → PMF (List ℤ)}
    (hA : IsHybridQPTOn BDDInput.enc (encList encIntBin) A) :
    IsHybridQPTOn GapSVPInput.enc encBool (fun inp => gapSVPOfBDDPMF A 4 inp) :=
  isHybridQPTOn_gapSVPOfBDDPMF hA (k := fun _ => 4) (by realize_ppt)

end Cslib.Crypto
