/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.ModulusSwitch.Core
public import CslibFrontier.Crypto.Computational.SIS.MR07Core.Grid
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Extended LWE Definitions (BLPRS13, Definition 4.4)

This module defines the single-secret and multi-secret `extLWE` distributions and distinguishing
advantages from Section 4.2 (Definition 4.4, p. 15) of Brakerski, Langlois, Peikert, Regev, and
Stehlé (STOC 2013 / arXiv:1306.0281v1, [BrakerskiLangloisPeikertRegevStehle2013]), specializing the
error distribution `χ` to `ZLattice.discreteGaussian (gridLattice m q) t 0`.

## Main definitions

* `Cslib.Crypto.LWE.ExtendedLWE.extHint`: integer inner-product hint `⟨q * e, z⟩`.
* `Cslib.Crypto.LWE.ExtendedLWE.extLWERealSample`, `extLWERealAvg`, `extLWEUnifSample`:
  fixed-secret, secret-averaged, and uniform single-secret `extLWE` distributions with
  `χ = D_{gridLattice m q, t, 0}`.
* `Cslib.Crypto.LWE.ExtendedLWE.extLWEAdvantage`, `extLWEAdaptiveAdvantage`: fixed-hint and
  two-stage adaptive single-secret distinguishing advantages.
* `Cslib.Crypto.LWE.ExtendedLWE.multiExtLWERealSample`, `multiExtLWEUnifSample`,
  `multiExtLWEAdvantage`, `multiExtLWEAdaptiveAdvantage`: multi-secret `extLWE` distributions with
  `χ = D_{gridLattice m q, r, 0}` and their distinguishing advantages.

## References

* [Z. Brakerski, A. Langlois, C. Peikert, O. Regev, and D. Stehlé, *Classical Hardness of
  Learning with Errors*][BrakerskiLangloisPeikertRegevStehle2013], Section 4.2 (Definition 4.4,
  p. 15 of arXiv:1306.0281v1).
-/

open scoped Matrix BigOperators
open ProbabilityTheory MeasureTheory
open Cslib.Crypto.LWE.ModulusSwitch
open Cslib.Crypto.SIS.MR07

namespace Cslib.Crypto.LWE.ExtendedLWE

@[expose] public section
/-! ## Section 1: Definition 4.4 (`extLWE` and Multi-Secret `extLWE`) -/

/-- Integer inner-product hint `⟨q * e, z⟩ = ∑ i, gridCoord q e i * z i` for `e ∈ gridLattice m q`
and `z : Fin m → ℤ`. -/
noncomputable def extHint {m : ℕ} (q : ℕ) (z : Fin m → ℤ)
    (e : EuclideanSpace ℝ (Fin m)) : ℤ :=
  ∑ i : Fin m, gridCoord q e i * z i

/-- Fixed-secret real `extLWE` distribution (BLPRS13, Definition 4.4, p. 15, with error
distribution `χ` specialized to `D_{gridLattice m q, t, 0}`): outputs
`((a_i, a_i ⬝ᵥ s + gridMod q e i), ⟨q * e, z⟩)` for uniform `a : Fin m → Fin n → ZMod q` and
`e ← D_{gridLattice m q, t, 0}`. -/
noncomputable def extLWERealSample {n : ℕ} (m q : ℕ) [NeZero q] (s : Fin n → ZMod q)
    {t : ℝ} (ht : 0 < t) (z : Fin m → ℤ) :
    Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :=
  (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
    ((ZLattice.discreteGaussian (gridLattice m q) t ht 0).toMeasure)).map
    fun p =>
      (fun i => (p.fst i, p.fst i ⬝ᵥ s + gridMod q p.snd.val i), extHint q z p.snd.val)

/-- Secret-averaged real `extLWE` distribution over an arbitrary secret distribution
`s_dist : PMF (Fin n → ZMod q)`. -/
noncomputable def extLWERealAvg {n : ℕ} (m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {t : ℝ} (ht : 0 < t) (z : Fin m → ℤ) :
    Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :=
  (fun s => extLWERealSample m q s ht z) ∘ₘ s_dist.toMeasure

/-- Uniform `extLWE` distribution (BLPRS13, Definition 4.4, p. 15, with error distribution `χ`
specialized to `D_{gridLattice m q, t, 0}`): outputs `((a_i, u_i), ⟨q * e, z⟩)` for independent
uniform `(a, u)` and `e ← D_{gridLattice m q, t, 0}`. -/
noncomputable def extLWEUnifSample (n m q : ℕ) [NeZero q] {t : ℝ} (ht : 0 < t)
    (z : Fin m → ℤ) :
    Measure ((Fin m → (Fin n → ZMod q) × ZMod q) × ℤ) :=
  (((Cslib.Probability.PMF.uniformOfFintype (Fin m → (Fin n → ZMod q) × ZMod q)).toMeasure).prod
    ((ZLattice.discreteGaussian (gridLattice m q) t ht 0).toMeasure)).map
    fun p => (p.fst, extHint q z p.snd.val)

-- game-spelling: exempt[bespoke-advantage-def] (noncomputable Measure distributional step; #16720)
/-- Distinguishing advantage of `A` on `extLWE` with secret distribution `s_dist` and fixed hint
vector `z`. -/
noncomputable def extLWEAdvantage {n : ℕ} (m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {t : ℝ} (ht : 0 < t) (z : Fin m → ℤ)
    (A : (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ) : ℝ :=
  |∫ y, A y ∂extLWERealAvg m q s_dist ht z - ∫ y, A y ∂extLWEUnifSample n m q ht z|

-- game-spelling: exempt[bespoke-advantage-def] (noncomputable Measure distributional step; #16720)
/-- Two-stage adaptive distinguishing advantage on `extLWE`: `stage1` outputs `(z, st)`, and
`stage2 st` runs on the `extLWE` challenge for `z` (when `stage1` is non-integrable or infinite,
the outer Bochner integrals default to `0`). -/
noncomputable def extLWEAdaptiveAdvantage {n m q : ℕ} [NeZero q] {Γ : Type*}
    [MeasurableSpace Γ] (s_dist : PMF (Fin n → ZMod q)) {t : ℝ} (ht : 0 < t)
    (stage1 : Measure ((Fin m → ℤ) × Γ))
    (stage2 : Γ → (Fin m → (Fin n → ZMod q) × ZMod q) × ℤ → ℝ) : ℝ :=
  |∫ p, (∫ y, stage2 p.snd y ∂extLWERealAvg m q s_dist ht p.fst) ∂stage1 -
    ∫ p, (∫ y, stage2 p.snd y ∂extLWEUnifSample n m q ht p.fst) ∂stage1|

/-- Multi-secret real `extLWE` distribution with `t` independent secrets drawn from `s_dist`
sharing one uniform `A : Fin m → Fin n → ZMod q` and error distribution `χ` specialized to
`D_{gridLattice m q, r, 0}`. -/
noncomputable def multiExtLWERealSample (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    Measure ((Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ)) :=
  (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
    (Measure.pi fun _ : Fin t =>
      s_dist.toMeasure.prod (ZLattice.discreteGaussian (gridLattice m q) r hr 0).toMeasure)).map
    fun p => (p.fst, fun j =>
      (fun i => p.fst i ⬝ᵥ (p.snd j).fst + gridMod q (p.snd j).snd.val i,
        extHint q z (p.snd j).snd.val))

/-- Multi-secret uniform `extLWE` distribution with `t` independent uniform vectors and hints
(error distribution `χ` specialized to `D_{gridLattice m q, r, 0}`). -/
noncomputable def multiExtLWEUnifSample (t n m q : ℕ) [NeZero q] {r : ℝ} (hr : 0 < r)
    (z : Fin m → ℤ) :
    Measure ((Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ)) :=
  (((Cslib.Probability.PMF.uniformOfFintype (Fin m → Fin n → ZMod q)).toMeasure).prod
    (Measure.pi fun _ : Fin t =>
      ((Cslib.Probability.PMF.uniformOfFintype (Fin m → ZMod q)).toMeasure).prod
        (ZLattice.discreteGaussian (gridLattice m q) r hr 0).toMeasure)).map
    fun p => (p.fst, fun j => ((p.snd j).fst, extHint q z (p.snd j).snd.val))

-- game-spelling: exempt[bespoke-advantage-def] (noncomputable Measure distributional step; #16720)
/-- Multi-secret distinguishing advantage of `D` for `t` secrets drawn from `s_dist`. -/
noncomputable def multiExtLWEAdvantage (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ)
    (D : (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ) : ℝ :=
  |∫ y, D y ∂multiExtLWERealSample t n m q s_dist hr z -
    ∫ y, D y ∂multiExtLWEUnifSample t n m q hr z|

-- game-spelling: exempt[bespoke-advantage-def] (noncomputable Measure distributional step; #16720)
/-- Two-stage adaptive multi-secret distinguishing advantage on `extLWE` (when `stage1` is
non-integrable or infinite, the outer Bochner integrals default to `0`). -/
noncomputable def multiExtLWEAdaptiveAdvantage (t n m q : ℕ) [NeZero q] {Γ : Type*}
    [MeasurableSpace Γ] (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r)
    (stage1 : Measure ((Fin m → ℤ) × Γ))
    (stage2 : Γ → (Fin m → Fin n → ZMod q) × (Fin t → (Fin m → ZMod q) × ℤ) → ℝ) : ℝ :=
  |∫ p, (∫ y, stage2 p.snd y ∂multiExtLWERealSample t n m q s_dist hr p.fst) ∂stage1 -
    ∫ p, (∫ y, stage2 p.snd y ∂multiExtLWEUnifSample t n m q hr p.fst) ∂stage1|

instance instIsProbabilityMeasure_extLWERealSample {n m q : ℕ} [NeZero q] (s : Fin n → ZMod q)
    {t : ℝ} (ht : 0 < t) (z : Fin m → ℤ) :
    IsProbabilityMeasure (extLWERealSample m q s ht z) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

instance instIsProbabilityMeasure_extLWERealAvg {n m q : ℕ} [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {t : ℝ} (ht : 0 < t) (z : Fin m → ℤ) :
    IsProbabilityMeasure (extLWERealAvg m q s_dist ht z) := by
  refine ⟨?_⟩
  rw [extLWERealAvg, Measure.bind_apply MeasurableSet.univ (measurable_of_countable _).aemeasurable]
  simp

instance instIsProbabilityMeasure_extLWEUnifSample (n m q : ℕ) [NeZero q] {t : ℝ} (ht : 0 < t)
    (z : Fin m → ℤ) :
    IsProbabilityMeasure (extLWEUnifSample n m q ht z) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

instance instIsProbabilityMeasure_multiExtLWERealSample (t n m q : ℕ) [NeZero q]
    (s_dist : PMF (Fin n → ZMod q)) {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    IsProbabilityMeasure (multiExtLWERealSample t n m q s_dist hr z) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

instance instIsProbabilityMeasure_multiExtLWEUnifSample (t n m q : ℕ) [NeZero q]
    {r : ℝ} (hr : 0 < r) (z : Fin m → ℤ) :
    IsProbabilityMeasure (multiExtLWEUnifSample t n m q hr z) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr
    inferInstance

end

end Cslib.Crypto.LWE.ExtendedLWE
