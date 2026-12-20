/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.SmallGainCertificate
public import CslibFrontier.Foundations.Analysis.ODE.BoundedReal
public import CslibFrontier.Algorithms.LinearAlgebra.GaussianRational
import CslibFrontier.Algorithms.LinearAlgebra.LyapunovCertificate
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Kernel-checked `H∞` bounds on the imaginary axis: bounded-real certificates and gain witnesses

The certified bound is `∀ ω : ℝ, ‖H(i ω)‖ ≤ √γ²` on the imaginary axis; the supremum of `‖H(s)‖`
over `Re s > 0` is not treated (see *Scope*).

For a rational model `G : Cslib.LinearAlgebra.RatLTI n m p` and a rational `γ²`, a
`Cslib.LinearAlgebra.BoundedRealCert` lists

* a Lyapunov certificate for `A` (`Cslib.LinearAlgebra.LyapunovCert`), so that `A` is Hurwitz;
* a storage matrix `P` with an `LDLᵀ` witness for `P ⪰ 0`;
* an `LDLᵀ` witness for the negated bounded-real matrix
  `-[[Aᵀ P + P A + Cᵀ C, P B + Cᵀ D], [Bᵀ P + Dᵀ C, Dᵀ D - γ² I]] ⪰ 0`, of size `n + m`.

The checker `BoundedRealCert.check` recomputes the four blocks of the negated matrix from `G`,
`P` and `γ²` (`Cslib.LinearAlgebra.RatLTI.boundedRealRows`, laid out with `Matrix.fromBlocks`
through `finSumFinEquiv`) and runs the dense checkers of
`CslibFrontier.Algorithms.LinearAlgebra.LDLCertificate` on them. Acceptance gives, through the
bounded-real lemma of `CslibFrontier.Foundations.Analysis.ODE.BoundedReal`:

* `‖H(i ω)‖ ≤ √γ²` in the `ℓ²` operator norm for every real `ω`
  (`BoundedRealCert.norm_transferFunction_le`), and `‖H(i ω) v‖² ≤ γ² ‖v‖²` for every complex
  phasor `v` (`BoundedRealCert.sq_norm_transferFunction_mulVec_le`);
* the `L²` gain `∫₀^∞ ‖y‖² ≤ γ² ∫₀^∞ ‖u‖²` for zero initial state
  (`BoundedRealCert.integrableOn_Ioi_and_integral_output_le`);
* for two certified SISO systems with `σ² γ₁² γ₂² < 1`, internal stability of every well-posed
  feedback loop with sign or gain `σ` (`BoundedRealCert.feedback_isHurwitz`), by the small-gain
  theorem `Cslib.ForMathlib.LTISystem.feedback_isHurwitz_of_norm_loop_le` and the loop-gain step
  `Cslib.LinearAlgebra.sq_norm_ratCast_mul_mul_le` of the banded small-gain checker.

Unlike the per-entry checks of `CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate`,
which bound each `|H i j|` on a band, the certificate bounds the operator norm of the whole matrix
`H(i ω)` at once. Per-entry bounds `|H i j| ≤ gᵢⱼ` only give `‖H‖² ≤ Σ gᵢⱼ²`, which can be
much weaker; the tests contain a `2 × 2` example where the entry bounds give `‖H‖² ≤ 4` and the
certificate proves `‖H‖² ≤ 2`, attained.

## Multichannel gain witnesses

The bounded-real lemma is only proved in the soundness direction, so a rejected certificate
refutes nothing. A `Cslib.LinearAlgebra.GainWitness` refutes a gain bound directly: a rational
frequency `ω` and a phasor `v ∈ ℚ(i)ᵐ`, given by the rational real and imaginary parts of its
entries. `GainWitness.check` evaluates `χ(i ω) H(i ω) v` exactly in Mathlib's quadratic algebra
`QuadraticAlgebra ℚ (-1) 0 = ℚ(i)`, with its arithmetic and its norm `re² + im²`: with the
resolvent of `CslibFrontier.Algorithms.LinearAlgebra.FrequencyCertificate`,
`H(i ω) i j = num_ij(i ω) / χ(i ω)`, and `num_ij(i ω) = E(ω²) + i ω O(ω²)`
(`Cslib.LinearAlgebra.evalImag`) from the even and odd parts of the numerator. The proofs map
`ℚ(i)` to `ℂ` by `QuadraticAlgebra.lift`, sending the generator to `I`. It accepts
when `i ω I - A` is invertible (`RatLTI.pointOk`, the check of the SISO witnesses of
`RatLTI.gainLeVerdict`) and `γ² ‖v‖² < ‖H(i ω) v‖²`. Then `γ² < ‖H(i ω)‖²`
(`GainWitness.lt_sq_norm_transferFunction`) and no bounded-real certificate for `γ²` is accepted
(`GainWitness.check_eq_false`). The witness says which inputs to drive together, and at which
relative amplitudes and phases. It generalizes the SISO witness: a `violated ω` verdict of
`RatLTI.gainLeVerdict` for the entry `(i, j)` gives an accepted multichannel witness that drives
input `j` alone (`GainWitness.check_single_of_gainLeVerdict`). The tests contain a model on which
every single-input witness fails and only a combined input refutes the bound. Witnesses are
supplied by an untrusted tool (for instance a singular vector of `H(i ω)`); no search is done here.

## Scope

Only the dense checker is used; the sparse `LDLᵀ` checkers would apply to the same recomputed
rows. The frequency-domain conclusions are on the imaginary axis `s = i ω`, `ω` real (see
`CslibFrontier.Foundations.Analysis.ODE.BoundedReal` for how this relates to the supremum over
`Re s > 0`). The Kalman–Yakubovich–Popov converse, the existence of a real symmetric storage
matrix `P` satisfying the LMI under the strict gain bound `‖H‖∞ < γ` (for a stable `A` with
`(A, B)` controllable), is not formalized; the nonstrict bound alone does not suffice (see
`CslibFrontier.Foundations.Analysis.ODE.BoundedReal`). Completeness of this rational checker
would also require the existence of accepted rational witness data (a rational `P`, its `LDLᵀ`
witnesses and the Lyapunov certificate), which is not proved either.

## Main definitions

* `Cslib.LinearAlgebra.RatLTI.boundedRealRows`
* `Cslib.LinearAlgebra.BoundedRealCert`, `BoundedRealCert.check`
* `Cslib.LinearAlgebra.evalImag`, `Cslib.LinearAlgebra.GainWitness`, `GainWitness.check`,
  `GainWitness.single`

## Main results

* `Cslib.LinearAlgebra.RatLTI.map_ofLists_boundedRealRows`: the recomputed rows are the negated
  bounded-real matrix.
* `BoundedRealCert.sound`, `BoundedRealCert.norm_transferFunction_le`,
  `BoundedRealCert.sq_norm_transferFunction_mulVec_le`,
  `BoundedRealCert.integrableOn_Ioi_and_integral_output_le`, `BoundedRealCert.feedback_isHurwitz`
* `GainWitness.sq_norm_transferFunction_mulVec`, `GainWitness.lt_sq_norm_transferFunction`,
  `GainWitness.check_eq_false`, `GainWitness.check_single_of_gainLeVerdict`
-/

public section

open Matrix Mathlib.Tactic.Matrix Polynomial Complex Set MeasureTheory
open Cslib.ForMathlib.Matrix (IsHurwitz)

namespace Cslib.LinearAlgebra

/-! ### Block layout -/

/-- Laying out a matrix indexed by `Fin k ⊕ Fin l` as `k + l` rows through `finSumFinEquiv`, and
reading them back with `ofLists`, gives the matrix. The bounded-real and positive-real rows
(`RatLTI.boundedRealRows`, `RatLTI.positiveRealRows`) are laid out this way. -/
theorem submatrix_ofLists_ofFn {α : Type*} [Zero α] {k l : ℕ}
    (M : Matrix (Fin k ⊕ Fin l) (Fin k ⊕ Fin l) α) :
    (ofLists (k + l) (k + l) (List.ofFn fun i => List.ofFn fun j =>
        M (finSumFinEquiv.symm i) (finSumFinEquiv.symm j))).submatrix
      finSumFinEquiv finSumFinEquiv = M := by
  ext i j
  simp [List.getD_eq_getElem?_getD]

/-! ### The bounded-real rows -/

namespace RatLTI

variable {n m p : ℕ} (G : RatLTI n m p)

/-- The rows of the negated bounded-real matrix
`-[[Aᵀ P + P A + Cᵀ C, P B + Cᵀ D], [Bᵀ P + Dᵀ C, Dᵀ D - γ² I]]` of `G` for the storage matrix
with rows `P` and the squared gain `γsq`, recomputed blockwise. -/
@[expose] def boundedRealRows (P : List (List ℚ)) (γsq : ℚ) : List (List ℚ) :=
  List.ofFn fun i : Fin (n + m) => List.ofFn fun j : Fin (n + m) =>
    fromBlocks
      (ofLists n n (rowsMap₂ (· - ·) n n (lyapunovResidual n G.A P) (rowsGram n p G.C)))
      (ofLists n m (rowsMap₂ (fun x y => -(x + y)) n m (rowsMul n n m P G.B)
        (rowsMul n p m (ListMatrix.transpose n G.C) G.D)))
      (ofLists m n (rowsMap₂ (fun x y => -(x + y)) m n
        (rowsMul m n n (ListMatrix.transpose m G.B) P)
        (rowsMul m p n (ListMatrix.transpose m G.D) G.C)))
      (ofLists m m (rowsMap₂ (· - ·) m m (rowsScalar m γsq) (rowsGram m p G.D)))
      (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)

/-- **The recomputed rows are the negated bounded-real matrix**, over `ℝ`, read through
`finSumFinEquiv`. -/
theorem map_ofLists_boundedRealRows (P : List (List ℚ)) (γsq : ℚ) :
    ((ofLists (n + m) (n + m) (G.boundedRealRows P γsq)).map ((↑) : ℚ → ℝ)).submatrix
        finSumFinEquiv finSumFinEquiv =
      -Cslib.ForMathlib.LTISystem.boundedRealMatrix G.toSystem ((ofLists n n P).map (↑)) γsq := by
  have hsub : ∀ {k l : ℕ} (X Y : List (List ℚ)),
      ofLists k l (rowsMap₂ (· - ·) k l X Y) = ofLists k l X - ofLists k l Y := fun X Y => by
    rw [ofLists_rowsMap₂]; rfl
  have hneg : ∀ {k l : ℕ} (X Y : List (List ℚ)),
      ofLists k l (rowsMap₂ (fun x y => -(x + y)) k l X Y) = -(ofLists k l X + ofLists k l Y) :=
    fun X Y => by rw [ofLists_rowsMap₂]; rfl
  have hγ : (γsq • (1 : Matrix (Fin m) (Fin m) ℚ)).map ((↑) : ℚ → ℝ) = (γsq : ℝ) • 1 := by
    ext i j; by_cases h : i = j <;> simp [h]
  rw [submatrix_map, boundedRealRows, submatrix_ofLists_ofFn, fromBlocks_map,
    Cslib.ForMathlib.LTISystem.boundedRealMatrix, fromBlocks_neg]
  simp only [hsub, hneg, ofLists_lyapunovResidual, ofLists_rowsGram, ofLists_rowsScalar,
    ofLists_rowsMul, ofLists_transpose, Matrix.map_sub _ Rat.cast_sub,
    Matrix.map_neg _ Rat.cast_neg, Matrix.map_add _ Rat.cast_add, Matrix.map_mul_ratCast,
    transpose_map, hγ, toSystem]
  congr 1 <;> abel

end RatLTI

/-! ### Bounded-real certificates -/

/-- A **bounded-real certificate** for a rational model and a squared gain `γ²`: a Lyapunov
certificate proving `A` Hurwitz, a storage matrix `P` with an `LDLᵀ` witness for `P ⪰ 0`, and an
`LDLᵀ` witness for the negated bounded-real matrix. -/
structure BoundedRealCert where
  /-- The rows of the Lyapunov matrix proving that `A` is Hurwitz (it may equal `P`). -/
  stableP : List (List ℚ)
  /-- The witnesses for `stableP ≻ 0` and `-(Aᵀ stableP + stableP A) ≻ 0`. -/
  stable : LyapunovCert
  /-- The rows of the storage matrix `P`. -/
  P : List (List ℚ)
  /-- A witness for `P ⪰ 0`. -/
  storage : LDLCert
  /-- A witness for `-[[Aᵀ P + P A + Cᵀ C, P B + Cᵀ D], [Bᵀ P + Dᵀ C, Dᵀ D - γ² I]] ⪰ 0`. -/
  lmi : LDLCert

namespace BoundedRealCert

variable {n m p : ℕ} (c : BoundedRealCert) (G : RatLTI n m p)

/-- Whether `c` certifies the imaginary-axis bound `∀ ω : ℝ, ‖H(i ω)‖ ≤ √γsq` for `G`:
`0 ≤ γsq`, the Lyapunov certificate is accepted for `A`, `P ⪰ 0`, and the negated bounded-real
matrix, recomputed from `G`, `P` and `γsq`, is positive semidefinite. -/
@[expose] def check (γsq : ℚ) : Bool :=
  decide (0 ≤ γsq) && c.stable.check n G.A c.stableP && c.storage.checkPosSemidef n c.P &&
    c.lmi.checkPosSemidef (n + m) (G.boundedRealRows c.P γsq)

variable {c G} {γsq : ℚ}

/-- **Soundness of the checker.** An accepted certificate gives `0 ≤ γ²`, a Hurwitz `A`,
`P ⪰ 0` and a negative semidefinite bounded-real matrix, over `ℝ`. -/
theorem sound (h : c.check G γsq = true) :
    0 ≤ γsq ∧ IsHurwitz G.toSystem.A ∧ ((ofLists n n c.P).map ((↑) : ℚ → ℝ)).PosSemidef ∧
      (-Cslib.ForMathlib.LTISystem.boundedRealMatrix G.toSystem
        ((ofLists n n c.P).map (↑)) γsq).PosSemidef := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hγ, hs⟩, hP⟩, hM⟩ := h
  refine ⟨hγ, isHurwitz_of_isExponentiallyStable (LyapunovCert.isExponentiallyStable_of_check hs),
    c.storage.posSemidef_of_checkPosSemidef hP, ?_⟩
  rw [← G.map_ofLists_boundedRealRows]
  exact (c.lmi.posSemidef_of_checkPosSemidef hM).submatrix _

/-- **Gain on every input phasor.** If the kernel accepts `c` for `G` and `γ²`, then
`‖H(i ω) v‖² ≤ γ² ‖v‖²` for every real `ω` and every complex `v`, in Euclidean norms. -/
theorem sq_norm_transferFunction_mulVec_le (h : c.check G γsq = true) (ω : ℝ)
    (v : Fin m → ℂ) :
    ‖WithLp.toLp 2 (G.toSystem.transferFunction (ω * I) *ᵥ v)‖ ^ 2 ≤
      γsq * ‖WithLp.toLp 2 v‖ ^ 2 :=
  have ⟨_, hA, _, hM⟩ := sound h
  Cslib.ForMathlib.LTISystem.sq_norm_transferFunction_mulVec_le hM
    (Cslib.ForMathlib.LTISystem.isUnit_smul_one_sub_map_of_isHurwitz hA (by simp)) v

open scoped Matrix.Norms.L2Operator in
/-- **Imaginary-axis `H∞` bound from an accepted certificate: `∀ ω : ℝ, ‖H(i ω)‖ ≤ √γ²`.** If
the kernel accepts `c` for `G` and `γ²`, then `‖H(i ω)‖ ≤ √γ²` in the `ℓ²` operator norm for
every real `ω`. -/
theorem norm_transferFunction_le (h : c.check G γsq = true) (ω : ℝ) :
    ‖G.toSystem.transferFunction (ω * I)‖ ≤ Real.sqrt γsq := by
  obtain ⟨hγ, hA, _, hM⟩ := sound h
  refine Cslib.ForMathlib.LTISystem.norm_transferFunction_le hA (P := (ofLists n n c.P).map (↑)) ?_
    (Real.sqrt_nonneg _) ω
  rwa [Real.sq_sqrt (by exact_mod_cast hγ)]

/-- **`L²` gain from an accepted certificate.** If the kernel accepts `c` for `G` and `γ²`, then
every solution on `[0, ∞)` from the zero initial state, driven by an input continuous on
`[0, ∞)` with `∫₀^∞ ‖u‖² < ∞`, has a square-integrable output with
`∫₀^∞ ‖y‖² ≤ γ² ∫₀^∞ ‖u‖²`. -/
theorem integrableOn_Ioi_and_integral_output_le (h : c.check G γsq = true)
    {u : ℝ → Fin m → ℝ} {x : ℝ → Fin n → ℝ} (hx : G.toSystem.IsSolutionOn u x (Ici 0))
    (hu : ContinuousOn u (Ici 0)) (hx₀ : x 0 = 0)
    (hu₂ : IntegrableOn (fun t => u t ⬝ᵥ u t) (Ioi 0)) :
    IntegrableOn (fun t => (G.toSystem.C *ᵥ x t + G.toSystem.D *ᵥ u t) ⬝ᵥ
        (G.toSystem.C *ᵥ x t + G.toSystem.D *ᵥ u t)) (Ioi 0) ∧
      ∫ t in Ioi 0, (G.toSystem.C *ᵥ x t + G.toSystem.D *ᵥ u t) ⬝ᵥ
          (G.toSystem.C *ᵥ x t + G.toSystem.D *ᵥ u t) ≤
        γsq * ∫ t in Ioi 0, u t ⬝ᵥ u t :=
  have ⟨hγ, _, hP, hM⟩ := sound h
  Cslib.ForMathlib.LTISystem.integrableOn_Ioi_and_integral_output_le hP hM (by exact_mod_cast hγ)
    hx hu hx₀ hu₂

/-- The single entry of a `1 × 1` transfer function is bounded by the certified gain. -/
private theorem sq_norm_apply_le {G : RatLTI n 1 1} (h : c.check G γsq = true) (ω : ℝ) :
    ‖G.toSystem.transferFunction (ω * I) 0 0‖ ^ 2 ≤ γsq := by
  have e := sq_norm_transferFunction_mulVec_le h ω (Pi.single 0 1)
  simpa [EuclideanSpace.norm_sq_eq, mulVec_single] using e

/-- **Small gain for two certified SISO systems.** If bounded-real certificates are accepted for
`G₁` with `γ₁²` and for `G₂` with `γ₂²`, and `σ² γ₁² γ₂² < 1`, then every well-posed feedback
loop of the two systems with sign or gain `σ` is internally stable: the state matrix of
`Cslib.ForMathlib.LTISystem.feedback` is Hurwitz. -/
theorem feedback_isHurwitz {n₁ n₂ : ℕ} {G₁ : RatLTI n₁ 1 1} {G₂ : RatLTI n₂ 1 1}
    {c₁ c₂ : BoundedRealCert} {γ₁sq γ₂sq σ : ℚ} (h₁ : c₁.check G₁ γ₁sq = true)
    (h₂ : c₂.check G₂ γ₂sq = true) (hσ : σ * σ * (γ₁sq * γ₂sq) < 1)
    (hw : Cslib.ForMathlib.LTISystem.WellPosed G₁.toSystem G₂.toSystem σ) :
    IsHurwitz (Cslib.ForMathlib.LTISystem.feedback G₁.toSystem G₂.toSystem σ hw).A := by
  obtain ⟨-, hA₁, -, -⟩ := sound h₁
  obtain ⟨-, hA₂, -, -⟩ := sound h₂
  set ρ := Real.sqrt ((σ * σ * (γ₁sq * γ₂sq) : ℚ) : ℝ)
  have hρ : ρ < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    exact_mod_cast hσ
  exact Cslib.ForMathlib.LTISystem.feedback_isHurwitz_of_norm_loop_le hw hA₁ hA₂ hρ fun ω =>
    Real.le_sqrt_of_sq_le (sq_norm_ratCast_mul_mul_le (sq_norm_apply_le h₁ ω)
      (sq_norm_apply_le h₂ ω))

end BoundedRealCert

/-! ### Multichannel gain witnesses -/

/-- The value `E(ω²) + i ω O(ω²)` at `i ω` of the real polynomial with coefficients `cs`, in
`ℚ(i) = QuadraticAlgebra ℚ (-1) 0`, computed from the even and odd parts `evenOdd cs`. -/
@[expose] def evalImag (cs : List ℚ) (ω : ℚ) : QuadraticAlgebra ℚ (-1) 0 :=
  ⟨Cslib.RealRoot.evalAt (evenOdd cs).1 (ω * ω), ω * Cslib.RealRoot.evalAt (evenOdd cs).2 (ω * ω)⟩

/-- `evalImag` is the value of the polynomial at `i ω`. -/
theorem aeval_evalImag (cs : List ℚ) (ω : ℚ) :
    aeval (((ω : ℝ) : ℂ) * I) (ofCoeffList cs) = toComplex (evalImag cs ω) := by
  rw [toComplex_apply, aeval_evenOdd, RatLTI.aeval_sq_ratCast, RatLTI.aeval_sq_ratCast]
  simp only [evalImag]
  push_cast
  ring

/-- A **multichannel gain witness**: a rational angular frequency `ω` and an input phasor
`v ∈ ℚ(i)ᵐ`, whose entry `j` is `re[j] + i im[j]` (missing entries are `0`). -/
structure GainWitness where
  /-- The angular frequency. -/
  ω : ℚ
  /-- The real parts of the phasor's entries. -/
  re : List ℚ
  /-- The imaginary parts of the phasor's entries. -/
  im : List ℚ

namespace GainWitness

variable {n m p : ℕ} (w : GainWitness) (G : RatLTI n m p)

/-- The input phasor `v`, a complex `m`-vector. -/
@[expose] noncomputable def vec (m : ℕ) : Fin m → ℂ :=
  fun j => ((w.re.getD j 0 : ℚ) : ℂ) + ((w.im.getD j 0 : ℚ) : ℂ) * I

/-- `‖χ(i ω) H(i ω) v‖²`, exactly: the sum over the outputs `i` of the norm in `ℚ(i)` of
`Σⱼ num_ij(i ω) vⱼ`. -/
@[expose] def outNormSq : ℚ :=
  ((List.finRange p).map fun i : Fin p => QuadraticAlgebra.norm
    ((List.finRange m).map fun j : Fin m =>
      evalImag (G.numCoeffs i j) w.ω * ⟨w.re.getD j 0, w.im.getD j 0⟩).sum).sum

/-- **The witness check**: `i ω I - A` is invertible (`RatLTI.pointOk` on the whole axis) and
`γ² Q(ω²) ‖v‖² < ‖χ(i ω) H(i ω) v‖²`, i.e. `γ² ‖v‖² < ‖H(i ω) v‖²` since `Q(ω²) = |χ(i ω)|²`.
Here `‖v‖²` is the sum of the norms in `ℚ(i)` of the entries of `v`. -/
@[expose] def check (γsq : ℚ) : Bool :=
  G.pointOk ⟨0, none⟩ w.ω &&
    decide (γsq * (Cslib.RealRoot.evalAt G.gainDen (w.ω * w.ω) *
      ((List.finRange m).map fun j : Fin m =>
        QuadraticAlgebra.norm (⟨w.re.getD j 0, w.im.getD j 0⟩ : QuadraticAlgebra ℚ (-1) 0)).sum) <
      w.outNormSq G)

/-- Entry `j` of the phasor, in `ℚ(i)`. -/
@[expose] def entry (j : ℕ) : QuadraticAlgebra ℚ (-1) 0 := ⟨w.re.getD j 0, w.im.getD j 0⟩

/-- Entry `i` of `χ(i ω) H(i ω) v = Σⱼ num_ij(i ω) vⱼ`, in `ℚ(i)`. -/
@[expose] def response (i : Fin p) : QuadraticAlgebra ℚ (-1) 0 :=
  ∑ j : Fin m, evalImag (G.numCoeffs i j) w.ω * w.entry j

private theorem outNormSq_eq : w.outNormSq G = ∑ i, QuadraticAlgebra.norm (w.response G i) := by
  simp only [response, Fin.sum_univ_def]
  rfl

private theorem check_eq (γsq : ℚ) :
    w.check G γsq = (G.pointOk ⟨0, none⟩ w.ω && decide (γsq *
      (Cslib.RealRoot.evalAt G.gainDen (w.ω * w.ω) *
        ∑ j : Fin m, QuadraticAlgebra.norm (w.entry j)) < w.outNormSq G)) := by
  rw [Fin.sum_univ_def]
  rfl

variable {w G}

/-- Entry `j` of the phasor `v` is the image of `entry j`. -/
theorem vec_eq (j : Fin m) : w.vec m j = toComplex (w.entry j) := by
  simp [vec, entry, toComplex_apply]

private theorem sq_norm_vec :
    ‖WithLp.toLp 2 (w.vec m)‖ ^ 2 = ((∑ j : Fin m, QuadraticAlgebra.norm (w.entry j) : ℚ) : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm]
  exact (congrArg normSq (vec_eq j)).trans (normSq_toComplex _)

/-- The response at a witness point, exactly over `ℚ(i)`: entry `i` of `H(i ω) v` is the image in
`ℂ` of `Σⱼ num_ij(i ω) vⱼ`, divided by `χ(i ω)`. -/
theorem transferFunction_mulVec_apply (h : G.pointOk ⟨0, none⟩ w.ω = true) (i : Fin p) :
    (G.toSystem.transferFunction (((w.ω : ℝ) : ℂ) * I) *ᵥ w.vec m) i =
      toComplex (w.response G i) / aeval (((w.ω : ℝ) : ℂ) * I) (ofCoeffList G.charCoeffs) := by
  obtain ⟨hc, -, hχ, -, -⟩ := G.pointOk_sound h
  sum_ring [mulVec, dotProduct, response, map_sum, div_eq_mul_inv,
    G.transferFunction_apply_eq hc hχ, map_mul, ← aeval_evalImag, vec_eq]

/-- **Exact gain at a witness point.** If `i ω I - A` passes `pointOk`, then it is invertible and
`‖H(i ω) v‖² = ‖χ(i ω) H(i ω) v‖² / Q(ω²)`, computed exactly over `ℚ(i)`. -/
theorem sq_norm_transferFunction_mulVec (h : G.pointOk ⟨0, none⟩ w.ω = true) :
    IsUnit ((((w.ω : ℝ) : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        G.toSystem.A.map (algebraMap ℝ ℂ)) ∧
      ‖WithLp.toLp 2 (G.toSystem.transferFunction (((w.ω : ℝ) : ℂ) * I) *ᵥ w.vec m)‖ ^ 2 =
        (w.outNormSq G : ℝ) / (Cslib.RealRoot.evalAt G.gainDen (w.ω * w.ω) : ℝ) := by
  refine ⟨(G.pointOk_sound h).2.2.2.2, ?_⟩
  rw [EuclideanSpace.norm_sq_eq, outNormSq_eq, Rat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [WithLp.ofLp_toLp, transferFunction_mulVec_apply h, Complex.sq_norm, normSq_div,
    normSq_toComplex, G.normSq_aeval_charCoeffs]

/-- **An accepted witness violates the gain bound.** If the kernel accepts `w` for `G` and `γ²`,
then `i ω I - A` is invertible and `γ² ‖v‖² < ‖H(i ω) v‖²` for the witness phasor `v`. -/
theorem lt_sq_norm_transferFunction_mulVec {γsq : ℚ} (h : w.check G γsq = true) :
    IsUnit ((((w.ω : ℝ) : ℂ) * I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        G.toSystem.A.map (algebraMap ℝ ℂ)) ∧
      (γsq : ℝ) * ‖WithLp.toLp 2 (w.vec m)‖ ^ 2 <
        ‖WithLp.toLp 2 (G.toSystem.transferFunction (((w.ω : ℝ) : ℂ) * I) *ᵥ w.vec m)‖ ^ 2 := by
  simp only [check_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hU, he⟩ := sq_norm_transferFunction_mulVec h.1
  refine ⟨hU, ?_⟩
  rw [he, sq_norm_vec, lt_div_iff₀ (by cast_linarith only [(G.pointOk_sound h.1).2.2.2.1])]
  cast_linarith only [h.2]

open scoped Matrix.Norms.L2Operator in
/-- **An accepted witness refutes the operator-norm bound**: `γ² < ‖H(i ω)‖²` in the `ℓ²`
operator norm, at a frequency where `i ω I - A` is invertible. -/
theorem lt_sq_norm_transferFunction {γsq : ℚ} (h : w.check G γsq = true) :
    (γsq : ℝ) < ‖G.toSystem.transferFunction (((w.ω : ℝ) : ℂ) * I)‖ ^ 2 := by
  obtain ⟨-, hlt⟩ := lt_sq_norm_transferFunction_mulVec h
  set H := G.toSystem.transferFunction (((w.ω : ℝ) : ℂ) * I)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (H.l2_opNorm_mulVec (WithLp.toLp 2 (w.vec m))) 2
  rw [mul_pow] at h2
  exact lt_of_mul_lt_mul_right (hlt.trans_le h2) (sq_nonneg _)

/-- **An accepted witness rules out every bounded-real certificate** for the same `γ²`. -/
theorem check_eq_false {γsq : ℚ} (h : w.check G γsq = true) (c : BoundedRealCert) :
    c.check G γsq = false := by
  by_contra hc
  rw [Bool.not_eq_false] at hc
  have := c.sq_norm_transferFunction_mulVec_le hc (w.ω : ℝ) (w.vec m)
  linarith [(lt_sq_norm_transferFunction_mulVec h).2]

/-- The witness that drives input `j` alone with unit amplitude, at `ω`. -/
@[expose] def single (ω : ℚ) (j : ℕ) : GainWitness :=
  ⟨ω, (List.range (j + 1)).map fun k => if k = j then 1 else 0, []⟩

private theorem vec_single (ω : ℚ) (j : Fin m) : (single ω j).vec m = Pi.single j 1 := by
  ext k
  by_cases hk : k = j
  · subst hk; simp [single, vec, List.getD_eq_getElem?_getD]
  · have hk' : (k : ℕ) ≠ j := fun e => hk (Fin.ext e)
    by_cases hlt : (k : ℕ) < j + 1
    · simp [single, vec, List.getD_eq_getElem?_getD, hlt, hk, hk']
    · simp [single, vec, List.getD_eq_getElem?_getD, hk, List.getElem?_eq_none, not_lt.1 hlt]

/-- **SISO witnesses are multichannel witnesses.** If the upper gain verdict for the entry
`(i, j)` on a band reports `violated ω`, then the multichannel witness that drives input `j`
alone at `ω` is accepted for the same `γ²`: `‖H(i ω) eⱼ‖² ≥ |H i j (i ω)|² > γ²`. -/
theorem check_single_of_gainLeVerdict {i : Fin p} {j : Fin m} {B : FreqBand} {γsq ω : ℚ}
    (h : G.gainLeVerdict i j B γsq = .violated ω) : (single ω j).check G γsq = true := by
  obtain ⟨hp, hbad⟩ := G.gainLeVerdict_violated h
  have hp' : G.pointOk ⟨0, none⟩ ω = true := by
    simp only [RatLTI.pointOk, FreqBand.memRat, Bool.and_eq_true, decide_eq_true_eq,
      Option.all_none, abs_nonneg, and_true] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have hij := (G.sq_norm_eq_sqGainAt hp i j).2.2
  have hbad' : (γsq : ℝ) < G.sqGainAt i j ω := by exact_mod_cast hbad
  have he : ‖WithLp.toLp 2 (G.toSystem.transferFunction (((ω : ℝ) : ℂ) * I) *ᵥ
      Pi.single j 1)‖ ^ 2 = ((single ω j).outNormSq G : ℝ) /
        (Cslib.RealRoot.evalAt G.gainDen (ω * ω) : ℝ) := by
    rw [← vec_single]
    exact (sq_norm_transferFunction_mulVec (w := single ω j) hp').2
  have hv : ((∑ k : Fin m, QuadraticAlgebra.norm ((single ω j).entry k) : ℚ) : ℝ) = 1 := by
    rw [← sq_norm_vec, vec_single, EuclideanSpace.norm_sq_eq]
    simp [Pi.single_apply, apply_ite (fun z : ℂ => ‖z‖ ^ 2)]
  have hcol : ‖G.toSystem.transferFunction (((ω : ℝ) : ℂ) * I) i j‖ ^ 2 ≤
      ‖WithLp.toLp 2 (G.toSystem.transferFunction (((ω : ℝ) : ℂ) * I) *ᵥ Pi.single j 1)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, mulVec_single_one]
    exact Finset.single_le_sum (f := fun k =>
      ‖(G.toSystem.transferFunction (((ω : ℝ) : ℂ) * I))ᵀ j k‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hQ : (0 : ℝ) < (Cslib.RealRoot.evalAt G.gainDen (ω * ω) : ℚ) := by
    exact_mod_cast (G.pointOk_sound hp').2.2.2.1
  have hlt := hbad'.trans_le (hij ▸ hcol)
  rw [he, lt_div_iff₀ hQ] at hlt
  have hv' : ∑ k : Fin m, QuadraticAlgebra.norm ((single ω j).entry k) = 1 := by exact_mod_cast hv
  have hω : (single ω j).ω = ω := rfl
  rw [check_eq, hω, hp', Bool.true_and, decide_eq_true_eq, hv', mul_one]
  exact_mod_cast hlt

end GainWitness

end Cslib.LinearAlgebra
