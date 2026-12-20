/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.StepBandCertificate
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Kernel-checked enclosures of free responses

For a rational model `G` (`Cslib.LinearAlgebra.RatLTI`), a rational initial state `w` and a
rational time `T`, a certificate (`Cslib.LinearAlgebra.FreeResponseCert`) encloses the output
`(C exp (T A) w)_o` of the free response in a rational interval. It is the tool for a settling
claim at one instant: the deviation of a solution for a constant input from its equilibrium is a
free response (`LTISystem.IsSolutionOn.eq_add_exp_smul_mulVec`), and it is linear in the initial
deviation, so enclosures for the vertices or the basis vectors of a set of initial states give a
bound for the whole set.

An untrusted tool supplies:

* a decay certificate (`Cslib.LinearAlgebra.DecayCert`) with matrix `P` and output gain `γ`
  (`Cᵀ C ⪯ γ P`), and a rational `g ≥ 0` with `γ ≤ g²`;
* a Taylor order `K` and steps `(hₖ, cₖ, rₖ)`: step lengths `hₖ ≥ 0`, centers `cₖ` (rounded, for
  instance to dyadic rationals) and radii `rₖ`.

The checker proves by induction that `‖exp (tₖ A) w - cₖ‖_P ≤ rₖ` at `tₖ = h₁ + ⋯ + hₖ`, starting
from `c₀ = w` and `r₀ = 0`, with the step check of the step-response bands
(`Cslib.LinearAlgebra.taylorStep_nrm_le`): the exact Taylor sum of order `K` of `exp (hₖ A) cₖ₋₁`,
its first omitted term `q` and the rounding `d` to `cₖ` satisfy `2 (dᵀ P d + qᵀ P q) ≤
(rₖ - rₖ₋₁)²`. At the end, `|(C exp (T A) w)_o - (C c_N)_o| ≤ g r_N`
(`Cslib.LinearAlgebra.FreeResponseCert.abs_sub_le`), with `T` the sum of the steps
(`FreeResponseCert.time`). Every check is exact rational arithmetic that the kernel evaluates
(`decide +kernel`). A rejected certificate proves nothing.

The enclosure is only as tight as the rounding and the Taylor remainders: the decay certificate
is used for the non-expansion of `‖·‖_P` under the flow and for the output bound, not for its
rate.

## Main definitions

* `Cslib.LinearAlgebra.FreeStep`, `Cslib.LinearAlgebra.FreeResponseCert`,
  `FreeResponseCert.check`, `FreeResponseCert.time`, `FreeResponseCert.mid`,
  `FreeResponseCert.width`.

## Main results

* `Cslib.LinearAlgebra.FreeResponseCert.abs_sub_le`: the enclosure of the free response, and
  `Cslib.LinearAlgebra.FreeResponseCert.mem_Icc`: the same enclosure as a closed interval with
  rational endpoints.
-/

public section

open Set Matrix NormedSpace Mathlib.Tactic.Matrix
open Cslib.ForMathlib.Matrix.PosSemidef (exists_dotProduct_mulVec_eq_norm_sq)

namespace Cslib.LinearAlgebra

/-- One step of a free-response enclosure: the step length `h`, the center `c` of the state at
the end of the step and a radius `r` with `‖exp (t A) w - c‖_P ≤ r` there. -/
structure FreeStep where
  /-- The step length. -/
  h : ℚ
  /-- The center at the end of the step. -/
  c : List ℚ
  /-- The radius at the end of the step. -/
  r : ℚ

/-- An untrusted certificate enclosing a free response `C exp (T A) w`. -/
structure FreeResponseCert where
  /-- The decay certificate: `P`, `γ` and their witnesses. -/
  decay : DecayCert
  /-- A gain `g ≥ 0` with `γ ≤ g²`. -/
  g : ℚ
  /-- The Taylor order `K`. -/
  order : ℕ
  /-- The steps. -/
  steps : List FreeStep

namespace FreeResponseCert

/-- Whether the steps `ss`, starting from the center `cq` with radius `r`, are accepted: each has
`h ≥ 0`, a radius at least the previous one, and the Taylor step check of
`Cslib.LinearAlgebra.taylorStep_nrm_le`. -/
@[expose] def stepsOk (n : ℕ) (A P : List (List ℚ)) (order : ℕ) :
    List ℚ → ℚ → List FreeStep → Bool
  | _, _, [] => true
  | cq, r, s :: ss =>
    let tay := taylor n A s.h order cq
    decide (0 ≤ s.h) && decide (r ≤ s.r) &&
      decide (2 * (quadForm n P (vecLin n 1 (-1) tay.1 s.c) + quadForm n P tay.2) ≤
        (s.r - r) ^ 2) &&
      stepsOk n A P order s.c s.r ss

/-- The sum of the step lengths. -/
@[expose] def sumH : List FreeStep → ℚ
  | [] => 0
  | s :: ss => s.h + sumH ss

/-- The last center, `cq` if there are no steps. -/
@[expose] def lastC : List ℚ → List FreeStep → List ℚ
  | cq, [] => cq
  | _, s :: ss => lastC s.c ss

/-- The last radius, `r` if there are no steps. -/
@[expose] def lastR : ℚ → List FreeStep → ℚ
  | r, [] => r
  | _, s :: ss => lastR s.r ss

variable {n m p : ℕ} (c : FreeResponseCert) (G : RatLTI n m p) (w : List ℚ) (o : Fin p)

/-- The time `T` of the enclosure: the sum of the steps. -/
@[expose] def time : ℚ := sumH c.steps

/-- The midpoint `(C c_N)_o` of the enclosure of output `o`. -/
@[expose] def mid : ℚ := (rowsMulVec p n G.C (lastC w c.steps)).getD o 0

/-- The half-width `g r_N` of the enclosure. -/
@[expose] def width : ℚ := c.g * lastR 0 c.steps

/-- Whether `c` encloses the free response of `G` from `w`: the decay certificate is accepted,
`g ≥ 0` with `γ ≤ g²`, and the steps from the center `w` with radius `0` are accepted. -/
@[expose] def check : Bool :=
  c.decay.check G && decide (0 ≤ c.g) && decide (c.decay.γ ≤ c.g ^ 2) &&
    stepsOk n G.A c.decay.P c.order w 0 c.steps

variable {c G w}

section Sound

variable {P : List (List ℚ)} {K : DecayConstants} {τ : ℚ} {F : Matrix (Fin n) (Fin n) ℝ}
  (hF : ∀ v, v ⬝ᵥ realOfRows n n P *ᵥ v = ‖WithLp.toLp 2 (F *ᵥ v)‖ ^ 2)
  (hI : DecayInequalities G.toSystem (realOfRows n n P) K τ)
include hF hI

/-- The steps carry the enclosure of the center `cq` with radius `r` to the last center and
radius, after the sum of the steps. -/
private theorem stepsOk_nrm (order : ℕ) :
    ∀ (ss : List FreeStep) (cq : List ℚ) (r : ℚ) (z : Fin n → ℝ),
      ‖WithLp.toLp 2 (F *ᵥ (z - realOfList n cq))‖ ≤ r →
      stepsOk n G.A P order cq r ss = true →
      ‖WithLp.toLp 2 (F *ᵥ (exp ((sumH ss : ℝ) • G.toSystem.A) *ᵥ z -
        realOfList n (lastC cq ss)))‖ ≤ lastR r ss
  | [], cq, r, z, hz, _ => by simpa [sumH, lastC, lastR] using hz
  | s :: ss, cq, r, z, hz, h => by
    simp only [stepsOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hh, hr⟩, hchk⟩, hss⟩ := h
    have hstep := taylorStep_nrm_le hF hI order hh hz (sub_nonneg.2 hr) hchk
    rw [Rat.cast_sub, add_sub_cancel] at hstep
    have := stepsOk_nrm order ss s.c s.r _ hstep hss
    have ht : ((sumH (s :: ss) : ℚ) : ℝ) = (sumH ss : ℝ) + s.h := by
      simp only [sumH, Rat.cast_add]
      ring
    simp only [lastC, lastR]
    rwa [ht, add_smul, Matrix.exp_add_of_commute _ _
      (((Commute.refl G.toSystem.A).smul_left _).smul_right _), ← mulVec_mulVec]

end Sound

/-- **Soundness of the free-response checker.** If the kernel accepts `c` for the model `G` and
the initial state `w`, the output `o` of the free response of the real system of `G` from `w` at
time `c.time` lies within `c.width` of `c.mid G w o`. -/
theorem abs_sub_le (h : c.check G w = true) :
    |(G.toSystem.C *ᵥ (exp ((c.time : ℝ) • G.toSystem.A) *ᵥ realOfList n w)) o -
      c.mid G w o| ≤ c.width := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd, hg⟩, hγ⟩, hs⟩ := h
  have hI := DecayCert.decayInequalities hd
  obtain ⟨F, hF⟩ := exists_dotProduct_mulVec_eq_norm_sq hI.posSemidef
  have hz := stepsOk_nrm hF hI c.order c.steps w 0 (realOfList n w) (by simp) hs
  have hout := abs_output_le_nrm hF hI (o := o) hγ hg (exp ((c.time : ℝ) • G.toSystem.A) *ᵥ
    realOfList n w - realOfList n (lastC w c.steps))
  rw [mid, cast_getD_rowsMulVec]
  change |_ - (G.toSystem.C *ᵥ _) o| ≤ _
  rw [← Pi.sub_apply, ← mulVec_sub]
  refine hout.trans ?_
  rw [width, Rat.cast_mul]
  exact mul_le_mul_of_nonneg_left hz (by exact_mod_cast hg)

/-- **The enclosure as an interval.** -/
theorem mem_Icc (h : c.check G w = true) :
    (G.toSystem.C *ᵥ (exp ((c.time : ℝ) • G.toSystem.A) *ᵥ realOfList n w)) o ∈
      Icc ((c.mid G w o - c.width : ℚ) : ℝ) ((c.mid G w o + c.width : ℚ) : ℝ) := by
  have := abs_le.1 (abs_sub_le (o := o) h)
  constructor <;> cast_linarith only [this.1, this.2]

end FreeResponseCert

end Cslib.LinearAlgebra
