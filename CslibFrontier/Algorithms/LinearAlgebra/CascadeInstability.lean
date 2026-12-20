/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearAlgebra.LDLCertificate
public import CslibFrontier.Algorithms.LinearAlgebra.RatLTIInterconnection
import CslibFrontier.Algorithms.LinearAlgebra.LyapunovCertificate
import CslibFrontier.Foundations.Analysis.ODE.AcyclicStability

/-!
# Instability certificates of cascades

A cascade `[[A₁, 0], [K, A₂]]` (stage 1 drives stage 2 through `K`) is unstable as soon as one
stage is: a Lyapunov stable cascade has Lyapunov stable stages
(`Cslib.ForMathlib.LTISystem.isLyapunovStable_of_series`). This module transfers the certificates
`Cslib.LinearAlgebra.InstabilityCert` of a stage to the cascade, which lift differently in the two
positions. The certificate's condition is one matrix inequality on the whole state,
`-((A - ε • 1)ᵀ P + P (A - ε • 1)) ⪰ 0` with `x₀ᵀ P x₀ < 0`.

## Unstable upstream stage: zero padding

With `P = diag(P₁, 0)` the residual of the cascade is `diag(R₁, 0)`, where `R₁` is stage 1's
residual: the coupling `K` only meets the zero block of `P`. So the certificate of stage 1,
padded with zeros (`InstabilityCert.padUpstream`: the rate, `x₀ = (x₀₁, 0)` and the witness
`diag(L₁, 1)`, `diag(d₁, 0)` of `LDLCert.padZeros`), is accepted for the rows of
`RatLTI.series` and the padded matrix `InstabilityCert.padUpstreamRows`, whenever stage 1's
certificate is accepted (`InstabilityCert.check_padUpstream`). No new certificate has to be
searched for, and the kernel need not check the padded one: the theorem says it would pass.

## Unstable downstream stage: the invariant subspace

`P = diag(0, P₂)` does **not** work in general: the residual has the off-diagonal blocks `P₂ K`
and `Kᵀ P₂` next to a zero block, so it is semidefinite only if `P₂ K = 0`
(`CslibFrontierTests.BoundedRealCertificate` has a case where every certificate with this `P` is
rejected; `InstabilityCert.not_exists_check_of_quadForm_neg`, in
`CslibFrontier.Algorithms.LinearAlgebra.LyapunovCertificate`, turns a rational vector with a
negative residual form into such a rejection). Instability carries over as a theorem instead:
the states `(0, x₂)` are invariant, and the cascade's trajectory from them is stage 2's
(`Cslib.ForMathlib.Matrix.exp_smul_fromBlocks_zero₁₂_mulVec_sumElim_zero`), so the growth bound of
stage 2's certificate holds for the cascade with the same constant
(`InstabilityCert.sqrt_mul_exp_le_norm_series_right`). Loss of Lyapunov or asymptotic stability
passes to the cascade from either stage, by the contrapositive of
`Cslib.ForMathlib.LTISystem.isLyapunovStable_of_series` and
`Cslib.ForMathlib.LTISystem.isAsymptoticallyStable_of_series`, and an eigenvalue of either stage is
one of the cascade (`Cslib.ForMathlib.LTISystem.mem_spectrum_series_A_iff`).

## Feedback

Feedback loops have no such rule: closing a loop around unstable parts may stabilize it, and
around stable parts destabilize it. Their instability is certified on the closed-loop
realization directly.

## Main definitions

* `Cslib.LinearAlgebra.InstabilityCert.padUpstreamRows`, `InstabilityCert.padUpstream`.

## Main results

* `Cslib.LinearAlgebra.InstabilityCert.check_padUpstream`: the padded certificate is accepted.
* `Cslib.LinearAlgebra.InstabilityCert.sqrt_mul_exp_le_norm_series_right`: the downstream
  stage's growth bound for the cascade.
-/

public section

open Matrix Mathlib.Tactic.Matrix
open Cslib.ForMathlib.LTISystem (series series_A)
open Cslib.ForMathlib.Matrix (norm_exp_smul_fromBlocks_zero₁₂_mulVec_sumElim_zero)

namespace Cslib.LinearAlgebra

/-! ### The padded certificate -/

namespace InstabilityCert

/-- The rows of `diag(P, 0)`, of size `n₁ + n₂`, with the states of the first stage first, as in
`RatLTI.series`. -/
@[expose] def padUpstreamRows (n₁ n₂ : ℕ) (P : List (List ℚ)) : List (List ℚ) :=
  (RowTable.ofMatrix ((fromBlocks (ofLists n₁ n₁ P) 0 0 (0 : Matrix (Fin n₂) (Fin n₂) ℚ)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm)).rows

/-- **The zero-padded certificate of an upstream stage**, for `P = diag(P₁, 0)`
(`padUpstreamRows`): the same rate, `x₀ = (x₀₁, 0)`, and the witness `diag(L₁, 1)`,
`diag(d₁, 0)` for the residual `diag(R₁, 0)`. -/
@[expose] def padUpstream (c : InstabilityCert) (n₁ n₂ : ℕ) : InstabilityCert where
  rate := c.rate
  x₀ := c.x₀ ++ List.replicate n₂ 0
  Q := c.Q.padZeros n₁ n₂

variable {n₁ n₂ m p q : ℕ}

/-- The reindexing `Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂)` of square matrices, as an algebra
isomorphism. -/
private abbrev reix (n₁ n₂ : ℕ) :
    Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℚ ≃ₐ[ℚ] Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℚ :=
  reindexAlgEquiv ℚ ℚ finSumFinEquiv

private theorem reix_apply (M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℚ) :
    reix n₁ n₂ M = M.submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl

private theorem reix_transpose (M : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℚ) :
    (reix n₁ n₂ M)ᵀ = reix n₁ n₂ Mᵀ := rfl

/-- **The zero-padded certificate is accepted.** If `c` is accepted for stage 1, with rows `A₁`
and `P₁`, then `c.padUpstream n₁ n₂` is accepted for the rows of the cascade `G₁.series G₂` and
`diag(P₁, 0)`, whatever stage 2 and the coupling are. -/
theorem check_padUpstream {c : InstabilityCert} {P : List (List ℚ)} {G₁ : RatLTI n₁ m p}
    (G₂ : RatLTI n₂ p q) (h : c.check n₁ G₁.A P = true) :
    (c.padUpstream n₁ n₂).check (n₁ + n₂) (G₁.series G₂).A (padUpstreamRows n₁ n₂ P) = true := by
  have hc := h
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨-, hPshape⟩, hPs⟩, hx⟩, hq⟩, hQ⟩, hd⟩ := hc
  have hPs' : (ofLists n₁ n₁ P)ᵀ = ofLists n₁ n₁ P := (transpose_eq_self_iff hPshape).1 hPs
  obtain ⟨⟨hlen, hdlen, hl⟩, hLd⟩ := LDLCert.eq_of_factorsLyapunovResidual hPs' hQ
  -- the cascade's matrices, reindexed
  set Pb : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℚ := fromBlocks (ofLists n₁ n₁ P) 0 0 0
  have hP' : ofLists (n₁ + n₂) (n₁ + n₂) (padUpstreamRows n₁ n₂ P) = reix n₁ n₂ Pb :=
    ofLists_rows_ofMatrix _
  obtain ⟨K, hA'⟩ : ∃ K, ofLists (n₁ + n₂) (n₁ + n₂) (G₁.series G₂).A =
      reix n₁ n₂ (fromBlocks (ofLists n₁ n₁ G₁.A) 0 K (ofLists n₂ n₂ G₂.A)) :=
    ⟨_, ofLists_rows_ofMatrix _⟩
  have hx' : ofList (n₁ + n₂) (c.padUpstream n₁ n₂).x₀ =
      Sum.elim (ofList n₁ c.x₀) 0 ∘ finSumFinEquiv.symm :=
    ofList_append_replicate_zero hx
  have hone : ((c.rate • 1 : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) ℚ)) =
      reix n₁ n₂ (fromBlocks (c.rate • 1) 0 0 (c.rate • 1)) := by
    rw [show fromBlocks (c.rate • 1) 0 0 (c.rate • 1) =
        c.rate • (1 : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℚ) by
      rw [← fromBlocks_one, fromBlocks_smul]; simp only [smul_zero], map_smul, map_one]
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨isShape_rows_ofMatrix _, isShape_rows_ofMatrix _⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · -- `diag(P₁, 0)` is symmetric
    refine (transpose_eq_self_iff (rows := padUpstreamRows n₁ n₂ P) (isShape_rows_ofMatrix _)).2 ?_
    rw [hP', reix_transpose]
    simp only [Pb, fromBlocks_transpose, transpose_zero, hPs']
  · simp [padUpstream, hx]
  · -- the energy of `(x₀₁, 0)` is that of `x₀₁`
    rw [quadForm_eq, hx', hP', reix_apply, submatrix_mulVec_equiv, comp_equiv_symm_dotProduct,
      Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]
    rw [quadForm_eq] at hq
    convert hq using 1
    simp [Pb, fromBlocks_mulVec, Function.comp_assoc]
  · -- the residual is `diag(R₁, 0)`, factored by the padded witness `diag(L₁, 1)`, `diag(d₁, 0)`
    obtain ⟨hl₁, hl₂, hl₃⟩ := LDLCert.padZeros_wellFormed (k := n₂) hlen hdlen hl
    refine LDLCert.factorsLyapunovResidual_of_eq hl₁ hl₂ hl₃ ?_
    rw [show (c.padUpstream n₁ n₂).Q = c.Q.padZeros n₁ n₂ from rfl,
      LDLCert.LDLt_padZeros hlen hl hdlen, ← hLd, ← reix_apply, ofLists_lyapunovResidual,
      ofLists_shiftRows, hA', hP',
      show (c.padUpstream n₁ n₂).rate = c.rate from rfl, hone, ← map_sub, reix_transpose,
      ← map_mul, ← map_mul, ← map_add, ← map_neg]
    congr 1
    simp only [Pb, ofLists_lyapunovResidual, ofLists_shiftRows, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add, neg_zero, add_zero, fromBlocks_transpose, transpose_zero,
      fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul]
  · simp only [padUpstream, LDLCert.padZeros, List.all_append, Bool.and_eq_true, hd, true_and]
    simp

/-! ### Growth of the cascade -/

/-- **Stage 2's growth bound holds for the cascade.** If `c` is accepted for stage 2, the
trajectory of the cascade `G₁.series G₂` from `(0, x₀)` is stage 2's trajectory from `x₀`, and
satisfies its bound `‖x t‖ ≥ √(-(x₀ᵀ P x₀) / ‖P‖) exp (ε t)`. No certificate for the cascade is
involved: padding `P` to `diag(0, P)` fails in general. -/
theorem sqrt_mul_exp_le_norm_series_right {c : InstabilityCert} {P : List (List ℚ)}
    (G₁ : RatLTI n₁ m p) {G₂ : RatLTI n₂ p q} (h : c.check n₂ G₂.A P = true) {t : ℝ}
    (ht : 0 ≤ t) :
    Real.sqrt (-((fun i => ((ofList n₂ c.x₀ i : ℚ) : ℝ)) ⬝ᵥ
        (ofLists n₂ n₂ P).map ((↑) : ℚ → ℝ) *ᵥ (fun i => ((ofList n₂ c.x₀ i : ℚ) : ℝ))) /
        ‖toEuclideanCLM (𝕜 := ℝ) ((ofLists n₂ n₂ P).map ((↑) : ℚ → ℝ))‖) *
        Real.exp (c.rate * t) ≤
      ‖WithLp.toLp 2 (NormedSpace.exp
        (t • (Cslib.ForMathlib.LTISystem.series G₁.toSystem G₂.toSystem).A) *ᵥ
        Sum.elim (0 : Fin n₁ → ℝ) (fun i => ((ofList n₂ c.x₀ i : ℚ) : ℝ)))‖ := by
  rw [series_A, norm_exp_smul_fromBlocks_zero₁₂_mulVec_sumElim_zero]
  exact sqrt_mul_exp_le_norm_of_check h ht

end InstabilityCert

end Cslib.LinearAlgebra
