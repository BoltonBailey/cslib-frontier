/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.IcosahedralRep
public import CslibFrontier.Foundations.GroupTheory.SL2F4
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Real Wedderburn–Artin / non-Abelian Fourier basis of `ℝ[SL₂(𝔽₄)]`

This module proves basis-free real Schur orthogonality for finite-group matrix representations
via the idempotent averaging projection `P(T) = |G|⁻¹ ∑ g, ρ₁(g) T ρ₂(g⁻¹)`, constructs all
five real irreducible representations `{1, ρ₃, ρ₃', ρ₄, ρ₅}` of `A₅ ≅ SL₂(𝔽₄)`
(`1² + 3² + 3² + 4² + 5² = 60`), verifies their complete character table, and establishes the
exact Wedderburn–Artin matrix-trace expansion of every real-valued function `φ : GF4.SL2 → ℝ`.

1. **Basis-free real Schur orthogonality (`schur_matrixCoeff_cross_eq_zero`,
   `schur_matrixCoeff_self`):** Over `ℝ`, the averaging operator `P` on `Matrix (Fin d₁) (Fin d₂) ℝ`
   is idempotent with `trace P = finrank (range P) = |G|⁻¹ ∑ g, trace(ρ₁ g) * trace(ρ₂ g⁻¹)`.
   When this normalized character inner product is `0`, `P = 0` gives cross orthogonality of
   matrix entries; when `ρ₁ = ρ₂`, `0 < d₁`, and the normalized inner product is `1` (i.e.,
   `∑ g, trace(ρ₁ g) * trace(ρ₁ g⁻¹) = |G|`), `range P = span {1}` gives
   `P(T) = (trace T / d₁) • 1` and exact self-orthogonality of matrix entries without requiring
   complexification or orthonormalization.
2. **The five real irreducible representations of `A₅` and `SL₂(𝔽₄)`:**
   * `1` (1D trivial),
   * `Cslib.icosahedralRep` / `Cslib.GF4.icosahedralRepSL2` (3D icosahedral representation `ρ₃`,
     reused from `CslibFrontier.Foundations.GroupTheory.IcosahedralRep`),
   * `Cslib.icosahedralConjRep` / `Cslib.GF4.icosahedralConjRepSL2` (3D outer-automorphism twist
     `ρ₃'` conjugating by the odd transposition `Equiv.swap 0 1`, swapping the two `5`-cycle
     classes `5A ↔ 5B`),
   * `Cslib.stdPermRep4` / `Cslib.GF4.stdPermRep4SL2` (4D standard permutation representation `ρ₄`
     on `{v : Fin 5 → ℝ | ∑ i, v i = 0}` in the integer basis `e_j - e_4`),
   * `Cslib.symTracelessRep5` / `Cslib.GF4.symTracelessRep5SL2` (5D symmetric traceless adjoint
     representation `ρ₅` acting by `X ↦ ρ₃(g) X ρ₃(g)ᵀ` in the integer basis
     `E₀₁+E₁₀, E₀₂+E₂₀, E₁₂+E₂₁, E₀₀-E₁₁, E₁₁-E₂₂`).
3. **Complete Wedderburn–Artin expansion (`GF4.exists_wedderburn_expansion_sl2GF4`):**
   Every function `φ : GF4.SL2 → ℝ` decomposes as
   `φ g = c₀ + (C₃ * ρ₃(g)).trace + (C₃' * ρ₃'(g)).trace + (C₄ * ρ₄(g)).trace + (C₅ * ρ₅(g)).trace`.
4. **Class-character formulas:** Exact traces on order-2 (`-1` in `ρ₃`), order-3 (`0` in `ρ₃`),
   and order-5 (`-1` in `ρ₄` across both `5A` and `5B`) elements of `SL₂(𝔽₄)`, together with
   distinctness of `ρ₃` and `ρ₃'` on every order-5 element.

## Main definitions

* `Cslib.icosahedralConjRep`, `Cslib.GF4.icosahedralConjRepSL2`: outer-automorphism conjugate 3D
  icosahedral representation `ρ₃'`.
* `Cslib.stdPermRep4`, `Cslib.GF4.stdPermRep4SL2`: 4D standard permutation representation `ρ₄`.
* `Cslib.symTracelessRep5`, `Cslib.GF4.symTracelessRep5SL2`: 5D traceless symmetric adjoint
  representation `ρ₅`.

## Main results

* `Cslib.schur_matrixCoeff_cross_eq_zero`, `Cslib.schur_matrixCoeff_self`: basis-free real Schur
  orthogonality for finite-group matrix representations.
* `Cslib.icosahedralConjRep_orthogonal`: orthogonality of every matrix in the image of
  `icosahedralConjRep`.
* `Cslib.trace_stdPermRep4`, `Cslib.trace_symTracelessRep5`: explicit character formulas for `ρ₄`
  and `ρ₅`.
* `Cslib.regularChar_a5`: regular-representation character identity
  `1 + 3 χ₃(g) + 3 χ₃'(g) + 4 χ₄(g) + 5 χ₅(g) = if g = 1 then 60 else 0`.
* `Cslib.GF4.trace_icosahedralRepSL2_of_orderOf_eq_two`,
  `Cslib.GF4.trace_icosahedralRepSL2_of_orderOf_eq_three`,
  `Cslib.GF4.trace_stdPermRep4SL2_of_orderOf_eq_five`,
  `Cslib.GF4.trace_icosahedralConjRepSL2_ne_of_orderOf_eq_five`: exact class-character extraction
  identities on `SL₂(𝔽₄)`.
* `Cslib.GF4.exists_wedderburn_expansion_sl2GF4`: complete real Wedderburn–Artin expansion for
  every function `φ : GF4.SL2 → ℝ`.
-/

public section

namespace Cslib

open Equiv Equiv.Perm Matrix Finset

/-! ### Section 1: Basis-free real Schur orthogonality via averaging projections -/

section Schur

variable {G : Type*} [Group G] [Fintype G]

/-- The group-averaging linear operator `T ↦ |G|⁻¹ ∑ g, ρ₁(g) T ρ₂(g⁻¹)` on `d₁ × d₂` real
matrices. -/
private noncomputable def avgMap {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) ℝ)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) ℝ) :
    Matrix (Fin d₁) (Fin d₂) ℝ →ₗ[ℝ] Matrix (Fin d₁) (Fin d₂) ℝ where
  toFun T := (Fintype.card G : ℝ)⁻¹ • ∑ g : G, (ρ₁ g).val * T * (ρ₂ g⁻¹).val
  map_add' S T := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
  map_smul' c T := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum, RingHom.id_apply]
    rw [smul_comm]

private theorem avgMap_equivariant {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) ℝ)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) ℝ)
    (h : G) (T : Matrix (Fin d₁) (Fin d₂) ℝ) :
    (ρ₁ h).val * avgMap ρ₁ ρ₂ T * (ρ₂ h⁻¹).val = avgMap ρ₁ ρ₂ T := by
  simp only [avgMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
  simp only [Equiv.coe_mulLeft, map_mul, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

private theorem avgMap_idem {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) ℝ)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) ℝ) :
    (avgMap ρ₁ ρ₂).comp (avgMap ρ₁ ρ₂) = avgMap ρ₁ ρ₂ :=
  LinearMap.ext fun T => by
    have hcard : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    change (Fintype.card G : ℝ)⁻¹ •
        ∑ g : G, (ρ₁ g).val * avgMap ρ₁ ρ₂ T * (ρ₂ g⁻¹).val = avgMap ρ₁ ρ₂ T
    simp only [avgMap_equivariant, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- Conjugation by an invertible matrix preserves matrix trace. -/
private theorem trace_unit_conj_eq {d : ℕ} (U : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (T : Matrix (Fin d) (Fin d) ℝ) : (U.val * T * U⁻¹.val).trace = T.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mul]

/-- Over `ℝ`, the trace of an idempotent endomorphism equals the dimension of its range. -/
private theorem trace_eq_finrank_range_of_idempotent
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (P : V →ₗ[ℝ] V) (hP : P.comp P = P) :
    LinearMap.trace ℝ V P = (Module.finrank ℝ (LinearMap.range P) : ℝ) :=
  LinearMap.IsProj.trace (p := LinearMap.range P)
    ⟨LinearMap.mem_range_self P, fun _ ⟨w, hw⟩ => hw ▸ LinearMap.congr_fun hP w⟩

private theorem avgMap_single_apply {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) ℝ)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) ℝ)
    (i j : Fin d₁) (k l : Fin d₂) :
    avgMap ρ₁ ρ₂ (Matrix.single j l (1 : ℝ)) i k =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, (ρ₁ g).val i j * (ρ₂ g⁻¹).val l k := by
  simp only [avgMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, Matrix.sum_apply,
    smul_eq_mul]
  refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem l (mem_univ l)
    (fun b _ hb => by rw [Matrix.mul_single_apply_of_ne (1 : ℝ) j l i b hb, zero_mul]),
    Matrix.mul_single_apply_same, mul_one]

private theorem trace_avgMap {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) ℝ)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) ℝ) :
    LinearMap.trace ℝ _ (avgMap ρ₁ ρ₂) =
      (Fintype.card G : ℝ)⁻¹ * ∑ g : G, (ρ₁ g).val.trace * (ρ₂ g⁻¹).val.trace := by
  let b := Matrix.stdBasis ℝ (Fin d₁) (Fin d₂)
  rw [LinearMap.trace_eq_matrix_trace ℝ b (avgMap ρ₁ ρ₂), Matrix.trace]
  have hdiag : ∀ p : Fin d₁ × Fin d₂,
      LinearMap.toMatrix b b (avgMap ρ₁ ρ₂) p p =
        (Fintype.card G : ℝ)⁻¹ * ∑ g : G, (ρ₁ g).val p.1 p.1 * (ρ₂ g⁻¹).val p.2 p.2 :=
    fun ⟨i, j⟩ => by
      have hrepr : b.repr (avgMap ρ₁ ρ₂ (b (i, j))) (i, j) = avgMap ρ₁ ρ₂ (b (i, j)) i j := by
        simp [b, Matrix.stdBasis]
      rw [LinearMap.toMatrix_apply, hrepr, show b (i, j) = Matrix.single i j (1 : ℝ) from
        Matrix.stdBasis_eq_single ℝ i j, avgMap_single_apply]
  simp only [Matrix.diag_apply, hdiag, Fintype.sum_prod_type, Matrix.trace, Finset.sum_mul,
    Finset.mul_sum]
  exact ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm).trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

/-- **Basis-free real Schur cross-orthogonality:** if two real matrix representations `ρ₁, ρ₂` of a
finite group `G` have orthogonal characters `∑ g, trace(ρ₁ g) * trace(ρ₂ g⁻¹) = 0`, then all pairs
of matrix coefficients satisfy `∑ g, (ρ₁ g) i j * (ρ₂ g⁻¹) l k = 0`. -/
theorem schur_matrixCoeff_cross_eq_zero {d₁ d₂ : ℕ}
    (ρ₁ : G →* Matrix.GeneralLinearGroup (Fin d₁) ℝ)
    (ρ₂ : G →* Matrix.GeneralLinearGroup (Fin d₂) ℝ)
    (hchar : ∑ g : G, (ρ₁ g).val.trace * (ρ₂ g⁻¹).val.trace = 0)
    (i : Fin d₁) (j : Fin d₁) (k : Fin d₂) (l : Fin d₂) :
    ∑ g : G, (ρ₁ g).val i j * (ρ₂ g⁻¹).val l k = 0 := by
  have htr : (Module.finrank ℝ (LinearMap.range (avgMap ρ₁ ρ₂)) : ℝ) = 0 := by
    rw [← trace_eq_finrank_range_of_idempotent _ (avgMap_idem ρ₁ ρ₂), trace_avgMap, hchar,
      mul_zero]
  have hbot : LinearMap.range (avgMap ρ₁ ρ₂) = ⊥ :=
    Submodule.finrank_eq_zero.mp (Nat.cast_eq_zero.mp htr)
  have hzero : avgMap ρ₁ ρ₂ (Matrix.single j l (1 : ℝ)) = 0 :=
    (Submodule.mem_bot ℝ).mp (hbot ▸ LinearMap.mem_range_self _ _)
  have hentry := congrFun (congrFun hzero i) k
  rw [avgMap_single_apply, Matrix.zero_apply] at hentry
  exact (mul_eq_zero.mp hentry).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- **Basis-free real Schur self-orthogonality:** if a `d`-dimensional real matrix representation
`ρ` satisfies `∑ g, trace(ρ g) * trace(ρ g⁻¹) = |G|` (real absolutely irreducible), then
`∑ g, (ρ g) i j * (ρ g⁻¹) l k = (|G| / d) * δ_{i, k} * δ_{j, l}`. -/
theorem schur_matrixCoeff_self {d : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin d) ℝ)
    (hchar : ∑ g : G, (ρ g).val.trace * (ρ g⁻¹).val.trace = (Fintype.card G : ℝ))
    (i j k l : Fin d) :
    ∑ g : G, (ρ g).val i j * (ρ g⁻¹).val l k =
      ((Fintype.card G : ℝ) / (d : ℝ)) * (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
  have : Nonempty (Fin d) := ⟨i⟩
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have hfin : Module.finrank ℝ (LinearMap.range (avgMap ρ ρ)) = 1 :=
    Nat.cast_injective (R := ℝ) (by
      rw [← trace_eq_finrank_range_of_idempotent _ (avgMap_idem ρ ρ), trace_avgMap, hchar,
        inv_mul_cancel₀ hcard_ne, Nat.cast_one])
  have hone_avg : avgMap ρ ρ (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    have hmul : ∀ g : G, (ρ g).val * (ρ g⁻¹).val = 1 := fun g => by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    simp only [avgMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_one, hmul, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]
  have hspan : Submodule.span ℝ {(1 : Matrix (Fin d) (Fin d) ℝ)} =
      LinearMap.range (avgMap ρ ρ) :=
    Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr ⟨1, hone_avg⟩)
      (by rw [finrank_span_singleton one_ne_zero, hfin])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ LinearMap.mem_range_self (avgMap ρ ρ) (Matrix.single j l (1 : ℝ)))
  have htr_eq : c * (d : ℝ) = if j = l then 1 else 0 := by
    have htr := congrArg Matrix.trace hc
    simp only [avgMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_smul, Matrix.trace_sum,
      Matrix.trace_one, Fintype.card_fin, smul_eq_mul, map_inv, trace_unit_conj_eq,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcard_ne, one_mul] at htr
    rw [htr]
    split_ifs with h <;> simp [h, Matrix.trace_single_eq_same, Matrix.trace_single_eq_of_ne]
  have hentry := congrFun (congrFun hc i) k
  rw [avgMap_single_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    (eq_div_iff hd_ne).mpr htr_eq, eq_inv_mul_iff_mul_eq₀ hcard_ne] at hentry
  rw [← hentry]
  ring

end Schur

/-! ### Section 2: `SO(3, ℝ)` Cayley–Hamilton and finite-order trace identities -/

private theorem so3_adjugate_eq_transpose {M : Matrix (Fin 3) (Fin 3) ℝ}
    (horth : Mᵀ * M = 1) (hdet : M.det = 1) : M.adjugate = Mᵀ := by
  rw [← Matrix.one_mul M.adjugate, ← horth, Matrix.mul_assoc, Matrix.mul_adjugate, hdet,
    one_smul, Matrix.mul_one]

private theorem so3_trace_sq {M : Matrix (Fin 3) (Fin 3) ℝ}
    (horth : Mᵀ * M = 1) (hdet : M.det = 1) :
    (M * M).trace = M.trace ^ 2 - 2 * M.trace := by
  have h1 : 2 * M.adjugate.trace = M.trace ^ 2 - (M * M).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.adjugate_fin_three, Matrix.of_apply,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  rw [so3_adjugate_eq_transpose horth hdet, Matrix.trace_transpose] at h1
  linarith

private theorem so3_cayley_hamilton {M : Matrix (Fin 3) (Fin 3) ℝ}
    (horth : Mᵀ * M = 1) (hdet : M.det = 1) :
    M * M * M - M.trace • (M * M) + M.trace • M - 1 = 0 := by
  have h : M * M * M - M.trace • (M * M) + M.adjugate.trace • M - M.det • 1 = 0 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.one_apply, Matrix.zero_apply, Matrix.trace, Matrix.diag_apply,
        Matrix.adjugate_fin_three, Matrix.det_fin_three, Matrix.of_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        ↓reduceIte, Fin.reduceEq] <;>
      ring
  rwa [so3_adjugate_eq_transpose horth hdet, Matrix.trace_transpose, hdet, one_smul] at h

/-! ### Section 3: The five real irreducible representations of `A₅` and `SL₂(𝔽₄)` -/

private def a5SwapAut : alternatingGroup (Fin 5) →* alternatingGroup (Fin 5) where
  toFun g :=
    ⟨Equiv.swap (0 : Fin 5) 1 * g.val * (Equiv.swap (0 : Fin 5) 1)⁻¹, by
      rw [Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
        Perm.mem_alternatingGroup.mp g.property, mul_one, mul_inv_cancel]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by
    dsimp only [Subgroup.coe_mul]
    group)

/-- **Outer-automorphism conjugate 3D icosahedral representation `ρ₃'` of `A₅`**, obtained by
conjugating `g ∈ alternatingGroup (Fin 5)` by the odd transposition `Equiv.swap 0 1` before
applying `Cslib.icosahedralRep`. This swaps the two `5`-cycle conjugacy classes `5A ↔ 5B`. -/
noncomputable def icosahedralConjRep :
    alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  icosahedralRep.comp a5SwapAut

/-- Explicit defining equation for `icosahedralConjRep` via conjugation by `Equiv.swap 0 1`. -/
theorem icosahedralConjRep_val_eq (g : alternatingGroup (Fin 5))
    (h : Equiv.swap (0 : Fin 5) 1 * g.val * (Equiv.swap (0 : Fin 5) 1)⁻¹ ∈
      alternatingGroup (Fin 5)) :
    (icosahedralConjRep g).val =
      (icosahedralRep ⟨Equiv.swap 0 1 * g.val * (Equiv.swap 0 1)⁻¹, h⟩).val := by rfl

/-- Every matrix in the image of `icosahedralConjRep` is orthogonal (`Mᵀ * M = 1`). -/
theorem icosahedralConjRep_orthogonal (g : alternatingGroup (Fin 5)) :
    (icosahedralConjRep g).valᵀ * (icosahedralConjRep g).val = 1 :=
  icosahedralRep_orthogonal (a5SwapAut g)

/-- Defining equation of `icosahedralConjRep`: conjugation of `g ∈ A₅` by `Equiv.swap 0 1`
followed by `icosahedralRep`. -/
theorem icosahedralConjRep_apply (g : alternatingGroup (Fin 5)) :
    icosahedralConjRep g =
      icosahedralRep
        ⟨Equiv.swap (0 : Fin 5) 1 * g.val * (Equiv.swap (0 : Fin 5) 1)⁻¹, by
          rw [Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
            Perm.mem_alternatingGroup.mp g.property, mul_one, mul_inv_cancel]⟩ := by
  rfl

private theorem stdPermMat4_one :
    (Matrix.of fun (i j : Fin 4) =>
      (if (1 : Perm (Fin 5)) j.castSucc = i.castSucc then (1 : ℝ) else 0) -
        (if (1 : Perm (Fin 5)) 4 = i.castSucc then 1 else 0)) = 1 := by
  refine Matrix.ext fun i j => ?_
  have h4 : (4 : Fin 5) ≠ i.castSucc := (Fin.castSucc_lt_last i).ne'
  simp only [Matrix.of_apply, Perm.coe_one, id_eq, Matrix.one_apply, Fin.castSucc_inj,
    eq_comm (a := j), h4, ↓reduceIte, sub_zero]

private theorem stdPermMat4_mul (π σ : Perm (Fin 5)) :
    (Matrix.of fun (i j : Fin 4) =>
      (if (π * σ) j.castSucc = i.castSucc then (1 : ℝ) else 0) -
        (if (π * σ) 4 = i.castSucc then 1 else 0)) =
    (Matrix.of fun (i k : Fin 4) =>
      (if π k.castSucc = i.castSucc then (1 : ℝ) else 0) -
        (if π 4 = i.castSucc then 1 else 0)) *
    (Matrix.of fun (k j : Fin 4) =>
      (if σ j.castSucc = k.castSucc then (1 : ℝ) else 0) -
        (if σ 4 = k.castSucc then 1 else 0)) := by
  have hsum_delta : ∀ (i : Fin 4) (a : Fin 5),
      (∑ k : Fin 4,
        ((if π k.castSucc = i.castSucc then (1 : ℝ) else 0) -
          (if π 4 = i.castSucc then 1 else 0)) *
        (if a = k.castSucc then 1 else 0)) =
      (if π a = i.castSucc then (1 : ℝ) else 0) - (if π 4 = i.castSucc then 1 else 0) := by
    intro i a
    have h5 := Fin.sum_univ_castSucc (n := 4) fun x : Fin 5 =>
      ((if π x = i.castSucc then (1 : ℝ) else 0) - (if π 4 = i.castSucc then 1 else 0)) *
        (if a = x then 1 else 0)
    rw [show Fin.last 4 = 4 from rfl, sub_self, zero_mul, add_zero] at h5
    rw [← h5]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.of_apply, Matrix.mul_apply, mul_sub, Finset.sum_sub_distrib, hsum_delta,
    Perm.mul_apply, sub_sub_sub_cancel_right]
  rfl

/-- **4D standard permutation representation `ρ₄` of `A₅`** on `{v : Fin 5 → ℝ | ∑ i, v i = 0}` in
the pure-integer basis `b_j = e_j - e_4` (`j : Fin 4`). -/
def stdPermRep4 :
    alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin 4) ℝ where
  toFun g :=
    { val := Matrix.of fun i j =>
        (if g.val j.castSucc = i.castSucc then (1 : ℝ) else 0) -
          (if g.val 4 = i.castSucc then 1 else 0)
      inv := Matrix.of fun i j =>
        (if g.val⁻¹ j.castSucc = i.castSucc then (1 : ℝ) else 0) -
          (if g.val⁻¹ 4 = i.castSucc then 1 else 0)
      val_inv := by rw [← stdPermMat4_mul, mul_inv_cancel, stdPermMat4_one]
      inv_val := by rw [← stdPermMat4_mul, inv_mul_cancel, stdPermMat4_one] }
  map_one' := Units.ext stdPermMat4_one
  map_mul' a b := Units.ext (stdPermMat4_mul a.val b.val)

/-- Explicit entry formula for `stdPermRep4` in the basis `b_j = e_j - e_4`. -/
theorem stdPermRep4_val_apply (g : alternatingGroup (Fin 5)) (i j : Fin 4) :
    (stdPermRep4 g).val i j =
      (if g.val j.castSucc = i.castSucc then (1 : ℝ) else 0) -
        (if g.val 4 = i.castSucc then 1 else 0) := by rfl

/-- Explicit character formula for `stdPermRep4`: `trace(ρ₄ g) = #{i : Fin 5 | g i = i} - 1`. -/
theorem trace_stdPermRep4 (g : alternatingGroup (Fin 5)) :
    (stdPermRep4 g).val.trace =
      ((Finset.univ.filter fun i : Fin 5 => g.val i = i).card : ℝ) - 1 := by
  have hfix : ((Finset.univ.filter fun i : Fin 5 => g.val i = i).card : ℝ) =
      (∑ i : Fin 4, if g.val i.castSucc = i.castSucc then (1 : ℝ) else 0) +
        (if g.val 4 = 4 then 1 else 0) := by
    rw [← Finset.sum_boole, Fin.sum_univ_castSucc]
    rfl
  have h4 : (1 : ℝ) = (∑ i : Fin 4, if g.val 4 = i.castSucc then (1 : ℝ) else 0) +
      (if g.val 4 = 4 then 1 else 0) := by
    have h5 := Fin.sum_univ_castSucc (n := 4) fun i : Fin 5 => if g.val 4 = i then (1 : ℝ) else 0
    rw [show Fin.last 4 = 4 from rfl] at h5
    simpa only [Finset.sum_ite_eq, mem_univ, ↓reduceIte] using h5
  exact (Finset.sum_sub_distrib _ _).trans
    ((congrArg₂ (· - ·) hfix h4).trans (add_sub_add_right_eq_sub _ _ _)).symm

/-- Pure-integer basis `{E₀₁+E₁₀, E₀₂+E₂₀, E₁₂+E₂₁, E₀₀-E₁₁, E₁₁-E₂₂}` of traceless symmetric
`3 × 3` real matrices. -/
@[expose] def symBasis5 : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ
  | ⟨0, _⟩ => !![0, 1, 0; 1, 0, 0; 0, 0, 0]
  | ⟨1, _⟩ => !![0, 0, 1; 0, 0, 0; 1, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 0; 0, 0, 1; 0, 1, 0]
  | ⟨3, _⟩ => !![1, 0, 0; 0, -1, 0; 0, 0, 0]
  | ⟨4, _⟩ => !![0, 0, 0; 0, 1, 0; 0, 0, -1]

/-- Coordinate extraction functional on traceless symmetric `3 × 3` matrices relative to
`symBasis5`. -/
@[expose] def symCoord5 (Y : Matrix (Fin 3) (Fin 3) ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => Y 0 1
  | ⟨1, _⟩ => Y 0 2
  | ⟨2, _⟩ => Y 1 2
  | ⟨3, _⟩ => Y 0 0
  | ⟨4, _⟩ => -Y 2 2

private theorem symTracelessMat5_one :
    (Matrix.of fun i j : Fin 5 =>
      symCoord5 ((1 : Matrix (Fin 3) (Fin 3) ℝ) * symBasis5 j * 1ᵀ) i) = 1 := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [symCoord5, symBasis5]

private theorem symTracelessMat5_mul {Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ₂ : Q₂ᵀ * Q₂ = 1) :
    (Matrix.of fun i j : Fin 5 => symCoord5 ((Q₁ * Q₂) * symBasis5 j * (Q₁ * Q₂)ᵀ) i) =
    (Matrix.of fun i k : Fin 5 => symCoord5 (Q₁ * symBasis5 k * Q₁ᵀ) i) *
    (Matrix.of fun k j : Fin 5 => symCoord5 (Q₂ * symBasis5 j * Q₂ᵀ) k) := by
  have hsymB : ∀ j : Fin 5, (symBasis5 j)ᵀ = symBasis5 j := fun j => Matrix.ext fun r s => by
    fin_cases j <;> fin_cases r <;> fin_cases s <;> simp [symBasis5]
  have htrB : ∀ j : Fin 5, (symBasis5 j).trace = 0 := fun j => by
    fin_cases j <;> simp [symBasis5, Matrix.trace, Fin.sum_univ_three]
  have hsum : ∀ (f : Fin 5 → Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 5),
      symCoord5 (∑ k : Fin 5, f k) i = ∑ k : Fin 5, symCoord5 (f k) i := fun f i => by
    fin_cases i <;> simp [symCoord5, Matrix.sum_apply]
  have hsmul : ∀ (c : ℝ) (Y : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 5),
      symCoord5 (c • Y) i = c * symCoord5 Y i := fun c Y i => by
    fin_cases i <;> simp [symCoord5, Matrix.smul_apply]
  refine Matrix.ext fun i j => ?_
  set Y := Q₂ * symBasis5 j * Q₂ᵀ
  have hY_sym : ∀ a b, Y b a = Y a b := fun a b =>
    congrFun (congrFun (by
      simp only [Y, Matrix.transpose_mul, Matrix.transpose_transpose, hsymB, Matrix.mul_assoc] :
      Yᵀ = Y) a) b
  have hY_tr : Y 0 0 + Y 1 1 + Y 2 2 = 0 := by
    have htr : Y.trace = 0 := by
      simp only [Y]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQ₂, Matrix.one_mul, htrB]
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three] using htr
  have hY_repr : Y = ∑ k : Fin 5, symCoord5 Y k • symBasis5 k := Matrix.ext fun r s => by
    fin_cases r <;> fin_cases s <;>
      simp only [Matrix.sum_apply, Matrix.smul_apply, Fin.sum_univ_five, symCoord5, symBasis5,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Fin.isValue] <;>
      linarith [hY_tr, hY_sym 0 1, hY_sym 0 2, hY_sym 1 2]
  have hconj : (Q₁ * Q₂) * symBasis5 j * (Q₁ * Q₂)ᵀ =
      ∑ k : Fin 5, symCoord5 Y k • (Q₁ * symBasis5 k * Q₁ᵀ) := by
    have hY_eq : (Q₁ * Q₂) * symBasis5 j * (Q₁ * Q₂)ᵀ = Q₁ * Y * Q₁ᵀ := by
      simp only [Y, Matrix.transpose_mul, Matrix.mul_assoc]
    conv_lhs => rw [hY_eq, hY_repr]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.of_apply, Matrix.mul_apply, hconj, hsum, hsmul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-- **5D symmetric traceless adjoint representation `ρ₅` of `A₅`**, given by the conjugation action
`X ↦ ρ₃(g) X ρ₃(g)ᵀ` on traceless symmetric `3 × 3` matrices in the integer basis
`E₀₁+E₁₀, E₀₂+E₂₀, E₁₂+E₂₁, E₀₀-E₁₁, E₁₁-E₂₂`. -/
noncomputable def symTracelessRep5 :
    alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin 5) ℝ where
  toFun g :=
    { val := Matrix.of fun i j =>
        symCoord5 ((icosahedralRep g).val * symBasis5 j * (icosahedralRep g).valᵀ) i
      inv := Matrix.of fun i j =>
        symCoord5 ((icosahedralRep g⁻¹).val * symBasis5 j * (icosahedralRep g⁻¹).valᵀ) i
      val_inv := by
        rw [← symTracelessMat5_mul (icosahedralRep_orthogonal g⁻¹),
          ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, mul_inv_cancel, map_one,
          Matrix.SpecialLinearGroup.coe_one]
        exact symTracelessMat5_one
      inv_val := by
        rw [← symTracelessMat5_mul (icosahedralRep_orthogonal g),
          ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, inv_mul_cancel, map_one,
          Matrix.SpecialLinearGroup.coe_one]
        exact symTracelessMat5_one }
  map_one' := Units.ext (by
    dsimp only [Units.val_one]
    rw [map_one, Matrix.SpecialLinearGroup.coe_one]
    exact symTracelessMat5_one)
  map_mul' a b := Units.ext (by
    dsimp only [Units.val_mul]
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul]
    exact symTracelessMat5_mul (icosahedralRep_orthogonal b))

/-- Explicit entry formula for `symTracelessRep5`. -/
theorem symTracelessRep5_val_apply (g : alternatingGroup (Fin 5)) (i j : Fin 5) :
    (symTracelessRep5 g).val i j =
      symCoord5 ((icosahedralRep g).val * symBasis5 j * (icosahedralRep g).valᵀ) i := by rfl

/-- Explicit character formula for `symTracelessRep5`:
`trace(ρ₅ g) = (trace(ρ₃ g)² + trace(ρ₃ (g²))) / 2 - 1`. -/
theorem trace_symTracelessRep5 (g : alternatingGroup (Fin 5)) :
    (symTracelessRep5 g).val.trace =
      ((icosahedralRep g).val.trace ^ 2 + (icosahedralRep (g ^ 2)).val.trace) / 2 - 1 := by
  rw [map_pow, Matrix.SpecialLinearGroup.coe_pow, sq (icosahedralRep g).val]
  set Q := (icosahedralRep g).val
  have horth11 : (Qᵀ * Q) 1 1 = 1 := by
    rw [icosahedralRep_orthogonal g, Matrix.one_apply_eq]
  change (∑ i : Fin 5, symCoord5 (Q * symBasis5 i * Qᵀ) i) = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at horth11
  simp only [Fin.sum_univ_five, symCoord5, symBasis5, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.isValue]
  linarith

namespace GF4

/-- Outer-automorphism conjugate 3D icosahedral representation `ρ₃'` on `SL₂(𝔽₄)`. -/
@[expose] noncomputable def icosahedralConjRepSL2 :
    GF4.SL2 →* Matrix.SpecialLinearGroup (Fin 3) ℝ :=
  icosahedralConjRep.comp sl2GF4EquivAlternatingGroup.toMonoidHom

/-- 4D standard permutation representation `ρ₄` on `SL₂(𝔽₄)`. -/
@[expose] noncomputable def stdPermRep4SL2 :
    GF4.SL2 →* Matrix.GeneralLinearGroup (Fin 4) ℝ :=
  stdPermRep4.comp sl2GF4EquivAlternatingGroup.toMonoidHom

/-- 5D symmetric traceless adjoint representation `ρ₅` on `SL₂(𝔽₄)`. -/
@[expose] noncomputable def symTracelessRep5SL2 :
    GF4.SL2 →* Matrix.GeneralLinearGroup (Fin 5) ℝ :=
  symTracelessRep5.comp sl2GF4EquivAlternatingGroup.toMonoidHom

end GF4

/-! ### Section 4: Explicit 5-class partition of `A₅` and character table -/

private def a5P2 : Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 2 3
private def a5P3 : Perm (Fin 5) := Equiv.swap 1 4 * Equiv.swap 4 2
private def a5P5 : Perm (Fin 5) := Equiv.addRight (1 : Fin 5)

private def a5Pv : Fin 4 → Perm (Fin 5)
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => a5P2
  | ⟨2, _⟩ => a5P3 * a5P2 * a5P3 ^ 2
  | ⟨3, _⟩ => a5P3 ^ 2 * a5P2 * a5P3

private theorem a5P2_mem : a5P2 ∈ alternatingGroup (Fin 5) :=
  Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 4, by decide, rfl⟩ ⟨2, 3, by decide, rfl⟩

private theorem a5P3_mem : a5P3 ∈ alternatingGroup (Fin 5) :=
  Perm.mul_mem_alternatingGroup_of_isSwap ⟨1, 4, by decide, rfl⟩ ⟨4, 2, by decide, rfl⟩

private theorem a5P5_mem : a5P5 ∈ alternatingGroup (Fin 5) :=
  Perm.mem_alternatingGroup.mpr (by decide)

private def a5C5 : alternatingGroup (Fin 5) := ⟨a5P5, a5P5_mem⟩

private theorem a5C5_pow_five : a5C5 ^ 5 = 1 :=
  Subtype.ext (Perm.ext fun x => by fin_cases x <;> decide)

private theorem a5C5_ne_one : a5C5 ≠ 1 := fun h =>
  absurd (congrFun (congrArg (fun g : alternatingGroup (Fin 5) => (g.val : Fin 5 → Fin 5)) h) 0)
    (by decide)

private theorem card_A5_eq_60 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  rw [card_alternatingGroup, Fintype.card_fin]
  rfl

private def a5ParamFun : Fin 5 × Fin 4 × Fin 3 → Perm (Fin 5)
  | (j, i, c) => a5P5 ^ j.val * (a5Pv i * a5P3 ^ c.val)

private theorem a5ParamFun_mem (p : Fin 5 × Fin 4 × Fin 3) :
    a5ParamFun p ∈ alternatingGroup (Fin 5) := by
  rcases p with ⟨j, i, c⟩
  refine mul_mem (pow_mem a5P5_mem j.val) (mul_mem ?_ (pow_mem a5P3_mem c.val))
  fin_cases i
  · exact one_mem _
  · exact a5P2_mem
  · exact mul_mem (mul_mem a5P3_mem a5P2_mem) (pow_mem a5P3_mem 2)
  · exact mul_mem (mul_mem (pow_mem a5P3_mem 2) a5P2_mem) a5P3_mem

private noncomputable def a5Equiv : Fin 5 × Fin 4 × Fin 3 ≃ alternatingGroup (Fin 5) :=
  Equiv.ofBijective (fun p => ⟨a5ParamFun p, a5ParamFun_mem p⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨by
        rintro ⟨j₁, i₁, c₁⟩ ⟨j₂, i₂, c₂⟩ h
        have hv : ∀ x : Fin 5, a5ParamFun (j₁, i₁, c₁) x = a5ParamFun (j₂, i₂, c₂) x := fun x =>
          congrFun (congrArg (fun g : alternatingGroup (Fin 5) => (g.val : Fin 5 → Fin 5)) h) x
        have hinj : ∀ (a₁ a₂ : Fin 5) (b₁ b₂ : Fin 4) (d₁ d₂ : Fin 3),
            (∀ x : Fin 5, a5ParamFun (a₁, b₁, d₁) x = a5ParamFun (a₂, b₂, d₂) x) →
            a₁ = a₂ ∧ b₁ = b₂ ∧ d₁ = d₂ := by decide
        obtain ⟨rfl, rfl, rfl⟩ := hinj j₁ j₂ i₁ i₂ c₁ c₂ hv
        rfl,
      by
        rw [card_A5_eq_60]
        decide⟩)

/-- Helper: conjugation in `A₅` preserves traces of any `SL(3, ℝ)` representation. -/
private theorem trace_sl3_conj_eq
    (ρ : alternatingGroup (Fin 5) →* Matrix.SpecialLinearGroup (Fin 3) ℝ)
    (h g : alternatingGroup (Fin 5)) :
    (ρ (h * g * h⁻¹)).val.trace = (ρ g).val.trace := by
  rw [map_mul, map_mul, map_inv]
  exact trace_unit_conj_eq (Matrix.SpecialLinearGroup.toGL (ρ h)) (ρ g).val

/-- Direct `Fin 5 → Fin 5` action matching `a5ParamFun` without `Equiv.Perm` closure chains. -/
private def a5Act : Fin 5 × Fin 4 × Fin 3 → Fin 5 → Fin 5
  | (j, i, c), x =>
    let x1 : Fin 5 := match c, x with
      | ⟨0, _⟩, y => y
      | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 4 | ⟨1, _⟩, ⟨2, _⟩ => 1
      | ⟨1, _⟩, ⟨3, _⟩ => 3 | ⟨1, _⟩, ⟨4, _⟩ => 2
      | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 2 | ⟨2, _⟩, ⟨2, _⟩ => 4
      | ⟨2, _⟩, ⟨3, _⟩ => 3 | ⟨2, _⟩, ⟨4, _⟩ => 1
    let x2 : Fin 5 := match i, x1 with
      | ⟨0, _⟩, y => y
      | ⟨1, _⟩, ⟨0, _⟩ => 0 | ⟨1, _⟩, ⟨1, _⟩ => 4 | ⟨1, _⟩, ⟨2, _⟩ => 3
      | ⟨1, _⟩, ⟨3, _⟩ => 2 | ⟨1, _⟩, ⟨4, _⟩ => 1
      | ⟨2, _⟩, ⟨0, _⟩ => 0 | ⟨2, _⟩, ⟨1, _⟩ => 3 | ⟨2, _⟩, ⟨2, _⟩ => 4
      | ⟨2, _⟩, ⟨3, _⟩ => 1 | ⟨2, _⟩, ⟨4, _⟩ => 2
      | ⟨3, _⟩, ⟨0, _⟩ => 0 | ⟨3, _⟩, ⟨1, _⟩ => 2 | ⟨3, _⟩, ⟨2, _⟩ => 1
      | ⟨3, _⟩, ⟨3, _⟩ => 4 | ⟨3, _⟩, ⟨4, _⟩ => 3
    x2 + j

private theorem a5ParamFun_eq_a5Act (p : Fin 5 × Fin 4 × Fin 3) (x : Fin 5) :
    a5ParamFun p x = a5Act p x := by
  rcases p with ⟨j, i, c⟩
  have h5 : ∀ (k y : Fin 5), (a5P5 ^ k.val) y = y + k := fun k y => by
    fin_cases k <;> fin_cases y <;> decide
  have hc : ∀ (d : Fin 3) (y : Fin 5), (a5P3 ^ d.val) y = a5Act (0, 0, d) y := fun d y => by
    fin_cases d <;> fin_cases y <;> decide
  have hi : ∀ (b : Fin 4) (y : Fin 5), a5Pv b y = a5Act (0, b, 0) y := fun b y => by
    fin_cases b <;> fin_cases y <;> decide
  change (a5P5 ^ j.val) (a5Pv i ((a5P3 ^ c.val) x)) = a5Act (j, i, c) x
  rw [h5, hi, hc]
  simp only [a5Act, add_zero]

/-- Fast computable 5-class label on `Fin 5 × Fin 4 × Fin 3`:
`0` = identity (1), `1` = order-2 (15), `2` = order-3 (20), `3` = `5A` (12), `4` = `5B` (12). -/
private def a5Label (p : Fin 5 × Fin 4 × Fin 3) : Fin 5 :=
  let f := a5Act p
  if ∀ x : Fin 5, f x = x then 0
  else if ∀ x : Fin 5, f (f x) = x then 1
  else if ∀ x : Fin 5, f (f (f x)) = x then 2
  else
    let y1 := f 0
    let y2 := f y1
    let y3 := f y2
    let y4 := f y3
    if xor (xor (xor (xor (xor (decide (y2 < y1)) (decide (y3 < y1))) (decide (y4 < y1)))
        (decide (y3 < y2))) (decide (y4 < y2))) (decide (y4 < y3)) then 4 else 3

private def a5SwapClass : Fin 5 → Fin 5
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 3
  | c => c

private def a5SqClass : Fin 5 → Fin 5
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 4
  | ⟨4, _⟩ => 3

private theorem a5Label_cards :
    (Finset.univ.filter fun p => a5Label p = 0).card = 1 ∧
    (Finset.univ.filter fun p => a5Label p = 1).card = 15 ∧
    (Finset.univ.filter fun p => a5Label p = 2).card = 20 ∧
    (Finset.univ.filter fun p => a5Label p = 3).card = 12 ∧
    (Finset.univ.filter fun p => a5Label p = 4).card = 12 := by
  decide

private theorem a5Act_class_props (p : Fin 5 × Fin 4 × Fin 3) :
    let f := a5Act p
    (a5Label p = 0 → ∀ x : Fin 5, f x = x) ∧
    (a5Label p = 1 → (∃ x : Fin 5, f x ≠ x) ∧ (∀ x : Fin 5, f (f x) = x) ∧
      (Finset.univ.filter fun i : Fin 5 => f i = i).card = 1) ∧
    (a5Label p = 2 → (∃ x : Fin 5, f x ≠ x) ∧ (∀ x : Fin 5, f (f (f x)) = x) ∧
      (Finset.univ.filter fun i : Fin 5 => f i = i).card = 2) ∧
    (a5Label p = 3 → (∃ q : Fin 5 × Fin 4 × Fin 3, ∀ x : Fin 5, a5Act q (x + 1) = f (a5Act q x)) ∧
      (Finset.univ.filter fun i : Fin 5 => f i = i).card = 0) ∧
    (a5Label p = 4 → (∃ q : Fin 5 × Fin 4 × Fin 3, ∀ x : Fin 5, a5Act q (x + 2) = f (a5Act q x)) ∧
      (Finset.univ.filter fun i : Fin 5 => f i = i).card = 0) := by
  revert p
  decide

private theorem a5Label_ops (p q : Fin 5 × Fin 4 × Fin 3) :
    let sw : Fin 5 → Fin 5 := fun x => if x = 0 then 1 else if x = 1 then 0 else x
    ((∀ x : Fin 5, a5Act q (a5Act p x) = x) → a5Label q = a5Label p) ∧
    ((∀ x : Fin 5, a5Act q x = sw (a5Act p (sw x))) →
      a5Label q = a5SwapClass (a5Label p)) ∧
    ((∀ x : Fin 5, a5Act q x = a5Act p (a5Act p x)) →
      a5Label q = a5SqClass (a5Label p)) := by
  rcases p with ⟨j₁, i₁, c₁⟩
  rcases q with ⟨j₂, i₂, c₂⟩
  revert j₁ i₁ c₁ j₂ i₂ c₂
  decide

/-- Every nontrivial element `g ∈ A₅` of order dividing `5` satisfies the golden-ratio trace
identities `tr(ρ₃ g)² - tr(ρ₃ g) - 1 = 0` and `tr(ρ₃ (g²)) = 1 - tr(ρ₃ g)`. -/
theorem trace_icosahedralRep_of_five_cycle {g : alternatingGroup (Fin 5)}
    (hg : g ≠ 1) (hfive : g ^ 5 = 1) :
    (icosahedralRep g).val.trace ^ 2 - (icosahedralRep g).val.trace - 1 = 0 ∧
      (icosahedralRep (g ^ 2)).val.trace = 1 - (icosahedralRep g).val.trace := by
  set M := (icosahedralRep g).val
  have horth : Mᵀ * M = 1 := icosahedralRep_orthogonal g
  have hdet : M.det = 1 := (icosahedralRep g).property
  have hne : M ≠ 1 := fun h =>
    hg (icosahedralRep_injective ((Subtype.ext h).trans (map_one icosahedralRep).symm))
  have h5 : M ^ 5 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_pow, ← map_pow, hfive, map_one,
      Matrix.SpecialLinearGroup.coe_one]
  have hsq1 : (M * M).trace = M.trace ^ 2 - 2 * M.trace := so3_trace_sq horth hdet
  have hpow4 : (M * M) * (M * M) = Mᵀ := by
    rw [← Matrix.mul_one ((M * M) * (M * M)), ← mul_eq_one_comm.mp horth, ← Matrix.mul_assoc,
      show (M * M) * (M * M) * M = 1 by
        simpa only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc] using h5,
      Matrix.one_mul]
  have hsq2 : M.trace = (M * M).trace ^ 2 - 2 * (M * M).trace := by
    have horth2 : (M * M)ᵀ * (M * M) = 1 := by
      rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ M, horth, Matrix.one_mul,
        horth]
    simpa only [hpow4, Matrix.trace_transpose] using
      so3_trace_sq horth2 (by rw [Matrix.det_mul, hdet, mul_one])
  have hfac : M.trace * (M.trace - 3) * (M.trace ^ 2 - M.trace - 1) = 0 := by
    rw [hsq1] at hsq2
    linarith [show M.trace * (M.trace - 3) * (M.trace ^ 2 - M.trace - 1) =
      (M.trace ^ 2 - 2 * M.trace) ^ 2 - 2 * (M.trace ^ 2 - 2 * M.trace) - M.trace by ring]
  have hne3 : M.trace ≠ 3 := fun htr => hne <| Matrix.ext fun i j => by
    have hsum : ∑ a : Fin 3, ∑ b : Fin 3, (M a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b) ^ 2 = 0 := by
      have hdiag : (Mᵀ * M).trace = 3 := by
        rw [horth, Matrix.trace_one, Fintype.card_fin]
        norm_num
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three] at hdiag htr
      simp only [Fin.sum_univ_three, Matrix.one_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hsum i (mem_univ i)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (mem_univ j)))
  have hne0 : M.trace ≠ 0 := fun ht0 => hne <| by
    have hch := so3_cayley_hamilton horth hdet
    rw [ht0, zero_smul, zero_smul, sub_zero, add_zero] at hch
    have hcube : M ^ 3 = 1 := by
      simpa only [pow_succ, pow_zero, one_mul] using sub_eq_zero.mp hch
    conv_lhs => rw [← one_mul M, ← h5, ← pow_succ, show 5 + 1 = 3 * 2 from rfl, pow_mul, hcube,
      one_pow]
  have hquad : M.trace ^ 2 - M.trace - 1 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hne0 (sub_ne_zero.mpr hne3))
  rw [map_pow, Matrix.SpecialLinearGroup.coe_pow, sq (icosahedralRep g).val]
  exact ⟨hquad, by linarith⟩

private theorem a5C5_trace_props :
    (icosahedralRep a5C5).val.trace ^ 2 - (icosahedralRep a5C5).val.trace - 1 = 0 ∧
      (icosahedralRep (a5C5 ^ 2)).val.trace = 1 - (icosahedralRep a5C5).val.trace :=
  trace_icosahedralRep_of_five_cycle a5C5_ne_one a5C5_pow_five

/-- Every nontrivial element `g ∈ A₅` with `g ^ 3 = 1` has trace `0` under `icosahedralRep`. -/
theorem trace_icosahedralRep_of_cube {g : alternatingGroup (Fin 5)}
    (hg : g ≠ 1) (hcube : g ^ 3 = 1) : (icosahedralRep g).val.trace = 0 := by
  set M := (icosahedralRep g).val
  have horth : Mᵀ * M = 1 := icosahedralRep_orthogonal g
  have hne : M ≠ 1 := fun h =>
    hg (icosahedralRep_injective ((Subtype.ext h).trans (map_one icosahedralRep).symm))
  have hm : M * M * M = 1 := by
    have h3 : M ^ 3 = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_pow, ← map_pow, hcube, map_one,
        Matrix.SpecialLinearGroup.coe_one]
    simpa only [pow_succ, pow_zero, one_mul] using h3
  have hch := so3_cayley_hamilton horth (icosahedralRep g).property
  rw [hm] at hch
  have hsmul : M.trace • (M - M * M) = 0 := by
    rw [smul_sub]
    calc M.trace • M - M.trace • (M * M)
        = 1 - M.trace • (M * M) + M.trace • M - 1 := by abel
      _ = 0 := hch
  refine (smul_eq_zero.mp hsmul).resolve_right fun hdiff => hne ?_
  have hMM : M = M * M := sub_eq_zero.mp hdiff
  rw [← Matrix.one_mul M, ← horth, Matrix.mul_assoc, ← hMM, horth]

/-- Trivial 1D real representation of `A₅`. -/
private def trivRep1 : alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin 1) ℝ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm

/-- 5-class label on `A₅` pulled back from `a5Label`:
`0` = identity (1), `1` = order-2 (15), `2` = order-3 (20), `3` = `5A` (12), `4` = `5B` (12). -/
private noncomputable def a5Class (g : alternatingGroup (Fin 5)) : Fin 5 :=
  a5Label (a5Equiv.symm g)

/-- Values of the 5 irreducible characters on each conjugacy class `0..4` of `A₅`. -/
private def classVals (t : ℝ) : Fin 5 → Fin 5 → ℝ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 3
  | ⟨1, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨3, _⟩ => t
  | ⟨1, _⟩, ⟨4, _⟩ => 1 - t
  | ⟨2, _⟩, ⟨0, _⟩ => 3
  | ⟨2, _⟩, ⟨1, _⟩ => -1
  | ⟨2, _⟩, ⟨2, _⟩ => 0
  | ⟨2, _⟩, ⟨3, _⟩ => 1 - t
  | ⟨2, _⟩, ⟨4, _⟩ => t
  | ⟨3, _⟩, ⟨0, _⟩ => 4
  | ⟨3, _⟩, ⟨1, _⟩ => 0
  | ⟨3, _⟩, ⟨2, _⟩ => 1
  | ⟨3, _⟩, ⟨3, _⟩ => -1
  | ⟨3, _⟩, ⟨4, _⟩ => -1
  | ⟨4, _⟩, ⟨0, _⟩ => 5
  | ⟨4, _⟩, ⟨1, _⟩ => 1
  | ⟨4, _⟩, ⟨2, _⟩ => -1
  | ⟨4, _⟩, ⟨3, _⟩ => 0
  | ⟨4, _⟩, ⟨4, _⟩ => 0

private theorem a5Class_props (g : alternatingGroup (Fin 5)) :
    (a5Class g = 0 → g = 1) ∧
    (a5Class g = 1 → g ≠ 1 ∧ g * g = 1 ∧
      (Finset.univ.filter fun i : Fin 5 => g.val i = i).card = 1) ∧
    (a5Class g = 2 → g ≠ 1 ∧ g ^ 3 = 1 ∧
      (Finset.univ.filter fun i : Fin 5 => g.val i = i).card = 2) ∧
    (a5Class g = 3 → (∃ h : alternatingGroup (Fin 5), h * a5C5 * h⁻¹ = g) ∧
      (Finset.univ.filter fun i : Fin 5 => g.val i = i).card = 0) ∧
    (a5Class g = 4 → (∃ h : alternatingGroup (Fin 5), h * a5C5 ^ 2 * h⁻¹ = g) ∧
      (Finset.univ.filter fun i : Fin 5 => g.val i = i).card = 0) := by
  obtain ⟨p, rfl⟩ := a5Equiv.surjective g
  have hact : ∀ (u : Fin 5 × Fin 4 × Fin 3) (x : Fin 5), (a5Equiv u).val x = a5Act u x :=
    a5ParamFun_eq_a5Act
  have hfix : (Finset.univ.filter fun i : Fin 5 => (a5Equiv p).val i = i) =
      Finset.univ.filter fun i : Fin 5 => a5Act p i = i := by
    simp_rw [hact]
  obtain ⟨h0, h1, h2, h3, h4⟩ := a5Act_class_props p
  simp only [a5Class, Equiv.symm_apply_apply, hfix]
  refine ⟨fun hc => Subtype.ext (Perm.ext fun x => (hact p x).trans (h0 hc x)),
    fun hc => ?_, fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · obtain ⟨⟨x, hx⟩, hsq, hcard⟩ := h1 hc
    exact ⟨fun h => hx ((hact p x).symm.trans (congrFun (congrArg (fun u => u.val) h) x)),
      Subtype.ext (Perm.ext fun y => by
        change (a5Equiv p).val ((a5Equiv p).val y) = y
        rw [hact, hact, hsq]), hcard⟩
  · obtain ⟨⟨x, hx⟩, hcube, hcard⟩ := h2 hc
    exact ⟨fun h => hx ((hact p x).symm.trans (congrFun (congrArg (fun u => u.val) h) x)),
      Subtype.ext (Perm.ext fun y => by
        change ((a5Equiv p).val ^ 3) y = y
        simp only [pow_succ, pow_zero, one_mul, Perm.mul_apply, hact, hcube]), hcard⟩
  · obtain ⟨⟨q, hq⟩, hcard⟩ := h3 hc
    refine ⟨⟨a5Equiv q, mul_inv_eq_iff_eq_mul.mpr (Subtype.ext (Perm.ext fun x => ?_))⟩, hcard⟩
    change (a5Equiv q).val (x + 1) = (a5Equiv p).val ((a5Equiv q).val x)
    rw [hact, hact, hact, hq]
  · obtain ⟨⟨q, hq⟩, hcard⟩ := h4 hc
    refine ⟨⟨a5Equiv q, mul_inv_eq_iff_eq_mul.mpr (Subtype.ext (Perm.ext fun x => ?_))⟩, hcard⟩
    have hc2 : ∀ y : Fin 5, (a5C5 ^ 2).val y = y + 2 := fun y => by
      fin_cases y <;> decide
    change (a5Equiv q).val ((a5C5 ^ 2).val x) = (a5Equiv p).val ((a5Equiv q).val x)
    rw [hc2, hact, hact, hact, hq]

private theorem a5Class_ops (g : alternatingGroup (Fin 5)) :
    a5Class g⁻¹ = a5Class g ∧
    a5Class (a5SwapAut g) = a5SwapClass (a5Class g) ∧
    a5Class (g ^ 2) = a5SqClass (a5Class g) := by
  obtain ⟨p, rfl⟩ := a5Equiv.surjective g
  obtain ⟨q₁, hq₁⟩ := a5Equiv.surjective (a5Equiv p)⁻¹
  obtain ⟨q₂, hq₂⟩ := a5Equiv.surjective (a5SwapAut (a5Equiv p))
  obtain ⟨q₃, hq₃⟩ := a5Equiv.surjective (a5Equiv p ^ 2)
  have hact : ∀ (u : Fin 5 × Fin 4 × Fin 3) (x : Fin 5), (a5Equiv u).val x = a5Act u x :=
    a5ParamFun_eq_a5Act
  simp only [a5Class, ← hq₁, ← hq₂, ← hq₃, Equiv.symm_apply_apply]
  refine ⟨(a5Label_ops p q₁).1 fun x => ?_, (a5Label_ops p q₂).2.1 fun x => ?_,
    (a5Label_ops p q₃).2.2 fun x => ?_⟩
  · rw [← hact, ← hact, hq₁]
    exact (a5Equiv p).val.symm_apply_apply x
  · rw [← hact, ← hact, hq₂]
    change Equiv.swap (0 : Fin 5) 1 ((a5Equiv p).val ((Equiv.swap (0 : Fin 5) 1)⁻¹ x)) = _
    rw [show (Equiv.swap (0 : Fin 5) 1)⁻¹ = Equiv.swap 0 1 from Equiv.symm_swap 0 1]
    simp only [Equiv.swap_apply_def]
  · rw [← hact, ← hact, ← hact, hq₃, sq]
    rfl

private theorem trace_icosahedralRep_eq_classVals (g : alternatingGroup (Fin 5)) :
    (icosahedralRep g).val.trace = classVals (icosahedralRep a5C5).val.trace 1 (a5Class g) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := a5Class_props g
  generalize hc : a5Class g = c
  fin_cases c
  · rw [h0 hc, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
    norm_num [classVals]
  · obtain ⟨hne, hsq, -⟩ := h1 hc
    simpa [classVals] using trace_icosahedralRep_of_involution hne hsq
  · obtain ⟨hne, hcube, -⟩ := h2 hc
    simpa [classVals] using trace_icosahedralRep_of_cube hne hcube
  · obtain ⟨⟨h, hh⟩, -⟩ := h3 hc
    rw [← hh, trace_sl3_conj_eq]
    rfl
  · obtain ⟨⟨h, hh⟩, -⟩ := h4 hc
    rw [← hh, trace_sl3_conj_eq, a5C5_trace_props.2]
    rfl

private theorem trace_icosahedralConjRep_eq_classVals (g : alternatingGroup (Fin 5)) :
    (icosahedralConjRep g).val.trace = classVals (icosahedralRep a5C5).val.trace 2 (a5Class g) := by
  change (icosahedralRep (a5SwapAut g)).val.trace = _
  rw [trace_icosahedralRep_eq_classVals, (a5Class_ops g).2.1]
  generalize a5Class g = c
  fin_cases c <;> rfl

private theorem trace_stdPermRep4_eq_classVals (g : alternatingGroup (Fin 5)) :
    (stdPermRep4 g).val.trace = classVals (icosahedralRep a5C5).val.trace 3 (a5Class g) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := a5Class_props g
  rw [trace_stdPermRep4]
  generalize hc : a5Class g = c
  fin_cases c
  · rw [h0 hc]
    norm_num [classVals]
  · rw [(h1 hc).2.2]
    norm_num [classVals]
  · rw [(h2 hc).2.2]
    norm_num [classVals]
  · rw [(h3 hc).2]
    norm_num [classVals]
  · rw [(h4 hc).2]
    norm_num [classVals]

private theorem trace_symTracelessRep5_eq_classVals (g : alternatingGroup (Fin 5)) :
    (symTracelessRep5 g).val.trace = classVals (icosahedralRep a5C5).val.trace 4 (a5Class g) := by
  rw [trace_symTracelessRep5, trace_icosahedralRep_eq_classVals g,
    trace_icosahedralRep_eq_classVals (g ^ 2), (a5Class_ops g).2.2]
  have ht := a5C5_trace_props.1
  generalize a5Class g = c
  fin_cases c <;> dsimp only [classVals, a5SqClass] <;> linarith

private theorem sum_class_func (f : Fin 5 → ℝ) :
    (∑ g : alternatingGroup (Fin 5), f (a5Class g)) =
      1 * f 0 + 15 * f 1 + 20 * f 2 + 12 * f 3 + 12 * f 4 := by
  have hre : (∑ g : alternatingGroup (Fin 5), f (a5Class g)) =
      ∑ p : Fin 5 × Fin 4 × Fin 3, f (a5Label p) :=
    Fintype.sum_equiv a5Equiv.symm _ _ fun _ => rfl
  rw [hre, ← Finset.sum_fiberwise_of_maps_to (g := a5Label) (fun _ _ => mem_univ _)]
  have hterm : ∀ c : Fin 5,
      (∑ p ∈ Finset.univ.filter (fun p => a5Label p = c), f (a5Label p)) =
        ((Finset.univ.filter fun p => a5Label p = c).card : ℝ) * f c := fun c => by
    rw [Finset.sum_congr rfl fun p hp => congrArg f (Finset.mem_filter.mp hp).2,
      Finset.sum_const, nsmul_eq_mul]
  simp_rw [hterm]
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := a5Label_cards
  rw [Fin.sum_univ_five, hc0, hc1, hc2, hc3, hc4]
  norm_num

private def a5Dim : Fin 5 → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 3
  | 3 => 4
  | 4 => 5

private noncomputable def a5Rep :
    ∀ k : Fin 5, alternatingGroup (Fin 5) →* Matrix.GeneralLinearGroup (Fin (a5Dim k)) ℝ
  | 0 => trivRep1
  | 1 => Matrix.SpecialLinearGroup.toGL.comp icosahedralRep
  | 2 => Matrix.SpecialLinearGroup.toGL.comp icosahedralConjRep
  | 3 => stdPermRep4
  | 4 => symTracelessRep5

private theorem a5Rep_trace_inner (a b : Fin 5) :
    (∑ g : alternatingGroup (Fin 5), (a5Rep a g).val.trace * (a5Rep b g⁻¹).val.trace) =
      if a = b then 60 else 0 := by
  have hval : ∀ (k : Fin 5) (g : alternatingGroup (Fin 5)),
      (a5Rep k g).val.trace =
        classVals (icosahedralRep a5C5).val.trace k (a5Class g) := fun k g => by
    fin_cases k
    · change (1 : Matrix (Fin 1) (Fin 1) ℝ).trace = 1
      simp [Matrix.trace]
    · exact trace_icosahedralRep_eq_classVals g
    · exact trace_icosahedralConjRep_eq_classVals g
    · exact trace_stdPermRep4_eq_classVals g
    · exact trace_symTracelessRep5_eq_classVals g
  simp_rw [hval, (a5Class_ops _).1]
  rw [sum_class_func fun c =>
    classVals (icosahedralRep a5C5).val.trace a c * classVals (icosahedralRep a5C5).val.trace b c]
  have ht := a5C5_trace_props.1
  fin_cases a <;> fin_cases b <;>
    simp only [classVals, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte,
      Fin.reduceEq] <;>
    linarith [ht]

/-- **Regular-representation character identity on `A₅`:**
`1 + 3 χ₃(g) + 3 χ₃'(g) + 4 χ₄(g) + 5 χ₅(g) = 60` when `g = 1`, and `0` otherwise. -/
theorem regularChar_a5 (g : alternatingGroup (Fin 5)) :
    1 + 3 * (icosahedralRep g).val.trace + 3 * (icosahedralConjRep g).val.trace +
      4 * (stdPermRep4 g).val.trace + 5 * (symTracelessRep5 g).val.trace =
      if g = 1 then 60 else 0 := by
  rw [trace_icosahedralRep_eq_classVals, trace_icosahedralConjRep_eq_classVals,
    trace_stdPermRep4_eq_classVals, trace_symTracelessRep5_eq_classVals]
  obtain ⟨h0, h1, h2, h3, h4⟩ := a5Class_props g
  have hne_of_fix0 : (Finset.univ.filter fun i : Fin 5 => g.val i = i).card = 0 → g ≠ 1 := by
    rintro hf rfl
    simp at hf
  generalize hc : a5Class g = c
  fin_cases c
  · simp only [h0 hc, ↓reduceIte, classVals]
    norm_num
  · simp only [(h1 hc).1, ↓reduceIte, classVals]
    norm_num
  · simp only [(h2 hc).1, ↓reduceIte, classVals]
    norm_num
  · simp only [hne_of_fix0 (h3 hc).2, ↓reduceIte, classVals]
    ring
  · simp only [hne_of_fix0 (h4 hc).2, ↓reduceIte, classVals]
    ring

/-! ### Section 5: Complete Wedderburn–Artin expansion and class-character extraction -/

private abbrev A5EntryIdx : Type :=
  Σ k : Fin 5, Fin (a5Dim k) × Fin (a5Dim k)

private noncomputable def a5EntryFun (α : A5EntryIdx) (g : alternatingGroup (Fin 5)) : ℝ :=
  (a5Rep α.1 g).val α.2.1 α.2.2

private def a5EntrySwap (α : A5EntryIdx) : A5EntryIdx :=
  ⟨α.1, α.2.2, α.2.1⟩

private theorem a5EntryFun_orth (α β : A5EntryIdx) :
    (∑ g : alternatingGroup (Fin 5), a5EntryFun α g * a5EntryFun (a5EntrySwap β) g⁻¹) =
      if α = β then 60 / (a5Dim α.1 : ℝ) else 0 := by
  rcases α with ⟨a, i, j⟩
  rcases β with ⟨b, k, l⟩
  have htr := a5Rep_trace_inner a b
  by_cases hab : a = b
  · subst hab
    have hcard : (Fintype.card (alternatingGroup (Fin 5)) : ℝ) = 60 := by
      exact_mod_cast card_A5_eq_60
    have h := schur_matrixCoeff_self (a5Rep a) (by simpa only [↓reduceIte, hcard] using htr) i j k l
    rw [hcard] at h
    change (∑ g : alternatingGroup (Fin 5), (a5Rep a g).val i j * (a5Rep a g⁻¹).val l k) = _
    rw [h]
    by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]
  · simp only [hab, ↓reduceIte] at htr
    rw [ite_eq_right (fun h => hab (congrArg Sigma.fst h))]
    exact schur_matrixCoeff_cross_eq_zero (a5Rep a) (a5Rep b) htr i j k l

private theorem a5EntryFun_linearIndependent : LinearIndependent ℝ a5EntryFun := by
  rw [Fintype.linearIndependent_iff]
  intro c hc β
  have hsum : (∑ g : alternatingGroup (Fin 5),
      (∑ α : A5EntryIdx, c α * a5EntryFun α g) * a5EntryFun (a5EntrySwap β) g⁻¹) = 0 :=
    Finset.sum_eq_zero fun g _ => by
      have hg := congrFun hc g
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hg
      rw [hg, zero_mul]
  simp only [Finset.sum_mul, mul_assoc] at hsum
  rw [Finset.sum_comm] at hsum
  simp_rw [← Finset.mul_sum, a5EntryFun_orth] at hsum
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte] at hsum
  have hdim : (a5Dim β.1 : ℝ) ≠ 0 := by
    rcases β with ⟨k, _⟩
    fin_cases k <;> norm_num [a5Dim]
  exact (mul_eq_zero.mp hsum).resolve_right (div_ne_zero (by norm_num) hdim)

namespace GF4

/-- **Complete real Wedderburn–Artin expansion of `ℝ[SL₂(𝔽₄)]`:** every real-valued function
`φ : GF4.SL2 → ℝ` is a linear combination of the constant `1` and matrix-trace functionals of the
four nontrivial real irreducible representations `ρ₃, ρ₃', ρ₄, ρ₅`. -/
theorem exists_wedderburn_expansion_sl2GF4 (φ : GF4.SL2 → ℝ) :
    ∃ (c₀ : ℝ) (C₃ C₃' : Matrix (Fin 3) (Fin 3) ℝ) (C₄ : Matrix (Fin 4) (Fin 4) ℝ)
      (C₅ : Matrix (Fin 5) (Fin 5) ℝ),
      ∀ g : GF4.SL2,
        φ g = c₀ + (C₃ * (icosahedralRepSL2 g).val).trace
                 + (C₃' * (icosahedralConjRepSL2 g).val).trace
                 + (C₄ * (stdPermRep4SL2 g).val).trace
                 + (C₅ * (symTracelessRep5SL2 g).val).trace := by
  have : Nonempty A5EntryIdx := ⟨⟨0, (0 : Fin 1), (0 : Fin 1)⟩⟩
  have hcard : Fintype.card A5EntryIdx = Module.finrank ℝ (alternatingGroup (Fin 5) → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, card_A5_eq_60]
    decide
  let b : Module.Basis A5EntryIdx ℝ (alternatingGroup (Fin 5) → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank a5EntryFun_linearIndependent hcard
  let ψ : alternatingGroup (Fin 5) → ℝ := fun a => φ (sl2GF4EquivAlternatingGroup.symm a)
  let C : ∀ k : Fin 5, Matrix (Fin (a5Dim k)) (Fin (a5Dim k)) ℝ :=
    fun k => Matrix.of fun i j => b.repr ψ ⟨k, j, i⟩
  have htr_sum : ∀ (k : Fin 5) (a : alternatingGroup (Fin 5)),
      (C k * (a5Rep k a).val).trace =
        ∑ p : Fin (a5Dim k) × Fin (a5Dim k), b.repr ψ ⟨k, p⟩ * a5EntryFun ⟨k, p⟩ a := fun k a => by
    rw [Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, C, a5EntryFun]
    exact Finset.sum_comm
  refine ⟨b.repr ψ ⟨0, (0 : Fin 1), (0 : Fin 1)⟩, C 1, C 2, C 3, C 4, fun g => ?_⟩
  let a := sl2GF4EquivAlternatingGroup g
  have hsum := congrFun (b.sum_repr ψ) a
  have hb_apply : ∀ α : A5EntryIdx, b α = a5EntryFun α := fun α =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank a5EntryFun_linearIndependent hcard) α
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hb_apply, Fintype.sum_sigma,
    ← htr_sum] at hsum
  have hφ : φ g = ψ a := by
    simp only [ψ, a, MulEquiv.symm_apply_apply]
  rw [hφ, ← hsum, Fin.sum_univ_five]
  have h0 : (C 0 * (a5Rep 0 a).val).trace = b.repr ψ ⟨0, (0 : Fin 1), (0 : Fin 1)⟩ := by
    rw [htr_sum 0 a, Fintype.sum_prod_type]
    change ∑ i : Fin 1, ∑ j : Fin 1, b.repr ψ ⟨0, i, j⟩ * (1 : Matrix (Fin 1) (Fin 1) ℝ) i j = _
    simp
  rw [h0]
  rfl

/-- Every element of `SL₂(𝔽₄)` of order `2` (all 15 involutions) has trace `-1` under
`icosahedralRepSL2`. -/
theorem trace_icosahedralRepSL2_of_orderOf_eq_two {g : GF4.SL2} (hg : orderOf g = 2) :
    (icosahedralRepSL2 g).val.trace = -1 := by
  let a := sl2GF4EquivAlternatingGroup g
  have ha_ord : orderOf a = 2 := by
    simpa only [a, MulEquiv.orderOf_eq] using hg
  change (icosahedralRep a).val.trace = -1
  exact trace_icosahedralRep_of_involution
    (fun h => by
      rw [h, orderOf_one] at ha_ord
      omega)
    (by simpa only [ha_ord, sq] using pow_orderOf_eq_one a)

/-- Every element of `SL₂(𝔽₄)` of order `3` (all 20 three-cycles) has trace `0` under
`icosahedralRepSL2`. -/
theorem trace_icosahedralRepSL2_of_orderOf_eq_three {g : GF4.SL2} (hg : orderOf g = 3) :
    (icosahedralRepSL2 g).val.trace = 0 := by
  let a := sl2GF4EquivAlternatingGroup g
  have ha_ord : orderOf a = 3 := by
    simpa only [a, MulEquiv.orderOf_eq] using hg
  change (icosahedralRep a).val.trace = 0
  exact trace_icosahedralRep_of_cube
    (fun h => by
      rw [h, orderOf_one] at ha_ord
      omega)
    (by simpa only [ha_ord] using pow_orderOf_eq_one a)

/-- Helper: every order-`5` element of `A₅` lies in class `3` (`5A`) or `4` (`5B`). -/
private theorem a5Class_eq_three_or_four_of_orderOf_eq_five {a : alternatingGroup (Fin 5)}
    (ha_ord : orderOf a = 5) : a5Class a = 3 ∨ a5Class a = 4 := by
  obtain ⟨h0, h1, h2, -, -⟩ := a5Class_props a
  generalize hc : a5Class a = c
  fin_cases c
  · exact absurd (h0 hc ▸ ha_ord) (by simp [orderOf_one])
  · exact absurd
      (ha_ord ▸ orderOf_dvd_of_pow_eq_one (n := 2) (by simpa only [sq] using (h1 hc).2.1))
      (by decide)
  · exact absurd (ha_ord ▸ orderOf_dvd_of_pow_eq_one (n := 3) (h2 hc).2.1) (by decide)
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every element of `SL₂(𝔽₄)` of order `5` (all 24 five-cycles across both `5A` and `5B`) has
trace `-1` under `stdPermRep4SL2`. -/
theorem trace_stdPermRep4SL2_of_orderOf_eq_five {g : GF4.SL2} (hg : orderOf g = 5) :
    (stdPermRep4SL2 g).val.trace = -1 := by
  let a := sl2GF4EquivAlternatingGroup g
  have ha_ord : orderOf a = 5 := by
    simpa only [a, MulEquiv.orderOf_eq] using hg
  change (stdPermRep4 a).val.trace = -1
  rw [trace_stdPermRep4_eq_classVals a]
  rcases a5Class_eq_three_or_four_of_orderOf_eq_five ha_ord with h | h <;> rw [h] <;> rfl

/-- On every order-`5` element of `SL₂(𝔽₄)`, the two 3D icosahedral representations
`icosahedralConjRepSL2` and `icosahedralRepSL2` have distinct traces (`1 - t ≠ t` since
`t² - t - 1 = 0`). -/
theorem trace_icosahedralConjRepSL2_ne_of_orderOf_eq_five {g : GF4.SL2} (hg : orderOf g = 5) :
    (icosahedralConjRepSL2 g).val.trace ≠ (icosahedralRepSL2 g).val.trace := by
  let a := sl2GF4EquivAlternatingGroup g
  have ha_ord : orderOf a = 5 := by
    simpa only [a, MulEquiv.orderOf_eq] using hg
  change (icosahedralConjRep a).val.trace ≠ (icosahedralRep a).val.trace
  rw [trace_icosahedralConjRep_eq_classVals a, trace_icosahedralRep_eq_classVals a]
  have hne : (icosahedralRep a5C5).val.trace ≠ 1 - (icosahedralRep a5C5).val.trace := fun heq => by
    have hsq := a5C5_trace_props.1
    have ht : (icosahedralRep a5C5).val.trace = 1 / 2 := by linarith
    rw [ht] at hsq
    norm_num at hsq
  rcases a5Class_eq_three_or_four_of_orderOf_eq_five ha_ord with h | h <;> rw [h]
  · exact hne.symm
  · exact hne

end GF4

end Cslib
