/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.BCHCode
public import CslibFrontier.Foundations.Data.Code.SubfieldSubcode
public import CslibFrontier.Foundations.Data.Code.WeightedChecks
import CslibFrontier.Foundations.Data.Code.GeneralizedReedSolomonMDS
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Alternant codes

Let `E / F` be a field extension of degree `m`. An alternant code over `F` is the subfield subcode
`C_GRS ∩ F ^ N` of a GRS code `C_GRS` over `E` with designed minimum distance `D`, that is, with
Roth's canonical parity-check matrix (5.1) of `D - 1` rows [Roth2006], §5.5. It has minimum
distance at least `D` and dimension at least `N - (D - 1) m`, (5.10). BCH codes are the alternant
codes whose underlying GRS code is a conventional Reed–Solomon code [Roth2006], §5.6.

## Main definitions

* `Cslib.Code.alternantCode`: the alternant code with locators `α`, multipliers `v` and designed
  minimum distance `D`.

## Main results

* `Cslib.Code.sub_le_finrank_alternantCode`: `k ≥ N - (D - 1) m`, (5.10), for any locators
  and multipliers.
* `Cslib.Code.le_minDist_alternantCode`: `d ≥ D` for distinct locators and nonzero multipliers.
* `Cslib.Code.bchCode_eq_parityCheckCode_grsParityCheck`: the BCH code over `E` itself is
  Roth's conventional Reed–Solomon code, [Roth2006], §5.2.
* `Cslib.Code.finrank_minDist_bchCode_self`: conventional Reed–Solomon codes are
  `[n, n - δ + 1, δ]`.
* `Cslib.Code.bchCode_eq_alternantCode`: BCH codes are alternant codes.

## References

* [R. M. Roth, *Introduction to Coding Theory*, §§5.2, 5.5, 5.6][Roth2006]
-/

public section

namespace Cslib.Code

open Finset Polynomial BerlekampMasseyBCHForney

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

variable (F) in
/-- The *alternant code* with code locators `α`, column multipliers `v` and designed minimum
distance `D`: the subfield subcode `C_GRS ∩ F ^ ι` of the GRS code over `E` with Roth's canonical
parity-check matrix (5.1) of `D - 1` rows. The definition imposes no condition on
`α` or `v`; the theorems that need distinct locators or nonzero multipliers assume them. For
`D = 0` and `D = 1` the matrix has no rows, so the code is the whole space. -/
@[expose] noncomputable def alternantCode {ι : Type*} [Fintype ι] (α v : ι → E) (D : ℕ) :
    Submodule F (ι → F) :=
  subfieldSubcode F (parityCheckCode (grsParityCheck α v (D - 1)))

/-- **Dimension of alternant codes** [Roth2006], (5.10): `k ≥ N - (D - 1) m` with `m = [E : F]`.
As in Roth, this counts the `(D - 1) m` rows of the expanded parity-check matrix (5.9). No
hypothesis on the locators or multipliers is needed. -/
theorem sub_le_finrank_alternantCode [FiniteDimensional F E] {ι : Type*} [Fintype ι] {D : ℕ}
    (α v : ι → E) :
    Fintype.card ι - (D - 1) * Module.finrank F E ≤ Module.finrank F (alternantCode F α v D) := by
  have h := card_le_finrank_parityCheckCode_add
    (ForMathlib.Matrix.basisExpand (Module.finBasis F E) (grsParityCheck α v (D - 1)))
  rw [parityCheckCode_basisExpand] at h
  simp only [Fintype.card_fin, Fintype.card_prod] at h
  rw [Nat.mul_comm (Module.finrank F E)] at h
  rw [alternantCode]
  omega

/-- With distinct locators and `D - 1 ≥ N` rows, the code with matrix (5.1) is zero. -/
private theorem parityCheckCode_grsParityCheck_eq_bot {N r : ℕ} {α v : Fin N → E}
    (hα : Function.Injective α) (hv : ∀ i, v i ≠ 0) (hr : N ≤ r) :
    parityCheckCode (grsParityCheck α v r) = ⊥ := by
  have h0 := parityCheckCode_grsParityCheck (k := 0) (Nat.zero_le N) hα hv
  rw [Nat.sub_zero] at h0
  refine eq_bot_iff.2 fun c hc => ?_
  have hc' : c ∈ parityCheckCode (grsParityCheck α v N) :=
    mem_parityCheckCode_grsParityCheck.2 fun j hj =>
      mem_parityCheckCode_grsParityCheck.1 hc j (by omega)
  rw [h0, mem_generalizedReedSolomon] at hc'
  obtain ⟨x, hx, rfl⟩ := hc'
  obtain ⟨p, hp, rfl⟩ := mem_reedSolomon.1 hx
  have : p = 0 := by
    by_contra h
    exact absurd hp (not_lt.2 (by exact_mod_cast zero_le_degree_iff.2 h))
  funext i
  simp [this]

/-- **Distance of alternant codes** [Roth2006], §5.5: with distinct code locators and nonzero
column multipliers, the alternant code has minimum distance at least `D`. Roth takes
`1 ≤ D ≤ N`; for `D > N` the code is zero and its distance is `⊤`. -/
theorem le_minDist_alternantCode [DecidableEq F] {N D : ℕ} {α v : Fin N → E}
    (hα : Function.Injective α) (hv : ∀ i, v i ≠ 0) :
    (D : ℕ∞) ≤ minDist (alternantCode F α v D : Set (Fin N → F)) := by
  classical
  rcases Nat.eq_zero_or_pos D with rfl | hD1
  · simp
  rcases le_or_gt D N with hDN | hND
  · have hd := (finrank_minDist_parityCheckCode_grsParityCheck (F := E) (k := N - (D - 1))
      (by omega) (by omega) hα hv).2
    rw [show N - (N - (D - 1)) = D - 1 by omega] at hd
    refine le_trans ?_ (minDist_le_minDist_subfieldSubcode _)
    rw [hd]
    exact_mod_cast (by omega : D ≤ D - 1 + 1)
  · rw [minDist_eq_top_iff.2 ?_]
    · exact le_top
    intro x hx y hy
    rw [SetLike.mem_coe, alternantCode, mem_subfieldSubcode,
      parityCheckCode_grsParityCheck_eq_bot hα hv (by omega), Submodule.mem_bot] at hx hy
    funext i
    exact (algebraMap F E).injective ((congrFun hx i).trans (congrFun hy i).symm)

/-- The BCH code with roots `α ^ b, …, α ^ (b + δ - 2)` over `E` itself is Roth's conventional
Reed–Solomon code: the GRS code with locators `α ^ i` and parity-check multipliers `α ^ (b * i)`. -/
theorem bchCode_eq_parityCheckCode_grsParityCheck (n : ℕ) (α : E) (b δ : ℕ) :
    bchCode E n α b δ = parityCheckCode
      (grsParityCheck (fun i : Fin n => α ^ i.val) (fun i => (α ^ i.val) ^ b) (δ - 1)) := by
  ext c
  rw [mem_bchCode_iff, mem_parityCheckCode_grsParityCheck]
  refine forall_congr' fun j => forall_congr' fun _ => Eq.congr_left ?_
  simp only [wordToPolyF, map_sum, aeval_monomial, Pi.mul_apply, Algebra.algebraMap_self,
    RingHom.id_apply]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- BCH codes are alternant codes whose underlying GRS code is a conventional Reed–Solomon
code. -/
theorem bchCode_eq_alternantCode (n : ℕ) (α : E) (b δ : ℕ) :
    bchCode F n α b δ =
      alternantCode F (fun i : Fin n => α ^ i.val) (fun i => (α ^ i.val) ^ b) δ := by
  ext c
  rw [mem_bchCode_iff_map, bchCode_eq_parityCheckCode_grsParityCheck, alternantCode,
    mem_subfieldSubcode]
  rfl

variable {n : ℕ} {α : E}

/-- **Conventional Reed–Solomon codes are MDS.** For `α` of multiplicative order `n` and
`1 ≤ δ ≤ n`, the code is `[n, n - δ + 1, δ]`. -/
theorem finrank_minDist_bchCode_self [DecidableEq E] (hα : orderOf α = n) (b : ℕ) {δ : ℕ}
    (hδ1 : 1 ≤ δ) (hδn : δ ≤ n) :
    Module.finrank E (bchCode E n α b δ) = n - (δ - 1) ∧
      minDist (bchCode E n α b δ : Set (Fin n → E)) = δ := by
  have hp := IsPrimitiveRoot.iff_orderOf.mpr hα
  have hα0 : α ≠ 0 := hp.ne_zero (by omega)
  obtain ⟨hk, hd⟩ := finrank_minDist_parityCheckCode_grsParityCheck (F := E)
    (k := n - (δ - 1)) (v := fun i : Fin n => (α ^ i.val) ^ b) (by omega) (by omega)
    (fun i j h => Fin.ext (hp.pow_inj i.isLt j.isLt h)) fun _ => pow_ne_zero _ (pow_ne_zero _ hα0)
  rw [show n - (n - (δ - 1)) = δ - 1 by omega] at hk hd
  rw [bchCode_eq_parityCheckCode_grsParityCheck]
  exact ⟨hk, hd.trans (by congr 1; omega)⟩

end Cslib.Code
