/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SL2F4
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace
import CslibFrontier.Foundations.RepresentationTheory.SL2CentralInvolution
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Characteristic-2 modular Steinberg representation of `SL₂(𝔽₄)`, `SL₄(𝔽₂)` descent, and width triad

This module constructs the 4-dimensional characteristic-2 modular Steinberg representation
`St = V ⊗ V⁽²⁾` of `SL₂(𝔽₄)` over `GF4` (`Cslib.GF4.steinbergRep`), descends it explicitly across
the Galois extension `𝔽₂ ⊆ 𝔽₄` to a faithful representation `SL₂(𝔽₄) ↪ SL₄(𝔽₂)`
(`Cslib.GF4.steinbergRepF2`), contrasts it with the reducible untwisted tensor square `V ⊗ V`
(`Cslib.GF4.tensorSelfMat`), and proves the sharp minimum faithful linear-representation dimension
triad for `SL₂(𝔽₄) ≅ A₅`:

* **Characteristic `2` over `𝔽₄`:** `w = 2` (native `SL₂(𝔽₄)`).
* **Any field `K` of characteristic `≠ 2` (`[Field K] [NeZero (2 : K)]`):** `w ≥ 3`
  (`Cslib.GF4.not_exists_injective_hom_sl2GF4_gl_of_char_ne_two`), sharp over `ℝ` via
  `Cslib.GF4.icosahedralRepSL2`.
* **Prime field `𝔽₂ = ZMod 2`:** `w ≥ 4`
  (`Cslib.GF4.not_exists_injective_hom_sl2GF4_gl_zmod2`), sharp via `Cslib.GF4.steinbergRepF2`.

Indexing `Fin 4` lexicographically by `(i / 2, i % 2) ∈ Fin 2 × Fin 2`:
1. The Frobenius automorphism `frob : GF4 ≃+* GF4` (`x ↦ x * x`) twists `V` to `V⁽²⁾` via
   `frobTwistSL2 : GF4.SL2 ≃* GF4.SL2`.
2. `steinbergRep g = g ⊗ frobTwistSL2 g` is faithful (`steinbergRep_injective`), has trace
   `g.trace * frob g.trace` (`trace_steinbergRep`), and spans the full 16-dimensional matrix algebra
   `Matrix (Fin 4) (Fin 4) GF4` (`span_range_steinbergRep_eq_top`), obtained algebraically by
   4-point Vandermonde inversion over the unipotent subgroups.
3. By contrast, the untwisted tensor square `tensorSelfMat g = g ⊗ g` fixes the 1-dimensional
   determinant line `![0, 1, 1, 0]` (`tensorSelfMat_mulVec_detLine`), preserves the 3-dimensional
   symmetric subspace `{v | v 1 = v 2}` containing it (`tensorSelfMat_preserves_sym`), and spans a
   subspace of `Matrix (Fin 4) (Fin 4) GF4` of dimension at most `10`
   (`finrank_span_tensorSelf_le`).
4. Conjugating `(steinbergRep g).1` by the explicit change-of-basis matrix `steinbergBasis` (whose
   columns are fixed by `(swap 1 2) ∘ frob`) yields a matrix invariant under entrywise `frob`
   (`map_frob_conj_steinbergRep`), giving the explicit descent
   `steinbergRepF2 : GF4.SL2 →* Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)` with
   `trace involutionT0 = 0` and `trace sigmaSL2 = 1`.

## Main definitions

* `Cslib.GF4.frob`: the Frobenius ring automorphism `GF4 ≃+* GF4` (`x ↦ x * x`).
* `Cslib.GF4.frobTwistSL2`: the entrywise Frobenius group automorphism `GF4.SL2 ≃* GF4.SL2`.
* `Cslib.GF4.steinbergRep`: the 4D modular Steinberg representation
  `V ⊗ V⁽²⁾ : SL₂(𝔽₄) →* SL₄(𝔽₄)`.
* `Cslib.GF4.tensorSelfMat`: the untwisted 4D tensor square `V ⊗ V` of `SL₂(𝔽₄)` over `GF4`.
* `Cslib.GF4.steinbergBasis`, `Cslib.GF4.steinbergBasisInv`: the explicit `GF4` change-of-basis
  matrices descending `steinbergRep` to `ZMod 2`.
* `Cslib.GF4.steinbergRepF2`: the faithful `𝔽₂`-descent
  `GF4.SL2 →* Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)`.

## Main results

* `Cslib.GF4.frob_involutive`, `Cslib.GF4.frobTwistSL2_involutive`: involutivity of Frobenius on
  `GF4` and `SL₂(𝔽₄)`.
* `Cslib.GF4.steinbergRep_injective`, `Cslib.GF4.trace_steinbergRep`,
  `Cslib.GF4.span_range_steinbergRep_eq_top`: faithfulness, trace formula, and full 16-dimensional
  `Mat₄(𝔽₄)` Burnside span of `steinbergRep`.
* `Cslib.GF4.tensorSelfMat_mulVec_detLine`, `Cslib.GF4.tensorSelfMat_preserves_sym`,
  `Cslib.GF4.finrank_span_tensorSelf_le`: nested invariant subspace flag and swap-commutant span
  ceiling `≤ 10` for `V ⊗ V`.
* `Cslib.GF4.map_frob_conj_steinbergRep`, `Cslib.GF4.map_ofZMod2_steinbergRepF2`,
  `Cslib.GF4.steinbergRepF2_injective`, `Cslib.GF4.sl_zmod2_not_scalar`,
  `Cslib.GF4.steinbergRepF2_not_scalar`, `Cslib.GF4.trace_steinbergRepF2_involutionT0`,
  `Cslib.GF4.trace_steinbergRepF2_sigmaSL2`: Galois descent, conjugacy, faithfulness,
  non-scalarity, and traces of the `SL₄(𝔽₂)` descent.
* `Cslib.GF4.not_exists_injective_hom_sl2GF4_gl_of_char_ne_two`: no faithful representation of
  `SL₂(𝔽₄)` into `GL_w(K)` for `w ≤ 2` over any field `K` of characteristic `≠ 2`.
* `Cslib.GF4.not_exists_injective_hom_sl2GF4_gl_zmod2`: no faithful representation of `SL₂(𝔽₄)`
  into `GL_w(ZMod 2)` for `w ≤ 3`.
-/

public section

namespace Cslib

namespace GF4

open Matrix Finset
open scoped Kronecker

/-! ### Section 1: Frobenius automorphism and twisted 2D representation `V⁽²⁾` -/

/-- The Frobenius ring automorphism `x ↦ x * x` of `GF4`, fixing `0, 1` and swapping
`omega ↔ omegaSq`. -/
@[expose] def frob : GF4 ≃+* GF4 where
  toFun x := x * x
  invFun x := x * x
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide
  map_add' := by decide

/-- `frob` is an involution on `GF4`. -/
theorem frob_involutive : Function.Involutive frob := fun x => by
  cases x <;> rfl

/-- Entrywise Frobenius automorphism `V ↦ V⁽²⁾` on `SL₂(𝔽₄)`. -/
@[expose] def frobTwistSL2 : GF4.SL2 ≃* GF4.SL2 :=
  Matrix.SpecialLinearGroup.mapEquiv (Fin 2) frob

/-- `frobTwistSL2` is an involution on `SL₂(𝔽₄)`. -/
theorem frobTwistSL2_involutive : Function.Involutive frobTwistSL2 := fun g =>
  Subtype.ext (Matrix.ext fun i j => frob_involutive (g.val i j))

/-! ### Section 2: The 4D modular Steinberg representation `St = V ⊗ V⁽²⁾` over `GF4` -/

private def steinbergMat (g : GF4.SL2) : Matrix (Fin 4) (Fin 4) GF4 :=
  Matrix.of fun i j =>
    g.val ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
      frob (g.val ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩)

private theorem det_steinbergMat (g : GF4.SL2) : (steinbergMat g).det = 1 := by
  have hsub : steinbergMat g =
      (g.val ⊗ₖ (frobTwistSL2 g).val).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_kronecker, g.property,
      (frobTwistSL2 g).property,
    one_pow, mul_one]

private theorem steinbergMat_one : steinbergMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private theorem steinbergMat_mul (g h : GF4.SL2) :
    steinbergMat (g * h) = steinbergMat g * steinbergMat h := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [steinbergMat, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four]; ring)

/-- The 4-dimensional modular Steinberg representation
`St = V ⊗ V⁽²⁾ : SL₂(𝔽₄) →* SL₄(𝔽₄)`, indexed lexicographically by `(i / 2, i % 2)`. -/
@[expose] def steinbergRep : GF4.SL2 →* Matrix.SpecialLinearGroup (Fin 4) GF4 where
  toFun g :=
    ⟨Matrix.of fun i j =>
        g.val ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
          frob (g.val ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩),
      by exact det_steinbergMat g⟩
  map_one' := by exact Subtype.ext steinbergMat_one
  map_mul' g h := by exact Subtype.ext (steinbergMat_mul g h)

/-- The modular Steinberg representation `steinbergRep` is faithful. -/
theorem steinbergRep_injective : Function.Injective steinbergRep := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have hmat : steinbergMat g = 1 := congrArg Subtype.val hg
  obtain ⟨ha, hb, hc, hd⟩ := (by decide : ∀ a b c d : GF4, a * d - b * c = 1 →
      (a * frob a = 1 ∧ a * frob b = 0 ∧ a * frob c = 0 ∧ a * frob d = 1) →
      a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1)
    (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1)
    (by simpa only [Matrix.det_fin_two] using g.property)
    ⟨congrFun (congrFun hmat 0) 0, congrFun (congrFun hmat 0) 1,
      congrFun (congrFun hmat 1) 0, congrFun (congrFun hmat 1) 1⟩
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]

/-- Trace formula for the Steinberg representation: `trace (St(g)) = trace(g) * frob (trace(g))`. -/
theorem trace_steinbergRep (g : GF4.SL2) :
    (steinbergRep g).val.trace = g.val.trace * frob g.val.trace := by
  change (steinbergMat g).trace = g.val.trace * frob g.val.trace
  simp [steinbergMat, Matrix.trace, Fin.sum_univ_four, Fin.sum_univ_two]
  ring

/-- **Absolute irreducibility / Burnside full-matrix-algebra span:** the `GF4`-linear span of
`Set.range (fun g => (steinbergRep g).1)` is the entire 16-dimensional matrix algebra
`Matrix (Fin 4) (Fin 4) GF4`. -/
theorem span_range_steinbergRep_eq_top :
    Submodule.span GF4 (Set.range fun g : GF4.SL2 => (steinbergRep g).val) = ⊤ := by
  set S : Submodule GF4 (Matrix (Fin 4) (Fin 4) GF4) :=
    Submodule.span GF4 (Set.range fun g : GF4.SL2 => (steinbergRep g).val)
  have hmem (g : GF4.SL2) : steinbergMat g ∈ S := Submodule.subset_span ⟨g, rfl⟩
  have hmul_left (g : GF4.SL2) {M : Matrix (Fin 4) (Fin 4) GF4} (hM : M ∈ S) :
      steinbergMat g * M ∈ S :=
    Submodule.span_induction
      (fun _ ⟨h, hh⟩ => hh ▸ steinbergMat_mul g h ▸ hmem (g * h))
      (by simpa only [Matrix.mul_zero] using S.zero_mem)
      (fun _ _ _ _ hA hB => by
        rw [Matrix.mul_add]
        exact S.add_mem hA hB)
      (fun c _ _ hA => by
        rw [Matrix.mul_smul]
        exact S.smul_mem c hA) hM
  have hmul_right {M : Matrix (Fin 4) (Fin 4) GF4} (hM : M ∈ S) (g : GF4.SL2) :
      M * steinbergMat g ∈ S :=
    Submodule.span_induction
      (fun _ ⟨h, hh⟩ => hh ▸ steinbergMat_mul h g ▸ hmem (h * g))
      (by simpa only [Matrix.zero_mul] using S.zero_mem)
      (fun _ _ _ _ hA hB => by
        rw [Matrix.add_mul]
        exact S.add_mem hA hB)
      (fun c _ _ hA => by
        rw [Matrix.smul_mul]
        exact S.smul_mem c hA) hM
  let u (x : GF4) : GF4.SL2 := ⟨!![1, x; 0, 1], by cases x <;> decide⟩
  let v (y : GF4) : GF4.SL2 := ⟨!![1, 0; y, 1], by cases y <;> decide⟩
  let coeff (k : Fin 4) (x : GF4) : GF4 :=
    match k with
    | 0 => if x = 0 then 1 else 0
    | 1 => x
    | 2 => frob x
    | 3 => 1
  have hE03 : Matrix.single (0 : Fin 4) (3 : Fin 4) (1 : GF4) ∈ S :=
    (by decide : ∑ x : GF4, steinbergMat (u x) = Matrix.single 0 3 1) ▸
      S.sum_mem fun x _ => hmem (u x)
  have hEi3 (i : Fin 4) : Matrix.single i (3 : Fin 4) (1 : GF4) ∈ S :=
    (by fin_cases i <;> decide :
      ∑ y : GF4, coeff i y • (steinbergMat (v y) * Matrix.single 0 3 1) = Matrix.single i 3 1) ▸
      S.sum_mem fun y _ => S.smul_mem _ (hmul_left (v y) hE03)
  have hEij (i j : Fin 4) : Matrix.single i j (1 : GF4) ∈ S :=
    (by fin_cases i <;> fin_cases j <;> decide :
      ∑ y : GF4, coeff ⟨3 - j.val, by omega⟩ y • (Matrix.single i 3 1 * steinbergMat (v y)) =
        Matrix.single i j 1) ▸
      S.sum_mem fun y _ => S.smul_mem _ (hmul_right (hEi3 i) (v y))
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine S.sum_mem fun i _ => S.sum_mem fun j _ => ?_
  simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using S.smul_mem (M i j) (hEij i j)

/-! ### Section 3: Reducibility and invariant-flag contrast (`V ⊗ V` vs. `St = V ⊗ V⁽²⁾`) -/

/-- The untwisted 4-dimensional tensor square `V ⊗ V` (`g ⊗ g`) of `SL₂(𝔽₄)` over `GF4`. -/
@[expose] def tensorSelfMat (g : GF4.SL2) : Matrix (Fin 4) (Fin 4) GF4 :=
  Matrix.of fun i j =>
    g.val ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ *
      g.val ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

/-- Every `g ∈ SL₂(𝔽₄)` fixes the nonzero vector `e₀₁ + e₁₀ = ![0, 1, 1, 0]` under `V ⊗ V`
(the 1-dimensional determinant line). -/
theorem tensorSelfMat_mulVec_detLine (g : GF4.SL2) :
    tensorSelfMat g *ᵥ ![0, 1, 1, 0] = ![0, 1, 1, 0] := by
  obtain ⟨h0, h1, h2, h3⟩ := (by decide : ∀ a b c d : GF4, a * d - b * c = 1 →
      a * b + b * a = 0 ∧ a * d + b * c = 1 ∧ c * b + d * a = 1 ∧ c * d + d * c = 0)
    (g.val 0 0) (g.val 0 1) (g.val 1 0) (g.val 1 1)
    (by simpa only [Matrix.det_fin_two] using g.property)
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, tensorSelfMat, h0, h1, h2, h3]

/-- Every `g ∈ SL₂(𝔽₄)` preserves the 3-dimensional symmetric subspace `{v | v 1 = v 2}` under
`V ⊗ V` (which contains the 1-dimensional fixed determinant line `![0, 1, 1, 0]`). -/
theorem tensorSelfMat_preserves_sym (g : GF4.SL2) {v : Fin 4 → GF4} (hv : v 1 = v 2) :
    (tensorSelfMat g *ᵥ v) 1 = (tensorSelfMat g *ᵥ v) 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, tensorSelfMat, hv]
  ring

/-- The 10-dimensional subspace of `Matrix (Fin 4) (Fin 4) GF4` commuting with the tensor swap
`(1 2)` parameterized linearly by `Fin 10 → GF4`. -/
private def symSwapEmbed : (Fin 10 → GF4) →ₗ[GF4] Matrix (Fin 4) (Fin 4) GF4 where
  toFun c :=
    !![c 0, c 4, c 4, c 1;
       c 5, c 8, c 9, c 7;
       c 5, c 9, c 8, c 7;
       c 2, c 6, c 6, c 3]
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The `GF4`-linear span of the untwisted tensor square `V ⊗ V` has dimension at most `10`
(commuting with the tensor swap `(1 2)` collapses the 16 entries into 10 orbits). -/
theorem finrank_span_tensorSelf_le :
    Module.finrank GF4 (Submodule.span GF4 (Set.range tensorSelfMat)) ≤ 10 := by
  have hle : Submodule.span GF4 (Set.range tensorSelfMat) ≤ LinearMap.range symSwapEmbed := by
    rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    let M := tensorSelfMat g
    refine ⟨![M 0 0, M 0 3, M 3 0, M 3 3, M 0 1, M 1 0, M 3 1, M 1 3, M 1 1, M 1 2], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact mul_comm _ _
  calc Module.finrank GF4 (Submodule.span GF4 (Set.range tensorSelfMat))
      ≤ Module.finrank GF4 (LinearMap.range symSwapEmbed) := Submodule.finrank_mono hle
    _ ≤ Module.finrank GF4 (Fin 10 → GF4) := LinearMap.finrank_range_le symSwapEmbed
    _ = 10 := by simp [Module.finrank_fintype_fun_eq_card]

/-! ### Section 4: Explicit `𝔽₂` (`ZMod 2`) descent `SL₂(𝔽₄) ↪ SL₄(𝔽₂)` -/

/-- Explicit `GF4` change-of-basis matrix whose columns are fixed by `(swap 1 2) ∘ frob`,
descending `steinbergRep` to `ZMod 2`. -/
@[expose] def steinbergBasis : Matrix (Fin 4) (Fin 4) GF4 :=
  !![1, 0, 0, 0;
     0, 0, 1, omega;
     0, 0, 1, omegaSq;
     0, 1, 0, 0]

/-- Inverse of `steinbergBasis` over `GF4`. -/
@[expose] def steinbergBasisInv : Matrix (Fin 4) (Fin 4) GF4 :=
  !![1, 0, 0, 0;
     0, 0, 0, 1;
     0, omegaSq, omega, 0;
     0, 1, 1, 0]

theorem steinbergBasis_mul_inv : steinbergBasis * steinbergBasisInv = 1 := by decide

theorem steinbergBasisInv_mul : steinbergBasisInv * steinbergBasis = 1 := by decide

private def swap12 (i : Fin 4) : Fin 4 :=
  match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 3

/-- Tensor-swap permutation matrix exchanging indices `1` and `2` in `Fin 4`. -/
private def swap12Mat : Matrix (Fin 4) (Fin 4) GF4 :=
  Matrix.of fun i j => if swap12 i = j then 1 else 0

private theorem swap12Mat_mul_mul_apply (M : Matrix (Fin 4) (Fin 4) GF4) (i j : Fin 4) :
    (swap12Mat * M * swap12Mat) i j = M (swap12 i) (swap12 j) := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, swap12Mat, swap12]

private theorem map_frob_steinbergMat (g : GF4.SL2) :
    (steinbergMat g).map frob = swap12Mat * steinbergMat g * swap12Mat := by
  ext i j
  rw [Matrix.map_apply, swap12Mat_mul_mul_apply]
  fin_cases i <;> fin_cases j <;>
    (rw [steinbergMat, Matrix.of_apply, Matrix.of_apply, map_mul, frob_involutive, mul_comm]; rfl)

/-- **Galois descent invariance:** for every `g ∈ SL₂(𝔽₄)`, the conjugated Steinberg matrix
`steinbergBasisInv * (steinbergRep g).1 * steinbergBasis` is fixed entrywise by `frob`, so every
entry lies in the prime field `{0, 1} = range ofZMod2`. -/
theorem map_frob_conj_steinbergRep (g : GF4.SL2) :
    (steinbergBasisInv * (steinbergRep g).val * steinbergBasis).map frob =
      steinbergBasisInv * (steinbergRep g).val * steinbergBasis := by
  have hP : steinbergBasis.map frob = swap12Mat * steinbergBasis := by decide
  have hPinv : steinbergBasisInv.map frob = steinbergBasisInv * swap12Mat := by decide
  have hswap : swap12Mat * swap12Mat = 1 := by decide
  change (steinbergBasisInv * steinbergMat g * steinbergBasis).map frob =
    steinbergBasisInv * steinbergMat g * steinbergBasis
  rw [Matrix.map_mul, Matrix.map_mul, hPinv, map_frob_steinbergMat, hP]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc swap12Mat swap12Mat, hswap, Matrix.one_mul,
    ← Matrix.mul_assoc swap12Mat swap12Mat, hswap, Matrix.one_mul]

private def steinbergMatF2 (g : GF4.SL2) : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  (steinbergBasisInv * (steinbergRep g).val * steinbergBasis).map fun x => if x = 0 then 0 else 1

private theorem map_ofZMod2_steinbergMatF2 (g : GF4.SL2) :
    (steinbergMatF2 g).map ofZMod2 =
      steinbergBasisInv * (steinbergRep g).val * steinbergBasis :=
  Matrix.ext fun i j =>
    (by decide : ∀ x : GF4, frob x = x → ofZMod2 (if x = 0 then 0 else 1) = x) _
      (congrFun (congrFun (map_frob_conj_steinbergRep g) i) j)

private theorem map_ofZMod2_matrix_injective {n : Type} :
    Function.Injective (fun M : Matrix n n (ZMod 2) => M.map ofZMod2) := fun _ _ h =>
  Matrix.ext fun i j => ofZMod2.injective (congrFun (congrFun h i) j)

private theorem det_steinbergMatF2 (g : GF4.SL2) : (steinbergMatF2 g).det = 1 :=
  ofZMod2.injective <| by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, map_ofZMod2_steinbergMatF2, Matrix.det_mul,
      Matrix.det_mul, (steinbergRep g).property, mul_one, ← Matrix.det_mul, steinbergBasisInv_mul,
      Matrix.det_one, map_one]

private theorem steinbergMatF2_one : steinbergMatF2 1 = 1 :=
  map_ofZMod2_matrix_injective (by
    dsimp only
    rw [map_ofZMod2_steinbergMatF2, map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one,
      steinbergBasisInv_mul, Matrix.map_one _ ofZMod2.map_zero ofZMod2.map_one])

private theorem steinbergMatF2_mul (g h : GF4.SL2) :
    steinbergMatF2 (g * h) = steinbergMatF2 g * steinbergMatF2 h :=
  map_ofZMod2_matrix_injective (by
    dsimp only
    rw [map_ofZMod2_steinbergMatF2, Matrix.map_mul, map_ofZMod2_steinbergMatF2,
      map_ofZMod2_steinbergMatF2, map_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc steinbergBasis steinbergBasisInv, steinbergBasis_mul_inv,
      Matrix.one_mul])

/-- **Explicit `𝔽₂` (`ZMod 2`) descent of the 4D modular Steinberg representation:**
`SL₂(𝔽₄) →* SL₄(𝔽₂)`, obtained by conjugating `steinbergRep` by `steinbergBasis`. -/
@[expose] def steinbergRepF2 : GF4.SL2 →* Matrix.SpecialLinearGroup (Fin 4) (ZMod 2) where
  toFun g :=
    ⟨(steinbergBasisInv * (steinbergRep g).val * steinbergBasis).map fun x =>
        if x = 0 then 0 else 1,
      by exact det_steinbergMatF2 g⟩
  map_one' := by exact Subtype.ext steinbergMatF2_one
  map_mul' g h := by exact Subtype.ext (steinbergMatF2_mul g h)

/-- Entrywise `ofZMod2` embeds `steinbergRepF2 g` as
`steinbergBasisInv * (steinbergRep g).1 * steinbergBasis`. -/
theorem map_ofZMod2_steinbergRepF2 (g : GF4.SL2) :
    (steinbergRepF2 g).val.map ofZMod2 =
      steinbergBasisInv * (steinbergRep g).val * steinbergBasis :=
  map_ofZMod2_steinbergMatF2 g

/-- The `SL₄(𝔽₂)` Steinberg representation `steinbergRepF2` is faithful. -/
theorem steinbergRepF2_injective : Function.Injective steinbergRepF2 := by
  intro g h hgh
  have hm : steinbergBasisInv * (steinbergRep g).val * steinbergBasis =
      steinbergBasisInv * (steinbergRep h).val * steinbergBasis := by
    rw [← map_ofZMod2_steinbergRepF2, ← map_ofZMod2_steinbergRepF2, hgh]
  have heq := congrArg (fun M => steinbergBasis * M * steinbergBasisInv) hm
  simp only [Matrix.mul_assoc, steinbergBasis_mul_inv, Matrix.mul_one] at heq
  simp only [← Matrix.mul_assoc, steinbergBasis_mul_inv, Matrix.one_mul] at heq
  exact steinbergRep_injective (Subtype.ext heq)

/-- Every nontrivial element of `SL_w(ZMod 2)` is non-scalar over `ZMod 2`. -/
theorem sl_zmod2_not_scalar {w : ℕ} {σ : Matrix.SpecialLinearGroup (Fin w) (ZMod 2)}
    (hσ : σ ≠ 1) (c : ZMod 2) :
    σ.val ≠ c • (1 : Matrix (Fin w) (Fin w) (ZMod 2)) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact absurd (Subtype.ext (Matrix.ext fun i => Fin.elim0 i)) hσ
  · intro h
    have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl
    · have hdet := σ.property
      rw [h, zero_smul, Matrix.det_zero] at hdet
      exact absurd hdet (by decide)
    · exact hσ (Subtype.ext (by simpa only [one_smul, Matrix.SpecialLinearGroup.coe_one] using h))

/-- Every nontrivial element of `SL₂(𝔽₄)` maps under `steinbergRepF2` to a non-scalar matrix
over `ZMod 2`. -/
theorem steinbergRepF2_not_scalar {g : GF4.SL2} (hg : g ≠ 1) (c : ZMod 2) :
    (steinbergRepF2 g).val ≠ c • (1 : Matrix (Fin 4) (Fin 4) (ZMod 2)) :=
  sl_zmod2_not_scalar (fun h => hg (steinbergRepF2_injective (h.trans (map_one _).symm))) c

/-- `(steinbergRepF2 involutionT0).1.trace = 0` in `ZMod 2`. -/
theorem trace_steinbergRepF2_involutionT0 : (steinbergRepF2 involutionT0).val.trace = 0 := by decide

/-- `(steinbergRepF2 sigmaSL2).1.trace = 1` in `ZMod 2`. -/
theorem trace_steinbergRepF2_sigmaSL2 : (steinbergRepF2 sigmaSL2).val.trace = 1 := by decide

/-! ### Section 5: Sharp minimum faithful representation dimension triad for `SL₂(𝔽₄)` -/

/-- **Sharp minimum faithful dimension lower bound over fields of characteristic `≠ 2`:**
for any field `K` with `2 ≠ 0` (including `ℝ`, `ℚ`, `ℂ`, and odd prime fields `𝔽_p`) and any
`w ≤ 2`, there is no injective group homomorphism `SL₂(𝔽₄) →* GL_w(K)`. Together with
`Cslib.GF4.icosahedralRepSL2`, this establishes `w = 3` as the exact minimum over `ℝ`. -/
theorem not_exists_injective_hom_sl2GF4_gl_of_char_ne_two
    (K : Type*) [Field K] [NeZero (2 : K)] (w : ℕ) (hw : w ≤ 2) :
    ¬ ∃ φ : GF4.SL2 →* Matrix.GeneralLinearGroup (Fin w) K, Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  match w, hw, φ, hφ with
  | 0, _, φ, hφ =>
    exact involutionT0_ne_one (hφ (Units.ext (Matrix.ext fun i => Fin.elim0 i)))
  | 1, _, φ, hφ =>
    refine (by decide : sigmaSL2 * involutionT0 ≠ involutionT0 * sigmaSL2) (hφ (Units.ext ?_))
    ext i j
    fin_cases i
    fin_cases j
    simp only [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
    exact mul_comm _ _
  | 2, _, φ, hφ =>
    let t₂ : GF4.SL2 := ⟨!![1, omega; 0, 1], by decide⟩
    let t₃ : GF4.SL2 := ⟨!![1, omegaSq; 0, 1], by decide⟩
    let d : GF4.SL2 := ⟨!![omega, 0; 0, omegaSq], by decide⟩
    have hc1 : d * involutionT0 * d⁻¹ = t₃ := mul_inv_eq_iff_eq_mul.mpr (Subtype.ext (by decide))
    have hc2 : d * t₃ * d⁻¹ = t₂ := mul_inv_eq_iff_eq_mul.mpr (Subtype.ext (by decide))
    let detHom : GF4.SL2 →* Kˣ := Matrix.GeneralLinearGroup.det.comp φ
    have hdet13 : detHom t₃ = detHom involutionT0 := by
      rw [← hc1, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    have hdet23 : detHom t₂ = detHom t₃ := by
      rw [← hc2, map_mul, map_mul, map_inv, mul_inv_cancel_comm]
    have hdet2 : detHom t₂ = 1 := by
      have h := congrArg detHom (Subtype.ext (by decide) : involutionT0 * t₂ = t₃)
      rw [map_mul, hdet13] at h
      exact mul_left_cancel (h.trans (mul_one _).symm)
    have hneg (g : GF4.SL2) (hne : g ≠ 1) (hsq : g * g = 1) (hdet : detHom g = 1) :
        (φ g).val = -1 := by
      let m : Matrix.SpecialLinearGroup (Fin 2) K := ⟨(φ g).val, congrArg Units.val hdet⟩
      have hm : m ^ 2 = 1 := Subtype.ext (by
        rw [sq, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
        exact congrArg Units.val (by rw [← map_mul, hsq, map_one] : φ g * φ g = 1))
      rcases (Cslib.RepresentationTheory.SL2CentralInvolution.eq_one_or_neg_one_of_sq_eq_one
          (NeZero.ne (2 : K)) m).mp hm with h1 | hm1
      · exact absurd (hφ ((Units.ext (congrArg Subtype.val h1)).trans (map_one φ).symm)) hne
      · exact congrArg Subtype.val hm1
    have h1 := hneg involutionT0 involutionT0_ne_one involutionT0_mul_self
      (hdet13.symm.trans (hdet23.symm.trans hdet2))
    have h2 := hneg t₂
      (fun h => absurd (congrFun (congrFun (congrArg Subtype.val h) 0) 1) (by decide))
      (Subtype.ext (by decide)) hdet2
    exact (fun h => absurd (congrFun (congrFun (congrArg Subtype.val h) 0) 1) (by decide))
      (hφ (Units.ext (h1.trans h2.symm)))
  | _ + 3, hw, _, _ => omega

/-- **Sharp minimum faithful dimension lower bound over `𝔽₂ = ZMod 2`:**
for every `w ≤ 3`, there is no injective group homomorphism `SL₂(𝔽₄) →* GL_w(ZMod 2)` (since
`orderOf sigmaSL2 = 5`, while `|GL_w(ZMod 2)| ∈ {1, 1, 6, 168}` is never divisible by `5`).
Together with `Cslib.GF4.steinbergRepF2`, this establishes `w = 4` as the exact minimum over
`𝔽₂`. -/
theorem not_exists_injective_hom_sl2GF4_gl_zmod2 (w : ℕ) (hw : w ≤ 3) :
    ¬ ∃ φ : GF4.SL2 →* Matrix.GeneralLinearGroup (Fin w) (ZMod 2), Function.Injective φ := by
  rintro ⟨φ, hφ⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hdvd : 5 ∣ Fintype.card (Matrix.GeneralLinearGroup (Fin w) (ZMod 2)) := by
    rw [← orderOf_eq_prime (by decide : sigmaSL2 ^ 5 = 1) (by decide),
      ← orderOf_injective φ hφ sigmaSL2]
    exact orderOf_dvd_card
  rw [← Nat.card_eq_fintype_card, Matrix.card_GL_field] at hdvd
  rcases w with _ | _ | _ | _ | w' <;> first | exact absurd hdvd (by decide) | omega

end GF4

end Cslib
