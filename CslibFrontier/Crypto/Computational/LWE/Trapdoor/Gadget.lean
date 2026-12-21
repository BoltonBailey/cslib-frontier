/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Homomorphic.GSW.Gadget
public import CslibFrontier.Crypto.Computational.Lattice.QaryKernel
public import CslibFrontier.Crypto.Computational.LWE.Decoding
public import Mathlib.LinearAlgebra.Matrix.Block
import CslibFrontier.Foundations.Data.Nat.Bitwise.CommonPrefix

/-!
# Micciancio–Peikert primitive gadget matrices, short bases, and gadget inversion

This module formalizes the power-of-two primitive gadget construction of
[Micciancio and Peikert, Section 4, Theorem 4.1 and Proposition 4.2][MicciancioPeikert2012]
at modulus `q = 2 ^ w`, reusing the binary decomposition and recomposition operations from
`Cslib.Crypto.Homomorphic.GSW` (`GSW.bitDecomp`, `GSW.bitCompose`, `GSW.powersOfTwo`) and the
half-modulus bit decoder `LWE.decode` from `Cslib.Crypto.LWE`:

1. **Primitive gadget vector and matrix (`gadgetVector`, `gadgetMatrix`):**
   The geometric vector `g = (1, 2, …, 2 ^ (w - 1)) ∈ (ZMod (2 ^ w)) ^ w` (Equation 4.1) and
   its block-diagonal tensor expansion `G = I_ι ⊗ gᵀ : Matrix ι (ι × Fin w) (ZMod (2 ^ w))`.
   Multiplication by `G` on the right is `GSW.bitCompose` (`gadgetMatrix_mulVec`), and
   multiplication on the left is `GSW.powersOfTwo` (`vecMul_gadgetMatrix`).
2. **Deterministic syndrome decomposition (`scalarDecomp`, `gadgetDecomp`, `gadgetDecompMatrix`):**
   Lifting `GSW.bitDecomp` to `{0, 1}`-valued integer vectors gives a right inverse to
   `f_G(x) = G x mod 2 ^ w` (`gadgetMatrix_mulVec_gadgetDecomp`,
   `gadgetMatrix_mul_gadgetDecompMatrix`), establishing that `G` is primitive
   (`gadgetMatrix_surjective`).
3. **Kernel lattice `Λ^⊥(gᵀ)` and `Λ^⊥(G)` and the explicit short matrix `S_w` (`scalarBasis`,
   `gadgetBasis`):**
   For `q = 2 ^ w`, the lower-bidiagonal integer matrix `S_w ∈ ℤ^{w × w}` with `2` on the diagonal
   and `-1` on the subdiagonal (Section 4.1, Proposition 4.2) has columns in `Λ^⊥(gᵀ)`
   (`gadgetVector_vecMul_scalarBasis`), determinant `2 ^ w` (`det_scalarBasis`), generates
   `Λ^⊥(gᵀ)` (`scalarBasis_generates`), and has entry magnitudes at most `2`
   (`natAbs_scalarBasis_le_two`) and squared Euclidean column norm at most `5`
   (`sum_sq_scalarBasis_col_le_five`). Its block-diagonal sum `S = I_ι ⊗ S_w` (`gadgetBasis`)
   satisfies `G S ≡ 0 (mod 2 ^ w)` (`gadgetMatrix_mul_gadgetBasis`), `det S = (2 ^ w) ^ |ι|`
   (`det_gadgetBasis`), generates `Λ^⊥(G)` (`gadgetBasis_generates`), and satisfies the same
   column norm bounds. The Gram–Schmidt identity `S̃_w = 2 I` is not formalized here.
4. **Deterministic `g_G`-inversion (`invertScalar`, `invertGadget`):**
   The iterative nearest-plane algorithm of Section 4.1 recovers `s` from
   `g_G(s, e) = sᵀ G + eᵀ mod 2 ^ w` whenever every integer error coordinate satisfies
   `4 * (e p).natAbs < 2 ^ w` (`invertScalar_correct`, `invertGadget_gadgetLWE`). The paper
   allows every `e_i ∈ [-q/4, q/4)`; the hypothesis here excludes only the endpoint `-q/4`.

General (non-power-of-two) moduli from Section 4.2 and randomized discrete-Gaussian preimage
sampling over cosets of `Λ^⊥(G)` are not formalized here.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.gadgetVector`, `Cslib.Crypto.LWE.Trapdoor.gadgetMatrix`: the
  primitive gadget vector `g` and matrix `G = I_ι ⊗ gᵀ` over `ZMod (2 ^ w)`.
* `Cslib.Crypto.LWE.Trapdoor.scalarDecomp`, `Cslib.Crypto.LWE.Trapdoor.gadgetDecomp`,
  `Cslib.Crypto.LWE.Trapdoor.gadgetDecompMatrix`: binary `{0, 1}`-valued integer decompositions.
* `Cslib.Crypto.LWE.Trapdoor.InScalarKernel`: membership in `Λ^⊥(gᵀ)`; membership in `Λ^⊥(A)`
  is the shared `Cslib.Crypto.InKernelLattice`.
* `Cslib.Crypto.LWE.Trapdoor.scalarBasis`, `Cslib.Crypto.LWE.Trapdoor.gadgetBasis`: the explicit
  short kernel matrix `S_w` generating `Λ^⊥(gᵀ)` and block matrix `S = I_ι ⊗ S_w` generating
  `Λ^⊥(G)`.
* `Cslib.Crypto.LWE.Trapdoor.gadgetLWE`, `Cslib.Crypto.LWE.Trapdoor.invertScalarAux`,
  `Cslib.Crypto.LWE.Trapdoor.invertScalar`, `Cslib.Crypto.LWE.Trapdoor.invertGadget`: the
  gadget LWE map `g_G(s, e) = sᵀ G + eᵀ` and its iterative Section 4.1 inversion algorithm.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.gadgetMatrix_mulVec`,
  `Cslib.Crypto.LWE.Trapdoor.vecMul_gadgetMatrix`: bridges to `GSW.bitCompose` and
  `GSW.powersOfTwo`.
* `Cslib.Crypto.LWE.Trapdoor.gadgetVector_dotProduct_scalarDecomp`,
  `Cslib.Crypto.LWE.Trapdoor.gadgetMatrix_mulVec_gadgetDecomp`,
  `Cslib.Crypto.LWE.Trapdoor.gadgetMatrix_mul_gadgetDecompMatrix`,
  `Cslib.Crypto.LWE.Trapdoor.gadgetMatrix_surjective`: deterministic right-inversion of `f_G`
  and primitivity of `G`.
* `Cslib.Crypto.LWE.Trapdoor.gadgetVector_vecMul_scalarBasis`,
  `Cslib.Crypto.LWE.Trapdoor.det_scalarBasis`,
  `Cslib.Crypto.LWE.Trapdoor.scalarBasis_generates`,
  `Cslib.Crypto.LWE.Trapdoor.sum_sq_scalarBasis_col_le_five`,
  `Cslib.Crypto.LWE.Trapdoor.gadgetMatrix_mul_gadgetBasis`,
  `Cslib.Crypto.LWE.Trapdoor.det_gadgetBasis`,
  `Cslib.Crypto.LWE.Trapdoor.gadgetBasis_generates`,
  `Cslib.Crypto.LWE.Trapdoor.sum_sq_gadgetBasis_col_le_five`: `det S_w = 2 ^ w`,
  `det S = (2 ^ w) ^ |ι|`, kernel generation (`S_w` for `Λ^⊥(gᵀ)`, `S` for `Λ^⊥(G)`), and
  Euclidean column length `≤ √5` for both `S_w` and `S` (Theorem 4.1 / Proposition 4.2).
* `Cslib.Crypto.LWE.Trapdoor.invertScalar_correct`,
  `Cslib.Crypto.LWE.Trapdoor.invertGadget_gadgetLWE`: exact inversion of `g_G(s, e)` under
  `4 * (e p).natAbs < 2 ^ w` (Theorem 4.1 / Section 4.1).

## References

* [D. Micciancio and C. Peikert, *Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller*,
  Section 4][MicciancioPeikert2012]; numbering follows IACR ePrint 2011/501.
-/

@[expose] public section

namespace Cslib.Crypto.LWE.Trapdoor

open Cslib.Crypto.Homomorphic
open scoped BigOperators Matrix

variable {ι ρ κ : Type*}

/-! ### Primitive gadget vector and matrix -/

/-- The geometric gadget vector `g = (1, 2, 4, …, 2 ^ (w - 1))` over `ZMod (2 ^ w)`
([MicciancioPeikert2012], Equation 4.1). -/
def gadgetVector (w : ℕ) : Fin w → ZMod (2 ^ w) :=
  fun j => 2 ^ j.val

@[simp] theorem gadgetVector_apply (w : ℕ) (j : Fin w) :
    gadgetVector w j = 2 ^ j.val := rfl

/-- The primitive gadget matrix `G = I_ι ⊗ gᵀ` over `ZMod (2 ^ w)`
([MicciancioPeikert2012], Section 4): row `i` has `gadgetVector w` in block `i` and zeros
elsewhere. -/
def gadgetMatrix (w : ℕ) [DecidableEq ι] : Matrix ι (ι × Fin w) (ZMod (2 ^ w)) :=
  fun i p => if i = p.1 then gadgetVector w p.2 else 0

@[simp] theorem gadgetMatrix_apply (w : ℕ) [DecidableEq ι] (i : ι) (p : ι × Fin w) :
    gadgetMatrix w i p = if i = p.1 then 2 ^ p.2.val else 0 := rfl

theorem gadgetMatrix_apply_same (w : ℕ) [DecidableEq ι] (i : ι) (j : Fin w) :
    gadgetMatrix w i (i, j) = 2 ^ j.val := by
  simp

theorem gadgetMatrix_apply_ne (w : ℕ) [DecidableEq ι] {i i' : ι} (h : i ≠ i') (j : Fin w) :
    gadgetMatrix w i (i', j) = 0 := by
  simp [h]

/-- Right-multiplying `gadgetMatrix w` by a vector is `GSW.bitCompose w`. -/
theorem gadgetMatrix_mulVec [Fintype ι] [DecidableEq ι] (w : ℕ)
    (v : ι × Fin w → ZMod (2 ^ w)) :
    gadgetMatrix w *ᵥ v = GSW.bitCompose w v := by
  funext i
  simp [Matrix.mulVec, dotProduct, GSW.bitCompose, Fintype.sum_prod_type,
    Finset.sum_ite_irrel, mul_comm]

/-- Left-multiplying `gadgetMatrix w` by a row vector `s` is `GSW.powersOfTwo w s`. -/
theorem vecMul_gadgetMatrix [Fintype ι] [DecidableEq ι] (w : ℕ)
    (s : ι → ZMod (2 ^ w)) :
    s ᵥ* gadgetMatrix w = GSW.powersOfTwo w s := by
  funext ⟨i, j⟩
  simp only [Matrix.vecMul, dotProduct, gadgetMatrix_apply, GSW.powersOfTwo,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_comm]

/-- Multiplying a matrix on the right by `(gadgetMatrix w)ᵀ` recomposes its rows via
`GSW.recomposeMatrix w`. -/
theorem mul_gadgetMatrix_transpose [Fintype ι] [DecidableEq ι] (w : ℕ)
    (C : Matrix ρ (ι × Fin w) (ZMod (2 ^ w))) :
    C * (gadgetMatrix w)ᵀ = GSW.recomposeMatrix w C := by
  ext r i
  simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    mul_comm, GSW.recomposeMatrix] using congrFun (gadgetMatrix_mulVec w (C r)) i

/-! ### Deterministic gadget decomposition (`G⁻¹` for `f_G`) -/

/-- Binary decomposition of a single residue `u ∈ ZMod (2 ^ w)` into `{0, 1}` integer digits,
least significant bit first ([MicciancioPeikert2012], Section 4). -/
def scalarDecomp (w : ℕ) (u : ZMod (2 ^ w)) : Fin w → ℤ :=
  fun j => (u.val.testBit j.val).toNat

/-- Binary decomposition of a syndrome vector `u : ι → ZMod (2 ^ w)` into `{0, 1}` integer
digits, reusing `GSW.bitDecomp` ([MicciancioPeikert2012], Section 4). -/
def gadgetDecomp (w : ℕ) (u : ι → ZMod (2 ^ w)) : ι × Fin w → ℤ :=
  fun p => (GSW.bitDecomp w u p).toNat

/-- Binary decomposition of a matrix `U : Matrix ι κ (ZMod (2 ^ w))` column-by-column into a
`{0, 1}` integer matrix `W` satisfying `G * W ≡ U (mod 2 ^ w)`. -/
def gadgetDecompMatrix (w : ℕ) (U : Matrix ι κ (ZMod (2 ^ w))) : Matrix (ι × Fin w) κ ℤ :=
  fun p k => gadgetDecomp w (fun i => U i k) p

theorem gadgetDecomp_eq_scalarDecomp (w : ℕ) (u : ι → ZMod (2 ^ w)) (p : ι × Fin w) :
    gadgetDecomp w u p = scalarDecomp w (u p.1) p.2 := rfl

theorem scalarDecomp_nonneg (w : ℕ) (u : ZMod (2 ^ w)) (j : Fin w) :
    0 ≤ scalarDecomp w u j :=
  Int.natCast_nonneg _

theorem scalarDecomp_le_one (w : ℕ) (u : ZMod (2 ^ w)) (j : Fin w) :
    scalarDecomp w u j ≤ 1 :=
  Int.ofNat_le.mpr (Bool.toNat_le _)

theorem natAbs_scalarDecomp_le_one (w : ℕ) (u : ZMod (2 ^ w)) (j : Fin w) :
    (scalarDecomp w u j).natAbs ≤ 1 :=
  Bool.toNat_le _

theorem gadgetDecomp_nonneg (w : ℕ) (u : ι → ZMod (2 ^ w)) (p : ι × Fin w) :
    0 ≤ gadgetDecomp w u p :=
  Int.natCast_nonneg _

theorem gadgetDecomp_le_one (w : ℕ) (u : ι → ZMod (2 ^ w)) (p : ι × Fin w) :
    gadgetDecomp w u p ≤ 1 :=
  Int.ofNat_le.mpr (Bool.toNat_le _)

theorem natAbs_gadgetDecomp_le_one (w : ℕ) (u : ι → ZMod (2 ^ w)) (p : ι × Fin w) :
    (gadgetDecomp w u p).natAbs ≤ 1 :=
  Bool.toNat_le _

theorem natAbs_gadgetDecompMatrix_le_one (w : ℕ) (U : Matrix ι κ (ZMod (2 ^ w)))
    (p : ι × Fin w) (k : κ) :
    (gadgetDecompMatrix w U p k).natAbs ≤ 1 :=
  Bool.toNat_le _

/-- `gadgetDecomp w` is a deterministic right inverse of `f_G(x) = G x mod 2 ^ w`:
`G *ᵥ gadgetDecomp w u = u` ([MicciancioPeikert2012], Section 4). -/
@[simp] theorem gadgetMatrix_mulVec_gadgetDecomp [Fintype ι] [DecidableEq ι] (w : ℕ)
    (u : ι → ZMod (2 ^ w)) :
    gadgetMatrix w *ᵥ (Int.cast ∘ gadgetDecomp w u) = u := by
  simp [gadgetMatrix_mulVec, Function.comp_def, gadgetDecomp]

/-- `scalarDecomp w` is a deterministic right inverse of `x ↦ ⟨g, x⟩ mod 2 ^ w`. -/
@[simp] theorem gadgetVector_dotProduct_scalarDecomp (w : ℕ) (u : ZMod (2 ^ w)) :
    gadgetVector w ⬝ᵥ (Int.cast ∘ scalarDecomp w u) = u := by
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, gadgetDecomp_eq_scalarDecomp] using
    congrFun (gadgetMatrix_mulVec_gadgetDecomp (ι := Unit) w fun _ => u) ()

/-- Matrix form of gadget right-inversion: `G * gadgetDecompMatrix w U = U` modulo `2 ^ w`. -/
@[simp] theorem gadgetMatrix_mul_gadgetDecompMatrix [Fintype ι] [DecidableEq ι] (w : ℕ)
    (U : Matrix ι κ (ZMod (2 ^ w))) :
    gadgetMatrix w * (gadgetDecompMatrix w U).map Int.cast = U :=
  Matrix.ext fun i k => congrFun (gadgetMatrix_mulVec_gadgetDecomp w fun r => U r k) i

/-- The gadget matrix `G` is primitive ([MicciancioPeikert2012], Section 4): its integer column
combinations span `(ZMod (2 ^ w)) ^ ι`. -/
theorem gadgetMatrix_surjective [Fintype ι] [DecidableEq ι] (w : ℕ) :
    Function.Surjective (fun x : ι × Fin w → ℤ => gadgetMatrix w *ᵥ (Int.cast ∘ x)) :=
  fun u => ⟨gadgetDecomp w u, gadgetMatrix_mulVec_gadgetDecomp w u⟩

/-! ### Kernel lattice `Λ^⊥(gᵀ)`, `Λ^⊥(G)` and the explicit short basis `S_w` -/

/-- Membership in the scalar gadget kernel lattice
`Λ^⊥(gᵀ) = { z ∈ ℤ ^ w : ⟨g, z⟩ ≡ 0 (mod 2 ^ w) }`
([MicciancioPeikert2012], Section 4). -/
def InScalarKernel (w : ℕ) (z : Fin w → ℤ) : Prop :=
  gadgetVector w ⬝ᵥ (Int.cast ∘ z) = 0

/-- The matrix `S_w ∈ ℤ ^ {w × w}` that generates `Λ^⊥(gᵀ)` for `q = 2 ^ w`
([MicciancioPeikert2012], Section 4.1 and Proposition 4.2): `2` on the diagonal, `-1` on the first
subdiagonal, and `0` elsewhere. -/
def scalarBasis (w : ℕ) : Matrix (Fin w) (Fin w) ℤ :=
  fun i j => if i.val = j.val then 2 else if i.val = j.val + 1 then -1 else 0

@[simp] theorem scalarBasis_self (w : ℕ) (i : Fin w) :
    scalarBasis w i i = 2 := by
  simp [scalarBasis]

theorem scalarBasis_eq_zero_of_lt {w : ℕ} {i j : Fin w} (hij : i < j) :
    scalarBasis w i j = 0 := by
  simp [scalarBasis, Nat.ne_of_lt hij, Nat.ne_of_lt (Nat.lt_succ_of_lt hij)]

theorem scalarBasis_isLowerTriangular (w : ℕ) :
    (scalarBasis w).IsLowerTriangular := fun _ _ => scalarBasis_eq_zero_of_lt

/-- `det(S_w) = 2 ^ w` ([MicciancioPeikert2012], Section 4.1). -/
@[simp] theorem det_scalarBasis (w : ℕ) :
    (scalarBasis w).det = 2 ^ w := by
  simp [Matrix.det_of_isLowerTriangular _ (scalarBasis_isLowerTriangular w)]

/-- Every entry of `S_w` has magnitude at most `2`. -/
theorem natAbs_scalarBasis_le_two (w : ℕ) (i j : Fin w) :
    (scalarBasis w i j).natAbs ≤ 2 := by
  simp only [scalarBasis]
  split_ifs <;> decide

private theorem sum_scalarBasis_col {M : Type*} [AddCommMonoid M] (w : ℕ) (j : Fin w)
    (f : Fin w → ℤ → M) (hf0 : ∀ i, f i 0 = 0) :
    (∑ i : Fin w, f i (scalarBasis w i j)) =
      if hj : j.val + 1 < w then f j 2 + f ⟨j.val + 1, hj⟩ (-1) else f j 2 := by
  have hterm (i : Fin w) : f i (scalarBasis w i j) =
      (if i = j then f i 2 else 0) + (if i.val = j.val + 1 then f i (-1) else 0) := by
    simp only [scalarBasis, Fin.ext_iff]
    split_ifs <;> first | omega | simp [hf0]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.val + 1, hj⟩] <;> simp_all [Fin.ext_iff]
  · simp [show ∀ i : Fin w, i.val ≠ j.val + 1 from fun i h => hj (h ▸ i.isLt)]

/-- Every column of `S_w` belongs to `Λ^⊥(gᵀ)` ([MicciancioPeikert2012], Section 4.1). -/
theorem scalarBasis_col_inScalarKernel (w : ℕ) (j : Fin w) :
    InScalarKernel w (fun i => scalarBasis w i j) := by
  dsimp only [InScalarKernel, dotProduct, Function.comp_apply]
  rw [sum_scalarBasis_col w j (fun i (z : ℤ) => gadgetVector w i * (z : ZMod (2 ^ w))) (by simp)]
  split_ifs with hj
  · simp [pow_succ]
  · rw [gadgetVector_apply, Int.cast_ofNat, ← pow_succ, show j.val + 1 = w by omega]
    exact_mod_cast CharP.cast_eq_zero (ZMod (2 ^ w)) (2 ^ w)

/-- Matrix form of `gᵀ S_w ≡ 0 (mod 2 ^ w)` ([MicciancioPeikert2012], Section 4.1). -/
@[simp] theorem gadgetVector_vecMul_scalarBasis (w : ℕ) :
    gadgetVector w ᵥ* (scalarBasis w).map Int.cast = 0 :=
  funext (scalarBasis_col_inScalarKernel w)

/-- Every column of `S_w` has squared Euclidean length at most `5` (`‖S_w‖ ≤ √5`,
[MicciancioPeikert2012], Proposition 4.2). -/
theorem sum_sq_scalarBasis_col_le_five (w : ℕ) (j : Fin w) :
    (∑ i : Fin w, (scalarBasis w i j) ^ 2) ≤ 5 := by
  rw [sum_scalarBasis_col w j (fun _ z => z ^ 2) (fun _ => by simp)]
  split_ifs <;> decide

/-- The block-diagonal matrix `S = I_ι ⊗ S_w`, the short basis generating `Λ^⊥(G)` for `q = 2 ^ w`
([MicciancioPeikert2012], Section 4 and Theorem 4.1). -/
def gadgetBasis (w : ℕ) [DecidableEq ι] : Matrix (ι × Fin w) (ι × Fin w) ℤ :=
  fun p q => if p.1 = q.1 then scalarBasis w p.2 q.2 else 0

@[simp] theorem gadgetBasis_apply (w : ℕ) [DecidableEq ι] (p q : ι × Fin w) :
    gadgetBasis w p q = if p.1 = q.1 then scalarBasis w p.2 q.2 else 0 := rfl

/-- Every entry of `S = I_ι ⊗ S_w` has magnitude at most `2`. -/
theorem natAbs_gadgetBasis_le_two [DecidableEq ι] (w : ℕ) (p q : ι × Fin w) :
    (gadgetBasis w p q).natAbs ≤ 2 := by
  by_cases h : p.1 = q.1 <;> simp [gadgetBasis, h, natAbs_scalarBasis_le_two]

/-- `G * S ≡ 0 (mod 2 ^ w)` ([MicciancioPeikert2012], Section 4, Theorem 4.1). -/
@[simp] theorem gadgetMatrix_mul_gadgetBasis [Fintype ι] [DecidableEq ι] (w : ℕ) :
    gadgetMatrix (ι := ι) w * (gadgetBasis (ι := ι) w).map (Int.cast : ℤ → ZMod (2 ^ w)) = 0 := by
  ext i ⟨i', j⟩
  have h := scalarBasis_col_inScalarKernel w j
  simp only [InScalarKernel, dotProduct, gadgetVector_apply, Function.comp_apply] at h
  simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_irrel, h]

/-- Every column of `gadgetBasis w` belongs to `Λ^⊥(G)`. -/
theorem gadgetBasis_col_inKernelLattice [Fintype ι] [DecidableEq ι] (w : ℕ) (q : ι × Fin w) :
    InKernelLattice (gadgetMatrix (ι := ι) w) (fun p => gadgetBasis w p q) :=
  funext fun i => congrFun (congrFun (gadgetMatrix_mul_gadgetBasis (ι := ι) w) i) q

/-- Every column of `S = I_ι ⊗ S_w` has squared Euclidean length at most `5` (`‖S‖ ≤ √5`,
[MicciancioPeikert2012], Theorem 4.1 and Proposition 4.2). -/
theorem sum_sq_gadgetBasis_col_le_five [Fintype ι] [DecidableEq ι] (w : ℕ) (q : ι × Fin w) :
    (∑ p : ι × Fin w, (gadgetBasis w p q) ^ 2) ≤ 5 := by
  rcases q with ⟨i, j⟩
  simpa [Fintype.sum_prod_type, apply_ite (· ^ 2), Finset.sum_ite_irrel] using
    sum_sq_scalarBasis_col_le_five w j

/-- Determinant of the block-diagonal gadget basis: `det S = (2 ^ w) ^ |ι|`. -/
@[simp] theorem det_gadgetBasis [Fintype ι] [DecidableEq ι] (w : ℕ) :
    (gadgetBasis (ι := ι) w).det = (2 ^ w : ℤ) ^ Fintype.card ι := by
  rw [← Matrix.det_reindex_self (Equiv.prodComm ι (Fin w)),
    show (gadgetBasis (ι := ι) w).reindex _ _ = Matrix.blockDiagonal (fun _ : ι => scalarBasis w)
      from Matrix.ext fun ⟨_, _⟩ ⟨_, _⟩ => by simp [Matrix.blockDiagonal_apply],
    Matrix.det_blockDiagonal]
  simp

/-- The explicit integer basis `scalarBasis w` generates all of `Λ^⊥(gᵀ)`. -/
theorem scalarBasis_generates (w : ℕ) {z : Fin w → ℤ} (hz : InScalarKernel w z) :
    ∃ x : Fin w → ℤ, scalarBasis w *ᵥ x = z := by
  suffices ∀ {z : Fin w → ℤ}, (2 : ℤ) ^ w ∣ ∑ i : Fin w, (2 : ℤ) ^ i.val * z i →
      ∃ x : Fin w → ℤ, scalarBasis w *ᵥ x = z from
    this <| by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ i : Fin w, (2 : ℤ) ^ i.val * z i)
        (2 ^ w)).mp (by simpa [InScalarKernel, dotProduct] using hz)
  clear z hz
  induction w with
  | zero => exact fun _ => ⟨Fin.elim0, funext fun i => i.elim0⟩
  | succ w ih =>
    intro z hdvd
    rw [Fin.sum_univ_succ] at hdvd
    obtain ⟨x₀, hx₀⟩ : (2 : ℤ) ∣ z 0 :=
      (dvd_add_left (Finset.dvd_sum fun (i : Fin w) _ =>
        dvd_mul_of_dvd_left (dvd_pow_self 2 i.val.succ_ne_zero) _)).mp <|
        (dvd_pow_self (2 : ℤ) w.succ_ne_zero).trans (by simpa using hdvd)
    obtain ⟨x', hx'⟩ := ih (z := fun i => z i.succ + if i.val = 0 then x₀ else 0) <| by
      cases w with
      | zero => simp
      | succ w =>
        refine (Int.mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp ?_
        rw [← pow_succ']
        simpa [hx₀, Finset.mul_sum, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← pow_succ',
          Fin.sum_univ_succ, add_comm, add_left_comm] using hdvd
    refine ⟨Fin.cons x₀ x', funext (Fin.cases ?_ fun k => ?_)⟩
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, scalarBasis, hx₀]
    · have hk := congrFun hx' k
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        scalarBasis, Fin.val_zero, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, Nat.add_right_cancel_iff] at hk ⊢
      split_ifs <;> simp_all

/-- The block-diagonal basis `gadgetBasis w` generates all of `Λ^⊥(G)`. -/
theorem gadgetBasis_generates [Fintype ι] [DecidableEq ι] (w : ℕ)
    {z : ι × Fin w → ℤ} (hz : InKernelLattice (gadgetMatrix (ι := ι) w) z) :
    ∃ x : ι × Fin w → ℤ, gadgetBasis w *ᵥ x = z := by
  have hblock (i : ι) : InScalarKernel w (fun j => z (i, j)) := by
    simpa [InScalarKernel, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul,
      Finset.sum_ite_irrel] using congrFun hz i
  choose xb hxb using fun i => scalarBasis_generates w (hblock i)
  refine ⟨fun p => xb p.1 p.2, funext fun ⟨i, j⟩ => ?_⟩
  simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul, Finset.sum_ite_irrel] using
    congrFun (hxb i) j

/-! ### Deterministic `g_G`-inversion (`Theorem 4.1`, `Section 4.1`) -/

/-- The gadget LWE evaluation `g_G(s, e) = sᵀ G + eᵀ mod 2 ^ w`
([MicciancioPeikert2012], Theorem 4.1). -/
def gadgetLWE [Fintype ι] [DecidableEq ι] (w : ℕ)
    (s : ι → ZMod (2 ^ w)) (e : ι × Fin w → ℤ) : ι × Fin w → ZMod (2 ^ w) :=
  s ᵥ* gadgetMatrix w + (Int.cast ∘ e)

@[simp] theorem gadgetLWE_apply [Fintype ι] [DecidableEq ι] (w : ℕ)
    (s : ι → ZMod (2 ^ w)) (e : ι × Fin w → ℤ) (p : ι × Fin w) :
    gadgetLWE w s e p = 2 ^ p.2.val * s p.1 + (e p : ZMod (2 ^ w)) := by
  simp [gadgetLWE, vecMul_gadgetMatrix, GSW.powersOfTwo]

/-- Iterative recovery of the low `l` binary digits of `s` from `b = s · gᵀ + eᵀ mod 2 ^ w`
([MicciancioPeikert2012], Section 4.1). At step `l < w`, coordinate `w - 1 - l` determines bit `l`
via `LWE.decode w`. -/
def invertScalarAux (w : ℕ) (b : Fin w → ZMod (2 ^ w)) : ℕ → ℕ
  | 0 => 0
  | l + 1 =>
    let acc := invertScalarAux w b l
    if h : l < w then
      let idx : Fin w := ⟨w - 1 - l, by omega⟩
      let bit := LWE.decode w (b idx - 2 ^ idx.val * (acc : ZMod (2 ^ w)))
      acc + bit.toNat * 2 ^ l
    else acc

/-- Recover `s ∈ ZMod (2 ^ w)` from `b = s · gᵀ + eᵀ mod 2 ^ w`
([MicciancioPeikert2012], Section 4.1). -/
def invertScalar (w : ℕ) (b : Fin w → ZMod (2 ^ w)) : ZMod (2 ^ w) :=
  (invertScalarAux w b w : ZMod (2 ^ w))

/-- Recover the secret vector `s : ι → ZMod (2 ^ w)` from `b = sᵀ G + eᵀ mod 2 ^ w` by applying
`invertScalar w` independently to each `w`-coordinate block
([MicciancioPeikert2012], Section 4). -/
def invertGadget (w : ℕ) (b : ι × Fin w → ZMod (2 ^ w)) : ι → ZMod (2 ^ w) :=
  fun i => invertScalar w (fun j => b (i, j))

private theorem shifted_sub_mod_eq (w l : ℕ) (hl : l < w) (s : ZMod (2 ^ w)) :
    (2 : ZMod (2 ^ w)) ^ (w - 1 - l) * s -
        (2 : ZMod (2 ^ w)) ^ (w - 1 - l) * ((s.val % 2 ^ l : ℕ) : ZMod (2 ^ w)) =
      ((s.val.testBit l).toNat : ZMod (2 ^ w)) * 2 ^ (w - 1) := by
  have hc : s = (s.val % 2 ^ l : ℕ) + (((s.val.testBit l).toNat : ZMod (2 ^ w)) * 2 ^ l +
      2 ^ (l + 1) * (s.val / 2 ^ (l + 1) : ℕ)) := by
    have h := Nat.mod_two_pow_succ_testBit s.val l ▸ (Nat.mod_add_div s.val (2 ^ (l + 1))).symm
    simpa [ZMod.natCast_zmod_val, add_assoc] using congrArg (Nat.cast (R := ZMod (2 ^ w))) h
  rw [← mul_sub, sub_eq_of_eq_add' hc, mul_add, mul_left_comm, ← pow_add,
    show w - 1 - l + l = w - 1 by omega, ← mul_assoc, ← pow_add,
    show w - 1 - l + (l + 1) = w by omega,
    show (2 : ZMod (2 ^ w)) ^ w = 0 by exact_mod_cast CharP.cast_eq_zero (ZMod (2 ^ w)) (2 ^ w),
    zero_mul, add_zero]

private theorem invertScalarAux_eq_mod (w : ℕ) (s : ZMod (2 ^ w)) (e : Fin w → ℤ)
    (he : ∀ j : Fin w, 4 * (e j).natAbs < 2 ^ w) (l : ℕ) (hl : l ≤ w) :
    invertScalarAux w (fun j => 2 ^ j.val * s + (e j : ZMod (2 ^ w))) l = s.val % 2 ^ l := by
  induction l with
  | zero => simp [invertScalarAux, Nat.mod_one]
  | succ l ih =>
    have hlw : l < w := Nat.lt_of_succ_le hl
    simp only [invertScalarAux, hlw, ↓reduceDIte, ih hlw.le]
    rw [add_sub_right_comm, shifted_sub_mod_eq w l hlw s,
      ← Int.cast_natCast (s.val.testBit l).toNat, ← Int.cast_ofNat 2, ← Int.cast_pow,
      ← Int.cast_mul, ← Int.cast_add,
      LWE.decode_eq_of_error (by omega) _ _ (he _), ← Nat.mod_two_pow_succ_testBit]

/-- Iterative scalar gadget inversion recovers `s` whenever `4 * (e j).natAbs < 2 ^ w` for every
coordinate `j` ([MicciancioPeikert2012], Section 4.1, "Inversion"; the paper's condition
`e_j ∈ [-q/4, q/4)` also admits `e_j = -q/4`). -/
@[simp] theorem invertScalar_correct (w : ℕ) (s : ZMod (2 ^ w)) (e : Fin w → ℤ)
    (he : ∀ j : Fin w, 4 * (e j).natAbs < 2 ^ w) :
    invertScalar w (fun j => 2 ^ j.val * s + (e j : ZMod (2 ^ w))) = s := by
  rw [invertScalar, invertScalarAux_eq_mod w s e he w le_rfl,
    Nat.mod_eq_of_lt (ZMod.val_lt s), ZMod.natCast_zmod_val]

/-- Blockwise gadget inversion recovers `s` from `g_G(s, e) = sᵀ G + eᵀ mod 2 ^ w` whenever
`4 * (e p).natAbs < 2 ^ w` for every coordinate `p : ι × Fin w`
([MicciancioPeikert2012], Theorem 4.1 and Section 4.1). -/
@[simp] theorem invertGadget_gadgetLWE [Fintype ι] [DecidableEq ι] (w : ℕ)
    (s : ι → ZMod (2 ^ w)) (e : ι × Fin w → ℤ)
    (he : ∀ p : ι × Fin w, 4 * (e p).natAbs < 2 ^ w) :
    invertGadget w (gadgetLWE w s e) = s :=
  funext fun i => by
    simpa only [invertGadget, gadgetLWE_apply] using
      invertScalar_correct w (s i) (fun j => e (i, j)) (fun j => he (i, j))

end Cslib.Crypto.LWE.Trapdoor
