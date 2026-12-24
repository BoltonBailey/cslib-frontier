/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan, OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, bilinear complexity: finite tensors, restrictions and rank)

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import CslibFrontier.Tactic.SumRing

/-!
# Finite tensors, restrictions and rank

A tensor of order three over a commutative semiring `R` with finite index types `X`, `Y`, `Z` is
given by its structure constants `T : X → Y → Z → R` (`Cslib.Tensor`). It is the bilinear map
`Tensor.bil T A B = fun z => ∑ x, ∑ y, T x y z * A x * B y`, with `A` and `B` the coefficient lists
of the two inputs. This is the model of bilinear computation of
[Bürgisser, Clausen and Shokrollahi][BurgisserClausenShokrollahi1997], Chapter 14, and the
selected products of [Pass][Pass2026], Definition 2.1, in which the monomials of a shape are
replaced by their index sets.

A *restriction* of `S` by the matrices `α`, `β`, `γ` (`Tensor.restrict`) computes `T` from `S`
by linear encoding of the two inputs and linear decoding of the output
(`Tensor.bil_restrict`): `T.bil A B = γ *ᵥ S.bil (α *ᵥ A) (β *ᵥ B)`. This is a polynomial
packing of one target by one source in the sense of [Pass][Pass2026], Definition 2.2. The
*rank* of `T` is at most `r` (`Tensor.Rank`) when `T` is a restriction of the unit tensor
`unit r`, the `r` independent scalar multiplications: a bilinear algorithm with `r`
multiplications.

Restrictions compose (`Tensor.restrict_restrict`), and they are compatible with the tensor
product `Tensor.tprod` and its finite form `Tensor.tprodPi`, with the direct sum `Tensor.dsum` and
the shared-left sum `Tensor.slSum`, with the three leg exchanges `Tensor.swap12`,
`Tensor.swap23`, `Tensor.swap13`, and with reindexing by equivalences `Tensor.reindex`. These are
the elementary operations on packings of [Pass][Pass2026], Observation 2.5 and Lemmas 2.7–2.10,
in which renaming the variables of a shape is reindexing.

Matrix multiplication of `p × q` by `q × r` matrices is the tensor `Tensor.mm p q r`.

## Main definitions

* `Cslib.Tensor`, `Cslib.Tensor.bil`: tensors and their bilinear maps.
* `Cslib.Tensor.restrict`, `Cslib.Tensor.IsRestriction`: restriction by three matrices.
* `Cslib.Tensor.unit`, `Cslib.Tensor.Rank`: the unit tensor and rank bounds.
* `Cslib.Tensor.mm`: the matrix multiplication tensor.
* `Cslib.Tensor.tprod`, `Cslib.Tensor.tprodPi`, `Cslib.Tensor.tpow`: tensor products.
* `Cslib.Tensor.dsum`, `Cslib.Tensor.slSum`: direct sums and shared-left sums of a family.
* `Cslib.Tensor.swap12`, `Cslib.Tensor.swap23`, `Cslib.Tensor.swap13`, `Cslib.Tensor.reindex`.

## Main results

* `Cslib.Tensor.bil_restrict`: a restriction computes its target by encoding and decoding.
* `Cslib.Tensor.restrict_restrict`, `Cslib.Tensor.IsRestriction.trans`: composition.
* `Cslib.Tensor.IsRestriction.tprod`, `Cslib.Tensor.IsRestriction.tprodPi`,
  `Cslib.Tensor.IsRestriction.dsum`, `Cslib.Tensor.IsRestriction.swap12`,
  `Cslib.Tensor.IsRestriction.swap23`, `Cslib.Tensor.IsRestriction.swap13`,
  `Cslib.Tensor.isRestriction_reindex`, `Cslib.Tensor.isRestriction_padTensor`,
  `Cslib.Tensor.isRestriction_of_padTensor`: closure of restriction.
* `Cslib.Tensor.isRestriction_dsum_comp`, `Cslib.Tensor.isRestriction_slSum_comp`,
  `Cslib.Tensor.isRestriction_dsum_const_of_card_le`: deleting, reordering and adding summands.
* `Cslib.Tensor.tprod_comm`, `Cslib.Tensor.tprod_assoc`, `Cslib.Tensor.tprod_dsum`,
  `Cslib.Tensor.dsum_dsum`, `Cslib.Tensor.swap12_dsum`, `Cslib.Tensor.tprod_tprod_tprod_comm`:
  rearrangements, as equalities up to reindexing ([Pass][Pass2026], Lemma 2.10).
* `Cslib.Tensor.swap12_mm`, `Cslib.Tensor.swap12_unit`, `Cslib.Tensor.swap13_mm`,
  `Cslib.Tensor.tprod_mm_mm`,
  `Cslib.Tensor.isRestriction_mm_tprod_swaps`, `Cslib.Tensor.isRestriction_mm_of_le_rect`,
  `Cslib.Tensor.isRestriction_mm_of_le`, `Cslib.Tensor.isRestriction_mm_mul_dsum`,
  `Cslib.Tensor.isRestriction_mm_pow_tpow`: role exchanges, products, padding, block-packing, and
  powers of matrix multiplication.
* `Cslib.Tensor.Rank.add`, `Cslib.Tensor.Rank.tprod`, `Cslib.Tensor.Rank.dsum`,
  `Cslib.Tensor.rank_mm`: rank bounds.
* `Cslib.Tensor.mul_mul_le_of_rank_mm`: sharpness of the naive algorithm
  when `1` has no additive inverse.
* `Cslib.Tensor.rank_seven_mm_two_iff`: a seven-product algorithm exists exactly when
  `1` has an additive inverse.
* `Cslib.Tensor.Rank.restrictScalars`: descending a tensor rank decomposition over a finite
  extension of degree `d` costs at most `d²` ([OpenAI2026MatrixExponentNineFourths], §2.4).
* `Cslib.Tensor.Rank.rank_flattening_submatrix_le`, `Cslib.Tensor.mm_output_minor`,
  `Cslib.Tensor.mul_le_of_rank_mm`, `Cslib.Tensor.mul_self_le_of_rank_mm`: flattening lower
  bounds for matrix multiplication.

## References

* [P. Bürgisser, M. Clausen, M. A. Shokrollahi, *Algebraic Complexity
  Theory*][BurgisserClausenShokrollahi1997], Chapter 14
* [OpenAI, *The matrix multiplication exponent is nine
  fourths*][OpenAI2026MatrixExponentNineFourths], §2.4
* [R. Pass, *Matrix Multiplication from Polynomial Packings*][Pass2026], §2
-/

@[expose] public section

namespace Cslib

/-- A tensor of order three over `R` with index types `X`, `Y` and `Z`, by its structure
constants. -/
abbrev Tensor (R X Y Z : Type*) := X → Y → Z → R

namespace Tensor

open Matrix Finset

variable {R R' : Type*} {X Y Z X' Y' Z' X'' Y'' Z'' : Type*}

/-! ### Structural operations -/

section Structural

/-- The entries of a tensor, mapped by `f`. -/
def map (f : R → R') (T : Tensor R X Y Z) : Tensor R' X Y Z :=
  fun x y z => f (T x y z)

@[simp] theorem map_apply (f : R → R') (T : Tensor R X Y Z) (x : X) (y : Y) (z : Z) :
    map f T x y z = f (T x y z) :=
  rfl

/-- **A nonzero tensor has a nonzero coefficient.** -/
theorem exists_apply_ne_zero [Zero R] {T : Tensor R X Y Z} (h : T ≠ 0) :
    ∃ x y z, T x y z ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp h
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hx
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hy
  exact ⟨x, y, z, hz⟩

/-- Exchange the two input legs. -/
def swap12 (T : Tensor R X Y Z) : Tensor R Y X Z := fun y x z => T x y z

/-- Exchange the right input leg and the output leg. -/
def swap23 (T : Tensor R X Y Z) : Tensor R X Z Y := fun x z y => T x y z

/-- Exchange the left input leg and the output leg. -/
def swap13 (T : Tensor R X Y Z) : Tensor R Z Y X := fun z y x => T x y z

@[simp] theorem swap12_apply (T : Tensor R X Y Z) (y : Y) (x : X) (z : Z) :
    swap12 T y x z = T x y z := rfl

@[simp] theorem swap23_apply (T : Tensor R X Y Z) (x : X) (z : Z) (y : Y) :
    swap23 T x z y = T x y z := rfl

@[simp] theorem swap13_apply (T : Tensor R X Y Z) (z : Z) (y : Y) (x : X) :
    swap13 T z y x = T x y z := rfl

@[simp] theorem swap12_swap12 (T : Tensor R X Y Z) : swap12 (swap12 T) = T := rfl

@[simp] theorem swap23_swap23 (T : Tensor R X Y Z) : swap23 (swap23 T) = T := rfl

@[simp] theorem swap13_swap13 (T : Tensor R X Y Z) : swap13 (swap13 T) = T := rfl

/-- Reindex a tensor along equivalences of its index types. -/
def reindex (e₁ : X ≃ X') (e₂ : Y ≃ Y') (e₃ : Z ≃ Z') (T : Tensor R X Y Z) : Tensor R X' Y' Z' :=
  fun x' y' z' => T (e₁.symm x') (e₂.symm y') (e₃.symm z')

@[simp] theorem reindex_apply (e₁ : X ≃ X') (e₂ : Y ≃ Y') (e₃ : Z ≃ Z') (T : Tensor R X Y Z)
    (x' : X') (y' : Y') (z' : Z') :
    reindex e₁ e₂ e₃ T x' y' z' = T (e₁.symm x') (e₂.symm y') (e₃.symm z') :=
  rfl

@[simp] theorem reindex_refl (T : Tensor R X Y Z) :
    reindex (Equiv.refl X) (Equiv.refl Y) (Equiv.refl Z) T = T :=
  rfl

theorem reindex_reindex (e₁ : X ≃ X') (e₂ : Y ≃ Y') (e₃ : Z ≃ Z') (f₁ : X' ≃ X'') (f₂ : Y' ≃ Y'')
    (f₃ : Z' ≃ Z'') (T : Tensor R X Y Z) :
    reindex f₁ f₂ f₃ (reindex e₁ e₂ e₃ T) = reindex (e₁.trans f₁) (e₂.trans f₂) (e₃.trans f₃) T :=
  rfl

@[simp] theorem reindex_symm_reindex (e₁ : X ≃ X') (e₂ : Y ≃ Y') (e₃ : Z ≃ Z')
    (T : Tensor R X Y Z) : reindex e₁.symm e₂.symm e₃.symm (reindex e₁ e₂ e₃ T) = T :=
  funext fun _ => funext fun _ => funext fun _ => by simp

/-- The tensor product of two tensors, on product index types. -/
def tprod [Mul R] (T : Tensor R X Y Z) (T' : Tensor R X' Y' Z') :
    Tensor R (X × X') (Y × Y') (Z × Z') :=
  fun x y z => T x.1 y.1 z.1 * T' x.2 y.2 z.2

@[simp] theorem tprod_apply [Mul R] (T : Tensor R X Y Z) (T' : Tensor R X' Y' Z') (x : X × X')
    (y : Y × Y') (z : Z × Z') : tprod T T' x y z = T x.1 y.1 z.1 * T' x.2 y.2 z.2 :=
  rfl

/-- The tensor product of a finite family of tensors on common index types, on function
index types. -/
def tprodPi [CommMonoid R] {ι : Type*} [Fintype ι] (T : ι → Tensor R X Y Z) :
    Tensor R (ι → X) (ι → Y) (ι → Z) :=
  fun x y z => ∏ i, T i (x i) (y i) (z i)

@[simp] theorem tprodPi_apply [CommMonoid R] {ι : Type*} [Fintype ι] (T : ι → Tensor R X Y Z)
    (x : ι → X) (y : ι → Y) (z : ι → Z) : tprodPi T x y z = ∏ i, T i (x i) (y i) (z i) :=
  rfl

/-- The `d`-th tensor power. -/
def tpow [CommMonoid R] (d : ℕ) (T : Tensor R X Y Z) :
    Tensor R (Fin d → X) (Fin d → Y) (Fin d → Z) :=
  tprodPi fun _ => T

@[simp] theorem tpow_apply [CommMonoid R] (d : ℕ) (T : Tensor R X Y Z) (x : Fin d → X)
    (y : Fin d → Y) (z : Fin d → Z) : tpow d T x y z = ∏ i, T (x i) (y i) (z i) :=
  rfl

/-- Exchanging the first two legs commutes with tensor powers. -/
@[simp] theorem swap12_tpow [CommMonoid R] (d : ℕ) (T : Tensor R X Y Z) :
    swap12 (tpow d T) = tpow d (swap12 T) :=
  rfl

/-- The direct sum of a family of tensors: block diagonal on all three legs. -/
def dsum [Zero R] {ι : Type*} [DecidableEq ι] (G : ι → Tensor R X Y Z) :
    Tensor R (ι × X) (ι × Y) (ι × Z) :=
  fun x y z => if x.1 = y.1 ∧ y.1 = z.1 then G x.1 x.2 y.2 z.2 else 0

/-- The shared-left sum of a family of tensors with a common left leg: block diagonal on the
right input and output legs, the same left input for every summand. -/
def slSum [Zero R] {ι : Type*} [DecidableEq ι] (G : ι → Tensor R X Y Z) :
    Tensor R X (ι × Y) (ι × Z) :=
  fun x y z => if y.1 = z.1 then G y.1 x y.2 z.2 else 0

@[simp] theorem dsum_apply [Zero R] {ι : Type*} [DecidableEq ι] (G : ι → Tensor R X Y Z)
    (x : ι × X) (y : ι × Y) (z : ι × Z) :
    dsum G x y z = if x.1 = y.1 ∧ y.1 = z.1 then G x.1 x.2 y.2 z.2 else 0 :=
  rfl

@[simp] theorem slSum_apply [Zero R] {ι : Type*} [DecidableEq ι] (G : ι → Tensor R X Y Z) (x : X)
    (y : ι × Y) (z : ι × Z) : slSum G x y z = if y.1 = z.1 then G y.1 x y.2 z.2 else 0 :=
  rfl

/-- Exchanging the right input and output legs of a shared-left sum exchanges them in every
summand. -/
theorem swap23_slSum [Zero R] {ι : Type*} [DecidableEq ι] (G : ι → Tensor R X Y Z) :
    swap23 (slSum G) = slSum fun i => swap23 (G i) := by
  ext x ⟨i, z⟩ ⟨j, y⟩
  grind [swap23_apply, slSum_apply]

/-- The unit tensor `⟨n⟩`: `n` independent scalar multiplications. -/
def unit [Zero R] [One R] (n : ℕ) : Tensor R (Fin n) (Fin n) (Fin n) :=
  fun i j k => if i = j ∧ j = k then 1 else 0

@[simp] theorem unit_apply [Zero R] [One R] (n : ℕ) (i j k : Fin n) :
    unit n i j k = (if i = j ∧ j = k then 1 else 0 : R) :=
  rfl

/-- The unit tensor is invariant under exchanging the first two legs. -/
@[simp] theorem swap12_unit [Zero R] [One R] (n : ℕ) :
    swap12 (unit n : Tensor R _ _ _) = unit n := by
  funext i j k
  simp only [swap12_apply, unit_apply]
  exact if_congr (by grind) rfl rfl

/-- The matrix multiplication tensor `⟨p, q, r⟩`: multiply a `p × q` matrix by a `q × r`
matrix. The left input is indexed by `(i, j)`, the right by `(j, k)`, the output by `(i, k)`. -/
def mm [Zero R] [One R] (p q r : ℕ) :
    Tensor R (Fin p × Fin q) (Fin q × Fin r) (Fin p × Fin r) :=
  fun a b c => if a.1 = c.1 ∧ a.2 = b.1 ∧ b.2 = c.2 then 1 else 0

@[simp] theorem mm_apply [Zero R] [One R] (p q r : ℕ) (a : Fin p × Fin q) (b : Fin q × Fin r)
    (c : Fin p × Fin r) :
    mm p q r a b c = (if a.1 = c.1 ∧ a.2 = b.1 ∧ b.2 = c.2 then 1 else 0 : R) :=
  rfl

/-- `n` independent copies of `T` are its tensor product with `unit n`. -/
theorem dsum_const [MulZeroOneClass R] (n : ℕ) (T : Tensor R X Y Z) :
    dsum (fun _ : Fin n => T) = tprod (unit n) T := by
  ext
  simp only [dsum_apply, tprod_apply, unit_apply, ite_mul, one_mul, zero_mul]


/-- Zero-pad `T : Tensor R (Fin a) (Fin b) (Fin c)` into `Fin a' × Fin b' × Fin c'`. -/
def padTensor [Zero R] {a b c : ℕ} (a' b' c' : ℕ) (T : Tensor R (Fin a) (Fin b) (Fin c)) :
    Tensor R (Fin a') (Fin b') (Fin c') :=
  fun x y z =>
    if hx : x.val < a then
      if hy : y.val < b then
        if hz : z.val < c then T ⟨x.val, hx⟩ ⟨y.val, hy⟩ ⟨z.val, hz⟩ else 0
      else 0
    else 0

@[simp] theorem padTensor_apply [Zero R] {a b c : ℕ} (a' b' c' : ℕ)
    (T : Tensor R (Fin a) (Fin b) (Fin c)) (x : Fin a') (y : Fin b') (z : Fin c') :
    padTensor a' b' c' T x y z =
      if hx : x.val < a then
        if hy : y.val < b then
          if hz : z.val < c then T ⟨x.val, hx⟩ ⟨y.val, hy⟩ ⟨z.val, hz⟩ else 0
        else 0
      else 0 :=
  rfl

@[simp] theorem padTensor_self [Zero R] {a b c : ℕ} (T : Tensor R (Fin a) (Fin b) (Fin c)) :
    padTensor a b c T = T := by
  funext x y z
  simp only [padTensor_apply, x.isLt, y.isLt, z.isLt, ↓reduceDIte, Fin.eta]

theorem map_padTensor [Zero R] [Zero R'] (f : R → R') (hf : f 0 = 0) {a b c : ℕ} (a' b' c' : ℕ)
    (T : Tensor R (Fin a) (Fin b) (Fin c)) :
    (padTensor a' b' c' T).map f = padTensor a' b' c' (T.map f) := by
  funext x y z
  simp only [map_apply, padTensor_apply]
  split_ifs <;> simp only [hf]


end Structural

/-! ### Bilinear maps and restrictions -/

section Semiring

variable [CommSemiring R]

/-- The bilinear map of a tensor on coefficient lists. -/
def bil [Fintype X] [Fintype Y] (T : Tensor R X Y Z) (A : X → R) (B : Y → R) : Z → R :=
  fun z => ∑ x, ∑ y, T x y z * A x * B y

/-- The bilinear map of the unit tensor is coordinatewise multiplication. -/
theorem bil_unit {r : ℕ} (u w : Fin r → R) (ν : Fin r) :
    (unit r : Tensor R _ _ _).bil u w ν = u ν * w ν := by
  simp [Tensor.bil, unit_apply, ite_and, ite_mul, Finset.sum_ite_eq']

/-- **Restriction** of `S` along the encoders `α`, `β` and the decoder `γ`:
`T x y z = ∑ α x' x * β y' y * γ z z' * S x' y' z'`. -/
def restrict [Fintype X'] [Fintype Y'] [Fintype Z'] (α : Matrix X' X R) (β : Matrix Y' Y R)
    (γ : Matrix Z Z' R) (S : Tensor R X' Y' Z') : Tensor R X Y Z :=
  fun x y z => ∑ x', ∑ y', ∑ z', α x' x * β y' y * γ z z' * S x' y' z'

/-- `T` is a restriction of `S`: a bilinear algorithm computes `T` from one evaluation of `S`. -/
def IsRestriction [Fintype X'] [Fintype Y'] [Fintype Z'] (T : Tensor R X Y Z)
    (S : Tensor R X' Y' Z') : Prop :=
  ∃ (α : Matrix X' X R) (β : Matrix Y' Y R) (γ : Matrix Z Z' R), restrict α β γ S = T

/-- The inclusion matrix of a map `f : X → X'`: the column `x` is the unit vector at `f x`. -/
def incl [DecidableEq X'] (f : X → X') : Matrix X' X R :=
  Matrix.of fun x' x => if f x = x' then 1 else 0

@[simp] theorem incl_apply [DecidableEq X'] (f : X → X') (x' : X') (x : X) :
    (incl f : Matrix X' X R) x' x = if f x = x' then 1 else 0 :=
  rfl

/-- The inclusion of the identity is the identity matrix. -/
theorem incl_id [DecidableEq X] : (incl id : Matrix X X R) = 1 :=
  Matrix.ext fun _ _ => by simp [Matrix.one_apply, eq_comm]

/-- Restriction computes the bilinear map of `T` from the bilinear map of `S`: encode the inputs
by `α` and `β`, evaluate `S`, decode by `γ`. -/
theorem bil_restrict [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] [Fintype Z']
    (α : Matrix X' X R) (β : Matrix Y' Y R) (γ : Matrix Z Z' R) (S : Tensor R X' Y' Z')
    (A : X → R) (B : Y → R) :
    (restrict α β γ S).bil A B = γ *ᵥ S.bil (α *ᵥ A) (β *ᵥ B) := by
  funext z
  sum_ring [bil, restrict, Matrix.mulVec, dotProduct]

/-- Two tensors with the same bilinear map are equal. -/
theorem ext_of_bil [Fintype X] [Fintype Y] {T T' : Tensor R X Y Z}
    (h : ∀ A B, T.bil A B = T'.bil A B) : T = T' := by
  classical
  funext x y z
  simpa [bil, Pi.single_apply, mul_ite] using congrFun (h (Pi.single x 1) (Pi.single y 1)) z

/-- Restriction is linear in the source tensor. -/
theorem restrict_add [Fintype X'] [Fintype Y'] [Fintype Z'] (α : Matrix X' X R) (β : Matrix Y' Y R)
    (γ : Matrix Z Z' R) (S S' : Tensor R X' Y' Z') :
    restrict α β γ (S + S') = restrict α β γ S + restrict α β γ S' :=
  funext fun _ => funext fun _ => funext fun _ => by
    simp only [restrict, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Restriction is linear in the source tensor. -/
theorem restrict_smul [Fintype X'] [Fintype Y'] [Fintype Z'] (α : Matrix X' X R) (β : Matrix Y' Y R)
    (γ : Matrix Z Z' R) (c : R) (S : Tensor R X' Y' Z') :
    restrict α β γ (c • S) = c • restrict α β γ S := by
  funext
  sum_ring [restrict, Pi.smul_apply]

/-- Restriction by identity matrices is the identity. -/
theorem restrict_one [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] (S : Tensor R X Y Z) : restrict 1 1 1 S = S :=
  by
    funext _ _ _
    simp [restrict, Matrix.one_apply, ite_mul, mul_ite]

/-- **Composition of restrictions**: the matrices multiply. -/
theorem restrict_restrict [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X''] [Fintype Y'']
    [Fintype Z''] (α : Matrix X' X R) (β : Matrix Y' Y R) (γ : Matrix Z Z' R)
    (α' : Matrix X'' X' R) (β' : Matrix Y'' Y' R) (γ' : Matrix Z' Z'' R)
    (U : Tensor R X'' Y'' Z'') :
    restrict α β γ (restrict α' β' γ' U) = restrict (α' * α) (β' * β) (γ * γ') U := by
  funext
  sum_ring [restrict, Matrix.mul_apply]

/-- A tensor is a restriction of itself. -/
theorem IsRestriction.refl [Fintype X] [Fintype Y] [Fintype Z] (T : Tensor R X Y Z) :
    IsRestriction T T := by
  classical
  exact ⟨1, 1, 1, restrict_one T⟩

/-- Restrictions compose. -/
theorem IsRestriction.trans [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X''] [Fintype Y'']
    [Fintype Z''] {T : Tensor R X Y Z} {S : Tensor R X' Y' Z'} {U : Tensor R X'' Y'' Z''}
    (hT : IsRestriction T S) (hS : IsRestriction S U) : IsRestriction T U := by
  obtain ⟨α, β, γ, rfl⟩ := hT
  obtain ⟨α', β', γ', rfl⟩ := hS
  exact ⟨_, _, _, (restrict_restrict α β γ α' β' γ' U).symm⟩

/-! ### Leg exchanges and reindexing of restrictions -/

/-- Exchanging the inputs of a restriction exchanges the encoders. -/
theorem swap12_restrict [Fintype X'] [Fintype Y'] [Fintype Z'] (α : Matrix X' X R)
    (β : Matrix Y' Y R) (γ : Matrix Z Z' R) (S : Tensor R X' Y' Z') :
    swap12 (restrict α β γ S) = restrict β α γ (swap12 S) := by
  funext
  sum_ring [swap12_apply, restrict]

/-- Exchanging the right input and the output of a restriction transposes the right encoder and
the decoder and exchanges them (the transposition principle). -/
theorem swap23_restrict [Fintype X'] [Fintype Y'] [Fintype Z'] (α : Matrix X' X R)
    (β : Matrix Y' Y R) (γ : Matrix Z Z' R) (S : Tensor R X' Y' Z') :
    swap23 (restrict α β γ S) = restrict α γᵀ βᵀ (swap23 S) := by
  funext
  sum_ring [swap23_apply, restrict, Matrix.transpose_apply]

/-- Exchanging the left input and the output of a restriction transposes the left encoder and
the decoder and exchanges them. -/
theorem swap13_restrict [Fintype X'] [Fintype Y'] [Fintype Z'] (α : Matrix X' X R)
    (β : Matrix Y' Y R) (γ : Matrix Z Z' R) (S : Tensor R X' Y' Z') :
    swap13 (restrict α β γ S) = restrict γᵀ β αᵀ (swap13 S) := by
  funext
  sum_ring [swap13_apply, restrict, Matrix.transpose_apply]

theorem IsRestriction.swap12 [Fintype X'] [Fintype Y'] [Fintype Z'] {T : Tensor R X Y Z}
    {S : Tensor R X' Y' Z'} (h : IsRestriction T S) : IsRestriction (swap12 T) (swap12 S) := by
  obtain ⟨α, β, γ, rfl⟩ := h
  exact ⟨β, α, γ, (swap12_restrict α β γ S).symm⟩

theorem IsRestriction.swap23 [Fintype X'] [Fintype Y'] [Fintype Z'] {T : Tensor R X Y Z}
    {S : Tensor R X' Y' Z'} (h : IsRestriction T S) : IsRestriction (swap23 T) (swap23 S) := by
  obtain ⟨α, β, γ, rfl⟩ := h
  exact ⟨α, γᵀ, βᵀ, (swap23_restrict α β γ S).symm⟩

theorem IsRestriction.swap13 [Fintype X'] [Fintype Y'] [Fintype Z'] {T : Tensor R X Y Z}
    {S : Tensor R X' Y' Z'} (h : IsRestriction T S) : IsRestriction (swap13 T) (swap13 S) := by
  obtain ⟨α, β, γ, rfl⟩ := h
  exact ⟨γᵀ, β, αᵀ, (swap13_restrict α β γ S).symm⟩

/-- Restriction along inclusion matrices is precomposition with the maps. -/
theorem restrict_incl [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X']
    [DecidableEq Y'] [DecidableEq Z'] (f : X → X') (g : Y → Y') (h : Z → Z')
    (S : Tensor R X' Y' Z') :
    restrict (incl f) (incl g) (incl h)ᵀ S = fun x y z => S (f x) (g y) (h z) := by
  funext
  simp [restrict, ite_mul, mul_ite]

/-- A reindexed tensor is a restriction of the original, by permutation matrices. -/
theorem isRestriction_reindex [Fintype X] [Fintype Y] [Fintype Z] (e₁ : X ≃ X') (e₂ : Y ≃ Y')
    (e₃ : Z ≃ Z') (T : Tensor R X Y Z) : IsRestriction (reindex e₁ e₂ e₃ T) T := by
  classical
  exact ⟨incl e₁.symm, incl e₂.symm, (incl e₃.symm)ᵀ, restrict_incl _ _ _ T⟩

/-- A tensor is a restriction of its reindexing. -/
theorem isRestriction_of_reindex [Fintype X'] [Fintype Y'] [Fintype Z'] (e₁ : X ≃ X')
    (e₂ : Y ≃ Y') (e₃ : Z ≃ Z') (T : Tensor R X Y Z) :
    IsRestriction T (reindex e₁ e₂ e₃ T) := by
  simpa using isRestriction_reindex e₁.symm e₂.symm e₃.symm (reindex e₁ e₂ e₃ T)

/-- Restriction transfers along reindexings of the source. -/
theorem IsRestriction.reindex_source [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X'']
    [Fintype Y''] [Fintype Z''] {T : Tensor R X Y Z} {S : Tensor R X' Y' Z'} (e₁ : X' ≃ X'')
    (e₂ : Y' ≃ Y'') (e₃ : Z' ≃ Z'') (h : IsRestriction T S) :
    IsRestriction T (reindex e₁ e₂ e₃ S) :=
  h.trans (isRestriction_of_reindex e₁ e₂ e₃ S)

/-- Reindexing a restriction reindexes the target-side indices of its matrices. -/
theorem reindex_restrict [Fintype X'] [Fintype Y'] [Fintype Z'] (α : Matrix X' X R)
    (β : Matrix Y' Y R) (γ : Matrix Z Z' R) (S : Tensor R X' Y' Z') (e₁ : X ≃ X'') (e₂ : Y ≃ Y'')
    (e₃ : Z ≃ Z'') :
    reindex e₁ e₂ e₃ (restrict α β γ S) =
      restrict (α.submatrix id e₁.symm) (β.submatrix id e₂.symm) (γ.submatrix e₃.symm id) S :=
  rfl

/-- Restriction transfers along reindexings of the target. -/
theorem IsRestriction.reindex_target [Fintype X'] [Fintype Y'] [Fintype Z'] {T : Tensor R X Y Z}
    {S : Tensor R X' Y' Z'} (e₁ : X ≃ X'') (e₂ : Y ≃ Y'') (e₃ : Z ≃ Z'') (h : IsRestriction T S) :
    IsRestriction (reindex e₁ e₂ e₃ T) S := by
  obtain ⟨α, β, γ, rfl⟩ := h
  exact ⟨_, _, _, (reindex_restrict α β γ S e₁ e₂ e₃).symm⟩

/-! ### Tensor products of restrictions -/

open scoped Kronecker in
/-- Restriction is compatible with tensor products: the matrices multiply as Kronecker
products. -/
theorem restrict_tprod [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X''] [Fintype Y'']
    [Fintype Z''] (α : Matrix X' X R) (β : Matrix Y' Y R) (γ : Matrix Z Z' R)
    (S : Tensor R X' Y' Z') {X₂ Y₂ Z₂ : Type*} (α' : Matrix X'' X₂ R) (β' : Matrix Y'' Y₂ R)
    (γ' : Matrix Z₂ Z'' R) (S' : Tensor R X'' Y'' Z'') :
    tprod (restrict α β γ S) (restrict α' β' γ' S') =
      restrict (α ⊗ₖ α') (β ⊗ₖ β') (γ ⊗ₖ γ') (tprod S S') := by
  ext ⟨x, x₂⟩ ⟨y, y₂⟩ ⟨z, z₂⟩
  sum_ring [tprod_apply, restrict, Fintype.sum_prod_type, Matrix.kronecker_apply]

theorem IsRestriction.tprod [Fintype X'] [Fintype Y'] [Fintype Z'] [Fintype X''] [Fintype Y'']
    [Fintype Z''] {X₂ Y₂ Z₂ : Type*} {T : Tensor R X Y Z} {S : Tensor R X' Y' Z'}
    {T' : Tensor R X₂ Y₂ Z₂} {S' : Tensor R X'' Y'' Z''} (h : IsRestriction T S)
    (h' : IsRestriction T' S') : IsRestriction (tprod T T') (tprod S S') := by
  obtain ⟨α, β, γ, rfl⟩ := h
  obtain ⟨α', β', γ', rfl⟩ := h'
  exact ⟨_, _, _, (restrict_tprod α β γ S α' β' γ' S').symm⟩

/-- The Kronecker product of a family of matrices, on function index types. -/
def piKronecker {ι : Type*} [Fintype ι] (α : ι → Matrix X' X R) : Matrix (ι → X') (ι → X) R :=
  Matrix.of fun x' x => ∏ i, α i (x' i) (x i)

@[simp] theorem piKronecker_apply {ι : Type*} [Fintype ι] (α : ι → Matrix X' X R) (x' : ι → X')
    (x : ι → X) : piKronecker α x' x = ∏ i, α i (x' i) (x i) :=
  rfl

/-- Matrix multiplication distributes through `piKronecker` over finite index families. -/
theorem piKronecker_mul {ι Y Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype Y]
    (α : ι → Matrix X Y R) (β : ι → Matrix Y Z R) :
    piKronecker α * piKronecker β = piKronecker (fun i => α i * β i) := by
  ext x z
  simp only [Matrix.mul_apply, piKronecker_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun i y => α i (x i) y * β i y (z i)).symm

/-- `piKronecker` of identity matrices is the identity matrix. -/
theorem piKronecker_one {ι : Type*} [Fintype ι] [DecidableEq X] :
    piKronecker (fun _ : ι => (1 : Matrix X X R)) = 1 := by
  ext x y
  simp only [piKronecker_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    simp only [h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Restriction is compatible with finite tensor products. -/
theorem restrict_tprodPi {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype X'] [Fintype Y']
    [Fintype Z'] (α : ι → Matrix X' X R) (β : ι → Matrix Y' Y R) (γ : ι → Matrix Z Z' R)
    (S : ι → Tensor R X' Y' Z') :
    tprodPi (fun i => restrict (α i) (β i) (γ i) (S i)) =
      restrict (piKronecker α) (piKronecker β) (piKronecker γ) (tprodPi S) := by
  funext x y z
  simp only [tprodPi_apply, restrict, piKronecker_apply, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.prod_mul_distrib]

theorem IsRestriction.tprodPi {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype X'] [Fintype Y']
    [Fintype Z'] {T : ι → Tensor R X Y Z} {S : ι → Tensor R X' Y' Z'}
    (h : ∀ i, IsRestriction (T i) (S i)) : IsRestriction (tprodPi T) (tprodPi S) := by
  choose α β γ hαβγ using h
  exact ⟨piKronecker α, piKronecker β, piKronecker γ, by rw [← restrict_tprodPi, funext hαβγ]⟩

theorem IsRestriction.tpow [Fintype X'] [Fintype Y'] [Fintype Z'] {T : Tensor R X Y Z}
    {S : Tensor R X' Y' Z'} (h : IsRestriction T S) (d : ℕ) :
    IsRestriction (tpow d T) (tpow d S) :=
  IsRestriction.tprodPi fun _ => h

/-- The tensor product of two finite tensor products is a finite tensor product over the sum of
the index types. -/
theorem tprod_tprodPi {ι κ : Type*} [Fintype ι] [Fintype κ] (T : ι → Tensor R X Y Z)
    (T' : κ → Tensor R X Y Z) :
    tprod (tprodPi T) (tprodPi T') =
      reindex (Equiv.sumArrowEquivProdArrow ι κ X) (Equiv.sumArrowEquivProdArrow ι κ Y)
        (Equiv.sumArrowEquivProdArrow ι κ Z) (tprodPi (Sum.elim T T')) := by
  funext x y z
  simp [Fintype.prod_sum_type, Equiv.sumArrowEquivProdArrow]

/-- A finite tensor product reindexed along a bijection of the index set. -/
theorem tprodPi_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (T : ι → Tensor R X Y Z) :
    tprodPi (T ∘ e) =
      reindex (Equiv.arrowCongr e.symm (Equiv.refl X)) (Equiv.arrowCongr e.symm (Equiv.refl Y))
        (Equiv.arrowCongr e.symm (Equiv.refl Z)) (tprodPi T) := by
  funext x y z
  simp only [tprodPi_apply, reindex_apply, Function.comp_apply, Equiv.arrowCongr_symm,
    Equiv.symm_symm, Equiv.refl_symm]
  exact Fintype.prod_equiv e _ _ fun k => by simp [Equiv.arrowCongr]

/-! ### Direct sums and shared-left sums of restrictions -/

/-- The block diagonal matrix of a family of matrices. -/
def blockDiag {ι : Type*} [DecidableEq ι] (M : ι → Matrix X' X R) :
    Matrix (ι × X') (ι × X) R :=
  Matrix.of fun x' x => if x'.1 = x.1 then M x.1 x'.2 x.2 else 0

@[simp] theorem blockDiag_apply {ι : Type*} [DecidableEq ι] (M : ι → Matrix X' X R)
    (x' : ι × X') (x : ι × X) : blockDiag M x' x = if x'.1 = x.1 then M x.1 x'.2 x.2 else 0 :=
  rfl

/-- Restriction is compatible with direct sums, by block diagonal matrices. -/
theorem restrict_dsum {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype X'] [Fintype Y']
    [Fintype Z'] (α : ι → Matrix X' X R) (β : ι → Matrix Y' Y R) (γ : ι → Matrix Z Z' R)
    (S : ι → Tensor R X' Y' Z') :
    dsum (fun i => restrict (α i) (β i) (γ i) (S i)) =
      restrict (blockDiag α) (blockDiag β) (blockDiag γ) (dsum S) := by
  ext ⟨i, x⟩ ⟨j, y⟩ ⟨k, z⟩
  simp only [dsum_apply, restrict, blockDiag_apply, Fintype.sum_prod_type,
    Finset.sum_comm (γ := X') (α := ι), Finset.sum_comm (γ := Y') (α := ι)]
  rw [Fintype.sum_eq_single i (fun i' hi' => by simp [hi']),
    Fintype.sum_eq_single j (fun j' hj' => by simp [hj']),
    Fintype.sum_eq_single k (fun k' hk' => by simp [Ne.symm hk'])]
  by_cases h : i = j ∧ j = k <;> simp_all

theorem IsRestriction.dsum {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype X'] [Fintype Y']
    [Fintype Z'] {T : ι → Tensor R X Y Z} {S : ι → Tensor R X' Y' Z'}
    (h : ∀ i, IsRestriction (T i) (S i)) : IsRestriction (dsum T) (dsum S) := by
  choose α β γ hαβγ using h
  exact ⟨blockDiag α, blockDiag β, blockDiag γ, by rw [← restrict_dsum, funext hαβγ]⟩

/-- Restriction is compatible with shared-left sums: the left encoder is common, the right
encoders and decoders are block diagonal. -/
theorem restrict_slSum {ι : Type*} [Fintype ι] [DecidableEq ι] [Fintype X'] [Fintype Y']
    [Fintype Z'] (α : Matrix X' X R) (β : ι → Matrix Y' Y R) (γ : ι → Matrix Z Z' R)
    (S : ι → Tensor R X' Y' Z') :
    slSum (fun i => restrict α (β i) (γ i) (S i)) =
      restrict α (blockDiag β) (blockDiag γ) (slSum S) := by
  ext x ⟨j, y⟩ ⟨k, z⟩
  simp only [slSum_apply, restrict, blockDiag_apply, Fintype.sum_prod_type,
    Finset.sum_comm (γ := X') (α := ι), Finset.sum_comm (γ := Y') (α := ι)]
  rw [Fintype.sum_eq_single j (fun j' hj' => by simp [hj']),
    Fintype.sum_eq_single k (fun k' hk' => by simp [Ne.symm hk'])]
  by_cases h : j = k <;> simp_all

/-- Deleting and reordering summands of a direct sum is a restriction, along an injection of the
index sets. -/
theorem isRestriction_dsum_comp {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    [Fintype X] [Fintype Y] [Fintype Z] (G : ι → Tensor R X Y Z) (e : κ → ι)
    (he : Function.Injective e) : IsRestriction (dsum (G ∘ e)) (dsum G) := by
  classical
  refine ⟨incl (Prod.map e id), incl (Prod.map e id), (incl (Prod.map e id))ᵀ, ?_⟩
  ext ⟨a, x⟩ ⟨b, y⟩ ⟨c, z⟩
  simp [restrict_incl, he.eq_iff]

/-- Deleting and reordering summands of a shared-left sum is a restriction with the identity on
the left leg. -/
theorem slSum_comp_eq_restrict {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    (G : ι → Tensor R X Y Z) (e : κ → ι) (he : Function.Injective e) :
    restrict 1 (incl (Prod.map e id)) (incl (Prod.map e id))ᵀ (slSum G) = slSum (G ∘ e) := by
  ext x ⟨b, y⟩ ⟨c, z⟩
  simp [← incl_id, restrict_incl, he.eq_iff]

theorem isRestriction_slSum_comp {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    [Fintype X] [Fintype Y] [Fintype Z] (G : ι → Tensor R X Y Z) (e : κ → ι)
    (he : Function.Injective e) : IsRestriction (slSum (G ∘ e)) (slSum G) := by
  classical
  exact ⟨_, _, _, slSum_comp_eq_restrict G e he⟩

/-- The tensor product of two shared-left sums is a shared-left sum over pairs of summands. -/
theorem tprod_slSum {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (G : ι → Tensor R X Y Z)
    (G' : κ → Tensor R X' Y' Z') :
    tprod (slSum G) (slSum G') =
      reindex (Equiv.refl _) (Equiv.prodProdProdComm ι κ Y Y') (Equiv.prodProdProdComm ι κ Z Z')
        (slSum fun p : ι × κ => tprod (G p.1) (G' p.2)) := by
  ext ⟨x, x'⟩ ⟨⟨i, y⟩, ⟨j, y'⟩⟩ ⟨⟨k, z⟩, ⟨l, z'⟩⟩
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl]

/-- A tensor power of a shared-left sum is the shared-left sum, over words, of the finite tensor
products of the summands along the word. -/
theorem tpow_slSum {ι : Type*} [DecidableEq ι] (d : ℕ) (G : ι → Tensor R X Y Z) :
    tpow d (slSum G) =
      reindex (Equiv.refl _)
        (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => ι) (fun _ => Y)).symm
        (Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => ι) (fun _ => Z)).symm
        (slSum fun w : Fin d → ι => tprodPi fun i => G (w i)) := by
  funext x y z
  simp only [tpow_apply, slSum_apply, reindex_apply, Equiv.refl_symm, Equiv.coe_refl, id_eq,
    Equiv.symm_symm, Equiv.arrowProdEquivProdArrow_apply, tprodPi_apply, Fintype.prod_ite_zero,
    funext_iff]
  split_ifs <;> rfl

/-! ### Rearranging tensor products and direct sums

The isomorphisms of [Pass][Pass2026], Lemma 2.10, as equalities up to reindexing. -/

/-- The tensor product is commutative up to reindexing. -/
theorem tprod_comm (T : Tensor R X Y Z) (T' : Tensor R X' Y' Z') :
    tprod T T' =
      reindex (Equiv.prodComm X' X) (Equiv.prodComm Y' Y) (Equiv.prodComm Z' Z) (tprod T' T) :=
  funext fun _ => funext fun _ => funext fun _ => mul_comm _ _

/-- The tensor product is associative up to reindexing. -/
theorem tprod_assoc (T : Tensor R X Y Z) (T' : Tensor R X' Y' Z') (T'' : Tensor R X'' Y'' Z'') :
    tprod (tprod T T') T'' =
      reindex (Equiv.prodAssoc X X' X'').symm (Equiv.prodAssoc Y Y' Y'').symm
        (Equiv.prodAssoc Z Z' Z'').symm (tprod T (tprod T' T'')) :=
  funext fun _ => funext fun _ => funext fun _ => mul_assoc _ _ _

/-- Reindexing the second factor of a tensor product. -/
theorem tprod_reindex_right (T : Tensor R X Y Z) (e₁ : X' ≃ X'') (e₂ : Y' ≃ Y'') (e₃ : Z' ≃ Z'')
    (T' : Tensor R X' Y' Z') :
    tprod T (reindex e₁ e₂ e₃ T') =
      reindex (Equiv.prodCongr (Equiv.refl X) e₁) (Equiv.prodCongr (Equiv.refl Y) e₂)
        (Equiv.prodCongr (Equiv.refl Z) e₃) (tprod T T') :=
  funext fun _ => funext fun _ => funext fun _ => by simp

/-- Regrouping three tensor products of pairs into a tensor product of two triples. -/
theorem tprod_tprod_tprod_comm {X₂ Y₂ Z₂ X₃ Y₃ Z₃ X₄ Y₄ Z₄ : Type*} (A : Tensor R X Y Z)
    (B : Tensor R X' Y' Z') (A' : Tensor R X'' Y'' Z'') (B' : Tensor R X₂ Y₂ Z₂)
    (A'' : Tensor R X₃ Y₃ Z₃) (B'' : Tensor R X₄ Y₄ Z₄) :
    tprod (tprod A B) (tprod (tprod A' B') (tprod A'' B'')) =
      reindex ((Equiv.prodProdProdComm X (X'' × X₃) X' (X₂ × X₄)).trans
          (Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm X'' X₃ X₂ X₄)))
        ((Equiv.prodProdProdComm Y (Y'' × Y₃) Y' (Y₂ × Y₄)).trans
          (Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm Y'' Y₃ Y₂ Y₄)))
        ((Equiv.prodProdProdComm Z (Z'' × Z₃) Z' (Z₂ × Z₄)).trans
          (Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm Z'' Z₃ Z₂ Z₄)))
        (tprod (tprod A (tprod A' A'')) (tprod B (tprod B' B''))) := by
  ext ⟨⟨x₁, x₂⟩, ⟨⟨x₃, x₄⟩, ⟨x₅, x₆⟩⟩⟩ ⟨⟨y₁, y₂⟩, ⟨⟨y₃, y₄⟩, ⟨y₅, y₆⟩⟩⟩
    ⟨⟨z₁, z₂⟩, ⟨⟨z₃, z₄⟩, ⟨z₅, z₆⟩⟩⟩
  simp only [tprod_apply, reindex_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.prodProdProdComm_symm, Equiv.prodProdProdComm_apply,
    Equiv.refl_symm, Equiv.coe_refl, Prod.map_apply, id_eq]
  ring

/-- The leg exchanges distribute over tensor products. -/
theorem swap12_tprod (T : Tensor R X Y Z) (T' : Tensor R X' Y' Z') :
    swap12 (tprod T T') = tprod (swap12 T) (swap12 T') := rfl

theorem swap13_tprod (T : Tensor R X Y Z) (T' : Tensor R X' Y' Z') :
    swap13 (tprod T T') = tprod (swap13 T) (swap13 T') := rfl

theorem swap23_tprod (T : Tensor R X Y Z) (T' : Tensor R X' Y' Z') :
    swap23 (tprod T T') = tprod (swap23 T) (swap23 T') := rfl

/-- The leg exchanges distribute over direct sums. -/
theorem swap12_dsum {ι : Type*} [DecidableEq ι] (G : ι → Tensor R X Y Z) :
    swap12 (dsum G) = dsum fun i => swap12 (G i) := by
  ext ⟨i, y⟩ ⟨j, x⟩ ⟨k, z⟩
  grind [swap12_apply, dsum_apply]

theorem swap13_dsum {ι : Type*} [DecidableEq ι] (G : ι → Tensor R X Y Z) :
    swap13 (dsum G) = dsum fun i => swap13 (G i) := by
  ext ⟨k, z⟩ ⟨j, y⟩ ⟨i, x⟩
  grind [swap13_apply, dsum_apply]

/-- The tensor product of two direct sums is a direct sum over pairs of summands. -/
theorem tprod_dsum {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (G : ι → Tensor R X Y Z)
    (G' : κ → Tensor R X' Y' Z') :
    tprod (dsum G) (dsum G') =
      reindex (Equiv.prodProdProdComm ι κ X X') (Equiv.prodProdProdComm ι κ Y Y')
        (Equiv.prodProdProdComm ι κ Z Z') (dsum fun p : ι × κ => tprod (G p.1) (G' p.2)) := by
  ext ⟨⟨i, x⟩, ⟨j, x'⟩⟩ ⟨⟨k, y⟩, ⟨l, y'⟩⟩ ⟨⟨m, z⟩, ⟨n, z'⟩⟩
  simp only [tprod_apply, dsum_apply, reindex_apply, Equiv.prodProdProdComm_symm,
    Equiv.prodProdProdComm_apply, Prod.mk.injEq, ite_zero_mul_ite_zero]
  exact if_congr (by tauto) rfl rfl

/-- A tensor product with a direct sum on the left is a direct sum of tensor products. -/
theorem tprod_dsum_left {ι : Type*} [DecidableEq ι] (G : ι → Tensor R X Y Z)
    (S : Tensor R X' Y' Z') :
    tprod (dsum G) S =
      reindex (Equiv.prodAssoc ι X X').symm (Equiv.prodAssoc ι Y Y').symm
        (Equiv.prodAssoc ι Z Z').symm (dsum fun i => tprod (G i) S) := by
  ext ⟨⟨i, x⟩, x'⟩ ⟨⟨j, y⟩, y'⟩ ⟨⟨k, z⟩, z'⟩
  simp only [tprod_apply, dsum_apply, reindex_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
    ite_mul, zero_mul]

/-- A direct sum of direct sums is a direct sum over pairs. -/
theorem dsum_dsum {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (G : ι → κ → Tensor R X Y Z) :
    dsum (fun i => dsum (G i)) =
      reindex (Equiv.prodAssoc ι κ X) (Equiv.prodAssoc ι κ Y) (Equiv.prodAssoc ι κ Z)
        (dsum fun p : ι × κ => G p.1 p.2) := by
  ext ⟨i, j, x⟩ ⟨i', j', y⟩ ⟨i'', j'', z⟩
  simp only [dsum_apply, reindex_apply, Equiv.prodAssoc_symm_apply, Prod.mk.injEq]
  grind

/-- A summand of a direct sum of copies of `T` is a restriction of the sum. -/
theorem isRestriction_dsum_const [Fintype X] [Fintype Y] [Fintype Z] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i : ι) (T : Tensor R X Y Z) : IsRestriction T (dsum fun _ : ι => T) := by
  classical
  refine ⟨incl (i, ·), incl (i, ·), (incl (i, ·))ᵀ, ?_⟩
  funext
  simp [restrict_incl]

/-- Fewer copies of `T` are a restriction of more copies. -/
theorem isRestriction_dsum_const_of_card_le [Fintype X] [Fintype Y] [Fintype Z] {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (h : Fintype.card ι ≤ Fintype.card κ)
    (T : Tensor R X Y Z) : IsRestriction (dsum fun _ : ι => T) (dsum fun _ : κ => T) :=
  (Function.Embedding.nonempty_of_card_le h).elim fun e => isRestriction_dsum_comp _ e e.injective



/-- Zero-padding a tensor on `Fin a × Fin b × Fin c` to `Fin a' × Fin b' × Fin c'` is a
restriction of the original tensor (by coordinate projection onto the initial block). -/
theorem isRestriction_padTensor {a b c : ℕ} (a' b' c' : ℕ) (T : Tensor R (Fin a) (Fin b) (Fin c)) :
    IsRestriction (padTensor a' b' c' T) T := by
  refine ⟨Matrix.of fun x₀ x => if x₀.val = x.val then 1 else 0,
    Matrix.of fun y₀ y => if y₀.val = y.val then 1 else 0,
    Matrix.of fun z z₀ => if z.val = z₀.val then 1 else 0, ?_⟩
  funext x y z
  simp only [restrict, Matrix.of_apply, padTensor_apply]
  by_cases hx : x.val < a
  · simp only [hx, ↓reduceDIte]
    rw [Fintype.sum_eq_single ⟨x.val, hx⟩
      (fun x₀ hx₀ => by simp only [Fin.ext_iff.not.mp hx₀, ↓reduceIte, zero_mul,
        Finset.sum_const_zero])]
    by_cases hy : y.val < b
    · simp only [hy, ↓reduceDIte]
      rw [Fintype.sum_eq_single ⟨y.val, hy⟩
        (fun y₀ hy₀ => by simp only [Fin.ext_iff.not.mp hy₀, ↓reduceIte, mul_zero, zero_mul,
          Finset.sum_const_zero])]
      by_cases hz : z.val < c
      · simp only [hz, ↓reduceDIte]
        rw [Fintype.sum_eq_single ⟨z.val, hz⟩
          (fun z₀ hz₀ => by simp only [Ne.symm (Fin.ext_iff.not.mp hz₀), ↓reduceIte, mul_zero,
            zero_mul])]
        simp
      · simp only [hz, ↓reduceDIte]
        refine Finset.sum_eq_zero fun z₀ _ => ?_
        have hne : z.val ≠ z₀.val := by omega
        simp [hne]
    · simp only [hy, ↓reduceDIte]
      refine Finset.sum_eq_zero fun y₀ _ => Finset.sum_eq_zero fun z₀ _ => ?_
      have hne : y₀.val ≠ y.val := by omega
      simp [hne]
  · simp only [hx, ↓reduceDIte]
    refine Finset.sum_eq_zero fun x₀ _ => Finset.sum_eq_zero fun y₀ _ =>
      Finset.sum_eq_zero fun z₀ _ => ?_
    have hne : x₀.val ≠ x.val := by omega
    simp [hne]

/-- When `a ≤ a'`, `b ≤ b'`, and `c ≤ c'`, `T` is a restriction of `padTensor a' b' c' T` along
`Fin.castLE`. -/
theorem isRestriction_of_padTensor {a b c a' b' c' : ℕ}
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (T : Tensor R (Fin a) (Fin b) (Fin c)) :
    IsRestriction T (padTensor a' b' c' T) := by
  refine ⟨incl (Fin.castLE ha), incl (Fin.castLE hb), (incl (Fin.castLE hc))ᵀ, ?_⟩
  funext x y z
  rw [restrict_incl]
  simp only [padTensor_apply, Fin.val_castLE, x.isLt, y.isLt, z.isLt, ↓reduceDIte, Fin.eta]


/-! ### Rank -/

/-- `T` has rank at most `r`: it is a restriction of `unit r`, so a bilinear algorithm with `r`
scalar multiplications computes it. -/
def Rank (r : ℕ) (T : Tensor R X Y Z) : Prop :=
  IsRestriction T (unit r)

/-- A restriction of the unit tensor is a sum of `r` rank-one tensors. -/
theorem restrict_unit {n : ℕ} (α : Matrix (Fin n) X R) (β : Matrix (Fin n) Y R)
    (γ : Matrix Z (Fin n) R) (x : X) (y : Y) (z : Z) :
    restrict α β γ (unit n) x y z = ∑ k, α k x * β k y * γ z k := by
  simp [restrict, ite_and, mul_ite]

/-- The tensor product of two unit tensors is a unit tensor. -/
theorem tprod_unit_unit (m n : ℕ) :
    tprod (unit m) (unit n) =
      reindex finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm
        (unit (m * n) : Tensor R _ _ _) := by
  ext ⟨a, a'⟩ ⟨b, b'⟩ ⟨c, c'⟩
  simp only [tprod_apply, unit_apply, reindex_apply, Equiv.symm_symm, Equiv.apply_eq_iff_eq,
    Prod.mk.injEq, ite_zero_mul_ite_zero, mul_one]
  grind

/-- The direct sum of `n` unit tensors `unit m` is `unit (n * m)`. -/
theorem dsum_unit (n m : ℕ) :
    dsum (fun _ : Fin n => (unit m : Tensor R _ _ _)) =
      reindex finProdFinEquiv.symm finProdFinEquiv.symm finProdFinEquiv.symm (unit (n * m)) := by
  rw [dsum_const, tprod_unit_unit]

theorem Rank.of_isRestriction [Fintype X'] [Fintype Y'] [Fintype Z'] {T : Tensor R X Y Z}
    {S : Tensor R X' Y' Z'} {r : ℕ} (h : IsRestriction T S) (hS : Rank r S) : Rank r T :=
  h.trans hS

/-- `unit r` is a restriction of `unit r'` for `r ≤ r'`. -/
theorem isRestriction_unit_of_le {r r' : ℕ} (h : r ≤ r') :
    IsRestriction (unit r : Tensor R _ _ _) (unit r') := by
  refine ⟨incl (Fin.castLE h), incl (Fin.castLE h), (incl (Fin.castLE h))ᵀ, ?_⟩
  funext
  simp [restrict_incl, Fin.ext_iff]

theorem Rank.mono {T : Tensor R X Y Z} {r r' : ℕ} (h : Rank r T) (hr : r ≤ r') : Rank r' T :=
  h.trans (isRestriction_unit_of_le hr)

/-- The zero tensor has rank `0`. -/
theorem Rank.zero : Rank 0 (0 : Tensor R X Y Z) :=
  ⟨0, 0, 0, funext fun _ => funext fun _ => funext fun _ => by simp [restrict]⟩

theorem Rank.add {T₁ T₂ : Tensor R X Y Z} {r₁ r₂ : ℕ} (h₁ : Rank r₁ T₁) (h₂ : Rank r₂ T₂) :
    Rank (r₁ + r₂) (T₁ + T₂) := by
  obtain ⟨α₁, β₁, γ₁, rfl⟩ := h₁
  obtain ⟨α₂, β₂, γ₂, rfl⟩ := h₂
  let e : Fin r₁ ⊕ Fin r₂ ≃ Fin (r₁ + r₂) := finSumFinEquiv
  refine ⟨Matrix.of fun k x => Sum.elim (α₁ · x) (α₂ · x) (e.symm k),
    Matrix.of fun k y => Sum.elim (β₁ · y) (β₂ · y) (e.symm k),
    Matrix.of fun z k => Sum.elim (γ₁ z) (γ₂ z) (e.symm k), ?_⟩
  funext x y z
  simp only [Pi.add_apply, restrict_unit, Matrix.of_apply]
  refine (Fintype.sum_equiv e.symm _
    (fun s => Sum.elim (α₁ · x) (α₂ · x) s * Sum.elim (β₁ · y) (β₂ · y) s *
      Sum.elim (γ₁ z) (γ₂ z) s) fun _ => rfl).trans ?_
  simp [Fintype.sum_sum_type]


theorem Rank.tprod {X₂ Y₂ Z₂ : Type*} {T : Tensor R X Y Z} {T' : Tensor R X₂ Y₂ Z₂} {r r' : ℕ}
    (h : Rank r T) (h' : Rank r' T') : Rank (r * r') (tprod T T') :=
  (IsRestriction.tprod h h').trans (tprod_unit_unit (R := R) r r' ▸ isRestriction_reindex _ _ _ _)

theorem Rank.dsum {T : Tensor R X Y Z} {r : ℕ} (n : ℕ) (h : Rank r T) :
    Rank (n * r) (dsum fun _ : Fin n => T) :=
  dsum_const n T ▸ Rank.tprod (IsRestriction.refl _) h

theorem Rank.swap12 {T : Tensor R X Y Z} {r : ℕ} (h : Rank r T) : Rank r (swap12 T) := by
  simpa only [Rank, swap12_unit] using IsRestriction.swap12 h

theorem Rank.swap23 {T : Tensor R X Y Z} {r : ℕ} (h : Rank r T) : Rank r (swap23 T) := by
  have hu : Tensor.swap23 (unit r : Tensor R _ _ _) = unit r :=
    funext fun _ => funext fun _ => funext fun _ => by grind [swap23_apply, unit_apply]
  simpa only [Rank, hu] using IsRestriction.swap23 h

theorem Rank.swap13 {T : Tensor R X Y Z} {r : ℕ} (h : Rank r T) : Rank r (swap13 T) := by
  have hu : Tensor.swap13 (unit r : Tensor R _ _ _) = unit r :=
    funext fun _ => funext fun _ => funext fun _ => by grind [swap13_apply, unit_apply]
  simpa only [Rank, hu] using IsRestriction.swap13 h

theorem Rank.reindex {T : Tensor R X Y Z} {r : ℕ} (h : Rank r T) (e₁ : X ≃ X') (e₂ : Y ≃ Y')
    (e₃ : Z ≃ Z') : Rank r (reindex e₁ e₂ e₃ T) :=
  h.reindex_target e₁ e₂ e₃

theorem Rank.tprodPi {ι : Type*} [Fintype ι] {T : ι → Tensor R X Y Z} {r : ι → ℕ}
    (h : ∀ i, Rank (r i) (T i)) : Rank (∏ i, r i) (tprodPi T) := by
  classical
  choose α β γ hαβγ using h
  have e : ((i : ι) → Fin (r i)) ≃ Fin (∏ i, r i) := Fintype.equivFinOfCardEq (by simp)
  refine ⟨Matrix.of fun k x => ∏ i, α i (e.symm k i) (x i),
    Matrix.of fun k y => ∏ i, β i (e.symm k i) (y i),
    Matrix.of fun z k => ∏ i, γ i (z i) (e.symm k i), ?_⟩
  funext x y z
  simp only [tprodPi_apply, ← hαβγ, restrict_unit, Matrix.of_apply, Finset.prod_univ_sum,
    Fintype.piFinset_univ, Finset.prod_mul_distrib]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

theorem Rank.tpow {T : Tensor R X Y Z} {r : ℕ} (h : Rank r T) (d : ℕ) :
    Rank (r ^ d) (tpow d T) :=
  (by simp : ∏ _ : Fin d, r = r ^ d) ▸ Rank.tprodPi fun _ => h

/-! ### Matrix multiplication -/

/-- The bilinear map of `mm p q r` is matrix multiplication. -/
theorem bil_mm (p q r : ℕ) (A : Fin p × Fin q → R) (B : Fin q × Fin r → R) (c : Fin p × Fin r) :
    (mm p q r).bil A B c = ∑ j, A (c.1, j) * B (j, c.2) := by
  simp [bil, Fintype.sum_prod_type, ite_and, ite_mul]

/-- The trivial algorithm: `p q r` scalar multiplications. -/
theorem rank_mm (p q r : ℕ) : Rank (p * q * r) (mm p q r : Tensor R _ _ _) := by
  have e : (Fin p × Fin q) × Fin r ≃ Fin (p * q * r) :=
    (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv
  refine ⟨Matrix.of fun t a => if (e.symm t).1 = a then 1 else 0,
    Matrix.of fun t b => if ((e.symm t).1.2, (e.symm t).2) = b then 1 else 0,
    Matrix.of fun c t => if ((e.symm t).1.1, (e.symm t).2) = c then 1 else 0, ?_⟩
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  rw [restrict_unit]
  refine (Fintype.sum_equiv e.symm _ (fun w : (Fin p × Fin q) × Fin r =>
    (if w.1 = (a₁, a₂) then 1 else 0) * (if (w.1.2, w.2) = (b₁, b₂) then 1 else 0) *
      (if (w.1.1, w.2) = (c₁, c₂) then 1 else 0)) fun _ => rfl).trans ?_
  simp only [Fintype.sum_prod_type, mm_apply, Prod.mk.injEq, ite_and, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  grind

/-- The `p * q * r` terms of `rank_mm` are necessary over any commutative semiring where
`1` has no additive inverse. This library deduction allows zero divisors.
Multiplying the equations for the nonzero entries and expanding gives a sum equal to `1`.
Some choice of one term per entry therefore has product with no additive inverse. If two
entries chose the same term, exchanging one leg would factor this product through a summand
of a zero entry, hence through an additive unit. -/
theorem mul_mul_le_of_rank_mm {p q r s : ℕ} (hR : ¬ IsAddUnit (1 : R))
    (hr : Rank s (mm p q r : Tensor R _ _ _)) : p * q * r ≤ s := by
  obtain ⟨A, B, C, h⟩ := hr
  have off (x : Fin p × Fin q) (y : Fin q × Fin r) (z : Fin p × Fin r)
      (hxyz : ¬ (x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2)) :
      ∀ l, IsAddUnit (A l x * B l y * C z l) := by
    rw [← IsAddUnit.sum_univ_iff, ← restrict_unit, h, mm_apply, ite_eq_right hxyz]
    exact isAddUnit_zero
  let w : Fin p × Fin q × Fin r → Fin s → R :=
    fun ⟨i, j, k⟩ l => A l (i, j) * B l (j, k) * C (i, k) l
  have hsum (u) : ∑ l, w u l = 1 := by
    obtain ⟨i, j, k⟩ := u
    simp [w, ← restrict_unit, h]
  have hp : ¬ IsAddUnit (∏ u, ∑ l, w u l) := by simpa only [hsum, prod_const_one] using hR
  rw [Fintype.prod_sum, IsAddUnit.sum_univ_iff, not_forall] at hp
  obtain ⟨f, hf⟩ := hp
  suffices Function.Injective f by
    simpa only [Fintype.card_prod, Fintype.card_fin, mul_assoc] using
      Fintype.card_le_of_injective f this
  rintro ⟨i, j, k⟩ ⟨i', j', k'⟩ he
  by_contra hne
  rw [← mul_prod_erase _ _ (mem_univ (i, j, k)),
    ← mul_prod_erase _ _ (mem_erase.mpr ⟨Ne.symm hne, mem_univ _⟩), ← mul_assoc, he] at hf
  apply hf
  apply IsAddUnit.mul_right
  let l := f (i', j', k')
  by_cases hij : i = i' ∧ j = j'
  · have hz := off (i, j) (j, k) (i', k') (by grind) l
    convert hz.mul_right (A l (i', j') * B l (j', k') * C (i, k) l) using 1
    dsimp only [w, l]
    ac_rfl
  · have hz := off (i, j) (j', k') (i', k') (by simpa using hij) l
    convert hz.mul_right (A l (i', j') * B l (j, k) * C (i, k) l) using 1
    dsimp only [w, l]
    ac_rfl

/-- An additive inverse of one supplies all negatives, preserving the given semiring. -/
private noncomputable abbrev commRingOfIsAddUnitOne (h : IsAddUnit (1 : R)) : CommRing R :=
  let d := (isAddUnit_iff_exists.mp h).choose
  let _ : Neg R := ⟨(d * ·)⟩
  { ‹CommSemiring R› with
    neg := Neg.neg
    zsmul := zsmulRec
    neg_add_cancel := fun x => by
      change d * x + x = 0
      have hd : d + 1 = 0 := (isAddUnit_iff_exists.mp h).choose_spec.2
      simpa [add_mul] using congrArg (· * x) hd }

/-- A two-by-two matrix product admits seven bilinear products exactly when `1` has an
additive inverse. The forward implication is a library deduction. The converse uses
[Strassen1969], §2, pp. 354–355, products I–VII and the four output formulas, with scalar
blocks indexed from zero. This bounds the number of bilinear products, not all operations. -/
theorem rank_seven_mm_two_iff :
    Rank 7 (mm 2 2 2 : Tensor R _ _ _) ↔ IsAddUnit (1 : R) := by
  constructor
  · exact fun h => of_not_not fun hn =>
      (by decide : ¬ 2 * 2 * 2 ≤ 7) (mul_mul_le_of_rank_mm hn h)
  · intro h
    let _ := commRingOfIsAddUnitOne h
    let e (i j : Fin 2) : Fin 2 × Fin 2 → R := Pi.single (i, j) 1
    let l := Matrix.of ![e 0 0 + e 1 1, e 1 0 + e 1 1, e 0 0, e 1 1, e 0 0 + e 0 1,
      e 1 0 - e 0 0, e 0 1 - e 1 1]
    let r := Matrix.of ![e 0 0 + e 1 1, e 0 0, e 0 1 - e 1 1, e 1 0 - e 0 0, e 1 1,
      e 0 0 + e 0 1, e 1 0 + e 1 1]
    let m (i : Fin 7) : Fin 7 → R := Pi.single i 1
    let d : Matrix (Fin 2 × Fin 2) (Fin 7) R := Matrix.of fun ij =>
      ![![m 0 + m 3 - m 4 + m 6, m 2 + m 4], ![m 1 + m 3, m 0 + m 2 - m 1 + m 5]] ij.1 ij.2
    refine ⟨l, r, d, ext_of_bil fun a b => ?_⟩
    rw [bil_restrict]
    funext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;>
      simp [bil_mm, Fin.sum_univ_two, Matrix.mulVec, d, m, bil_unit, l, r, e,
        add_dotProduct, sub_dotProduct, -Pi.add_apply, -Pi.sub_apply] <;> ring

/-- Matrix multiplication tensors multiply as block matrix multiplication. -/
theorem tprod_mm_mm (p q r p' q' r' : ℕ) :
    tprod (mm p q r) (mm p' q' r') =
      reindex ((Equiv.prodProdProdComm _ _ _ _).trans
          (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)).symm
        ((Equiv.prodProdProdComm _ _ _ _).trans
          (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)).symm
        ((Equiv.prodProdProdComm _ _ _ _).trans
          (Equiv.prodCongr finProdFinEquiv finProdFinEquiv)).symm
        (mm (p * p') (q * q') (r * r') : Tensor R _ _ _) := by
  ext ⟨⟨i, j⟩, ⟨i', j'⟩⟩ ⟨⟨j₁, k⟩, ⟨j₁', k'⟩⟩ ⟨⟨i₁, k₁⟩, ⟨i₁', k₁'⟩⟩
  simp only [tprod_apply, mm_apply, reindex_apply, Equiv.symm_symm, Equiv.trans_apply,
    Equiv.prodProdProdComm_apply, Equiv.prodCongr_apply, Prod.map_apply, Equiv.apply_eq_iff_eq,
    Prod.mk.injEq, ite_zero_mul_ite_zero, mul_one]
  grind

/-- Exchanging the inputs of matrix multiplication exchanges the outer dimensions
([Pass][Pass2026], §2.1, role exchanges). -/
theorem swap12_mm (p q r : ℕ) :
    swap12 (mm p q r : Tensor R _ _ _) =
      reindex (Equiv.prodComm (Fin r) (Fin q)) (Equiv.prodComm (Fin q) (Fin p))
        (Equiv.prodComm (Fin r) (Fin p)) (mm r q p) := by
  ext ⟨b₁, b₂⟩ ⟨a₁, a₂⟩ ⟨c₁, c₂⟩
  simp only [swap12_apply, mm_apply, reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Prod.swap_prod_mk]
  grind

/-- Exchanging the left input and the output of matrix multiplication exchanges the inner
dimension with the right one. -/
theorem swap13_mm (p q r : ℕ) :
    swap13 (mm p q r : Tensor R _ _ _) =
      reindex (Equiv.refl _) (Equiv.prodComm (Fin r) (Fin q)) (Equiv.refl _) (mm p r q) := by
  ext ⟨c₁, c₂⟩ ⟨b₁, b₂⟩ ⟨a₁, a₂⟩
  simp only [swap13_apply, mm_apply, reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    Equiv.refl_symm, Equiv.coe_refl, id_eq, Prod.swap_prod_mk]
  grind

/-- `mm 1 1 k` tensored with its two role exchanges computes `mm k k k`
([Pass][Pass2026], proof of Lemma 4.2). -/
theorem isRestriction_mm_tprod_swaps (k : ℕ) :
    IsRestriction (mm k k k : Tensor R _ _ _)
      (tprod (mm 1 1 k) (tprod (swap12 (mm 1 1 k)) (swap13 (mm 1 1 k)))) := by
  refine ⟨incl fun a => ((0, 0), ((0, a.1), (0, a.2))),
    incl fun b => ((0, b.2), ((0, 0), (0, b.1))), (incl fun c => ((0, c.2), ((0, c.1), (0, 0))))ᵀ,
    ?_⟩
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩
  simp only [restrict_incl, tprod_apply, swap12_apply, swap13_apply, mm_apply, true_and,
    ite_zero_mul_ite_zero, mul_one]
  grind

/-- `mm k k k` computes `mm 1 1 k` tensored with its two role exchanges. -/
theorem isRestriction_tprod_swaps_mm (k : ℕ) :
    IsRestriction (tprod (mm 1 1 k) (tprod (swap12 (mm 1 1 k)) (swap13 (mm 1 1 k))))
      (mm k k k : Tensor R _ _ _) := by
  refine ⟨incl fun x => (x.2.1.2, x.2.2.2), incl fun y => (y.2.2.2, y.1.2),
    (incl fun z => (z.2.1.2, z.1.2))ᵀ, ?_⟩
  ext ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
  simp only [restrict_incl, tprod_apply, swap12_apply, swap13_apply, mm_apply,
    Fin.fin_one_eq_zero, true_and, ite_zero_mul_ite_zero, mul_one]
  grind

/-- Matrix multiplication tensors with equal dimensions restrict to each other. -/
theorem isRestriction_mm_of_eq {p q r p' q' r' : ℕ} (hp : p = p') (hq : q = q') (hr : r = r') :
    IsRestriction (mm p q r : Tensor R _ _ _) (mm p' q' r') :=
  hp ▸ hq ▸ hr ▸ IsRestriction.refl _

/-- Rectangular zero-padding of matrices: `mm p q r` is a restriction of `mm p' q' r'` whenever
`p ≤ p'`, `q ≤ q'`, and `r ≤ r'`. -/
theorem isRestriction_mm_of_le_rect {p q r p' q' r' : ℕ} (hp : p ≤ p') (hq : q ≤ q') (hr : r ≤ r') :
    IsRestriction (mm p q r : Tensor R _ _ _) (mm p' q' r') := by
  refine ⟨incl (Prod.map (Fin.castLE hp) (Fin.castLE hq)),
    incl (Prod.map (Fin.castLE hq) (Fin.castLE hr)),
    (incl (Prod.map (Fin.castLE hp) (Fin.castLE hr)))ᵀ, ?_⟩
  ext ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩
  simp [restrict_incl, Fin.castLE_inj]

/-- Zero padding of matrices: `mm n n n` is a restriction of `mm n' n' n'` for `n ≤ n'`. -/
theorem isRestriction_mm_of_le {n n' : ℕ} (h : n ≤ n') :
    IsRestriction (mm n n n : Tensor R _ _ _) (mm n' n' n') :=
  isRestriction_mm_of_le_rect h h h

/-- Block matrix multiplication: `mm (s₁ * p) (s₂ * q) (s₃ * r)` is a restriction of
`s₁ * s₂ * s₃` independent copies of `mm p q r`. -/
theorem isRestriction_mm_mul_dsum (s₁ s₂ s₃ p q r : ℕ) :
    IsRestriction (mm (s₁ * p) (s₂ * q) (s₃ * r) : Tensor R _ _ _)
      (dsum fun _ : Fin (s₁ * s₂ * s₃) => (mm p q r : Tensor R _ _ _)) := by
  have h1 : IsRestriction (mm (s₁ * p) (s₂ * q) (s₃ * r) : Tensor R _ _ _)
      (tprod (mm s₁ s₂ s₃) (mm p q r)) :=
    (tprod_mm_mm (R := R) s₁ s₂ s₃ p q r).symm ▸ isRestriction_of_reindex _ _ _ _
  have h2 : IsRestriction (tprod (mm s₁ s₂ s₃) (mm p q r) : Tensor R _ _ _)
      (dsum fun _ : Fin (s₁ * s₂ * s₃) => (mm p q r : Tensor R _ _ _)) :=
    (dsum_const (s₁ * s₂ * s₃) (mm p q r : Tensor R _ _ _)).symm ▸
      IsRestriction.tprod (rank_mm (R := R) s₁ s₂ s₃) (IsRestriction.refl _)
  exact h1.trans h2

/-- Grouping the `m` row and column indices identifies the tensor power with matrix
multiplication of side `v ^ m`. The same bijection reindexes all three legs. -/
theorem exists_reindex_mm_pow (v m : ℕ) :
    ∃ e : (Fin m → Fin v × Fin v) ≃ Fin (v ^ m) × Fin (v ^ m),
      (mm (v ^ m) (v ^ m) (v ^ m) : Tensor R _ _ _) = reindex e e e (tpow m (mm v v v)) := by
  let e : (Fin m → Fin v × Fin v) ≃ Fin (v ^ m) × Fin (v ^ m) :=
    (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin v) (fun _ => Fin v)).trans
      (Equiv.prodCongr finFunctionFinEquiv finFunctionFinEquiv)
  refine ⟨e, ?_⟩
  have he (p) : e.symm p = fun i =>
      (finFunctionFinEquiv.symm p.1 i, finFunctionFinEquiv.symm p.2 i) := rfl
  funext a b c
  simp only [reindex_apply, he, tpow_apply, mm_apply, Fintype.prod_ite_zero, Finset.prod_const_one]
  exact if_congr (by simp only [forall_and, ← funext_iff, EmbeddingLike.apply_eq_iff_eq]) rfl rfl

/-- Tensor powers of matrix multiplication are matrix multiplication of the power. -/
theorem isRestriction_mm_pow_tpow (v m : ℕ) :
    IsRestriction (mm (v ^ m) (v ^ m) (v ^ m) : Tensor R _ _ _) (tpow m (mm v v v)) := by
  obtain ⟨e, h⟩ := exists_reindex_mm_pow (R := R) v m
  exact h ▸ isRestriction_reindex e e e _

/-- `mm 1 1 1` is the unit tensor `unit 1`, up to reindexing. -/
theorem mm_one_one_one :
    (mm 1 1 1 : Tensor R _ _ _) =
      reindex (Equiv.prodUnique (Fin 1) (Fin 1)).symm (Equiv.prodUnique (Fin 1) (Fin 1)).symm
        (Equiv.prodUnique (Fin 1) (Fin 1)).symm (unit 1) := by
  ext
  simp [Fin.fin_one_eq_zero]

/-- The shared-left sum of `n` copies of `T` is `T` tensored with `mm 1 1 n`. -/
theorem slSum_const (n : ℕ) (T : Tensor R X Y Z) :
    slSum (fun _ : Fin n => T) =
      reindex ((Equiv.prodCongr (Equiv.refl X) (Equiv.prodUnique (Fin 1) (Fin 1))).trans
          (Equiv.prodUnique X (Fin 1)))
        ((Equiv.prodCongr (Equiv.refl Y) (Equiv.uniqueProd (Fin n) (Fin 1))).trans
          (Equiv.prodComm Y (Fin n)))
        ((Equiv.prodCongr (Equiv.refl Z) (Equiv.uniqueProd (Fin n) (Fin 1))).trans
          (Equiv.prodComm Z (Fin n)))
        (tprod T (mm 1 1 n)) := by
  ext x ⟨i, y⟩ ⟨j, z⟩
  simp [mul_ite]

end Semiring

section RestrictScalars

/-- Descending a rank witness costs at most the square of the extension degree, for any tensor
defined over the base field. -/
theorem Rank.restrictScalars {K L X Y Z : Type*} [Field K] [Field L] [Algebra K L]
    [Module.Finite K L] {T : Tensor K X Y Z} {r : ℕ} (h : Rank r (T.map (algebraMap K L))) :
    Rank (r * Module.finrank K L ^ 2) T := by
  classical
  obtain ⟨a, b, c, habc⟩ := h
  obtain ⟨π, hπ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  let d := Module.finrank K L
  let B := Module.finBasis K L
  have expand (u v w : L) :
      ∑ i : Fin d, ∑ j : Fin d, B.repr u i * B.repr v j * π (B i * B j * w) =
        π (u * v * w) := by
    conv_rhs => rw [← B.sum_repr u, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_rhs => rw [← B.sum_repr v, Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, mul_assoc]
  rw [pow_two]
  let e : Fin r × Fin d × Fin d ≃ Fin (r * (d * d)) :=
    ((Equiv.refl (Fin r)).prodCongr finProdFinEquiv).trans finProdFinEquiv
  refine ⟨Matrix.of (fun k x => B.repr (a (e.symm k).1 x) (e.symm k).2.1),
    Matrix.of (fun k y => B.repr (b (e.symm k).1 y) (e.symm k).2.2),
    Matrix.of (fun z k => π (B (e.symm k).2.1 * B (e.symm k).2.2 * c z (e.symm k).1)), ?_⟩
  funext x y z
  have hxyz := congrFun (congrFun (congrFun habc x) y) z
  rw [restrict_unit, Tensor.map_apply] at hxyz
  rw [restrict_unit, ← e.sum_comp]
  simp only [Matrix.of_apply, Equiv.symm_apply_apply, Fintype.sum_prod_type, expand, ← map_sum,
    hxyz, Algebra.algebraMap_eq_smul_one, map_smul, hπ, smul_eq_mul, mul_one]

end RestrictScalars

section Flattening

variable {K : Type*} [CommRing K] [Nontrivial K]

/-- Every output flattening submatrix of a rank-`s` tensor has matrix rank at most `s`.
The row and column selectors may repeat. -/
theorem Rank.rank_flattening_submatrix_le {X Y Z I J : Type*} [Finite J] {s : ℕ}
    {T : Tensor K X Y Z} (h : Rank s T) (rows : I → Z) (left : J → X) (right : J → Y) :
    (Matrix.of fun i j => T (left j) (right j) (rows i)).rank ≤ s := by
  classical
  obtain ⟨α, β, γ, heq⟩ := h
  let A : Matrix I (Fin s) K := Matrix.of fun i k => γ (rows i) k
  let B : Matrix (Fin s) J K := Matrix.of fun k j => α k (left j) * β k (right j)
  have hfac : (Matrix.of fun i j => T (left j) (right j) (rows i)) = A * B := by
    ext i j
    rw [← heq, Matrix.of_apply, restrict_unit, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => by simp only [A, B, Matrix.of_apply]; ring
  rw [hfac]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa using Matrix.rank_le_card_width A)

section

variable {R : Type*} [Zero R] [One R]

/-- Fixing the shared inner index gives an identity minor on the output coordinates. -/
theorem mm_output_minor (p q r : ℕ) (j : Fin q) :
    (Matrix.of fun (z z' : Fin p × Fin r) => (mm p q r : Tensor R _ _ _)
      (z'.1, j) (j, z'.2) z) = 1 := by
  ext x y
  simp only [Matrix.of_apply, mm_apply, Matrix.one_apply]
  grind [Prod.ext_iff]

end

end Flattening

variable {K : Type*} [CommSemiring K] [Nontrivial K]

/-- **The flattening bound.** A rank decomposition of `⟨p, q, r⟩` with `q ≥ 1` has at least `p r`
terms. -/
theorem mul_le_of_rank_mm {p q r s : ℕ} (hq : 0 < q) (h : Rank s (mm p q r : Tensor K _ _ _)) :
    p * r ≤ s := by
  by_cases hK : IsAddUnit (1 : K)
  · let _ := commRingOfIsAddUnitOne hK
    let j : Fin q := ⟨0, hq⟩
    have hle := h.rank_flattening_submatrix_le (id : Fin p × Fin r → _)
      (fun z : Fin p × Fin r => (z.1, j)) (fun z => (j, z.2))
    simpa only [id_eq, mm_output_minor, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin]
      using hle
  · exact (Nat.mul_le_mul_right r (Nat.le_mul_of_pos_right p hq)).trans
      (mul_mul_le_of_rank_mm hK h)

/-- A rank decomposition of `⟨v, v, v⟩` has at least `v ^ 2` terms. -/
theorem mul_self_le_of_rank_mm {v s : ℕ} (h : Rank s (mm v v v : Tensor K _ _ _)) : v * v ≤ s := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  · exact mul_le_of_rank_mm hv h

end Tensor

end Cslib
