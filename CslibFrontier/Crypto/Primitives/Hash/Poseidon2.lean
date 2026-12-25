/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Crypto.Primitives.Hash.Sponge
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Poseidon2 Algebraic Permutation and Sponge Instantiation

Generic algebraic formalization of the Poseidon2 permutation ([GrassiKhovratovichSchofnegger2023],
locator not verified) over an arbitrary semiring or field `F` on width `t = 4 * k`, together with
explicit computable inverses, bijectivity theorems, and a rate/capacity lifting for the sponge
construction ([BertoniDaemenPeetersVanAssche2008];
`CslibFrontier/Crypto/Primitives/Hash/Sponge.lean`).

## Scope

* Citations to [GrassiKhovratovichSchofnegger2023] carry `"locator not verified"` because the
  primary PDF was not inspected locally.
* State widths are multiples of four (`t = 4 * k`): `applyExtLinear` applies `extBlock` directly
  when `k ≤ 1` (matching `M_E = M_4` at `t = 4`) and `(I_k + J_k) ⊗ extBlock =
  circ(2·extBlock, extBlock, …, extBlock)` when `k ≥ 2`. Poseidon2 widths `t ∈ {2, 3}` are outside
  scope, and `k = 0` is admitted only as the degenerate 1-element state space `Fin 0 → F`.
* Two concrete `4 × 4` blocks are provided: the canonical non-circulant Poseidon2 matrix `applyM4`
  (`[[5, 7, 1, 3], [4, 6, 1, 1], [1, 3, 5, 7], [1, 1, 4, 6]]`, `det = -64`, invertible when
  `(2 : F) ≠ 0`, from [GrassiKhovratovichSchofnegger2023], locator not verified) and the Plonky3
  row-circulant MDS block `applyM4Circ` (`circ(2, 3, 1, 1)`, `det = -35`, invertible when
  `(35 : F) ≠ 0`, distinct from [GrassiKhovratovichSchofnegger2023]'s `M_4` and distinct from
  Mathlib's column-circulant `Matrix.circulant`).
* `applyIntLinear` computes `M_I = diag(cfg.diag) + 1·1ᵀ`, whose diagonal entries are
  `cfg.diag i + 1` (i.e., `cfg.diag i = μ_i - 1` relative to
  [GrassiKhovratovichSchofnegger2023]'s diagonal notation `μ_i`).
* `poseidon2SpongePerm` lifts the permutation to the unkeyed zero-IV, additive-rate, unpadded block
  sponge of `Cslib.Crypto.Sponge` ([BertoniDaemenPeetersVanAssche2008]), placing rate in lanes
  `0..r-1` and capacity in lanes `r..4k-1`; domain-separation capacity IVs, message padding,
  overwrite mode, and feed-forward compression modes are out of scope.
* Grain-LFSR round-constant generation, MDS/branch-number analysis, and algebraic cryptanalysis
  (Gröbner basis, interpolation, or differential/linear trail bounds) are out of scope.

## Main definitions

* `Cslib.Crypto.Poseidon2.sbox`: the power S-box `x ↦ x ^ d`.
* `Cslib.Crypto.Poseidon2.applyM4`, `applyM4Inv`: canonical Poseidon2 `4 × 4` block `M_4` and its
  explicit inverse `(1 / 8) * [[−1, 3, −6, 7], [1, −1, 4, −5], [−6, 7, −1, 3], [4, −5, 1, −1]]`.
* `Cslib.Crypto.Poseidon2.applyM4Circ`, `applyM4CircInv`: Plonky3 row-circulant `4 × 4` block
  `circ(2, 3, 1, 1)` and its explicit inverse `(1 / 35) * circ(-4, 3, -11, 17)`.
* `Cslib.Crypto.Poseidon2.applyM4Blocks`: block-wise lifting of any `4 × 4` block to width `4 * k`.
* `Cslib.Crypto.Poseidon2.addColSums`, `subColSums`, `applyExtLinear`, `applyExtLinearInv`:
  column-sum mixing, the external linear layer `M_E`, and their explicit inverses.
* `Cslib.Crypto.Poseidon2.applyIntLinear`, `applyIntLinearInv`: the internal linear layer
  `M_I = diag(cfg.diag) + 1·1ᵀ` and its field-level Sherman–Morrison inverse.
* `Cslib.Crypto.Poseidon2.Poseidon2Config`, `externalRound`, `internalRound`, `poseidon2Perm`,
  `poseidon2PermInv`, `poseidon2Equiv`: parameterized configuration, round maps, permutation,
  explicit computable inverse, and computable `Equiv.Perm`.
* `Cslib.Crypto.Poseidon2.stateSplitEquiv`, `poseidon2SpongePerm`: rate/capacity equivalence via
  `Fin.appendEquiv` and sponge-lifted permutation.

## Main results

* `Cslib.Crypto.Poseidon2.sbox_comp_of_bezout`, `sbox_bijective_of_bezout`: power S-box inversion
  and bijectivity over any finite `[GroupWithZero F]` from a Bézout exponent witness.
* `Cslib.Crypto.Poseidon2.applyM4Inv_left`, `applyM4Inv_right`, `applyM4_bijective`: invertibility
  of canonical `M_4` whenever `(2 : F) ≠ 0`.
* `Cslib.Crypto.Poseidon2.applyM4CircInv_left`, `applyM4CircInv_right`, `applyM4Circ_bijective`:
  invertibility of row-circulant `circ(2, 3, 1, 1)` whenever `(35 : F) ≠ 0`.
* `Cslib.Crypto.Poseidon2.applyM4Blocks_comp`, `applyM4Blocks_bijective`: block-wise lifting
  inversion and bijectivity.
* `Cslib.Crypto.Poseidon2.subColSums_left`, `subColSums_right`, `addColSums_bijective`: column-sum
  inversion and bijectivity whenever `((k + 1 : ℕ) : F) ≠ 0`.
* `Cslib.Crypto.Poseidon2.applyExtLinearInv_left`, `applyExtLinearInv_right`,
  `applyExtLinear_bijective`: external linear layer inversion and bijectivity for all `k`.
* `Cslib.Crypto.Poseidon2.applyIntLinearInv_left`, `applyIntLinearInv_right`,
  `applyIntLinear_bijective`: Sherman–Morrison inversion and bijectivity of `M_I`.
* `Cslib.Crypto.Poseidon2.poseidon2PermInv_left`, `poseidon2PermInv_right`,
  `poseidon2Perm_bijective`: full permutation inversion and bijectivity.
* `Cslib.Crypto.Poseidon2.poseidon2SpongePerm_bijective`: sponge-lifted permutation bijectivity.

## References

* [L. Grassi, D. Khovratovich, M. Schofnegger, *Poseidon2: A Faster Version of the Poseidon Hash
  Function*][GrassiKhovratovichSchofnegger2023], AFRICACRYPT 2023, LNCS 14064, pp. 177–203
  (IACR ePrint 2023/323, locator not verified).
* [G. Bertoni, J. Daemen, M. Peeters, G. Van Assche, *On the Indifferentiability of the Sponge
  Construction*][BertoniDaemenPeetersVanAssche2008].
-/

public section

namespace Cslib.Crypto.Poseidon2

open scoped BigOperators

/-! ### 1. Algebraic Primitives and Explicit Inverses -/

section Primitives

/-- Algebraic Poseidon2 power S-box `x ↦ x ^ d`. -/
@[expose] def sbox {F : Type*} [Monoid F] (d : ℕ) (x : F) : F := x ^ d

private theorem sbox_comm {F : Type*} [Monoid F] (a b : ℕ) (x : F) :
    sbox a (sbox b x) = sbox b (sbox a x) := by
  dsimp only [sbox]
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- S-box inversion `sbox dInv (sbox d x) = x` over any finite group with zero `F` from a Bézout
witness `d * dInv = 1 + q * (Fintype.card F - 1)`. -/
theorem sbox_comp_of_bezout {F : Type*} [GroupWithZero F] [Fintype F] {d dInv q : ℕ}
    (hbez : d * dInv = 1 + q * (Fintype.card F - 1)) (x : F) : sbox dInv (sbox d x) = x := by
  dsimp only [sbox]
  rw [← pow_mul, hbez]
  by_cases hx : x = 0
  · subst hx
    exact zero_pow (by omega)
  · rw [pow_add, pow_one, mul_comm q, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx,
      one_pow, mul_one]

/-- Bijectivity of `sbox d` over any finite group with zero `F` from
`d * dInv = 1 + q * (Fintype.card F - 1)`. -/
theorem sbox_bijective_of_bezout {F : Type*} [GroupWithZero F] [Fintype F] {d dInv q : ℕ}
    (hbez : d * dInv = 1 + q * (Fintype.card F - 1)) : Function.Bijective (sbox (F := F) d) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨sbox dInv, sbox_comp_of_bezout hbez, sbox_comp_of_bezout ((mul_comm dInv d).trans hbez)⟩

/-- Canonical `4 × 4` Poseidon2 external block matrix
`M_4 = [[5, 7, 1, 3], [4, 6, 1, 1], [1, 3, 5, 7], [1, 1, 4, 6]]` (`det = -64`,
[GrassiKhovratovichSchofnegger2023], locator not verified). -/
@[expose] def applyM4 {F : Type*} [Semiring F] (x : Fin 4 → F) : Fin 4 → F
  | ⟨0, _⟩ => 5 * x 0 + 7 * x 1 + x 2 + 3 * x 3
  | ⟨1, _⟩ => 4 * x 0 + 6 * x 1 + x 2 + x 3
  | ⟨2, _⟩ => 5 * x 2 + 7 * x 3 + x 0 + 3 * x 1
  | ⟨3, _⟩ => 4 * x 2 + 6 * x 3 + x 0 + x 1

/-- Explicit inverse `M_4⁻¹ = (1 / 8) * [[-1, 3, -6, 7], [1, -1, 4, -5], [-6, 7, -1, 3],
[4, -5, 1, -1]]` over any division ring with `(2 : F) ≠ 0`. -/
@[expose] def applyM4Inv {F : Type*} [DivisionRing F] (y : Fin 4 → F) : Fin 4 → F
  | ⟨0, _⟩ => (-y 0 + 3 * y 1 - 6 * y 2 + 7 * y 3) * (8 : F)⁻¹
  | ⟨1, _⟩ => (y 0 - y 1 + 4 * y 2 - 5 * y 3) * (8 : F)⁻¹
  | ⟨2, _⟩ => (-y 2 + 3 * y 3 - 6 * y 0 + 7 * y 1) * (8 : F)⁻¹
  | ⟨3, _⟩ => (y 2 - y 3 + 4 * y 0 - 5 * y 1) * (8 : F)⁻¹

private theorem eight_mul_inv {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    (8 : F) * (8 : F)⁻¹ = 1 := by
  have h8 : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by ring]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  exact mul_inv_cancel₀ h8

private theorem m4_left_pair {F : Type*} [Field F] (h1 : (8 : F) * (8 : F)⁻¹ = 1) (a b c d : F) :
    (-(5 * a + 7 * b + c + 3 * d) + 3 * (4 * a + 6 * b + c + d) -
        6 * (5 * c + 7 * d + a + 3 * b) + 7 * (4 * c + 6 * d + a + b)) * (8 : F)⁻¹ = a ∧
    ((5 * a + 7 * b + c + 3 * d) - (4 * a + 6 * b + c + d) +
        4 * (5 * c + 7 * d + a + 3 * b) - 5 * (4 * c + 6 * d + a + b)) * (8 : F)⁻¹ = b :=
  ⟨by linear_combination a * h1, by linear_combination b * h1⟩

private theorem m4_right_pair {F : Type*} [Field F] (h1 : (8 : F) * (8 : F)⁻¹ = 1) (a b c d : F) :
    5 * ((-a + 3 * b - 6 * c + 7 * d) * (8 : F)⁻¹) +
        7 * ((a - b + 4 * c - 5 * d) * (8 : F)⁻¹) +
        (-c + 3 * d - 6 * a + 7 * b) * (8 : F)⁻¹ +
        3 * ((c - d + 4 * a - 5 * b) * (8 : F)⁻¹) = a ∧
    4 * ((-a + 3 * b - 6 * c + 7 * d) * (8 : F)⁻¹) +
        6 * ((a - b + 4 * c - 5 * d) * (8 : F)⁻¹) +
        (-c + 3 * d - 6 * a + 7 * b) * (8 : F)⁻¹ +
        (c - d + 4 * a - 5 * b) * (8 : F)⁻¹ = b :=
  ⟨by linear_combination a * h1, by linear_combination b * h1⟩

private theorem fin4_ext {α : Type*} {f g : Fin 4 → α}
    (h01 : f 0 = g 0 ∧ f 1 = g 1) (h23 : f 2 = g 2 ∧ f 3 = g 3) : f = g := by
  funext i
  fin_cases i
  · exact h01.1
  · exact h01.2
  · exact h23.1
  · exact h23.2

/-- Left inverse property `M_4⁻¹ (M_4 x) = x` whenever `(2 : F) ≠ 0`. -/
theorem applyM4Inv_left {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (x : Fin 4 → F) :
    applyM4Inv (applyM4 x) = x :=
  fin4_ext (m4_left_pair (eight_mul_inv h2) (x 0) (x 1) (x 2) (x 3))
    (m4_left_pair (eight_mul_inv h2) (x 2) (x 3) (x 0) (x 1))

/-- Right inverse property `M_4 (M_4⁻¹ y) = y` whenever `(2 : F) ≠ 0`. -/
theorem applyM4Inv_right {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (y : Fin 4 → F) :
    applyM4 (applyM4Inv y) = y :=
  fin4_ext (m4_right_pair (eight_mul_inv h2) (y 0) (y 1) (y 2) (y 3))
    (m4_right_pair (eight_mul_inv h2) (y 2) (y 3) (y 0) (y 1))

/-- Bijectivity of canonical `M_4` whenever `(2 : F) ≠ 0`. -/
theorem applyM4_bijective {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    Function.Bijective (applyM4 (F := F)) :=
  Function.bijective_iff_has_inverse.mpr ⟨applyM4Inv, applyM4Inv_left h2, applyM4Inv_right h2⟩

/-- Plonky3 row-circulant `4 × 4` MDS block `circ(2, 3, 1, 1)` (`det = -35`), using the
row-circulant convention `M_{i,j} = v_{j - i}` (distinct from Mathlib's column-circulant
`Matrix.circulant v i j = v (i - j)` and distinct from [GrassiKhovratovichSchofnegger2023]'s
canonical `applyM4`). -/
@[expose] def applyM4Circ {F : Type*} [Semiring F] (x : Fin 4 → F) (i : Fin 4) : F :=
  2 * x i + 3 * x (i + 1) + x (i + 2) + x (i + 3)

/-- Explicit inverse `(1 / 35) * circ(-4, 3, -11, 17)` of `applyM4Circ` when `(35 : F) ≠ 0`. -/
@[expose] def applyM4CircInv {F : Type*} [DivisionRing F] (y : Fin 4 → F) (i : Fin 4) : F :=
  (-4 * y i + 3 * y (i + 1) - 11 * y (i + 2) + 17 * y (i + 3)) * (35 : F)⁻¹

private theorem fin4_shifts (i : Fin 4) :
    i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i + 3 ∧ i + 1 + 3 = i ∧
    i + 2 + 1 = i + 3 ∧ i + 2 + 2 = i ∧ i + 2 + 3 = i + 1 ∧
    i + 3 + 1 = i ∧ i + 3 + 2 = i + 1 ∧ i + 3 + 3 = i + 2 := by
  fin_cases i <;> decide

/-- Left inverse property `applyM4CircInv (applyM4Circ x) = x` whenever `(35 : F) ≠ 0`. -/
theorem applyM4CircInv_left {F : Type*} [Field F] (h35 : (35 : F) ≠ 0) (x : Fin 4 → F) :
    applyM4CircInv (applyM4Circ x) = x := by
  funext i
  obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := fin4_shifts i
  dsimp only [applyM4CircInv, applyM4Circ]
  rw [h11, h12, h13, h21, h22, h23, h31, h32, h33]
  linear_combination x i * mul_inv_cancel₀ h35

/-- Right inverse property `applyM4Circ (applyM4CircInv y) = y` whenever `(35 : F) ≠ 0`. -/
theorem applyM4CircInv_right {F : Type*} [Field F] (h35 : (35 : F) ≠ 0) (y : Fin 4 → F) :
    applyM4Circ (applyM4CircInv y) = y := by
  funext i
  obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := fin4_shifts i
  dsimp only [applyM4Circ, applyM4CircInv]
  rw [h11, h12, h13, h21, h22, h23, h31, h32, h33]
  linear_combination y i * mul_inv_cancel₀ h35

/-- Bijectivity of `applyM4Circ` whenever `(35 : F) ≠ 0`. -/
theorem applyM4Circ_bijective {F : Type*} [Field F] (h35 : (35 : F) ≠ 0) :
    Function.Bijective (applyM4Circ (F := F)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨applyM4CircInv, applyM4CircInv_left h35, applyM4CircInv_right h35⟩

/-- Apply a `4 × 4` block transformation `extBlock` independently to each 4-element chunk of
`Fin (4 * k) → F`. -/
@[expose] def applyM4Blocks {F : Type*} (extBlock : (Fin 4 → F) → (Fin 4 → F)) (k : ℕ)
    (st : Fin (4 * k) → F) (i : Fin (4 * k)) : F :=
  extBlock (fun r : Fin 4 => st ⟨4 * (i.val / 4) + r.val, by omega⟩)
    ⟨i.val % 4, Nat.mod_lt _ (by omega)⟩

/-- Composition/inversion property for `applyM4Blocks`: lifting inverse `4 × 4` blocks yields
inverse block-wise maps on `Fin (4 * k) → F`. -/
theorem applyM4Blocks_comp {F : Type*} {f g : (Fin 4 → F) → (Fin 4 → F)}
    (hfg : ∀ x, g (f x) = x) (k : ℕ) (st : Fin (4 * k) → F) :
    applyM4Blocks g k (applyM4Blocks f k st) = st := by
  funext i
  dsimp only [applyM4Blocks]
  have hslice : (fun r : Fin 4 =>
      f (fun r' : Fin 4 => st ⟨4 * ((4 * (i.val / 4) + r.val) / 4) + r'.val, by omega⟩)
        ⟨(4 * (i.val / 4) + r.val) % 4, Nat.mod_lt _ (by omega)⟩) =
      f (fun r' : Fin 4 => st ⟨4 * (i.val / 4) + r'.val, by omega⟩) := by
    funext r
    have hdiv : (4 * (i.val / 4) + r.val) / 4 = i.val / 4 := by omega
    have hmod : (4 * (i.val / 4) + r.val) % 4 = r.val := by omega
    simp only [hdiv, hmod]
  rw [hslice, hfg]
  exact congrArg st (Fin.ext (by dsimp only; omega))

/-- Bijectivity of `applyM4Blocks extBlock k` for any bijective `4 × 4` block `extBlock`. -/
theorem applyM4Blocks_bijective {F : Type*} {extBlock : (Fin 4 → F) → (Fin 4 → F)}
    (hB : Function.Bijective extBlock) (k : ℕ) :
    Function.Bijective (applyM4Blocks extBlock k) := by
  obtain ⟨extBlockInv, hL, hR⟩ := Function.bijective_iff_has_inverse.mp hB
  exact Function.bijective_iff_has_inverse.mpr
    ⟨applyM4Blocks extBlockInv k, applyM4Blocks_comp hL k, applyM4Blocks_comp hR k⟩

/-- Add per-lane column sums across `k` four-element blocks: `(I_k + J_k) ⊗ I_4`. -/
@[expose] def addColSums {F : Type*} [AddCommMonoid F] (k : ℕ)
    (v : Fin (4 * k) → F) (i : Fin (4 * k)) : F :=
  v i + ∑ b : Fin k, v ⟨4 * b.val + i.val % 4, by omega⟩

/-- Explicit inverse of `addColSums k`: `(I_k - (k + 1)⁻¹ J_k) ⊗ I_4`. -/
@[expose] def subColSums {F : Type*} [Field F] (k : ℕ)
    (y : Fin (4 * k) → F) (i : Fin (4 * k)) : F :=
  y i - ((k + 1 : ℕ) : F)⁻¹ * ∑ b : Fin k, y ⟨4 * b.val + i.val % 4, by omega⟩

private def colSumStep {F : Type*} [CommRing F] (k : ℕ) (c : F)
    (u : Fin (4 * k) → F) (i : Fin (4 * k)) : F :=
  u i + c * ∑ m : Fin k, u ⟨4 * m.val + i.val % 4, by omega⟩

private theorem colSumStep_comp {F : Type*} [CommRing F] (k : ℕ) (a b : F)
    (hab : a + b + (k : F) * a * b = 0) (v : Fin (4 * k) → F) :
    colSumStep k b (colSumStep k a v) = v := by
  funext i
  dsimp only [colSumStep]
  set j := i.val % 4
  have hj : j < 4 := Nat.mod_lt _ (by omega)
  set S : F := ∑ m : Fin k, v ⟨4 * m.val + j, by omega⟩
  have hsum : (∑ m : Fin k, (v ⟨4 * m.val + j, by omega⟩ +
      a * ∑ m' : Fin k, v ⟨4 * m'.val + (4 * m.val + j) % 4, by omega⟩)) =
      (1 + (k : F) * a) * S := by
    have hterm : ∀ m : Fin k,
        (∑ m' : Fin k, v ⟨4 * m'.val + (4 * m.val + j) % 4, by omega⟩) = S := fun m =>
      Finset.sum_congr rfl fun m' _ => congrArg v (Fin.ext (by dsimp only; omega))
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    change S + (k : F) * (a * S) = (1 + (k : F) * a) * S
    ring
  rw [hsum]
  linear_combination S * hab

private theorem subColSums_inv {F : Type*} [Field F] (k : ℕ) (hk1 : ((k + 1 : ℕ) : F) ≠ 0) :
    (∀ v : Fin (4 * k) → F, subColSums k (addColSums k v) = v) ∧
    (∀ y : Fin (4 * k) → F, addColSums k (subColSums k y) = y) := by
  have hcast : ((k + 1 : ℕ) : F) = (k : F) + 1 := by rw [Nat.cast_add, Nat.cast_one]
  have h1 : ((k + 1 : ℕ) : F) * ((k + 1 : ℕ) : F)⁻¹ = 1 := mul_inv_cancel₀ hk1
  have hc : (1 : F) + (-((k + 1 : ℕ) : F)⁻¹) + (k : F) * 1 * (-((k + 1 : ℕ) : F)⁻¹) = 0 := by
    linear_combination -h1 + ((k + 1 : ℕ) : F)⁻¹ * hcast
  have ha : ∀ u : Fin (4 * k) → F, addColSums k u = colSumStep k 1 u :=
    fun u => funext fun i => by dsimp only [addColSums, colSumStep]; ring
  have hs : ∀ u : Fin (4 * k) → F, subColSums k u = colSumStep k (-((k + 1 : ℕ) : F)⁻¹) u :=
    fun u => funext fun i => by dsimp only [subColSums, colSumStep]; ring
  exact ⟨fun v => by rw [ha, hs]; exact colSumStep_comp k 1 _ hc v,
    fun y => by rw [ha, hs]; exact colSumStep_comp k _ 1 (by linear_combination hc) y⟩

/-- Left inverse property `subColSums k (addColSums k v) = v` when `((k + 1 : ℕ) : F) ≠ 0`. -/
theorem subColSums_left {F : Type*} [Field F] (k : ℕ) (hk1 : ((k + 1 : ℕ) : F) ≠ 0)
    (v : Fin (4 * k) → F) : subColSums k (addColSums k v) = v :=
  (subColSums_inv k hk1).1 v

/-- Right inverse property `addColSums k (subColSums k y) = y` when `((k + 1 : ℕ) : F) ≠ 0`. -/
theorem subColSums_right {F : Type*} [Field F] (k : ℕ) (hk1 : ((k + 1 : ℕ) : F) ≠ 0)
    (y : Fin (4 * k) → F) : addColSums k (subColSums k y) = y :=
  (subColSums_inv k hk1).2 y

/-- Bijectivity of `addColSums k` whenever `((k + 1 : ℕ) : F) ≠ 0`. -/
theorem addColSums_bijective {F : Type*} [Field F] (k : ℕ) (hk1 : ((k + 1 : ℕ) : F) ≠ 0) :
    Function.Bijective (addColSums (F := F) k) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨subColSums k, subColSums_left k hk1, subColSums_right k hk1⟩

/-- External linear layer on width `4 * k`: `applyM4Blocks extBlock k` when `k ≤ 1` (matching
`M_E = M_4` at `t = 4`), and `(I_k + J_k) ⊗ extBlock = circ(2·extBlock, extBlock, …, extBlock)`
when `k ≥ 2` ([GrassiKhovratovichSchofnegger2023], locator not verified). -/
@[expose] def applyExtLinear {F : Type*} [AddCommMonoid F]
    (extBlock : (Fin 4 → F) → (Fin 4 → F)) (k : ℕ) (st : Fin (4 * k) → F) : Fin (4 * k) → F :=
  if k ≤ 1 then applyM4Blocks extBlock k st
  else addColSums k (applyM4Blocks extBlock k st)

/-- Explicit inverse of `applyExtLinear extBlock k` over `[Field F]`. -/
@[expose] def applyExtLinearInv {F : Type*} [Field F]
    (extBlockInv : (Fin 4 → F) → (Fin 4 → F)) (k : ℕ) (y : Fin (4 * k) → F) : Fin (4 * k) → F :=
  if k ≤ 1 then applyM4Blocks extBlockInv k y
  else applyM4Blocks extBlockInv k (subColSums k y)

/-- Left inverse property for `applyExtLinear`. -/
theorem applyExtLinearInv_left {F : Type*} [Field F]
    {extBlock extBlockInv : (Fin 4 → F) → (Fin 4 → F)}
    (hL : ∀ x, extBlockInv (extBlock x) = x) (k : ℕ)
    (hk1 : 2 ≤ k → ((k + 1 : ℕ) : F) ≠ 0) (st : Fin (4 * k) → F) :
    applyExtLinearInv extBlockInv k (applyExtLinear extBlock k st) = st := by
  dsimp only [applyExtLinearInv, applyExtLinear]
  by_cases hk : k ≤ 1
  · simp only [hk, ↓reduceIte]
    exact applyM4Blocks_comp hL k st
  · simp only [hk, ↓reduceIte]
    rw [subColSums_left k (hk1 (by omega))]
    exact applyM4Blocks_comp hL k st

/-- Right inverse property for `applyExtLinear`. -/
theorem applyExtLinearInv_right {F : Type*} [Field F]
    {extBlock extBlockInv : (Fin 4 → F) → (Fin 4 → F)}
    (hR : ∀ y, extBlock (extBlockInv y) = y) (k : ℕ)
    (hk1 : 2 ≤ k → ((k + 1 : ℕ) : F) ≠ 0) (y : Fin (4 * k) → F) :
    applyExtLinear extBlock k (applyExtLinearInv extBlockInv k y) = y := by
  dsimp only [applyExtLinear, applyExtLinearInv]
  by_cases hk : k ≤ 1
  · simp only [hk, ↓reduceIte]
    exact applyM4Blocks_comp hR k y
  · simp only [hk, ↓reduceIte]
    rw [applyM4Blocks_comp hR k, subColSums_right k (hk1 (by omega))]

/-- Bijectivity of `applyExtLinear extBlock k` whenever `extBlock` is bijective and
`2 ≤ k → ((k + 1 : ℕ) : F) ≠ 0`. -/
theorem applyExtLinear_bijective {F : Type*} [Field F] {extBlock : (Fin 4 → F) → (Fin 4 → F)}
    (hB : Function.Bijective extBlock) (k : ℕ) (hk1 : 2 ≤ k → ((k + 1 : ℕ) : F) ≠ 0) :
    Function.Bijective (applyExtLinear extBlock k) := by
  obtain ⟨extBlockInv, hL, hR⟩ := Function.bijective_iff_has_inverse.mp hB
  exact Function.bijective_iff_has_inverse.mpr
    ⟨applyExtLinearInv extBlockInv k, applyExtLinearInv_left hL k hk1,
      applyExtLinearInv_right hR k hk1⟩

/-- Internal linear layer `M_I = diag(diag) + 1·1ᵀ` on width `t`: `y_i = diag i * x_i + ∑_j x_j`.
Its diagonal entries are `diag i + 1` (`diag i = μ_i - 1` relative to
[GrassiKhovratovichSchofnegger2023]'s diagonal notation `μ_i`, locator not verified). -/
@[expose] def applyIntLinear {F : Type*} [Semiring F] {t : ℕ}
    (diag : Fin t → F) (st : Fin t → F) (i : Fin t) : F :=
  diag i * st i + ∑ j : Fin t, st j

/-- Field-level Sherman–Morrison inverse of `M_I = diag(diag) + 1·1ᵀ`:
`x_i = (diag i)⁻¹ * (y_i - (1 + ∑_j (diag j)⁻¹)⁻¹ * ∑_j (diag j)⁻¹ * y_j)`. -/
@[expose] def applyIntLinearInv {F : Type*} [Field F] {t : ℕ}
    (diag : Fin t → F) (y : Fin t → F) (i : Fin t) : F :=
  (diag i)⁻¹ * (y i - (1 + ∑ j : Fin t, (diag j)⁻¹)⁻¹ * ∑ j : Fin t, (diag j)⁻¹ * y j)

section IntLinearInv

variable {F : Type*} [Field F] {t : ℕ} (diag : Fin t → F)

/-- Left inverse property of the Sherman–Morrison inverse of `M_I`. -/
theorem applyIntLinearInv_left (hdiag : ∀ i, diag i ≠ 0)
    (hdenom : 1 + ∑ j : Fin t, (diag j)⁻¹ ≠ 0) (st : Fin t → F) :
    applyIntLinearInv diag (applyIntLinear diag st) = st := by
  have hdi : ∀ i, diag i * (diag i)⁻¹ = 1 := fun i => mul_inv_cancel₀ (hdiag i)
  have hden : (1 + ∑ j : Fin t, (diag j)⁻¹)⁻¹ * (1 + ∑ j : Fin t, (diag j)⁻¹) = 1 :=
    inv_mul_cancel₀ hdenom
  funext i
  dsimp only [applyIntLinearInv, applyIntLinear]
  set S : F := ∑ j : Fin t, st j
  have hsum : (∑ j : Fin t, (diag j)⁻¹ * (diag j * st j + S)) =
      (1 + ∑ j : Fin t, (diag j)⁻¹) * S := by
    have hterm : ∀ j : Fin t, (diag j)⁻¹ * (diag j * st j + S) = st j + (diag j)⁻¹ * S :=
      fun j => by rw [mul_add, ← mul_assoc, mul_comm (diag j)⁻¹ (diag j), hdi j, one_mul]
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    dsimp only [S]
    ring
  rw [hsum, ← mul_assoc, hden, one_mul]
  linear_combination st i * hdi i

/-- Right inverse property of the Sherman–Morrison inverse of `M_I`. -/
theorem applyIntLinearInv_right (hdiag : ∀ i, diag i ≠ 0)
    (hdenom : 1 + ∑ j : Fin t, (diag j)⁻¹ ≠ 0) (y : Fin t → F) :
    applyIntLinear diag (applyIntLinearInv diag y) = y := by
  have hdi : ∀ i, diag i * (diag i)⁻¹ = 1 := fun i => mul_inv_cancel₀ (hdiag i)
  have hden : (1 + ∑ j : Fin t, (diag j)⁻¹) * (1 + ∑ j : Fin t, (diag j)⁻¹)⁻¹ = 1 :=
    mul_inv_cancel₀ hdenom
  funext i
  dsimp only [applyIntLinear, applyIntLinearInv]
  set D : F := ∑ j : Fin t, (diag j)⁻¹
  set W : F := ∑ j : Fin t, (diag j)⁻¹ * y j
  set s : F := (1 + D)⁻¹ * W
  have hsum : (∑ j : Fin t, (diag j)⁻¹ * (y j - s)) = s := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change W - D * s = s
    dsimp only [s]
    have hden' : (1 + D) * (1 + D)⁻¹ = 1 := hden
    linear_combination -W * hden'
  rw [hsum]
  linear_combination (y i - s) * hdi i

/-- Bijectivity of `applyIntLinear diag` whenever every `diag i ≠ 0` and
`1 + ∑_j (diag j)⁻¹ ≠ 0`. -/
theorem applyIntLinear_bijective (hdiag : ∀ i, diag i ≠ 0)
    (hdenom : 1 + ∑ j : Fin t, (diag j)⁻¹ ≠ 0) :
    Function.Bijective (applyIntLinear diag) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨applyIntLinearInv diag, applyIntLinearInv_left diag hdiag hdenom,
      applyIntLinearInv_right diag hdiag hdenom⟩

end IntLinearInv

end Primitives

/-! ### 2. Parameterized Poseidon2 Permutation, Explicit Inverse, and Bijectivity -/

section Permutation

/-- Algebraic Poseidon2 configuration over `F` for state width `t = 4 * k`
([GrassiKhovratovichSchofnegger2023], locator not verified). -/
structure Poseidon2Config (F : Type*) (k : ℕ) where
  /-- `4 × 4` block linear map applied to each chunk in `M_E` (e.g., canonical `applyM4` or
  Plonky3 row-circulant `applyM4Circ`). -/
  extBlock : (Fin 4 → F) → (Fin 4 → F)
  /-- Power S-box degree `d`. -/
  sboxDeg : ℕ
  /-- Half the number of external rounds (`R_F / 2`). -/
  rfHalf : ℕ
  /-- Number of internal rounds (`R_P`). -/
  rp : ℕ
  /-- Off-sum diagonal shifts for `M_I = diag(diag) + 1·1ᵀ`; the diagonal entries of `M_I` are
  `diag i + 1` (i.e., `diag i = μ_i - 1` in [GrassiKhovratovichSchofnegger2023]'s notation,
  locator not verified). -/
  diag : Fin (4 * k) → F
  /-- Initial external round constants. -/
  rcExtInit : Fin rfHalf → Fin (4 * k) → F
  /-- Internal round constants (added on lane `0` only). -/
  rcInt : Fin rp → F
  /-- Terminal external round constants. -/
  rcExtTerm : Fin rfHalf → Fin (4 * k) → F

/-- One Poseidon2 external round: add round constants, apply S-box lane-wise, then `M_E`. -/
@[expose] def externalRound {F : Type*} [Semiring F] {k : ℕ} (cfg : Poseidon2Config F k)
    (rc st : Fin (4 * k) → F) : Fin (4 * k) → F :=
  applyExtLinear cfg.extBlock k fun i => sbox cfg.sboxDeg (st i + rc i)

/-- One Poseidon2 internal round: add constant and apply S-box on lane `0` only, then `M_I`. -/
@[expose] def internalRound {F : Type*} [Semiring F] {k : ℕ} (cfg : Poseidon2Config F k)
    (rc : F) (st : Fin (4 * k) → F) : Fin (4 * k) → F :=
  applyIntLinear cfg.diag fun i => if i.val = 0 then sbox cfg.sboxDeg (st i + rc) else st i

/-- Full algebraic Poseidon2 permutation: initial `M_E`, `rfHalf` external rounds, `rp` internal
rounds, and `rfHalf` terminal external rounds via `Fin.foldl`
([GrassiKhovratovichSchofnegger2023], locator not verified). -/
@[expose] def poseidon2Perm {F : Type*} [Semiring F] {k : ℕ} (cfg : Poseidon2Config F k)
    (st : Fin (4 * k) → F) : Fin (4 * k) → F :=
  let s0 := applyExtLinear cfg.extBlock k st
  let s1 := Fin.foldl cfg.rfHalf (fun s r => externalRound cfg (cfg.rcExtInit r) s) s0
  let s2 := Fin.foldl cfg.rp (fun s r => internalRound cfg (cfg.rcInt r) s) s1
  Fin.foldl cfg.rfHalf (fun s r => externalRound cfg (cfg.rcExtTerm r) s) s2

/-- Explicit computable inverse of `poseidon2Perm cfg` over `[Field F]` via `Fin.foldr`, given an
inverse `extBlockInv` for `cfg.extBlock` and an inverse S-box exponent `dInv`. -/
@[expose] def poseidon2PermInv {F : Type*} [Field F] {k : ℕ} (cfg : Poseidon2Config F k)
    (extBlockInv : (Fin 4 → F) → (Fin 4 → F)) (dInv : ℕ)
    (st : Fin (4 * k) → F) : Fin (4 * k) → F :=
  let extInv (rc s : Fin (4 * k) → F) (i : Fin (4 * k)) : F :=
    sbox dInv (applyExtLinearInv extBlockInv k s i) - rc i
  let intInv (rc : F) (s : Fin (4 * k) → F) (i : Fin (4 * k)) : F :=
    let v := applyIntLinearInv cfg.diag s i
    if i.val = 0 then sbox dInv v - rc else v
  let s2 := Fin.foldr cfg.rfHalf (fun r => extInv (cfg.rcExtTerm r)) st
  let s1 := Fin.foldr cfg.rp (fun r => intInv (cfg.rcInt r)) s2
  let s0 := Fin.foldr cfg.rfHalf (fun r => extInv (cfg.rcExtInit r)) s1
  applyExtLinearInv extBlockInv k s0

private theorem foldr_foldl_left {α : Type*} :
    ∀ {n : ℕ} (step stepInv : Fin n → α → α), (∀ r x, stepInv r (step r x) = x) →
      ∀ x, Fin.foldr n stepInv (Fin.foldl n (fun s r => step r s) x) = x
  | 0, _, _, _, _ => by simp only [Fin.foldl_zero, Fin.foldr_zero]
  | n + 1, step, stepInv, hL, x => by
    rw [Fin.foldl_succ_last, Fin.foldr_succ_last, hL (Fin.last n)]
    exact foldr_foldl_left (fun r => step r.castSucc) (fun r => stepInv r.castSucc)
      (fun r => hL r.castSucc) _

private theorem foldl_foldr_right {α : Type*} :
    ∀ {n : ℕ} (step stepInv : Fin n → α → α), (∀ r y, step r (stepInv r y) = y) →
      ∀ y, Fin.foldl n (fun s r => step r s) (Fin.foldr n stepInv y) = y
  | 0, _, _, _, _ => by simp only [Fin.foldl_zero, Fin.foldr_zero]
  | n + 1, step, stepInv, hR, y => by
    rw [Fin.foldr_succ_last, Fin.foldl_succ_last]
    rw [foldl_foldr_right (fun r => step r.castSucc) (fun r => stepInv r.castSucc)
      (fun r => hR r.castSucc)]
    exact hR (Fin.last n) y

private def extRoundInvGen {F : Type*} [Field F] {k : ℕ}
    (extBlockInv : (Fin 4 → F) → (Fin 4 → F)) (sinv : F → F)
    (rc st : Fin (4 * k) → F) (i : Fin (4 * k)) : F :=
  sinv (applyExtLinearInv extBlockInv k st i) - rc i

private def intRoundInvGen {F : Type*} [Sub F] {k : ℕ} (sinv : F → F)
    (linInv : (Fin (4 * k) → F) → (Fin (4 * k) → F)) (rc : F)
    (st : Fin (4 * k) → F) (i : Fin (4 * k)) : F :=
  if i.val = 0 then sinv (linInv st i) - rc else linInv st i

private def poseidon2PermInvGen {F : Type*} [Field F] {k : ℕ} (cfg : Poseidon2Config F k)
    (extBlockInv : (Fin 4 → F) → (Fin 4 → F)) (sinv : F → F)
    (linInv : (Fin (4 * k) → F) → (Fin (4 * k) → F))
    (st : Fin (4 * k) → F) : Fin (4 * k) → F :=
  let s2 := Fin.foldr cfg.rfHalf (fun r => extRoundInvGen extBlockInv sinv (cfg.rcExtTerm r)) st
  let s1 := Fin.foldr cfg.rp (fun r => intRoundInvGen sinv linInv (cfg.rcInt r)) s2
  let s0 := Fin.foldr cfg.rfHalf (fun r => extRoundInvGen extBlockInv sinv (cfg.rcExtInit r)) s1
  applyExtLinearInv extBlockInv k s0

private theorem poseidon2PermInvGen_left {F : Type*} [Field F] {k : ℕ}
    (cfg : Poseidon2Config F k) (extBlockInv : (Fin 4 → F) → (Fin 4 → F)) (sinv : F → F)
    (linInv : (Fin (4 * k) → F) → (Fin (4 * k) → F))
    (hSL : ∀ x, sinv (sbox cfg.sboxDeg x) = x) (hBL : ∀ x, extBlockInv (cfg.extBlock x) = x)
    (hk1 : 2 ≤ k → ((k + 1 : ℕ) : F) ≠ 0) (hML : ∀ st, linInv (applyIntLinear cfg.diag st) = st)
    (st : Fin (4 * k) → F) :
    poseidon2PermInvGen cfg extBlockInv sinv linInv (poseidon2Perm cfg st) = st := by
  have hEL (rc s : Fin (4 * k) → F) :
      extRoundInvGen extBlockInv sinv rc (externalRound cfg rc s) = s := funext fun i => by
    dsimp only [extRoundInvGen, externalRound]
    rw [applyExtLinearInv_left hBL k hk1, hSL, add_sub_cancel_right]
  have hIL (rc : F) (s : Fin (4 * k) → F) :
      intRoundInvGen sinv linInv rc (internalRound cfg rc s) = s := funext fun i => by
    dsimp only [intRoundInvGen, internalRound]
    rw [hML]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
      rw [hSL, add_sub_cancel_right]
    · simp only [h0, ↓reduceIte]
  dsimp only [poseidon2PermInvGen, poseidon2Perm]
  rw [foldr_foldl_left _ _ (fun r => hEL (cfg.rcExtTerm r)),
    foldr_foldl_left _ _ (fun r => hIL (cfg.rcInt r)),
    foldr_foldl_left _ _ (fun r => hEL (cfg.rcExtInit r)), applyExtLinearInv_left hBL k hk1]

private theorem poseidon2PermInvGen_right {F : Type*} [Field F] {k : ℕ}
    (cfg : Poseidon2Config F k) (extBlockInv : (Fin 4 → F) → (Fin 4 → F)) (sinv : F → F)
    (linInv : (Fin (4 * k) → F) → (Fin (4 * k) → F))
    (hSR : ∀ y, sbox cfg.sboxDeg (sinv y) = y) (hBR : ∀ y, cfg.extBlock (extBlockInv y) = y)
    (hk1 : 2 ≤ k → ((k + 1 : ℕ) : F) ≠ 0) (hMR : ∀ y, applyIntLinear cfg.diag (linInv y) = y)
    (y : Fin (4 * k) → F) :
    poseidon2Perm cfg (poseidon2PermInvGen cfg extBlockInv sinv linInv y) = y := by
  have hER (rc s : Fin (4 * k) → F) :
      externalRound cfg rc (extRoundInvGen extBlockInv sinv rc s) = s := by
    dsimp only [externalRound, extRoundInvGen]
    have hnl : (fun i => sbox cfg.sboxDeg (sinv (applyExtLinearInv extBlockInv k s i) -
        rc i + rc i)) = applyExtLinearInv extBlockInv k s :=
      funext fun i => by rw [sub_add_cancel, hSR]
    rw [hnl, applyExtLinearInv_right hBR k hk1]
  have hIR (rc : F) (s : Fin (4 * k) → F) :
      internalRound cfg rc (intRoundInvGen sinv linInv rc s) = s := by
    dsimp only [internalRound]
    have hnl : (fun i : Fin (4 * k) =>
        if i.val = 0 then sbox cfg.sboxDeg (intRoundInvGen sinv linInv rc s i + rc)
        else intRoundInvGen sinv linInv rc s i) = linInv s := by
      funext i
      dsimp only [intRoundInvGen]
      by_cases h0 : i.val = 0
      · simp only [h0, ↓reduceIte]
        rw [sub_add_cancel, hSR]
      · simp only [h0, ↓reduceIte]
    rw [hnl, hMR]
  dsimp only [poseidon2Perm, poseidon2PermInvGen]
  rw [applyExtLinearInv_right hBR k hk1,
    foldl_foldr_right _ _ (fun r => hER (cfg.rcExtInit r)),
    foldl_foldr_right _ _ (fun r => hIR (cfg.rcInt r)),
    foldl_foldr_right _ _ (fun r => hER (cfg.rcExtTerm r))]

section ExplicitInverse

variable {F : Type*} [Field F] {k : ℕ} (cfg : Poseidon2Config F k)
  (extBlockInv : (Fin 4 → F) → (Fin 4 → F)) (dInv : ℕ)

/-- Left inverse property `poseidon2PermInv cfg extBlockInv dInv (poseidon2Perm cfg st) = st`. -/
theorem poseidon2PermInv_left (hBL : ∀ x, extBlockInv (cfg.extBlock x) = x)
    (hsbox : ∀ x : F, sbox dInv (sbox cfg.sboxDeg x) = x)
    (hk1 : 2 ≤ k → ((k + 1 : ℕ) : F) ≠ 0) (hdiag : ∀ i, cfg.diag i ≠ 0)
    (hdenom : 1 + ∑ j : Fin (4 * k), (cfg.diag j)⁻¹ ≠ 0) (st : Fin (4 * k) → F) :
    poseidon2PermInv cfg extBlockInv dInv (poseidon2Perm cfg st) = st :=
  poseidon2PermInvGen_left cfg extBlockInv (sbox dInv) (applyIntLinearInv cfg.diag) hsbox hBL hk1
    (applyIntLinearInv_left cfg.diag hdiag hdenom) st

/-- Right inverse property `poseidon2Perm cfg (poseidon2PermInv cfg extBlockInv dInv y) = y`. -/
theorem poseidon2PermInv_right (hBR : ∀ y, cfg.extBlock (extBlockInv y) = y)
    (hsbox : ∀ x : F, sbox dInv (sbox cfg.sboxDeg x) = x)
    (hk1 : 2 ≤ k → ((k + 1 : ℕ) : F) ≠ 0) (hdiag : ∀ i, cfg.diag i ≠ 0)
    (hdenom : 1 + ∑ j : Fin (4 * k), (cfg.diag j)⁻¹ ≠ 0) (y : Fin (4 * k) → F) :
    poseidon2Perm cfg (poseidon2PermInv cfg extBlockInv dInv y) = y :=
  poseidon2PermInvGen_right cfg extBlockInv (sbox dInv) (applyIntLinearInv cfg.diag)
    (fun z => (sbox_comm _ _ z).trans (hsbox z)) hBR hk1
    (applyIntLinearInv_right cfg.diag hdiag hdenom) y

/-- Computable `Equiv.Perm (Fin (4 * k) → F)` bundling `poseidon2Perm` and `poseidon2PermInv`. -/
@[expose] def poseidon2Equiv (hBL : ∀ x, extBlockInv (cfg.extBlock x) = x)
    (hBR : ∀ y, cfg.extBlock (extBlockInv y) = y)
    (hsbox : ∀ x : F, sbox dInv (sbox cfg.sboxDeg x) = x)
    (hk1 : 2 ≤ k → ((k + 1 : ℕ) : F) ≠ 0) (hdiag : ∀ i, cfg.diag i ≠ 0)
    (hdenom : 1 + ∑ j : Fin (4 * k), (cfg.diag j)⁻¹ ≠ 0) :
    Equiv.Perm (Fin (4 * k) → F) where
  toFun := poseidon2Perm cfg
  invFun := poseidon2PermInv cfg extBlockInv dInv
  left_inv := poseidon2PermInv_left cfg extBlockInv dInv hBL hsbox hk1 hdiag hdenom
  right_inv := poseidon2PermInv_right cfg extBlockInv dInv hBR hsbox hk1 hdiag hdenom

end ExplicitInverse

/-- General Poseidon2 permutation bijectivity over any field `F` with bijective S-box, bijective
`4 × 4` block `cfg.extBlock`, `2 ≤ k → ((k + 1 : ℕ) : F) ≠ 0`, and bijective internal layer
`M_I`. -/
theorem poseidon2Perm_bijective {F : Type*} [Field F] {k : ℕ} (cfg : Poseidon2Config F k)
    (hsbox : Function.Bijective (sbox (F := F) cfg.sboxDeg))
    (hBlock : Function.Bijective cfg.extBlock) (hk1 : 2 ≤ k → ((k + 1 : ℕ) : F) ≠ 0)
    (hMI : Function.Bijective (applyIntLinear cfg.diag)) :
    Function.Bijective (poseidon2Perm cfg) := by
  obtain ⟨sinv, hSL, hSR⟩ := Function.bijective_iff_has_inverse.mp hsbox
  obtain ⟨extBlockInv, hBL, hBR⟩ := Function.bijective_iff_has_inverse.mp hBlock
  obtain ⟨linInv, hML, hMR⟩ := Function.bijective_iff_has_inverse.mp hMI
  exact Function.bijective_iff_has_inverse.mpr
    ⟨poseidon2PermInvGen cfg extBlockInv sinv linInv,
      poseidon2PermInvGen_left cfg extBlockInv sinv linInv hSL hBL hk1 hML,
      poseidon2PermInvGen_right cfg extBlockInv sinv linInv hSR hBR hk1 hMR⟩

end Permutation

/-! ### 3. Sponge Rate/Capacity Lifting -/

section SpongeIntegration

/-- Split a width-`4 * k` state into rate (`Fin r → F`) and capacity (`Fin c → F`) blocks when
`r + c = 4 * k`, via `finCongr` and `Fin.appendEquiv`. -/
@[expose] def stateSplitEquiv {F : Type*} {k r c : ℕ} (hrc : r + c = 4 * k) :
    (Fin (4 * k) → F) ≃ (Fin r → F) × (Fin c → F) :=
  (Equiv.arrowCongr (finCongr hrc.symm) (Equiv.refl F)).trans (Fin.appendEquiv r c).symm

/-- Lift `poseidon2Perm cfg` to `(Fin r → F) × (Fin c → F)` for use with `Cslib.Crypto.Sponge`. -/
@[expose] def poseidon2SpongePerm {F : Type*} [Semiring F] {k r c : ℕ}
    (cfg : Poseidon2Config F k) (hrc : r + c = 4 * k)
    (st : (Fin r → F) × (Fin c → F)) : (Fin r → F) × (Fin c → F) :=
  stateSplitEquiv hrc (poseidon2Perm cfg ((stateSplitEquiv hrc).symm st))

/-- Bijectivity of the sponge-lifted Poseidon2 permutation `poseidon2SpongePerm cfg hrc`. -/
theorem poseidon2SpongePerm_bijective {F : Type*} [Field F] {k r c : ℕ}
    (cfg : Poseidon2Config F k) (hrc : r + c = 4 * k)
    (hsbox : Function.Bijective (sbox (F := F) cfg.sboxDeg))
    (hBlock : Function.Bijective cfg.extBlock) (hk1 : 2 ≤ k → ((k + 1 : ℕ) : F) ≠ 0)
    (hMI : Function.Bijective (applyIntLinear cfg.diag)) :
    Function.Bijective (poseidon2SpongePerm cfg hrc) :=
  (stateSplitEquiv hrc).bijective.comp
    ((poseidon2Perm_bijective cfg hsbox hBlock hk1 hMI).comp (stateSplitEquiv hrc).symm.bijective)

end SpongeIntegration

/-! ### 4. Non-Vacuity and Boundary Witnesses -/

section Witnesses

private abbrev witnessVec4 (a b c d : ZMod 101) : Fin 4 → ZMod 101 :=
  fun | ⟨0, _⟩ => a | ⟨1, _⟩ => b | ⟨2, _⟩ => c | ⟨3, _⟩ => d

private abbrev witnessVec8 (a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ : ZMod 101) : Fin 8 → ZMod 101 :=
  fun | ⟨0, _⟩ => a₀ | ⟨1, _⟩ => a₁ | ⟨2, _⟩ => a₂ | ⟨3, _⟩ => a₃
      | ⟨4, _⟩ => a₄ | ⟨5, _⟩ => a₅ | ⟨6, _⟩ => a₆ | ⟨7, _⟩ => a₇

private abbrev witnessCfg1 : Poseidon2Config (ZMod 101) 1 :=
  { extBlock := applyM4, sboxDeg := 3, rfHalf := 1, rp := 1, diag := witnessVec4 1 2 3 4
    rcExtInit := fun _ => witnessVec4 1 2 3 4, rcInt := fun _ => 5
    rcExtTerm := fun _ => witnessVec4 6 7 8 9 }

private abbrev witnessCfg2 : Poseidon2Config (ZMod 101) 2 :=
  { extBlock := applyM4, sboxDeg := 3, rfHalf := 2, rp := 2
    diag := witnessVec8 1 2 3 4 5 6 7 8
    rcExtInit := fun | ⟨0, _⟩ => witnessVec8 1 2 3 4 5 6 7 8
                     | ⟨1, _⟩ => witnessVec8 2 3 4 5 6 7 8 9
    rcInt := fun | ⟨0, _⟩ => 5 | ⟨1, _⟩ => 7
    rcExtTerm := fun | ⟨0, _⟩ => witnessVec8 3 1 4 1 5 9 2 6
                     | ⟨1, _⟩ => witnessVec8 6 5 3 5 8 9 7 9 }

private abbrev witnessMsg5 : Fin 5 → ZMod 101 :=
  fun | ⟨0, _⟩ => 1 | ⟨_, _⟩ => 0

private local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

-- Positive witness on `ZMod 101` (`k = 1`, `t = 4`, `r = c = 2`, canonical `applyM4` and Plonky3
-- `applyM4Circ`): bijectivity, explicit inverse round-trip, non-trivial action, and `Sponge`.
private example :
    Nat.Prime 101 ∧
    Function.Bijective (poseidon2Perm witnessCfg1) ∧
    Function.Bijective (poseidon2Perm { witnessCfg1 with extBlock := applyM4Circ }) ∧
    (∀ x, poseidon2PermInv witnessCfg1 applyM4Inv 67 (poseidon2Perm witnessCfg1 x) = x) ∧
    poseidon2Perm witnessCfg1 0 ≠ 0 ∧
    Sponge.hashBlocks (poseidon2SpongePerm (r := 2) (c := 2) witnessCfg1 rfl)
      (fun st => (st.1 0, st.1 1)) 1 [0] = [(75, 33)] := by
  have hsbox : ∀ x : ZMod 101, sbox 67 (sbox 3 x) = x :=
    sbox_comp_of_bezout (q := 2) (by rw [ZMod.card])
  have hsboxBij : Function.Bijective (sbox (F := ZMod 101) 3) :=
    sbox_bijective_of_bezout (dInv := 67) (q := 2) (by rw [ZMod.card])
  have hdiag : ∀ i : Fin 4, witnessCfg1.diag i ≠ 0 := fun i => by fin_cases i <;> decide
  have hinv : ∀ i : Fin 4, (witnessCfg1.diag i)⁻¹ = witnessVec4 1 51 34 76 i := fun i =>
    (eq_inv_of_mul_eq_one_right (by fin_cases i <;> decide)).symm
  have hdenom : 1 + ∑ j : Fin 4, (witnessCfg1.diag j)⁻¹ ≠ 0 := by
    simp only [hinv]
    decide
  have hMI := applyIntLinear_bijective witnessCfg1.diag hdiag hdenom
  have hbij := poseidon2Perm_bijective witnessCfg1 hsboxBij (applyM4_bijective (by decide))
    (fun h => by omega) hMI
  have hbijCirc := poseidon2Perm_bijective { witnessCfg1 with extBlock := applyM4Circ } hsboxBij
    (applyM4Circ_bijective (by decide)) (fun h => by omega) hMI
  have hleft := (poseidon2Equiv witnessCfg1 applyM4Inv 67 (applyM4Inv_left (by decide))
    (applyM4Inv_right (by decide)) hsbox (fun h => by omega) hdiag hdenom).left_inv
  have hperm0 : poseidon2Perm witnessCfg1 0 = witnessVec4 75 33 78 47 := by
    have hs0 : applyExtLinear applyM4 1 (0 : Fin 4 → ZMod 101) = 0 :=
      funext fun i => by fin_cases i <;> decide
    have hs1 : externalRound witnessCfg1 (witnessCfg1.rcExtInit 0) 0 =
        witnessVec4 78 42 2 97 := funext fun i => by fin_cases i <;> decide
    have hs2 : internalRound witnessCfg1 (witnessCfg1.rcInt 0) (witnessVec4 78 42 2 97) =
        witnessVec4 92 49 72 50 := funext fun i => by fin_cases i <;> decide
    have hs3 : externalRound witnessCfg1 (witnessCfg1.rcExtTerm 0) (witnessVec4 92 49 72 50) =
        witnessVec4 75 33 78 47 := funext fun i => by fin_cases i <;> decide
    have hstep : poseidon2Perm witnessCfg1 0 = externalRound witnessCfg1 (witnessCfg1.rcExtTerm 0)
        (internalRound witnessCfg1 (witnessCfg1.rcInt 0)
          (externalRound witnessCfg1 (witnessCfg1.rcExtInit 0)
            (applyExtLinear applyM4 1 (0 : Fin 4 → ZMod 101)))) := by
      simp only [poseidon2Perm, Fin.foldl_succ, Fin.foldl_zero]
    rw [hstep, hs0, hs1, hs2, hs3]
  refine ⟨by decide, hbij, hbijCirc, hleft, ?_, ?_⟩
  · intro h
    have h0 : poseidon2Perm witnessCfg1 0 0 = 0 := congrFun h 0
    rw [hperm0] at h0
    exact absurd h0 (by decide)
  · have hinp : (stateSplitEquiv (F := ZMod 101) (k := 1) (r := 2) (c := 2) rfl).symm
        ((0 : Fin 2 → ZMod 101) + 0, 0) = 0 := funext fun i => by fin_cases i <;> decide
    change [((stateSplitEquiv (F := ZMod 101) (k := 1) (r := 2) (c := 2) rfl
      (poseidon2Perm witnessCfg1 ((stateSplitEquiv (F := ZMod 101) (k := 1) (r := 2) (c := 2)
        rfl).symm ((0 : Fin 2 → ZMod 101) + 0, 0)))).1 0,
      (stateSplitEquiv (F := ZMod 101) (k := 1) (r := 2) (c := 2) rfl
        (poseidon2Perm witnessCfg1 ((stateSplitEquiv (F := ZMod 101) (k := 1) (r := 2) (c := 2)
          rfl).symm ((0 : Fin 2 → ZMod 101) + 0, 0)))).1 1)] = [(75, 33)]
    rw [hinp, hperm0]
    decide

-- Multi-block witness on `ZMod 101` (`k = 2`, `t = 8`, `rfHalf = 2`, `rp = 2`, `r = 5`, `c = 3`):
-- exercises cross-block `addColSums 2`, multi-round `Fin.foldl`/`Fin.foldr`, and asymmetric split.
private example :
    (∀ x, poseidon2PermInv witnessCfg2 applyM4Inv 67 (poseidon2Perm witnessCfg2 x) = x) ∧
    Sponge.hashBlocks (poseidon2SpongePerm (r := 5) (c := 3) witnessCfg2 rfl)
      (fun st => (st.1 0, st.1 4)) 1 [witnessMsg5] = [(99, 83)] := by
  have hsbox : ∀ x : ZMod 101, sbox 67 (sbox 3 x) = x :=
    sbox_comp_of_bezout (q := 2) (by rw [ZMod.card])
  have hdiag : ∀ i : Fin 8, witnessCfg2.diag i ≠ 0 := fun i => by fin_cases i <;> decide
  have hinv : ∀ i : Fin 8, (witnessCfg2.diag i)⁻¹ = witnessVec8 1 51 34 76 81 17 29 38 i :=
    fun i => (eq_inv_of_mul_eq_one_right (by fin_cases i <;> decide)).symm
  have hdenom : 1 + ∑ j : Fin 8, (witnessCfg2.diag j)⁻¹ ≠ 0 := by
    simp only [hinv]
    decide
  have hleft := poseidon2PermInv_left witnessCfg2 applyM4Inv 67 (applyM4Inv_left (by decide))
    hsbox (fun _ => by decide) hdiag hdenom
  have hperm : poseidon2Perm witnessCfg2 (witnessVec8 1 0 0 0 0 0 0 0) =
      witnessVec8 99 73 66 27 83 6 24 78 := by
    have hs0 : applyExtLinear applyM4 2 (witnessVec8 1 0 0 0 0 0 0 0) =
        witnessVec8 10 8 2 2 5 4 1 1 := funext fun i => by fin_cases i <;> decide
    have hs1 : externalRound witnessCfg2 (witnessCfg2.rcExtInit 0)
        (witnessVec8 10 8 2 2 5 4 1 1) = witnessVec8 24 29 56 11 93 9 100 64 :=
      funext fun i => by fin_cases i <;> decide
    have hs2 : externalRound witnessCfg2 (witnessCfg2.rcExtInit 1)
        (witnessVec8 24 29 56 11 93 9 100 64) = witnessVec8 70 79 70 46 11 99 56 20 :=
      funext fun i => by fin_cases i <;> decide
    have hs3 : internalRound witnessCfg2 (witnessCfg2.rcInt 0)
        (witnessVec8 70 79 70 46 11 99 56 20) = witnessVec8 74 32 84 58 30 64 64 34 :=
      funext fun i => by fin_cases i <;> decide
    have hs4 : internalRound witnessCfg2 (witnessCfg2.rcInt 1)
        (witnessVec8 74 32 84 58 30 64 64 34) = witnessVec8 21 5 92 72 91 22 86 11 :=
      funext fun i => by fin_cases i <;> decide
    have hs5 : externalRound witnessCfg2 (witnessCfg2.rcExtTerm 0)
        (witnessVec8 21 5 92 72 91 22 86 11) = witnessVec8 82 17 74 54 48 14 45 13 :=
      funext fun i => by fin_cases i <;> decide
    have hs6 : externalRound witnessCfg2 (witnessCfg2.rcExtTerm 1)
        (witnessVec8 82 17 74 54 48 14 45 13) = witnessVec8 99 73 66 27 83 6 24 78 :=
      funext fun i => by fin_cases i <;> decide
    have hstep : poseidon2Perm witnessCfg2 (witnessVec8 1 0 0 0 0 0 0 0) =
        externalRound witnessCfg2 (witnessCfg2.rcExtTerm 1)
          (externalRound witnessCfg2 (witnessCfg2.rcExtTerm 0)
            (internalRound witnessCfg2 (witnessCfg2.rcInt 1)
              (internalRound witnessCfg2 (witnessCfg2.rcInt 0)
                (externalRound witnessCfg2 (witnessCfg2.rcExtInit 1)
                  (externalRound witnessCfg2 (witnessCfg2.rcExtInit 0)
                    (applyExtLinear applyM4 2 (witnessVec8 1 0 0 0 0 0 0 0))))))) := by
      simp only [poseidon2Perm, Fin.foldl_succ, Fin.foldl_zero, Fin.succ_zero_eq_one]
    rw [hstep, hs0, hs1, hs2, hs3, hs4, hs5, hs6]
  refine ⟨hleft, ?_⟩
  have hinp : (stateSplitEquiv (F := ZMod 101) (k := 2) (r := 5) (c := 3) rfl).symm
      ((0 : Fin 5 → ZMod 101) + witnessMsg5, 0) = witnessVec8 1 0 0 0 0 0 0 0 :=
    funext fun i => by fin_cases i <;> decide
  change [((stateSplitEquiv (F := ZMod 101) (k := 2) (r := 5) (c := 3) rfl
    (poseidon2Perm witnessCfg2 ((stateSplitEquiv (F := ZMod 101) (k := 2) (r := 5) (c := 3)
      rfl).symm ((0 : Fin 5 → ZMod 101) + witnessMsg5, 0)))).1 0,
    (stateSplitEquiv (F := ZMod 101) (k := 2) (r := 5) (c := 3) rfl
      (poseidon2Perm witnessCfg2 ((stateSplitEquiv (F := ZMod 101) (k := 2) (r := 5) (c := 3)
        rfl).symm ((0 : Fin 5 → ZMod 101) + witnessMsg5, 0)))).1 4)] = [(99, 83)]
  rw [hinp, hperm]
  decide

-- Parametric non-`rfl` split (`3 * k + k = 4 * k`) on `poseidon2SpongePerm_bijective`.
private example {F : Type*} [Field F] {k : ℕ} (cfg : Poseidon2Config F k)
    (hsbox : Function.Bijective (sbox (F := F) cfg.sboxDeg))
    (hBlock : Function.Bijective cfg.extBlock) (hk1 : 2 ≤ k → ((k + 1 : ℕ) : F) ≠ 0)
    (hMI : Function.Bijective (applyIntLinear cfg.diag)) :
    Function.Bijective (poseidon2SpongePerm (r := 3 * k) (c := k) cfg (by omega)) :=
  poseidon2SpongePerm_bijective cfg (by omega) hsbox hBlock hk1 hMI

-- Sharpness witnesses: `(2 : F) ≠ 0` for `applyM4`, `(35 : F) ≠ 0` for `applyM4Circ`,
-- `((k + 1 : ℕ) : F) ≠ 0` for `addColSums 2`, and `1 + ∑ (diag j)⁻¹ ≠ 0` for `applyIntLinear`.
private example :
    (∃ x : Fin 4 → ZMod 2, x ≠ 0 ∧ applyM4 x = 0) ∧
    (∃ x : Fin 4 → ZMod 5, x ≠ 0 ∧ applyM4Circ x = 0) ∧
    (∃ x : Fin 4 → ZMod 7, x ≠ 0 ∧ applyM4Circ x = 0) ∧
    (∃ v : Fin 8 → ZMod 3, v ≠ 0 ∧ addColSums 2 v = 0) ∧
    (∃ x : Fin 4 → ZMod 5, x ≠ 0 ∧ applyIntLinear (fun _ => (1 : ZMod 5)) x = 0) :=
  ⟨⟨fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 1 | ⟨_, _⟩ => 0,
      fun h => absurd (congrFun h 0) (by decide), funext fun i => by fin_cases i <;> decide⟩,
    ⟨fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 3,
      fun h => absurd (congrFun h 0) (by decide), funext fun i => by fin_cases i <;> decide⟩,
    ⟨fun _ => 1,
      fun h => absurd (congrFun h 0) (by decide), funext fun i => by fin_cases i <;> decide⟩,
    ⟨fun | ⟨0, _⟩ => 1 | ⟨4, _⟩ => 1 | ⟨_, _⟩ => 0,
      fun h => absurd (congrFun h 0) (by decide), funext fun i => by fin_cases i <;> decide⟩,
    ⟨fun _ => 1,
      fun h => absurd (congrFun h 0) (by decide), funext fun i => by fin_cases i <;> decide⟩⟩

end Witnesses

end Cslib.Crypto.Poseidon2
