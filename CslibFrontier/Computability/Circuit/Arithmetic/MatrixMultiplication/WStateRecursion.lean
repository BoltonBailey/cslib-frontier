/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaser
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Power

/-!
# The recursive block structure of `W^{⊗ 2m}`

The method of [Le Gall][LeGall2014], §5, analyses a product `t ⊗ t'` through the blocks of `t`
and `t'`, and so `t^{⊗ 2m}` through `t^{⊗ m}`; §6.2 applies it to `CW_q^{⊗ 2^r}`. A block of
the square is a sum of products of two blocks of the factor. For the `W`-tensor this
file proves the corresponding facts about the Hamming-weight blocks
`B_n(t) = levelBlock hammingLevel hammingLevel hammingLevel t (W^{⊗ n})`, over every commutative
semiring: exchanging the first two legs of a block, and splitting `W^{⊗ (m + m)}` into its two
halves. The block of `B_{m+m}(t)` at first-half levels `s` restricts to `B_m(s) ⊗ B_m(t - s)`,
and it is nonzero exactly when `s` sums to `m` and `s ≤ t`. This criterion needs only `1 ≠ 0`,
since every nonzero coefficient of a block is `1`.

## Main definitions

* `Cslib.Tensor.firstLevel`: the weight of the first half of a vector of length `m + m`.

## Main results

* `Cslib.Tensor.swap12_levelBlock_tpow_wState`: exchanging the first two legs of `B_n(i, j, k)`
  gives `B_n(j, i, k)`.
* `Cslib.Tensor.isRestriction_tprod_levelBlock_firstLevel`: the block of `B_{m+m}(t)` at
  first-half levels `s` restricts to `B_m(s) ⊗ B_m(t - s)`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.levelBlock_firstLevel_ne_zero_iff`: the
  nonzero blocks of `B_{m+m}(t)` at first-half levels are exactly the `s` summing to `m` with
  `s ≤ t`.

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], §5
* [D. P. Singh, *The rate of conversion of W-tensors into matrix
  multiplication*][Singh2026WRate], §5
-/

public section

namespace Cslib.Tensor

open Matrix

/-- `W` is invariant under exchanging the first two legs. -/
@[simp] private theorem swap12_wState (R : Type*) [Zero R] [One R] :
    swap12 (wState R) = wState R := by
  funext i j k
  simp only [swap12_apply, wState_apply]
  exact if_congr (by omega) rfl rfl

/-- Exchanging the first two legs of the block `B_n(i, j, k)` of `W^{⊗ n}` gives `B_n(j, i, k)`. -/
theorem swap12_levelBlock_tpow_wState (R : Type*) [CommMonoid R] [Zero R] {n : ℕ}
    (i j k : Fin (n + 1)) :
    swap12 (levelBlock hammingLevel hammingLevel hammingLevel (i, j, k) (tpow n (wState R))) =
      levelBlock hammingLevel hammingLevel hammingLevel (j, i, k) (tpow n (wState R)) := by
  rw [swap12_levelBlock, swap12_tpow, swap12_wState]

/-- The weight of the first half of a vector of length `m + m`. -/
@[expose] def firstLevel (m : ℕ) (x : Fin (m + m) → Fin 2) : Fin (m + 1) :=
  hammingLevel fun i => x (Fin.castAdd m i)

/-- The weight of a vector of length `m + m` is the sum of the weights of its halves. -/
private theorem val_hammingLevel_add (m : ℕ) (x : Fin (m + m) → Fin 2) :
    (hammingLevel x : ℕ) = firstLevel m x + hammingLevel fun i => x (Fin.natAdd m i) := by
  rw [firstLevel, val_hammingLevel, val_hammingLevel, val_hammingLevel, Fin.sum_univ_add]

/-- The block of `B_{m+m}(t)` at first-half levels `s` is `B_m(s) ⊗ B_m(u)` for `s + u = t`,
with index vectors split into halves. -/
private theorem levelBlock_firstLevel_eq_reindex (R : Type*) [CommMonoidWithZero R] (m : ℕ)
    {i j k i' j' k' : Fin (m + 1)} {a b c : Fin (m + m + 1)} (h₁ : (i : ℕ) + i' = a)
    (h₂ : (j : ℕ) + j' = b) (h₃ : (k : ℕ) + k' = c) :
    levelBlock (firstLevel m) (firstLevel m) (firstLevel m) (i, j, k)
        (levelBlock hammingLevel hammingLevel hammingLevel (a, b, c) (tpow (m + m) (wState R))) =
      reindex (Fin.appendEquiv m m) (Fin.appendEquiv m m) (Fin.appendEquiv m m)
        (tprod (levelBlock hammingLevel hammingLevel hammingLevel (i, j, k) (tpow m (wState R)))
          (levelBlock hammingLevel hammingLevel hammingLevel (i', j', k')
            (tpow m (wState R)))) := by
  funext x y z
  simp only [levelBlock_apply, reindex_apply, Fin.appendEquiv_symm_apply, tprod_apply,
    tpow_add]
  have ex := val_hammingLevel_add m x
  have ey := val_hammingLevel_add m y
  have ez := val_hammingLevel_add m z
  simp only [firstLevel] at ex ey ez ⊢
  by_cases hA : ((hammingLevel fun i => x (Fin.castAdd m i)),
      (hammingLevel fun i => y (Fin.castAdd m i)),
      (hammingLevel fun i => z (Fin.castAdd m i))) = (i, j, k)
  · simp only [hA, ite_true]
    rw [mul_ite, mul_zero]
    congr 1
    simp only [Prod.ext_iff, Fin.ext_iff] at hA ⊢
    exact propext (by omega)
  · simp only [hA, ite_false, zero_mul]

/-- **Splitting a block of `W^{⊗ (m + m)}`**: for level triples `s + u = t`, the block of
`B_{m+m}(t)` at first-half levels `s` restricts to `B_m(s) ⊗ B_m(u)`. -/
theorem isRestriction_tprod_levelBlock_firstLevel (R : Type*) [CommSemiring R] (m : ℕ)
    {i j k i' j' k' : Fin (m + 1)} {a b c : Fin (m + m + 1)} (h₁ : (i : ℕ) + i' = a)
    (h₂ : (j : ℕ) + j' = b) (h₃ : (k : ℕ) + k' = c) :
    IsRestriction
      (tprod (levelBlock hammingLevel hammingLevel hammingLevel (i, j, k) (tpow m (wState R)))
        (levelBlock hammingLevel hammingLevel hammingLevel (i', j', k') (tpow m (wState R))))
      (levelBlock (firstLevel m) (firstLevel m) (firstLevel m) (i, j, k)
        (levelBlock hammingLevel hammingLevel hammingLevel (a, b, c)
          (tpow (m + m) (wState R)))) := by
  rw [levelBlock_firstLevel_eq_reindex R m h₁ h₂ h₃]
  exact isRestriction_of_reindex _ _ _ _

end Cslib.Tensor

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor

/-- The first-half levels of a nonzero coefficient of `W^{⊗ (m + m)}` sum to `m`. -/
private theorem val_firstLevel_add_of_tpow_wState_ne_zero {R : Type*} [CommMonoidWithZero R]
    {m : ℕ} {x y z : Fin (m + m) → Fin 2} (h : tpow (m + m) (wState R) x y z ≠ 0) :
    (firstLevel m x : ℕ) + firstLevel m y + firstLevel m z = m := by
  rw [tpow_add, reindex_apply, Tensor.tprod_apply] at h
  exact val_hammingLevel_add_of_tpow_wState_ne_zero (left_ne_zero_of_mul h)

/-- Every nonzero coefficient of a block of `W^{⊗ n}` is `1`. -/
private theorem levelBlock_tpow_wState_apply_eq_one {R : Type*} [CommMonoidWithZero R] {n : ℕ}
    {t : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)} {x y z : Fin n → Fin 2}
    (h : levelBlock hammingLevel hammingLevel hammingLevel t (tpow n (wState R)) x y z ≠ 0) :
    levelBlock hammingLevel hammingLevel hammingLevel t (tpow n (wState R)) x y z = 1 := by
  rw [levelBlock_apply, tpow_wState_apply] at h ⊢
  split_ifs at h ⊢ <;> simp_all

/-- **The nonzero blocks of the splitting**: for `t` summing to `m + m`, the block of
`B_{m+m}(t)` at first-half levels `s` is nonzero exactly when `s` sums to `m` and `s ≤ t`. -/
theorem levelBlock_firstLevel_ne_zero_iff {R : Type*} [CommMonoidWithZero R] [Nontrivial R]
    (m : ℕ) {a b c : Fin (m + m + 1)}
    (ht : (a : ℕ) + b + c = m + m) (i j k : Fin (m + 1)) :
    levelBlock (firstLevel m) (firstLevel m) (firstLevel m) (i, j, k)
        (levelBlock hammingLevel hammingLevel hammingLevel (a, b, c)
          (tpow (m + m) (wState R))) ≠ 0 ↔
      (i : ℕ) + j + k = m ∧ (i : ℕ) ≤ a ∧ (j : ℕ) ≤ b ∧ (k : ℕ) ≤ c := by
  constructor
  · intro hs
    obtain ⟨x, y, z, hz⟩ := exists_apply_ne_zero hs
    simp only [levelBlock_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
    obtain ⟨hs, ht', hT⟩ := hz
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl, rfl⟩ := hs
    have h := val_firstLevel_add_of_tpow_wState_ne_zero hT
    have ex := val_hammingLevel_add m x
    have ey := val_hammingLevel_add m y
    have ez := val_hammingLevel_add m z
    simp only [Prod.ext_iff, Fin.ext_iff] at ht'
    omega
  · rintro ⟨hs, h₁, h₂, h₃⟩
    rw [levelBlock_firstLevel_eq_reindex R m (i' := ⟨a - i, by omega⟩) (j' := ⟨b - j, by omega⟩)
      (k' := ⟨c - k, by omega⟩) (Nat.add_sub_cancel' h₁) (Nat.add_sub_cancel' h₂)
      (Nat.add_sub_cancel' h₃)]
    obtain ⟨x, y, z, hA⟩ := exists_apply_ne_zero (levelBlock_tpow_wState_ne_zero R i j k hs)
    obtain ⟨x', y', z', hB⟩ := exists_apply_ne_zero (levelBlock_tpow_wState_ne_zero R
      ⟨a - i, by omega⟩ ⟨b - j, by omega⟩ ⟨c - k, by omega⟩
      (show (a : ℕ) - i + (b - j) + (c - k) = m by omega))
    intro h
    have h' := congrFun (congrFun (congrFun h (Fin.appendEquiv m m (x, x')))
      (Fin.appendEquiv m m (y, y'))) (Fin.appendEquiv m m (z, z'))
    simp only [reindex_apply, Equiv.symm_apply_apply, Tensor.tprod_apply,
      levelBlock_tpow_wState_apply_eq_one hA, levelBlock_tpow_wState_apply_eq_one hB, mul_one,
      Pi.zero_apply] at h'
    exact one_ne_zero h'

end Cslib.Circuits.Arithmetic.MatrixMultiplication
