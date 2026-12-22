/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.LaserMethod
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.WState
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Power
import CslibFrontier.Tactic.FinIndex

/-!
# Block structure of the powers of the `W` tensor

The tensor power `W^{⊗ n} = tpow n (wState K)` has index `x : Fin n → Fin 2` in each party, and its
coefficient at `(x, y, z)` is `1` when every position `i` carries exactly one `1` among
`x i, y i, z i`, and `0` otherwise (`Cslib.Tensor.tpow_wState_apply`). Grouping each party's basis
by Hamming weight (`Cslib.Tensor.hammingLevel`, Mathlib's `hammingNorm`) gives a tight block
decomposition with level triples summing to `n`
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.isTight_tpow_wState`). For `n = 2 m` this is the
decomposition of `CW_2^{⊗ m}` with levels added over the factors used by [Singh][Singh2026WRate],
§5: block by block, `W ⊗ W` is `CW_2` (`Cslib.Tensor.exists_reindex_levelBlock_tprod_wState`), and
the Hamming weight of a pair of bits is the level of `CW_2`. Working with the Hamming weight of
`W^{⊗ n}` directly avoids the change of basis, so the facts here hold over every commutative
semiring (values need a commutative ring).

A block of level triple `(0, k, n - k)` is an EPR pair: `e₀ ⊗ (∑ e_y ⊗ e_{ȳ})` over the `y` of
weight `k`, with `ȳ` the complement of `y`. There are `C(n, k)` such `y`
(`Cslib.Tensor.card_hammingLevel_eq`, from `Cslib.BitString.card_filter_weight_eq`), so the block
restricts to the matrix product `⟨1, 1, C(n, k)⟩` (that is, `⟨1, 1, C(n, k)⟩` is a restriction of
the block) and its value is at least `C(n, k) ^ {ρ/3}`
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_levelBlock_tpow_wState_zero_left`).
Every level triple summing to `n` is a nonzero block
(`Cslib.Tensor.levelBlock_tpow_wState_ne_zero`). The `W` tensor and its powers are invariant under
rotation (`Cslib.Tensor.cycRot_tpow_wState`), so the blocks of level triples with a zero in another
position are rotations of these.

## Main definitions

* `Cslib.Tensor.hammingLevel`: the Hamming weight of a `0/1` vector, as an element of
  `Fin (n + 1)`.

## Main results

* `Cslib.Tensor.tpow_wState_apply`: the coefficients of `W^{⊗ n}`.
* `Cslib.Tensor.isRestriction_cycSym_tpow_wState`: the cyclic symmetrization of `W^{⊗ n}` is a
  restriction of `W^{⊗ 3n}`.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.isTight_tpow_wState`: the Hamming-weight
  decomposition is tight.
* `Cslib.Tensor.card_hammingLevel_eq`: there are `C(n, k)` vectors of weight `k`.
* `Cslib.Tensor.levelBlock_tpow_wState_ne_zero`: the blocks of level triples summing to `n` are
  nonzero.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_levelBlock_tpow_wState_zero_left`:
  the block `(0, j, k)` has value at least `C(n, j) ^ {ρ/3}`.

## References

* [D. P. Singh, *The rate of conversion of W-tensors into matrix
  multiplication*][Singh2026WRate], Lemma 5.1 and §5
-/

public section

namespace Cslib.Tensor

open Matrix

/-- The Hamming weight `hammingNorm x` of a `0/1` vector `x : Fin n → Fin 2`, in `Fin (n + 1)`.
-/
@[expose] def hammingLevel {n : ℕ} (x : Fin n → Fin 2) : Fin (n + 1) :=
  ⟨hammingNorm x, Nat.lt_succ_of_le (hammingNorm_le_card_fintype.trans (Fintype.card_fin n).le)⟩

/-- The weight of a `0/1` vector is the sum of its entries. -/
@[simp] theorem val_hammingLevel {n : ℕ} (x : Fin n → Fin 2) :
    (hammingLevel x : ℕ) = ∑ i, (x i : ℕ) := by
  change hammingNorm x = _
  simp only [hammingNorm, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by
    generalize x i = a
    fin_cases a <;> rfl

/-- **There are `C(n, k)` vectors of weight `k`**: through `Fin 2 ≃ Bool` they are the words of
weight `k` (`Cslib.BitString.card_filter_weight_eq`). -/
theorem card_hammingLevel_eq (n k : ℕ) :
    Fintype.card {y : Fin n → Fin 2 // (hammingLevel y : ℕ) = k} = n.choose k := by
  classical
  have e : {y : Fin n → Fin 2 // (hammingLevel y : ℕ) = k} ≃
      {x : Fin n → Bool // Cslib.BitString.weight x = k} :=
    (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv).subtypeEquiv fun y => by
      change hammingNorm y = k ↔ _
      rw [Cslib.BitString.weight_eq_hammingNorm]
      refine Eq.congr_left (congrArg Finset.card (Finset.filter_congr fun i _ => ?_))
      simp only [Equiv.arrowCongr_apply, Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply]
      generalize y i = a
      fin_cases a <;> simp [finTwoEquiv]
  rw [Fintype.card_congr e, Fintype.card_subtype, Cslib.BitString.card_filter_weight_eq,
    Fintype.card_fin]

/-- The coefficients of `W^{⊗ n}`: `1` when every position carries exactly one `1`. -/
theorem tpow_wState_apply (R : Type*) [CommMonoidWithZero R] (n : ℕ) (x y z : Fin n → Fin 2) :
    tpow n (wState R) x y z =
      if ∀ i, (x i : ℕ) + (y i : ℕ) + (z i : ℕ) = 1 then 1 else 0 := by
  simp only [tpow_apply, wState_apply, Fintype.prod_ite_zero, Finset.prod_const_one]

/-- `W` is invariant under rotation. -/
@[simp] theorem cycRot_wState (R : Type*) [Zero R] [One R] : cycRot (wState R) = wState R := by
  funext i j k
  simp only [cycRot_apply, wState_apply]
  exact if_congr (by omega) rfl rfl

/-- `W^{⊗ n}` is invariant under rotation; `simp` derives it from `cycRot_tpow`. -/
theorem cycRot_tpow_wState (R : Type*) [CommMonoid R] [Zero R] (n : ℕ) :
    cycRot (tpow n (wState R)) = tpow n (wState R) := by
  rw [cycRot_tpow, cycRot_wState]

/-- `W^{⊗ n} ⊗ (W^{⊗ n})^C ⊗ (W^{⊗ n})^{C²}` is a restriction of `W^{⊗ (n + (n + n))}`, since
`W` is invariant under rotation. -/
theorem isRestriction_cycSym_tpow_wState (R : Type*) [CommSemiring R] (n : ℕ) :
    IsRestriction (cycSym (tpow n (wState R))) (tpow (n + (n + n)) (wState R)) := by
  rw [cycSym, cycRot_tpow_wState, cycRot_tpow_wState, tpow_add, tpow_add]
  exact ((IsRestriction.refl _).tprod (isRestriction_of_reindex _ _ _ _)).trans
    (isRestriction_of_reindex _ _ _ _)

/-- The Hamming weight of the complement `i ↦ 1 - x i` is `n` minus the Hamming weight. -/
private theorem val_hammingLevel_rev {n : ℕ} (x : Fin n → Fin 2) :
    (hammingLevel fun i => Fin.rev (x i) : ℕ) = n - hammingLevel x := by
  have h : ∀ i, ((Fin.rev (x i) : Fin 2) : ℕ) + (x i : ℕ) = 1 := fun i => by
    have := (x i).isLt
    simp only [Fin.val_rev]
    omega
  have hsum : (hammingLevel fun i => Fin.rev (x i) : ℕ) + hammingLevel x = n := by
    rw [val_hammingLevel, val_hammingLevel, ← Finset.sum_add_distrib, Finset.sum_congr rfl
      fun i _ => h i]
    simp
  omega

/-- **Blocks with a party at level `0` are EPR pairs**: the block of `W^{⊗ n}` at the level
triple `(0, k, n - k)` restricts to the matrix product `⟨1, 1, C(n, k)⟩`.
The block is `e₀ ⊗ ∑_y e_y ⊗ e_{ȳ}` over the `y` of weight `k`. -/
private theorem isRestriction_mm_levelBlock_tpow_wState (R : Type*) [CommSemiring R] {n k : ℕ}
    (hk : k ≤ n) :
    IsRestriction (mm 1 1 (n.choose k) : Tensor R _ _ _)
      (levelBlock hammingLevel hammingLevel hammingLevel (0, ⟨k, by omega⟩, ⟨n - k, by omega⟩)
        (tpow n (wState R))) := by
  classical
  set e := (Fintype.equivFinOfCardEq (card_hammingLevel_eq n k)).symm
  refine ⟨incl fun _ => fun _ => 0, incl fun b => (e b.2).val,
    (incl fun c => fun i => Fin.rev ((e c.2).val i))ᵀ, ?_⟩
  rw [restrict_incl]
  funext a b c
  have hl : (hammingLevel (fun _ : Fin n => (0 : Fin 2)), hammingLevel (e b.2).val,
      hammingLevel fun i => Fin.rev ((e c.2).val i)) =
      ((0 : Fin (n + 1)), (⟨k, by omega⟩ : Fin (n + 1)), (⟨n - k, by omega⟩ : Fin (n + 1))) := by
    simp only [Prod.mk.injEq, Fin.ext_iff, val_hammingLevel_rev, (e b.2).property, (e c.2).property]
    simp [val_hammingLevel]
  simp only [levelBlock_apply, hl, ite_true, tpow_wState_apply, mm_apply, Fin.val_zero, zero_add]
  refine if_congr ?_ rfl rfl
  have hiff : (∀ i, ((e b.2).val i : ℕ) + (Fin.rev ((e c.2).val i) : ℕ) = 1) ↔ b.2 = c.2 := by
    rw [← e.injective.eq_iff, Subtype.ext_iff, funext_iff]
    refine forall_congr' fun i => ?_
    have h1 := ((e b.2).val i).isLt
    have h2 := ((e c.2).val i).isLt
    fin_index
  rw [hiff]
  simp [Subsingleton.elim a.1 c.1, Subsingleton.elim a.2 b.1]

/-- The vector with ones exactly at the positions `a ≤ i < b`. -/
private def intervalVec (n a b : ℕ) : Fin n → Fin 2 :=
  fun i => if a ≤ (i : ℕ) ∧ (i : ℕ) < b then 1 else 0

/-- The interval vector of `a ≤ i < b` has weight `b - a`. -/
private theorem val_hammingLevel_intervalVec {n a b : ℕ} (hb : b ≤ n) :
    (hammingLevel (intervalVec n a b) : ℕ) = b - a := by
  have h : (hammingLevel (intervalVec n a b) : ℕ) =
      ∑ i ∈ Finset.range n, if a ≤ i ∧ i < b then 1 else 0 := by
    rw [val_hammingLevel, ← Fin.sum_univ_eq_sum_range (fun i => if a ≤ i ∧ i < b then 1 else 0)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [intervalVec]
    split_ifs <;> rfl
  rw [h, Finset.sum_boole]
  have : (Finset.range n).filter (fun i => a ≤ i ∧ i < b) = Finset.Ico a b := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico, Nat.cast_id]

/-- **Every level triple summing to `n` is a nonzero block of `W^{⊗ n}`**: the vectors with
ones in the first `i`, the next `j` and the last `k` positions give a coefficient `1`. -/
theorem levelBlock_tpow_wState_ne_zero (R : Type*) [CommMonoidWithZero R] [Nontrivial R] {n : ℕ}
    (i j k : Fin (n + 1)) (hs : (i : ℕ) + j + k = n) :
    levelBlock hammingLevel hammingLevel hammingLevel (i, j, k) (tpow n (wState R)) ≠ 0 := by
  intro h
  have := congrFun (congrFun (congrFun h (intervalVec n 0 i))
    (intervalVec n i (i + j))) (intervalVec n (i + j) n)
  have hl : (hammingLevel (intervalVec n 0 i), hammingLevel (intervalVec n i (i + j)),
      hammingLevel (intervalVec n (i + j) n)) = (i, j, k) := by
    simp only [Prod.ext_iff, Fin.ext_iff]
    rw [val_hammingLevel_intervalVec (by omega), val_hammingLevel_intervalVec (by omega),
      val_hammingLevel_intervalVec le_rfl]
    omega
  have hT : ∀ t : Fin n, (intervalVec n 0 i t : ℕ) + (intervalVec n i (i + j) t : ℕ) +
      (intervalVec n (i + j) n t : ℕ) = 1 := fun t => by
    have := t.isLt
    simp only [intervalVec]
    split_ifs <;> simp only [Fin.val_one, Fin.val_zero] <;> omega
  simp [levelBlock_apply, hl, hT] at this

end Cslib.Tensor

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor

/-- The levels of every nonzero coefficient of `W^{⊗ n}` sum to `n`. -/
theorem val_hammingLevel_add_of_tpow_wState_ne_zero {R : Type*} [CommMonoidWithZero R] {n : ℕ}
    {x y z : Fin n → Fin 2} (h : tpow n (wState R) x y z ≠ 0) :
    (hammingLevel x : ℕ) + hammingLevel y + hammingLevel z = n := by
  rw [tpow_wState_apply] at h
  simp only [val_hammingLevel, ← Finset.sum_add_distrib, (ite_ne_right_iff.mp h).1,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

/-- The Hamming-weight decomposition of `W^{⊗ n}` is tight: the levels of every nonzero
coefficient sum to `n`. -/
theorem isTight_tpow_wState (R : Type*) [CommMonoidWithZero R] (n : ℕ) :
    IsTight hammingLevel hammingLevel hammingLevel (tpow n (wState R)) := by
  refine ⟨fun i => (i : ℤ), fun i => (i : ℤ), fun i => (i : ℤ) - n,
    fun _ _ h => Fin.ext (by simpa using h), fun _ _ h => Fin.ext (by simpa using h),
    fun _ _ h => Fin.ext (by simpa using h), fun x y z hxyz => ?_⟩
  push_cast [← val_hammingLevel_add_of_tpow_wState_ne_zero hxyz]
  ring

/-- The block of `W^{⊗ n}` at `(0, j, k)` has value at least `C(n, j) ^ {ρ/3}`. -/
theorem leLogValue_levelBlock_tpow_wState_zero_left {K : Type*} [CommRing K] {n : ℕ} (ρ : ℝ)
    (j k : Fin (n + 1)) (hjk : (j : ℕ) + k = n) :
    LeLogValue ρ (levelBlock hammingLevel hammingLevel hammingLevel (0, j, k)
      (tpow n (wState K)))
      (ρ / 3 * Real.logb 2 (n.choose j)) := by
  obtain ⟨j, hj⟩ := j
  obtain ⟨k, hk⟩ := k
  simp only at hjk
  obtain rfl : k = n - j := by omega
  have hN := Nat.choose_pos (n := n) (k := j) (by omega)
  simpa using leLogValue_of_isRestriction_mm one_pos one_pos hN ρ
    (isRestriction_mm_levelBlock_tpow_wState K (n := n) (k := j) (by omega))

/-- A nonzero block of `W^{⊗ n}` has level triple summing to `n`. -/
theorem val_add_val_add_val_of_levelBlock_tpow_wState_ne_zero {R : Type*} [CommMonoidWithZero R]
    {n : ℕ} {i j k : Fin (n + 1)}
    (hs : levelBlock hammingLevel hammingLevel hammingLevel (i, j, k) (tpow n (wState R)) ≠ 0) :
    (i : ℕ) + j + k = n := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hs
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hx
  obtain ⟨z, hz⟩ := Function.ne_iff.mp hy
  simp only [levelBlock_apply, Pi.zero_apply, ne_eq, ite_eq_right_iff, Classical.not_imp] at hz
  obtain ⟨hl, hT⟩ := hz
  obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by simpa only [Prod.mk.injEq] using hl
  exact val_hammingLevel_add_of_tpow_wState_ne_zero hT

end Cslib.Circuits.Arithmetic.MatrixMultiplication
