/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Foundations.Data.BitString.ZModTwo

/-!
# Matrix Input/Output Encodings for Matrix-Multiplication Time–Space Tradeoffs

Canonical disjoint-sum input pairing (`matPairInput`), row-major output flattening
(`rowMajorList`), and flat `ZMod 2` binary encodings (`encodeMatBits`, `encodeMatPair`).
-/

public section

namespace Cslib.BranchingPrograms

/-- Pair two matrices `A : n × n` and `B : n × p` as a function on the disjoint sum of indices. -/
def matPairInput {n p : ℕ} {α : Type*}
    (A : Matrix (Fin n) (Fin n) α) (B : Matrix (Fin n) (Fin p) α) :
    (Fin n × Fin n) ⊕ (Fin n × Fin p) → α
  | .inl (i, k) => A i k
  | .inr (k, j) => B k j

/-- Unfolding lemma for `matPairInput` on left coordinates. -/
@[simp]
theorem matPairInput_inl {n p : ℕ} {α : Type*}
    (A : Matrix (Fin n) (Fin n) α) (B : Matrix (Fin n) (Fin p) α) (i k : Fin n) :
    matPairInput A B (.inl (i, k)) = A i k := by rfl

/-- Unfolding lemma for `matPairInput` on right coordinates. -/
@[simp]
theorem matPairInput_inr {n p : ℕ} {α : Type*}
    (A : Matrix (Fin n) (Fin n) α) (B : Matrix (Fin n) (Fin p) α) (k : Fin n) (j : Fin p) :
    matPairInput A B (.inr (k, j)) = B k j := by rfl

/-- Row-major flattening of an `n × p` matrix into a list of length `n * p`. -/
def rowMajorList {n p : ℕ} {α : Type*} (C : Matrix (Fin n) (Fin p) α) : List α :=
  (List.finRange n).flatMap fun i => (List.finRange p).map fun j => C i j

/-- Unfolding lemma for `rowMajorList`. -/
theorem rowMajorList_eq {n p : ℕ} {α : Type*} (C : Matrix (Fin n) (Fin p) α) :
    rowMajorList C =
      (List.finRange n).flatMap fun i => (List.finRange p).map fun j => C i j := by rfl

/-- Length of `rowMajorList`. -/
@[simp]
theorem length_rowMajorList {n p : ℕ} {α : Type*} (C : Matrix (Fin n) (Fin p) α) :
    (rowMajorList C).length = n * p := by
  simp [rowMajorList, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate]

/-- Entrywise lookup of `rowMajorList` at flat index `idx < n * p`. -/
theorem getElem_rowMajorList {n p : ℕ} {α : Type*} (C : Matrix (Fin n) (Fin p) α)
    (idx : ℕ) (hidx : idx < n * p) :
    (rowMajorList C)[idx]'(by rw [length_rowMajorList]; exact hidx) =
      C ⟨idx / p, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)⟩
        ⟨idx % p, Nat.mod_lt idx (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hidx))⟩ := by
  have hp : 0 < p := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hidx)
  have haux : ∀ (l : List (Fin n)) (k : ℕ) (hk : k < l.length * p),
      (l.flatMap fun i => (List.finRange p).map fun j => C i j)[k]'(by
          simp [List.length_flatMap, List.length_map, List.length_finRange,
            List.map_const', List.sum_replicate, hk]) =
        C (l[k / p]'(Nat.div_lt_of_lt_mul (by
            rw [mul_comm]
            exact hk)))
          ⟨k % p, Nat.mod_lt k hp⟩ := by
    intro l
    induction l with
    | nil =>
      intro k hk
      simp at hk
    | cons a as ih =>
      intro k hk
      simp only [List.flatMap_cons]
      have hlen : ((List.finRange p).map fun j => C a j).length = p := by simp
      by_cases hkp : k < p
      · rw [List.getElem_append_left (by omega)]
        simp [Nat.div_eq_of_lt hkp, Nat.mod_eq_of_lt hkp]
      · rw [List.getElem_append_right (by omega)]
        simp only [hlen]
        have hk' : k - p < as.length * p := by
          simp only [List.length_cons, add_mul, one_mul] at hk
          omega
        have hdiv : k / p = (k - p) / p + 1 := Nat.div_eq_sub_div hp (by omega)
        have hmod : (k - p) % p = k % p := (Nat.mod_eq_sub_mod (by omega)).symm
        rw [ih (k - p) hk']
        simp [hdiv, hmod]
  simpa [rowMajorList, List.getElem_finRange] using haux (List.finRange n) idx
    (by simpa [List.length_finRange] using hidx)

/-- Flat row-major binary encoding of a `ZMod 2` matrix (`n * p` bits). -/
def encodeMatBits {n p : ℕ} (C : Matrix (Fin n) (Fin p) (ZMod 2)) : List Bool :=
  (rowMajorList C).map fun c => Cslib.BitString.bitEquiv c

/-- Unfolding lemma for `encodeMatBits`. -/
theorem encodeMatBits_eq {n p : ℕ} (C : Matrix (Fin n) (Fin p) (ZMod 2)) :
    encodeMatBits C = (rowMajorList C).map fun c => decide (c = 1) := by rfl

/-- Length of `encodeMatBits`. -/
@[simp]
theorem length_encodeMatBits {n p : ℕ} (C : Matrix (Fin n) (Fin p) (ZMod 2)) :
    (encodeMatBits C).length = n * p := by
  simp [encodeMatBits, length_rowMajorList]

/-- Flat row-major binary encoding of a pair `(A, B)` of `n × n` `ZMod 2` matrices
(`2 * n * n` bits: `A` followed by `B`). -/
def encodeMatPair {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) : List Bool :=
  encodeMatBits A ++ encodeMatBits B

/-- Unfolding lemma for `encodeMatPair`. -/
theorem encodeMatPair_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) :
    encodeMatPair A B = encodeMatBits A ++ encodeMatBits B := by rfl

end Cslib.BranchingPrograms
