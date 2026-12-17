/-
Copyright (c) 2026 Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anton Kovsharov, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.Int.Table
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Dense truncated bivariate jet array operations and algebraic laws

Executable truncated jet operations on `List (List ℤ)` (`Cslib.JetRows`), exact coefficient
formulas, and commutative-ring identities on `(J, ℓ)`-shaped arrays representing elements of
`ℤ[V]/(V^ℓ)[z]/(z^J)` from Appendix B.2 of [OpenAI2026ETH]. Coefficient `ℓ₁`-norm bounds and
multi-tape polynomial-time certificates live in `CslibFrontier.Computability.PolyTime.JetArray`.

## Main definitions

* `Cslib.JetRows`: alias `List (List ℤ)` for dense `J × ℓ` coefficient tables.
* `Cslib.zeroJet`, `Cslib.constJet`, `Cslib.zJet`, `Cslib.vJet`: zero, constant, and generator
  jet arrays.
* `Cslib.addJet`, `Cslib.negJet`, `Cslib.subJet`, `Cslib.smulJet`: linear operations on `J × ℓ`
  jet arrays.
* `Cslib.shiftZJet`, `Cslib.shiftVJet`: multiplication by `z` modulo `z^J` and by `V` modulo `V^ℓ`.
* `Cslib.convEntry`, `Cslib.convJet`: truncated 2D Cauchy product in `O(J^2 ℓ^2)` integer
  operations.

## Main results

* `Cslib.rowEntry_zeroJet`, `Cslib.rowEntry_constJet`, `Cslib.rowEntry_addJet`,
  `Cslib.rowEntry_negJet`, `Cslib.rowEntry_subJet`, `Cslib.rowEntry_smulJet`,
  `Cslib.rowEntry_shiftZJet`, `Cslib.rowEntry_shiftVJet`, `Cslib.rowEntry_convJet`: exact in-bounds
  coefficient formulas.
* `Cslib.addJet_comm`, `Cslib.addJet_assoc`, `Cslib.convJet_comm`, `Cslib.convJet_assoc`,
  `Cslib.convJet_addJet`, `Cslib.addJet_convJet`, `Cslib.constJet_one_convJet`,
  `Cslib.convJet_constJet_one`: commutative-ring identities on `(J, ℓ)`-shaped arrays.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH]
-/

public section

namespace Cslib

/-- Dense list-of-rows representation of truncated bivariate jets in `ℤ[V]/(V^ℓ)[z]/(z^J)`. -/
abbrev JetRows : Type := List (List ℤ)

/-! ### Executable jet operations -/

/-- The `J × ℓ` zero jet array. -/
@[expose] def zeroJet (J ℓ : ℕ) : List (List ℤ) :=
  tabulateTable J ℓ fun _ _ => 0

/-- The constant jet `c` placed at `(0, 0)` and `0` elsewhere, truncated to `J × ℓ`. -/
@[expose] def constJet (J ℓ : ℕ) (c : ℤ) : List (List ℤ) :=
  tabulateTable J ℓ fun j u => if j = 0 ∧ u = 0 then c else 0

/-- The generator `z` in `ℤ[V]/(V^ℓ)[z]/(z^J)` (`1` at `(1, 0)` when in range). -/
@[expose] def zJet (J ℓ : ℕ) : List (List ℤ) :=
  tabulateTable J ℓ fun j u => if j = 1 ∧ u = 0 then 1 else 0

/-- The generator `V` in `ℤ[V]/(V^ℓ)[z]/(z^J)` (`1` at `(0, 1)` when in range). -/
@[expose] def vJet (J ℓ : ℕ) : List (List ℤ) :=
  tabulateTable J ℓ fun j u => if j = 0 ∧ u = 1 then 1 else 0

/-- Entrywise addition of two jet arrays, normalized to shape `J × ℓ`. -/
@[expose] def addJet (J ℓ : ℕ) (A B : List (List ℤ)) : List (List ℤ) :=
  tabulateTable J ℓ fun j u => rowEntry A j u + rowEntry B j u

/-- Entrywise negation of a jet array, normalized to shape `J × ℓ`. -/
@[expose] def negJet (J ℓ : ℕ) (A : List (List ℤ)) : List (List ℤ) :=
  tabulateTable J ℓ fun j u => -rowEntry A j u

/-- Entrywise subtraction of two jet arrays, normalized to shape `J × ℓ`. -/
@[expose] def subJet (J ℓ : ℕ) (A B : List (List ℤ)) : List (List ℤ) :=
  tabulateTable J ℓ fun j u => rowEntry A j u - rowEntry B j u

/-- Entrywise integer scalar multiplication of a jet array, normalized to shape `J × ℓ`. -/
@[expose] def smulJet (J ℓ : ℕ) (c : ℤ) (A : List (List ℤ)) : List (List ℤ) :=
  tabulateTable J ℓ fun j u => c * rowEntry A j u

/-- Multiplication by `z` modulo `z^J`, shifting row index up by `1` and dropping row `J - 1`. -/
@[expose] def shiftZJet (J ℓ : ℕ) (A : List (List ℤ)) : List (List ℤ) :=
  tabulateTable J ℓ fun j u => if j = 0 then 0 else rowEntry A (j - 1) u

/-- Multiplication by `V` modulo `V^ℓ`, shifting column index up by `1` and dropping `ℓ - 1`. -/
@[expose] def shiftVJet (J ℓ : ℕ) (A : List (List ℤ)) : List (List ℤ) :=
  tabulateTable J ℓ fun j u => if u = 0 then 0 else rowEntry A j (u - 1)

/-- Coefficient `(j, u)` of the 2D Cauchy product of `A` and `B`, computed over `List.range`. -/
@[expose] def convEntry (A B : List (List ℤ)) (j u : ℕ) : ℤ :=
  ((List.range (j + 1)).map fun j₁ =>
    ((List.range (u + 1)).map fun u₁ =>
      rowEntry A j₁ u₁ * rowEntry B (j - j₁) (u - u₁)).sum).sum

/-- Truncated 2D convolution in `ℤ[V]/(V^ℓ)[z]/(z^J)` using `O(J^2 ℓ^2)` integer operations. -/
@[expose] def convJet (J ℓ : ℕ) (A B : List (List ℤ)) : List (List ℤ) :=
  tabulateTable J ℓ (convEntry A B)

/-! ### Output shape and exact coefficient semantics -/

theorem isTableShape_zeroJet (J ℓ : ℕ) : IsTableShape J ℓ (zeroJet J ℓ) :=
  isTableShape_tabulateTable J ℓ _

theorem isTableShape_constJet (J ℓ : ℕ) (c : ℤ) : IsTableShape J ℓ (constJet J ℓ c) :=
  isTableShape_tabulateTable J ℓ _

theorem isTableShape_zJet (J ℓ : ℕ) : IsTableShape J ℓ (zJet J ℓ) :=
  isTableShape_tabulateTable J ℓ _

theorem isTableShape_vJet (J ℓ : ℕ) : IsTableShape J ℓ (vJet J ℓ) :=
  isTableShape_tabulateTable J ℓ _

theorem isTableShape_addJet (J ℓ : ℕ) (A B : List (List ℤ)) : IsTableShape J ℓ (addJet J ℓ A B) :=
  isTableShape_tabulateTable J ℓ _

theorem isTableShape_negJet (J ℓ : ℕ) (A : List (List ℤ)) : IsTableShape J ℓ (negJet J ℓ A) :=
  isTableShape_tabulateTable J ℓ _

theorem isTableShape_subJet (J ℓ : ℕ) (A B : List (List ℤ)) : IsTableShape J ℓ (subJet J ℓ A B) :=
  isTableShape_tabulateTable J ℓ _

theorem isTableShape_smulJet (J ℓ : ℕ) (c : ℤ) (A : List (List ℤ)) :
    IsTableShape J ℓ (smulJet J ℓ c A) :=
  isTableShape_tabulateTable J ℓ _

theorem isTableShape_shiftZJet (J ℓ : ℕ) (A : List (List ℤ)) : IsTableShape J ℓ (shiftZJet J ℓ A) :=
  isTableShape_tabulateTable J ℓ _

theorem isTableShape_shiftVJet (J ℓ : ℕ) (A : List (List ℤ)) : IsTableShape J ℓ (shiftVJet J ℓ A) :=
  isTableShape_tabulateTable J ℓ _

theorem isTableShape_convJet (J ℓ : ℕ) (A B : List (List ℤ)) : IsTableShape J ℓ (convJet J ℓ A B) :=
  isTableShape_tabulateTable J ℓ _

lemma convEntry_eq_sum (A B : List (List ℤ)) (j u : ℕ) :
    convEntry A B j u =
      ∑ j₁ ∈ Finset.range (j + 1), ∑ u₁ ∈ Finset.range (u + 1),
        rowEntry A j₁ u₁ * rowEntry B (j - j₁) (u - u₁) := by
  simp only [convEntry, List.sum_map_range, Finset.sum_range]

@[simp]
theorem rowEntry_zeroJet (J ℓ j u : ℕ) : rowEntry (zeroJet J ℓ) j u = 0 := by
  simp [zeroJet, rowEntry_tabulateTable]

theorem rowEntry_constJet {J ℓ : ℕ} (c : ℤ) {j u : ℕ} (hj : j < J) (hu : u < ℓ) :
    rowEntry (constJet J ℓ c) j u = if j = 0 ∧ u = 0 then c else 0 :=
  rowEntry_tabulateTable_of_lt _ hj hu

theorem rowEntry_zJet {J ℓ : ℕ} {j u : ℕ} (hj : j < J) (hu : u < ℓ) :
    rowEntry (zJet J ℓ) j u = if j = 1 ∧ u = 0 then 1 else 0 :=
  rowEntry_tabulateTable_of_lt _ hj hu

theorem rowEntry_vJet {J ℓ : ℕ} {j u : ℕ} (hj : j < J) (hu : u < ℓ) :
    rowEntry (vJet J ℓ) j u = if j = 0 ∧ u = 1 then 1 else 0 :=
  rowEntry_tabulateTable_of_lt _ hj hu

theorem rowEntry_addJet {J ℓ : ℕ} (A B : List (List ℤ)) {j u : ℕ} (hj : j < J) (hu : u < ℓ) :
    rowEntry (addJet J ℓ A B) j u = rowEntry A j u + rowEntry B j u :=
  rowEntry_tabulateTable_of_lt _ hj hu

theorem rowEntry_negJet {J ℓ : ℕ} (A : List (List ℤ)) {j u : ℕ} (hj : j < J) (hu : u < ℓ) :
    rowEntry (negJet J ℓ A) j u = -rowEntry A j u :=
  rowEntry_tabulateTable_of_lt _ hj hu

theorem rowEntry_subJet {J ℓ : ℕ} (A B : List (List ℤ)) {j u : ℕ} (hj : j < J) (hu : u < ℓ) :
    rowEntry (subJet J ℓ A B) j u = rowEntry A j u - rowEntry B j u :=
  rowEntry_tabulateTable_of_lt _ hj hu

theorem rowEntry_smulJet {J ℓ : ℕ} (c : ℤ) (A : List (List ℤ)) {j u : ℕ} (hj : j < J) (hu : u < ℓ) :
    rowEntry (smulJet J ℓ c A) j u = c * rowEntry A j u :=
  rowEntry_tabulateTable_of_lt _ hj hu

theorem rowEntry_shiftZJet {J ℓ : ℕ} (A : List (List ℤ)) {j u : ℕ} (hj : j < J) (hu : u < ℓ) :
    rowEntry (shiftZJet J ℓ A) j u = if j = 0 then 0 else rowEntry A (j - 1) u :=
  rowEntry_tabulateTable_of_lt _ hj hu

theorem rowEntry_shiftVJet {J ℓ : ℕ} (A : List (List ℤ)) {j u : ℕ} (hj : j < J) (hu : u < ℓ) :
    rowEntry (shiftVJet J ℓ A) j u = if u = 0 then 0 else rowEntry A j (u - 1) :=
  rowEntry_tabulateTable_of_lt _ hj hu

theorem rowEntry_convJet {J ℓ : ℕ} (A B : List (List ℤ)) {j u : ℕ} (hj : j < J) (hu : u < ℓ) :
    rowEntry (convJet J ℓ A B) j u =
      ∑ j₁ ∈ Finset.range (j + 1), ∑ u₁ ∈ Finset.range (u + 1),
        rowEntry A j₁ u₁ * rowEntry B (j - j₁) (u - u₁) := by
  rw [convJet, rowEntry_tabulateTable_of_lt _ hj hu, convEntry_eq_sum]

/-! ### Algebraic identities on `(J, ℓ)`-shaped jet arrays -/

theorem addJet_comm (J ℓ : ℕ) (A B : List (List ℤ)) :
    addJet J ℓ A B = addJet J ℓ B A :=
  eq_of_isTableShape_of_rowEntry_eq (isTableShape_addJet J ℓ A B) (isTableShape_addJet J ℓ B A)
    fun j hj u hu => by rw [rowEntry_addJet A B hj hu, rowEntry_addJet B A hj hu, Int.add_comm]

theorem addJet_assoc (J ℓ : ℕ) (A B C : List (List ℤ)) :
    addJet J ℓ (addJet J ℓ A B) C = addJet J ℓ A (addJet J ℓ B C) :=
  eq_of_isTableShape_of_rowEntry_eq (isTableShape_addJet J ℓ _ _) (isTableShape_addJet J ℓ _ _)
    fun j hj u hu => by
      rw [rowEntry_addJet _ _ hj hu, rowEntry_addJet _ _ hj hu,
        rowEntry_addJet _ _ hj hu, rowEntry_addJet _ _ hj hu, Int.add_assoc]

theorem zeroJet_addJet {J ℓ : ℕ} {A : List (List ℤ)} (hA : IsTableShape J ℓ A) :
    addJet J ℓ (zeroJet J ℓ) A = A :=
  eq_of_isTableShape_of_rowEntry_eq (isTableShape_addJet J ℓ _ _) hA fun j hj u hu => by
    rw [rowEntry_addJet _ _ hj hu, rowEntry_zeroJet, zero_add]

theorem addJet_zeroJet {J ℓ : ℕ} {A : List (List ℤ)} (hA : IsTableShape J ℓ A) :
    addJet J ℓ A (zeroJet J ℓ) = A := by
  rw [addJet_comm, zeroJet_addJet hA]

theorem negJet_addJet (J ℓ : ℕ) (A : List (List ℤ)) :
    addJet J ℓ (negJet J ℓ A) A = zeroJet J ℓ :=
  eq_of_isTableShape_of_rowEntry_eq (isTableShape_addJet J ℓ _ _) (isTableShape_zeroJet J ℓ)
    fun j hj u hu => by
      rw [rowEntry_addJet _ _ hj hu, rowEntry_negJet A hj hu, rowEntry_zeroJet, neg_add_cancel]

theorem addJet_negJet (J ℓ : ℕ) (A : List (List ℤ)) :
    addJet J ℓ A (negJet J ℓ A) = zeroJet J ℓ := by
  rw [addJet_comm, negJet_addJet]

theorem subJet_eq_addJet_negJet (J ℓ : ℕ) (A B : List (List ℤ)) :
    subJet J ℓ A B = addJet J ℓ A (negJet J ℓ B) :=
  eq_of_isTableShape_of_rowEntry_eq (isTableShape_subJet J ℓ A B) (isTableShape_addJet J ℓ _ _)
    fun j hj u hu => by
      rw [rowEntry_subJet A B hj hu, rowEntry_addJet _ _ hj hu, rowEntry_negJet B hj hu,
        sub_eq_add_neg]

theorem smulJet_addJet (J ℓ : ℕ) (c : ℤ) (A B : List (List ℤ)) :
    smulJet J ℓ c (addJet J ℓ A B) = addJet J ℓ (smulJet J ℓ c A) (smulJet J ℓ c B) :=
  eq_of_isTableShape_of_rowEntry_eq (isTableShape_smulJet J ℓ c _) (isTableShape_addJet J ℓ _ _)
    fun j hj u hu => by
      rw [rowEntry_smulJet c _ hj hu, rowEntry_addJet A B hj hu, rowEntry_addJet _ _ hj hu,
        rowEntry_smulJet c A hj hu, rowEntry_smulJet c B hj hu, mul_add]

theorem one_smulJet {J ℓ : ℕ} {A : List (List ℤ)} (hA : IsTableShape J ℓ A) :
    smulJet J ℓ 1 A = A :=
  eq_of_isTableShape_of_rowEntry_eq (isTableShape_smulJet J ℓ 1 A) hA fun j hj u hu => by
    rw [rowEntry_smulJet 1 A hj hu, one_mul]

/-- Commutativity of truncated 2D convolution. -/
theorem convJet_comm (J ℓ : ℕ) (A B : List (List ℤ)) :
    convJet J ℓ A B = convJet J ℓ B A := by
  refine eq_of_isTableShape_of_rowEntry_eq (isTableShape_convJet J ℓ A B)
    (isTableShape_convJet J ℓ B A) fun j hj u hu => ?_
  rw [rowEntry_convJet A B hj hu, rowEntry_convJet B A hj hu, ← Finset.sum_range_reflect _ (j + 1)]
  refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
  simp only [Finset.mem_range] at hj₁
  rw [← Finset.sum_range_reflect _ (u + 1)]
  refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
  simp only [Finset.mem_range] at hu₁
  simp only [Nat.add_sub_cancel]
  rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp hj₁), Nat.sub_sub_self (Nat.lt_succ_iff.mp hu₁),
    Int.mul_comm]

private lemma sum_range_triangle (n : ℕ) (g : ℕ → ℕ → ℕ → ℤ) :
    (∑ ab ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (ab + 1), g a (ab - a) (n - ab)) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n - a + 1), g a b (n - a - b) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.2, p.1 - p.2⟩) (fun q => ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro ⟨ab, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro ⟨a, b⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
    omega
  · intro ⟨ab, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    exact Sigma.ext (by dsimp only; omega) (heq_of_eq rfl)
  · intro ⟨a, b⟩ _
    exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
  · intro ⟨ab, a⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    dsimp only
    exact congrArg (g a (ab - a)) (by omega)

/-- Associativity of truncated 2D convolution. -/
theorem convJet_assoc (J ℓ : ℕ) (A B C : List (List ℤ)) :
    convJet J ℓ (convJet J ℓ A B) C = convJet J ℓ A (convJet J ℓ B C) := by
  refine eq_of_isTableShape_of_rowEntry_eq (isTableShape_convJet J ℓ _ C)
    (isTableShape_convJet J ℓ A _) fun j hj u hu => ?_
  rw [rowEntry_convJet _ C hj hu, rowEntry_convJet A _ hj hu]
  have hL :
      (∑ j₁₂ ∈ Finset.range (j + 1), ∑ u₁₂ ∈ Finset.range (u + 1),
          rowEntry (convJet J ℓ A B) j₁₂ u₁₂ * rowEntry C (j - j₁₂) (u - u₁₂)) =
        ∑ j₁₂ ∈ Finset.range (j + 1), ∑ j₁ ∈ Finset.range (j₁₂ + 1),
          ∑ u₁₂ ∈ Finset.range (u + 1), ∑ u₁ ∈ Finset.range (u₁₂ + 1),
            rowEntry A j₁ u₁ * rowEntry B (j₁₂ - j₁) (u₁₂ - u₁) *
              rowEntry C (j - j₁₂) (u - u₁₂) := by
    refine Finset.sum_congr rfl fun j₁₂ hj₁₂ => ?_
    simp only [Finset.mem_range] at hj₁₂
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁₂ hu₁₂ => ?_
    simp only [Finset.mem_range] at hu₁₂
    rw [rowEntry_convJet A B (by omega) (by omega)]
    sum_ring
  have hR :
      (∑ j₁ ∈ Finset.range (j + 1), ∑ u₁ ∈ Finset.range (u + 1),
          rowEntry A j₁ u₁ * rowEntry (convJet J ℓ B C) (j - j₁) (u - u₁)) =
        ∑ j₁ ∈ Finset.range (j + 1), ∑ j₂ ∈ Finset.range (j - j₁ + 1),
          ∑ u₁ ∈ Finset.range (u + 1), ∑ u₂ ∈ Finset.range (u - u₁ + 1),
            rowEntry A j₁ u₁ * rowEntry B j₂ u₂ * rowEntry C (j - j₁ - j₂) (u - u₁ - u₂) := by
    refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
    simp only [Finset.mem_range] at hj₁
    rw [← Finset.sum_comm]
    refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
    simp only [Finset.mem_range] at hu₁
    rw [rowEntry_convJet B C (by omega) (by omega)]
    sum_ring
  rw [hL, hR, sum_range_triangle j fun j₁ j₂ j₃ =>
    ∑ u₁₂ ∈ Finset.range (u + 1), ∑ u₁ ∈ Finset.range (u₁₂ + 1),
      rowEntry A j₁ u₁ * rowEntry B j₂ (u₁₂ - u₁) * rowEntry C j₃ (u - u₁₂)]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  exact sum_range_triangle u fun u₁ u₂ u₃ =>
    rowEntry A j₁ u₁ * rowEntry B j₂ u₂ * rowEntry C (j - j₁ - j₂) u₃

/-- Left distributivity of truncated 2D convolution over addition. -/
theorem convJet_addJet (J ℓ : ℕ) (A B C : List (List ℤ)) :
    convJet J ℓ A (addJet J ℓ B C) = addJet J ℓ (convJet J ℓ A B) (convJet J ℓ A C) := by
  refine eq_of_isTableShape_of_rowEntry_eq (isTableShape_convJet J ℓ A _)
    (isTableShape_addJet J ℓ _ _) fun j hj u hu => ?_
  rw [rowEntry_convJet A _ hj hu, rowEntry_addJet _ _ hj hu, rowEntry_convJet A B hj hu,
    rowEntry_convJet A C hj hu, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j₁ hj₁ => ?_
  simp only [Finset.mem_range] at hj₁
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
  simp only [Finset.mem_range] at hu₁
  rw [rowEntry_addJet B C (by omega) (by omega), mul_add]

/-- Right distributivity of truncated 2D convolution over addition. -/
theorem addJet_convJet (J ℓ : ℕ) (A B C : List (List ℤ)) :
    convJet J ℓ (addJet J ℓ A B) C = addJet J ℓ (convJet J ℓ A C) (convJet J ℓ B C) := by
  rw [convJet_comm, convJet_addJet, convJet_comm J ℓ C A, convJet_comm J ℓ C B]

theorem zeroJet_convJet (J ℓ : ℕ) (A : List (List ℤ)) :
    convJet J ℓ (zeroJet J ℓ) A = zeroJet J ℓ :=
  eq_of_isTableShape_of_rowEntry_eq (isTableShape_convJet J ℓ _ A) (isTableShape_zeroJet J ℓ)
    fun j hj u hu => by simp [rowEntry_convJet _ A hj hu]

theorem convJet_zeroJet (J ℓ : ℕ) (A : List (List ℤ)) :
    convJet J ℓ A (zeroJet J ℓ) = zeroJet J ℓ := by
  rw [convJet_comm, zeroJet_convJet]

private lemma sum_range_ite_and_mul (j₀ u₀ j u : ℕ) (c : ℤ) (g f : ℕ → ℕ → ℤ)
    (hg : ∀ j₁ ≤ j, ∀ u₁ ≤ u, g j₁ u₁ = if j₁ = j₀ ∧ u₁ = u₀ then c else 0) :
    (∑ j₁ ∈ Finset.range (j + 1), ∑ u₁ ∈ Finset.range (u + 1), g j₁ u₁ * f j₁ u₁) =
      if j₀ ≤ j ∧ u₀ ≤ u then c * f j₀ u₀ else 0 := by
  have hcongr :
      (∑ j₁ ∈ Finset.range (j + 1), ∑ u₁ ∈ Finset.range (u + 1), g j₁ u₁ * f j₁ u₁) =
        ∑ j₁ ∈ Finset.range (j + 1), ∑ u₁ ∈ Finset.range (u + 1),
          (if j₁ = j₀ ∧ u₁ = u₀ then c else 0) * f j₁ u₁ :=
    Finset.sum_congr rfl fun j₁ hj₁ => Finset.sum_congr rfl fun u₁ hu₁ => by
      rw [hg j₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁))
        u₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hu₁))]
  have hprod (x : ℕ × ℕ) : (x.1 = j₀ ∧ x.2 = u₀) ↔ x = (j₀, u₀) := by
    cases x
    simp
  rw [hcongr, ← Finset.sum_product']
  simp only [ite_mul, zero_mul, hprod, Finset.sum_ite_eq', Finset.mem_product,
    Finset.mem_range, Nat.lt_succ_iff]

theorem constJet_convJet (J ℓ : ℕ) (c : ℤ) (A : List (List ℤ)) :
    convJet J ℓ (constJet J ℓ c) A = smulJet J ℓ c A := by
  refine eq_of_isTableShape_of_rowEntry_eq (isTableShape_convJet J ℓ _ A)
    (isTableShape_smulJet J ℓ c A) fun j hj u hu => ?_
  have hentry (j₁ : ℕ) (hj₁ : j₁ ≤ j) (u₁ : ℕ) (hu₁ : u₁ ≤ u) :=
    rowEntry_constJet c (lt_of_le_of_lt hj₁ hj) (lt_of_le_of_lt hu₁ hu)
  rw [rowEntry_convJet _ A hj hu, rowEntry_smulJet c A hj hu,
    sum_range_ite_and_mul 0 0 j u c _ _ hentry]
  simp

theorem convJet_constJet (J ℓ : ℕ) (A : List (List ℤ)) (c : ℤ) :
    convJet J ℓ A (constJet J ℓ c) = smulJet J ℓ c A := by
  rw [convJet_comm, constJet_convJet]

theorem constJet_one_convJet {J ℓ : ℕ} {A : List (List ℤ)} (hA : IsTableShape J ℓ A) :
    convJet J ℓ (constJet J ℓ 1) A = A := by
  rw [constJet_convJet, one_smulJet hA]

theorem convJet_constJet_one {J ℓ : ℕ} {A : List (List ℤ)} (hA : IsTableShape J ℓ A) :
    convJet J ℓ A (constJet J ℓ 1) = A := by
  rw [convJet_constJet, one_smulJet hA]

theorem smulJet_convJet (J ℓ : ℕ) (c : ℤ) (A B : List (List ℤ)) :
    convJet J ℓ (smulJet J ℓ c A) B = smulJet J ℓ c (convJet J ℓ A B) := by
  rw [← constJet_convJet, convJet_assoc, constJet_convJet]

theorem convJet_smulJet (J ℓ : ℕ) (c : ℤ) (A B : List (List ℤ)) :
    convJet J ℓ A (smulJet J ℓ c B) = smulJet J ℓ c (convJet J ℓ A B) := by
  rw [convJet_comm, smulJet_convJet, convJet_comm]

/-- `shiftZJet` agrees with multiplying by the generator `zJet` under `convJet`. -/
theorem shiftZJet_eq_convJet (J ℓ : ℕ) (A : List (List ℤ)) :
    shiftZJet J ℓ A = convJet J ℓ (zJet J ℓ) A := by
  refine eq_of_isTableShape_of_rowEntry_eq (isTableShape_shiftZJet J ℓ A)
    (isTableShape_convJet J ℓ _ A) fun j hj u hu => ?_
  have hentry (j₁ : ℕ) (hj₁ : j₁ ≤ j) (u₁ : ℕ) (hu₁ : u₁ ≤ u) :=
    rowEntry_zJet (lt_of_le_of_lt hj₁ hj) (lt_of_le_of_lt hu₁ hu)
  rw [rowEntry_shiftZJet A hj hu, rowEntry_convJet _ A hj hu,
    sum_range_ite_and_mul 1 0 j u 1 _ _ hentry]
  cases j <;> simp

/-- `shiftVJet` agrees with multiplying by the generator `vJet` under `convJet`. -/
theorem shiftVJet_eq_convJet (J ℓ : ℕ) (A : List (List ℤ)) :
    shiftVJet J ℓ A = convJet J ℓ (vJet J ℓ) A := by
  refine eq_of_isTableShape_of_rowEntry_eq (isTableShape_shiftVJet J ℓ A)
    (isTableShape_convJet J ℓ _ A) fun j hj u hu => ?_
  have hentry (j₁ : ℕ) (hj₁ : j₁ ≤ j) (u₁ : ℕ) (hu₁ : u₁ ≤ u) :=
    rowEntry_vJet (lt_of_le_of_lt hj₁ hj) (lt_of_le_of_lt hu₁ hu)
  rw [rowEntry_shiftVJet A hj hu, rowEntry_convJet _ A hj hu,
    sum_range_ite_and_mul 0 1 j u 1 _ _ hentry]
  cases u <;> simp

end Cslib
