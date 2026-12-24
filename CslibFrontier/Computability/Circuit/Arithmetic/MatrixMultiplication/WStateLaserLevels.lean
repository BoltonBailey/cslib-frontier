/-
Copyright (c) 2026 Dev Pratap Singh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dev Pratap Singh
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.LaserCertificate
public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateLaser
import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.WStateRecursion
import CslibFrontier.Foundations.LinearAlgebra.Tensor.ValueProduct

/-!
# Le Gall's recursion for `W^{⊗ 2m}` from rational tables

The recursion of [Le Gall][LeGall2014], §5, as in [Singh][Singh2026WRate], Theorem 5.4, with
distributions of product form (the case `α = β` of the paper's penalty formula), bounds the
values of all blocks `B_{m+m}(t)` of `W^{⊗ (m + m)}` from those of `B_m`, level by level. A table
(`Cslib.Circuits.Arithmetic.MatrixMultiplication.LevelData`) records, for every sorted level
triple, a coefficient triple of its value bound (`coeffValue`), grid exponents for the edge
blocks `(0, j, n - j)`, and a laser certificate (`NodeCert`) for every other sorted triple. Two
decidable conditions make the table correct, given a correct table for `n / 2`:

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.LevelData.EdgeOK`: the edge entries are
  below `edgeCoeff`, so below `ρ/3 · log₂ C(n, j)`;
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.LevelData.NodeOK`: every other sorted triple
  `t` has a valid certificate for the laser method on the blocks of `B_n(t)` at first-half
  levels `s ≤ t`, whose block values are the sums of the table entries at `s` and `t - s`
  (`Cslib.Tensor.isRestriction_tprod_levelBlock_firstLevel`, `Cslib.Tensor.LeLogValue.tprod`),
  and the table entry is below the certified value.

Rotations and leg exchanges extend the bounds from sorted triples to all triples.
All of this is conditional on `LaserMethodZeroPenalty K` and is stated at `ρ = 9 / 4`.

## Main definitions

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.sort3`,
  `Cslib.Circuits.Arithmetic.MatrixMultiplication.LevelData`.

## Main results

* `Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_level_of_edges`: a level whose
  sorted triples are all edges.
* `Cslib.Circuits.Arithmetic.MatrixMultiplication.leLogValue_level_of_laserMethodZeroPenalty`:
  one step of the recursion.

## References

* [F. Le Gall, *Powers of tensors and fast matrix multiplication*][LeGall2014], §5
* [D. P. Singh, *The rate of conversion of W-tensors into matrix
  multiplication*][Singh2026WRate], Theorem 5.4
-/

public section

namespace Cslib.Circuits.Arithmetic.MatrixMultiplication

open Cslib.Tensor

/-- The sorted rearrangement of a triple of natural numbers. -/
@[expose] def sort3 : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | (a, b, c) => (min a (min b c), a + b + c - min a (min b c) - max a (max b c), max a (max b c))

/-- `sort3` is invariant under rotation. -/
private theorem sort3_rot (a b c : ℕ) : sort3 (b, c, a) = sort3 (a, b, c) := by
  simp only [sort3, Prod.mk.injEq]
  omega

/-- `sort3` is invariant under exchanging the first two entries. -/
private theorem sort3_swap (a b c : ℕ) : sort3 (b, a, c) = sort3 (a, b, c) := by
  simp only [sort3, Prod.mk.injEq]
  omega

/-- Coefficientwise sum of coefficient triples. -/
@[expose] def add3 (x y : LogCoeff) : LogCoeff :=
  ⟨x.rat + y.rat, x.two + y.two, x.ratio + y.ratio⟩

/-- `coeffValue` is additive. -/
private theorem coeffValue_add3 (x y : LogCoeff) :
    coeffValue (add3 x y) = coeffValue x + coeffValue y := by
  rw [coeffValue, coeffValue, coeffValue, add3]
  push_cast
  ring

/-- **A table for one level**: value coefficients of the sorted level triples, grid exponents
of the edge blocks, and laser certificates of the other sorted triples. -/
structure LevelData where
  /-- The value coefficients of the sorted level triples. -/
  vals : List ((ℕ × ℕ × ℕ) × LogCoeff)
  /-- The grid exponents of the edge blocks `(0, j, n - j)`, by `j`. -/
  edges : List (ℕ × ℕ)
  /-- The certificates of the sorted triples with no zero entry. -/
  certs : List ((ℕ × ℕ × ℕ) × NodeCert)

namespace LevelData

variable (D : LevelData)

/-- The value coefficients of a level triple, through its sorted rearrangement. -/
@[expose] def tbl (t : ℕ × ℕ × ℕ) : LogCoeff := (D.vals.lookup (sort3 t)).getD ⟨0, 0, 0⟩

/-- The certificate of a sorted triple. -/
@[expose] def cert (t : ℕ × ℕ × ℕ) : NodeCert := (D.certs.lookup t).getD NodeCert.empty

/-- The table is invariant under rotation of the triple. -/
private theorem tbl_rot (a b c : ℕ) : D.tbl (b, c, a) = D.tbl (a, b, c) := by
  rw [tbl, tbl, sort3_rot]

/-- The table is invariant under exchanging the first two entries of the triple. -/
private theorem tbl_swap (a b c : ℕ) : D.tbl (b, a, c) = D.tbl (a, b, c) := by
  rw [tbl, tbl, sort3_swap]

/-- The selected first-half levels of the block `t`: those below `t`. -/
@[expose] def inSt : ℕ × ℕ × ℕ → ℕ → ℕ → ℕ → Bool
  | (a, b, c), i, j, k => decide (i ≤ a ∧ j ≤ b ∧ k ≤ c)

/-- The block values in the splitting of `t`: the sums of the table entries at `s` and `t - s`. -/
@[expose] def cvt : ℕ × ℕ × ℕ → ℕ → ℕ → ℕ → LogCoeff
  | (a, b, c), i, j, k => add3 (D.tbl (i, j, k)) (D.tbl (a - i, b - j, c - k))

/-- The edge entries of the table at level `n` are below `edgeCoeff`. -/
@[expose] def EdgeOK (n : ℕ) : Prop :=
  ∀ b, b < n + 1 → b ≤ n - b →
    Le3 (D.tbl (0, b, n - b)) (edgeCoeff (n.choose b) (D.edges.getD b (0, 0)).1
      (D.edges.getD b (0, 0)).2)

/-- `EdgeOK` is decidable. -/
instance (n : ℕ) : Decidable (D.EdgeOK n) := by
  unfold EdgeOK
  infer_instance

/-- The sorted triple `(a, b, m + m - a - b)` with no zero entry is certified from the table `E`
of level `m`. -/
@[expose] def NodeAt (E : LevelData) (m a b : ℕ) : Prop :=
  0 < a → a ≤ b → b ≤ m + m - a - b →
    (D.cert (a, b, m + m - a - b)).Valid m (inSt (a, b, m + m - a - b))
        (E.cvt (a, b, m + m - a - b)) ∧
      Le3 (D.tbl (a, b, m + m - a - b)) (D.cert (a, b, m + m - a - b)).val

/-- `NodeAt` is decidable. -/
instance (E : LevelData) (m a b : ℕ) : Decidable (D.NodeAt E m a b) := by
  unfold NodeAt
  infer_instance

/-- The other sorted entries of the table at level `m + m` are certified from the table `E` of
level `m`. -/
@[expose] def NodeOK (E : LevelData) (m : ℕ) : Prop :=
  ∀ a, a < m + m + 1 → ∀ b, b < m + m + 1 → D.NodeAt E m a b

/-- `NodeOK` is decidable. -/
instance (E : LevelData) (m : ℕ) : Decidable (D.NodeOK E m) := by
  unfold NodeOK
  infer_instance

end LevelData

/-- The statement for one level: every block of `W^{⊗ n}` has the value bound of the table. -/
@[expose] def LevelBound (K : Type*) [CommRing K] (n : ℕ) (D : LevelData) : Prop :=
  ∀ i j k : Fin (n + 1), (i : ℕ) + j + k = n →
    LeLogValue (9 / 4)
      (levelBlock hammingLevel hammingLevel hammingLevel (i, j, k) (tpow n (wState K)))
      (coeffValue (D.tbl (i, j, k)))

/-- **Reduction to sorted triples**: a property of triples closed under rotation and under
exchange of the first two entries holds for all triples if it holds for sorted ones. -/
private theorem forall_of_sorted {α : Type*} [LinearOrder α] (Q : α × α × α → Prop)
    (hrot : ∀ a b c, Q (a, b, c) → Q (b, c, a)) (hswap : ∀ a b c, Q (a, b, c) → Q (b, a, c))
    (hs : ∀ a b c, a ≤ b → b ≤ c → Q (a, b, c)) (t : α × α × α) : Q t := by
  obtain ⟨a, b, c⟩ := t
  rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
    rcases le_total a c with hac | hac
  · exact hs a b c hab hbc
  · exact hs a b c hab hbc
  · exact hrot _ _ _ (hswap _ _ _ (hs a c b hac hbc))
  · exact hrot _ _ _ (hs c a b hac hab)
  · exact hswap _ _ _ (hs b a c hab hac)
  · exact hrot _ _ _ (hrot _ _ _ (hs b c a hbc hac))
  · exact hswap _ _ _ (hs b a c hab hac)
  · exact hrot _ _ _ (hrot _ _ _ (hswap _ _ _ (hs c b a hbc hab)))

section Edges

variable {K : Type*} [CommRing K]

/-- The bounds of a level extend from sorted triples to all triples. -/
private theorem levelBound_of_sorted {n : ℕ} {D : LevelData}
    (hs : ∀ i j k : Fin (n + 1), i ≤ j → j ≤ k → (i : ℕ) + j + k = n →
      LeLogValue (9 / 4)
        (levelBlock hammingLevel hammingLevel hammingLevel (i, j, k) (tpow n (wState K)))
        (coeffValue (D.tbl (i, j, k)))) :
    LevelBound K n D := by
  intro i j k
  refine forall_of_sorted (fun t : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) =>
    (t.1 : ℕ) + t.2.1 + t.2.2 = n →
      LeLogValue (9 / 4) (levelBlock hammingLevel hammingLevel hammingLevel t (tpow n (wState K)))
        (coeffValue (D.tbl (t.1, t.2.1, t.2.2)))) ?_ ?_ hs (i, j, k)
  · intro a b c h hsum
    simp only at hsum
    have := (h (show (a : ℕ) + b + c = n by omega)).cycRot
    rwa [cycRot_levelBlock, cycRot_tpow_wState, ← D.tbl_rot] at this
  · intro a b c h hsum
    simp only at hsum
    have := (h (show (a : ℕ) + b + c = n by omega)).swap12
    rwa [swap12_levelBlock_tpow_wState, ← D.tbl_swap] at this

/-- The edge case of a sorted triple `(0, b, c)`. -/
private theorem leLogValue_edge_of_edgeOK {n : ℕ} {D : LevelData} (hedge : D.EdgeOK n)
    {a b c : Fin (n + 1)} (h0 : (a : ℕ) = 0) (hbc : b ≤ c) (hsum : (a : ℕ) + b + c = n) :
    LeLogValue (9 / 4)
      (levelBlock hammingLevel hammingLevel hammingLevel (a, b, c) (tpow n (wState K)))
      (coeffValue (D.tbl (a, b, c))) := by
  obtain rfl : a = 0 := Fin.ext h0
  have hbc' : (b : ℕ) ≤ c := hbc
  simp only [Fin.val_zero] at hsum ⊢
  have h := leLogValue_levelBlock_tpow_wState_zero_left (K := K) (9 / 4) b c (by omega)
  have hc : (c : ℕ) = n - b := by omega
  refine h.mono (le_trans ?_ (coeffValue_edgeCoeff_le (Nat.choose_pos (by omega))
    (D.edges.getD b (0, 0)).1 (D.edges.getD b (0, 0)).2))
  rw [hc]
  exact coeffValue_le_of_le3 (hedge b (by omega) (by omega))

/-- **A level of edges only**: for `n ≤ 2` every sorted triple summing to `n` starts with `0`,
so the edge entries give the bounds. -/
theorem leLogValue_level_of_edges {n : ℕ} {D : LevelData} (hedge : D.EdgeOK n) (hn : n ≤ 2) :
    LevelBound K n D :=
  levelBound_of_sorted fun a b c hab hbc hsum => by
    have hab' : (a : ℕ) ≤ b := hab
    have hbc' : (b : ℕ) ≤ c := hbc
    exact leLogValue_edge_of_edgeOK hedge (by omega) hbc hsum

end Edges

variable {K : Type*} [CommRing K]

/-- **One step of Le Gall's recursion, assuming** the zero-penalty laser method
`LaserMethodZeroPenalty K`, which the library does not prove: the bounds of the table `E` at
level `m` and the checks of the table `D` at level `m + m` give the bounds of `D`. -/
theorem leLogValue_level_of_laserMethodZeroPenalty (hlaser : LaserMethodZeroPenalty K)
    {m : ℕ} {E D : LevelData} (hE : LevelBound K m E) (hedge : D.EdgeOK (m + m))
    (hnode : D.NodeOK E m) : LevelBound K (m + m) D := by
  rcases subsingleton_or_nontrivial K with _ | _
  · exact fun i j k _ => LeLogValue.of_subsingleton _ _ _
  refine levelBound_of_sorted fun a b c hab hbc hsum => ?_
  by_cases h0 : (a : ℕ) = 0
  · exact leLogValue_edge_of_edgeOK hedge h0 hbc hsum
  have hab' : (a : ℕ) ≤ b := hab
  have hbc' : (b : ℕ) ≤ c := hbc
  have hc : (c : ℕ) = m + m - a - b := by omega
  obtain ⟨hvalid, hle⟩ := hnode a a.isLt b b.isLt (by omega) hab' (by omega)
  rw [← hc] at hvalid hle
  refine (leLogValue_of_nodeCert_of_laserMethodZeroPenalty hlaser (by norm_num) (by norm_num) _
    (firstLevel m) (firstLevel m) (firstLevel m) _ _ _ ?_ ?_ hvalid).mono
    (coeffValue_le_of_le3 hle)
  · intro i j k h
    simpa [LevelData.inSt] using (levelBlock_firstLevel_ne_zero_iff m hsum i j k).mp h
  · intro i j k hs hin
    simp only [LevelData.inSt, decide_eq_true_eq] at hin
    obtain ⟨h₁, h₂, h₃⟩ := hin
    have hu := hE ⟨a - i, by omega⟩ ⟨b - j, by omega⟩ ⟨c - k, by omega⟩
      (show (a : ℕ) - i + (b - j) + (c - k) = m by omega)
    have hs' := hE i j k hs
    have := (hs'.tprod hu).of_isRestriction
      (isRestriction_tprod_levelBlock_firstLevel K m (a := a) (b := b) (c := c)
        (Nat.add_sub_cancel' h₁) (Nat.add_sub_cancel' h₂) (Nat.add_sub_cancel' h₃))
    rw [← coeffValue_add3] at this
    simpa [LevelData.cvt] using this

end Cslib.Circuits.Arithmetic.MatrixMultiplication
