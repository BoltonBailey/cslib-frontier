/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.Ring

/-!
# Core Definitions for De Bruijn Universal Cycles and Digraphs

Core computable definitions and base-`k` big-endian word encoding for cyclic de Bruijn sequences,
finite multi-arc word digraphs, spanning in-arborescences, and the `k`-ary order-`n` de Bruijn
digraph `deBruijnDigraph`.

## Main definitions

* `Cslib.Combinatorics.DeBruijnUniversalCycles.cyclicWindow`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.IsCyclicDeBruijnSeq`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.instDecidableIsCyclicDeBruijnSeq`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.IsZeroAnchoredDeBruijnSeq`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.instDecidableIsZeroAnchoredDeBruijnSeq`: cyclic
  length-`n` windows, cyclic and zero-anchored de Bruijn sequence predicates, and decidability.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.finWordBaseEquiv`: computable big-endian base-`k`
  encoding `(Fin d → Fin k) ≃ Fin (k ^ d)`.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.FinWordDigraph`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.wordOutDeg`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.wordInDeg`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.wordArbParent`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.DeBruijnInArborescence`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.instFintypeDeBruijnInArborescence`,
  `Cslib.Combinatorics.DeBruijnUniversalCycles.deBruijnDigraph`: finite multi-arc digraphs,
  converging spanning in-arborescences, and `deBruijnDigraph k n`.

## Main results

* `Cslib.Combinatorics.DeBruijnUniversalCycles.finWordBaseEquiv_zero`: all-zero words encode to
  `0`.
* `Cslib.Combinatorics.DeBruijnUniversalCycles.isCyclicDeBruijnSeq_iff_existsUnique_window`:
  unique cyclic-window characterization of cyclic de Bruijn sequences.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.DeBruijnUniversalCycles

open scoped BigOperators

/-- Length-`n` cyclic window starting at position `i` of a cyclic word `w : Fin (k ^ n) → Fin k`. -/
@[expose] def cyclicWindow (k n : ℕ) (hk : 1 ≤ k) (w : Fin (k ^ n) → Fin k)
    (i : Fin (k ^ n)) (j : Fin n) : Fin k :=
  w ⟨(i.val + j.val) % k ^ n, Nat.mod_lt _ (Nat.pow_pos hk)⟩

/-- Cyclic `k`-ary de Bruijn sequence of order `n`: all `k ^ n` cyclic length-`n` windows are
pairwise distinct. -/
@[expose] def IsCyclicDeBruijnSeq (k n : ℕ) (hk : 1 ≤ k) (w : Fin (k ^ n) → Fin k) : Prop :=
  Function.Injective (cyclicWindow k n hk w)

/-- Computable decidability of `IsCyclicDeBruijnSeq`. -/
instance instDecidableIsCyclicDeBruijnSeq (k n : ℕ) (hk : 1 ≤ k)
    (w : Fin (k ^ n) → Fin k) : Decidable (IsCyclicDeBruijnSeq k n hk w) :=
  inferInstanceAs (Decidable (Function.Injective (cyclicWindow k n hk w)))

/-- Zero-anchored cyclic de Bruijn sequence starting with `0 ^ n`. -/
@[expose] def IsZeroAnchoredDeBruijnSeq (k n : ℕ) (hk : 1 ≤ k)
    (w : Fin (k ^ n) → Fin k) : Prop :=
  IsCyclicDeBruijnSeq k n hk w ∧
    cyclicWindow k n hk w ⟨0, Nat.pow_pos hk⟩ = fun _ => ⟨0, hk⟩

/-- Computable decidability of `IsZeroAnchoredDeBruijnSeq`. -/
instance instDecidableIsZeroAnchoredDeBruijnSeq (k n : ℕ) (hk : 1 ≤ k)
    (w : Fin (k ^ n) → Fin k) : Decidable (IsZeroAnchoredDeBruijnSeq k n hk w) :=
  inferInstanceAs (Decidable (IsCyclicDeBruijnSeq k n hk w ∧
    cyclicWindow k n hk w ⟨0, Nat.pow_pos hk⟩ = fun _ => ⟨0, hk⟩))

/-! ### Private base-`k` big-endian encoding lemmas -/

private theorem finWordBase_sum_succ (k d : ℕ) (u : Fin (d + 1) → Fin k) :
    (∑ j : Fin (d + 1), (u j).val * k ^ (d + 1 - 1 - j.val)) =
      (u 0).val * k ^ d + ∑ j : Fin d, (u j.succ).val * k ^ (d - 1 - j.val) := by
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show d + 1 - 1 - j.succ.val = d - 1 - j.val by simp only [Fin.val_succ]; omega]

private theorem finWordBase_sum_castSucc (k d : ℕ) (u : Fin (d + 1) → Fin k) :
    (∑ j : Fin (d + 1), (u j).val * k ^ (d + 1 - 1 - j.val)) =
      (∑ j : Fin d, (u j.castSucc).val * k ^ (d - 1 - j.val)) * k + (u (Fin.last d)).val := by
  rw [Fin.sum_univ_castSucc, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val < d := j.is_lt
    rw [show d + 1 - 1 - j.castSucc.val = (d - 1 - j.val) + 1 by
          simp only [Fin.val_castSucc]; omega,
      pow_succ, mul_assoc]
  · simp

private theorem finWordBase_val_lt (k : ℕ) (hk : 1 ≤ k) :
    ∀ (d : ℕ) (u : Fin d → Fin k), (∑ j : Fin d, (u j).val * k ^ (d - 1 - j.val)) < k ^ d
  | 0, _ => by simp
  | d + 1, u => by
    rw [finWordBase_sum_succ]
    have htail := finWordBase_val_lt k hk d (fun j => u j.succ)
    have h0 : (u 0).val + 1 ≤ k := (u 0).is_lt
    calc
      (u 0).val * k ^ d + ∑ j : Fin d, (u j.succ).val * k ^ (d - 1 - j.val)
          < (u 0).val * k ^ d + k ^ d := Nat.add_lt_add_left htail _
      _ = ((u 0).val + 1) * k ^ d := by ring
      _ ≤ k * k ^ d := Nat.mul_le_mul_right _ h0
      _ = k ^ (d + 1) := by rw [pow_succ']

private theorem finWordBase_left_inv (k : ℕ) (hk : 1 ≤ k) :
    ∀ (d : ℕ) (u : Fin d → Fin k) (j : Fin d),
      ((∑ i : Fin d, (u i).val * k ^ (d - 1 - i.val)) / k ^ (d - 1 - j.val)) % k = (u j).val
  | 0, _, j => Fin.elim0 j
  | d + 1, u, j => by
    rw [finWordBase_sum_castSucc]
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (u (Fin.last d)).is_lt]
    · have hj' : j'.val < d := j'.is_lt
      rw [show d + 1 - 1 - j'.castSucc.val = (d - 1 - j'.val) + 1 by
          simp only [Fin.val_castSucc]; omega,
        pow_succ', ← Nat.div_div_eq_div_mul, mul_comm _ k, Nat.mul_add_div hk,
        Nat.div_eq_of_lt (u (Fin.last d)).is_lt, add_zero]
      exact finWordBase_left_inv k hk d (fun i => u i.castSucc) j'

private theorem finWordBase_right_inv (k : ℕ) (hk : 1 ≤ k) :
    ∀ (d : ℕ) (x : ℕ), x < k ^ d →
      (∑ j : Fin d, ((x / k ^ (d - 1 - j.val)) % k) * k ^ (d - 1 - j.val)) = x
  | 0, x, hx => by simp at hx ⊢; omega
  | d + 1, x, hx => by
    rw [Fin.sum_univ_castSucc]
    have hinit :
        (∑ j : Fin d,
            ((x / k ^ (d + 1 - 1 - j.castSucc.val)) % k) * k ^ (d + 1 - 1 - j.castSucc.val)) =
          (∑ j : Fin d, (((x / k) / k ^ (d - 1 - j.val)) % k) * k ^ (d - 1 - j.val)) * k := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.val < d := j.is_lt
      rw [show d + 1 - 1 - j.castSucc.val = (d - 1 - j.val) + 1 by
          simp only [Fin.val_castSucc]; omega,
        pow_succ', ← Nat.div_div_eq_div_mul]
      ring
    have hdiv_lt : x / k < k ^ d := (Nat.div_lt_iff_lt_mul hk).mpr (by rwa [← pow_succ])
    rw [hinit, finWordBase_right_inv k hk d (x / k) hdiv_lt]
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Nat.div_one, mul_one]
    rw [mul_comm, Nat.div_add_mod]

/-- Computable big-endian base-`k` encoding `(Fin d → Fin k) ≃ Fin (k ^ d)` for `1 ≤ k`. -/
@[expose] def finWordBaseEquiv (k d : ℕ) (hk : 1 ≤ k) : (Fin d → Fin k) ≃ Fin (k ^ d) where
  toFun u :=
    ⟨∑ j : Fin d, (u j).val * k ^ (d - 1 - j.val), by exact finWordBase_val_lt k hk d u⟩
  invFun x j := ⟨(x.val / k ^ (d - 1 - j.val)) % k, Nat.mod_lt _ hk⟩
  left_inv u := by
    funext j
    exact Fin.ext (finWordBase_left_inv k hk d u j)
  right_inv x := by
    exact Fin.ext (finWordBase_right_inv k hk d x.val x.is_lt)

/-- Computable finite multi-arc digraph on `Fin n` with arc set `Fin m`. -/
@[ext] structure FinWordDigraph (n m : ℕ) where
  /-- Source vertex of each arc. -/
  tail : Fin m → Fin n
  /-- Target vertex of each arc. -/
  head : Fin m → Fin n
  deriving DecidableEq

/-- Out-degree of vertex `v` in `D : FinWordDigraph n m`. -/
@[expose] def wordOutDeg {n m : ℕ} (D : FinWordDigraph n m) (v : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter fun e => D.tail e = v).card

/-- In-degree of vertex `v` in `D : FinWordDigraph n m`. -/
@[expose] def wordInDeg {n m : ℕ} (D : FinWordDigraph n m) (v : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin m)).filter fun e => D.head e = v).card

/-- Parent step induced by a non-root outgoing-arc choice `f` toward root `r`. -/
@[expose] def wordArbParent {n m : ℕ} (D : FinWordDigraph n m) (r : Fin n)
    (f : {v : Fin n // v ≠ r} → Fin m) (v : Fin n) : Fin n :=
  if h : v = r then r else D.head (f ⟨v, h⟩)

/-- Spanning in-arborescence of `D` converging to root `r : Fin n`. -/
@[ext] structure DeBruijnInArborescence {n m : ℕ} (D : FinWordDigraph n m) (r : Fin n) where
  /-- Unique outgoing arc assigned to each non-root vertex. -/
  arc : {v : Fin n // v ≠ r} → Fin m
  /-- Each chosen arc originates at its vertex. -/
  tail_eq : ∀ v : {v : Fin n // v ≠ r}, D.tail (arc v) = v.val
  /-- Iterated parent pointers reach `r`. -/
  converges : ∀ v : Fin n, (wordArbParent D r arc)^[n] v = r
  deriving DecidableEq

/-- Computable `Fintype` instance on `DeBruijnInArborescence D r`. -/
instance instFintypeDeBruijnInArborescence {n m : ℕ} (D : FinWordDigraph n m)
    (r : Fin n) : Fintype (DeBruijnInArborescence D r) :=
  Fintype.ofEquiv
    { f : {v : Fin n // v ≠ r} → Fin m //
        (∀ v : {v : Fin n // v ≠ r}, D.tail (f v) = v.val) ∧
        (∀ v : Fin n, (wordArbParent D r f)^[n] v = r) }
    { toFun := fun ⟨f, htail, hconv⟩ => ⟨f, htail, hconv⟩
      invFun := fun T => ⟨T.arc, T.tail_eq, T.converges⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Computable `k`-ary order-`n` de Bruijn digraph on `k ^ (n - 1)` vertices and `k ^ n` arcs. -/
@[expose] def deBruijnDigraph (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    FinWordDigraph (k ^ (n - 1)) (k ^ n) where
  tail e := finWordBaseEquiv k (n - 1) hk fun j =>
    (finWordBaseEquiv k n hk).symm e ⟨j.val, Nat.lt_of_lt_of_le j.is_lt (Nat.sub_le n 1)⟩
  head e := finWordBaseEquiv k (n - 1) hk fun j =>
    (finWordBaseEquiv k n hk).symm e
      ⟨j.val + 1, Nat.lt_of_lt_of_le (Nat.add_lt_add_right j.is_lt 1) (Nat.sub_add_cancel hn).le⟩

/-- The all-zero length-`d` word encodes to `0` under `finWordBaseEquiv`. -/
theorem finWordBaseEquiv_zero (k d : ℕ) (hk : 1 ≤ k) :
    (finWordBaseEquiv k d hk (fun _ => ⟨0, hk⟩)).val = 0 := by
  simp only [finWordBaseEquiv, Equiv.coe_fn_mk, zero_mul, Finset.sum_const_zero]

/-- A cyclic word of length `k ^ n` is a de Bruijn sequence iff every length-`n` word occurs
as a unique cyclic window. -/
theorem isCyclicDeBruijnSeq_iff_existsUnique_window (k n : ℕ) (hk : 1 ≤ k)
    (w : Fin (k ^ n) → Fin k) :
    IsCyclicDeBruijnSeq k n hk w ↔
      ∀ u : Fin n → Fin k, ∃! i : Fin (k ^ n), cyclicWindow k n hk w i = u := by
  rw [IsCyclicDeBruijnSeq, ← Function.bijective_iff_existsUnique]
  refine ⟨fun hinj => (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩,
    fun hbij => hbij.injective⟩
  simp only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]

end Cslib.Combinatorics.DeBruijnUniversalCycles
