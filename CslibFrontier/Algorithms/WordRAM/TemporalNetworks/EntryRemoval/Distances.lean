/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TemporalNetworks.EntryRemoval.Rows
import Mathlib.Tactic.SplitIfs

/-!
# Floyd–Warshall in the entry-removal program

The program copies the nonnegative entries into a matrix, sets its diagonal to zero and runs
Floyd–Warshall in place (`fwPivot_loop`). The row and the column of a pivot do not change in its
round, since the diagonal is zero and no entry is negative.
-/

public section
namespace Cslib.Algorithms.WordRAM.EntryRemoval
open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Cslib.Algorithms.TemporalNetworks
open Cslib.Algorithms.ShortestPaths (relax zeroDiag)
open Cslib.Algorithms.WordRAM.BellmanFord (encodeDist encodeDist_top encodeDist_coe)
variable {n m w ws M b : ℕ} {σ : St n m} {s : Memory.State}

/-! ### The matrix of nonnegative entries -/

private theorem copyP_loop (h : Holds w ws σ s) (x : Fin n) :
    HT w s (forRangeProg copyP (⟨n, m, ws⟩, x) n) (2 * n) fun _ t =>
      Holds w ws { σ with P := fun i j => if i = x then σ.rP j else σ.P i j } t := by
  refine loop (fun k t => Holds w ws { σ with
    P := fun i j => if i = x ∧ j.val < k then σ.rP j else σ.P i j } t) (by simpa using h)
    (fun z t ht => ?_) fun t ht => by simpa using ht
  unfold copyP
  refine rd (ht.lt_rP z) (ht.rP z) ?_
  refine (ht.wr_P x z (ht.rP z ▸ ht.fit _)).mono (by omega) fun _ _ h₁ => h₁.cast ?_
  simpa using set2_row σ.P σ.rP x z

theorem initP_loop (h : Holds w ws σ s) (hw : Room w M) (hN : NetBd σ.net M) :
    HT w s (forRangeProg initP ⟨n, m, ws⟩ n) ((9 * n + 21 * m + 2) * n) fun _ t =>
      ∃ rN rP, Holds w ws { σ with P := σ.net.nonnegPart, rN := rN, rP := rP } t := by
  refine loop (fun k t => ∃ rN rP, Holds w ws { σ with
    P := fun i j => if i.val < k then σ.net.nonnegPart i j else σ.P i j, rN := rN, rP := rP } t)
    ⟨σ.rN, σ.rP, by simpa using h⟩ (fun x t ⟨rN, rP, ht⟩ => ?_)
    fun t ⟨rN, rP, ht⟩ => ⟨rN, rP, by simpa using ht⟩
  unfold initP
  refine rd ht.pos rfl ?_
  refine cl (rowProg_triple ht hw hN x) fun _ _ h₁ => ?_
  refine (copyP_loop h₁ x).mono (by omega) fun _ _ h₂ =>
    ⟨σ.net.negPart x, σ.net.nonnegPart x, h₂.cast ?_⟩
  congr 1
  funext i j
  by_cases hi : i = x
  · subst hi; simp
  · have : i.val ≠ x.val := fun h => hi (Fin.ext h)
    simp only [hi, ite_false]; congr 1; exact propext (by omega)

theorem diag_loop (h : Holds w ws σ s) :
    HT w s (forRangeProg diag ⟨n, m, ws⟩ n) (1 * n) fun _ t =>
      Holds w ws { σ with P := zeroDiag σ.P } t := by
  refine loop (fun k t => Holds w ws { σ with
    P := fun i j => if i = j ∧ i.val < k then 0 else σ.P i j } t) (by simpa using h)
    (fun x t ht => ?_) fun t ht => ht.cast (by
      congr 1; funext i j; simp [zeroDiag])
  have h0 : encodeDist (0 : WithTop ℤ) = 0 := rfl
  unfold diag
  refine (h0 ▸ ht.wr_P x x (v := 0) (h0 ▸ Nat.two_pow_pos w)).mono le_rfl fun _ _ h₁ => h₁.cast ?_
  congr 1
  funext i j
  unfold set2
  by_cases hi : i = x
  · subst hi
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Ne.symm hj]
  · have : i.val ≠ x.val := fun h => hi (Fin.ext h)
    simp only [hi, false_and, ite_false]; congr 1; exact propext (by omega)

/-! ### Floyd–Warshall -/

/-- One pivot in place: the row and the column of the pivot do not change. -/
private theorem fwRow_loop (hw : Room w b) (k i : Fin n)
    (hb : ∀ x y, Bd b (σ.P x y)) (hk : ∀ y, σ.P k y ≤ σ.P k k + σ.P k y)
    (hk' : ∀ x, σ.P x k ≤ σ.P x k + σ.P k k)
    {A : Fin n → Fin n → WithTop ℤ}
    (hA : ∀ x y, A x y = if x.val < i then relax σ.P k x y else σ.P x y) :
    ∀ t, Holds w ws { σ with P := A } t →
    HT w t (forRangeProg fwCell (⟨n, m, ws⟩, k, i) n) (5 * n) fun _ t' =>
      Holds w ws { σ with P := fun x y =>
        if x.val < i + 1 then relax σ.P k x y else σ.P x y } t' := by
  intro t₀ h₀
  have hrow : ∀ x, relax σ.P k x k = σ.P x k := fun x => min_eq_left (hk' x)
  have hcol : ∀ y, relax σ.P k k y = σ.P k y := fun y => min_eq_left (hk y)
  refine loop (fun j t => Holds w ws { σ with
    P := fun x y => if x = i ∧ y.val < j then relax σ.P k x y else A x y } t) (by simpa using h₀)
    (fun j t ht => ?_) fun t ht => ht.cast ?_
  · have e₁ : (if i = i ∧ k.val < j.val then relax σ.P k i k else A i k) = σ.P i k := by
      rw [hA]; simp [hrow]
    have e₂ : (if k = i ∧ j.val < j.val then relax σ.P k k j else A k j) = σ.P k j := by
      rw [hA]; simp [hcol]
    have e₃ : (if i = i ∧ j.val < j.val then relax σ.P k i j else A i j) = σ.P i j := by
      rw [hA]; simp
    unfold fwCell
    refine rd (v := encodeDist (σ.P i k)) (ht.lt_P i k) ((ht.P i k).trans (congrArg _ e₁)) ?_
    refine rd (v := encodeDist (σ.P k j)) (ht.lt_P k j) ((ht.P k j).trans (congrArg _ e₂)) ?_
    refine cl (ht.addT (hw.add (hb i k) (hb k j))) fun _ _ h₁ => ?_
    obtain ⟨rfl, h₁⟩ := h₁
    refine (h₁.min_P i j (fit_add (hw.add (hb i k) (hb k j)))).mono (by omega) fun _ _ h₂ =>
      h₂.cast ?_
    congr 1
    dsimp only
    rw [e₃]
    have e : ∀ c, (fun x y => if x = i ∧ y.val < c then relax σ.P k x y else A x y) =
        fun x y => if x = i ∧ y.val < c then relax σ.P k i y else A x y := fun c =>
      funext₂ fun x y => by split_ifs with h <;> [rw [h.1]; rfl]
    rw [e, e]
    exact set2_row A (relax σ.P k i) i j
  · congr 1
    funext x y
    by_cases hx : x = i
    · subst hx; simp
    · have : x.val ≠ i.val := fun h => hx (Fin.ext h)
      simp only [hx, false_and, ite_false, hA]; congr 1; exact propext (by omega)

theorem fwPivot_loop (h : Holds w ws σ s) (hw : Room w b) (h₀ : ∀ x y, 0 ≤ σ.P x y)
    (hb : ∀ k ≤ n, ∀ x y, Bd b (fw σ.P k x y)) :
    HT w s (forRangeProg fwPivot ⟨n, m, ws⟩ n) (((5 * n + 1) * n + 1) * n) fun _ t =>
      Holds w ws { σ with P := fw σ.P n } t := by
  refine loop (fun k t => Holds w ws { σ with P := fw σ.P k } t) h (fun k t ht => ?_)
    fun _ ht => ht
  have hnn := fw_nonneg h₀ k.val
  unfold fwPivot
  refine rd ht.pos rfl ?_
  refine (loop (c := 5 * n + 1) (fun i t => Holds w ws { σ with
    P := fun x y => if x.val < i then relax (fw σ.P k) k x y else fw σ.P k x y } t)
    (by simpa using ht) (fun i t ht' => ?_) fun t ht' => ht').mono
      (show (5 * n + 1) * n ≤ _ by omega) fun _ t' h₁ =>
      h₁.cast ?_
  · unfold fwRow
    refine rd ht'.pos rfl ?_
    exact (fwRow_loop (σ := { σ with P := fw σ.P k }) hw k i (hb k k.isLt.le)
      (fun y => le_add_of_nonneg_left (hnn k k)) (fun x => le_add_of_nonneg_right (hnn k k))
      (fun _ _ => rfl) t ht').mono (by omega) fun _ _ h => h
  · simp only [Fin.isLt, ite_true, fw_succ σ.P k.isLt]
end Cslib.Algorithms.WordRAM.EntryRemoval
