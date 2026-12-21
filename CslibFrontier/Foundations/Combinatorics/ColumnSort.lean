/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Logic.Equiv.Fin.Basic
import CslibFrontier.Tactic.FinIndex

/-!
# Four-pass column sort

In a grid `Fin c × Fin (2 * r * c)` of `c` columns of height `2 * r * c` with `c ≤ r`, four passes
of independent column sorts interleaved with three fixed, input-independent permutations (`deal`,
`align`, and `stagger`) sort the entire grid in lexicographic (column-major) order. Grouping the
first and last half-columns together in the final pass avoids sentinel entries.

Consequently, a full sort of `Fin (c * n)` with `n = 2 * r * c` and `c ≤ r` factors through four
parallel column-sort passes (`Cslib.ColumnSort.factor`).

## Main definitions

* `Cslib.ColumnSort.Grid`: `Fin c × Fin n`, column index first and position within the column
  second.
* `Cslib.ColumnSort.pass`: sort each column of a grid independently.
* `Cslib.ColumnSort.deal`, `Cslib.ColumnSort.align`, `Cslib.ColumnSort.stagger`: the three
  fixed permutations between passes.
* `Cslib.ColumnSort.fourPass`: the four-pass column sort on `Grid c (2 * r * c)`.

## Main results

* `Cslib.ColumnSort.fourPass_sorted`: when `c ≤ r`, `fourPass x` is monotone in lexicographic
  order on `Grid c (2 * r * c)`.
* `Cslib.ColumnSort.fourPass_perm`: `fourPass x` is a permutation of `x`.
* `Cslib.ColumnSort.factor`: any sort of `Fin (c * n)` with `c ≤ r` and `n = 2 * r * c` factors
  through four parallel column-sort passes with three fixed permutations.

## References

* openai/math at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, module
  `OAI.LinearAlgebra.MatrixExponent.Tagged.ColumnNetwork` (lines 1–309).
-/

public section

namespace Cslib.ColumnSort

variable {α : Type*} [LinearOrder α] {c n : ℕ}

/-- A grid of `c` columns of height `n`, with column index first and position within the column
second. -/
abbrev Grid (c n : ℕ) := Fin c × Fin n

/-- Sort each column of `x` independently in nondecreasing order. -/
@[expose] def pass (x : Grid c n → α) (z : Grid c n) : α :=
  x (z.1, Tuple.sort (fun i => x (z.1, i)) z.2)

private theorem sorted (x : Grid c n → α) (a : Fin c) :
    Monotone (fun i => pass x (a, i)) :=
  Tuple.monotone_sort (fun i => x (a, i))

/-- A column-sorting pass is a permutation of the grid entries. -/
theorem pass_perm (x : Grid c n → α) :
    ∃ e : Equiv.Perm (Grid c n), pass x = x ∘ e :=
  ⟨Equiv.prodCongrRight (fun a => Tuple.sort (fun i => x (a, i))), rfl⟩

private theorem reaches (f : Fin n → ℕ) (hf : Function.Injective f) (i : Fin n) :
    ∃ j ≤ i, i.val ≤ f j := by
  by_contra! h
  let g (j : Fin (i.val + 1)) : Fin i.val :=
    ⟨f ⟨j, by omega⟩, h _ (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ j.isLt))⟩
  have hg : Function.Injective g := fun j k e =>
    Fin.ext (congrArg (fun u : Fin n => u.val) (hf (Fin.val_eq_of_eq e)))
  have := Fintype.card_le_of_injective _ hg
  simp only [Fintype.card_fin] at this
  omega

/-- A large entry after sorting has a witness to its left before sorting; dually, a small entry
has a witness to its right. -/
private theorem witnesses (x : Grid c n → α) (a : Fin c) (i : Fin n) :
    (∃ j ≤ i, pass x (a, i) ≤ x (a, j)) ∧ (∃ j ≥ i, x (a, j) ≤ pass x (a, i)) := by
  let σ := Tuple.sort (fun k => x (a, k))
  constructor
  · obtain ⟨j, hj, hj'⟩ := reaches _ (Fin.val_injective.comp σ.symm.injective) i
    refine ⟨j, hj, (sorted x a (show i ≤ σ.symm j from hj')).trans_eq ?_⟩
    exact congrArg (fun k => x (a, k)) (σ.apply_symm_apply j)
  · obtain ⟨j, hj, hj'⟩ := reaches _ (Fin.val_injective.comp σ.injective) i
    exact ⟨σ j, hj', sorted x a hj⟩

private def back (d : ℕ) (i : Fin n) : Fin n := ⟨i.val - d, by omega⟩

/-- Sorting two columns that interlace with displacement `d` preserves that displacement. -/
private theorem interlace (x : Grid c n → α) (a b : Fin c) (d : ℕ)
    (h : ∀ k : Fin n, d ≤ k.val → x (a, back d k) ≤ x (b, k))
    (i j : Fin n) (hij : i.val + d ≤ j.val) : pass x (a, i) ≤ pass x (b, j) := by
  let σ := Tuple.sort (fun k => x (a, k))
  let τ := Tuple.sort (fun k => x (b, k))
  let f (k : Fin n) := if k.val < d then k.val else (σ.symm (back d k)).val + d
  have hf : Function.Injective f := by
    intro k l e
    dsimp only [f] at e
    split at e <;> split at e
    · exact Fin.ext e
    · omega
    · omega
    · have hb := σ.symm.injective (Fin.ext (Nat.add_right_cancel e))
      simp only [back, Fin.mk.injEq] at hb
      omega
  obtain ⟨k, hkj, hk⟩ := reaches _ (hf.comp τ.injective) j
  dsimp only [f, Function.comp_apply] at hk
  have hdk : d ≤ (τ k).val := by split at hk <;> omega
  rw [ite_eq_right (by omega : ¬ (τ k).val < d)] at hk
  calc
    pass x (a, i) ≤ pass x (a, σ.symm (back d (τ k))) := sorted x a (by omega)
    _ = x (a, back d (τ k)) := congrArg (fun l => x (a, l)) (σ.apply_symm_apply _)
    _ ≤ pass x (b, k) := h _ hdk
    _ ≤ pass x (b, j) := sorted x b hkj

/-- Deal entries cyclically from each old column into the new ones. Indices map from the new
layout back into the old. -/
@[expose] def deal (c d : ℕ) : Equiv.Perm (Grid c (d * c)) :=
  let pack : Fin c × Fin d × Fin c ≃ Grid c (d * c) := Equiv.prodCongr (.refl _) finProdFinEquiv
  let swap : Equiv.Perm (Fin c × Fin d × Fin c) :=
    { toFun := fun (a, b, e) => (e, b, a)
      invFun := fun (a, b, e) => (e, b, a)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun (_, _, _) => rfl }
  pack.symm.trans (swap.trans pack)

/-- Read the sorted columns in row-major order into aligned blocks. -/
@[expose] def align (c d : ℕ) : Equiv.Perm (Grid c (d * c)) :=
  let pack : Fin c × Fin d × Fin c ≃ Grid c (d * c) := Equiv.prodCongr (.refl _) finProdFinEquiv
  let swap : Equiv.Perm (Fin c × Fin d × Fin c) :=
    { toFun := fun (a, b, e) => (e, b, a)
      invFun := fun (a, b, e) => (e, b, a)
      left_inv := fun (_, _, _) => rfl
      right_inv := fun (_, _, _) => rfl }
  pack.symm.trans <| swap.trans <|
    Equiv.prodCongr (.refl _) ((Equiv.prodComm _ _).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm c d))))

/-- Action of `deal` on `(a, finProdFinEquiv (k, b))`: swaps the column index `a` and inner
index `b`. -/
theorem deal_apply {d : ℕ} (a b : Fin c) (k : Fin d) :
    deal c d (a, finProdFinEquiv (k, b)) = (b, finProdFinEquiv (k, a)) := by
  simp [deal]

/-- Action of `align` on `(a, finProdFinEquiv (k, b))`: moves `b` to the column index and packs
`(a, k)` into the row index. -/
theorem align_apply {d : ℕ} (a b : Fin c) (k : Fin d) :
    align c d (a, finProdFinEquiv (k, b)) =
      (b, Fin.cast (Nat.mul_comm c d) (finProdFinEquiv (a, k))) := by
  simp [align]

private example : deal 2 2 (0, 1) = (1, 0) ∧ deal 2 2 (1, 2) = (0, 3) := by decide
private example : align 2 2 (1, 0) = (0, 2) ∧ align 2 2 (1, 3) = (1, 3) := by decide

private theorem spread {d : ℕ} (x : Grid c (d * c) → α) (a b : Fin c)
    (i j : Fin (d * c)) (hij : i.val + c ≤ j.val) :
    pass (pass x ∘ deal c d) (a, i) ≤ pass (pass x ∘ deal c d) (b, j) := by
  refine interlace _ _ _ _ ?_ _ _ hij
  intro k hk
  obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at hk
  have hu : 0 < u.val := by
    by_contra! h
    rw [show u.val = 0 by omega, Nat.mul_zero, Nat.add_zero] at hk
    omega
  have hm : c * u.val = c * (u.val - 1) + c := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hu]
  have he : back c (finProdFinEquiv (u, v)) = finProdFinEquiv (back 1 u, v) := by
    apply Fin.ext
    simp only [back, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    omega
  simp only [Function.comp_apply, he, deal_apply]
  apply sorted
  simp only [Fin.le_def, finProdFinEquiv, Equiv.coe_fn_mk, back]
  omega

variable {r : ℕ}

private def firstTwo (x : Grid c (2 * r * c) → α) :=
  pass (pass x ∘ deal c (2 * r)) ∘ align c (2 * r)

/-- Between distinct aligned blocks, an inversion must cross from the second half of one block to
the first half of its immediate successor. -/
private theorem crossing (hc : c ≤ r) (x : Grid c (2 * r * c) → α)
    {a b : Fin c} {i j : Fin (2 * r * c)} (hab : a < b)
    (h : firstTwo x (b, j) < firstTwo x (a, i)) :
    a.val + 1 = b.val ∧ r * c ≤ i.val ∧ j.val < r * c := by
  obtain ⟨⟨u, v⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨y, z⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [firstTwo, Function.comp_apply, align_apply] at h
  have near : y.val + 2 * r * b.val < u.val + 2 * r * a.val + c :=
    lt_of_not_ge fun hh => h.not_ge (spread x _ _ _ _ hh)
  have reach (k : ℕ) (hk : a.val + k ≤ b.val) :
      2 * r * a.val + 2 * r * k ≤ 2 * r * b.val := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ hk
  have hnext : a.val + 1 = b.val := by
    by_contra! hh
    have := reach 2 (by omega)
    omega
  have := reach 1 hnext.le
  have hlo := Nat.mul_le_mul_left c (show r ≤ u.val by omega)
  have hhi := Nat.mul_le_mul_left c (show y.val + 1 ≤ r by omega)
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
  rw [Nat.mul_add] at hhi
  rw [Nat.mul_comm r c]
  omega

/-- Map aligned positions to their slots in the final pass. Block zero contains the two end
halves in their original order. -/
@[expose] def stagger (c r : ℕ) : Equiv.Perm (Grid c (2 * r * c)) where
  toFun z :=
    if h : z.2.val < r * c then
      if z.1.val = 0 then z else
        (z.1, ⟨z.2.val + r * c, by have := Nat.mul_assoc 2 r c; omega⟩)
    else if k : z.1.val + 1 < c then
      (⟨z.1.val + 1, k⟩, ⟨z.2.val - r * c, (Nat.sub_le _ _).trans_lt z.2.isLt⟩)
    else (⟨0, by have := z.1.isLt; omega⟩, z.2)
  invFun z :=
    if z.1.val = 0 then
      if z.2.val < r * c then z
      else (⟨c - 1, by have := z.1.isLt; omega⟩, z.2)
    else if h : z.2.val < r * c then
      (⟨z.1.val - 1, by have := z.1.isLt; omega⟩,
        ⟨z.2.val + r * c, by have := Nat.mul_assoc 2 r c; omega⟩)
    else (z.1, ⟨z.2.val - r * c, (Nat.sub_le _ _).trans_lt z.2.isLt⟩)
  left_inv := fun ⟨a, i⟩ => by
    have he : 2 * r * c = 2 * (r * c) := Nat.mul_assoc ..
    have ha := a.isLt
    have hi := i.isLt
    by_cases h1 : i.val < r * c
    · by_cases h2 : a.val = 0
      · simp [h1, h2]
      · simp [h1, h2, show ¬ i.val + r * c < r * c by omega]
    · by_cases h2 : a.val + 1 < c
      · simp [h1, h2, show i.val - r * c < r * c by omega, Prod.ext_iff, Fin.ext_iff]
        omega
      · simp [h1, h2, Prod.ext_iff, Fin.ext_iff]
        omega
  right_inv := fun ⟨a, i⟩ => by
    have he : 2 * r * c = 2 * (r * c) := Nat.mul_assoc ..
    have ha := a.isLt
    have hi := i.isLt
    by_cases h1 : a.val = 0
    · by_cases h2 : i.val < r * c
      · simp [h1, h2]
      · simp [h1, h2, show ¬ c - 1 + 1 < c by omega, Prod.ext_iff, Fin.ext_iff]
    · by_cases h2 : i.val < r * c
      · simp [h1, h2, show ¬ i.val + r * c < r * c by omega, show a.val - 1 + 1 < c by omega,
          Prod.ext_iff, Fin.ext_iff]
        omega
      · simp [h1, h2, show i.val - r * c < r * c by omega, Prod.ext_iff, Fin.ext_iff]
        omega

private example : stagger 2 2 (0, 1) = (0, 1) ∧ stagger 2 2 (0, 5) = (1, 1) ∧
    stagger 2 2 (1, 1) = (1, 5) ∧ stagger 2 2 (1, 5) = (0, 5) := by decide

/-- Within each staggered block the two layouts give the same order. -/
private theorem stagger_le (u v : Grid c (2 * r * c))
    (h : (stagger c r u).1 = (stagger c r v).1) :
    (stagger c r u).2 ≤ (stagger c r v).2 ↔ toLex u ≤ toLex v := by
  have he : 2 * r * c = 2 * (r * c) := Nat.mul_assoc ..
  rw [Prod.Lex.toLex_le_toLex]
  simp only [stagger, Equiv.coe_fn_mk] at h ⊢
  split_ifs at * <;> fin_index

/-- All remaining inversions after pass three lie in one staggered block per inversion. -/
private theorem afterThree (hc : c ≤ r) (x : Grid c (2 * r * c) → α)
    (u v : Grid c (2 * r * c)) (hle : toLex u ≤ toLex v)
    (hne : (stagger c r u).1 ≠ (stagger c r v).1) :
    pass (firstTwo x) u ≤ pass (firstTwo x) v := by
  obtain ⟨a, i⟩ := u
  obtain ⟨b, j⟩ := v
  rcases Prod.Lex.toLex_le_toLex.mp hle with hab | ⟨he, hij⟩
  · dsimp only at hab
    by_contra! inv
    obtain ⟨k, _, hk'⟩ := (witnesses (firstTwo x) a i).1
    obtain ⟨l, _, hl'⟩ := (witnesses (firstTwo x) b j).2
    obtain ⟨he, hhi, hlo⟩ := crossing hc x hab ((hl'.trans_lt inv).trans_le hk')
    apply hne
    simp only [stagger, Equiv.coe_fn_mk, dite_eq_left (by omega : j.val < r * c),
      dite_eq_right (by omega : ¬ i.val < r * c), dite_eq_left (by omega : a.val + 1 < c),
      ite_eq_right (by omega : ¬ b.val = 0)]
    exact Fin.ext he
  · dsimp only at he
    subst b
    exact sorted _ _ hij

private theorem cleanup (y : Grid c n → α) (g : Equiv.Perm (Grid c n))
    (hg : ∀ u v, (g u).1 = (g v).1 → ((g u).2 ≤ (g v).2 ↔ toLex u ≤ toLex v))
    (hy : ∀ u v, toLex u ≤ toLex v → (g u).1 ≠ (g v).1 → y u ≤ y v)
    (u v : Grid c n) (h : toLex u ≤ toLex v) :
    pass (y ∘ g.symm) (g u) ≤ pass (y ∘ g.symm) (g v) := by
  by_cases he : (g u).1 = (g v).1
  · have hs := sorted (y ∘ g.symm) (g u).1 ((hg u v he).2 h)
    dsimp only at hs
    rw [Prod.mk.eta] at hs
    rwa [he, Prod.mk.eta] at hs
  · obtain ⟨i, _, hi'⟩ := (witnesses (y ∘ g.symm) (g u).1 (g u).2).1
    obtain ⟨j, _, hj'⟩ := (witnesses (y ∘ g.symm) (g v).1 (g v).2).2
    let a := g.symm ((g u).1, i)
    let b := g.symm ((g v).1, j)
    have ha : g a = ((g u).1, i) := g.apply_symm_apply _
    have hb : g b = ((g v).1, j) := g.apply_symm_apply _
    have ha' := (hg a u (by rw [ha])).1 (by rwa [ha])
    have hb' := (hg v b (by rw [hb])).1 (by rwa [hb])
    exact hi'.trans ((hy a b (ha'.trans (h.trans hb')) (by rwa [ha, hb])).trans hj')

/-- Four parallel column-sorting passes interleaved with `deal`, `align`, and `stagger`. -/
@[expose] def fourPass (x : Grid c (2 * r * c) → α) : Grid c (2 * r * c) → α :=
  pass (pass (pass (pass x ∘ deal c (2 * r)) ∘ align c (2 * r)) ∘ (stagger c r).symm) ∘
    stagger c r

/-- When `c ≤ r`, `fourPass x` is sorted in lexicographic (column-major) order. -/
theorem fourPass_sorted (hc : c ≤ r) (x : Grid c (2 * r * c) → α)
    (u v : Grid c (2 * r * c)) (h : toLex u ≤ toLex v) : fourPass x u ≤ fourPass x v :=
  cleanup _ (stagger c r) stagger_le (afterThree hc x) u v h

/-- `fourPass x` is a permutation of `x`. -/
theorem fourPass_perm (x : Grid c (2 * r * c) → α) :
    ∃ e : Equiv.Perm (Grid c (2 * r * c)), fourPass x = x ∘ e := by
  obtain ⟨e₁, h₁⟩ := pass_perm x
  obtain ⟨e₂, h₂⟩ := pass_perm (pass x ∘ deal c (2 * r))
  obtain ⟨e₃, h₃⟩ := pass_perm (firstTwo x)
  obtain ⟨e₄, h₄⟩ := pass_perm (pass (firstTwo x) ∘ (stagger c r).symm)
  refine ⟨(stagger c r).trans (e₄.trans ((stagger c r).symm.trans
    (e₃.trans ((align c (2 * r)).trans (e₂.trans ((deal c (2 * r)).trans e₁)))))), ?_⟩
  rw [fourPass, show pass (pass x ∘ deal c (2 * r)) ∘ align c (2 * r) = firstTwo x from rfl,
    h₄, h₃, firstTwo, h₂, h₁]
  rfl

private theorem unpack_monotone {i j : Fin (c * n)} (h : i ≤ j) :
    toLex (finProdFinEquiv.symm i) ≤ toLex (finProdFinEquiv.symm j) := by
  obtain ⟨⟨a, u⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, v⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [Fin.le_def, finProdFinEquiv, Equiv.coe_fn_mk] at h
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Prod.Lex.toLex_le_toLex]
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact .inl hab
  · exact .inr ⟨rfl, Fin.le_def.mpr (by dsimp only; omega)⟩
  · have := Nat.mul_le_mul_left n (show b.val + 1 ≤ a.val by omega)
    rw [Nat.mul_add] at this
    omega

private theorem tuple_eq (x : Fin (c * n) → α) (y : Grid c n → α)
    (hs : ∀ u v, toLex u ≤ toLex v → y u ≤ y v)
    (he : ∃ e : Equiv.Perm (Grid c n), y = (x ∘ finProdFinEquiv) ∘ e) :
    y = (x ∘ Tuple.sort x) ∘ finProdFinEquiv := by
  let p := @finProdFinEquiv c n
  have hm : Monotone (y ∘ p.symm) := fun i j h => hs _ _ (unpack_monotone h)
  obtain ⟨e, he⟩ := he
  rw [he] at hm ⊢
  have h := Tuple.unique_monotone (σ := p.symm.trans (e.trans p)) hm (Tuple.monotone_sort x)
  funext z
  simpa only [Function.comp_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    using congrFun h (p z)

/-- A full tuple sort on `Fin (c * n)` with `c ≤ r` and `n = 2 * r * c` factors through four calls
to the parallel column sorter `pass`. The three permutations `D`, `A`, `S` are fixed before the
input `x` is given. -/
theorem factor (hc : c ≤ r) (hn : n = 2 * r * c) :
    ∃ D A S : Equiv.Perm (Grid c n), ∀ x : Fin (c * n) → α,
      pass (pass (pass (pass (x ∘ finProdFinEquiv) ∘ D) ∘ A) ∘ S.symm) ∘ S =
        (x ∘ Tuple.sort x) ∘ finProdFinEquiv := by
  subst n
  exact ⟨deal c (2 * r), align c (2 * r), stagger c r,
    fun x => tuple_eq x (fourPass (x ∘ finProdFinEquiv)) (fourPass_sorted hc _) (fourPass_perm _)⟩

end Cslib.ColumnSort
